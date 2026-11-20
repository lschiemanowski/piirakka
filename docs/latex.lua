-- Markdown remains the source of truth. Native LaTeX environments, notation
-- macros, and references are introduced here, without duplicating the rules.
local function has_class(element, class)
  return element.classes:includes(class)
end

local function replace_literal(text, old, new)
  local pattern = old:gsub('(%W)', '%%%1')
  return text:gsub(pattern, function() return new end)
end

local function latex_text(text)
  return pandoc.write(pandoc.Pandoc({pandoc.Plain({pandoc.Str(text)})}), 'latex')
end

local function math_macros(math)
  -- Capture-avoiding substitution and environment-indexed evaluation.
  for _, substitution in ipairs({
    {'B[u/x]', '\\substitute{B}{u}{x}'},
    {'B[a/x]', '\\substitute{B}{a}{x}'},
    {'B[\\mathsf{car}(p)/x]', '\\substitute{B}{\\mathsf{car}(p)}{x}'},
    {'C[\\widehat{x}/x]', '\\substitute{C}{\\widehat{x}}{x}'},
    {'t[u/x]', '\\substitute{t}{u}{x}'},
  }) do
    math.text = replace_literal(math.text, substitution[1], substitution[2])
  end
  math.text = math.text:gsub(
    '\\lbrack\\!\\lbrack%s*(.-)\\rbrack\\!\\rbrack_\\Gamma',
    function(term) return '\\evaluate{\\Gamma}{' .. term .. '}' end)
  for _, replacement in ipairs({
    {'\\mathcal{U}', '\\Universe'},
    {'\\vdash', '\\entails'},
    {'\\Rightarrow', '\\synth'},
    {'\\Leftarrow', '\\checks'},
    {'R_{\\Gamma,x:A}', '\\readTerm{\\Gamma,x:A}'},
    {'R_\\Gamma', '\\readTerm{\\Gamma}'},
    {'Q_\\Gamma', '\\readType{\\Gamma}'},
    {'N_\\Gamma', '\\readNeutral{\\Gamma}'},
    {'\\approx_{\\mathrm{nf}}', '\\nfEq'},
    {'\\longmapsto', '\\computes'},
    {'\\mathsf{Nat}', '\\NatTy'},
    {'\\mathsf{Atom}', '\\AtomTy'},
    {'\\mathsf{Trivial}', '\\UnitTy'},
    {'\\mathsf{Absurd}', '\\EmptyTy'},
    {'\\mathsf{zero}', '\\zeroTerm'},
    {'\\mathsf{add1}', '\\succTerm'},
    {'\\mathsf{same}', '\\reflTerm'},
    {'\\mathsf{sole}', '\\unitTerm'},
  }) do
    math.text = replace_literal(math.text, replacement[1], replacement[2])
  end
  return math
end

local function equation(div)
  if #div.content ~= 1 or div.content[1].t ~= 'Para'
      or #div.content[1].content ~= 1
      or div.content[1].content[1].t ~= 'Math' then
    error('Expected one display equation in ' .. div.identifier)
  end
  local text = div.content[1].content[1].text:gsub('^%s+', ''):gsub('%s+$', '')
  local tag = ''
  if has_class(div, 'rule') then
    text = text:gsub('\n\\quad %(\\mathrm.-%)%s*$', '')
    tag = '\\tag{\\ruleName{' .. latex_text(div.attributes.title) .. '}}\n'
  end
  return pandoc.RawBlock('latex', '\\begin{equation}\n'
    .. tag .. '\\label{' .. div.identifier .. '}\n'
    .. text .. '\n\\end{equation}')
end

local function short_table(tbl)
  -- These specification tables have two columns and no spanning cells. Use a
  -- single tabularx box so short notation tables cannot split across pages.
  if #tbl.colspecs ~= 2 then return tbl end
  local rows = {}
  local function add_rows(source)
    for _, row in ipairs(source) do
      local cells = {}
      for _, cell in ipairs(row.cells) do
        if cell.col_span ~= 1 or cell.row_span ~= 1 then
          error('Spanning cell in specification table')
        end
        cells[#cells + 1] = pandoc.write(pandoc.Pandoc(cell.contents), 'latex')
          :gsub('%s+$', '')
      end
      rows[#rows + 1] = table.concat(cells, ' & ') .. ' \\\\'
    end
  end
  add_rows(tbl.head.rows)
  rows[#rows + 1] = '\\midrule'
  for _, body in ipairs(tbl.bodies) do
    add_rows(body.head)
    add_rows(body.body)
  end
  add_rows(tbl.foot.rows)
  return pandoc.RawBlock('latex',
    '\\begin{center}\n\\begin{minipage}{\\linewidth}\n\\small\n'
    .. '\\begin{tabularx}{\\linewidth}{@{}XX@{}}\n\\toprule\n'
    .. table.concat(rows, '\n')
    .. '\n\\bottomrule\n\\end{tabularx}\n\\end{minipage}\n\\end{center}')
end

local function is_equation(block)
  return block and block.t == 'RawBlock' and block.format == 'latex'
    and block.text:match('^\\begin{equation}')
end

local function is_table(block)
  return block and block.t == 'RawBlock' and block.format == 'latex'
    and block.text:match('^\\begin{center}')
end

local function is_definition(block)
  return block and block.t == 'RawBlock' and block.format == 'latex'
    and block.text:match('^\\begin{definition}')
end

local function keep_explanation_with_equations(blocks)
  local result = pandoc.List()
  local i = 1
  while i <= #blocks do
    if (blocks[i].t == 'Para' and is_table(blocks[i + 1])) then
      result:insert(pandoc.RawBlock('latex', '\\begin{minipage}{\\linewidth}'))
      result:insert(blocks[i])
      result:insert(blocks[i + 1])
      result:insert(pandoc.RawBlock('latex', '\\end{minipage}'))
      i = i + 2
    elseif (blocks[i].t == 'Para' and is_equation(blocks[i + 1]))
        or is_equation(blocks[i]) or is_definition(blocks[i]) then
      result:insert(pandoc.RawBlock('latex', '\\begin{minipage}{\\linewidth}'))
      result:insert(blocks[i])
      i = i + 1
      while is_equation(blocks[i]) do
        result:insert(blocks[i])
        i = i + 1
      end
      result:insert(pandoc.RawBlock('latex', '\\end{minipage}'))
    else
      result:insert(blocks[i])
      i = i + 1
    end
  end
  return result
end

function Pandoc(doc)
  local references = {}
  doc:walk({Div = function(div)
    if has_class(div, 'definition') then references[div.identifier] = 'Definition'
    elseif has_class(div, 'equation') then references[div.identifier] = 'Equation'
    elseif has_class(div, 'rule') then references[div.identifier] = 'Rule' end
  end,
  Header = function(header)
    if header.identifier == 'appendix-frontend'
        or header.identifier == 'appendix-reference' then
      references[header.identifier] = 'Appendix'
    elseif header.identifier == 'appendix-elaboration' then
      references[header.identifier] = 'Section'
    end
  end})

  local title
  doc = doc:walk({
    Math = math_macros,
    Link = function(link)
      local id = link.target:match('^#(.+)$')
      if not id then return link end
      local text = pandoc.write(pandoc.Pandoc({pandoc.Plain(link.content)}), 'latex')
      if references[id] and references[id] ~= 'Rule' then
        text = text .. ' (' .. references[id] .. '~\\ref*{' .. id .. '})'
      end
      return pandoc.RawInline('latex', '\\hyperref[' .. id .. ']{' .. text .. '}')
    end,
    Header = function(header)
      if header.level == 1 and not title then
        title = pandoc.MetaInlines(header.content)
        return {}
      end
      header.level = math.max(1, header.level - 1)
      if has_class(header, 'appendix') then
        return {pandoc.RawBlock('latex', '\\clearpage\n\\appendix'), header}
      elseif has_class(header, 'newpage') then
        return {pandoc.RawBlock('latex', '\\clearpage'), header}
      end
      return header
    end,
    CodeBlock = function(block)
      return pandoc.RawBlock('latex',
        '\\begin{minipage}{\\linewidth}\n'
        .. '\\begin{Verbatim}[fontsize=\\footnotesize,breaklines=true,breakanywhere=true]\n'
        .. block.text .. '\n\\end{Verbatim}\n\\end{minipage}')
    end,
  })
  doc = doc:walk({
    Table = short_table,
    Div = function(div)
      if has_class(div, 'equation') or has_class(div, 'rule') then
        return equation(div)
      elseif has_class(div, 'definition') then
        return pandoc.RawBlock('latex',
          '\\begin{definition}[' .. latex_text(div.attributes.title)
          .. ']\\label{' .. div.identifier .. '}\n'
          .. pandoc.write(pandoc.Pandoc(div.content), 'latex')
          .. '\n\\end{definition}')
      end
    end,
  })
  doc = doc:walk({Blocks = keep_explanation_with_equations})
  doc.meta.title = title
  doc.meta.lang = pandoc.MetaString('en')
  return doc
end
