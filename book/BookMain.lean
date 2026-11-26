import PiirakkaBook

open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  manualMain (%doc PiirakkaBook) (options := args) (config := { htmlDepth := 2 })
