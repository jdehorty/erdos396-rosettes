import LeanChecker

/- Replay the exact compiled entry module against its imports, without
   enumerating unrelated projects and every module in the package cache. -/
#eval show IO Unit from do
  replayFromImports `BeyondErdos396
  IO.println "BeyondErdos396: kernel replay against imports passed"
