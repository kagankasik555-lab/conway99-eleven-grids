import ConwayDefs.Grid
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Sat.CNF.Dimacs

/-!
# `gridcheck`: certificate checker for the anti-case grid CNF `ConwayLean.Grid.cnf`

* `gridcheck emit <out.cnf>`: write `Grid.cnf` as DIMACS (the CNF the solver uses).
* `gridcheck check <proof.lrat>`: run Lean core's verified LRAT checker `LRAT.check` on the proof
  and `Grid.cnf`. If it prints `s VERIFIED`, then `LRAT.check p Grid.cnf = true` for the parsed
  proof `p`, which is the hypothesis of `ConwayLean.GridFinal.no_anti_grid_of_check`.

Trusted: the Lean compiler and runtime (as with `native_decide`). Not trusted: the LRAT parser,
the solver and the renumbering script, because whatever they produce is checked here.
-/

open ConwayLean.Grid Std.Tactic.BVDecide

def readProof (path : System.FilePath) : IO (Array LRAT.IntAction) := do
  let bytes ← if path.toString.endsWith ".gz" then do
      let out ← IO.Process.output { cmd := "gzip", args := #["-dc", path.toString] }
      if out.exitCode != 0 then throw (IO.userError s!"gzip failed on {path}")
      pure out.stdout.toUTF8
    else IO.FS.readBinFile path
  match LRAT.parseLRATProof bytes with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"LRAT parse error in {path}: {e}")

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["emit", out] =>
      IO.FS.writeFile out (Std.Sat.CNF.dimacs cnf)
      IO.println s!"clauses {cnf.clauses.size}"
      return 0
    | ["check", proofFile] =>
      let p ← readProof proofFile
      if LRAT.check p cnf then
        IO.println s!"s VERIFIED ({p.size} proof steps): LRAT.check p Grid.cnf = true"; return 0
      else
        IO.println "s NOT VERIFIED"; return 1
    | ["emit-iso", out] =>
      IO.FS.writeFile out (Std.Sat.CNF.dimacs cnfIso)
      IO.println s!"clauses {cnfIso.clauses.size}"
      return 0
    | ["check-iso", proofFile] =>
      let p ← readProof proofFile
      if LRAT.check p cnfIso then
        IO.println s!"s VERIFIED ({p.size} proof steps): LRAT.check p Grid.cnfIso = true"; return 0
      else
        IO.println "s NOT VERIFIED"; return 1
    | _ =>
      IO.eprintln "usage: gridcheck (emit|emit-iso) <out.cnf> | (check|check-iso) <proof.lrat>"; return 2
  catch e =>
    IO.eprintln s!"error: {e}"; return 3
