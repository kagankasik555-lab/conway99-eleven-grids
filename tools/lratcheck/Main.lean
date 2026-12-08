import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Checking Conway-99 SAT certificates with Lean's verified LRAT checker

`Std.Tactic.BVDecide.LRAT.check` is the LRAT checker shipped with Lean core; its soundness
theorem `Std.Tactic.BVDecide.LRAT.check_sound` says: if `check proof cnf = true` then
`cnf.Unsat`. This program runs that checker (compiled) on a DIMACS CNF and an LRAT proof.

Trusted (not verified here): this DIMACS parser, the LRAT file parser from Lean core, and the
Lean compiler. DIMACS variable `v ≥ 1` becomes atom `v - 1`, the convention `check` uses for the
clause literals inside LRAT proofs; clause ids are the 1-based positions in the DIMACS file.
-/

open Std.Sat Std.Tactic.BVDecide

/-- The soundness fact this program relies on, restated so it is checked when this file builds. -/
theorem soundness (p : Array LRAT.IntAction) (c : CNF Nat) (h : LRAT.check p c = true) :
    c.Unsat :=
  LRAT.check_sound p c h

/-- Parse one DIMACS token as an integer (strict). -/
def parseIntTok (s : String) : Except String Int :=
  match s.toInt? with
  | some v => .ok v
  | none => .error s!"bad token: {s}"

/-- Strict DIMACS parser. Returns the CNF, the header's (vars, clauses), and the number of
literals read. Each clause must be terminated by `0`; clauses may span lines. -/
def parseDimacs (lines : Array String) : Except String (CNF Nat × Nat × Nat × Nat) := do
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut cur : CNF.Clause Nat := .empty
  let mut hdrVars := 0
  let mut hdrClauses := 0
  let mut seenHeader := false
  let mut nlits := 0
  for line in lines do
    let t := line.trimAscii.toString
    if t.isEmpty || t.startsWith "c" then
      continue
    if t.startsWith "p" then
      let parts := (t.splitOn " ").filter (· ≠ "")
      match parts with
      | ["p", "cnf", v, c] =>
        hdrVars := v.toNat!
        hdrClauses := c.toNat!
        seenHeader := true
      | _ => throw s!"bad header: {t}"
      continue
    for tok in (t.splitOn " ") do
      if tok.isEmpty then continue
      let x ← parseIntTok tok
      if x == 0 then
        clauses := clauses.push cur
        cur := .empty
      else
        if x.natAbs > hdrVars then throw s!"literal {x} exceeds header variable count"
        cur := cur.add (x.natAbs - 1) (x > 0)
        nlits := nlits + 1
  if !seenHeader then throw "missing header"
  if cur.size != 0 then throw "last clause not terminated by 0"
  return (⟨clauses⟩, hdrVars, hdrClauses, nlits)

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, lratPath] =>
    let t0 ← IO.monoMsNow
    let lines ← IO.FS.lines cnfPath
    let (cnf, hv, hc, nlits) ← match parseDimacs lines with
      | .ok r => pure r
      | .error e => do IO.eprintln s!"CNF parse error: {e}"; return 3
    if cnf.clauses.size != hc then
      IO.eprintln s!"clause count {cnf.clauses.size} differs from header {hc}"
      return 4
    let t1 ← IO.monoMsNow
    let proof ← LRAT.loadLRATProof lratPath
    let t2 ← IO.monoMsNow
    let ok := LRAT.check proof cnf
    let t3 ← IO.monoMsNow
    IO.println s!"c vars={hv} clauses={cnf.clauses.size} literals={nlits} lrat_steps={proof.size}"
    IO.println s!"c parse_cnf_ms={t1 - t0} parse_lrat_ms={t2 - t1} check_ms={t3 - t2}"
    if ok then
      IO.println "s VERIFIED (Lean core LRAT checker; sound by Std.Tactic.BVDecide.LRAT.check_sound)"
      return 0
    else
      IO.println "s NOT VERIFIED"
      return 1
  | _ =>
    IO.eprintln "usage: lratcheck <file.cnf> <file.lrat>"
    return 2
