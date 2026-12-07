/-
  ci/decls.lean: list the theorems declared in the given modules with the axioms each one uses
  (the same set `#print axioms` reports).
  Usage: lake env lean --run ci/decls.lean Contrib.alice.Foo Contrib.bob.Bar
  Output, one line per theorem: THM <tab> module <tab> name <tab> axiom, axiom, ...  (empty: no axioms)
  Used by ci/check_contrib.py and ci/contrib_report.py.
-/
import Lean
open Lean

/-- The axioms reachable from a constant through types, values and constructors. -/
def axiomsOf (env : Environment) (n : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[n]
  let mut out : Array Name := #[]
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack.back? with
    | none => break
    | some c =>
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      match env.find? c with
      | some (.axiomInfo _) => out := out.push c
      | some (.inductInfo v) =>
        stack := stack ++ v.type.getUsedConstants ++ v.ctors.toArray
      | some ci =>
        let v : Array Name := match ci with
          | .defnInfo d => d.value.getUsedConstants
          | .thmInfo d => d.value.getUsedConstants
          | .opaqueInfo d => d.value.getUsedConstants
          | _ => #[]
        stack := stack ++ ci.type.getUsedConstants ++ v
      | none => pure ()
  return out.qsort (fun a b => a.toString < b.toString)

/-- Lemmas the system generates (equation lemmas, constructor injectivity, sizeOf, structure projections) are not
listed: they are not the contributor's theorems (and injEq uses propext by construction). -/
def generated (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || env.isProjectionFn n || match n with
    | .str p s =>
      s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
      s == "inj" || s == "injEq" || s == "sizeOf_spec" ||
      (s == "eq" && match p with | .str _ "brecOn" => true | _ => false)
    | _ => false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (trustLevel := 1024)
  for m in mods do
    let some idx := env.getModuleIdx? m
      | IO.eprintln s!"no module {m}"; return 1
    let mut names : Array Name := #[]
    for (n, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx && !generated env n then
        if let .thmInfo _ := ci then names := names.push n
    for n in names.qsort (fun a b => a.toString < b.toString) do
      let ax := (axiomsOf env n).toList.map toString
      IO.println s!"THM\t{m}\t{n}\t{", ".intercalate ax}"
  return 0
