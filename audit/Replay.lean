import Lean
import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

/-- Read the module data once. None of the project's own declarations
are included in the trusted starting environment. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let top := (args.headD "PathTSP").toName
  let (_, all) ← (importModulesCore #[{module := top}]).run
  let mut base : ImportState := {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  let mut copies := 0
  let mut generated := 0
  let mut theorems := 0
  let mut imports := #[]
  for nm in all.moduleNames, m in all.moduleData, r in all.regions do
    if (`PathTSP).isPrefixOf nm then
      mods := mods+1
      for i in m.imports do
        if !(`PathTSP).isPrefixOf i.module then imports := imports.push i
      for c in m.constants do
        if c.isUnsafe then continue
        if c.isPartial then
          if !c.name.toString.endsWith "._unsafe_rec" then
            throw <| IO.userError s!"Partial declaration {c.name}"
          generated := generated+1
          continue
        if c matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {c.name}"
        if let some prev := project[c.name]? then
          match prev, c with
          | .thmInfo x, .thmInfo y =>
            if x.type != y.type || x.levelParams != y.levelParams || x.all != y.all ||
                x.value != y.value then throw <| IO.userError s!"Mismatched proof {c.name}"
            copies := copies+1
            continue
          | _,_ => throw <| IO.userError s!"Duplicate {c.name}"
        if c.isTheorem then theorems := theorems+1
        project := project.insert c.name c
    else
      base := { moduleNameSet := base.moduleNameSet.insert nm
                moduleNames := base.moduleNames.push nm
                moduleData := base.moduleData.push m
                regions := base.regions.push r }
  if project.isEmpty || imports.isEmpty then throw <| IO.userError "Missing project or external imports"
  let env ← finalizeImport base imports {} 0 false false
  for (n,_) in project do
    if (env.toKernelEnv.find? n).isSome then throw <| IO.userError s!"Pre-existing declaration {n}"
  IO.println s!"REPLAY starting identicalCopies={copies} compilerWrappers={generated} modules={mods} declarations={project.size} theorems={theorems}"
  -- Each module has its own private auxiliary names. Keep all declarations
  -- in the kernel and start a fresh elaborator name table at each boundary.
  let mut checked := env
  for nm in all.moduleNames, m in all.moduleData do
    if !(`PathTSP).isPrefixOf nm then continue
    let mut unit : Std.HashMap Name ConstantInfo := {}
    for c in m.constants do
      if !c.isUnsafe && !c.isPartial && (checked.toKernelEnv.find? c.name).isNone then
        unit := unit.insert c.name c
    let next ← Environment.replay unit checked
    checked := Environment.ofKernelEnv next.toKernelEnv
  for (n,_) in project do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing after replay {n}"
  let (_,s) := ((project.toList.forM fun p => CollectAxioms.collect p.1).run checked).run {}
  for a in s.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"REPLAY passed modules={mods} declarations={project.size} theorems={theorems} axioms={s.axioms}"
