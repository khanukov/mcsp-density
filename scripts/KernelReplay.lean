import Lean
import Lean.Replay
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules (args.toArray.map (fun n => { module := n.toName })) {}
  let full ← importModules #[{ module := `MCSP }] {}
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut omitted := 0
  let mut modules := 0
  for name in full.header.moduleNames, info in full.header.moduleData do
    if (`MCSP).isPrefixOf name then
      modules := modules + 1
      for ci in info.constants do
        if ci.isUnsafe || ci.isPartial then
          omitted := omitted + 1
        else
          if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
          m := m.insert ci.name ci
  IO.println s!"Replaying {m.size} safe constants in {modules} project modules, {omitted} excluded"
  let checked ← Environment.replay m base
  for n in [`Direct.Gap.publication, `Direct.Orbit.coverBounded, `Direct.Loaded.mcsp, `Direct.Loaded.roundedMCSP, `Direct.Loaded.probability,
      `Direct.Gap.density, `Direct.Gap.both, `Direct.Gap.hardest, `Direct.Gap.Result.probability,
      `Direct.Gap.simultaneous, `Direct.fullMCSP, `Direct.fullRoundedMCSP] do
    unless m.contains n && checked.contains n && !base.contains n do
      throw <| IO.userError s!"missing {n}"
  IO.println "Kernel replay passed"
