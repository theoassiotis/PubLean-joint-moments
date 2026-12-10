import OrbitalBetaRandomEntire
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 6000000
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut union : Array Name := #[]
  for (name, info) in env.checked.get.constants.toList do
    let s := name.toString
    if s.startsWith "OrbitalBeta." || s.startsWith "_private.OrbitalBeta." ||
        s.startsWith "OrbitalBetaRandomEntire." || s.startsWith "_private.OrbitalBetaRandomEntire." ||
        s.startsWith "OV." || s.startsWith "_private.OV." then
      match info with
      | .thmInfo _ | .defnInfo _ =>
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Nonstandard axiom {ax} in declaration {name}"
          unless union.contains ax do union := union.push ax
        count := count + 1
        if info.isTheorem then theorems := theorems + 1
      | _ => pure ()
  logInfo m!"Audited {count} project definitions/theorems ({theorems} theorem declarations); axiom union: {union}"
