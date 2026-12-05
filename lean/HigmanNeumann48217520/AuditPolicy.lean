import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

-- Permit the three standard mathematical axioms used in this project.
elab "auditProof " decl:ident : command => do
  let axioms ← collectAxioms decl.getId
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let unexpected := axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError "unexpected axioms for {decl.getId}: {unexpected}"
  logInfo m!"{decl.getId} uses {axioms}"
