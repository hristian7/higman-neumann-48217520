import equational_theories.Equations.Basic
import equational_theories.EquationalResult
import equational_theories.ManuallyProved.HigmanNeumann48217520.AllFinite
import equational_theories.ManuallyProved.HigmanNeumann48217520.Reverse

/-!
# A finite implication for a candidate law for group division

The proof passes through a group representation when the row and column maps
are bijections. On a finite magma the candidate law supplies those bijections.
-/

namespace HigmanNeumann48217520

theorem candidate_iff (G : Type*) [Magma G] :
    Equation48217520 G ↔ OpenHN.candidate (Magma.op : G → G → G) :=
  Iff.rfl

theorem reference_iff (G : Type*) [Magma G] :
    Equation42323216 G ↔ OpenHN.reference (Magma.op : G → G → G) :=
  Iff.rfl

@[equational_result]
theorem Finite.Equation48217520_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation48217520 G) : Equation42323216 G :=
  (reference_iff G).mpr (OpenHN.reference_of_finite ((candidate_iff G).mp h))

theorem Equation48217520_implies_Equation42323216_of_bijective (G : Type*) [Magma G]
    (h : Equation48217520 G) (rows : ∀ a : G, Function.Bijective (a ◇ ·))
    (columns : ∀ a : G, Function.Bijective (· ◇ a)) : Equation42323216 G :=
  (reference_iff G).mpr (OpenHN.reference_of_bijective ((candidate_iff G).mp h) rows columns)

end HigmanNeumann48217520
