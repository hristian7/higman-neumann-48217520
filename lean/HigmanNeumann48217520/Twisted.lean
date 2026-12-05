import equational_theories.ManuallyProved.HigmanNeumann48217520.Algebra
import Mathlib.Algebra.Group.End

namespace OpenHN

def twisted {G : Type*} [Group G] (A B : MulAut G) (k x y : G) : G :=
  A x * (B y)⁻¹ * k

end OpenHN
