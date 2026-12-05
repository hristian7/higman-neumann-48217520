import equational_theories.ManuallyProved.HigmanNeumann48217520.Twisted
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace OpenHN

abbrev centerProjection (G : Type*) [Group G] := QuotientGroup.mk' (Subgroup.center G)

def quotientCenterAut {G : Type*} [Group G] (A : MulAut G) :
    MulAut (G ⧸ Subgroup.center G) :=
  QuotientGroup.congr _ _ A (Subgroup.characteristic_iff_map_eq.mp inferInstance A)

@[simp] theorem quotientCenterAut_apply_mk {G : Type*} [Group G] (A : MulAut G) (x : G) :
    quotientCenterAut A (centerProjection G x) = centerProjection G (A x) := rfl

theorem quotient_candidate {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) :
    candidate (twisted (quotientCenterAut A) (quotientCenterAut B) (centerProjection G k)) := by
  let q := centerProjection G
  let star := twisted A B k
  let st := twisted (quotientCenterAut A) (quotientCenterAut B) (q k)
  have project (a b : G) : q (star a b) = st (q a) (q b) := by
    simp only [q, star, st, twisted, map_mul, map_inv, quotientCenterAut_apply_mk]
  intro x y z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) z
  have eq := congrArg q (h x y z)
  change q x = q (star y (star (star (star (star x x) x) (star (star y z) y)) (star z y))) at eq
  simpa only [project] using eq

end OpenHN
