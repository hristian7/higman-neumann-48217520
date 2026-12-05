import SiblingIsotope
import SiblingGroupForm
import equational_theories.ManuallyProved.HigmanNeumann48217520.AllFinite
import Mathlib.Tactic.Group

namespace OpenHN.Bonus

universe u

/-- Every finite sibling counterexample reduces to a normalized group operation
on the same carrier. -/
theorem sibling_reference_of_group_case {α : Type u} {op : α → α → α}
    (h : sibling op) (finite : FiniteEnumeration α)
    (groupCase : ∀ group : Group α, letI := group
      ∀ (A B : MulAut α) (k : α), sibling (twisted A B k) → reference (twisted A B k)) :
    reference op := by
  classical
  by_cases nonempty : Nonempty α
  · obtain ⟨p⟩ := nonempty
    obtain ⟨rows, columns⟩ := bijections_of_finite h finite
    obtain ⟨mul, e, f, g, identity, associative, inverse, fBij, gBij, represent⟩ :=
      candidate_group_isotope_functions h p rows columns
    let group : Group α :=
      { mul := mul
        one := e
        inv := fun x => (inverse x).choose
        mul_assoc := associative
        one_mul := fun x => (identity x).1
        mul_one := fun x => (identity x).2
        inv_mul_cancel := fun x => (inverse x).choose_spec.2 }
    letI := group
    obtain ⟨A, B, k, normalized⟩ := candidate_has_automorphisms h
      (Equiv.ofBijective f fBij) (Equiv.ofBijective g gBij) represent
    rw [normalized] at h ⊢
    exact groupCase group A B k h
  · intro p
    exact (nonempty ⟨p⟩).elim

variable {G : Type*} [Group G]

private def leftFactor (A B : MulAut G) (k y : G) : G :=
  A y * (B k)⁻¹ * (B * B * A) y

private def conjugator (A B : MulAut G) (k : G) : G :=
  (B * B) k * ((B * A) k)⁻¹

private def rightFactor (A B : MulAut G) (k x y : G) : G :=
  ((B * A * B * A * B) y)⁻¹ * (B * A * B * A) k *
    ((B * A * B * B) y)⁻¹ * (B * A * B) k *
    ((B * A * A) (cube (twisted A B k) x))⁻¹ * k

private theorem expand_rhs (A B : MulAut G) (k x y z : G) :
    let op := twisted A B k
    op y (op (op (cube op x) (op (op z y) y)) (op y z)) =
      leftFactor A B k y *
        (((B * B * B) z)⁻¹ * conjugator A B k * (B * A * B * A * A) z) *
        rightFactor A B k x y := by
  simp only [twisted, cube, leftFactor, conjugator, rightFactor, MulAut.mul_apply, map_mul, map_inv]
  group

/-- The third-variable condition for E48217671, used to prune the finite search. -/
theorem sibling_third_variable (A B : MulAut G) (k : G)
    (h : sibling (twisted A B k)) :
    B * B * B = MulAut.conj (conjugator A B k) * (B * A * B * A * A) := by
  apply MulEquiv.ext
  intro z
  let c := conjugator A B k
  let Z := (B * B * B) z
  let W := (B * A * B * A * A) z
  have pair := ((h 1 1 z).trans (expand_rhs A B k 1 1 z)).symm.trans
    ((h 1 1 1).trans (expand_rhs A B k 1 1 1))
  have eq : Z⁻¹ * c * W = c := by
    apply mul_left_cancel (a := leftFactor A B k 1)
    apply mul_right_cancel (b := rightFactor A B k 1 1)
    simpa only [map_one, inv_one, one_mul, mul_one] using pair
  change Z = c * W * c⁻¹
  calc
    Z = (Z * c) * c⁻¹ := by group
    _ = (Z * (Z⁻¹ * c * W)) * c⁻¹ := by rw [eq]
    _ = _ := by group

/-- An involutory twist difference lets the sibling law imply the frozen law. -/
theorem sibling_reference_of_involutive_difference (A B : MulAut G) (k : G)
    (h : sibling (twisted A B k))
    (invol : ∀ u, (B⁻¹ * A) ((B⁻¹ * A) u) = u) :
    reference (twisted A B k) := by
  let D := B⁻¹ * A
  let swap (y z : G) := y * (D z)⁻¹ * D y
  have inv_swap (y z : G) : swap y (swap y z) = z := by
    have H (u : G) : D (D u) = u := invol u
    simp only [swap, map_mul, map_inv, H, mul_inv_rev, inv_inv]
    group
  have recoverA (u : G) : B (D u) = A u := by
    simp only [D, MulAut.mul_apply, MulAut.apply_inv_self]
  have changeRight (y z : G) : twisted A B k y (swap y z) = twisted A B k z y := by
    simp only [twisted, swap, map_mul, map_inv, recoverA, mul_inv_rev, inv_inv]
    group
  have changeLeft (y z : G) : twisted A B k (swap y z) y = twisted A B k y z := by
    simpa only [inv_swap] using (changeRight y (swap y z)).symm
  have core : candidate (twisted A B k) := by
    intro x y z
    simpa only [sibling, cube, changeLeft, changeRight] using h x y (swap y z)
  have same := candidate_twists_equal A B k core
  apply reference_of_constant_square core k
  intro x
  simp only [twisted, same, mul_inv_cancel, one_mul]

/-- Equal twists satisfy the hypothesis of the conditional implication. -/
theorem sibling_reference_of_equal_twists (A : MulAut G) (k : G)
    (h : sibling (twisted A A k)) :
    reference (twisted A A k) := by
  apply sibling_reference_of_involutive_difference A A k h
  intro u
  simp

end OpenHN.Bonus

#print axioms OpenHN.Bonus.sibling_third_variable
#print axioms OpenHN.Bonus.sibling_reference_of_group_case
#print axioms OpenHN.Bonus.sibling_reference_of_involutive_difference
#print axioms OpenHN.Bonus.sibling_reference_of_equal_twists
