import equational_theories.ManuallyProved.HigmanNeumann48217520.CenterDefs
import equational_theories.ManuallyProved.HigmanNeumann48217520.AbelianEndomorphisms
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

namespace OpenHN

open scoped IsMulCommutative

variable {G : Type*} [Group G]

private theorem equal_twist_is_identity (A : MulAut G) (k : G)
    (h : candidate (twisted A A k)) : A = 1 := by
  have square (x : G) : twisted A A k x x = k := by simp [twisted]
  have rightId (x : G) : twisted A A k x k = x := by
    simpa only [square] using (h x x x).symm
  have fixesK : A k = k := by
    have e := rightId 1
    simp only [twisted, map_one, one_mul] at e
    exact inv_mul_eq_one.mp e
  ext x
  simpa only [twisted, fixesK, mul_assoc, inv_mul_cancel, mul_one, MulAut.one_apply]
    using rightId x

private theorem quotient_identities (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k))
    (same : quotientCenterAut A = quotientCenterAut B) :
    quotientCenterAut A = 1 ∧ quotientCenterAut B = 1 := by
  have hq := quotient_candidate A B k h
  rw [← same] at hq
  have one := equal_twist_is_identity (quotientCenterAut A) (centerProjection G k) hq
  exact ⟨one, same.symm.trans one⟩

private theorem projection_fixed (A : MulAut G) (hA : quotientCenterAut A = 1) (x : G) :
    centerProjection G (A x) = centerProjection G x := by
  rw [← quotientCenterAut_apply_mk, hA, MulAut.one_apply]

section AbelianBridge

local instance (S : Type*) [AddCommGroup S] : Lean.Grind.AddCommGroup S where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg

private theorem abelian_twists_identity {S : Type*} [CommGroup S] (A B : MulAut S) (k : S)
    (h : candidate (twisted A B k)) : A = 1 ∧ B = 1 := by
  let f : FiniteElimination.End (Additive S) :=
    ⟨fun x => Additive.ofMul (A x.toMul), fun x y => map_mul A x.toMul y.toMul⟩
  let g : FiniteElimination.End (Additive S) :=
    ⟨fun x => Additive.ofMul (B x.toMul), fun x y => map_mul B x.toMul y.toMul⟩
  have hf : Function.Surjective f := A.surjective
  have hg : Function.Surjective g := B.surjective
  have ig : Function.Injective g := B.injective
  have hc : candidate (fun x y => f x - g y + Additive.ofMul k) := by
    change candidate (fun x y : S => A x / B y * k)
    change candidate (fun x y : S => A x * (B y)⁻¹ * k) at h
    simpa only [div_eq_mul_inv] using h
  obtain ⟨fOne, gOne⟩ := FiniteElimination.maps_eq_one_of_abelian_affine f g _ hf hg ig hc
  constructor
  · ext x
    rw [MulAut.one_apply]
    have value := congrArg (fun t : FiniteElimination.End (Additive S) => t (Additive.ofMul x)) fOne
    change f (Additive.ofMul x) =
      (1 : FiniteElimination.End (Additive S)) (Additive.ofMul x) at value
    rw [FiniteElimination.End.apply_one] at value
    exact congrArg Additive.toMul value
  · ext x
    rw [MulAut.one_apply]
    have value := congrArg (fun t : FiniteElimination.End (Additive S) => t (Additive.ofMul x)) gOne
    change g (Additive.ofMul x) =
      (1 : FiniteElimination.End (Additive S)) (Additive.ofMul x) at value
    rw [FiniteElimination.End.apply_one] at value
    exact congrArg Additive.toMul value

end AbelianBridge

private theorem center_fixed (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k))
    (hA : quotientCenterAut A = 1) (hB : quotientCenterAut B = 1) :
    (∀ z : Subgroup.center G, A z = z) ∧ (∀ z : Subgroup.center G, B z = z) := by
  let d : Subgroup.center G := ⟨A k * (B k)⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change centerProjection G (A k * (B k)⁻¹) = 1
    rw [map_mul, map_inv, projection_fixed A hA, projection_fixed B hB, mul_inv_cancel]⟩
  let f := Subgroup.centerCongr A
  let g := Subgroup.centerCongr B
  let t (a : Subgroup.center G) : G := a * k
  have embed_inj : Function.Injective t := by
    intro a b same
    exact Subtype.ext (mul_right_cancel same)
  have commute (z : Subgroup.center G) (x : G) : x * (z : G) = z * x :=
    Subgroup.mem_center_iff.mp z.property x
  have translate (a b : Subgroup.center G) :
      t (twisted f g d a b) = twisted A B k (t a) (t b) := by
    change (A a * (B b)⁻¹ * (A k * (B k)⁻¹)) * k =
      A ((a : G) * k) * (B ((b : G) * k))⁻¹ * k
    have s : A k * (B k)⁻¹ * (B b)⁻¹ = (B b)⁻¹ * (A k * (B k)⁻¹) := by
      exact commute (g b)⁻¹ _
    simp only [map_mul, mul_inv_rev]
    calc
      _ = A a * (((B b)⁻¹ * (A k * (B k)⁻¹)) * k) := by simp only [mul_assoc]
      _ = A a * ((A k * (B k)⁻¹ * (B b)⁻¹) * k) := by rw [s]
      _ = _ := by simp only [mul_assoc]
  have hc : candidate (twisted f g d) := by
    intro x y z
    apply embed_inj
    simp only [translate]
    exact h (t x) (t y) (t z)
  obtain ⟨fOne, gOne⟩ := abelian_twists_identity f g d hc
  constructor
  · intro z
    have value := DFunLike.congr_fun fOne z
    exact congrArg Subtype.val value
  · intro z
    have value := DFunLike.congr_fun gOne z
    exact congrArg Subtype.val value

private theorem deviation_mem (A : MulAut G) (hA : quotientCenterAut A = 1) (x : G) :
    x⁻¹ * A x ∈ Subgroup.center G := by
  apply (QuotientGroup.eq_one_iff _).mp
  change centerProjection G (x⁻¹ * A x) = 1
  rw [map_mul, map_inv, projection_fixed A hA, inv_mul_cancel]

private def deviation (A : MulAut G) (hA : quotientCenterAut A = 1) : G →* Subgroup.center G where
  toFun x := ⟨x⁻¹ * A x, deviation_mem A hA x⟩
  map_one' := by
    apply Subtype.ext
    change (1 : G)⁻¹ * A 1 = 1
    simp
  map_mul' x y := by
    apply Subtype.ext
    change (x * y)⁻¹ * A (x * y) = (x⁻¹ * A x) * (y⁻¹ * A y)
    rw [map_mul, mul_inv_rev]
    calc
      y⁻¹ * x⁻¹ * (A x * A y) = (y⁻¹ * (x⁻¹ * A x)) * A y := by simp only [mul_assoc]
      _ = ((x⁻¹ * A x) * y⁻¹) * A y := by
        rw [Subgroup.mem_center_iff.mp (deviation_mem A hA x) y⁻¹]
      _ = (x⁻¹ * A x) * (y⁻¹ * A y) := mul_assoc _ _ _

private theorem deviation_factor (A : MulAut G) (hA : quotientCenterAut A = 1) (x : G) :
    A x = x * (deviation A hA x : G) := by
  change A x = x * (x⁻¹ * A x)
  simp only [← mul_assoc, mul_inv_cancel, one_mul]

-- Store an unperturbed group value and its central factor separately.
private def centerProduct : G × Subgroup.center G →* G where
  toFun a := a.1 * a.2
  map_one' := one_mul 1
  map_mul' a b := by
    change (a.1 * b.1) * ((a.2 : G) * b.2) = (a.1 * a.2) * (b.1 * b.2)
    have c := Subgroup.mem_center_iff.mp a.2.property b.1
    calc
      (a.1 * b.1) * ((a.2 : G) * b.2) = a.1 * (b.1 * a.2) * b.2 := by simp only [mul_assoc]
      _ = a.1 * ((a.2 : G) * b.1) * b.2 := by rw [c]
      _ = (a.1 * a.2) * (b.1 * b.2) := by simp only [mul_assoc]

private def liftOperation (a b : G →* Subgroup.center G) (k : G)
    (u v : G × Subgroup.center G) : G × Subgroup.center G :=
  (u.1, a u.1 * u.2) * (v.1, b v.1 * v.2)⁻¹ * (k, 1)

private theorem centerProduct_lift (A B : MulAut G) (k : G)
    (hA : quotientCenterAut A = 1) (hB : quotientCenterAut B = 1)
    (fixA : ∀ z : Subgroup.center G, A z = z)
    (fixB : ∀ z : Subgroup.center G, B z = z) (u v : G × Subgroup.center G) :
    centerProduct (liftOperation (deviation A hA) (deviation B hB) k u v) =
      twisted A B k (centerProduct u) (centerProduct v) := by
  have aux (F : MulAut G) (hF : quotientCenterAut F = 1)
      (fixF : ∀ z : Subgroup.center G, F z = z) (p : G × Subgroup.center G) :
      centerProduct (p.1, deviation F hF p.1 * p.2) = F (centerProduct p) := by
    change p.1 * ((deviation F hF p.1 : G) * p.2) = F (p.1 * p.2)
    rw [map_mul, fixF, deviation_factor F hF p.1, mul_assoc]
  have unit : centerProduct (k, (1 : Subgroup.center G)) = k := mul_one k
  simp only [liftOperation, twisted, map_mul, map_inv, unit, aux A hA fixA, aux B hB fixB]

private def frozenTerm {S : Type*} (op : S → S → S) (x y z : S) : S :=
  op y (op (op (op (op x x) x) (op (op y z) y)) (op z y))

private def asAdd (a : G →* Subgroup.center G) (x : G) : Additive (Subgroup.center G) :=
  Additive.ofMul (a x)

private theorem additive_mul {S : Type*} [Mul S] (x y : S) :
    Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl

private theorem additive_inv {S : Type*} [Inv S] (x : S) :
    Additive.ofMul x⁻¹ = -Additive.ofMul x := rfl

private theorem additive_one {S : Type*} [One S] :
    Additive.ofMul (1 : S) = 0 := rfl

private theorem additive_round_trip {S : Type*} (x : Additive S) :
    Additive.ofMul x.toMul = x := rfl

private def totalError (a b : G →* Subgroup.center G) (k x y z : G) :
    Additive (Subgroup.center G) :=
  asAdd a x + 3 • asAdd b x + (3 • asAdd a y - 4 • asAdd b y) -
    (asAdd a z + asAdd b z) - 3 • asAdd a k + 2 • asAdd b k

-- Check the unperturbed group word and the additive central coefficients.
private theorem frozenTerm_lift (a b : G →* Subgroup.center G) (k x y z : G) :
    frozenTerm (liftOperation a b k) (x, 1) (y, 1) (z, 1) =
      (x, (totalError a b k x y z).toMul) := by
  apply Prod.ext
  · simp only [frozenTerm, liftOperation, Prod.fst_mul, Prod.fst_inv]
    group
  · apply Additive.ofMul.injective
    simp only [frozenTerm, liftOperation, totalError, asAdd, Prod.snd_mul, Prod.snd_inv,
      Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, additive_mul, additive_inv,
      additive_one, additive_round_trip]
    abel

private theorem candidate_error_zero (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k))
    (hA : quotientCenterAut A = 1) (hB : quotientCenterAut B = 1)
    (fixA : ∀ z : Subgroup.center G, A z = z)
    (fixB : ∀ z : Subgroup.center G, B z = z) (x y z : G) :
    totalError (deviation A hA) (deviation B hB) k x y z = 0 := by
  let a := deviation A hA
  let b := deviation B hB
  have operation (u v : G × Subgroup.center G) :
      centerProduct (liftOperation a b k u v) =
        twisted A B k (centerProduct u) (centerProduct v) :=
    centerProduct_lift A B k hA hB fixA fixB u v
  have unit (t : G) : centerProduct (t, (1 : Subgroup.center G)) = t := mul_one t
  have e : x = centerProduct (frozenTerm (liftOperation a b k) (x, 1) (y, 1) (z, 1)) := by
    simp only [frozenTerm, operation, unit]
    exact h x y z
  rw [frozenTerm_lift] at e
  change x = x * ((totalError a b k x y z).toMul : G) at e
  have result : ((totalError a b k x y z).toMul : G) = 1 :=
    (mul_left_cancel ((mul_one x).trans e)).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  exact result

private theorem deviations_zero (a b : G →* Subgroup.center G) (k : G)
    (h : ∀ x y z, totalError a b k x y z = 0) : ∀ x, a x = 1 ∧ b x = 1 := by
  have one (f : G →* Subgroup.center G) : asAdd f 1 = 0 := by
    simp only [asAdd, map_one, additive_one]
  intro t
  have xEq : asAdd a t + 3 • asAdd b t = 0 := by
    calc
      _ = totalError a b k t 1 1 - totalError a b k 1 1 1 := by
        simp only [totalError, one]
        abel
      _ = 0 := by rw [h, h, sub_zero]
  have yEq : 3 • asAdd a t - 4 • asAdd b t = 0 := by
    calc
      _ = totalError a b k 1 t 1 - totalError a b k 1 1 1 := by
        simp only [totalError, one]
        abel
      _ = 0 := by rw [h, h, sub_zero]
  have zEq : asAdd a t + asAdd b t = 0 := by
    calc
      _ = totalError a b k 1 1 1 - totalError a b k 1 1 t := by
        simp only [totalError, one]
        abel
      _ = 0 := by rw [h, h, sub_zero]
  have bNeg : asAdd b t = -asAdd a t := by
    calc
      _ = (asAdd a t + asAdd b t) - asAdd a t := by abel
      _ = _ := by rw [zEq, zero_sub]
  rw [bNeg] at xEq yEq
  have twice : 2 • asAdd a t = 0 := by
    calc
      _ = -(asAdd a t + 3 • -asAdd a t) := by abel
      _ = 0 := by rw [xEq, neg_zero]
  have seven : 7 • asAdd a t = 0 := by
    calc
      _ = 3 • asAdd a t - 4 • -asAdd a t := by abel
      _ = 0 := yEq
  have aZero : asAdd a t = 0 := by
    calc
      _ = 7 • asAdd a t - (2 • asAdd a t + 2 • asAdd a t + 2 • asAdd a t) := by abel
      _ = 0 := by simp only [seven, twice, add_zero, sub_zero]
  have bZero : asAdd b t = 0 := by rw [bNeg, aZero, neg_zero]
  exact ⟨Additive.ofMul.injective aZero, Additive.ofMul.injective bZero⟩

theorem same_of_quotient_same (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k))
    (heq : quotientCenterAut A = quotientCenterAut B) : B = A := by
  obtain ⟨hA, hB⟩ := quotient_identities A B k h heq
  obtain ⟨fixA, fixB⟩ := center_fixed A B k h hA hB
  have zero := deviations_zero (deviation A hA) (deviation B hB) k
    (candidate_error_zero A B k h hA hB fixA fixB)
  ext x
  rw [deviation_factor B hB x, deviation_factor A hA x, (zero x).1, (zero x).2]

end OpenHN

auditProof OpenHN.same_of_quotient_same
