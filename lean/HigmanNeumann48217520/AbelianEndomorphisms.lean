import equational_theories.ManuallyProved.HigmanNeumann48217520.AbelianElimination
import equational_theories.ManuallyProved.HigmanNeumann48217520.Algebra

namespace OpenHN.FiniteElimination

open Lean.Grind
open Lean.Grind.AddCommGroup
open Lean.Grind.AddCommMonoid
open Lean.Grind.Semiring (pow_zero pow_succ)

universe u

/-- An additive endomorphism, with multiplication given by composition. -/
structure End (A : Type u) [AddCommGroup A] where
  toFun : A → A
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y

namespace End

variable {A : Type u} [AddCommGroup A]

instance : CoeFun (End A) (fun _ => A → A) := ⟨toFun⟩

@[ext] theorem ext {f g : End A} (same : ∀ a, f a = g a) : f = g := by
  cases f
  cases g
  congr
  exact funext same

theorem map_zero (f : End A) : f 0 = 0 := by
  have eq := f.map_add 0 0
  rw [add_zero] at eq
  exact ((add_left_inj (f 0)).mp ((zero_add (f 0)).trans eq)).symm

theorem map_neg (f : End A) (x : A) : f (-x) = -(f x) := by
  apply (add_left_inj (f x)).mp
  rw [← f.map_add, neg_add_cancel, map_zero, neg_add_cancel]

theorem map_sub (f : End A) (x y : A) : f (x - y) = f x - f y := by
  simp only [sub_eq_add_neg, f.map_add, map_neg]

private def zero : End A := ⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩
private def one : End A := ⟨id, fun _ _ => rfl⟩

private def add (f g : End A) : End A :=
  ⟨fun x => f x + g x, by
    intro x y
    change f (x + y) + g (x + y) = f x + g x + (f y + g y)
    rw [f.map_add, g.map_add]
    simp only [add_assoc, add_left_comm (f y) (g x)]⟩

private def neg (f : End A) : End A :=
  ⟨fun x => -(f x), fun x y => by change -(f (x + y)) = _; rw [f.map_add, neg_add]⟩

private def mul (f g : End A) : End A :=
  ⟨fun x => f (g x), fun x y => by change f (g (x + y)) = _; rw [g.map_add, f.map_add]⟩

private def nMul : Nat → End A → End A
  | 0, _ => zero
  | n + 1, f => add (nMul n f) f

private def zMul : Int → End A → End A
  | .ofNat n, f => nMul n f
  | .negSucc n, f => neg (nMul (n + 1) f)

private def pow (f : End A) : Nat → End A
  | 0 => one
  | n + 1 => mul (pow f n) f

private theorem zMul_neg (n : Int) (f : End A) : zMul (-n) f = neg (zMul n f) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact ext fun _ => neg_zero.symm
    | succ => rfl
  | negSucc n => exact ext fun _ => (neg_neg _).symm

private theorem nMul_factor (n : Nat) (f : End A) : nMul n f = mul (nMul n one) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (nMul n f) f = mul (add (nMul n one) one) f
    rw [ih]
    rfl

instance : Ring (End A) where
  add := add
  mul := mul
  neg := neg
  sub f g := add f (neg g)
  natCast := ⟨fun n => nMul n one⟩
  ofNat n := ⟨nMul n one⟩
  nsmul := ⟨nMul⟩
  npow := ⟨pow⟩
  intCast := ⟨fun n => zMul n one⟩
  zsmul := ⟨zMul⟩
  add_zero f := ext fun x => add_zero (f x)
  add_comm f g := ext fun x => add_comm (f x) (g x)
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  mul_assoc _ _ _ := rfl
  mul_one f := ext fun x => congrArg f (zero_add x)
  one_mul f := ext fun x => zero_add (f x)
  left_distrib f g h := ext fun x => f.map_add (g x) (h x)
  right_distrib _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero f := ext fun _ => map_zero f
  pow_zero _ := ext fun x => (zero_add x).symm
  pow_succ _ _ := rfl
  ofNat_succ n := ext fun x => congrArg (fun y => nMul n one x + y) (zero_add x).symm
  nsmul_eq_natCast_mul := nMul_factor
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul := zMul_neg
  intCast_neg n := zMul_neg n one

theorem apply_zero (x : A) : (0 : End A) x = 0 := rfl
theorem apply_one (x : A) : (1 : End A) x = x := zero_add x
theorem apply_add (f g : End A) (x : A) : (f + g) x = f x + g x := rfl
theorem apply_mul (f g : End A) (x : A) : (f * g) x = f (g x) := rfl
theorem apply_neg (f : End A) (x : A) : (-f) x = -(f x) := rfl

private theorem apply_pow_two (f : End A) (x : A) : (f ^ (2 : Nat)) x = f (f x) := by
  rw [pow_succ f 1, pow_succ f 0, pow_zero]
  simp only [apply_mul, apply_one]

private theorem apply_pow_three (f : End A) (x : A) : (f ^ (3 : Nat)) x = f (f (f x)) := by
  simp only [pow_succ f 2, apply_mul, apply_pow_two]

private theorem apply_pow_four (f : End A) (x : A) : (f ^ (4 : Nat)) x = f (f (f (f x))) := by
  simp only [pow_succ f 3, apply_mul, apply_pow_three]

theorem mul_right_injective (f : End A) (onto : Function.Surjective f) :
    Function.Injective fun g : End A => g * f := by
  intro g h same
  ext x
  obtain ⟨y, rfl⟩ := onto x
  exact congrArg (fun q : End A => q y) same

theorem mul_left_injective (f : End A) (inj : Function.Injective f) :
    Function.Injective fun g : End A => f * g := by
  intro g h same
  ext x
  exact inj (congrArg (fun q : End A => q x) same)

end End

variable {A : Type u} [AddCommGroup A]

/-- Extract the three variable coefficients from the frozen candidate law. -/
theorem abelian_coefficients_of_candidate (f g : End A) (k : A)
    (h : candidate (fun x y => f x - g y + k)) :
    (g ^ (2 : Nat) * f = g * f * g * f * g) ∧
    (f + g * f * g * f ^ (2 : Nat) = g * f * g ^ (2 : Nat) + g ^ (3 : Nat)) ∧
    (-(g * f ^ (4 : Nat)) + g * f ^ (3 : Nat) * g + g * f ^ (2 : Nat) * g = 1) := by
  let X := -(g * f ^ (4 : Nat)) + g * f ^ (3 : Nat) * g + g * f ^ (2 : Nat) * g
  let Y₁ := f + g * f * g * f ^ (2 : Nat)
  let Y₂ := g * f * g ^ (2 : Nat) + g ^ (3 : Nat)
  let Z₁ := g ^ (2 : Nat) * f
  let Z₂ := g * f * g * f * g
  let K := -(g (f (f (f k)))) - g (f (f k)) + g (f (g (f k))) + g (f (g k)) - g (f k) +
    g (g k) - g k + k
  have expanded (x y z : A) : x = X x + (Y₁ y - Y₂ y) + (Z₁ z - Z₂ z) + K := by
    letI : Std.Associative (α := A) (· + ·) := ⟨add_assoc⟩
    letI : Std.Commutative (α := A) (· + ·) := ⟨add_comm⟩
    have eq := h x y z
    dsimp only at eq
    refine eq.trans ?_
    simp only [X, Y₁, Y₂, Z₁, Z₂, K, End.apply_mul, End.apply_add, End.apply_neg,
      End.apply_pow_two, End.apply_pow_three, End.apply_pow_four, sub_eq_add_neg,
      End.map_add, End.map_neg, neg_add, neg_neg]
    ac_rfl
  have zero : (0 : A) = K := by
    simpa only [End.map_zero, sub_self, zero_add] using expanded 0 0 0
  refine ⟨?_, ?_, ?_⟩
  · ext z
    have eq := expanded 0 0 z
    simp only [End.map_zero, sub_self, zero_add, ← zero, add_zero] at eq
    exact sub_eq_zero_iff.mp eq.symm
  · ext y
    have eq := expanded 0 y 0
    simp only [End.map_zero, sub_self, zero_add, ← zero, add_zero] at eq
    exact sub_eq_zero_iff.mp eq.symm
  · ext x
    have eq := expanded x 0 0
    simp only [End.map_zero, sub_self, ← zero, add_zero] at eq
    exact eq.symm.trans (End.apply_one x).symm

/-- The affine twists of the candidate law on an additive commutative group
are both the identity, regardless of the size of the group. -/
theorem maps_eq_one_of_abelian_affine (f g : End A) (k : A)
    (fOnto : Function.Surjective f) (gOnto : Function.Surjective g) (gInj : Function.Injective g)
    (h : candidate (fun x y => f x - g y + k)) : f = 1 ∧ g = 1 := by
  obtain ⟨z, y, x⟩ := abelian_coefficients_of_candidate f g k h
  exact candidate_abelian_maps_unrestricted f g (f.mul_right_injective fOnto)
    (g.mul_right_injective gOnto) (g.mul_left_injective gInj) z y x

/-- The frozen implication for affine operations on any additive commutative group
under the stated surjectivity and injectivity hypotheses. -/
theorem reference_of_abelian_affine (f g : End A) (k : A)
    (fOnto : Function.Surjective f) (gOnto : Function.Surjective g) (gInj : Function.Injective g)
    (h : candidate (fun x y => f x - g y + k)) : reference (fun x y => f x - g y + k) := by
  obtain ⟨hf, hg⟩ := maps_eq_one_of_abelian_affine f g k fOnto gOnto gInj h
  apply reference_of_constant_square h k
  intro t
  simp only [hf, hg, End.apply_one, sub_self, zero_add]

theorem reference_of_abelian_affine_with_period (f g : End A) (k : A)
    (fOnto : Function.Surjective f) (gOnto : Function.Surjective g) (gInj : Function.Injective g)
    (period : ∃ n : Nat, n > 0 ∧ (f * g) ^ n = 1)
    (h : candidate (fun x y => f x - g y + k)) :
    reference (fun x y => f x - g y + k) := by
  obtain ⟨z, y, x⟩ := abelian_coefficients_of_candidate f g k h
  obtain ⟨hf, hg⟩ := candidate_abelian_maps f g (f.mul_right_injective fOnto)
    (g.mul_right_injective gOnto) (g.mul_left_injective gInj) period z y x
  apply reference_of_constant_square h k
  intro t
  simp only [hf, hg, End.apply_one, sub_self, zero_add]

end OpenHN.FiniteElimination

auditProof OpenHN.FiniteElimination.abelian_coefficients_of_candidate
auditProof OpenHN.FiniteElimination.maps_eq_one_of_abelian_affine
auditProof OpenHN.FiniteElimination.reference_of_abelian_affine_with_period

auditProof OpenHN.FiniteElimination.reference_of_abelian_affine
