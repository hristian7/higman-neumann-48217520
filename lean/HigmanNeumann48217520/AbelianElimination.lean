import Lean
import equational_theories.ManuallyProved.HigmanNeumann48217520.AuditPolicy

namespace OpenHN.FiniteElimination

open Lean.Grind
open Lean.Grind.Semiring hiding add_assoc add_comm
open Lean.Grind.AddCommGroup

universe u

variable {R : Type u} [Ring R]

private theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  simp only [Ring.sub_eq_add_neg, right_distrib, Ring.neg_mul]

private theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  simp only [Ring.sub_eq_add_neg, left_distrib, Ring.mul_neg]

private theorem move_power (a b c : R) (move : a * b = c * a) (n : Nat) :
    a * b ^ n = c ^ n * a := by
  induction n with
  | zero => simp only [pow_zero, mul_one, one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a, ih, mul_assoc, move, mul_assoc]

private theorem skew_power (t s : R) (move : t * s = s ^ (2 : Nat) * t) (n : Nat) :
    t ^ n * s = s ^ ((2 : Nat) ^ n) * t ^ n := by
  induction n with
  | zero => simp only [pow_zero, pow_one, one_mul, mul_one]
  | succ n ih =>
    calc
      t ^ (n + 1) * s = t ^ n * (t * s) := by rw [pow_succ, mul_assoc]
      _ = (t ^ n * s ^ (2 : Nat)) * t := by rw [move, mul_assoc]
      _ = (s ^ ((2 : Nat) ^ n) * s ^ ((2 : Nat) ^ n)) * (t ^ n * t) := by
        rw [move_power _ _ _ ih 2, pow_two, mul_assoc]
      _ = s ^ ((2 : Nat) ^ (n + 1)) * t ^ (n + 1) := by
        rw [← pow_add, Nat.pow_succ, Nat.mul_two, pow_succ t]

private theorem pow_comm (s : R) (m n : Nat) : s ^ m * s ^ n = s ^ n * s ^ m := by
  rw [← pow_add, ← pow_add, Nat.add_comm]

private theorem pow_sub_comm (s : R) (m n : Nat) :
    s ^ m * (s ^ n - s) = (s ^ n - s) * s ^ m := by
  rw [mul_sub, sub_mul, pow_comm s m n]
  congr 1
  simpa only [pow_one] using pow_comm s m 1

/-- If the sum of two skew operators commutes with `s`, the two summands have
annihilators given by the difference of their conjugating powers. -/
private theorem eliminate_sum (s a b : R) (m n : Nat)
    (aMove : a * s = s ^ m * a) (bMove : b * s = s ^ n * b)
    (sumMove : (a + b) * s = s * (a + b)) :
    ((s ^ m - s) * (s ^ m - s ^ n)) * a = 0 ∧
    ((s ^ n - s) * (s ^ m - s ^ n)) * b = 0 := by
  have first : (s ^ m - s) * a + (s ^ n - s) * b = 0 := by
    simp only [sub_mul]
    simp only [right_distrib, left_distrib, aMove, bMove] at sumMove
    grind
  have next := congrArg (fun x => x * s) first
  simp only [right_distrib, mul_assoc, aMove, bMove, zero_mul] at next
  have scaled (k : Nat) := congrArg (fun x => s ^ k * x) first
  simp only [left_distrib, ← mul_assoc (s ^ _), pow_sub_comm, mul_assoc] at scaled
  constructor
  · specialize scaled n
    simp only [mul_sub, sub_mul, mul_assoc] at next scaled ⊢
    grind
  · specialize scaled m
    simp only [mul_sub, sub_mul, mul_assoc] at next scaled ⊢
    grind

private theorem cancel_right {r s : R} (inj : Function.Injective fun x => x * s)
    (zero : r * s = 0) : r = 0 :=
  inj (zero.trans (zero_mul s).symm)

/-- The candidate's abelian `y` and `z` coefficients force a polynomial
annihilator for `s = F ∘ G`. Multiplication need not be commutative. -/
theorem candidate_abelian_annihilator (s t : R)
    (sRight : Function.Injective fun x => x * s)
    (tRight : Function.Injective fun x => x * t)
    (move : t * s = s ^ (2 : Nat) * t)
    (y : t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat) = s + s ^ (5 : Nat)) :
    (s - 1) * (s ^ (8 : Nat) - 1) = 0 := by
  have aMove : t ^ (4 : Nat) * s = s ^ (16 : Nat) * t ^ (4 : Nat) :=
    skew_power t s move 4
  have bMove : (s ^ (2 : Nat) * t ^ (3 : Nat)) * s =
      s ^ (8 : Nat) * (s ^ (2 : Nat) * t ^ (3 : Nat)) := by
    rw [mul_assoc, skew_power t s move 3, ← mul_assoc, pow_comm s 2 8, mul_assoc]
  have yMove : (t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat)) * s =
      s * (t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat)) := by
    rw [y, right_distrib, left_distrib]
    congr 1
    simpa only [pow_one] using pow_comm s 5 1
  have rightPow {a : R} (injective : Function.Injective fun x => x * a) (n : Nat) :
      Function.Injective fun x => x * a ^ n := by
    induction n with
    | zero =>
      intro x x' same
      simpa only [pow_zero, mul_one] using same
    | succ n ih =>
      intro x x' same
      simp only [pow_succ, ← mul_assoc] at same
      exact ih (injective same)
  obtain ⟨atA, atB⟩ := eliminate_sum s _ _ 16 8 aMove bMove yMove
  have p : (s ^ (16 : Nat) - s) * (s ^ (16 : Nat) - s ^ (8 : Nat)) = 0 :=
    cancel_right (rightPow tRight 4) atA
  have q : (s ^ (8 : Nat) - s) * (s ^ (16 : Nat) - s ^ (8 : Nat)) = 0 := by
    rw [← mul_assoc] at atB
    exact cancel_right (rightPow sRight 2) (cancel_right (rightPow tRight 3) atB)
  have factor8 : s ^ (16 : Nat) - s ^ (8 : Nat) = (s ^ (8 : Nat) - 1) * s ^ (8 : Nat) := by
    rw [sub_mul, one_mul, ← pow_add]
  have factor15 : s ^ (16 : Nat) - s = (s ^ (15 : Nat) - 1) * s := by
    rw [sub_mul, one_mul, ← pow_succ s 15]
  have factor7 : s ^ (8 : Nat) - s = (s ^ (7 : Nat) - 1) * s := by
    rw [sub_mul, one_mul, ← pow_succ s 7]
  have swap : s * (s ^ (8 : Nat) - 1) = (s ^ (8 : Nat) - 1) * s := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    congr 1
    simpa only [pow_one] using pow_comm s 1 8
  have unfactor {k : R} (eq : (k * s) * ((s ^ (8 : Nat) - 1) * s ^ (8 : Nat)) = 0) :
      k * (s ^ (8 : Nat) - 1) = 0 := by
    rw [← mul_assoc, mul_assoc k s, swap, ← mul_assoc k] at eq
    exact cancel_right sRight (cancel_right (rightPow sRight 8) eq)
  rw [factor15, factor8] at p
  rw [factor7, factor8] at q
  have p' := unfactor p
  have q' := unfactor q
  have qSquare : (s ^ (14 : Nat) - 1) * (s ^ (8 : Nat) - 1) = 0 := by
    have expanded : s ^ (14 : Nat) - 1 = (s ^ (7 : Nat) + 1) * (s ^ (7 : Nat) - 1) := by
      simp only [right_distrib, mul_sub, one_mul, mul_one, ← pow_add]
      grind
    rw [expanded, mul_assoc, q', mul_zero]
  have delta : s ^ (15 : Nat) - 1 = s * (s ^ (14 : Nat) - 1) + (s - 1) := by
    simp only [mul_sub, mul_one]
    have power : s * s ^ (14 : Nat) = s ^ (15 : Nat) := by
      simpa only [pow_one] using (pow_add s 1 14).symm
    rw [power]
    grind
  rw [delta, right_distrib, mul_assoc, qSquare, mul_zero, Lean.Grind.AddCommMonoid.zero_add] at p'
  exact p'

private theorem pow_mul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

private theorem odd_square_mod_eight (n : Nat) (odd : n % 2 = 1) :
    ∃ m, 8 * m + 1 = n * n := by
  have remainder : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have square : (n * n) % 8 = 1 := by
    rw [Nat.mul_mod]
    rcases remainder with h | h | h | h <;> simp only [h] <;> decide
  refine ⟨(n * n) / 8, ?_⟩
  have divide := Nat.mod_add_div (n * n) 8
  omega

private theorem operators_of_square_zero (s t : R)
    (dRight : (s - 1) * s = s - 1)
    (move : t * s = s ^ (2 : Nat) * t)
    (y : t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat) = s + s ^ (5 : Nat))
    (x : (s ^ (12 : Nat) - 1) * t ^ (3 : Nat) + s ^ (14 : Nat) * t ^ (2 : Nat) -
      s ^ (15 : Nat) = 0) : s = 1 ∧ t = 1 := by
  let d := s - 1
  have dLeft : s * d = d := by
    change s * (s - 1) = d
    rw [mul_sub, mul_one]
    change (s - 1) * s = d at dRight
    rwa [sub_mul, one_mul] at dRight
  have dRightPow (j : Nat) : d * s ^ j = d := by
    induction j with
    | zero => rw [pow_zero, mul_one]
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, dRight]
  have dLeftPow (j : Nat) : s ^ j * d = d := by
    induction j with
    | zero => rw [pow_zero, one_mul]
    | succ j ih => rw [pow_succ, mul_assoc, dLeft, ih]
  have dT2 : d * t ^ (2 : Nat) = d := by
    apply sub_eq_zero_iff.mp
    simpa only [left_distrib, mul_sub, ← mul_assoc d, dRightPow, mul_one,
      sub_self, zero_mul, mul_zero, Lean.Grind.AddCommMonoid.zero_add] using
      congrArg (fun r => d * r) x
  have dT3 : d * t ^ (3 : Nat) = d * t := by rw [pow_succ t 2, ← mul_assoc, dT2]
  have dT4 : d * t ^ (4 : Nat) = d := by
    rw [show (4 : Nat) = 2 + 2 from rfl, pow_add, ← mul_assoc, dT2, dT2]
  have dT : d * t = d := by
    have eq := congrArg (fun r => d * r) y
    simp only [left_distrib, ← mul_assoc d, dRightPow, dT3, dT4] at eq
    grind
  have Td : t * d = d + d := by
    calc
      t * d = t * s - t := by simp only [d, mul_sub, mul_one]
      _ = (s ^ (2 : Nat) - 1) * t := by rw [move, sub_mul, one_mul]
      _ = (s * d + d) * t := by
        congr 1
        simp only [d, pow_two, mul_sub, mul_one]
        grind
      _ = d + d := by rw [dLeft, right_distrib, dT]
  let d2 := d + d
  let d4 := d2 + d2
  let d8 := d4 + d4
  let d16 := d8 + d8
  have T2d : t ^ (2 : Nat) * d = d4 := by
    rw [pow_two, mul_assoc, Td, left_distrib, Td]
  have T3d : t ^ (3 : Nat) * d = d8 := by
    rw [pow_succ t 2, mul_assoc, Td, left_distrib, T2d]
  have T4d : t ^ (4 : Nat) * d = d16 := by
    rw [pow_succ t 3, mul_assoc, Td, left_distrib, T3d]
  have fix4 (j : Nat) : s ^ j * d4 = d4 := by
    simp only [d4, d2, left_distrib, dLeftPow]
  have fix8 (j : Nat) : s ^ j * d8 = d8 := by
    simp only [d8, left_distrib, fix4]
  have d4eq : d4 = d := by
    apply sub_eq_zero_iff.mp
    simpa only [sub_mul, right_distrib, mul_assoc, T3d, T2d, fix8, fix4, dLeftPow, one_mul,
      sub_self, Lean.Grind.AddCommMonoid.zero_add, zero_mul] using congrArg (fun r => r * d) x
  have d8eq : d8 = d2 := by simp only [d8, d4eq, d2]
  have d16eq : d16 = d4 := by simp only [d16, d8eq, d4]
  have rightY : d16 + d8 = d2 := by
    simpa only [right_distrib, mul_assoc, T4d, T3d, fix8, dLeftPow, dLeft, d2] using
      congrArg (fun r => r * d) y
  have zero : d = 0 := by
    rw [d16eq, d8eq, d4eq] at rightY
    exact (add_left_inj d2).mp (rightY.trans (Lean.Grind.AddCommMonoid.zero_add d2).symm)
  have sOne : s = 1 := sub_eq_zero_iff.mp zero
  refine ⟨sOne, ?_⟩
  subst s
  simp only [one_pow, sub_self, zero_mul, Lean.Grind.AddCommMonoid.zero_add, one_mul] at x y
  have tTwo : t ^ (2 : Nat) = 1 := sub_eq_zero_iff.mp x
  have tThree : t ^ (3 : Nat) = t := by rw [pow_succ t 2, tTwo, one_mul]
  have tFour : t ^ (4 : Nat) = 1 := by rw [pow_succ t 3, tThree, ← pow_two, tTwo]
  rw [tFour, tThree] at y
  grind

/-- The normalized abelian coefficient equations force both operators to
be the identity when `s` has an odd period, as it does for the finite case. -/
theorem candidate_abelian_operators (s t : R)
    (sRight : Function.Injective fun x => x * s)
    (tRight : Function.Injective fun x => x * t)
    (period : ∃ n : Nat, n % 2 = 1 ∧ s ^ n = 1)
    (move : t * s = s ^ (2 : Nat) * t)
    (y : t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat) = s + s ^ (5 : Nat))
    (x : (s ^ (12 : Nat) - 1) * t ^ (3 : Nat) + s ^ (14 : Nat) * t ^ (2 : Nat) -
      s ^ (15 : Nat) = 0) : s = 1 ∧ t = 1 := by
  have ann := candidate_abelian_annihilator s t sRight tRight move y
  let d := s - 1
  have dEight : d * s ^ (8 : Nat) = d := by
    apply sub_eq_zero_iff.mp
    simpa only [d, mul_sub, mul_one] using ann
  have dCycles (n : Nat) : d * (s ^ (8 : Nat)) ^ n = d := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, dEight]
  obtain ⟨n, hn, period⟩ := period
  obtain ⟨m, hm⟩ := odd_square_mod_eight n hn
  have dRight : d * s = d := by
    calc
      d * s = (d * (s ^ (8 : Nat)) ^ m) * s := by rw [dCycles]
      _ = d * s ^ (n * n) := by rw [mul_assoc, ← pow_mul, ← pow_succ, hm]
      _ = d := by rw [pow_mul, period, one_pow, mul_one]
  exact operators_of_square_zero s t dRight move y x

/-- Skew conjugacy removes the period hypothesis from the abelian elimination. -/
theorem candidate_abelian_operators_unrestricted (s t : R)
    (sRight : Function.Injective fun x => x * s)
    (tRight : Function.Injective fun x => x * t)
    (tLeft : Function.Injective fun x => t * x)
    (move : t * s = s ^ (2 : Nat) * t)
    (y : t ^ (4 : Nat) + s ^ (2 : Nat) * t ^ (3 : Nat) = s + s ^ (5 : Nat))
    (x : (s ^ (12 : Nat) - 1) * t ^ (3 : Nat) + s ^ (14 : Nat) * t ^ (2 : Nat) -
      s ^ (15 : Nat) = 0) : s = 1 ∧ t = 1 := by
  have ann := candidate_abelian_annihilator s t sRight tRight move y
  have factor (n : Nat) : ∃ q : R, s ^ n - 1 = q * (s - 1) := by
    induction n with
    | zero => exact ⟨0, by rw [pow_zero, sub_self, zero_mul]⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨s ^ n + q, ?_⟩
      rw [pow_succ, right_distrib, mul_sub, mul_one, ← hq]
      grind
  have highSquare : (s ^ (8 : Nat) - 1) * (s ^ (8 : Nat) - 1) = 0 := by
    obtain ⟨q, hq⟩ := factor 8
    calc
      _ = (q * (s - 1)) * (s ^ (8 : Nat) - 1) :=
        congrArg (fun r => r * (s ^ (8 : Nat) - 1)) hq
      _ = 0 := by rw [mul_assoc, ann, mul_zero]
  have skew : t ^ (3 : Nat) * (s - 1) = (s ^ (8 : Nat) - 1) * t ^ (3 : Nat) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, skew_power t s move 3]
  have tPowLeft (n : Nat) : Function.Injective fun r => t ^ n * r := by
    induction n with
    | zero =>
      intro a b same
      simpa only [pow_zero, one_mul] using same
    | succ n ih =>
      intro a b same
      simp only [pow_succ, mul_assoc] at same
      exact tLeft (ih same)
  have square : (s - 1) * (s - 1) = 0 := by
    apply tPowLeft 3
    change t ^ (3 : Nat) * ((s - 1) * (s - 1)) = t ^ (3 : Nat) * 0
    rw [← mul_assoc, skew, mul_assoc, skew, ← mul_assoc, highSquare, zero_mul, mul_zero]
  apply operators_of_square_zero s t _ move y x
  exact sub_eq_zero_iff.mp (by simpa only [mul_sub, mul_one] using square)

/-- An operator-level statement using the three coefficients of the original
abelian candidate expansion, before normalization. -/
theorem candidate_abelian_maps_unrestricted (f g : R)
    (fRight : Function.Injective fun x => x * f)
    (gRight : Function.Injective fun x => x * g)
    (gLeft : Function.Injective fun x => g * x)
    (z : g ^ (2 : Nat) * f = g * f * g * f * g)
    (y : f + g * f * g * f ^ (2 : Nat) = g * f * g ^ (2 : Nat) + g ^ (3 : Nat))
    (x : -(g * f ^ (4 : Nat)) + g * f ^ (3 : Nat) * g + g * f ^ (2 : Nat) * g = 1) :
    f = 1 ∧ g = 1 := by
  let s := f * g
  have gf : g * f = s ^ (2 : Nat) := by
    apply gLeft
    calc
      g * (g * f) = g ^ (2 : Nat) * f := by rw [pow_two, mul_assoc]
      _ = g * f * g * f * g := z
      _ = g * s ^ (2 : Nat) := by simp only [s, pow_two, mul_assoc]
  have move : g * s = s ^ (2 : Nat) * g := by
    calc
      g * s = (g * f) * g := (mul_assoc g f g).symm
      _ = s ^ (2 : Nat) * g := by rw [gf]
  have g2s : g ^ (2 : Nat) * s = s ^ (4 : Nat) * g ^ (2 : Nat) :=
    skew_power g s move 2
  have g2f : g ^ (2 : Nat) * f = s ^ (4 : Nat) * g := by
    rw [pow_two, mul_assoc, gf, move_power _ _ _ move 2, ← pow_mul]
  have g3f : g ^ (3 : Nat) * f = s ^ (8 : Nat) * g ^ (2 : Nat) := by
    rw [pow_succ g 2, mul_assoc, gf, move_power _ _ _ g2s 2, ← pow_mul]
  have g3f2 : g ^ (3 : Nat) * f ^ (2 : Nat) = s ^ (12 : Nat) * g := by
    rw [pow_two f, ← mul_assoc, g3f, mul_assoc, g2f, ← mul_assoc, ← pow_add]
  have g3f3 : g ^ (3 : Nat) * f ^ (3 : Nat) = s ^ (14 : Nat) := by
    rw [pow_succ f 2, ← mul_assoc, g3f2, mul_assoc, gf, ← pow_add]
  have yLeft : (g * f * g * f ^ (2 : Nat)) * g = s ^ (5 : Nat) := by
    calc
      _ = (g * f) * (g * f) * s := by simp only [s, pow_two, mul_assoc]
      _ = _ := by rw [gf, ← pow_add, ← pow_succ]
  have yRight : (g * f * g ^ (2 : Nat)) * g = s ^ (2 : Nat) * g ^ (3 : Nat) := by
    rw [gf, mul_assoc, ← pow_succ g 2]
  have Y : g ^ (4 : Nat) + s ^ (2 : Nat) * g ^ (3 : Nat) = s + s ^ (5 : Nat) := by
    have lifted := congrArg (fun r => r * g) y
    simp only [right_distrib, yLeft, yRight, ← pow_succ g 3] at lifted
    exact (Lean.Grind.AddCommMonoid.add_comm _ _).trans lifted.symm
  have xFirst : g ^ (3 : Nat) * f ^ (4 : Nat) * g = s ^ (15 : Nat) := by
    calc
      _ = (g ^ (3 : Nat) * f ^ (3 : Nat)) * s := by simp only [s, pow_succ f 3, mul_assoc]
      _ = _ := by rw [g3f3, ← pow_succ]
  have xSecond : g ^ (3 : Nat) * f ^ (3 : Nat) * g * g = s ^ (14 : Nat) * g ^ (2 : Nat) := by
    rw [g3f3, mul_assoc, ← pow_two]
  have xThird : g ^ (3 : Nat) * f ^ (2 : Nat) * g * g = s ^ (12 : Nat) * g ^ (3 : Nat) := by
    rw [g3f2, mul_assoc (s ^ (12 : Nat)) g g, mul_assoc (s ^ (12 : Nat)) (g * g) g,
      ← pow_two, ← pow_succ g 2]
  have X : (s ^ (12 : Nat) - 1) * g ^ (3 : Nat) +
      s ^ (14 : Nat) * g ^ (2 : Nat) - s ^ (15 : Nat) = 0 := by
    have lifted := congrArg (fun r => g ^ (2 : Nat) * r * g) x
    simp only [left_distrib, right_distrib, Ring.mul_neg, Ring.neg_mul, mul_one,
      ← mul_assoc (g ^ (2 : Nat)), ← pow_succ g 2, xFirst, xSecond, xThird] at lifted
    simp only [sub_mul, one_mul]
    grind
  have sRight : Function.Injective fun x => x * s := by
    intro a b same
    exact fRight (gRight (by simpa only [s, mul_assoc] using same))
  obtain ⟨sOne, gOne⟩ := candidate_abelian_operators_unrestricted s g sRight gRight gLeft move Y X
  change f * g = 1 at sOne
  rw [gOne, mul_one] at sOne
  exact ⟨sOne, gOne⟩

/-- The period-specific interface is retained for the finite replay. -/
theorem candidate_abelian_maps (f g : R)
    (fRight : Function.Injective fun x => x * f)
    (gRight : Function.Injective fun x => x * g)
    (gLeft : Function.Injective fun x => g * x)
    (_finitePeriod : ∃ n : Nat, n > 0 ∧ (f * g) ^ n = 1)
    (z : g ^ (2 : Nat) * f = g * f * g * f * g)
    (y : f + g * f * g * f ^ (2 : Nat) = g * f * g ^ (2 : Nat) + g ^ (3 : Nat))
    (x : -(g * f ^ (4 : Nat)) + g * f ^ (3 : Nat) * g + g * f ^ (2 : Nat) * g = 1) :
    f = 1 ∧ g = 1 :=
  candidate_abelian_maps_unrestricted f g fRight gRight gLeft z y x

end OpenHN.FiniteElimination

auditProof OpenHN.FiniteElimination.candidate_abelian_annihilator
auditProof OpenHN.FiniteElimination.candidate_abelian_operators
auditProof OpenHN.FiniteElimination.candidate_abelian_operators_unrestricted
auditProof OpenHN.FiniteElimination.candidate_abelian_maps_unrestricted
auditProof OpenHN.FiniteElimination.candidate_abelian_maps
