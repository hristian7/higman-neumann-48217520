import equational_theories.ManuallyProved.HigmanNeumann48217520.CenterDefs
import equational_theories.ManuallyProved.HigmanNeumann48217520.CenterLift
import equational_theories.ManuallyProved.HigmanNeumann48217520.GroupForm
import equational_theories.ManuallyProved.HigmanNeumann48217520.Isotope
import Mathlib.Tactic.Group

namespace OpenHN

variable {G : Type*} [Group G]

private def innerOp (u v w x y : G) : G := u * x * v * y⁻¹ * w

private def innerK (u v w y : G) : G := v * y⁻¹ * (w * v⁻¹ * w⁻¹ * u * u) * y * v

private def innerL (u v w y : G) : G := u * y * v * w⁻¹ * u

private def innerR (u v w c y : G) : G :=
  w * v * y⁻¹ * w * v⁻¹ * c⁻¹ * u⁻¹ * u⁻¹ * w

-- Freeze x at 1. Only the displayed conjugation varies with z.
private theorem inner_word (u v w : G) (h : candidate (innerOp u v w)) :
    ∃ c : G, ∀ y z : G, 1 =
      innerL u v w y * (z * innerK u v w y * z⁻¹) * innerR u v w c y := by
  let op := innerOp u v w
  let c := op (op 1 1) 1
  refine ⟨c, fun y z => ?_⟩
  calc
    1 = op y (op (op c (op (op y z) y)) (op z y)) := h 1 y z
    _ = _ := by
      dsimp only [op, innerOp, innerL, innerK, innerR]
      simp only [mul_inv_rev, inv_inv, mul_assoc]

private theorem conj_identity_of_invariant (t : G) (h : ∀ x : G, x * t * x⁻¹ = t) :
    MulAut.conj t = 1 := by
  ext x
  change t * x * t⁻¹ = x
  calc
    t * x * t⁻¹ = (x * t * x⁻¹) * x * t⁻¹ := by rw [h]
    _ = x := by group

-- Once K vanishes in a quotient, the remaining y dependence gives two
-- central elements. Use conjugation to discard both central elements.
private theorem inner_finish (u v w c : G)
    (hk : ∀ y : G, innerK u v w y = 1)
    (hl : ∀ y : G, innerL u v w y * innerR u v w c y = 1) :
    MulAut.conj v = 1 := by
  let t := w * v⁻¹ * w⁻¹ * u * u
  let d := v * w⁻¹ * u * w * v
  have ht : MulAut.conj t = 1 := by
    apply conj_identity_of_invariant
    intro x
    calc
      x * t * x⁻¹ = v⁻¹ * innerK u v w x⁻¹ * v⁻¹ := by dsimp only [innerK, t]; group
      _ = v⁻¹ * innerK u v w 1 * v⁻¹ := by rw [hk, hk]
      _ = t := by dsimp only [innerK, t]; group
  have hd : MulAut.conj d = 1 := by
    apply conj_identity_of_invariant
    intro x
    let tail := w * v⁻¹ * c⁻¹ * u⁻¹ * u⁻¹ * w
    calc
      x * d * x⁻¹ = u⁻¹ * (innerL u v w x * innerR u v w c x) * tail⁻¹ := by
        dsimp only [d, innerL, innerR, tail]; group
      _ = u⁻¹ * (innerL u v w 1 * innerR u v w c 1) * tail⁻¹ := by rw [hl, hl]
      _ = d := by dsimp only [d, innerL, innerR, tail]; group
  let U := MulAut.conj u
  let V := MulAut.conj v
  let W := MulAut.conj w
  have cT : W * V⁻¹ * W⁻¹ * U * U = 1 := by
    simpa only [t, map_mul, map_inv, U, V, W] using ht
  have cD : V * W⁻¹ * U * W * V = 1 := by
    simpa only [d, map_mul, map_inv, U, V, W] using hd
  have vt : v * t * v = 1 := by simpa [innerK, t] using hk 1
  have vv : V * V = 1 := by
    have e := congrArg (MulAut.conj : G →* MulAut G) vt
    simpa only [map_mul, ht, mul_one, map_one, V] using e
  have vi : V⁻¹ = V := by
    calc
      V⁻¹ = V⁻¹ * (V * V) := by rw [vv, mul_one]
      _ = V := by group
  have u1 : U = 1 := by
    calc
      U = W * V⁻¹ * (V * W⁻¹ * U * W * V) * V⁻¹ * W⁻¹ := by group
      _ = W * (V * V) * W⁻¹ := by rw [cD, vi]; group
      _ = 1 := by rw [vv]; group
  change V = 1
  calc
    V = W⁻¹ * (W * V⁻¹ * W⁻¹ * U * U)⁻¹ * W := by rw [u1]; group
    _ = 1 := by rw [cT]; group

theorem inner_maps_agree_mod_center (a b k : G)
    (h : candidate (twisted (MulAut.conj a) (MulAut.conj b) k)) :
    quotientCenterAut (MulAut.conj a) = quotientCenterAut (MulAut.conj b) := by
  let u := a
  let v := a⁻¹ * b
  let w := b⁻¹ * k
  have rep : twisted (MulAut.conj a) (MulAut.conj b) k = innerOp u v w := by
    funext x y
    change (a * x * a⁻¹) * (b * y * b⁻¹)⁻¹ * k = _
    dsimp only [innerOp, u, v, w]
    group
  rw [rep] at h
  obtain ⟨c, word⟩ := inner_word u v w h
  let q := centerProjection G
  have qsurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have qK (y : G) : q (innerK u v w y) = 1 := by
    apply (QuotientGroup.eq_one_iff _).2
    apply Subgroup.mem_center_iff.mpr
    intro z
    have frame := (word y z).symm.trans (word y 1)
    simp only [one_mul, inv_one, mul_one] at frame
    have invt := mul_left_cancel (mul_right_cancel frame)
    calc
      z * innerK u v w y = (z * innerK u v w y * z⁻¹) * z := by group
      _ = _ := by rw [invt]
  have kq (y : G ⧸ Subgroup.center G) : innerK (q u) (q v) (q w) y = 1 := by
    obtain ⟨x, rfl⟩ := qsurj y
    simpa only [innerK, map_mul, map_inv] using qK x
  have lq (y : G ⧸ Subgroup.center G) :
      innerL (q u) (q v) (q w) y * innerR (q u) (q v) (q w) (q c) y = 1 := by
    obtain ⟨x, rfl⟩ := qsurj y
    have e := congrArg q (word x 1).symm
    simp only [one_mul, inv_one, mul_one, map_mul, qK, map_one] at e
    simpa only [innerL, innerR, map_mul, map_inv] using e
  have hv := inner_finish (q u) (q v) (q w) (q c) kq lq
  have eq : MulAut.conj (q a) = MulAut.conj (q b) := by
    calc
      MulAut.conj (q a) = MulAut.conj (q a) * MulAut.conj (q v) := by rw [hv, mul_one]
      _ = MulAut.conj (q b) := by rw [← map_mul, ← map_mul]; simp [v]
  ext y
  obtain ⟨x, rfl⟩ := qsurj y
  change q (a * x * a⁻¹) = q (b * x * b⁻¹)
  simpa only [map_mul, map_inv] using
    (show q a * q x * (q a)⁻¹ = q b * q x * (q b)⁻¹ from DFunLike.congr_fun eq (q x))

end OpenHN
