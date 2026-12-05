import equational_theories.ManuallyProved.HigmanNeumann48217520.CenterDefs
import Mathlib.Tactic.Group

namespace OpenHN

private def zMap {G : Type*} [Group G] (A B : MulAut G) : MulAut G :=
  B * B * A

private def wMap {G : Type*} [Group G] (A B : MulAut G) : MulAut G :=
  B * A * B * A * B

private def mWord {G : Type*} [Group G] (A B : MulAut G) (k y : G) : G :=
  ((B * B * B) y)⁻¹ * (B * B) k * ((B * A) k)⁻¹ *
    (B * A * B * A * A) y

private def nWord {G : Type*} [Group G] (A B : MulAut G) (k y : G) : G :=
  (B * A * B * A) k * ((B * A * B * B) y)⁻¹ * (B * A * B) k

private theorem expand_rhs {G : Type*} [Group G] (A B : MulAut G) (k x y z : G) :
    let op := twisted A B k
    op y (op (op (op (op x x) x) (op (op y z) y)) (op z y)) =
      A y * (B k)⁻¹ * zMap A B z * mWord A B k y * (wMap A B z)⁻¹ *
        nWord A B k y * ((B * A * A) (op (op x x) x))⁻¹ * k := by
  simp only [twisted, zMap, wMap, mWord, nWord, MulAut.mul_apply, map_mul, map_inv]
  group

private theorem third_var_conj {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) (y z : G) :
    zMap A B z = mWord A B k y * wMap A B z * (mWord A B k y)⁻¹ := by
  let x : G := 1
  have hz := ((h x y z).trans (expand_rhs A B k x y z)).symm.trans
    ((h x y 1).trans (expand_rhs A B k x y 1))
  simp only [map_one, inv_one, mul_one] at hz
  have eq : zMap A B z * mWord A B k y * (wMap A B z)⁻¹ = mWord A B k y := by
    have hc := mul_right_cancel (mul_right_cancel (mul_right_cancel hz))
    exact mul_left_cancel (a := A y * (B k)⁻¹) (by simpa only [mul_assoc] using hc)
  calc
    zMap A B z =
        (zMap A B z * mWord A B k y * (wMap A B z)⁻¹) *
          wMap A B z * (mWord A B k y)⁻¹ := by group
    _ = _ := by rw [eq]

private theorem middle_word_central {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) (y : G) :
    (mWord A B k 1)⁻¹ * mWord A B k y ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨z, rfl⟩ := (wMap A B).surjective g
  let m₁ := mWord A B k 1
  let m₂ := mWord A B k y
  let w := wMap A B z
  have eq : m₁ * w * m₁⁻¹ = m₂ * w * m₂⁻¹ :=
    (third_var_conj A B k h 1 z).symm.trans (third_var_conj A B k h y z)
  change w * (m₁⁻¹ * m₂) = (m₁⁻¹ * m₂) * w
  calc
    w * (m₁⁻¹ * m₂) = m₁⁻¹ * (m₁ * w * m₁⁻¹) * m₂ := by group
    _ = m₁⁻¹ * (m₂ * w * m₂⁻¹) * m₂ := by rw [eq]
    _ = _ := by group

private theorem middle_word_projected {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) (y : G) :
    centerProjection G (mWord A B k y) = centerProjection G (mWord A B k 1) := by
  let p := centerProjection G
  let m₁ := mWord A B k 1
  let m₂ := mWord A B k y
  have eq : p (m₁⁻¹ * m₂) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (middle_word_central A B k h y)
  rw [map_mul, map_inv] at eq
  change p m₂ = p m₁
  calc
    p m₂ = p m₁ * ((p m₁)⁻¹ * p m₂) := by group
    _ = _ := by rw [eq, mul_one]

private theorem second_var_word {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) (y : G) :
    A y * (B k)⁻¹ * mWord A B k y * nWord A B k y =
      (B k)⁻¹ * mWord A B k 1 * nWord A B k 1 := by
  let x : G := 1
  have hy := ((h x y 1).trans (expand_rhs A B k x y 1)).symm.trans
    ((h x 1 1).trans (expand_rhs A B k x 1 1))
  simp only [map_one, inv_one, mul_one, one_mul] at hy
  exact mul_right_cancel (mul_right_cancel hy)

private theorem innerAutomorphisms_normal {G : Type*} [Group G] :
    (MulAut.conj : G →* MulAut G).range.Normal := by
  constructor
  intro t ht f
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ht
  apply MonoidHom.mem_range.mpr
  refine ⟨f g, MulEquiv.ext fun x => ?_⟩
  simp only [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]

private instance {G : Type*} [Group G] :
    (MulAut.conj : G →* MulAut G).range.Normal :=
  innerAutomorphisms_normal

private abbrev outerProjection (G : Type*) [Group G] :=
  QuotientGroup.mk' (MulAut.conj : G →* MulAut G).range

private theorem outer_conj {G : Type*} [Group G] (a : G) :
    outerProjection G (MulAut.conj a) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.mpr ⟨a, rfl⟩)

private theorem three_relations_trivial {H : Type*} [Group H] (f b : H)
    (h₁ : b * f = (f * b) * (f * b))
    (h₂ : f * b * f * f = b * b)
    (h₃ : f = b * f * b * b) :
    f = 1 ∧ b = 1 := by
  let r := b⁻¹ * f
  have rsq : r * r = 1 := by
    apply mul_left_cancel (a := b * b)
    calc
      (b * b) * (r * r) = (b * f) * b⁻¹ * f := by dsimp [r]; group
      _ = ((f * b) * (f * b)) * b⁻¹ * f := by rw [h₁]
      _ = f * b * f * f := by group
      _ = (b * b) * 1 := by rw [h₂, mul_one]
  have rinv : r⁻¹ = r := by
    calc
      r⁻¹ = r⁻¹ * (r * r) := by rw [rsq, mul_one]
      _ = r := by group
  have r₃ : r = b * r * (b * b) := by
    calc
      r = b⁻¹ * f := rfl
      _ = b⁻¹ * (b * f * b * b) := congrArg (b⁻¹ * ·) h₃
      _ = _ := by dsimp [r]; group
  have rbr : r * b * r = (b * b)⁻¹ := by
    calc
      r * b * r = r * (b * r * (b * b)) * (b * b)⁻¹ := by group
      _ = _ := by rw [← r₃, rsq, one_mul]
  have fb : f * b = r * b⁻¹ := by
    calc
      f * b = b * r * b := by dsimp [r]; group
      _ = (r * r) * (b * r * b) := by rw [rsq, one_mul]
      _ = r * (r * b * r) * b := by group
      _ = _ := by rw [rbr]; group
  have rbir : r * b⁻¹ * r = b * b := by
    calc
      r * b⁻¹ * r = (r * b * r)⁻¹ := by simp only [mul_inv_rev, rinv, mul_assoc]
      _ = _ := by rw [rbr, inv_inv]
  have bf : b * f = b := by
    calc
      b * f = (f * b) * (f * b) := h₁
      _ = (r * b⁻¹ * r) * b⁻¹ := by rw [fb]; group
      _ = b := by rw [rbir]; group
  have hf : f = 1 := by
    apply mul_left_cancel (a := b)
    simpa only [mul_one] using bf
  have hb : b = 1 := by
    have bb : b = b * b := by simpa only [hf, one_mul, mul_one] using h₁
    exact mul_left_cancel (a := b) (by simpa only [mul_one] using bb.symm)
  exact ⟨hf, hb⟩

private theorem inner_of_outer_one {G : Type*} [Group G] (F : MulAut G)
    (h : outerProjection G F = 1) : ∃ a, F = MulAut.conj a := by
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff F).1 h)
  exact ⟨a, ha.symm⟩

-- Compare the two variable parts of the expanded candidate word. They turn
-- into three relations between the automorphisms modulo inner maps.
theorem automorphisms_inner_mod_center {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) :
    (∃ a, quotientCenterAut A = MulAut.conj a) ∧
      (∃ b, quotientCenterAut B = MulAut.conj b) := by
  let p := centerProjection G
  let U := quotientCenterAut A
  let V := quotientCenterAut B
  have psurj : Function.Surjective p := QuotientGroup.mk'_surjective _
  have hz : V * V * U =
      MulAut.conj (p (mWord A B k 1)) * (V * U * V * U * V) := by
    apply MulEquiv.ext
    intro q
    obtain ⟨z, rfl⟩ := psurj q
    have e := congrArg p (third_var_conj A B k h 1 z)
    simpa only [U, V, p, MulAut.mul_apply, MulAut.conj_apply, zMap, wMap,
      quotientCenterAut_apply_mk, map_mul, map_inv] using e
  let c := p ((B * B) k) * (p ((B * A) k))⁻¹
  have hm : V * U * V * U * U = MulAut.conj c⁻¹ * (V * V * V) := by
    apply MulEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := psurj q
    have e := middle_word_projected A B k h y
    simp only [mWord, map_mul, map_inv, map_one, inv_one, one_mul, mul_one] at e
    have projected : (p ((B * B * B) y))⁻¹ * c * p ((B * A * B * A * A) y) = c := by
      simpa only [c, p, mul_assoc] using e
    simp only [U, V, p, MulAut.mul_apply, MulAut.conj_apply, quotientCenterAut_apply_mk, inv_inv]
    change p ((B * A * B * A * A) y) = c⁻¹ * p ((B * B * B) y) * c
    calc
      p ((B * A * B * A * A) y) =
          c⁻¹ * p ((B * B * B) y) *
            ((p ((B * B * B) y))⁻¹ * c * p ((B * A * B * A * A) y)) := by group
      _ = _ := by rw [projected]
  let d := (p (B k))⁻¹ * p (mWord A B k 1) * p ((B * A * B * A) k)
  let t := p ((B * A * B) k)
  have hy : U = MulAut.conj d * (V * U * V * V) := by
    apply MulEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := psurj q
    have e := congrArg p (second_var_word A B k h y)
    change p (A y * (B k)⁻¹ * mWord A B k y * nWord A B k y) =
      p ((B k)⁻¹ * mWord A B k 1 * nWord A B k 1) at e
    simp only [nWord, map_mul, map_inv, map_one, inv_one, mul_one] at e
    have mEq : p (mWord A B k y) = p (mWord A B k 1) := middle_word_projected A B k h y
    rw [mEq] at e
    have et : p (A y) * d * (p ((B * A * B * B) y))⁻¹ * t = d * t := by
      dsimp only [d, t]
      simpa only [mul_assoc] using e
    have eq := mul_right_cancel et
    simp only [U, V, p, MulAut.mul_apply, MulAut.conj_apply, quotientCenterAut_apply_mk]
    change p (A y) = d * p ((B * A * B * B) y) * d⁻¹
    calc
      p (A y) =
          (p (A y) * d * (p ((B * A * B * B) y))⁻¹) *
            p ((B * A * B * B) y) * d⁻¹ := by group
      _ = _ := by rw [eq]
  let O := outerProjection (G ⧸ Subgroup.center G)
  let f := O U
  let b := O V
  have ez := congrArg O hz
  have em := congrArg O hm
  have ey := congrArg O hy
  simp only [O, map_mul, outer_conj, one_mul] at ez em ey
  change b * b * f = b * f * b * f * b at ez
  change b * f * b * f * f = b * b * b at em
  change f = b * f * b * b at ey
  have r₁ : b * f = (f * b) * (f * b) := by
    calc
      b * f = b⁻¹ * (b * b * f) := by group
      _ = _ := by rw [ez]; group
  have r₂ : f * b * f * f = b * b := by
    calc
      f * b * f * f = b⁻¹ * (b * f * b * f * f) := by group
      _ = _ := by rw [em]; group
  obtain ⟨hf, hb⟩ := three_relations_trivial f b r₁ r₂ ey
  exact ⟨inner_of_outer_one U hf, inner_of_outer_one V hb⟩

end OpenHN
