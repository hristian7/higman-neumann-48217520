import equational_theories.ManuallyProved.HigmanNeumann48217520.Twisted

namespace OpenHN

/-- A group isotope satisfying the candidate law has two automorphic factors. -/
theorem candidate_has_automorphisms {G : Type*} [Group G] {op : G → G → G}
    (h : candidate op) (f g : G ≃ G) (represent : ∀ x y, op x y = f x * g y) :
    ∃ (A B : MulAut G) (k : G), op = twisted A B k := by
  let cube (x : G) := op (op x x) x
  let p (y z : G) := op (op y z) y
  let q (y z : G) := op z y
  have leftInj (a : G) : Function.Injective (op a) := by
    intro x x' same
    exact g.injective (mul_left_cancel (by simpa only [represent] using same))
  have rightInj (a : G) : Function.Injective (fun x => op x a) := by
    intro x x' same
    exact f.injective (mul_right_cancel (by simpa only [represent] using same))
  have rightOnto (a : G) : Function.Surjective (fun x => op x a) := by
    intro x
    refine ⟨f.symm (x * (g a)⁻¹), ?_⟩
    change op (f.symm (x * (g a)⁻¹)) a = x
    rw [represent, f.apply_symm_apply, mul_assoc, inv_mul_cancel, mul_one]
  have pOnto (a : G) : Function.Surjective (p a) :=
    (rightOnto a).comp (candidate_left_surjective h a)
  have cubeOnto : Function.Surjective cube := by
    intro t
    let x := op 1 (op (op t (p 1 1)) (q 1 1))
    refine ⟨x, rightInj (p 1 1) (rightInj (q 1 1) (leftInj 1 ?_))⟩
    exact (h x 1 1).symm
  have columns (y u z z' : G) :
      op (op u (p y z)) (q y z) = op (op u (p y z')) (q y z') := by
    obtain ⟨x, rfl⟩ := cubeOnto u
    exact leftInj y ((h x y z).symm.trans (h x y z'))
  obtain ⟨z₀, hz₀⟩ := pOnto 1 (g.symm 1)
  let c := f 1
  have factor (t s : G) : f (t * s) = f t * (c⁻¹ * f s) := by
    obtain ⟨z, hz⟩ := pOnto 1 (g.symm s)
    have compare (u : G) : f (u * s) * g (q 1 z) = f u * g (q 1 z₀) := by
      simpa only [represent, f.apply_symm_apply, hz, hz₀, g.apply_symm_apply, mul_one] using
        columns 1 (f.symm u) z z₀
    have adjust (u : G) : f (u * s) = f u * (g (q 1 z₀) * (g (q 1 z))⁻¹) := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using
        congrArg (fun w => w * (g (q 1 z))⁻¹) (compare u)
    have correction : c⁻¹ * f s = g (q 1 z₀) * (g (q 1 z))⁻¹ := by
      simpa only [one_mul, ← mul_assoc, inv_mul_cancel, c] using
        congrArg (fun w => c⁻¹ * w) (adjust 1)
    rw [correction]
    exact adjust t
  let A : MulAut G :=
    { toFun := fun x => f x * c⁻¹
      invFun := fun x => f.symm (x * c)
      left_inv := fun x => by
        simp only [mul_assoc, inv_mul_cancel, mul_one, f.symm_apply_apply]
      right_inv := fun x => by
        simp only [f.apply_symm_apply, mul_assoc, mul_inv_cancel, mul_one]
      map_mul' := fun x y => by
        rw [factor]
        simp only [mul_assoc] }
  let v : G ≃ G :=
    { toFun := fun x => c * g x
      invFun := fun x => g.symm (c⁻¹ * x)
      left_inv := fun x => by
        change g.symm (c⁻¹ * (c * g x)) = x
        rw [← mul_assoc, inv_mul_cancel, one_mul, g.symm_apply_apply]
      right_inv := fun x => by
        change c * g (g.symm (c⁻¹ * x)) = x
        rw [g.apply_symm_apply, ← mul_assoc, mul_inv_cancel, one_mul] }
  have normalized (x y : G) : op x y = A x * v y := by
    rw [represent]
    change f x * g y = (f x * c⁻¹) * (c * g y)
    rw [mul_assoc, ← mul_assoc c⁻¹, inv_mul_cancel, one_mul]
  let offset (y : G) := A (v (p y 1)) * v (q y 1)
  have law (x y : G) : x = A y * v (A (A (cube x)) * offset y) := by
    calc
      x = op y (op (op (cube x) (p y 1)) (q y 1)) := h x y 1
      _ = _ := by
        rw [normalized y _, normalized _ (q y 1), normalized (cube x) (p y 1), map_mul A]
        simp only [offset, mul_assoc]
  have coordinateOnto : Function.Surjective (fun x => A (A (cube x)) * offset 1) := by
    intro t
    obtain ⟨x, hx⟩ := cubeOnto (A.symm (A.symm (t * (offset 1)⁻¹)))
    refine ⟨x, ?_⟩
    change A (A (cube x)) * offset 1 = t
    rw [hx, A.apply_symm_apply, A.apply_symm_apply, mul_assoc, inv_mul_cancel, mul_one]
  have translate (t y : G) : v (t * ((offset 1)⁻¹ * offset y)) = (A y)⁻¹ * v t := by
    obtain ⟨x, hx⟩ := coordinateOnto t
    change A (A (cube x)) * offset 1 = t at hx
    have atOne := law x 1
    rw [map_one, one_mul, hx] at atOne
    have input : t * ((offset 1)⁻¹ * offset y) = A (A (cube x)) * offset y := by
      rw [← hx, mul_assoc, ← mul_assoc (offset 1), mul_inv_cancel, one_mul]
    rw [input]
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
      congrArg (fun w => (A y)⁻¹ * w) ((law x y).symm.trans atOne)
  let d := v 1
  have offsetOnto : Function.Surjective (fun y => (offset 1)⁻¹ * offset y) := by
    intro s
    let y := A.symm (d * (v s)⁻¹)
    refine ⟨y, v.injective ?_⟩
    simpa only [one_mul, y, A.apply_symm_apply, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one, d] using translate 1 y
  have reverseLaw (t s : G) : v (t * s) = v s * d⁻¹ * v t := by
    obtain ⟨y, hy⟩ := offsetOnto s
    change (offset 1)⁻¹ * offset y = s at hy
    have atOne := translate 1 y
    rw [hy, one_mul] at atOne
    have correction : (A y)⁻¹ = v s * d⁻¹ := by
      simpa only [d, mul_assoc, mul_inv_cancel, mul_one] using
        congrArg (fun w => w * d⁻¹) atOne.symm
    simpa only [hy, correction] using translate t y
  let B : MulAut G :=
    { toFun := fun x => d * (v x)⁻¹
      invFun := fun x => v.symm (x⁻¹ * d)
      left_inv := fun x => by
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, v.symm_apply_apply]
      right_inv := fun x => by
        change d * (v (v.symm (x⁻¹ * d)))⁻¹ = x
        rw [v.apply_symm_apply, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      map_mul' := fun x y => by
        simp only [reverseLaw, mul_inv_rev, inv_inv, mul_assoc] }
  refine ⟨A, B, d, ?_⟩
  funext x y
  rw [normalized]
  change A x * v y = A x * (d * (v y)⁻¹)⁻¹ * d
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

end OpenHN
