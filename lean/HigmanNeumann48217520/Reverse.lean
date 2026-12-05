import equational_theories.Equations.Basic

namespace HigmanNeumann48217520

/-- The reverse implication holds on all magmas. -/
theorem Equation42323216_implies_Equation48217520 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48217520 G := by
  have onto (y : G) : Function.Surjective (y ◇ ·) := fun x => ⟨_, (h x y y).symm⟩
  intro x y z
  let e := y ◇ y
  have injective : Function.Injective (e ◇ ·) := by
    intro a b hab
    have q := congrArg (fun t => y ◇ ((t ◇ y) ◇ (((y ◇ y) ◇ y) ◇ y))) hab
    exact (h a y y).trans (q.trans (h b y y).symm)
  have square (a : G) : a ◇ a = e := by
    have atRow (b : G) : e ◇ (b ◇ b) = e := by
      obtain ⟨w, hw⟩ := onto ((e ◇ e) ◇ e) b
      simpa only [hw] using (h e e w).symm
    exact injective ((atRow a).trans (atRow y).symm)
  have unit (a : G) : a ◇ e = a := by
    have q := (h a a a).symm
    rw [square a] at q
    exact (congrArg (a ◇ ·) (square ((e ◇ a) ◇ a))).symm.trans q
  let inv (a : G) := e ◇ a
  have spec (a b c : G) : a = b ◇ ((inv a ◇ c) ◇ (inv b ◇ c)) := by
    simpa only [square b, unit e, unit] using h a b c
  have invol (a : G) : inv (inv a) = a := by
    simpa only [inv, unit] using (spec a e e).symm
  have cancel (a c : G) : (a ◇ c) ◇ inv c = a := by
    have q := congrArg inv (spec (inv a) e c)
    simpa only [invol, inv, unit e] using q.symm
  have rowInj (b : G) : Function.Injective (b ◇ ·) := by
    intro a a' eq
    have diag (t : G) : b ◇ (inv t ◇ inv b) = t := by
      simpa only [unit] using (spec t b e).symm
    have eval (t : G) : b ◇ t = inv (t ◇ b) := by
      rw [← diag (inv (t ◇ b)), invol, cancel]
    have s := congrArg inv ((eval a).symm.trans (eq.trans (eval a')))
    exact (cancel a b).symm.trans
      ((congrArg (· ◇ inv b) (by simpa only [invol] using s)).trans (cancel a' b))
  have ward (a b c : G) : (a ◇ c) ◇ (b ◇ c) = a ◇ b := by
    apply rowInj (inv b)
    have h₁ := spec (inv a) (inv b) c
    have h₂ := spec (inv a) (inv b) e
    simpa only [invol, unit] using h₁.symm.trans h₂
  let p := (y ◇ z) ◇ y
  have qp : inv y ◇ p = z ◇ y := by
    change (e ◇ y) ◇ ((y ◇ z) ◇ y) = z ◇ y
    rw [ward]
    calc
      e ◇ (y ◇ z) = (z ◇ z) ◇ (y ◇ z) := by rw [square z]
      _ = z ◇ y := ward z y z
  rw [square x]
  change x = y ◇ (((e ◇ x) ◇ p) ◇ (z ◇ y))
  rw [← qp]
  exact spec x y p

end HigmanNeumann48217520

#print axioms HigmanNeumann48217520.Equation42323216_implies_Equation48217520
