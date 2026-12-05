import equational_theories.ManuallyProved.HigmanNeumann48217520.FiniteRows

namespace OpenHN.Bonus

universe u

variable {α : Type u} {op : α → α → α}

/-- If an injective composite starts with a finite self-map, that map is onto. -/
private theorem before_onto (finite : FiniteEnumeration α) {f g : α → α}
    (h : Function.LeftInverse g f) : Function.Surjective f :=
  finite_surjective_of_injective finite h.injective

private theorem bijective_of_onto (finite : FiniteEnumeration α) {f : α → α}
    (onto : Function.Surjective f) : Bijective f := by
  let sectionMap (y : α) : α := Classical.choose (onto y)
  have sectionId : Function.RightInverse sectionMap f :=
    fun y => Classical.choose_spec (onto y)
  have sectionOnto := finite_surjective_of_injective finite sectionId.injective
  exact ⟨(Function.leftInverse_of_surjective_of_rightInverse sectionOnto sectionId).injective,
    onto⟩

theorem finite_translations_58095440 (finite : FiniteEnumeration α)
    (h : ∀ x y z, x = op y (op (op (op (op y y) x) (op (op (op x x) z) y)) z)) :
    (∀ y, Bijective (op y)) ∧ (∀ z, Bijective (op · z)) := by
  let inside (x y z : α) := op (op (op y y) x) (op (op (op x x) z) y)
  have back (y z : α) : Function.RightInverse (fun x => op (inside x y z) z) (op y) :=
    fun x => (h x y z).symm
  exact ⟨fun y => bijective_of_onto finite (back y y).surjective,
    fun z => bijective_of_onto finite (by
      intro a
      obtain ⟨x, hx⟩ := before_onto finite (back z z) a
      exact ⟨inside x z z, hx⟩)⟩

theorem finite_translations_121884950 (finite : FiniteEnumeration α)
    (h : ∀ x y z, x = op (op (op y y) (op z (op x (op (op x x) y)))) (op y z)) :
    (∀ y, Bijective (op y)) ∧ (∀ z, Bijective (op · z)) := by
  let front (x y z : α) := op z (op x (op (op x x) y))
  have undo (y z : α) : Function.LeftInverse
      (fun a => op (op (op y y) a) (op y z)) (fun x => front x y z) :=
    fun x => (h x y z).symm
  have row (z : α) : Function.Surjective (op z) := by
    intro a
    obtain ⟨x, hx⟩ := before_onto finite (undo z z) a
    exact ⟨op x (op (op x x) z), hx⟩
  have col (a : α) : Function.Surjective (op · a) := by
    obtain ⟨z, hz⟩ := row a a
    intro b
    refine ⟨op (op a a) (front b a z), ?_⟩
    exact (congrArg (op (op (op a a) (front b a z))) hz).symm.trans (h b a z).symm
  exact ⟨fun y => bijective_of_onto finite (row y), fun z => bijective_of_onto finite (col z)⟩

end OpenHN.Bonus

#print axioms OpenHN.Bonus.finite_translations_58095440
#print axioms OpenHN.Bonus.finite_translations_121884950
