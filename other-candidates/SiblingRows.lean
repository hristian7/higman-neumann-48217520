import equational_theories.ManuallyProved.HigmanNeumann48217520.FiniteRows

namespace OpenHN.Bonus

universe u

variable {α : Type u} {op : α → α → α}

def sibling (op : α → α → α) : Prop :=
  ∀ x y z, x = op y (op (op (cube op x) (op (op z y) y)) (op y z))

theorem bijections_of_finite (h : sibling op) (finite : FiniteEnumeration α) :
    (∀ y, Bijective (op y)) ∧ (∀ z, Bijective (fun x => op x z)) := by
  have undo (y z : α) : Function.RightInverse
      (fun x => op (op (cube op x) (op (op z y) y)) (op y z)) (op y) :=
    fun x => (h x y z).symm
  have rowOnto (y : α) : Function.Surjective (op y) := (undo y y).surjective
  have cubeInj : Function.Injective (cube op) := by
    intro x x' e
    calc
      x = op x (op (op (cube op x) (op (op x x) x)) (op x x)) := h x x x
      _ = x' := by rw [e]; exact (h x' x x).symm
  have cubeOnto := finite_surjective_of_injective finite cubeInj
  have colInj (a : α) : Function.Injective (fun x => op x a) := by
    obtain ⟨z, hz⟩ := rowOnto a a
    let before (x : α) := op (cube op x) (op (op z a) a)
    have back : Function.LeftInverse (fun t => op a (op t a)) before := by
      intro x
      change op a (op (before x) a) = x
      exact (congrArg (fun u => op a (op (before x) u)) hz).symm.trans (h x a z).symm
    have onto := finite_surjective_of_injective finite back.injective
    intro x x' e
    obtain ⟨t, rfl⟩ := onto x
    obtain ⟨t', rfl⟩ := onto x'
    have tt : t = t' := (back t).symm.trans ((congrArg (op a) e).trans (back t'))
    exact congrArg before tt
  have colOnto (a : α) := finite_surjective_of_injective finite (colInj a)
  refine ⟨fun y => ⟨?_, rowOnto y⟩, fun z => ⟨colInj z, colOnto z⟩⟩
  have onto : Function.Surjective
      (fun x => op (op (cube op x) (op (op y y) y)) (op y y)) :=
    (colOnto (op y y)).comp ((colOnto (op (op y y) y)).comp cubeOnto)
  exact (Function.leftInverse_of_surjective_of_rightInverse onto (undo y y)).injective

end OpenHN.Bonus
