import equational_theories.ManuallyProved.HigmanNeumann48217520.InfiniteElementary
import equational_theories.ManuallyProved.HigmanNeumann48217520.AuditPolicy
import Init.Data.Fin.Lemmas

namespace OpenHN

universe u v

private def swap {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swap_self_inverse {n : Nat} (a b : Fin n) :
    Function.LeftInverse (swap a b) (swap a b) := by
  intro x
  by_cases hab : a = b
  · subst b
    by_cases hxa : x = a
    · subst x
      simp [swap]
    · simp [swap, hxa]
  · by_cases hxa : x = a
    · subst x
      simp [swap, Ne.symm hab]
    · by_cases hxb : x = b
      · subst x
        simp [swap, Ne.symm hab]
      · simp [swap, hxa, hxb]

private theorem fin_surjective_of_injective (n : Nat) (f : Fin n → Fin n)
    (hf : Function.Injective f) : Function.Surjective f := by
  induction n with
  | zero =>
      intro y
      exact y.elim0
  | succ n ih =>
      let last := Fin.last n
      let s := swap (f last) last
      let g := s ∘ f
      have hg : Function.Injective g := (swap_self_inverse (f last) last).injective.comp hf
      have gLast : g last = last := by
        change swap (f last) last (f last) = last
        simp [swap]
      have below (i : Fin n) : (g i.castSucc).val < n := by
        apply Fin.val_lt_last
        intro eq
        exact Fin.ne_of_lt i.castSucc_lt_last (hg (eq.trans gLast.symm))
      let smaller (i : Fin n) : Fin n := (g i.castSucc).castLT (below i)
      have smallInj : Function.Injective smaller := by
        intro i j eq
        have lifted := congrArg Fin.castSucc eq
        simp only [smaller, Fin.castSucc_castLT] at lifted
        exact Fin.castSucc_inj.mp (hg lifted)
      have gOnto : Function.Surjective g := by
        intro y
        by_cases hy : y = last
        · exact ⟨last, gLast.trans hy.symm⟩
        · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hy
          obtain ⟨i, hi⟩ := ih smaller smallInj j
          refine ⟨i.castSucc, ?_⟩
          have eq := congrArg Fin.castSucc hi
          simp only [smaller, Fin.castSucc_castLT] at eq
          exact eq.trans hj
      intro y
      obtain ⟨x, hx⟩ := gOnto (s y)
      exact ⟨x, (swap_self_inverse (f last) last).injective hx⟩

abbrev Bijective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

variable {α : Type u} {op : α → α → α}

/-- A finite enumeration with exactly one index for each element. -/
def FiniteEnumeration (α : Type u) : Prop :=
  ∃ n : Nat, ∃ index : α → Fin n, Bijective index

theorem finite_surjective_of_injective (finite : FiniteEnumeration α) {f : α → α}
    (injective : Function.Injective f) : Function.Surjective f := by
  classical
  obtain ⟨n, index, indexBijective⟩ := finite
  let element (i : Fin n) := Classical.choose (indexBijective.2 i)
  have indexElement : Function.RightInverse element index :=
    fun i => Classical.choose_spec (indexBijective.2 i)
  have encodeInj := indexBijective.1.comp (injective.comp indexElement.injective)
  intro a
  obtain ⟨i, hi⟩ := fin_surjective_of_injective n (index ∘ f ∘ element) encodeInj (index a)
  exact ⟨element i, indexBijective.1 hi⟩

theorem candidate_bijective_of_finite (h : candidate op) (finite : FiniteEnumeration α) :
    Bijective (cube op) ∧
      (∀ y, Bijective (op y)) ∧
      (∀ z, Bijective (fun x => op x z)) := by
  have cubeInj : Function.Injective (cube op) := candidate_cube_injective h
  have cubeOnto := finite_surjective_of_injective finite cubeInj
  have rightInj := candidate_right_injective_of_cube_surjective h cubeOnto
  have rightOnto (z : α) := finite_surjective_of_injective finite (rightInj z)
  have leftInj := candidate_left_injective_of_cube_and_right_surjective h cubeOnto rightOnto
  exact ⟨⟨cubeInj, cubeOnto⟩, fun y => ⟨leftInj y, candidate_left_surjective h y⟩,
    fun z => ⟨rightInj z, rightOnto z⟩⟩

end OpenHN

auditProof OpenHN.finite_surjective_of_injective
auditProof OpenHN.candidate_bijective_of_finite
