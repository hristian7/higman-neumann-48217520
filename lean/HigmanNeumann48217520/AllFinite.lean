import equational_theories.ManuallyProved.HigmanNeumann48217520.InnerGroup
import equational_theories.ManuallyProved.HigmanNeumann48217520.OuterGroup

namespace OpenHN

theorem candidate_twists_equal {G : Type*} [Group G] (A B : MulAut G) (k : G)
    (h : candidate (twisted A B k)) : B = A := by
  let U := quotientCenterAut A
  let V := quotientCenterAut B
  let c := centerProjection G k
  have hq : candidate (twisted U V c) := quotient_candidate A B k h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := automorphisms_inner_mod_center A B k h
  have equalMod : quotientCenterAut U = quotientCenterAut V := by
    change U = MulAut.conj a at ha
    change V = MulAut.conj b at hb
    rw [ha, hb] at hq ⊢
    exact inner_maps_agree_mod_center a b c hq
  have same := same_of_quotient_same U V c hq equalMod
  exact same_of_quotient_same A B k h same.symm

theorem reference_of_group_isotope {G : Type*} [Group G] {op : G → G → G}
    (h : candidate op) (f g : G ≃ G) (represent : ∀ x y, op x y = f x * g y) :
    reference op := by
  obtain ⟨A, B, k, rfl⟩ := candidate_has_automorphisms h f g represent
  have same := candidate_twists_equal A B k h
  apply reference_of_constant_square h k
  intro x
  simp only [twisted, same, mul_inv_cancel, one_mul]

theorem reference_of_bijective {α : Type*} {op : α → α → α} (h : candidate op)
    (left : ∀ a, Function.Bijective (op a))
    (right : ∀ a, Function.Bijective (fun x => op x a)) : reference op := by
  classical
  by_cases nonempty : Nonempty α
  · obtain ⟨p⟩ := nonempty
    obtain ⟨mul, e, f, g, identity, associative, inverse, represent⟩ :=
      candidate_group_isotope h p left right
    let : Group α :=
      { mul := mul
        one := e
        inv := fun x => (inverse x).choose
        mul_assoc := associative
        one_mul := fun x => (identity x).1
        mul_one := fun x => (identity x).2
        inv_mul_cancel := fun x => (inverse x).choose_spec.2 }
    exact reference_of_group_isotope h f g represent
  · intro p
    exact (nonempty ⟨p⟩).elim

theorem reference_of_finite {α : Type*} [Finite α] {op : α → α → α} (h : candidate op) :
    reference op :=
  reference_of_bijective h (fun a => (candidate_finite_bijective h a).1)
    (fun a => (candidate_finite_bijective h a).2)

end OpenHN
