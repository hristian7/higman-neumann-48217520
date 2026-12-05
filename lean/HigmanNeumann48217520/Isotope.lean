import equational_theories.ManuallyProved.HigmanNeumann48217520.IsotopeFunctions
import Mathlib.Data.Finite.Defs
import Mathlib.Logic.Equiv.Defs

namespace OpenHN

theorem candidate_finite_bijective {α : Type*} [Finite α] {op : α → α → α}
    (h : candidate op) (a : α) :
    Function.Bijective (op a) ∧ Function.Bijective (fun x => op x a) := by
  obtain ⟨n, ⟨index⟩⟩ := Finite.exists_equiv_fin α
  have maps := candidate_bijective_of_finite h ⟨n, index, index.bijective⟩
  exact ⟨maps.2.1 a, maps.2.2 a⟩

theorem candidate_group_isotope {α : Type*} {op : α → α → α}
    (h : candidate op) (base : α)
    (left : ∀ a, Function.Bijective (op a))
    (right : ∀ a, Function.Bijective (fun x => op x a)) :
    ∃ (mul : α → α → α) (e : α) (f g : α ≃ α),
      (∀ x, mul e x = x ∧ mul x e = x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, ∃ y, mul x y = e ∧ mul y x = e) ∧
      ∀ x y, op x y = mul (f x) (g y) := by
  obtain ⟨mul, e, f, g, ident, assoc, inv, bf, bg, rep⟩ :=
    candidate_group_isotope_functions h base left right
  exact ⟨mul, e, Equiv.ofBijective f bf, Equiv.ofBijective g bg, ident, assoc, inv, rep⟩

end OpenHN
