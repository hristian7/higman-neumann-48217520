import equational_theories.ManuallyProved.HigmanNeumann48217520.Algebra

namespace OpenHN

universe u

variable {α : Type u} {op : α → α → α}

def cube (op : α → α → α) (x : α) : α := op (op x x) x

def undoRow (op : α → α → α) (y z x : α) : α :=
  op (op (cube op x) (op (op y z) y)) (op z y)

def undoCube (op : α → α → α) (y z q : α) : α :=
  op y (op (op q (op (op y z) y)) (op z y))

theorem undoRow_rightInverse (h : candidate op) (y z : α) :
    Function.RightInverse (undoRow op y z) (op y) :=
  fun x => (h x y z).symm

theorem undoCube_leftInverse (h : candidate op) (y z : α) :
    Function.LeftInverse (undoCube op y z) (cube op) :=
  fun x => (h x y z).symm

theorem undoRow_leftInverse_iff (h : candidate op) (y z : α) :
    Function.LeftInverse (undoRow op y z) (op y) ↔ Function.Injective (op y) :=
  ⟨Function.LeftInverse.injective, fun injective =>
    Function.rightInverse_of_injective_of_leftInverse injective (undoRow_rightInverse h y z)⟩

theorem undoCube_rightInverse_iff (h : candidate op) (y z : α) :
    Function.RightInverse (undoCube op y z) (cube op) ↔ Function.Surjective (cube op) :=
  ⟨Function.RightInverse.surjective, fun onto =>
    Function.leftInverse_of_surjective_of_rightInverse onto (undoCube_leftInverse h y z)⟩

theorem candidate_right_injective_of_cube_surjective (h : candidate op)
    (cubeOnto : Function.Surjective (cube op)) (a : α) :
    Function.Injective (fun x => op x a) := by
  intro b b' equalProducts
  obtain ⟨x, rfl⟩ := cubeOnto b
  obtain ⟨x', rfl⟩ := cubeOnto b'
  exact congrArg (cube op) (candidate_right_injective_on_cubes h a equalProducts)

theorem candidate_right_surjective_of_left_injective (h : candidate op)
    (leftInjective : ∀ y, Function.Injective (op y)) (a : α) :
    Function.Surjective (fun x => op x a) := by
  intro t
  obtain ⟨y, hy⟩ := candidate_left_surjective h a a
  refine ⟨op (cube op (op y t)) (op (op y a) y), ?_⟩
  have eq := h (op y t) y a
  rw [hy] at eq
  exact (leftInjective y eq).symm

theorem candidate_left_injective_of_cube_and_right_surjective (h : candidate op)
    (cubeOnto : Function.Surjective (cube op))
    (rightOnto : ∀ a, Function.Surjective (fun x => op x a)) (y : α) :
    Function.Injective (op y) := by
  have undoRowOnto : Function.Surjective (undoRow op y y) :=
    (rightOnto (op y y)).comp ((rightOnto (cube op y)).comp cubeOnto)
  exact (undoRow_leftInverse_iff h y y).mp
    (Function.leftInverse_of_surjective_of_rightInverse undoRowOnto (undoRow_rightInverse h y y))

end OpenHN
