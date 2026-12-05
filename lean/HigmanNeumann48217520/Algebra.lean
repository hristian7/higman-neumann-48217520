import equational_theories.ManuallyProved.HigmanNeumann48217520.Target

namespace OpenHN

universe u

variable {α : Type u} {op : α → α → α}

theorem candidate_left_surjective (h : candidate op) (y : α) :
    Function.Surjective (op y) := by
  intro x
  exact ⟨_, (h x y y).symm⟩

theorem candidate_cube_injective (h : candidate op) :
    Function.Injective (fun x => op (op x x) x) := by
  intro x x' equalCubes
  let decode := fun a => op x (op (op a (op (op x x) x)) (op x x))
  exact (h x x x).trans ((congrArg decode equalCubes).trans (h x' x x).symm)

theorem candidate_right_injective_on_cubes (h : candidate op) (a : α) :
    Function.Injective (fun x => op (op (op x x) x) a) := by
  obtain ⟨y, hy⟩ := candidate_left_surjective h a a
  obtain ⟨z, hz⟩ := candidate_left_surjective h y a
  have inner : op (op y z) y = a := (congrArg (fun b => op b y) hz).trans hy
  intro x x' equalProducts
  let decode := fun b => op y (op b (op z y))
  have left : x = decode (op (op (op x x) x) a) := by
    simpa only [decode, inner] using h x y z
  have right : x' = decode (op (op (op x' x') x') a) := by
    simpa only [decode, inner] using h x' y z
  exact left.trans ((congrArg decode equalProducts).trans right.symm)

theorem constant_square_of_left_identity (h : candidate op) (e : α)
    (leftIdentity : ∀ x, op e x = x) : ∀ b, op b b = e := by
  have identityRow (x z : α) :
      x = op (op (op (op x x) x) (op z e)) (op z e) := by
    simpa only [leftIdentity] using h x e z
  have rightSurjective : Function.Surjective (fun z => op z e) := by
    intro x
    refine ⟨op (op (op x x) x) e, ?_⟩
    simpa only [leftIdentity] using (identityRow x e).symm
  intro b
  obtain ⟨z, hz⟩ := rightSurjective b
  simpa only [leftIdentity, hz] using (identityRow e z).symm

theorem reference_of_constant_square (h : candidate op) (e : α)
    (square : ∀ x, op x x = e) : reference op := by
  have rightIdentity (y : α) : op y e = y := by
    simpa only [square] using (h y y y).symm
  have leftInvolution (x : α) : op e (op e x) = x := by
    simpa only [square, rightIdentity] using (h x e e).symm
  have rightCancelWithLeft (x z : α) : op (op x (op e z)) z = x := by
    have eq := congrArg (op e) (h (op e x) e z)
    simpa only [square, rightIdentity, leftInvolution] using eq.symm
  have rightCancel (x z : α) : op (op x z) (op e z) = x := by
    simpa only [leftInvolution] using rightCancelWithLeft x (op e z)
  have diagonal (x y : α) : x = op y (op (op e x) (op e y)) := by
    simpa only [square, rightIdentity] using h x y y
  have reverse (x y : α) : op e (op x y) = op y x := by
    simpa only [leftInvolution, rightCancel] using diagonal (op e (op x y)) y
  intro x y z
  obtain ⟨z', hz'⟩ := candidate_left_surjective h y (op z (op e y))
  have first : op (op y z') y = z := by
    rw [hz', rightCancelWithLeft]
  have second : op z' y = op (op e y) z := by
    calc
      op z' y = op e (op y z') := (reverse y z').symm
      _ = op (op e y) z := by rw [hz', reverse]
  simpa only [square, first, second] using h x y z'

theorem reference_of_left_identity (h : candidate op) (e : α)
    (leftIdentity : ∀ x, op e x = x) : reference op :=
  reference_of_constant_square h e (constant_square_of_left_identity h e leftIdentity)

theorem reference_of_associative (h : candidate op)
    (associate : ∀ x y z, op (op x y) z = op x (op y z)) : reference op := by
  have rightSurjective (y : α) : Function.Surjective (fun x => op x y) := by
    intro x
    refine ⟨op (op y (op (op (op x x) x) (op (op y y) y))) y, ?_⟩
    simpa only [associate] using (h x y y).symm
  intro x y z
  obtain ⟨e, he⟩ := rightSurjective x x
  change op e x = x at he
  have leftIdentity (a : α) : op e a = a := by
    obtain ⟨b, rfl⟩ := candidate_left_surjective h x a
    rw [← associate, he]
  exact reference_of_left_identity h e leftIdentity x y z

theorem constant_square_of_reference (h : candidate op) (r : reference op) (a : α) :
    ∀ b, op b b = op a a := by
  let y := op a a
  have injective : Function.Injective (op y) := by
    intro x x' eq
    let decode := fun q => op a (op (op q a) (op (op (op a a) a) a))
    exact (r x a a).trans ((congrArg decode eq).trans (r x' a a).symm)
  have everySquare (b : α) : y = op y (op b b) := by
    obtain ⟨z, hz⟩ := candidate_left_surjective h (op (op y y) y) b
    simpa only [hz] using r y y z
  intro b
  exact injective ((everySquare b).symm.trans (everySquare a))

theorem reference_iff_constant_squares (h : candidate op) :
    reference op ↔ ∀ a b, op a a = op b b := by
  constructor
  · intro r a b
    exact constant_square_of_reference h r b a
  · intro sq x
    exact reference_of_constant_square h (op x x) (fun a => sq a x) x

theorem goal_iff_candidate_constant_squares :
    Goal.{u} ↔ ∀ (α : Type u) (op : α → α → α), candidate op →
      ∀ a b, op a a = op b b := by
  constructor
  · intro solve α op h
    exact (reference_iff_constant_squares h).mp (solve α op h)
  · intro squares α op h
    exact (reference_iff_constant_squares h).mpr (squares α op h)

theorem reference_iff_square_right_identities (h : candidate op) :
    reference op ↔ ∀ x y, op x (op y y) = x := by
  constructor
  · intro r x y
    have square := constant_square_of_reference h r y
    simpa only [square] using (h x x x).symm
  · intro rightIdentity
    apply (reference_iff_constant_squares h).mpr
    intro a b
    have aIdentity (x : α) : op x (op a a) = x := rightIdentity x a
    have bIdentity (x : α) : op x (op b b) = x := rightIdentity x b
    simpa only [aIdentity, bIdentity] using h (op a a) (op b b) (op a a)

end OpenHN
