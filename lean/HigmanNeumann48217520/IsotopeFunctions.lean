import equational_theories.ManuallyProved.HigmanNeumann48217520.FiniteRows

namespace OpenHN

universe u v

private noncomputable def reverseMap {α : Type u} {β : Type v} {f : α → β}
    (onto : Function.Surjective f) (y : β) : α := Classical.choose (onto y)

private theorem map_reverse {α : Type u} {β : Type v} {f : α → β}
    (onto : Function.Surjective f) (y : β) : f (reverseMap onto y) = y :=
  Classical.choose_spec (onto y)

private theorem reverse_map {α : Type u} {β : Type v} {f : α → β}
    (bijection : Bijective f) (x : α) : reverseMap bijection.2 (f x) = x :=
  bijection.1 (map_reverse bijection.2 (f x))

/-- If the rows and columns of a candidate are bijections, its operation is a
group multiplication with independent bijective changes of the two inputs. -/
theorem candidate_group_isotope_functions {α : Type u} {op : α → α → α}
    (h : candidate op) (base : α)
    (rows : ∀ a, Bijective (op a))
    (columns : ∀ a, Bijective (fun x => op x a)) :
    ∃ (mul : α → α → α) (e : α) (f g : α → α),
      (∀ x, mul e x = x ∧ mul x e = x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, ∃ y, mul x y = e ∧ mul y x = e) ∧
      Bijective f ∧ Bijective g ∧
      ∀ x y, op x y = mul (f x) (g y) := by
  let cub (x : α) := op (op x x) x
  let comp (a b x : α) := op (op x b) a
  have cubeOnto : Function.Surjective cub := by
    intro t
    let s := op base base
    let c := cub base
    let x := op base (op (op t c) s)
    refine ⟨x, (columns c).1 ((columns s).1 ((rows base).1 ?_))⟩
    exact (h x base base).symm
  have decode (a b y : α) (atBase : op y (comp a b (cub base)) = base) (x : α) :
      op y (comp a b (cub x)) = x := by
    obtain ⟨z, hz⟩ := (columns y).2 a
    change op z y = a at hz
    let b' := op (op y z) y
    have entry : b = b' := by
      apply (rows (cub base)).1
      apply (columns a).1
      apply (rows y).1
      change op y (comp a b (cub base)) = op y (op (op (cub base) b') a)
      rw [atBase]
      have eq := h base y z
      rw [hz] at eq
      exact eq
    rw [entry]
    have eq := h x y z
    rw [hz] at eq
    exact eq.symm
  have equalComp (a b c d : α) (e : comp a b (cub base) = comp c d (cub base)) :
      comp a b = comp c d := by
    obtain ⟨y, hy⟩ := (columns (comp a b (cub base))).2 base
    have hy' : op y (comp c d (cub base)) = base := by rwa [← e]
    funext t
    obtain ⟨x, rfl⟩ := cubeOnto t
    exact (rows y).1 ((decode a b y hy x).trans (decode c d y hy' x).symm)
  have firstIndex (a b c : α) : ∃ d, comp a b = comp c d := by
    obtain ⟨mid, hm⟩ := (columns c).2 (comp a b (cub base))
    change op mid c = comp a b (cub base) at hm
    obtain ⟨d, hd⟩ := (rows (cub base)).2 mid
    refine ⟨d, equalComp a b c d ?_⟩
    change comp a b (cub base) = op (op (cub base) d) c
    rw [hd, hm]
  have secondIndex (a b d : α) : ∃ c, comp a b = comp c d := by
    obtain ⟨c, hc⟩ := (rows (op (cub base) d)).2 (comp a b (cub base))
    exact ⟨c, equalComp a b c d hc.symm⟩
  let inv := reverseMap (columns base).2
  let turn (a t : α) := op (inv t) a
  let label (a : α) := turn a base
  have labelBij : Bijective label := rows (inv base)
  let unlabel := reverseMap labelBij.2
  have close (a b : α) : ∃ c, ∀ t, turn a (turn b t) = turn c t := by
    obtain ⟨d, hd⟩ := firstIndex b base base
    obtain ⟨c, hc⟩ := secondIndex a d base
    refine ⟨c, fun t => ?_⟩
    obtain ⟨v, rfl⟩ := (columns base).2 t
    have first := congrFun hd (inv v)
    have second := congrFun hc (inv v)
    change op (op (inv v) base) b = op (op (inv v) d) base at first
    change op (op (inv v) d) a = op (op (inv v) base) c at second
    rw [show op (inv v) base = v from map_reverse (columns base).2 v] at first second
    change op (inv (op (inv (op v base)) b)) a = op (inv (op v base)) c
    rw [show inv (op v base) = v from reverse_map (columns base) v]
    rw [first, show inv (op (op (inv v) d) base) = op (inv v) d
      from reverse_map (columns base) _]
    exact second
  let mul (x y : α) := turn (unlabel y) x
  have baseLabel : label base = base := map_reverse (columns base).2 base
  have baseUnlabel : unlabel base = base := by
    calc
      unlabel base = unlabel (label base) := congrArg unlabel baseLabel.symm
      _ = base := reverse_map labelBij base
  have identity (x : α) : mul base x = x ∧ mul x base = x :=
    ⟨map_reverse labelBij.2 x, by
      change turn (unlabel base) x = x
      rw [baseUnlabel]
      exact map_reverse (columns base).2 x⟩
  have assoc (x y z : α) : mul (mul x y) z = mul x (mul y z) := by
    obtain ⟨c, same⟩ := close (unlabel z) (unlabel y)
    have e : mul y z = label c := by
      have eq := same base
      change mul (mul base y) z = label c at eq
      rwa [(identity y).1] at eq
    change turn (unlabel z) (turn (unlabel y) x) = turn (unlabel (mul y z)) x
    rw [e, show unlabel (label c) = c from reverse_map labelBij c]
    exact same x
  have rightOnto (y : α) : Function.Surjective (fun x => mul x y) := by
    intro v
    obtain ⟨w, hw⟩ := (columns (unlabel y)).2 v
    refine ⟨op w base, ?_⟩
    change op (inv (op w base)) (unlabel y) = v
    rw [show inv (op w base) = w from reverse_map (columns base) w]
    exact hw
  have inverses (x : α) : ∃ y, mul x y = base ∧ mul y x = base := by
    obtain ⟨y, hy⟩ := rightOnto x base
    obtain ⟨z, hz⟩ := rightOnto y base
    change mul y x = base at hy
    change mul z y = base at hz
    have xz : x = z := by
      calc
        x = mul base x := (identity x).1.symm
        _ = mul (mul z y) x := by rw [hz]
        _ = mul z (mul y x) := assoc z y x
        _ = z := by rw [hy, (identity z).2]
    exact ⟨y, by rw [xz]; exact hz, hy⟩
  refine ⟨mul, base, (fun x => op x base), label, identity, assoc, inverses,
    columns base, labelBij, ?_⟩
  intro x y
  change op x y = op (inv (op x base)) (unlabel (label y))
  rw [show unlabel (label y) = y from reverse_map labelBij y,
    show inv (op x base) = x from reverse_map (columns base) x]

end OpenHN

auditProof OpenHN.candidate_group_isotope_functions
