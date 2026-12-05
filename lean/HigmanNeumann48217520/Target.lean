namespace OpenHN

universe u

def candidate {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z, x = op y (op (op (op (op x x) x) (op (op y z) y)) (op z y))

def reference {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z, x = op y (op (op (op (op y y) x) z) (op (op (op y y) y) z))

def Goal : Prop := ∀ (α : Type u) (op : α → α → α), candidate op → reference op

end OpenHN
