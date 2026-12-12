import Mathlib

def ProjectiveCubeFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ¬ ∃ x y z : G, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧ x + z ∈ A ∧
    y + z ∈ A ∧ x + y + z ∈ A

def CubeGoodTriple {m : ℕ} (A : Finset (ZMod m)) (x : ZMod m) : Prop := by
  classical
  exact ([x, 2 * x, 3 * x].filter fun y => y ∈ A).length = 2

def CubeMultiplierSet : Finset ℕ :=
  let C : Finset ℕ := {1, 2, 3, 4, 5, 7, 9}
  C ∪ C.image (3 * ·) ∪ C.image (9 * ·)

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) [NeZero m] (A : Finset (ZMod m)), ProjectiveCubeFree A →
    ¬ ∃ x : ZMod m, ∀ b ∈ CubeMultiplierSet, CubeGoodTriple A ((b : ZMod m) * x)
