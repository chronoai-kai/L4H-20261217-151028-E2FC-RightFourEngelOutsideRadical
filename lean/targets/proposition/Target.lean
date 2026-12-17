import Mathlib.GroupTheory.Nilpotent

def engelWord {G : Type*} [Group G] (x a : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelWord x a n)⁻¹ * a⁻¹ * engelWord x a n * a

def locallyNilpotentGroup (N : Type*) [Group N] : Prop :=
  ∀ S : Set N, S.Finite → Group.IsNilpotent (Subgroup.closure S)

def wishpool_target_prop : Prop :=
  ∃ (G : Type) (_ : Group G) (a : G),
    (∀ x : G, engelWord a x 4 = 1) ∧
    ¬ locallyNilpotentGroup (Subgroup.normalClosure ({a} : Set G))