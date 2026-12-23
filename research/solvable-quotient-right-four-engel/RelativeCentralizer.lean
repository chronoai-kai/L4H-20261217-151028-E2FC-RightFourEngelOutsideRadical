import Mathlib
import Target

open scoped Function

namespace RightEngel

variable {G : Type*} [Group G]

private def step (x g : G) : G := g⁻¹ * x⁻¹ * g * x

private theorem commute_difference_of_eq_step {g h x : G} (equal : step x g = step x h) :
    Commute (g * h⁻¹) x := by
  have canceled : g⁻¹ * x⁻¹ * g = h⁻¹ * x⁻¹ * h := mul_right_cancel equal
  have inverted : g⁻¹ * x * g = h⁻¹ * x * h := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun y : G => y⁻¹) canceled
  show (g * h⁻¹) * x = x * (g * h⁻¹)
  calc
    _ = g * (h⁻¹ * x * h) * h⁻¹ := by group
    _ = g * (g⁻¹ * x * g) * h⁻¹ := by rw [inverted]
    _ = _ := by group

private theorem finite_if_finite_step_image (N : Subgroup G) (x : G) (D : Set G)
    (difference_mem : ∀ g ∈ D, ∀ h ∈ D, g * h⁻¹ ∈ N)
    (finite_centralizer : {u : G | u ∈ N ∧ Commute u x}.Finite)
    (finite_image : (step x '' D).Finite) : D.Finite := by
  apply Set.Finite.of_finite_fibers (step x) finite_image
  rintro _ ⟨h, hh, rfl⟩
  have injective : Function.Injective (fun g : G => g * h⁻¹) := fun _ _ eq => mul_right_cancel eq
  apply (finite_centralizer.preimage injective.injOn).subset
  intro y hy
  refine ⟨difference_mem y hy.1 h hh, ?_⟩
  exact commute_difference_of_eq_step (Set.mem_singleton_iff.mp hy.2)

private theorem finite_if_iterate_one (N : Subgroup G) (x : G)
    (step_mem : ∀ g : G, step x g ∈ N)
    (finite_centralizer : {u : G | u ∈ N ∧ Commute u x}.Finite)
    {n : ℕ} (D : Set G) (difference_mem : ∀ g ∈ D, ∀ h ∈ D, g * h⁻¹ ∈ N)
    (iterate_one : ∀ g ∈ D, (step x)^[n] g = 1) : D.Finite := by
  induction n generalizing D with
  | zero =>
      exact (Set.finite_singleton (1 : G)).subset fun g hg => by simpa using iterate_one g hg
  | succ n ih =>
      apply finite_if_finite_step_image N x D difference_mem finite_centralizer
      apply ih
      · rintro _ ⟨g, _, rfl⟩ _ ⟨h, _, rfl⟩
        exact N.mul_mem (step_mem g) (N.inv_mem (step_mem h))
      · rintro _ ⟨g, hg, rfl⟩
        simpa only [Function.iterate_succ_apply] using iterate_one g hg

private theorem iterate_step_eq_engel (x g : G) (n : ℕ) :
    (step x)^[n] g = engelWord g x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [ih, step, engelWord]

/-- If an infinite family lies in a common right coset and all its Engel
words at a fixed index vanish, the relative centralizer cannot be finite,
provided each commutator step lands in the subgroup. -/
theorem infinite_relative_centralizer_of_engel_coset (N : Subgroup G) (x : G)
    (step_mem : ∀ g : G, engelWord g x 1 ∈ N)
    (D : Set G) (infinite : D.Infinite)
    (difference_mem : ∀ g ∈ D, ∀ h ∈ D, g * h⁻¹ ∈ N)
    {n : ℕ} (vanishes : ∀ g ∈ D, engelWord g x n = 1) :
    {u : G | u ∈ N ∧ Commute u x}.Infinite := by
  intro finite_centralizer
  exact infinite (finite_if_iterate_one N x step_mem finite_centralizer D difference_mem
    (fun g hg => (iterate_step_eq_engel x g n).trans (vanishes g hg)))

#print axioms infinite_relative_centralizer_of_engel_coset

end RightEngel
