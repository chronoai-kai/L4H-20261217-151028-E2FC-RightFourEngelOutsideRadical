import FiniteCommutators
import Resolution

namespace RightFourEngel

open Subgroup

/-- A normal subgroup preserves the obstruction if none of the finite
commutator sets is contained in it. -/
private def preservesObstruction {G : Type*} [Group G] (t : Set G)
    (N : Subgroup G) : Prop :=
  N.Normal ∧ ∀ n, ¬ commWords t n ⊆ N

private theorem exists_maximal_obstruction_kernel {G : Type*} [Group G] (t : Set G)
    (ht : t.Finite) (bad : ¬ Group.IsNilpotent (closure t)) :
    ∃ N : Subgroup G, Maximal (preservesObstruction t) N := by
  let C : Set (Subgroup G) := {N | preservesObstruction t N}
  have bottom : (⊥ : Subgroup G) ∈ C := by
    refine ⟨inferInstance, fun n hn => bad ?_⟩
    have h := (nilpotent_image_iff_commWords (MonoidHom.id G) t).mpr
      ⟨n, by simpa only [MonoidHom.ker_id] using hn⟩
    have image : (MonoidHom.id G) '' t = t := by ext x; simp
    rwa [image] at h
  have bound : ∀ A ⊆ C, IsChain (· ≤ ·) A → ∀ x ∈ A,
      ∃ K ∈ C, ∀ J ∈ A, J ≤ K := by
    intro A sub chain x hx
    have directed : DirectedOn (· ≤ ·) A := chain.directedOn
    refine ⟨sSup A, ⟨sSup_normal A (fun N hN => (sub hN).1), ?_⟩, fun _ => le_sSup⟩
    intro n hWords
    obtain ⟨K, hK, subsetK⟩ := finite_subset_directed_sSup A ⟨x, hx⟩ directed
      (commWords t n) (commWords_finite ht n) hWords
    exact (sub hK).2 n subsetK
  obtain ⟨N, _, maximal⟩ := zorn_le_nonempty₀ C bound ⊥ bottom
  exact ⟨N, maximal⟩

/-- A maximal quotient preserving finite-generation nonnilpotence exists.
Every further quotient by a nontrivial normal subgroup kills that obstruction. -/
theorem exists_maximal_nonnilpotent_image {G : Type*} [Group G] (t : Set G)
    (ht : t.Finite) (bad : ¬ Group.IsNilpotent (closure t)) :
    ∃ (N : Subgroup G) (_normal : N.Normal),
      let f := QuotientGroup.mk' N
      ¬ Group.IsNilpotent (closure (f '' t)) ∧
        ∀ (M : Subgroup (G ⧸ N)) (_normalM : M.Normal), M ≠ ⊥ →
          Group.IsNilpotent (closure ((QuotientGroup.mk' M) '' (f '' t))) := by
  obtain ⟨N, maximal⟩ := exists_maximal_obstruction_kernel t ht bad
  let : N.Normal := maximal.prop.1
  let f := QuotientGroup.mk' N
  refine ⟨N, inferInstance, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := (nilpotent_image_iff_commWords f t).mp h
    exact maximal.prop.2 n (by simpa only [f, QuotientGroup.ker_mk'] using hn)
  · intro M normalM nontrivial
    let : M.Normal := normalM
    let g := QuotientGroup.mk' M
    let K := M.comap f
    have contains : N ≤ K := by
      rw [← QuotientGroup.ker_mk' N]
      exact MonoidHom.ker_le_comap f M
    have larger : K ≠ N := by
      intro equal
      apply nontrivial
      have image := congrArg (Subgroup.map f) equal
      change (M.comap f).map f = N.map f at image
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at image
      simpa only [f, ← QuotientGroup.ker_mk' N, Subgroup.map_ker_self] using image
    by_contra h
    have badK : preservesObstruction t K := by
      refine ⟨Subgroup.Normal.comap normalM f, ?_⟩
      intro n hn
      apply h
      rw [Set.image_image]
      have ker : (g.comp f).ker = K := by
        change (g.comp f).ker = M.comap f
        rw [← MonoidHom.comap_ker]
        simp only [g, QuotientGroup.ker_mk']
      exact (nilpotent_image_iff_commWords (g.comp f) t).mpr ⟨n, ker.symm ▸ hn⟩
    exact larger (le_antisymm (maximal.2 badK contains) contains)

/-- If the frozen proposition holds, it has a witness with a fixed finite
conjugate obstruction that vanishes in every proper quotient. -/
theorem exists_quotient_minimal_witness (witness : wishpool_target_prop) :
    ∃ (G : Type) (_ : Group G) (a : G),
      (∀ x : G, engelWord a x 4 = 1) ∧
      ∃ t : Set G, t.Finite ∧ t ⊆ Group.conjugatesOfSet ({a} : Set G) ∧
        ¬ Group.IsNilpotent (closure t) ∧
        ∀ (M : Subgroup G) (_normal : M.Normal), M ≠ ⊥ →
          Group.IsNilpotent (closure ((QuotientGroup.mk' M) '' t)) := by
  obtain ⟨G, _, a, right, t, finiteT, conjugates, bad⟩ :=
    finite_conjugate_witness.mp witness
  obtain ⟨N, normal, badImage, further⟩ := exists_maximal_nonnilpotent_image t finiteT bad
  let : N.Normal := normal
  let f := QuotientGroup.mk' N
  refine ⟨G ⧸ N, inferInstance, f a, ?_, f '' t, finiteT.image f, ?_, badImage, further⟩
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← map_engelWord f, right y, map_one]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hConj⟩ := Group.mem_conjugatesOfSet_iff.mp (conjugates hx)
    rw [Set.mem_singleton_iff.mp hb] at hConj
    obtain ⟨g, hg⟩ := isConj_iff.mp hConj
    refine Group.mem_conjugatesOfSet_iff.mpr ⟨f a, by simp, isConj_iff.mpr ⟨f g, ?_⟩⟩
    simpa only [map_mul, map_inv] using congrArg f hg


/-- Once all commutators of one length land in a normal subgroup,
all longer commutators land there as well. -/
private theorem commWords_subset_normal_of_le {G : Type*} [Group G]
    {t : Set G} {N : Subgroup G} [N.Normal] {n m : ℕ} (depth : n ≤ m)
    (contained : commWords t n ⊆ N) : commWords t m ⊆ N := by
  induction m, depth using Nat.le_induction with
  | base => exact contained
  | succ m _ ih =>
    rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    exact commutator_mem_commutator (ih ha) (mem_top b) |>
      (commutator_le_left N ⊤)

/-- In a quotient-minimal witness, any two nontrivial normal subgroups
have a nontrivial intersection. -/
theorem quotient_minimal_normal_inf_ne_bot {G : Type*} [Group G] (t : Set G)
    (obstruction : ¬ Group.IsNilpotent (closure t))
    (nilpotent_images : ∀ (M : Subgroup G) (_ : M.Normal), M ≠ ⊥ →
      Group.IsNilpotent (closure ((QuotientGroup.mk' M) '' t)))
    {A B : Subgroup G} [A.Normal] [B.Normal] (a_nontrivial : A ≠ ⊥) (b_nontrivial : B ≠ ⊥) :
    A ⊓ B ≠ ⊥ := by
  intro trivial
  obtain ⟨a, ha⟩ := (nilpotent_image_iff_commWords (QuotientGroup.mk' A) t).1
    (nilpotent_images A inferInstance a_nontrivial)
  obtain ⟨b, hb⟩ := (nilpotent_image_iff_commWords (QuotientGroup.mk' B) t).1
    (nilpotent_images B inferInstance b_nontrivial)
  have ha' : commWords t a ⊆ A := by simpa only [QuotientGroup.ker_mk'] using ha
  have hb' : commWords t b ⊆ B := by simpa only [QuotientGroup.ker_mk'] using hb
  have simultaneous : commWords t (max a b) ⊆ A ⊓ B := fun _ hx =>
    ⟨commWords_subset_normal_of_le (le_max_left _ _) ha' hx,
      commWords_subset_normal_of_le (le_max_right _ _) hb' hx⟩
  have annihilated : commWords t (max a b) ⊆ (MonoidHom.id G).ker := by
    rw [MonoidHom.ker_id, ← trivial]
    exact simultaneous
  have nilpotent := (nilpotent_image_iff_commWords (MonoidHom.id G) t).2 ⟨_, annihilated⟩
  have image : (MonoidHom.id G) '' t = t := by ext x; simp
  rw [image] at nilpotent
  exact obstruction nilpotent

end RightFourEngel

#print axioms RightFourEngel.exists_maximal_nonnilpotent_image
#print axioms RightFourEngel.exists_quotient_minimal_witness

#print axioms RightFourEngel.quotient_minimal_normal_inf_ne_bot
