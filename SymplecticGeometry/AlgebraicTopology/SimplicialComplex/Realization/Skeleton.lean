/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import SymplecticGeometry.Topology.UnitInterval
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-!
# Paths in a triangulated space compress into its skeleta; pieces of the `1`-skeleton

Let `K` be a simplicial complex and `f : Realization K ≃ₜ B` a homeomorphism. Write `Bₙ` for
the image under `f` of the realization of the `n`-skeleton of `K`. This file shows:

* for `n ≥ 1`, every path of `B` between two points of `Bₙ` is homotopic, relative to its
  endpoints, to a path in `Bₙ`
  (`AbstractSimplicialComplex.exists_path_homotopic_image_range_realizationMap_skeleton`);
  for `n = 1` this says that loops of `B` at a point of the `1`-skeleton are homotopic to loops
  in the `1`-skeleton;
* for `n ≥ 1`, two points of `Bₙ` are joined in `Bₙ` exactly when they are joined in `B`
  (`AbstractSimplicialComplex.joined_image_range_realizationMap_skeleton_iff`), so `Bₙ` is path
  connected when `B` is
  (`AbstractSimplicialComplex.isPathConnected_image_range_realizationMap_skeleton`);
* for every `n`, the inclusion of `Bₙ` into `B` is `n`-connected
  (`AbstractSimplicialComplex.isNConnected_subtypeVal_image_range_realizationMap_skeleton`), so
  it is surjective on singular homology in each degree `m ≤ n`, with any coefficient ring
  (`AbstractSimplicialComplex.surjective_singularHomologyMap_image_range_realizationMap_skeleton`).

These are read off the general statements for CW complexes in Tau Ceti
(`TauCeti.exists_path_homotopic_skeletonLT`, `TauCeti.exists_joined_skeletonLT`,
`TauCeti.isNConnected_inclusion_skeletonLT`, `ContinuousMap.IsNConnected.epi_singularHomologyMap`),
applied to the CW structure `AbstractSimplicialComplex.realizationCWComplex` of the realization,
whose CW `n`-skeleton is the realization of the `n`-skeleton of `K`
(`AbstractSimplicialComplex.skeleton_realizationCWComplex`). That CW structure needs a linear
order on the vertices; the statements here do not, so the proofs choose one.

The file also cuts the image of the `1`-skeleton into small pieces. For `K` with finitely many
vertices and a continuous injective map `f` out of its realization, the image under `f` of the
realization of the `1`-skeleton is the union of finitely many compact connected sets, each inside
a member of a given open cover, any two of which meet in finitely many points
(`AbstractSimplicialComplex.exists_finite_cover_image_skeleton_one`). Each edge is an arc
(`AbstractSimplicialComplex.exists_continuous_injective_range_eq_range_faceInclusion`), and is
cut into short arcs by `exists_finite_cover_range_unitInterval`; the pieces are these arcs and
the vertices. Arcs of two distinct edges meet only at vertices
(`AbstractSimplicialComplex.mem_range_vertex_of_mem_range_faceInclusion_of_ne`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 1.26 and Corollary 4.12.
-/

public section

universe u

open Set Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {B : Type*} [TopologicalSpace B]

/-- **Paths compress into the `n`-skeleton of a triangulation**, for `n ≥ 1`: if
`f : Realization K ≃ₜ B`, every path of `B` between two points of the image under `f` of the
realization of the `n`-skeleton of `K` is homotopic, relative to its endpoints, to a path in that
image. -/
theorem exists_path_homotopic_image_range_realizationMap_skeleton {n : ℕ} (hn : 0 < n)
    (f : Realization K ≃ₜ B) {a b : f '' range (realizationMap (K.skeleton_le n))}
    (γ : Path (a : B) b) :
    ∃ γ' : Path a b, (γ'.map continuous_subtypeVal).Homotopic γ := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have hA := skeleton_realizationCWComplex K n
  have hAC : range (realizationMap (K.skeleton_le n)) ⊆ univ := subset_univ _
  -- The points of the skeleton over the endpoints.
  let a' : range (realizationMap (K.skeleton_le n)) :=
    ⟨f.symm a, by simpa [f.image_eq_preimage_symm] using a.property⟩
  let b' : range (realizationMap (K.skeleton_le n)) :=
    ⟨f.symm b, by simpa [f.image_eq_preimage_symm] using b.property⟩
  -- Read `γ` in the CW complex `univ ⊆ Realization K`.
  let e : C(B, (univ : Set (Realization K))) :=
    ⟨fun y ↦ ⟨f.symm y, mem_univ _⟩, by fun_prop⟩
  let γ₁ : Path (inclusion hAC a') (inclusion hAC b') :=
    (γ.map e.continuous).cast (Subtype.ext (by simp [e, a'])) (Subtype.ext (by simp [e, b']))
  obtain ⟨γ₂, hγ₂⟩ := TauCeti.exists_path_homotopic_skeletonLT hn hA hAC γ₁
  -- Push the compressed path back to `B`.
  let r : C((univ : Set (Realization K)), B) := ⟨fun x ↦ f x, by fun_prop⟩
  refine ⟨(γ₂.map (f.image _).continuous).cast (Subtype.ext (by simp [a']))
      (Subtype.ext (by simp [b'])), ?_⟩
  have h := (hγ₂.map r).pathCast (x₂ := (a : B)) (x₃ := (b : B)) (by simp [r, a'])
    (by simp [r, b'])
  convert h using 1 <;> ext t <;> simp [r, γ₁, e]

/-- **Two points of the `n`-skeleton of a triangulation are joined in it exactly when they are
joined in the whole space**, for `n ≥ 1`: if `f : Realization K ≃ₜ B`, two points of the image
under `f` of the realization of the `n`-skeleton are joined by a path in that image if and only
if they are joined by a path in `B`. -/
theorem joined_image_range_realizationMap_skeleton_iff {n : ℕ} (hn : 0 < n)
    (f : Realization K ≃ₜ B) {a b : f '' range (realizationMap (K.skeleton_le n))} :
    Joined (a : B) b ↔ Joined a b :=
  ⟨fun ⟨γ⟩ ↦ (exists_path_homotopic_image_range_realizationMap_skeleton hn f γ).elim
    fun γ' _ ↦ ⟨γ'⟩, fun h ↦ h.map continuous_subtypeVal⟩

/-- **The `n`-skeleton of a triangulation of a path-connected space is path connected**, for
`n ≥ 1`: if `f : Realization K ≃ₜ B` and `B` is path connected, so is the image under `f` of the
realization of the `n`-skeleton of `K`. -/
theorem isPathConnected_image_range_realizationMap_skeleton [PathConnectedSpace B] {n : ℕ}
    (hn : 0 < n) (f : Realization K ≃ₜ B) :
    IsPathConnected (f '' range (realizationMap (K.skeleton_le n))) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  obtain ⟨y⟩ := ‹PathConnectedSpace B›.nonempty
  obtain ⟨⟨x, hx'⟩, -⟩ := TauCeti.exists_joined_skeletonLT (skeleton_realizationCWComplex K n)
    (subset_univ _) ⟨f.symm y, mem_univ _⟩
  refine isPathConnected_iff_pathConnectedSpace.2 ⟨⟨⟨f x, mem_image_of_mem f hx'⟩⟩, fun a b ↦ ?_⟩
  exact (joined_image_range_realizationMap_skeleton_iff hn f).1 (PathConnectedSpace.joined _ _)

/-- **The inclusion of the `n`-skeleton of a triangulation is `n`-connected**: if
`f : Realization K ≃ₜ B`, the inclusion into `B` of the image under `f` of the realization of the
`n`-skeleton of `K` is an `n`-connected map. -/
theorem isNConnected_subtypeVal_image_range_realizationMap_skeleton (n : ℕ)
    (f : Realization K ≃ₜ B) :
    (⟨((↑) : f '' range (realizationMap (K.skeleton_le n)) → B), continuous_subtypeVal⟩ :
      C(_, B)).IsNConnected n := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have h := TauCeti.isNConnected_inclusion_skeletonLT (skeleton_realizationCWComplex K n)
    (subset_univ _)
  exact ((f.image _).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    ((Homeomorph.Set.univ _).trans f).isWeakHomotopyEquivalence (by ext; simp)).2 h

/-- **The `n`-skeleton of a triangulation carries the homology up to degree `n`**: if
`f : Realization K ≃ₜ B` and `m ≤ n`, the map `H_m(Bₙ; R) → H_m(B; R)` induced by the inclusion
into `B` of the image `Bₙ` under `f` of the realization of the `n`-skeleton of `K` is surjective,
for every coefficient ring `R`. -/
theorem surjective_singularHomologyMap_image_range_realizationMap_skeleton {B : Type u}
    [TopologicalSpace B] (R : Type u) [Ring R] {m n : ℕ} (hm : m ≤ n) (f : Realization K ≃ₜ B) :
    Function.Surjective (ContinuousMap.singularHomologyMap R m
      ⟨((↑) : f '' range (realizationMap (K.skeleton_le n)) → B), continuous_subtypeVal⟩) :=
  (ModuleCat.epi_iff_surjective _).1
    ((isNConnected_subtypeVal_image_range_realizationMap_skeleton n f).epi_singularHomologyMap R hm)

/-! ### Cutting the `1`-skeleton into small pieces -/

/-- **An edge of the realization is an arc**: the closed simplex of a face `σ` with two vertices
is the range of a continuous injective map from the unit interval. -/
theorem exists_continuous_injective_range_eq_range_faceInclusion (σ : Face K)
    (hσ : σ.val.card = 2) :
    ∃ γ : unitInterval → Realization K, Continuous γ ∧ Function.Injective γ ∧
      range γ = range (faceInclusion K σ) := by
  classical
  obtain ⟨u, v, huv, hσuv⟩ := Finset.card_eq_two.1 hσ
  have hmem (w : ι) (hw : w ∈ σ.val) : Finsupp.single w (1 : ℝ) ∈
      convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
  let b : StandardSimplex σ.val := ⟨_, hmem u (by simp [hσuv])⟩
  let c : StandardSimplex σ.val := ⟨_, hmem v (by simp [hσuv])⟩
  have hval (s : unitInterval) (w : ι) :
      (faceInclusion K σ (StandardSimplex.lineMap b c s)).val w =
        (1 - s) * Finsupp.single u 1 w + s * Finsupp.single v 1 w := by
    rw [faceInclusion_val, StandardSimplex.lineMap_apply]
  refine ⟨faceInclusion K σ ∘ StandardSimplex.lineMap b c,
    (continuous_faceInclusion K σ).comp (StandardSimplex.continuous_lineMap b c), ?_, ?_⟩
  · intro s s' h
    have := congrArg (fun x : Realization K => x.val v) h
    simp only [Function.comp_apply, hval] at this
    exact Subtype.ext (by simpa [huv] using this)
  · refine (range_comp_subset_range _ _).antisymm ?_
    intro x hx
    rw [mem_range_faceInclusion_iff, hσuv] at hx
    have hsum := Realization.sum_eq_one_of_support_subset K x hx
    rw [Finset.sum_pair huv] at hsum
    refine ⟨⟨x.val v, Realization.nonneg K x v, Realization.le_one K x v⟩, Subtype.ext ?_⟩
    ext w
    rw [Function.comp_apply, hval]
    by_cases hwu : w = u
    · subst hwu
      simp [huv]
      linarith
    by_cases hwv : w = v
    · subst hwv
      simp [huv]
    have hw : w ∉ x.val.support := fun h ↦ by simpa [hwu, hwv] using hx h
    simp [Ne.symm hwu, Ne.symm hwv, Finsupp.notMem_support_iff.1 hw]

/-- A point of the realization whose support has at most one vertex is a vertex. -/
theorem Realization.mem_range_vertex_of_card_support_le_one {x : Realization K}
    (hx : x.val.support.card ≤ 1) : x ∈ range (vertex K) := by
  have hpos : x.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (le_antisymm hx hpos.card_pos)
  exact ⟨w, (Realization.eq_vertex_of_support_eq K x hw).symm⟩

/-- The closed simplices of two distinct edges meet only at vertices. -/
theorem mem_range_vertex_of_mem_range_faceInclusion_of_ne {σ τ : Face K} (hσ : σ.val.card = 2)
    (hτ : τ.val.card = 2) (hστ : σ ≠ τ) {x : Realization K}
    (hxσ : x ∈ range (faceInclusion K σ)) (hxτ : x ∈ range (faceInclusion K τ)) :
    x ∈ range (vertex K) := by
  classical
  rw [mem_range_faceInclusion_iff] at hxσ hxτ
  refine Realization.mem_range_vertex_of_card_support_le_one
    (not_lt.1 fun h ↦ hστ (Subtype.ext ?_))
  have h' := h.trans_le (Finset.card_le_card (Finset.subset_inter hxσ hxτ))
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [hσ]; exact h')).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hτ]; exact h'))

/-- The realization of the `1`-skeleton is made of the vertices and the closed simplices of the
faces with two vertices. -/
theorem range_realizationMap_skeleton_one :
    range (realizationMap (K.skeleton_le 1)) =
      range (vertex K) ∪ ⋃ (σ : Face K) (_ : σ.val.card = 2), range (faceInclusion K σ) := by
  classical
  ext x
  rw [range_realizationMap_skeleton, mem_ofPred_eq, mem_union, mem_iUnion₂]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h.lt_or_eq with h | h
    · exact .inl (Realization.mem_range_vertex_of_card_support_le_one (Nat.lt_succ_iff.1 h))
    · exact .inr ⟨⟨x.val.support, support_mem K x⟩, h, by rw [mem_range_faceInclusion_iff]⟩
  · rintro (⟨v, rfl⟩ | ⟨σ, hσ, hx⟩)
    · simp
    · rw [mem_range_faceInclusion_iff] at hx
      exact (Finset.card_le_card hx).trans hσ.le

/-- **The image of the `1`-skeleton cut into pieces subordinate to an open cover**: let `K` have
finitely many vertices, and let `f : Realization K → X` be continuous and injective. If open sets
`O i` cover the image under `f` of the realization of the `1`-skeleton of `K`, that image is the
union of a finite set `P` of compact connected sets, each contained in some `O i`, any two distinct
members of which meet in a finite set. -/
theorem exists_finite_cover_image_skeleton_one [Finite ι] {X : Type*} [TopologicalSpace X]
    {f : Realization K → X} (hf : Continuous f) (hf' : Function.Injective f) {κ : Type*}
    {O : κ → Set X} (hO : ∀ i, IsOpen (O i))
    (hfO : f '' range (realizationMap (K.skeleton_le 1)) ⊆ ⋃ i, O i) :
    ∃ P : Finset (Set X), (∀ A ∈ P, IsCompact A ∧ IsConnected A ∧ ∃ i, A ⊆ O i) ∧
      (P : Set (Set X)).Pairwise (fun A B ↦ (A ∩ B).Finite) ∧
      ⋃₀ (P : Set (Set X)) = f '' range (realizationMap (K.skeleton_le 1)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [range_realizationMap_skeleton_one, image_union, image_iUnion₂] at hfO ⊢
  -- The edges of `K`, each an arc, cut into short arcs.
  let E := {σ : Face K // σ.val.card = 2}
  choose γ hγc hγi hγr using fun e : E ↦
    exists_continuous_injective_range_eq_range_faceInclusion e.val e.property
  choose Q hQ hQp hQr using fun e : E ↦ exists_finite_cover_range_unitInterval
    (hf.comp (hγc e)) (hf'.comp (hγi e)) hO (by
      rw [range_comp, hγr]
      exact hfO.trans' (subset_union_right.trans'
        (subset_iUnion₂ (s := fun σ (_ : σ.val.card = 2) ↦ f '' range (faceInclusion K σ))
          e.val e.property)))
  have hQr' (e : E) : ⋃₀ (Q e : Set (Set X)) = f '' range (faceInclusion K e.val) := by
    rw [hQr, range_comp, hγr]
  let V : Finset (Set X) := Finset.univ.image fun v ↦ {f (vertex K v)}
  have hV {A : Set X} : A ∈ V ↔ ∃ v, A = {f (vertex K v)} := by simp [V, eq_comm]
  refine ⟨V ∪ Finset.univ.biUnion Q, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · obtain ⟨v, rfl⟩ := hV.1 hA
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hfO (.inl (mem_image_of_mem f (mem_range_self v))))
      exact ⟨isCompact_singleton, isConnected_singleton, i, singleton_subset_iff.2 hi⟩
    · obtain ⟨e, -, hA⟩ := Finset.mem_biUnion.1 hA
      exact hQ e A hA
  · intro A hA B hB hne
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hA hB
    rcases hA with hA | ⟨e, -, hA⟩
    · obtain ⟨v, rfl⟩ := hV.1 hA
      exact (subsingleton_singleton.anti inter_subset_left).finite
    rcases hB with hB | ⟨e', -, hB⟩
    · obtain ⟨v, rfl⟩ := hV.1 hB
      exact (subsingleton_singleton.anti inter_subset_right).finite
    by_cases he : e = e'
    · subst he
      exact hQp e hA hB hne
    -- Arcs of two distinct edges meet only at vertices.
    refine ((finite_range (vertex K)).image f).subset ?_
    rintro y ⟨hyA, hyB⟩
    obtain ⟨x, hx, rfl⟩ := (hQr' e).subset (subset_sUnion_of_mem hA hyA)
    obtain ⟨x', hx', hxx'⟩ := (hQr' e').subset (subset_sUnion_of_mem hB hyB)
    exact mem_image_of_mem f (mem_range_vertex_of_mem_range_faceInclusion_of_ne e.property
      e'.property (fun h ↦ he (Subtype.ext h)) hx (hf' hxx' ▸ hx'))
  · rw [Finset.coe_union, sUnion_union, Finset.coe_biUnion]
    simp only [Finset.coe_univ, mem_univ, iUnion_true, sUnion_iUnion, hQr']
    congr 1
    · rw [Finset.coe_image, Finset.coe_univ, image_univ, sUnion_range, iUnion_singleton_eq_range,
        ← range_comp f, Function.comp_def]
    · ext y
      simp only [mem_iUnion]
      exact ⟨fun ⟨e, hy⟩ ↦ ⟨e.val, e.property, hy⟩, fun ⟨σ, hσ, hy⟩ ↦ ⟨⟨σ, hσ⟩, hy⟩⟩

end AbstractSimplicialComplex
