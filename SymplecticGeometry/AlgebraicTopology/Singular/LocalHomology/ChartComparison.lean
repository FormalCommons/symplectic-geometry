/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Stratification.CellLike
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall
import TauCeti.Topology.Stratification.Dimension
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.NhdsSetColimit
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# Comparing local homology at two points of a chart ball

Let `M` be a Hausdorff space, `φ : M → E` an open partial homeomorphism into a real normed
space, and `L ⊆ φ.target` a compact set that is star-convex about `φ x` and about `φ y`, for two
points `x, y` of the source with `φ x, φ y ∈ L`. By Tau Ceti's
`TauCeti.isIso_localHomologyRestriction_symm_image`, both restrictions
`Hₖ(M, M ∖ φ.symm '' L) ⟶ Hₖ(M, M ∖ {x})` and `Hₖ(M, M ∖ φ.symm '' L) ⟶ Hₖ(M, M ∖ {y})` are
isomorphisms. The isomorphism `TauCeti.localHomologyChartIso` from `Hₖ(M, M ∖ {x})` to
`Hₖ(M, M ∖ {y})` inverts the first and follows it by the second. It is characterized by
`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`, and it is natural in the
coefficient object (`TauCeti.localHomologyChartIso_hom_coefficient_naturality`), since the
restrictions are (`TauCeti.localHomologyRestriction_coefficient_naturality`), as special cases of
the maps `TauCeti.localHomologyMap` induced by continuous maps, which are natural in the
coefficients too (`TauCeti.localHomologyMap_coefficient_naturality`).

Tau Ceti's transport `TauCeti.localHomologyTransport` along path classes does the same job on a
space with a `ChartedSpace` structure, and agrees with this isomorphism there along a path inside
`φ.symm '' L` (`TauCeti.localHomologyChartIso_hom_eq_localHomologyTransport`). The isomorphism
here asks for no such structure, so it applies to manifolds with boundary given by Tau Ceti's
`TauCeti.IsManifoldBoundaryPair`, which carry none. For these, the last section gives, at a
point `x ∉ B` of a manifold `M` with boundary `B` and inside any neighbourhood of `x`, an interior
chart read in `ULift (EuclideanSpace ℝ (Fin m))` and a closed ball about the value of `x` whose
image is a neighbourhood of `x`, so that every point of that image comes with the data above
(`TauCeti.IsManifoldBoundaryPair.exists_closedBall_mem_nhds_of_notMem`). Tau Ceti's
`TauCeti.exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction` is the analogue for a
`ChartedSpace`, for one coefficient object and one degree at a time; the choice of the ball here
is the one of its proof, and the chart of `M` is read from a chart of the subspace `univ` as in
`TauCeti.IsManifoldBoundaryPair.exists_isCollar_of_mem_nhds`.

The isomorphism does not change when `L` is replaced by a smaller compact set with the same
properties (`TauCeti.localHomologyChartIso_eq_of_subset`). With coefficients in an abelian
category whose filtered colimits are exact, such as a category of modules, it is also compatible
with restriction along a preconnected set `S ⊆ φ.symm '' L` about each of whose points `L` is
star-convex: restricting from `S` to `x` and applying the isomorphism gives the restriction from
`S` to `y`, in every degree
(`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_isPreconnected`). Exactness
makes `Hₖ(M, M ∖ S)` the colimit of the groups `Hₖ(M, M ∖ U)` over the neighbourhoods `U` of `S`
(`TauCeti.isColimitComplPairCocone`), so that maps out of it are determined on these
(`TauCeti.localHomology_hom_ext_of_forall_mem_nhdsSet`, in its own file), and the proof works
with morphisms only. For a fixed `U`, near each point of `S` the restrictions from `U` to
points factor through a small ball of the chart, as in Hatcher's proof of Lemma 3.27; carried
back to `x` by the isomorphism, they form a locally constant function on `S`. The
open-and-closed argument is that of `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`,
for a class along an open set of a `ChartedSpace`, adapted to restrictions along any subset of a
chart of a Hausdorff space.

Along a path the same compatibility holds with coefficients in any abelian category with
coproducts, and for any set `S` that contains the path, which need not lie in the chart
(`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_path`). The proof uses
neither elements nor colimits. For a path `γ` from `x` to `y`, the slices `m ↦ (m, t)` of
`M × I` meet the graph of `γ` only at `(γ t, t)`, so they map `Hₖ(M, M ∖ {γ t})` to the local
homology of `M × I` along the graph. The homotopy `(τ, m) ↦ (m, τ)` between the slices at `0`
and `1` keeps every point outside `S` off the graph. By Tau Ceti's homotopy invariance
`TauCeti.localHomologyMap_eq_of_homotopy`, restricting from `S` to `x` and mapping by the slice
at `0` agrees with restricting to `y` and mapping by the slice at `1`
(`TauCeti.localHomologyRestriction_comp_localHomologyMap_prodMk_const_zero_eq_one`). Applied to
`S` and to `φ.symm '' L`, this gives the claim, since the slice at `1` is a split monomorphism
when the path lies in the source of the chart
(`TauCeti.isSplitMono_localHomologyMap_prodMk_const`). For this,
excise to `φ.source × I` (`TauCeti.isIso_localHomologyMap`); there the map
`(m, s) ↦ φ m - φ (γ s) + φ (γ t)` sends exactly the graph to `φ (γ t)`, and composed with the
slice it is the open embedding `φ`, which induces an isomorphism.

## Main definitions and results

* `TauCeti.localHomologyChartIso`: the isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(M, M ∖ {y})` through a
  compact set of a chart, star-convex about both points.
* `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`: its characterization.
* `TauCeti.localHomologyChartIso_hom_coefficient_naturality`: its naturality in the coefficients.
* `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_isPreconnected`: its
  compatibility with restriction along a preconnected set in the chart.
* `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_path`: its compatibility
  with restriction along a set that contains a path in the chart, for any coefficients;
  `TauCeti.localHomologyRestriction_range_comp_localHomologyChartIso_hom` for the image of the
  path.
* `TauCeti.IsManifoldBoundaryPair.exists_closedBall_mem_nhds_of_notMem`: such data near an
  interior point of a manifold with boundary.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: the comparison of
  the local homology groups `Hₙ(M | x)` through `Hₙ(M | B)` for a ball `B` in a chart, and the
  proof of Lemma 3.27, for the local constancy of the restrictions of a class to points.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology

open scoped unitInterval

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section Coefficients

variable {M : Type w} [TopologicalSpace M] {R} {R' : A}

/-- **Maps of local homology are natural in the coefficients.** For a continuous map
`j : M → N` and `j ⁻¹' T ⊆ S`, the map `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` commutes with the maps
induced by a morphism of coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyMap_coefficient_naturality {N : Type w} [TopologicalSpace N] (ψ : R ⟶ R')
    (j : C(M, N)) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j h k ≫
        (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        localHomologyMap R' j h k := by
  rw [localHomologyMap_def, localHomologyMap_def]
  exact TopPair.singularHomologyMap_singularHomologyCoefficientMap ψ _ k

/-- **Restrictions of local homology are natural in the coefficients.** For `S ⊆ T`, the
restriction `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` commutes with the maps induced by a morphism of
coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyRestriction_coefficient_naturality (ψ : R ⟶ R') {S T : Set M} (h : S ⊆ T)
    (k : ℕ) :
    localHomologyRestriction R h k ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        localHomologyRestriction R' h k := by
  have := localHomologyMap_coefficient_naturality ψ (ContinuousMap.id M) (S := T) (T := S) h k
  -- `localHomologyMap_id` gives the restriction from `T` to `ContinuousMap.id M ⁻¹' S`, which
  -- is `S` by definition; the implicit arguments must be named since `h` alone does not fix them.
  rwa [localHomologyMap_id R (S := T) (T := S) h, localHomologyMap_id R' (S := T) (T := S) h]
    at this

end Coefficients

section Graph

/-! ### Slices into the graph of a path

For a path `γ` in `M`, the slices `m ↦ (m, t)` of `M × I` meet the graph `{p | p.1 = γ p.2}` of
`γ` in the single point `(γ t, t)`, so they induce maps from `Hₖ(M, M ∖ {γ t})` to the local
homology of `M × I` along the graph. -/

variable {M : Type w} [TopologicalSpace M] {x y : M}

/-- **The slices at the two ends of a path agree.** Let `γ` be a path from `x` to `y` that runs
in `S`. Restricting `Hₖ(M, M ∖ S)` to `x` and mapping it by the slice `m ↦ (m, 0)` into the local
homology of `M × I` along the graph of `γ` is the same as restricting it to `y` and mapping it by
the slice `m ↦ (m, 1)`. -/
theorem localHomologyRestriction_comp_localHomologyMap_prodMk_const_zero_eq_one (γ : Path x y)
    {S : Set M} (hγS : ∀ t, γ t ∈ S) (k : ℕ) :
    localHomologyRestriction R
        (singleton_subset_iff.2 (by simpa using hγS 0) : ({x} : Set M) ⊆ S) k ≫
        localHomologyMap R (ContinuousMap.prodMk (.id M) (.const M (0 : I)))
          (by intro m hm; simpa using hm :
            ContinuousMap.prodMk (.id M) (.const M (0 : I)) ⁻¹' {p : M × I | p.1 = γ p.2} ⊆
              {x}) k =
      localHomologyRestriction R
          (singleton_subset_iff.2 (by simpa using hγS 1) : ({y} : Set M) ⊆ S) k ≫
        localHomologyMap R (ContinuousMap.prodMk (.id M) (.const M (1 : I)))
          (by intro m hm; simpa using hm :
            ContinuousMap.prodMk (.id M) (.const M (1 : I)) ⁻¹' {p : M × I | p.1 = γ p.2} ⊆
              {y}) k := by
  -- The homotopy `(τ, m) ↦ (m, τ)` sends `m` into the graph only when `m = γ τ ∈ S`.
  let F : (ContinuousMap.prodMk (.id M) (.const M (0 : I))).Homotopy
      (ContinuousMap.prodMk (.id M) (.const M (1 : I))) :=
    { toContinuousMap := .prodSwap
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  rw [localHomologyRestriction_comp_localHomologyMap,
    localHomologyRestriction_comp_localHomologyMap]
  refine localHomologyMap_eq_of_homotopy R F (fun τ m hm hF ↦ hm ?_) _ _ k
  simp only [← ContinuousMap.Homotopy.coe_toContinuousMap, F, ContinuousMap.prodSwap_apply,
    mem_ofPred_eq] at hF
  exact hF ▸ hγS τ

variable [T2Space M] {E : Type w} [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [T1Space E]

/-- **A slice into the graph of a path in a chart is a split monomorphism.** Let `γ` be a path
that runs in the source of an open partial homeomorphism `φ : M → E` into a `T₁` topological
additive group, and `Γ` its graph. The map `Hₖ(M, M ∖ {z}) ⟶ Hₖ(M × I, M × I ∖ Γ)` induced by the
slice `m ↦ (m, t)`, for which `z` is necessarily `γ t`, has a left inverse. -/
theorem isSplitMono_localHomologyMap_prodMk_const (φ : OpenPartialHomeomorph M E) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ φ.source) {t : I} {z : M}
    (h : ContinuousMap.prodMk (.id M) (.const M t) ⁻¹' {p : M × I | p.1 = γ p.2} ⊆ {z})
    (k : ℕ) :
    IsSplitMono (localHomologyMap R (ContinuousMap.prodMk (.id M) (.const M t)) h k) := by
  obtain rfl : γ t = z := h (by simp)
  let Γ := {p : M × I | p.1 = γ p.2}
  -- Excision along the open embedding `φ.source × I → M × I`, whose image contains the graph.
  let ι : C(φ.source × I, M × I) := ⟨Prod.map Subtype.val id, by fun_prop⟩
  have hι : IsOpenEmbedding ι := φ.open_source.isOpenEmbedding_subtypeVal.prodMap .id
  have hΓ : IsClosed Γ := isClosed_eq continuous_fst (γ.continuous.comp continuous_snd)
  have hΓι : Γ ⊆ range ι := fun p (hp : p.1 = γ p.2) ↦ ⟨(⟨p.1, hp ▸ hγ p.2⟩, p.2), rfl⟩
  have := isIso_localHomologyMap R ι hι rfl hΓ hΓι k
  let z' : φ.source := ⟨γ t, hγ t⟩
  let s : C(φ.source, M) := ContinuousMap.subtypeVal _
  have hs : s ⁻¹' {γ t} ⊆ {z'} := (ContinuousMap.preimage_subtypeVal_singleton _ z').subset
  have : IsIso (localHomologyMap R s hs k) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding R s
      φ.open_source.isOpenEmbedding_subtypeVal (a := z') rfl hs k
  let i : C(φ.source, φ.source × I) := .prodMk (.id _) (.const _ t)
  have hi : i ⁻¹' (ι ⁻¹' Γ) ⊆ {z'} := fun m hm ↦ Subtype.ext hm
  have hsq : localHomologyMap R s hs k ≫
        localHomologyMap R (ContinuousMap.prodMk (.id M) (.const M t)) h k =
      localHomologyMap R i hi k ≫ localHomologyMap R ι subset_rfl k := by
    rw [localHomologyMap_comp, localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ by simp [s, i, ι]) _ k
  -- The left inverse of the slice in `φ.source × I`, through the translation `r`, which composed
  -- with the slice is the open embedding `φ`.
  have hφ : ContinuousOn φ φ.source := φ.continuousOn
  -- The `show` states the function in the form of the continuity proof, through `domRestrict`
  -- on the first factor and through `γ` landing in `φ.source` on the second.
  let r : C(φ.source × I, E) :=
    ⟨fun p ↦ φ p.1 - φ (γ p.2) + φ (γ t),
      show Continuous (fun p : φ.source × I ↦ φ p.1 - φ (γ p.2) + φ (γ t)) from
        ((hφ.domRestrict.comp continuous_fst).sub
          ((hφ.comp_continuous γ.continuous hγ).comp continuous_snd)).add continuous_const⟩
  have hr : r ⁻¹' {φ.source.domRestrict φ z'} ⊆ ι ⁻¹' Γ := fun p hp ↦ by
    simp only [mem_preimage, mem_singleton_iff, r, z', ContinuousMap.coe_mk,
      domRestrict_apply] at hp
    simp only [ι, Γ, mem_preimage, mem_ofPred_eq, ContinuousMap.coe_mk, Prod.map_fst,
      Prod.map_snd, id]
    exact φ.injOn p.1.property (hγ p.2) (by simpa [sub_eq_zero] using hp)
  have hret := localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_comp R
    φ.isOpenEmbedding_restrict z' r i (fun m ↦ by simp [r, i]) hi hr k
  rw [Iso.inv_comp_eq, Category.comp_id] at hret
  have : IsSplitMono (localHomologyMap R i hi k ≫ localHomologyMap R ι subset_rfl k) :=
    .mk' { retraction := inv (localHomologyMap R ι subset_rfl k) ≫ localHomologyMap R r hr k ≫
            (localHomologyIsoOfIsOpenEmbedding R φ.isOpenEmbedding_restrict z' k).inv
           id := by
             rw [Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% hret, Iso.hom_inv_id] }
  rw [(IsIso.eq_inv_comp _).2 hsq]
  infer_instance

end Graph

section Chart

variable {M : Type w} [TopologicalSpace M] [T2Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {L : Set E} (hLc : IsCompact L)
  (hLφ : L ⊆ φ.target) {x y : M} (hx : x ∈ φ.source) (hxL : φ x ∈ L)
  (hLx : StarConvex ℝ (φ x) L) (hy : y ∈ φ.source) (hyL : φ y ∈ L) (hLy : StarConvex ℝ (φ y) L)

/-- **Local homology at two points of a chart ball.** Let `L ⊆ φ.target` be compact and
star-convex about `φ x` and about `φ y`, for points `x, y` of the source of `φ` with
`φ x, φ y ∈ L`. The isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(M, M ∖ {y})` is the inverse of the
restriction `Hₖ(M, M ∖ φ.symm '' L) ⟶ Hₖ(M, M ∖ {x})` followed by the restriction
`Hₖ(M, M ∖ φ.symm '' L) ⟶ Hₖ(M, M ∖ {y})`, both of which are isomorphisms. -/
def localHomologyChartIso (k : ℕ) : localHomology R {x} k ≅ localHomology R {y} k :=
  have hxS : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ x, hxL, φ.left_inv hx⟩
  have hyS : ({y} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ y, hyL, φ.left_inv hy⟩
  have := isIso_localHomologyRestriction_symm_image R φ hLx hLc hLφ hx hxL k
  have := isIso_localHomologyRestriction_symm_image R φ hLy hLc hLφ hy hyL k
  (asIso (localHomologyRestriction R hxS k)).symm ≪≫ asIso (localHomologyRestriction R hyS k)

lemma localHomologyChartIso_hom_def (hxS : ({x} : Set M) ⊆ φ.symm '' L)
    (hyS : ({y} : Set M) ⊆ φ.symm '' L) (k : ℕ) :
    (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom =
      have := isIso_localHomologyRestriction_symm_image R φ hLx hLc hLφ hx hxL k
      inv (localHomologyRestriction R hxS k) ≫ localHomologyRestriction R hyS k :=
  (rfl)

/-- **The characterization of `TauCeti.localHomologyChartIso`.** Its forward map, after the
restriction from `Hₖ(M, M ∖ φ.symm '' L)` to `Hₖ(M, M ∖ {x})`, is the restriction from
`Hₖ(M, M ∖ φ.symm '' L)` to `Hₖ(M, M ∖ {y})`. Since the first restriction is an isomorphism,
this determines it. -/
@[reassoc (attr := simp)]
theorem localHomologyRestriction_comp_localHomologyChartIso_hom
    (hxS : ({x} : Set M) ⊆ φ.symm '' L) (k : ℕ) :
    localHomologyRestriction R hxS k ≫
        (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom =
      localHomologyRestriction R
        (singleton_subset_iff.2 (⟨φ y, hyL, φ.left_inv hy⟩ : y ∈ φ.symm '' L)) k := by
  rw [localHomologyChartIso_hom_def R φ hLc hLφ hx hxL hLx hy hyL hLy hxS, IsIso.hom_inv_id_assoc]

/-- A map out of `Hₖ(M, M ∖ {x})` is the forward map of `TauCeti.localHomologyChartIso` as soon
as it satisfies the characterization
`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`. -/
theorem localHomologyChartIso_hom_eq_of_comp {k : ℕ}
    (f : localHomology R {x} k ⟶ localHomology R {y} k)
    (hxS : ({x} : Set M) ⊆ φ.symm '' L) (hyS : ({y} : Set M) ⊆ φ.symm '' L)
    (hf : localHomologyRestriction R hxS k ≫ f = localHomologyRestriction R hyS k) :
    (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom = f := by
  have := isIso_localHomologyRestriction_symm_image R φ hLx hLc hLφ hx hxL k
  rw [← cancel_epi (localHomologyRestriction R hxS k), hf,
    localHomologyRestriction_comp_localHomologyChartIso_hom]

/-- The inverse of `TauCeti.localHomologyChartIso` from `x` to `y` is the isomorphism from `y`
to `x`. -/
theorem localHomologyChartIso_symm (k : ℕ) :
    (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).symm =
      localHomologyChartIso R φ hLc hLφ hy hyL hLy hx hxL hLx k := by
  have hxS : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ x, hxL, φ.left_inv hx⟩
  have hyS : ({y} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ y, hyL, φ.left_inv hy⟩
  refine Iso.ext (localHomologyChartIso_hom_eq_of_comp R φ hLc hLφ hy hyL hLy hx hxL hLx _ hyS hxS
    ?_).symm
  rw [Iso.symm_hom, Iso.comp_inv_eq, localHomologyRestriction_comp_localHomologyChartIso_hom]

/-- From a point to itself, `TauCeti.localHomologyChartIso` is the identity. -/
@[simp]
theorem localHomologyChartIso_self (k : ℕ) :
    localHomologyChartIso R φ hLc hLφ hx hxL hLx hx hxL hLx k = Iso.refl _ :=
  have hxS : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ x, hxL, φ.left_inv hx⟩
  Iso.ext (localHomologyChartIso_hom_eq_of_comp R φ hLc hLφ hx hxL hLx hx hxL hLx _ hxS hxS
    (Category.comp_id _))

/-- **Composition of `TauCeti.localHomologyChartIso`.** For a third point `z` of the source of
`φ`, with `φ z ∈ L` and `L` star-convex about `φ z`, the isomorphism from `x` to `y` followed by
the one from `y` to `z` is the one from `x` to `z`. -/
@[simp]
theorem localHomologyChartIso_trans {z : M} (hz : z ∈ φ.source) (hzL : φ z ∈ L)
    (hLz : StarConvex ℝ (φ z) L) (k : ℕ) :
    localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k ≪≫
        localHomologyChartIso R φ hLc hLφ hy hyL hLy hz hzL hLz k =
      localHomologyChartIso R φ hLc hLφ hx hxL hLx hz hzL hLz k := by
  have hxS : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ x, hxL, φ.left_inv hx⟩
  have hzS : ({z} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ z, hzL, φ.left_inv hz⟩
  refine Iso.ext (localHomologyChartIso_hom_eq_of_comp R φ hLc hLφ hx hxL hLx hz hzL hLz _ hxS hzS
    ?_).symm
  simp

/-- **`TauCeti.localHomologyChartIso` is natural in the coefficients.** Its forward maps for the
coefficient objects `R` and `R'` commute with the maps induced by a morphism `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyChartIso_hom_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom ≫
        (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        (localHomologyChartIso R' φ hLc hLφ hx hxL hLx hy hyL hLy k).hom := by
  have hxS : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ x, hxL, φ.left_inv hx⟩
  have := isIso_localHomologyRestriction_symm_image R φ hLx hLc hLφ hx hxL k
  rw [← cancel_epi (localHomologyRestriction R hxS k),
    localHomologyRestriction_comp_localHomologyChartIso_hom_assoc,
    localHomologyRestriction_coefficient_naturality,
    localHomologyRestriction_coefficient_naturality_assoc,
    localHomologyRestriction_comp_localHomologyChartIso_hom]

/-- **`TauCeti.localHomologyChartIso` is natural in the coefficients**, for its inverse. -/
@[reassoc]
theorem localHomologyChartIso_inv_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        (localHomologyChartIso R' φ hLc hLφ hx hxL hLx hy hyL hLy k).inv := by
  rw [← Iso.symm_hom, localHomologyChartIso_symm, ← Iso.symm_hom, localHomologyChartIso_symm]
  exact localHomologyChartIso_hom_coefficient_naturality φ hLc hLφ hy hyL hLy hx hxL hLx ψ k

/-- **`TauCeti.localHomologyChartIso` does not depend on the compact set.** For a compact set
`L' ⊆ L` that contains `φ x` and `φ y` and is star-convex about both, the isomorphism through `L'`
is the isomorphism through `L`. -/
theorem localHomologyChartIso_eq_of_subset {L' : Set E} (hL'c : IsCompact L') (hL'L : L' ⊆ L)
    (hxL' : φ x ∈ L') (hL'x : StarConvex ℝ (φ x) L') (hyL' : φ y ∈ L')
    (hL'y : StarConvex ℝ (φ y) L') (k : ℕ) :
    localHomologyChartIso R φ hL'c (hL'L.trans hLφ) hx hxL' hL'x hy hyL' hL'y k =
      localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k := by
  have hxS : ({x} : Set M) ⊆ φ.symm '' L' := singleton_subset_iff.2 ⟨φ x, hxL', φ.left_inv hx⟩
  have hyS : ({y} : Set M) ⊆ φ.symm '' L' := singleton_subset_iff.2 ⟨φ y, hyL', φ.left_inv hy⟩
  have hS : φ.symm '' L' ⊆ φ.symm '' L := image_mono hL'L
  refine Iso.ext (localHomologyChartIso_hom_eq_of_comp R φ hLc hLφ hx hxL hLx hy hyL hLy _
    (hxS.trans hS) (hyS.trans hS) ?_).symm
  rw [← localHomologyRestriction_comp R hxS hS, Category.assoc,
    localHomologyRestriction_comp_localHomologyChartIso_hom, localHomologyRestriction_comp]

/-- **`TauCeti.localHomologyChartIso` is the transport along a path in the chart.** On a
Hausdorff space with a `ChartedSpace` structure modelled on a finite-dimensional space, if `L` is
convex and `γ` is a path from `x` to `y` inside `φ.symm '' L`, the forward map of
`TauCeti.localHomologyChartIso` is Tau Ceti's transport `TauCeti.localHomologyTransport` along
the class of `γ`. -/
theorem localHomologyChartIso_hom_eq_localHomologyTransport [FiniteDimensional ℝ E]
    [ChartedSpace E M] (hL : Convex ℝ L) (γ : Path x y) (hγ : ∀ t, γ t ∈ φ.symm '' L) (k : ℕ) :
    (localHomologyChartIso R φ hLc hLφ hx hxL (hL.starConvex hxL) hy hyL (hL.starConvex hyL)
        k).hom =
      localHomologyTransport R M E k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
  localHomologyChartIso_hom_eq_of_comp R φ hLc hLφ hx hxL _ hy hyL _ _ _ _
    (localHomologyRestriction_comp_localHomologyTransport R φ hL hLc hLφ γ hγ k)

/-- **`TauCeti.localHomologyChartIso` agrees with restriction along a path in the chart.** Let
`γ` be a path from `x` to `y` that runs in a set `S` and in `φ.symm '' L`. Then the restriction
`Hₖ(M, M ∖ S) ⟶ Hₖ(M, M ∖ {x})` followed by the forward map of `TauCeti.localHomologyChartIso`
from `x` to `y` is the restriction `Hₖ(M, M ∖ S) ⟶ Hₖ(M, M ∖ {y})`, in every degree `k` and for
coefficients in any abelian category with coproducts. -/
theorem localHomologyRestriction_comp_localHomologyChartIso_hom_of_path {S : Set M}
    (γ : Path x y) (hγS : ∀ t, γ t ∈ S) (hγL : ∀ t, γ t ∈ φ.symm '' L) (k : ℕ) :
    localHomologyRestriction R
        (singleton_subset_iff.2 (by simpa using hγS 0) : ({x} : Set M) ⊆ S) k ≫
        (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom =
      localHomologyRestriction R
        (singleton_subset_iff.2 (by simpa using hγS 1) : ({y} : Set M) ⊆ S) k := by
  have hγφ : ∀ t, γ t ∈ φ.source := fun t ↦
    ((φ.symm_image_eq_source_inter_preimage hLφ).subset (hγL t)).1
  have hxK : ({x} : Set M) ⊆ φ.symm '' L := singleton_subset_iff.2 (by simpa using hγL 0)
  have h₀ : ContinuousMap.prodMk (.id M) (.const M (0 : I)) ⁻¹' {p : M × I | p.1 = γ p.2} ⊆
      {x} := fun m hm ↦ by simpa using hm
  have h₁ : ContinuousMap.prodMk (.id M) (.const M (1 : I)) ⁻¹' {p : M × I | p.1 = γ p.2} ⊆
      {y} := fun m hm ↦ by simpa using hm
  have := isIso_localHomologyRestriction_symm_image R φ hLx hLc hLφ hx hxL k
  have := isSplitMono_localHomologyMap_prodMk_const R φ γ hγφ h₁ k
  -- Through `φ.symm '' L`, the slice at `0` is the chart comparison followed by the slice at `1`;
  -- the slice at `1` is a monomorphism.
  have hj : (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom ≫
      localHomologyMap R _ h₁ k = localHomologyMap R _ h₀ k := by
    rw [← cancel_epi (localHomologyRestriction R hxK k),
      localHomologyRestriction_comp_localHomologyChartIso_hom_assoc,
      localHomologyRestriction_comp_localHomologyMap_prodMk_const_zero_eq_one R γ hγL]
  rw [← cancel_mono (localHomologyMap R _ h₁ k), Category.assoc, hj,
    localHomologyRestriction_comp_localHomologyMap_prodMk_const_zero_eq_one R γ hγS]

/-- **`TauCeti.localHomologyChartIso` agrees with restriction along the image of a path.** For a
path `γ` from `x` to `y` inside `φ.symm '' L`, the restriction from `Hₖ(M, M ∖ range γ)` to `x`
followed by the forward map of `TauCeti.localHomologyChartIso` is the restriction to `y`. -/
theorem localHomologyRestriction_range_comp_localHomologyChartIso_hom (γ : Path x y)
    (hγL : ∀ t, γ t ∈ φ.symm '' L) (k : ℕ) :
    localHomologyRestriction R (singleton_subset_iff.2 ⟨0, γ.source⟩ : ({x} : Set M) ⊆ range γ)
        k ≫ (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom =
      localHomologyRestriction R
        (singleton_subset_iff.2 ⟨1, γ.target⟩ : ({y} : Set M) ⊆ range γ) k :=
  localHomologyRestriction_comp_localHomologyChartIso_hom_of_path R φ hLc hLφ hx hxL hLx hy hyL
    hLy γ mem_range_self hγL k

end Chart

section Preconnected

variable {M : Type w} [TopologicalSpace M] [T2Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : OpenPartialHomeomorph M E} {L : Set E} (hLc : IsCompact L)
  (hLφ : L ⊆ φ.target) {S : Set M} (hSφ : S ⊆ φ.source ∩ φ ⁻¹' L)
  (hLS : ∀ z ∈ S, StarConvex ℝ (φ z) L)

include hSφ in
/-- **The local step.** For a neighbourhood `U` of a point `z` of `S`, near `z` the restriction
from `U` to a point `w` of `S` is the restriction from `U` to `z` followed by
`TauCeti.localHomologyChartIso`: compare both restrictions through a small ball of the chart
about `φ z`, cut down to `L`, whose image lies in `U`. -/
private lemma eventually_localHomologyRestriction_eq_comp_localHomologyChartIso_hom {k : ℕ}
    {U : Set M} {z : M} (hz : z ∈ S) (hU : U ∈ 𝓝 z) (hzU : ({z} : Set M) ⊆ U) :
    ∀ᶠ w in 𝓝 z, ∀ (hw : w ∈ S) (hwU : ({w} : Set M) ⊆ U),
      localHomologyRestriction R hwU k =
        localHomologyRestriction R hzU k ≫
          (localHomologyChartIso R φ hLc hLφ (hSφ hz).1 (hSφ hz).2 (hLS z hz) (hSφ hw).1
            (hSφ hw).2 (hLS w hw) k).hom := by
  obtain ⟨hzφ, hzL⟩ := hSφ hz
  obtain ⟨r, hr, hrφ, hrU, hrn⟩ := φ.exists_symm_image_closedBall_subset hzφ hU
  filter_upwards [hrn] with w hwD hw hwU
  obtain ⟨hwφ, hwL⟩ := hSφ hw
  -- The chart ball `closedBall (φ z) r`, cut down to `L`, is compact and star-convex about both
  -- `φ z` and `φ w`.
  have hzD : φ z ∈ closedBall (φ z) r := mem_closedBall_self hr.le
  have hwD' : φ w ∈ closedBall (φ z) r := by
    obtain ⟨v, hv, rfl⟩ := hwD
    rwa [φ.right_inv (hrφ hv)]
  have hzK' : φ z ∈ L ∩ closedBall (φ z) r := ⟨hzL, hzD⟩
  have hwK' : φ w ∈ L ∩ closedBall (φ z) r := ⟨hwL, hwD'⟩
  have hKc : IsCompact (L ∩ closedBall (φ z) r) := hLc.inter_right isClosed_closedBall
  have hKU : φ.symm '' (L ∩ closedBall (φ z) r) ⊆ U :=
    (image_mono inter_subset_right).trans hrU
  have hzK : ({z} : Set M) ⊆ φ.symm '' (L ∩ closedBall (φ z) r) :=
    singleton_subset_iff.2 ⟨φ z, hzK', φ.left_inv hzφ⟩
  rw [← localHomologyChartIso_eq_of_subset R φ hLc hLφ hzφ hzL (hLS z hz) hwφ hwL (hLS w hw) hKc
    inter_subset_left hzK' ((hLS z hz).inter ((convex_closedBall _ _).starConvex hzD))
    hwK' ((hLS w hw).inter ((convex_closedBall _ _).starConvex hwD')),
    ← localHomologyRestriction_comp R hzK hKU, Category.assoc,
    localHomologyRestriction_comp_localHomologyChartIso_hom R φ hKc _ hzφ _ _ hwφ _ _ hzK,
    localHomologyRestriction_comp]

variable [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A]

include hLS in
/-- **`TauCeti.localHomologyChartIso` agrees with restriction along a preconnected set.** Let
`L ⊆ φ.target` be compact and `S ⊆ φ.symm '' L` a preconnected set such that `L` is star-convex
about `φ z` for every `z ∈ S`; a convex `L` is star-convex about each of its points. With
coefficients in an abelian category whose filtered colimits are exact, such as a category of
modules, for two points `x, y` of `S`, the restriction `Hₖ(M, M ∖ S) ⟶ Hₖ(M, M ∖ {x})` followed
by the forward map of `TauCeti.localHomologyChartIso` from `x` to `y` is the restriction
`Hₖ(M, M ∖ S) ⟶ Hₖ(M, M ∖ {y})`, in every degree `k`. -/
theorem localHomologyRestriction_comp_localHomologyChartIso_hom_of_isPreconnected
    (hSL : S ⊆ φ.symm '' L) (hS : IsPreconnected S) {x y : M} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : x ∈ φ.source) (hxL : φ x ∈ L) (hLx : StarConvex ℝ (φ x) L) (hy : y ∈ φ.source)
    (hyL : φ y ∈ L) (hLy : StarConvex ℝ (φ y) L) (k : ℕ) :
    localHomologyRestriction R (singleton_subset_iff.2 hxS) k ≫
        (localHomologyChartIso R φ hLc hLφ hx hxL hLx hy hyL hLy k).hom =
      localHomologyRestriction R (singleton_subset_iff.2 hyS) k := by
  have hSφ : S ⊆ φ.source ∩ φ ⁻¹' L :=
    hSL.trans (φ.symm_image_eq_source_inter_preimage hLφ).subset
  refine localHomology_hom_ext_of_forall_mem_nhdsSet R fun U hU ↦ ?_
  have hSU := subset_of_mem_nhdsSet hU
  rw [localHomologyRestriction_comp_assoc, localHomologyRestriction_comp]
  -- Carry the restriction from `U` to each point `w` of `S` back to `x`; this is locally
  -- constant on `S`.
  let g : S → (localHomology R U k ⟶ localHomology R {x} k) := fun w ↦
    localHomologyRestriction R (singleton_subset_iff.2 (hSU w.property)) k ≫
      (localHomologyChartIso R φ hLc hLφ (hSφ w.property).1 (hSφ w.property).2
        (hLS w w.property) hx hxL hLx k).hom
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun w ↦ ?_
    filter_upwards [(continuous_subtypeVal.tendsto w).eventually
      (eventually_localHomologyRestriction_eq_comp_localHomologyChartIso_hom R hLc hLφ hSφ hLS
        w.property (mem_nhdsSet_iff_forall.1 hU w w.property)
        (singleton_subset_iff.2 (hSU w.property)))]
      with v hv
    simp only [g]
    rw [hv v.property, Category.assoc, ← Iso.trans_hom, localHomologyChartIso_trans]
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have hyx := hg.apply_eq_of_preconnectedSpace ⟨y, hyS⟩ ⟨x, hxS⟩
  simp only [g, localHomologyChartIso_self, Iso.refl_hom, Category.comp_id] at hyx
  rw [← hyx, Category.assoc, ← Iso.trans_hom, localHomologyChartIso_trans,
    localHomologyChartIso_self, Iso.refl_hom, Category.comp_id]

end Preconnected

namespace IsManifoldBoundaryPair

variable {M : Type w} [TopologicalSpace M] {B : Set M} {n : ℤ}

/-- **Chart balls at an interior point of a manifold with boundary.** Let `M` be a topological
manifold with boundary `B` of dimension `n`, and `x ∉ B`. Inside any neighbourhood `U` of `x`
there are an interior chart `φ` of `M` at `x`, read in `ULift (EuclideanSpace ℝ (Fin m))` with
`m = n`, whose source misses `B`, and a closed ball about `φ x` of positive radius inside the
target of `φ`, whose image under `φ.symm` lies in `U` and is a neighbourhood of `x`. Each point
`y` of that image lies in the source of `φ`, with `φ y` in the ball, so that
`TauCeti.localHomologyChartIso` compares the local homology at `x` and at `y`. -/
theorem exists_closedBall_mem_nhds_of_notMem (h : IsManifoldBoundaryPair (univ : Set M) B n)
    {x : M} (hxB : x ∉ B) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ m : ℕ, (m : ℤ) = n ∧
      ∃ φ : OpenPartialHomeomorph M (ULift.{w} (EuclideanSpace ℝ (Fin m))),
        x ∈ φ.source ∧ (∀ z ∈ φ.source, z ∉ B) ∧
        ∃ r > 0, closedBall (φ x) r ⊆ φ.target ∧ φ.symm '' closedBall (φ x) r ⊆ U ∧
          φ.symm '' closedBall (φ x) r ∈ 𝓝 x ∧
          ∀ y ∈ φ.symm '' closedBall (φ x) r, y ∈ φ.source ∧ φ y ∈ closedBall (φ x) r := by
  obtain ⟨m, hm, e, hxe, heB⟩ := h.exists_openPartialHomeomorph_of_notMem (mem_univ x) hxB
  -- Read the chart `e` of the subspace `univ` as a chart of `M`, in the universe of `M`.
  let φ := ((Homeomorph.Set.univ M).symm.toOpenPartialHomeomorph.trans e).transHomeomorph
    Homeomorph.ulift.symm
  have hx : x ∈ φ.source := ⟨trivial, hxe⟩
  obtain ⟨r, hr, hrφ, hrU, hrn⟩ := φ.exists_symm_image_closedBall_subset hx hU
  refine ⟨m, hm, φ, hx, fun z hz ↦ heB _ hz.2, r, hr, hrφ, hrU, hrn, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨φ.map_target (hrφ hw), by rwa [φ.right_inv (hrφ hw)]⟩

end IsManifoldBoundaryPair

end TauCeti

end
