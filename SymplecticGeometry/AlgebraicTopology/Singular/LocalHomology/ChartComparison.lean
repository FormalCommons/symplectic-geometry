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
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Neighborhood
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall
import TauCeti.Topology.Stratification.Dimension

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
(`TauCeti.localHomology_hom_ext_of_mem_nhdsSet`), and the proof works with morphisms only. For a
fixed `U`, near each point of `S` the restrictions from `U` to points factor through a small ball
of the chart, as in Hatcher's proof of Lemma 3.27; carried back to `x` by the isomorphism, they
form a locally constant function on `S`. The open-and-closed argument is that of
`TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`, for a class along an open set of a
`ChartedSpace`, adapted to restrictions along any subset of a chart of a Hausdorff space.

## Main definitions and results

* `TauCeti.localHomologyChartIso`: the isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(M, M ∖ {y})` through a
  compact set of a chart, star-convex about both points.
* `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`: its characterization.
* `TauCeti.localHomologyChartIso_hom_coefficient_naturality`: its naturality in the coefficients.
* `TauCeti.localHomology_hom_ext_of_mem_nhdsSet`: maps out of local homology along a set are
  determined on its neighbourhoods, for coefficients with exact filtered colimits.
* `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_isPreconnected`: its
  compatibility with restriction along a preconnected set in the chart.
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

end Chart

section Neighborhood

variable [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A] {M : Type w}
  [TopologicalSpace M] [T2Space M]

/-- **Maps out of local homology are determined on neighbourhoods.** In a Hausdorff space, for
coefficients with exact filtered colimits, two maps out of `Hₖ(M, M ∖ S)` agree once they agree
after the restriction from `Hₖ(M, M ∖ U)` for every neighbourhood `U` of `S`: by
`TauCeti.isColimitComplPairCocone`, these restrictions are the legs of a colimit. -/
theorem localHomology_hom_ext_of_mem_nhdsSet {S : Set M} {k : ℕ} {X : A}
    {f g : localHomology R S k ⟶ X}
    (h : ∀ U (hU : U ∈ 𝓝ˢ S), localHomologyRestriction R (subset_of_mem_nhdsSet hU) k ≫ f =
      localHomologyRestriction R (subset_of_mem_nhdsSet hU) k ≫ g) :
    f = g := by
  have hc := isColimitComplPairCocone
    (K := fun U : {U : Set M // U ∈ 𝓝ˢ S}ᵒᵈ ↦ (OrderDual.ofDual U).val)
    (fun _ _ h ↦ leOfHom h) (fun U ↦ subset_of_mem_nhdsSet (OrderDual.ofDual U).property) R k
    (fun T hT hTS ↦ ⟨OrderDual.toDual ⟨Tᶜ,
      hT.isClosed.isOpen_compl.mem_nhdsSet.2 hTS.subset_compl_left⟩, disjoint_compl_right⟩)
  rw [TopPair.singularHomologyFunctor_eq_toSSetPair_comp] at hc
  refine hc.hom_ext fun U ↦ ?_
  have := h _ (OrderDual.ofDual U).property
  rw [localHomologyRestriction_def] at this
  -- The legs of the colimit are the maps `TopPair.singularHomologyMap` of the restrictions, and
  -- its point is `Hₖ(M, M ∖ S)`, by unfolding the composite functor; Tau Ceti states no lemma
  -- for this, and `TopPair.singularHomologyFunctor_map` does not apply to the diagram as given.
  exact this

end Neighborhood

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
  refine localHomology_hom_ext_of_mem_nhdsSet R fun U hU ↦ ?_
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
