/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldWithBoundary
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Constructions.ULift
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.Geometry.Manifold.Corners.RangeChart
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The relative cone K-presheaf

Let `N` be any subset of a space `M`, and `Z` a monotone map from the compact subsets of a
space `Y` to the subsets of `M`. For an integer `p`, the relative singular chains
`C_(p - •)(N, N ∖ Z K)` and `C_(p - •)(M, M ∖ Z K)` are K-presheaves on `Y` (Tau Ceti's
`TauCeti.localChainKPresheaf`, along `Z` and along its preimage
`SymplecticGeometry.relativeConeSupportOf N Z` in `N`), and the inclusion of `N` in `M` induces
a morphism between them (`SymplecticGeometry.relativeConeInclusion`, an instance of
`TauCeti.localChainKPresheafMap`). Its objectwise mapping cone
(`SymplecticGeometry.relativeConeKPresheafOf`) has term `C_(p - 1 - k)(N, N ∖ Z K) ⊕
C_(p - k)(M, M ∖ Z K)` in degree `k` on `K`.

Two support maps matter here. For a closed subset `X` of `M`, a compact set `K` of the one-point
compactification `OnePoint X` meets `M` in the subset `K ∩ X`, the image in `M` of its trace on
`X` (`SymplecticGeometry.relativeConeSupport`), which takes closed values; the cone along it is
the *relative cone K-presheaf* (`SymplecticGeometry.relativeConeKPresheaf`) on `OnePoint X`. The
same cone on `M` itself, indexed by the compact subsets of `M`, is the cone along Tau Ceti's
`TopologicalSpace.Compacts.coeOrderHom`.

For an `(n + 1)`-dimensional manifold `M` with boundary, `N` a subset of its boundary and
`p = n + 1`, this is the complex of Pardon's relative Poincaré–Lefschetz duality
[Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. Its homotopy K-sheaf axioms need
nothing of the manifold, so this file states them for any space `M` and any support map that
satisfies the hypotheses of Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, when
filtered colimits of coefficients exist and are exact
(`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf`), and checks those hypotheses for
any closed `X ⊆ M` that is Hausdorff and weakly locally compact
(`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`) and for `M` Hausdorff and weakly
locally compact (`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom`, as in
Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf_coe`): both
K-presheaves of relative chains are homotopy K-sheaves by Pardon's Lemma A.6.3 (Lemma A.6.2 in
arXiv:1309.2370v4), Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, and mapping cones
of homotopy K-sheaves are homotopy K-sheaves
(`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon's Lemma A.2.11). The construction
and this argument follow Tau Ceti's absolute partial virtual complexes, the mapping cone of the
chains on the boundary of a deformation space
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absolutePartialVirtualComplex`), with a closed
subset of a space in place of an implicit atlas. In the same way,
`SymplecticGeometry.isClosed_relativeConeSupport` and
`SymplecticGeometry.exists_mem_compactNhds_disjoint_relativeConeSupport` follow
`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport` and
`TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`, and
`SymplecticGeometry.isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf` follows
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_boundaryPartialComplex`.

The subsets `N` for which the cone is pure are the *tame boundary subsets*
(`SymplecticGeometry.IsTameBoundarySubset`): closed subsets of the boundary `∂M` that, in suitable
charts of `∂M` (Tau Ceti's `TauCeti.boundaryChartedSpace` makes `∂M` an `n`-manifold), are empty,
a half-space or everything, the condition on `N` in [Pardon2016, Lemma A.6.4].

The stalk and bound arguments for purity depend only on the support map, so they are stated once
for the cone along any support map and used for both cones.

## Main definitions

* `SymplecticGeometry.IsTameBoundarySubset n N`: `N` is a closed subset of the boundary of an
  `(n + 1)`-manifold with boundary which, read in a suitable chart of the boundary near any
  boundary point, is empty, a closed half-space or the whole chart.
* `SymplecticGeometry.relativeConeSupportOf N Z`: the monotone map `K ↦ N ∩ Z K` to the subsets
  of `N`, for a monotone map `Z` from the compact subsets of a space `Y` to the subsets of `M`.
* `SymplecticGeometry.relativeConeInclusion R N Z p`: the morphism
  `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` of K-presheaves on `Y` induced by the
  inclusion of `N`.
* `SymplecticGeometry.relativeConeKPresheafOf R N Z p`: its mapping cone.
* `SymplecticGeometry.relativeConeSupport X`: the monotone map `K ↦ K ∩ X` from the compact
  subsets of `OnePoint X` to the subsets of `M`.
* `SymplecticGeometry.relativeConeKPresheaf R X N p`: the cone along `relativeConeSupport X`.
* `SymplecticGeometry.relativeConeHomologyZeroKSheaf S hN` and
  `SymplecticGeometry.relativeConeHomologyZeroSheaf S hN`: for a tame boundary subset `N` of a
  Hausdorff `(n + 1)`-manifold with boundary `M` and coefficients in a module, the K-sheaf on `M`
  of the cohomology in degree `0` of the cone on `M`, and the sheaf that corresponds to it.
  `SymplecticGeometry.relativeConeHomologyZeroSheafStalkIso` identifies the stalk of the sheaf at
  `x` with the cohomology in degree `0` of the cone on `{x}` (`TopCat.KSheaf.stalkIso`), and
  `SymplecticGeometry.germ_relativeConeHomologyZeroSheafStalkIso_hom` says that it sends a germ to
  the restriction of its section to `{x}`.

## Main results

* `SymplecticGeometry.IsTameBoundarySubset.exists_openPartialHomeomorph`: the local models of a
  tame boundary subset `N`, seen as a space of its own. Each point of `N` lies in the source of an
  open partial homeomorphism from `N` to a closed half-space `{y | 0 ≤ f y}` of
  `ULift (EuclideanSpace ℝ (Fin n))`, and is interior to `N` in `∂M` when its image is off the
  hyperplane `f = 0`, or it is interior to `N` in `∂M` and has an open partial homeomorphism to
  `ULift (EuclideanSpace ℝ (Fin n))`. These are charts of the form that Tau Ceti's local homology
  lemmas take: Tau Ceti's `OpenPartialHomeomorph.rangeChart` restricts the charts of `∂M` that
  the definition provides, with the model `ContinuousLinearMap.halfSpaceModelWithCorners` or the
  whole space.
* `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_singleton` and
  `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_singleton_of_notMem_interior`:
  for `x ∈ N`, the local homology `Hₖ(N, N ∖ {x})` vanishes for `k ≠ n`, and in every degree if
  `x` is not interior to `N` in `∂M`. Through the local models, these are Tau Ceti's
  `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace`,
  `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero` and
  `TauCeti.isZero_singularHomology_complSingleton_of_ne`.
* `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_of_isCompact` and
  `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_of_isClosed`: with coefficients
  in a module, `Hₖ(N, N ∖ K)` vanishes for `k > n` when `K ⊆ N` is compact, and for `k > n + 1`
  when `K` is only closed. The first is local, by Tau Ceti's
  `TauCeti.isZero_localHomology_of_isCompact_of_forall_mem_nhds`, and near a point it is Tau
  Ceti's `TauCeti.isZero_localHomology_of_subset_source_halfSpace` in a half-space model, or
  `TauCeti.isZero_localHomology_of_isCompact` read in a chart to the whole space; the second is
  Tau Ceti's `TauCeti.isZero_localHomology_of_isClosed`.
* `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf`: with filtered colimits of
  coefficients that exist and are exact, the cone along a support map that satisfies the
  hypotheses of Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf` is a homotopy K-sheaf.
  `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf` and
  `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom` apply it on
  `OnePoint X`, for `X` closed in `M`, Hausdorff and weakly locally compact, and on `M`, for `M`
  Hausdorff and weakly locally compact.
* `SymplecticGeometry.exactAt_relativeConeKPresheafOf_obj_singleton`: for a Hausdorff
  `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, and a support map `Z` from the
  compact sets of any space `Y` to the subsets of `M`, the stalk at `y` of
  `relativeConeKPresheafOf R N Z (n + 1)` is exact outside degree `0` when `Z {y}` has at most one
  point. Tau Ceti's
  `CochainComplex.exactAt_mappingCone` reduces this to the vanishing of `Hₖ(M, M ∖ {x})` for
  `k ≠ n + 1`, Tau Ceti's `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace` in the
  charts `chartedSpaceHalfSpace`, and of `Hₖ(N, N ∖ {x})` for `k ≠ n`, through Tau Ceti's
  `TauCeti.localChainComplex_extend_exactAt_iff`.
* `SymplecticGeometry.IsTameBoundarySubset.exactAt_localChainKPresheaf_obj_of_isClosed`: with
  coefficients in a module, the cohomology of the K-presheaf of relative chains of `N` along a
  support map vanishes in degrees `≤ -1` on every compact set whose support is closed, since
  local homology of `N` along closed sets vanishes above `n + 1`
  (`SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_of_isClosed`). The same bound
  for `M`, in degrees `≤ -2`, is `SymplecticGeometry.exactAt_localChainKPresheaf_obj_of_isClosed`
  in `SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/ManifoldWithBoundary.lean`,
  with the vanishing of the local homology of a manifold with boundary along closed sets
  (`SymplecticGeometry.isZero_localHomology_of_isClosed_euclideanHalfSpace`).
* `SymplecticGeometry.isPure_relativeConeKPresheafOf`: the cone along a support map with closed
  values that have at most one point over each point is pure (Tau
  Ceti's `TopCat.KPresheaf.IsPure`) once it is a homotopy K-sheaf. The bound below is uniform,
  from the bounds for `M` and `N` above and
  `TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, as in Tau Ceti's
  `TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`.
* `SymplecticGeometry.exactAt_relativeConeKPresheaf_obj_singleton` and
  `SymplecticGeometry.isPure_relativeConeKPresheaf`: for `X` closed and `N` a tame boundary
  subset, the stalks of `relativeConeKPresheaf R X N (n + 1)` are exact outside degree `0`, and
  with coefficients in a module it is pure; at the point at infinity both supports are empty.
* `SymplecticGeometry.isPure_relativeConeKPresheafOf_coeOrderHom`: the cone on `M`, along
  `TopologicalSpace.Compacts.coeOrderHom`, is pure for a Hausdorff
  `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, `p = n + 1` and coefficients
  in a module. Its cohomology in degree `0` is then a K-sheaf, by Tau Ceti's
  `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`.
* `SymplecticGeometry.exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem` and
  `SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`: at a point `x` of `M` outside
  `W = int M ∪ int N`, `int N` the interior of `N` in `∂M`, the stalk complex of the cone along a
  support map that sends the point to `{x}` or to nothing is exact in every degree, so the sheaf of
  the cohomology in degree `0` of the cone on `M` has zero stalk at `x`. At such a point `x` is a
  boundary point of `M`, where `Hₖ(M, M ∖ {x})` vanishes by Tau Ceti's
  `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero` in the charts
  `chartedSpaceHalfSpace`, and `Hₖ(N, N ∖ {x})` vanishes by
  `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_singleton_of_notMem_interior`.
* `SymplecticGeometry.pullback_obj_relativeConeKPresheafOf`: the pullback of the cone along a
  support map `Z` by a continuous map `f` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the cone
  along `K ↦ Z (f K)`.
* `SymplecticGeometry.pullback_obj_relativeConeKPresheafOf_coeOrderHom` and
  `SymplecticGeometry.relativeConeKPresheafPullbackIso`: for any `X ⊆ M`, the cone on `M` pulled
  back along the inclusion `X → M` and the cone on `OnePoint X` pulled back along
  `X → OnePoint X` are equal, hence isomorphic as K-presheaves on `X`: both are the cone along
  `K ↦ K` seen in `M`
  (`SymplecticGeometry.coeOrderHom_comp_map_subtypeVal_eq_relativeConeSupport_comp_map_coe`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas A.2.11, A.6.3 and A.6.4 (Lemmas A.2.11, A.6.2
  and A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

/-! ### Tame boundary subsets -/

section Tame

open scoped Manifold

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A subset `N` of an `(n + 1)`-manifold `M` with boundary is a *tame boundary subset* if it is a
closed subset of the boundary `∂M` and every point of `∂M` lies in the source of an open partial
homeomorphism `e` from `∂M` to `ℝⁿ` that carries `N` to the trace on its target of the empty set,
of the half-space `{y | 0 ≤ y 0}` or of the whole space (`e.IsImage`): near each boundary point,
`N` is empty, a closed half-space of `∂M` or all of `∂M`. In dimension `n = 0`, where `ℝ⁰` has no
coordinate, the half-space `{y | ∀ h : 0 < n, 0 ≤ y ⟨0, h⟩}` is the whole space. -/
structure IsTameBoundarySubset (N : Set M) : Prop where
  /-- A tame boundary subset is closed. -/
  isClosed : IsClosed N
  /-- A tame boundary subset lies in the boundary. -/
  subset_boundary : N ⊆ (𝓡∂ (n + 1)).boundary M
  /-- Near each boundary point, a tame boundary subset is empty, a half-space or everything in
  some chart of the boundary. -/
  exists_isImage (x : (𝓡∂ (n + 1)).boundary M) :
    ∃ e : OpenPartialHomeomorph ((𝓡∂ (n + 1)).boundary M) (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ (e.IsImage ((↑) ⁻¹' N) ∅ ∨
        e.IsImage ((↑) ⁻¹' N) {y | ∀ h : 0 < n, 0 ≤ y ⟨0, h⟩} ∨ e.IsImage ((↑) ⁻¹' N) univ)

variable (M) in
/-- The empty set is a tame boundary subset. -/
theorem isTameBoundarySubset_empty : IsTameBoundarySubset n (∅ : Set M) where
  isClosed := isClosed_empty
  subset_boundary := empty_subset _
  exists_isImage x := ⟨chartAt _ x, mem_chart_source _ x, Or.inl fun _ _ ↦ by simp⟩

variable (M) in
/-- The boundary of a manifold with boundary is a tame boundary subset of it. -/
theorem isTameBoundarySubset_boundary : IsTameBoundarySubset n ((𝓡∂ (n + 1)).boundary M) where
  isClosed := (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  subset_boundary := subset_rfl
  exists_isImage x := ⟨chartAt _ x, mem_chart_source _ x,
    Or.inr <| Or.inr fun y _ ↦ iff_of_true (mem_univ _) y.property⟩

end Tame

/-! ### Local models of a tame boundary subset -/

section LocalModel

open scoped Manifold
open Topology

variable {n : ℕ} {M : Type w} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M}

/-- **Local models of a tame boundary subset.** Let `N` be a tame boundary subset of an
`(n + 1)`-manifold with boundary `M`, seen as a space of its own, and let `x ∈ N`. Then either
`x` lies in the source of an open partial homeomorphism from `N` to a closed half-space
`{y | 0 ≤ f y}` of `E = ULift (EuclideanSpace ℝ (Fin n))`, for a nonzero continuous linear form
`f` on `E`, and `x` lies in the interior of `N` in `∂M` if `φ x` is not on the hyperplane
`f = 0`; or `x` lies in the interior of `N` in `∂M` and in the source of an open partial
homeomorphism from `N` to `E`. The model `E` lives in the universe of `M`, as Tau Ceti's local
homology lemmas ask; in dimension `n = 0` only the second case arises. -/
theorem IsTameBoundarySubset.exists_openPartialHomeomorph (hN : IsTameBoundarySubset n N)
    (x : N) :
    (∃ (f : ULift.{w} (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
        (φ : OpenPartialHomeomorph N {y | 0 ≤ f y}), f ≠ 0 ∧ x ∈ φ.source ∧
        (f (φ x) ≠ 0 → inclusion hN.subset_boundary x ∈ interior ((↑) ⁻¹' N))) ∨
      ((∃ φ : OpenPartialHomeomorph N (ULift.{w} (EuclideanSpace ℝ (Fin n))), x ∈ φ.source) ∧
        inclusion hN.subset_boundary x ∈ interior ((↑) ⁻¹' N)) := by
  set ι := inclusion hN.subset_boundary
  obtain ⟨e, hxe, he⟩ := hN.exists_isImage (ι x)
  -- The chart `e`, read in the model `ULift (EuclideanSpace ℝ (Fin n))`.
  set e' := e.transHomeomorph (Homeomorph.ulift.{w}).symm
  have he' (y) : e' y = ULift.up (e y) := by simp [e']
  -- `N`, as a space of its own, is the subset `(↑) ⁻¹' N` of `∂M`.
  let ψ := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (f := (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) (s := N)
    (by simpa using hN.subset_boundary)
  have hψ (y : N) : ψ.symm y = ⟨ι y, y.property⟩ :=
    ψ.symm_apply_eq.2 (Subtype.ext (by simp [ψ, ι]))
  have hne : Nonempty ((↑) ⁻¹' N : Set ((𝓡∂ (n + 1)).boundary M)) := ⟨ψ.symm x⟩
  -- A model with corners whose range `e'` cuts `N` out of `∂M` gives a chart of `N` at `x`.
  have hchart {H : Type w} [TopologicalSpace H]
      (J : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) H)
      (hJ : ∀ y ∈ e'.source, y ∈ (↑) ⁻¹' N ↔ e' y ∈ range J) :
      ∃ φ : OpenPartialHomeomorph N H, x ∈ φ.source ∧ ∀ y ∈ φ.source, J (φ y) = e' (ι y) := by
    refine ⟨ψ.symm.toOpenPartialHomeomorph.trans (e'.rangeChart J hJ hne), ?_, fun y hy ↦ ?_⟩
    · simpa [hψ, e'] using hxe
    · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Homeomorph.toOpenPartialHomeomorph_apply, univ_inter, mem_preimage,
        OpenPartialHomeomorph.rangeChart_source, hψ] at hy
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, hψ,
        OpenPartialHomeomorph.rangeChart_apply hJ hne hy]
  -- If `e` carries `N` to everything, then `x` is interior and has a chart to `E`.
  have huniv (he : e.IsImage ((↑) ⁻¹' N) univ) : ((∃ φ : OpenPartialHomeomorph N
      (ULift.{w} (EuclideanSpace ℝ (Fin n))), x ∈ φ.source) ∧ ι x ∈ interior ((↑) ⁻¹' N)) := by
    refine ⟨?_, mem_interior.2 ⟨e.source, fun y hy ↦ (he hy).1 (mem_univ _), e.open_source, hxe⟩⟩
    obtain ⟨φ, hxφ, -⟩ := hchart 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n))) fun y hy ↦ by
      rw [OpenPartialHomeomorph.transHomeomorph_source] at hy
      simpa using (he hy).symm
    exact ⟨φ, hxφ⟩
  rcases he with he | he | he
  · exact absurd ((he hxe).2 x.property) (notMem_empty _)
  swap
  · exact Or.inr (huniv he)
  -- In dimension `0` the half-space is everything.
  rcases n.eq_zero_or_pos with rfl | hn
  · refine Or.inr (huniv fun y hy ↦ ?_)
    rw [← he hy]
    simp
  left
  have : NeZero n := ⟨hn.ne'⟩
  set f := euclideanHalfSpaceFunctional.{w} n
  have hf0 : f ≠ 0 := euclideanHalfSpaceFunctional_ne_zero n
  obtain ⟨φ, hxφ, hφe⟩ := hchart (f.halfSpaceModelWithCorners hf0) fun y hy ↦ by
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hy
    rw [ContinuousLinearMap.range_halfSpaceModelWithCorners, ← he hy]
    simp [f, he', hn]
  refine ⟨f, φ, hf0, hxφ, fun hfx ↦ ?_⟩
  have hφx := hφe x hxφ
  rw [ContinuousLinearMap.coe_halfSpaceModelWithCorners] at hφx
  rw [hφx, euclideanHalfSpaceFunctional_apply, he'] at hfx
  refine mem_interior.2 ⟨e.source ∩ e ⁻¹' {y | 0 < y 0}, fun y hy ↦ ?_,
    e.isOpen_inter_preimage (isOpen_lt continuous_const (EuclideanSpace.proj _).continuous),
    hxe, (lt_of_le_of_ne (?_) (Ne.symm hfx))⟩
  · exact (he hy.1).1 fun _ ↦ hy.2.le
  · exact (he hxe).2 x.property hn

/-! ### Local homology of a tame boundary subset at a point -/

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) [T2Space M]

/-- **The local homology of a tame boundary subset at a point vanishes outside the dimension.**
For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary `M`, seen as a
space of its own, and `x ∈ N`, the local homology `Hₖ(N, N ∖ {x})` vanishes for `k ≠ n`. -/
theorem IsTameBoundarySubset.isZero_localHomology_singleton (hN : IsTameBoundarySubset n N)
    (x : N) {k : ℕ} (hk : k ≠ n) : IsZero (localHomology R {x} k) := by
  have hE : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = n := by simp
  rcases hN.exists_openPartialHomeomorph x with ⟨f, φ, hf, hx, -⟩ | ⟨⟨φ, hx⟩, -⟩
  · exact isZero_localHomology_singleton_of_mem_source_halfSpace R φ hf hE hx hk
  · exact isZero_singularHomology_complSingleton_of_ne R φ hx hE hk

/-- **The local homology of a tame boundary subset vanishes off its interior.** For a tame
boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary `M`, seen as a space of its
own, and a point `x ∈ N` that is not in the interior of `N` in `∂M`, the local homology
`Hₖ(N, N ∖ {x})` vanishes in every degree `k`. -/
theorem IsTameBoundarySubset.isZero_localHomology_singleton_of_notMem_interior
    (hN : IsTameBoundarySubset n N) (x : N)
    (hx : inclusion hN.subset_boundary x ∉ interior ((↑) ⁻¹' N)) (k : ℕ) :
    IsZero (localHomology R {x} k) := by
  rcases hN.exists_openPartialHomeomorph x with ⟨f, φ, hf, hxφ, hint⟩ | ⟨-, hint⟩
  · exact isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R φ hf hxφ
      (not_not.1 (mt hint hx)) k
  · exact absurd hint hx

end LocalModel

/-! ### Local homology of a tame boundary subset above its dimension -/

section Bounds

open scoped Manifold
open Module

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Λ : Type w} [Ring Λ]
  (R : ModuleCat.{w} Λ)

/-- **Local homology of a tame boundary subset along compact sets vanishes above its
dimension.** For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary,
seen as a space of its own, and a compact `K ⊆ N`, `Hₖ(N, N ∖ K)` vanishes for `k > n`, with
coefficients in a module. -/
theorem IsTameBoundarySubset.isZero_localHomology_of_isCompact (hN : IsTameBoundarySubset n N)
    {K : Set N} (hK : IsCompact K) {k : ℕ} (hk : n < k) : IsZero (localHomology R K k) := by
  have hE : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = n := by simp
  refine isZero_localHomology_of_isCompact_of_forall_mem_nhds R (fun x ↦ ?_) hK hk
  rcases hN.exists_openPartialHomeomorph x with ⟨f, φ, hf, hx, -⟩ | ⟨⟨φ, hx⟩, -⟩
  · exact ⟨φ.source, φ.open_source.mem_nhds hx, fun B hB hBc k hk ↦
      isZero_localHomology_of_subset_source_halfSpace R hf hE φ hBc hB hk⟩
  · exact ⟨φ.source, φ.open_source.mem_nhds hx, fun B hB hBc k hk ↦
      φ.isZero_localHomology_of_isCompact_of_subset_source R
        (fun _ hK _ hk ↦ TauCeti.isZero_localHomology_of_isCompact R hE hK hk) hBc hB hk⟩

/-- **Local homology of a tame boundary subset along closed sets vanishes above one more than
its dimension.** For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary,
seen as a space of its own, and a closed `Z ⊆ N`, compact or not, `Hₖ(N, N ∖ Z)` vanishes for
`k > n + 1`, with coefficients in a module. -/
theorem IsTameBoundarySubset.isZero_localHomology_of_isClosed (hN : IsTameBoundarySubset n N)
    {Z : Set N} (hZ : IsClosed Z) {k : ℕ} (hk : n + 1 < k) : IsZero (localHomology R Z k) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hN.isClosed.weaklyLocallyCompactSpace
  TauCeti.isZero_localHomology_of_isClosed R
    (fun _ hK _ hk ↦ hN.isZero_localHomology_of_isCompact R hK hk) hZ hk

end Bounds

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] (X : Set M) (N : Set M)

/-! ### Cones of relative chains along a support map

For a monotone map `Z` from the compact subsets of a space `Y` to the subsets of `M`, the
inclusion of `N` in `M` induces a morphism from the relative chains of `N` along the preimage of
`Z` to those of `M` along `Z`. Both relative cones, on `OnePoint X` and on `M`, are its mapping
cone, for two choices of `Z`. -/

section Cone

variable {Y : TopCat.{w}} (Z : Compacts Y →o Set M) (p : ℤ)

/-- The subset `N ∩ Z K` of `N`, for a monotone map `Z` from the compact subsets of a space `Y` to
the subsets of `M`: the preimage of `Z K` under the inclusion of `N` in `M`. -/
def relativeConeSupportOf : Compacts Y →o Set N :=
  ⟨fun K ↦ (↑) ⁻¹' Z K, fun _ _ h ↦ preimage_mono (Z.monotone h)⟩

omit [TopologicalSpace M] in
variable {N Z} in
@[simp]
lemma relativeConeSupportOf_apply (K : Compacts Y) :
    relativeConeSupportOf N Z K = (↑) ⁻¹' Z K :=
  (rfl)

/-- The preimage of `Z K` under the inclusion of `N` in `M` lies in
`relativeConeSupportOf N Z K`. -/
lemma subtypeVal_preimage_subset_relativeConeSupportOf (K : Compacts Y) :
    ContinuousMap.subtypeVal N ⁻¹' Z K ⊆ relativeConeSupportOf N Z K := fun x hx ↦ by
  rwa [relativeConeSupportOf_apply, mem_preimage, ← ContinuousMap.subtypeVal_apply]

/-- The morphism `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` of K-presheaves on `Y` induced
by the inclusion of `N` in `M`. -/
def relativeConeInclusion :
    localChainKPresheaf R (relativeConeSupportOf N Z) p ⟶ localChainKPresheaf R Z p :=
  localChainKPresheafMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p

lemma relativeConeInclusion_def :
    relativeConeInclusion R N Z p =
      localChainKPresheafMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z) p :=
  (rfl)

@[simp]
lemma relativeConeInclusion_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeInclusion R N Z p).app K =
      extendMap (localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K.unop)) _ := by
  rw [relativeConeInclusion_def, localChainKPresheafMap_app]

/-- The relative cone K-presheaf along a monotone map `Z` from the compact subsets of a space `Y`
to the subsets of `M`, for `N ⊆ M`: on a compact set `K`, the mapping cone of the map
`C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by the inclusion of `N`. Its term in
degree `k` is `C_(p - 1 - k)(N, N ∖ Z K) ⊕ C_(p - k)(M, M ∖ Z K)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `relativeConeKPresheafOf_map`, a map between values, typechecks only then.
@[expose]
def relativeConeKPresheafOf : TopCat.KPresheaf (CochainComplex A ℤ) Y :=
  NatTrans.mappingConeFunctor (relativeConeInclusion R N Z p)

lemma relativeConeKPresheafOf_def :
    relativeConeKPresheafOf R N Z p =
      NatTrans.mappingConeFunctor (relativeConeInclusion R N Z p) :=
  (rfl)

@[simp]
lemma relativeConeKPresheafOf_obj (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOf R N Z p).obj K =
      CochainComplex.mappingCone ((relativeConeInclusion R N Z p).app K) :=
  (rfl)

lemma relativeConeKPresheafOf_map {K L : (Compacts Y)ᵒᵖ} (h : K ⟶ L) :
    (relativeConeKPresheafOf R N Z p).map h =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheaf R (relativeConeSupportOf N Z) p).map h)
        ((localChainKPresheaf R Z p).map h)
        ((relativeConeInclusion R N Z p).naturality h).symm :=
  (rfl)

variable {Z} [T2Space Y]

/-- `K ↦ C_(p - •)(N, N ∖ Z K)` is a homotopy K-sheaf on `Y` whenever `Z` satisfies the
hypotheses of Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, for any `N ⊆ M`. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts Y) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (localChainKPresheaf R (relativeConeSupportOf N Z) p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_localChainKPresheaf R _ p (by rw [relativeConeSupportOf_apply, hbot,
      preimage_empty])
    (fun K L ↦ by simpa only [relativeConeSupportOf_apply, preimage_union] using
      preimage_mono (hsup K L))
    (fun K L ↦ by simpa only [relativeConeSupportOf_apply, preimage_inter] using
      preimage_mono (hinf K L))
    (fun K ↦ (hclosed K).preimage continuous_subtypeVal)
    fun K T hT hTK ↦ by
      rw [relativeConeSupportOf_apply] at hTK
      obtain ⟨L, hL, hTL⟩ := hnhds K _ (hT.image continuous_subtypeVal)
        (disjoint_image_left.2 hTK)
      exact ⟨L, hL, by rw [relativeConeSupportOf_apply]; exact disjoint_image_left.1 hTL⟩

/-- **Relative cone K-presheaves are homotopy K-sheaves.** For `N ⊆ M` and a monotone map `Z`
from the compact subsets of a space `Y` to the subsets of `M` that satisfies the hypotheses of Tau
Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, the K-presheaf on `Y` that sends `K` to the
mapping cone of `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` satisfies Pardon's homotopy
K-sheaf axioms (Definition A.2.5 of [Pardon2016]), when filtered colimits exist and are exact in
the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheafOf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] [WeaklyLocallyCompactSpace Y] (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts Y) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (relativeConeKPresheafOf R N Z p).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf R N p hbot hsup hinf hclosed
      hnhds)
    (isHomotopyKSheaf_localChainKPresheaf R Z p hbot hsup hinf hclosed hnhds)

/-- **The relative cone K-presheaf on `M` is a homotopy K-sheaf.** For a Hausdorff, weakly
locally compact space `M` and any `N ⊆ M`, the K-presheaf on `M` that sends a compact `K ⊆ M` to
the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` satisfies Pardon's homotopy
K-sheaf axioms (Definition A.2.5 of [Pardon2016]), when filtered colimits exist and are exact in
the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] [T2Space M] [WeaklyLocallyCompactSpace M] :
    (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_relativeConeKPresheafOf R N p (by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun K ↦ K.isCompact.isClosed) fun K _ hT hTK ↦
      let ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT.isClosed hTK.symm
      ⟨L, hL, hLT.symm⟩

end Cone

variable (p : ℤ)

/-- The subset `K ∩ X` of `M` of a compact subset `K` of the one-point compactification
`OnePoint X` of a subset `X` of `M`: the image in `M` of the points of `X` that lie in `K`. -/
def relativeConeSupport : Compacts (OnePoint X) →o Set M :=
  ⟨fun K ↦ (↑) '' (((↑) : X → OnePoint X) ⁻¹' K), fun _ _ h ↦ image_mono (preimage_mono h)⟩

variable {X} in
lemma relativeConeSupport_apply (K : Compacts (OnePoint X)) :
    relativeConeSupport X K = (↑) '' (((↑) : X → OnePoint X) ⁻¹' K) :=
  (rfl)

variable {X} in
@[simp]
lemma mem_relativeConeSupport {K : Compacts (OnePoint X)} {x : M} :
    x ∈ relativeConeSupport X K ↔ ∃ hx : x ∈ X, ((⟨x, hx⟩ : X) : OnePoint X) ∈ K := by
  rw [relativeConeSupport_apply]
  simp

/-- The relative cone K-presheaf on the one-point compactification of `X ⊆ M`, for `N ⊆ M`: on a
compact set `K`, the mapping cone of the map `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` induced
by the inclusion of `N`, where `K` stands for the subset `K ∩ X` of `M`. Its term in degree `k`
is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`. -/
def relativeConeKPresheaf : TopCat.KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X)) :=
  relativeConeKPresheafOf R N (Y := TopCat.of (OnePoint X)) (relativeConeSupport X) p

lemma relativeConeKPresheaf_def :
    relativeConeKPresheaf R X N p =
      relativeConeKPresheafOf R N (Y := TopCat.of (OnePoint X)) (relativeConeSupport X) p :=
  (rfl)

/-! ### The homotopy K-sheaf axioms -/

section Homotopy

variable {X}

@[simp]
lemma relativeConeSupport_bot : relativeConeSupport X ⊥ = ∅ := by
  rw [relativeConeSupport_apply, Compacts.coe_bot, preimage_empty, image_empty]

@[simp]
lemma relativeConeSupport_sup (K L : Compacts (OnePoint X)) :
    relativeConeSupport X (K ⊔ L) = relativeConeSupport X K ∪ relativeConeSupport X L := by
  rw [relativeConeSupport_apply, relativeConeSupport_apply, relativeConeSupport_apply,
    Compacts.coe_sup, preimage_union, image_union]

variable [WeaklyLocallyCompactSpace X] [T2Space X]

@[simp]
lemma relativeConeSupport_inf (K L : Compacts (OnePoint X)) :
    relativeConeSupport X (K ⊓ L) = relativeConeSupport X K ∩ relativeConeSupport X L := by
  rw [relativeConeSupport_apply, relativeConeSupport_apply, relativeConeSupport_apply,
    Compacts.coe_inf, preimage_inter, image_inter Subtype.val_injective]

/-- The values of `relativeConeSupport` are closed when `X` is. -/
lemma isClosed_relativeConeSupport (hX : IsClosed X) (K : Compacts (OnePoint X)) :
    IsClosed (relativeConeSupport X K) :=
  hX.isClosedMap_subtypeVal _ (K.isCompact.isClosed.preimage OnePoint.continuous_coe)

/-- A compact subset of `M` disjoint from `K ∩ X` is disjoint from `L ∩ X` for some compact
neighbourhood `L` of `K` in `OnePoint X`, when `X` is closed. -/
lemma exists_mem_compactNhds_disjoint_relativeConeSupport (hX : IsClosed X)
    (K : Compacts (OnePoint X)) {T : Set M} (hT : IsCompact T)
    (hTK : Disjoint T (relativeConeSupport X K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (relativeConeSupport X L) := by
  have hT' : IsCompact (((↑) : X → OnePoint X) '' ((↑) ⁻¹' T)) :=
    (hX.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  rw [relativeConeSupport_apply] at hTK
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed
    (disjoint_image_right.2 (disjoint_image_left.1 hTK.symm))
  refine ⟨L, hL, ?_⟩
  rw [relativeConeSupport_apply]
  exact (disjoint_image_left.2 (disjoint_image_right.1 hLT)).symm

/-- **The relative cone K-presheaf is a homotopy K-sheaf.** For a closed subset `X` of a space
`M`, with `X` Hausdorff and weakly locally compact, and any `N ⊆ M`, the K-presheaf on
`OnePoint X` that sends `K` to the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`,
with `K` standing for `K ∩ X`, satisfies Pardon's homotopy K-sheaf axioms (Definition A.2.5 of
[Pardon2016]), when filtered colimits exist and are exact in the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheaf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] (hX : IsClosed X) :
    (relativeConeKPresheaf R X N p).IsHomotopyKSheaf := by
  rw [relativeConeKPresheaf_def]
  exact isHomotopyKSheaf_relativeConeKPresheafOf R N p relativeConeSupport_bot
    (fun K L ↦ (relativeConeSupport_sup K L).subset)
    (fun K L ↦ (relativeConeSupport_inf K L).symm.subset) (isClosed_relativeConeSupport hX)
    fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_relativeConeSupport hX K hT hTK

end Homotopy


/-! ### Stalks and purity of cones of relative chains along a support map -/

section SupportMap

open scoped Manifold

variable {N} {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Y : TopCat.{w}}

attribute [local instance] chartedSpaceHalfSpace in
/-- **The stalks of a relative cone K-presheaf are concentrated in degree `0`.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and `Z` a monotone
map from the compact subsets of a space `Y` to the subsets of `M`. At any point `y` of `Y` at
which `Z {y}` has at most one point, the stalk of `relativeConeKPresheafOf R N Z (n + 1)`, the
mapping cone of `C_(n + 1 - •)(N, N ∖ Z {y}) ⟶ C_(n + 1 - •)(M, M ∖ Z {y})`, is exact in every
degree `i ≠ 0`. -/
theorem exactAt_relativeConeKPresheafOf_obj_singleton (hN : IsTameBoundarySubset n N)
    (Z : Compacts Y →o Set M) (y : Y) (hZ : (Z {y}).Subsingleton) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheafOf R N Z (n + 1)).obj (op {y})).ExactAt i := by
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl ?_ ?_
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff, unop_op]
    intro k hk
    obtain h | ⟨x, h⟩ := hZ.eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · rw [h]
      exact isZero_localHomology_singleton_of_mem_source_halfSpace (n := n + 1) R
        (chartAt _ x) (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (by simp)
        (mem_chart_source _ _) (by omega)
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff, unop_op,
      relativeConeSupportOf_apply]
    intro k hk
    obtain h | ⟨x, h⟩ := (hZ.preimage Subtype.val_injective).eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · exact h ▸ hN.isZero_localHomology_singleton R x (by omega)

attribute [local instance] chartedSpaceHalfSpace in
/-- **The stalks of a relative cone K-presheaf are acyclic away from `int M ∪ int N`.** Let `M`
be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and `Z` a
monotone map from the compact subsets of a space `Y` to the subsets of `M`. Let `x` be a point of
`M` that lies neither in the interior of `M` nor in the image of the interior of `N` in `∂M`, and
`y` a point of `Y` with `Z {y} ⊆ {x}`. Then the stalk of `relativeConeKPresheafOf R N Z (n + 1)`
at `y`, the mapping cone of `C_(n + 1 - •)(N, N ∖ Z {y}) ⟶ C_(n + 1 - •)(M, M ∖ Z {y})`, is exact
in every degree: both complexes are acyclic, since `x` is a boundary point of `M` and is not
interior to `N` in `∂M`. -/
theorem exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem (hN : IsTameBoundarySubset n N)
    (Z : Compacts Y →o Set M) (y : Y) {x : M} (hZ : Z {y} ⊆ {x})
    (hx : x ∉ (𝓡∂ (n + 1)).interior M ∪
      (↑) '' interior (((↑) : (𝓡∂ (n + 1)).boundary M → M) ⁻¹' N)) (i : ℤ) :
    ((relativeConeKPresheafOf R N Z (n + 1)).obj (op {y})).ExactAt i := by
  have hxb : x ∈ (𝓡∂ (n + 1)).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h ↦ hx (Or.inl h)
  have hxN : (⟨x, hxb⟩ : (𝓡∂ (n + 1)).boundary M) ∉ interior ((↑) ⁻¹' N) :=
    fun h ↦ hx (Or.inr ⟨_, h, rfl⟩)
  rw [relativeConeKPresheafOf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl ?_ ?_
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff, unop_op]
    intro k _
    obtain h | h := subset_singleton_iff_eq.1 hZ
    · exact h ▸ isZero_localHomology_empty R k
    · rw [h]
      refine isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R
        (chartAt _ x) (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (mem_chart_source _ _) ?_ k
      simpa using (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (mem_chart_source (EuclideanHalfSpace (n + 1)) x)).1 hxb
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff, unop_op,
      relativeConeSupportOf_apply]
    intro k _
    obtain h | ⟨x', h⟩ := ((subsingleton_singleton.anti hZ).preimage
      Subtype.val_injective).eq_empty_or_singleton
    · exact h ▸ isZero_localHomology_empty R k
    · have hx' : (x' : M) = x := hZ (show x' ∈ ((↑) : N → M) ⁻¹' Z {y} from h ▸ rfl)
      subst hx'
      exact h ▸ hN.isZero_localHomology_singleton_of_notMem_interior R x' hxN k

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary, coefficients
in a module and a monotone map `Z'` from the compact subsets of a space `Y` to the subsets of `N`,
the cohomology of `K ↦ C_(n + 1 - •)(N, N ∖ Z' K)` vanishes in degrees `≤ -1` on every `K` with
`Z' K` closed in `N`, since `Hₖ(N, N ∖ Z' K)` then vanishes for `k > n + 1`
(`IsTameBoundarySubset.isZero_localHomology_of_isClosed`). -/
theorem IsTameBoundarySubset.exactAt_localChainKPresheaf_obj_of_isClosed
    (hN : IsTameBoundarySubset n N) (Z' : Compacts Y →o Set N) (K : (Compacts Y)ᵒᵖ)
    (hZ' : IsClosed (Z' K.unop)) {i : ℤ} (hi : i ≤ -1) :
    ((localChainKPresheaf S Z' (n + 1)).obj K).ExactAt i := by
  rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]
  intro k hk
  exact hN.isZero_localHomology_of_isClosed S hZ' (by omega)


/-- **Purity of relative cone K-presheaves.** Let `M` be a Hausdorff `(n + 1)`-manifold with
boundary, `N` a tame boundary subset of `M`, and `Z` a monotone map from the compact subsets of a
Hausdorff space `Y` to the closed subsets of `M` that sends every point of `Y` to a set with at
most one point. With coefficients in a module, `relativeConeKPresheafOf S N Z (n + 1)` is pure
(`TopCat.KPresheaf.IsPure`) as soon as it is a homotopy K-sheaf. The cohomology is bounded below
uniformly, as in Tau Ceti's `TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`. -/
theorem isPure_relativeConeKPresheafOf [T2Space Y] (hN : IsTameBoundarySubset n N)
    {Z : Compacts Y →o Set M} (hφ : (relativeConeKPresheafOf S N Z (n + 1)).IsHomotopyKSheaf)
    (hZ : ∀ y : Y, (Z {y}).Subsingleton) (hZc : ∀ K, IsClosed (Z K)) :
    (relativeConeKPresheafOf S N Z (n + 1)).IsPure where
  toIsHomotopyKSheaf := hφ
  exactAt_singleton y _ hi := exactAt_relativeConeKPresheafOf_obj_singleton S hN Z y (hZ y) hi
  locallyBoundedBelow := TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor _
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -2,
      fun K _ _ hi ↦ hN.exactAt_localChainKPresheaf_obj_of_isClosed S _ (op K)
        ((hZc K).preimage continuous_subtypeVal) (by omega)⟩)
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -2,
      fun K _ _ hi ↦ exactAt_localChainKPresheaf_obj_of_isClosed S Z (op K) (hZc K) hi⟩)

/-- **The relative cone K-presheaf on `M` is pure.** Let `M` be a Hausdorff `(n + 1)`-manifold
with boundary and `N` a tame boundary subset of `M`. With coefficients in a module `S`, the
K-presheaf `relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)` on `M`, whose
value on a compact `K ⊆ M` is the mapping cone of `C_(n + 1 - •)(N, N ∖ K) ⟶
C_(n + 1 - •)(M, M ∖ K)`, is pure in the sense of Definition A.5.1 of [Pardon2016]
(`TopCat.KPresheaf.IsPure`). So its cohomology in degree `0` is a K-sheaf
(`TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`). -/
theorem isPure_relativeConeKPresheafOf_coeOrderHom (hN : IsTameBoundarySubset n N) :
    (relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).IsPure :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  isPure_relativeConeKPresheafOf S hN (isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom S N _)
    (fun _ ↦ by simp) fun K ↦ K.isCompact.isClosed

end SupportMap

/-! ### The sheaf of the cohomology in degree `0` of the relative cone on `M` -/

section Sheaf

open scoped Manifold

variable {N} {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Λ : Type w}
  [Ring Λ] (S : ModuleCat.{w} Λ)

/-- The K-sheaf on a Hausdorff `(n + 1)`-manifold with boundary `M` of the cohomology in degree `0`
of the relative cone on `M`, for a tame boundary subset `N` and coefficients in a module `S`: on a
compact `K ⊆ M`, the cohomology in degree `0` of the mapping cone of
`C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)`. It is a K-sheaf because the cone is pure. -/
def relativeConeHomologyZeroKSheaf (hN : IsTameBoundarySubset n N) :
    TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of M) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  ⟨relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
      homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0,
    (isPure_relativeConeKPresheafOf_coeOrderHom S hN).isKSheaf_homology_zero⟩

@[simp]
lemma relativeConeHomologyZeroKSheaf_obj (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroKSheaf S hN).obj =
      relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
        homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0 :=
  (rfl)

/-- The sheaf on a Hausdorff `(n + 1)`-manifold with boundary `M` that corresponds, under the
equivalence of sheaves and K-sheaves, to the K-sheaf `relativeConeHomologyZeroKSheaf S hN` of the
cohomology in degree `0` of the relative cone on `M`. -/
def relativeConeHomologyZeroSheaf (hN : IsTameBoundarySubset n N) :
    TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of M) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
    (relativeConeHomologyZeroKSheaf S hN)

lemma relativeConeHomologyZeroSheaf_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf S hN =
      have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
        (relativeConeHomologyZeroKSheaf S hN) :=
  (rfl)

/-- The stalk at `x` of `relativeConeHomologyZeroSheaf S hN` is the cohomology in degree `0` of
the mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`. -/
def relativeConeHomologyZeroSheafStalkIso (hN : IsTameBoundarySubset n N) (x : M) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.stalk x ≅
      ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {x})).homology 0 :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  TopCat.KSheaf.stalkIso (relativeConeHomologyZeroKSheaf S hN) x

/-- The presheaf underlying `relativeConeHomologyZeroSheaf S hN` is the presheaf of the K-sheaf
`relativeConeHomologyZeroKSheaf S hN`. -/
lemma relativeConeHomologyZeroSheaf_presheaf (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroSheaf S hN).presheaf =
      (relativeConeHomologyZeroKSheaf S hN).obj.toPresheaf :=
  (rfl)

/-- `relativeConeHomologyZeroSheafStalkIso` sends the germ at `x` of a section over `U` to its
component on `{x}`, in the cohomology in degree `0` of the cone on `{x}`. -/
@[reassoc (attr := simp)]
lemma germ_relativeConeHomologyZeroSheafStalkIso_hom (hN : IsTameBoundarySubset n N) (x : M)
    (U : Opens M) (hx : x ∈ U) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.germ U x hx ≫
        (relativeConeHomologyZeroSheafStalkIso S hN x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U {x} (singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x})) (relativeConeHomologyZeroKSheaf_obj S hN)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  -- the presheaves agree by definition, so the `eqToHom` is an identity
  exact (TopCat.KSheaf.germ_stalkIso_hom (relativeConeHomologyZeroKSheaf S hN) x U hx).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The stalks of the cohomology sheaf of the relative cone vanish away from `int M ∪ int N`.**
For a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and coefficients
in a module, the stalk of `relativeConeHomologyZeroSheaf S hN` is zero at every point that lies
neither in the interior of `M` nor in the image of the interior of `N` in `∂M`. -/
theorem isZero_stalk_relativeConeHomologyZeroSheaf (hN : IsTameBoundarySubset n N) {x : M}
    (hx : x ∉ (𝓡∂ (n + 1)).interior M ∪
      (↑) '' interior (((↑) : (𝓡∂ (n + 1)).boundary M → M) ⁻¹' N)) :
    IsZero ((relativeConeHomologyZeroSheaf S hN).presheaf.stalk x) :=
  have h := exactAt_relativeConeKPresheafOf_obj_singleton_of_notMem S hN
    (Compacts.coeOrderHom (TopCat.of M)) x (by rw [Compacts.coeOrderHom_apply]; rfl) hx 0
  h.isZero_homology.of_iso (relativeConeHomologyZeroSheafStalkIso S hN x)

end Sheaf

/-! ### Stalks and purity of the relative cone K-presheaf on `OnePoint X` -/

section Pure

open scoped Manifold

variable {X N}

/-- At a point of `X`, the support `K ∩ X` of the singleton `{x}` of `OnePoint X` is `{x}`. -/
@[simp]
lemma relativeConeSupport_singleton_coe (x : X) :
    relativeConeSupport X {(x : OnePoint X)} = {(x : M)} := by
  ext y
  simp only [mem_relativeConeSupport, Compacts.mem_singleton, OnePoint.coe_eq_coe,
    Subtype.ext_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ x.property, h⟩⟩

/-- At the point at infinity, the support `K ∩ X` of the singleton `{∞}` is empty. -/
@[simp]
lemma relativeConeSupport_singleton_infty : relativeConeSupport X {OnePoint.infty} = ∅ := by
  ext y
  simp

/-- At a point `x` of `X` that lies in `N`, the subset `N ∩ K ∩ X` of `N` for the singleton
`{x}` of `OnePoint X` is the point `x` of `N`. -/
lemma relativeConeSupportOf_singleton_coe_of_mem {x : X} (hx : (x : M) ∈ N) :
    relativeConeSupportOf N (Y := TopCat.of (OnePoint X)) (relativeConeSupport X)
      {(x : OnePoint X)} = {⟨x, hx⟩} := by
  ext
  rw [relativeConeSupportOf_apply]
  simp [Subtype.ext_iff]

/-- At a point `x` of `X` outside `N`, the subset `N ∩ K ∩ X` of `N` for the singleton `{x}`
of `OnePoint X` is empty. -/
lemma relativeConeSupportOf_singleton_coe_of_notMem {x : X} (hx : (x : M) ∉ N) :
    relativeConeSupportOf N (Y := TopCat.of (OnePoint X)) (relativeConeSupport X)
      {(x : OnePoint X)} = ∅ :=
  eq_empty_of_forall_notMem fun y hy ↦ hx <| by
    rw [relativeConeSupportOf_apply, mem_preimage, relativeConeSupport_singleton_coe,
      mem_singleton_iff] at hy
    exact hy ▸ y.property

/-- The support `K ∩ X` of a singleton of `OnePoint X` has at most one point. -/
lemma subsingleton_relativeConeSupport_singleton (x : OnePoint X) :
    (relativeConeSupport X {x}).Subsingleton := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe x => simp

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **The stalks of the relative cone K-presheaf are concentrated in degree `0`.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` and `N` a tame boundary subset of `M`. At
every point `x` of `OnePoint X`, the stalk `(relativeConeKPresheaf R X N (n + 1)).obj {x}`, the
mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`, is exact in every
degree `i ≠ 0`. -/
theorem exactAt_relativeConeKPresheaf_obj_singleton (hN : IsTameBoundarySubset n N)
    (x : OnePoint X) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheaf R X N (n + 1)).obj (op {x})).ExactAt i := by
  rw [relativeConeKPresheaf_def]
  exact exactAt_relativeConeKPresheafOf_obj_singleton (Y := TopCat.of (OnePoint X)) R hN
    (relativeConeSupport X) x (subsingleton_relativeConeSupport_singleton x) hi

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ) [WeaklyLocallyCompactSpace X]

/-- **The relative cone K-presheaf is pure.** Let `M` be a Hausdorff `(n + 1)`-manifold with
boundary, `X ⊆ M` closed (hence weakly locally compact, which the instance argument records) and
`N` a tame boundary subset of `M`. With coefficients in a module `S`, the relative cone
K-presheaf `relativeConeKPresheaf S X N (n + 1)` on `OnePoint X` is pure in the sense of
Definition A.5.1 of [Pardon2016] (`TopCat.KPresheaf.IsPure`): it is a homotopy K-sheaf, its
stalks are exact outside degree `0`, and its cohomology is locally bounded below.

So the cohomology of a stalk is concentrated in degree `0`. At a point `x` of `X` the stalk is the
mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`, whose cohomology in
degree `0` is `S` when `x` lies in the interior of `M` or in the interior of `N` in `∂M`, and zero
otherwise; this statement does not say what it is. -/
theorem isPure_relativeConeKPresheaf (hX : IsClosed X) (hN : IsTameBoundarySubset n N) :
    (relativeConeKPresheaf S X N (n + 1)).IsPure := by
  have hφ := isHomotopyKSheaf_relativeConeKPresheaf S N (n + 1) hX
  rw [relativeConeKPresheaf_def] at hφ ⊢
  exact isPure_relativeConeKPresheafOf S hN hφ subsingleton_relativeConeSupport_singleton
    (isClosed_relativeConeSupport hX)

end Pure

/-! ### The cones on `M` and on `OnePoint X`, pulled back to `X` -/

section Pullback

variable {X N} {Y Y' : TopCat.{w}}

/-- The pullback of the relative cone K-presheaf along a support map `Z` on `Y` by a continuous
map `f : Y' ⟶ Y` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the relative cone K-presheaf along
the support map `K ↦ Z (f K)` on `Y'`. -/
lemma pullback_obj_relativeConeKPresheafOf (Z : Compacts Y →o Set M) (f : Y' ⟶ Y) :
    (TopCat.KPresheaf.pullback f).obj (relativeConeKPresheafOf R N Z p) =
      relativeConeKPresheafOf R N
        (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p := by
  -- Restricted along `K ↦ f K`, the inclusion morphism along `Z` is the one along
  -- `K ↦ Z (f K)`. Its two sides have the same type because the restricted K-presheaves of
  -- relative chains are those along the composite support maps, which
  -- `TauCeti.pullback_obj_localChainKPresheaf` states.
  have h : Functor.whiskerLeft (Compacts.map_mono f f.hom.continuous).functor.op
      (relativeConeInclusion R N Z p) =
        relativeConeInclusion R N
          (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p := by
    ext K : 2
    simp only [Functor.whiskerLeft_app, relativeConeInclusion_app]
    -- The two sides differ only in the proofs of the inclusions of supports.
    rfl
  rw [relativeConeKPresheafOf_def, relativeConeKPresheafOf_def, TopCat.KPresheaf.pullback,
    Functor.whiskeringLeft_obj_obj, NatTrans.comp_mappingConeFunctor]
  exact congrArg NatTrans.mappingConeFunctor h

/-- For a compact subset `K` of `X ⊆ M`, the support `K' ∩ X` of its image `K'` in `OnePoint X`
is `K`, seen in `M`. -/
@[simp]
lemma relativeConeSupport_map_coe (K : Compacts X) :
    relativeConeSupport X (K.map ((↑) : X → OnePoint X) OnePoint.continuous_coe) =
      (↑) '' (K : Set X) := by
  rw [relativeConeSupport_apply, Compacts.coe_map,
    preimage_image_eq _ OnePoint.coe_injective]

variable (X N)

/-- The support maps of the two relative cones, pulled back to the compact subsets of `X ⊆ M`,
agree: both send `K` to `K` seen in `M`, the first through the inclusion `X → M`, the second
through `X → OnePoint X` and `relativeConeSupport X`. -/
theorem coeOrderHom_comp_map_subtypeVal_eq_relativeConeSupport_comp_map_coe :
    (Compacts.coeOrderHom (TopCat.of M)).comp
        ⟨Compacts.map (TopCat.ofHom (ContinuousMap.subtypeVal X))
          (TopCat.ofHom (ContinuousMap.subtypeVal X)).hom.continuous, Compacts.map_mono _ _⟩ =
      (relativeConeSupport X).comp
        ⟨Compacts.map (TopCat.ofHom ⟨((↑) : X → OnePoint X), OnePoint.continuous_coe⟩)
          (TopCat.ofHom ⟨((↑) : X → OnePoint X), OnePoint.continuous_coe⟩).hom.continuous,
          Compacts.map_mono _ _⟩ := by
  ext K : 2
  simp

/-- The relative cone K-presheaf on `M` (along `Compacts.coeOrderHom`), pulled back along the
inclusion `X → M`, equals the relative cone K-presheaf `relativeConeKPresheaf R X N p` on
`OnePoint X`, pulled back along `X → OnePoint X`, for any `X ⊆ M`: on a compact `K ⊆ X`, both are
the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`, with `K` seen in `M`. -/
theorem pullback_obj_relativeConeKPresheafOf_coeOrderHom :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) =
      (TopCat.KPresheaf.pullback
          (TopCat.ofHom ⟨((↑) : X → OnePoint X), OnePoint.continuous_coe⟩)).obj
        (relativeConeKPresheaf R X N p) := by
  rw [relativeConeKPresheaf_def, pullback_obj_relativeConeKPresheafOf,
    pullback_obj_relativeConeKPresheafOf,
    coeOrderHom_comp_map_subtypeVal_eq_relativeConeSupport_comp_map_coe]

/-- The isomorphism of K-presheaves on `X ⊆ M` between the pullback of the relative cone
K-presheaf on `M` along the inclusion `X → M` and the pullback of
`relativeConeKPresheaf R X N p` along `X → OnePoint X`, natural in the compact subsets of `X`.
It is `eqToIso` of their equality `pullback_obj_relativeConeKPresheafOf_coeOrderHom`, so each of
its components is an `eqToHom` (`relativeConeKPresheafPullbackIso_hom_app`,
`relativeConeKPresheafPullbackIso_inv_app`). -/
def relativeConeKPresheafPullbackIso :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj
        (relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) p) ≅
      (TopCat.KPresheaf.pullback
          (TopCat.ofHom ⟨((↑) : X → OnePoint X), OnePoint.continuous_coe⟩)).obj
        (relativeConeKPresheaf R X N p) :=
  eqToIso (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p)

lemma relativeConeKPresheafPullbackIso_def :
    relativeConeKPresheafPullbackIso R X N p =
      eqToIso (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p) :=
  (rfl)

/-- The component at `K` of `relativeConeKPresheafPullbackIso` is the `eqToHom` of the equality
of the values at `K` of the two pullbacks. -/
@[simp]
lemma relativeConeKPresheafPullbackIso_hom_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (relativeConeKPresheafPullbackIso R X N p).hom.app K =
      eqToHom (Functor.congr_obj (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p) K) := by
  rw [relativeConeKPresheafPullbackIso_def, eqToIso.hom, eqToHom_app]

/-- The component at `K` of the inverse of `relativeConeKPresheafPullbackIso` is the `eqToHom`
of the equality of the values at `K` of the two pullbacks, read from right to left. -/
@[simp]
lemma relativeConeKPresheafPullbackIso_inv_app (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (relativeConeKPresheafPullbackIso R X N p).inv.app K =
      eqToHom (Functor.congr_obj
        (pullback_obj_relativeConeKPresheafOf_coeOrderHom R X N p).symm K) := by
  rw [relativeConeKPresheafPullbackIso_def, eqToIso.inv, eqToHom_app]

end Pullback

end SymplecticGeometry

end
