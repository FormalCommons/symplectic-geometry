/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Constructions.ULift
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.Geometry.Manifold.Corners.RangeChart
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The relative cone K-presheaf

Let `X` be a closed subset and `N` any subset of a space `M`. On the one-point compactification
`OnePoint X`, a compact set `K` meets `M` in the subset `K ∩ X`, the image in `M` of its trace on
`X` (`SymplecticGeometry.relativeConeSupport`), which takes closed values. For an integer `p`,
the relative singular chains `C_(p - •)(N, N ∖ K)` and `C_(p - •)(M, M ∖ K)` are K-presheaves
on `OnePoint X` (Tau Ceti's `TauCeti.localChainKPresheaf`), and the inclusion of `N` in `M`
induces a morphism between them (`SymplecticGeometry.relativeConeInclusion`, an instance of
`TauCeti.localChainKPresheafMap`). Its objectwise
mapping cone is the *relative cone K-presheaf* (`SymplecticGeometry.relativeConeKPresheaf`), whose
term in degree `k` on `K` is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`.

For an `(n + 1)`-dimensional manifold `M` with boundary, `N` a subset of its boundary and
`p = n + 1`, this is the complex of Pardon's relative Poincaré–Lefschetz duality
[Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. Its homotopy K-sheaf axioms need
nothing of the manifold, so this file states them for any space `M` and any closed `X ⊆ M` that
is Hausdorff and weakly locally compact, when filtered colimits of coefficients exist and are
exact (`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`): both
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

## Main definitions

* `SymplecticGeometry.IsTameBoundarySubset n N`: `N` is a closed subset of the boundary of an
  `(n + 1)`-manifold with boundary which, read in a suitable chart of the boundary near any
  boundary point, is empty, a closed half-space or the whole chart.
* `SymplecticGeometry.relativeConeSupport X`: the monotone map `K ↦ K ∩ X` from the compact
  subsets of `OnePoint X` to the subsets of `M`.
* `SymplecticGeometry.relativeConeInclusion R X N p`: the morphism
  `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X` induced by the
  inclusion of `N`.
* `SymplecticGeometry.relativeConeKPresheaf R X N p`: its mapping cone.
* `SymplecticGeometry.euclideanHalfSpaceFunctional m`: the first coordinate on
  `ULift (EuclideanSpace ℝ (Fin m))`, whose half-space `{x | 0 ≤ x 0}` is Mathlib's
  `EuclideanHalfSpace m` up to `ULift`. It is the functional of the half-space models of tame
  boundary subsets.
* `SymplecticGeometry.chartedSpaceHalfSpace m M`: the charts of an `m`-manifold with boundary,
  modelled on Mathlib's `EuclideanHalfSpace m`, read in the half-space cut out by
  `SymplecticGeometry.euclideanHalfSpaceFunctional m`. Used as a local instance, it lets Tau
  Ceti's local homology lemmas for spaces charted on `{x : E | 0 ≤ f x}` apply to `M` as they
  are. The transport adapts the one inside the proof of Tau Ceti's
  `TauCeti.isZero_localHomology_of_isCompact_euclideanHalfSpace`, with `ULift` so that the model
  can live in the universe of `M`.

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
* `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`: for `X` closed in `M`, Hausdorff
  and weakly locally compact, with filtered colimits of coefficients that exist and are exact, the
  relative cone K-presheaf is a homotopy K-sheaf.
* `SymplecticGeometry.exactAt_relativeConeKPresheaf_obj_singleton`: for a Hausdorff
  `(n + 1)`-manifold with boundary `M` and a tame boundary subset `N`, the stalks of
  `relativeConeKPresheaf R X N (n + 1)` are exact outside degree `0`. Tau Ceti's
  `CochainComplex.exactAt_mappingCone` reduces this to the vanishing of `Hₖ(M, M ∖ {x})` for
  `k ≠ n + 1`, Tau Ceti's `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace` in the
  charts `chartedSpaceHalfSpace`, and of `Hₖ(N, N ∖ {x})` for `k ≠ n`, through Tau Ceti's
  `TauCeti.localChainComplex_extend_exactAt_iff`; at the point at infinity both supports are
  empty.
* `SymplecticGeometry.isZero_localHomology_of_isClosed_euclideanHalfSpace`: for a Hausdorff
  `m`-manifold with boundary `M` and a closed `Z ⊆ M`, `Hₖ(M, M ∖ Z)` vanishes for `k > m + 1`,
  with coefficients in a module. It is Tau Ceti's `TauCeti.isZero_localHomology_of_isClosed` with
  `TauCeti.isZero_localHomology_of_isCompact_halfSpace` in the charts `chartedSpaceHalfSpace`.
* `SymplecticGeometry.exactAt_localChainKPresheaf_relativeConeSupport_obj` and
  `SymplecticGeometry.exactAt_localChainKPresheaf_relativeConeSupportOf_obj`: for `X` closed, with
  coefficients in a module, the cohomology of the K-presheaves of relative chains of `M` and of
  `N` vanishes on every compact set in degrees `≤ -2` and `≤ -1` respectively, since `K ∩ X` is
  closed and local homology along closed sets vanishes above the dimension plus one
  (`SymplecticGeometry.isZero_localHomology_of_isClosed_euclideanHalfSpace` for `M`, and
  `SymplecticGeometry.IsTameBoundarySubset.isZero_localHomology_of_isClosed` for `N`).
* `SymplecticGeometry.isPure_relativeConeKPresheaf`: for `X` closed and `N` a tame boundary
  subset, the relative cone K-presheaf `relativeConeKPresheaf R X N (n + 1)`, with coefficients
  in a module, is pure (Tau Ceti's `TopCat.KPresheaf.IsPure`). The bound below is uniform, from
  the two previous results and `TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, as in
  Tau Ceti's `TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`.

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

/-! ### The first coordinate functional -/

section Functional

variable (m : ℕ) [NeZero m]

/-- The first coordinate `x ↦ x 0` on `ULift (EuclideanSpace ℝ (Fin m))`, a continuous linear
functional whose half-space `{x | 0 ≤ x 0}` is Mathlib's `EuclideanHalfSpace m`, up to
`ULift`. -/
def euclideanHalfSpaceFunctional : StrongDual ℝ (ULift.{w} (EuclideanSpace ℝ (Fin m))) :=
  (EuclideanSpace.proj (0 : Fin m)).comp
    (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin m))).toContinuousLinearMap

variable {m} in
@[simp]
lemma euclideanHalfSpaceFunctional_apply (x : ULift.{w} (EuclideanSpace ℝ (Fin m))) :
    euclideanHalfSpaceFunctional m x = x.down 0 := by
  simp [euclideanHalfSpaceFunctional]

lemma euclideanHalfSpaceFunctional_ne_zero : euclideanHalfSpaceFunctional.{w} m ≠ 0 := fun h ↦ by
  simpa using congr($h (ULift.up (EuclideanSpace.single (0 : Fin m) 1)))

end Functional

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
  {M : Type w} [TopologicalSpace M] (X : Set M) (N : Set M) (p : ℤ)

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

/-- The subset `N ∩ K ∩ X` of `N`, for a compact subset `K` of `OnePoint X`: the preimage of
`relativeConeSupport X K` in `N`. -/
def relativeConeSupportOf : Compacts (OnePoint X) →o Set N :=
  ⟨fun K ↦ (↑) ⁻¹' relativeConeSupport X K, fun _ _ h ↦ preimage_mono
    ((relativeConeSupport X).monotone h)⟩

variable {X N} in
@[simp]
lemma relativeConeSupportOf_apply (K : Compacts (OnePoint X)) :
    relativeConeSupportOf X N K = (↑) ⁻¹' relativeConeSupport X K :=
  (rfl)

/-- The preimage of `K ∩ X` under the inclusion of `N` in `M` lies in `relativeConeSupportOf`. -/
lemma subtypeVal_preimage_relativeConeSupport_subset (K : Compacts (OnePoint X)) :
    ContinuousMap.subtypeVal N ⁻¹' relativeConeSupport X K ⊆ relativeConeSupportOf X N K :=
  fun x hx ↦ by rwa [relativeConeSupportOf_apply, mem_preimage, ← ContinuousMap.subtypeVal_apply]

/-- The morphism `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X`
induced by the inclusion of `N` in `M`, where `K` stands for the subset `K ∩ X` of `M`. -/
def relativeConeInclusion :
    localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p ⟶
      localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p :=
  localChainKPresheafMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_relativeConeSupport_subset X N) p

lemma relativeConeInclusion_def :
    relativeConeInclusion R X N p = localChainKPresheafMap R (ContinuousMap.subtypeVal N)
      (subtypeVal_preimage_relativeConeSupport_subset X N) p :=
  (rfl)

@[simp]
lemma relativeConeInclusion_app (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) :
    (relativeConeInclusion R X N p).app K =
      extendMap (localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_relativeConeSupport_subset X N K.unop)) _ := by
  rw [relativeConeInclusion_def, localChainKPresheafMap_app]

/-- The relative cone K-presheaf on the one-point compactification of `X ⊆ M`, for `N ⊆ M`: on a
compact set `K`, the mapping cone of the map `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` induced
by the inclusion of `N`, where `K` stands for the subset `K ∩ X` of `M`. Its term in degree `k`
is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `relativeConeKPresheaf_map`, a map between values, typechecks only then.
@[expose]
def relativeConeKPresheaf : TopCat.KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X)) :=
  NatTrans.mappingConeFunctor (relativeConeInclusion R X N p)

lemma relativeConeKPresheaf_def :
    relativeConeKPresheaf R X N p = NatTrans.mappingConeFunctor (relativeConeInclusion R X N p) :=
  (rfl)

@[simp]
lemma relativeConeKPresheaf_obj (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) :
    (relativeConeKPresheaf R X N p).obj K =
      CochainComplex.mappingCone ((relativeConeInclusion R X N p).app K) :=
  (rfl)

lemma relativeConeKPresheaf_map {K L : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ} (h : K ⟶ L) :
    (relativeConeKPresheaf R X N p).map h =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p).map h)
        ((localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p).map h)
        ((relativeConeInclusion R X N p).naturality h).symm :=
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

/-- `K ↦ C_(p - •)(M, M ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed,
Hausdorff and weakly locally compact. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupport (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p relativeConeSupport_bot
    (fun K L ↦ (relativeConeSupport_sup K L).subset)
    (fun K L ↦ (relativeConeSupport_inf K L).symm.subset) (isClosed_relativeConeSupport hX)
    fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_relativeConeSupport hX K hT hTK

/-- `K ↦ C_(p - •)(N, N ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed,
Hausdorff and weakly locally compact. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p (by simp) (fun K L ↦ by simp [preimage_union])
    (fun K L ↦ by simp [preimage_inter])
    (fun K ↦ (isClosed_relativeConeSupport hX K).preimage continuous_subtypeVal)
    fun K T hT hTK ↦
      let ⟨L, hL, hTL⟩ := exists_mem_compactNhds_disjoint_relativeConeSupport hX K
        (hT.image continuous_subtypeVal) (disjoint_image_left.2 hTK)
      ⟨L, hL, disjoint_image_left.1 hTL⟩

/-- **The relative cone K-presheaf is a homotopy K-sheaf.** For a closed subset `X` of a space
`M`, with `X` Hausdorff and weakly locally compact, and any `N ⊆ M`, the K-presheaf on
`OnePoint X` that sends `K` to the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`,
with `K` standing for `K ∩ X`, satisfies Pardon's homotopy K-sheaf axioms (Definition A.2.5 of
[Pardon2016]), when filtered colimits exist and are exact in the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheaf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] (hX : IsClosed X) :
    (relativeConeKPresheaf R X N p).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf R N p hX)
    (isHomotopyKSheaf_localChainKPresheaf_relativeConeSupport R p hX)

end Homotopy

/-! ### Charts in a half-space cut out by a functional -/

section HalfSpace

open scoped Manifold

variable (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M]

/-- The charts of an `m`-manifold `M` with boundary, modelled on `EuclideanHalfSpace m`, read in
the half-space `{x | 0 ≤ euclideanHalfSpaceFunctional m x}` of
`ULift.{w} (EuclideanSpace ℝ (Fin m))`: each chart is followed by the homeomorphism
`x ↦ ULift.up x` between the two half-spaces. With it as a local instance, Tau Ceti's local
homology lemmas for spaces charted on a half-space `{x : E | 0 ≤ f x}`, which ask for `E` in the
universe of the space, apply to `M : Type w`. -/
@[instance_reducible]
def chartedSpaceHalfSpace :
    ChartedSpace {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) |
      0 ≤ euclideanHalfSpaceFunctional m x} M :=
  let e : EuclideanHalfSpace m ≃ₜ {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) |
      0 ≤ euclideanHalfSpaceFunctional m x} := Homeomorph.ulift.symm.subtype fun x ↦ by simp
  e.chartedSpaceComp M

variable {m M}

/-- The chart at `x` of `chartedSpaceHalfSpace m M` has the source of the chart at `x` of `M`. -/
lemma chartedSpaceHalfSpace_chartAt_source (x : M) :
    (@chartAt _ _ M _ (chartedSpaceHalfSpace.{w} m M) x).source =
      (chartAt (EuclideanHalfSpace m) x).source := by
  rw [chartedSpaceHalfSpace, Homeomorph.chartAt_chartedSpaceComp,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, preimage_univ,
    inter_univ]

/-- The chart at `x` of `chartedSpaceHalfSpace m M` is the chart at `x` of `M`, followed by
`ULift.up`. -/
@[simp]
lemma chartedSpaceHalfSpace_chartAt_apply (x y : M) :
    ((@chartAt _ _ M _ (chartedSpaceHalfSpace.{w} m M) x y : ULift _).down :
      EuclideanSpace ℝ (Fin m)) =
      Subtype.val (chartAt (EuclideanHalfSpace m) x y) := by
  rw [chartedSpaceHalfSpace, Homeomorph.chartAt_chartedSpaceComp, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.subtype_apply_coe]
  simp

end HalfSpace

/-! ### Local homology of a manifold with boundary along closed sets -/

section ClosedBound

open scoped Manifold

variable {m : ℕ} [NeZero m] {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace m) M] {Λ : Type w} [Ring Λ] (R : ModuleCat.{w} Λ)

attribute [local instance] chartedSpaceHalfSpace in
/-- **Local homology of a manifold with boundary along closed sets vanishes above one more than
its dimension.** For a Hausdorff `m`-manifold with boundary `M` and a closed `Z ⊆ M`, compact or
not, `Hₖ(M, M ∖ Z)` vanishes for `k > m + 1`, with coefficients in a module. -/
theorem isZero_localHomology_of_isClosed_euclideanHalfSpace {Z : Set M} (hZ : IsClosed Z)
    {k : ℕ} (hk : m + 1 < k) : IsZero (localHomology R Z k) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ m) (M := M)
  isZero_localHomology_of_isClosed (n := m) R
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace R
      (euclideanHalfSpaceFunctional_ne_zero m) (by simp) hK hk) hZ hk

end ClosedBound

/-! ### Stalks of the relative cone K-presheaf -/

section Stalk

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
    relativeConeSupportOf X N {(x : OnePoint X)} = {⟨x, hx⟩} := by
  ext
  simp [Subtype.ext_iff]

/-- At a point `x` of `X` outside `N`, the subset `N ∩ K ∩ X` of `N` for the singleton `{x}`
of `OnePoint X` is empty. -/
lemma relativeConeSupportOf_singleton_coe_of_notMem {x : X} (hx : (x : M) ∉ N) :
    relativeConeSupportOf X N {(x : OnePoint X)} = ∅ :=
  eq_empty_of_forall_notMem fun y hy ↦ hx <| by
    rw [relativeConeSupportOf_apply, mem_preimage, relativeConeSupport_singleton_coe,
      mem_singleton_iff] at hy
    exact hy ▸ y.property

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

attribute [local instance] chartedSpaceHalfSpace in
/-- **The stalks of the relative cone K-presheaf are concentrated in degree `0`.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `X ⊆ M` and `N` a tame boundary subset of `M`. At
every point `x` of `OnePoint X`, the stalk `(relativeConeKPresheaf R X N (n + 1)).obj {x}`, the
mapping cone of `C_(n + 1 - •)(N, N ∖ {x}) ⟶ C_(n + 1 - •)(M, M ∖ {x})`, is exact in every
degree `i ≠ 0`. -/
theorem exactAt_relativeConeKPresheaf_obj_singleton (hN : IsTameBoundarySubset n N)
    (x : OnePoint X) {i : ℤ} (hi : i ≠ 0) :
    ((relativeConeKPresheaf R X N (n + 1)).obj (op {x})).ExactAt i := by
  rw [relativeConeKPresheaf_obj]
  refine CochainComplex.exactAt_mappingCone _ rfl ?_ ?_
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]
    intro k hk
    induction x using OnePoint.rec with
    | infty => simpa using isZero_localHomology_empty R k
    | coe x =>
      rw [relativeConeSupport_singleton_coe]
      exact isZero_localHomology_singleton_of_mem_source_halfSpace (n := n + 1) R
        (chartAt _ (x : M)) (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (by simp)
        (mem_chart_source _ _) (by omega)
  · rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]
    intro k hk
    induction x using OnePoint.rec with
    | infty => simpa using isZero_localHomology_empty R k
    | coe x =>
      by_cases hxN : (x : M) ∈ N
      · rw [relativeConeSupportOf_singleton_coe_of_mem hxN]
        exact hN.isZero_localHomology_singleton R _ (by omega)
      · rw [relativeConeSupportOf_singleton_coe_of_notMem hxN]
        exact isZero_localHomology_empty R k

end Stalk

/-! ### Purity of the relative cone K-presheaf -/

section Pure

open scoped Manifold

variable {X N} {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- For a closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M` and coefficients
in a module, the cohomology of `K ↦ C_(n + 1 - •)(M, M ∖ (K ∩ X))` vanishes in degrees `≤ -2` on
every compact subset `K` of `OnePoint X`, since `Hₖ(M, M ∖ Z)` vanishes for `k > n + 2` and every
closed `Z ⊆ M` (`isZero_localHomology_of_isClosed_euclideanHalfSpace`). -/
theorem exactAt_localChainKPresheaf_relativeConeSupport_obj (hX : IsClosed X)
    (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) {i : ℤ} (hi : i ≤ -2) :
    ((localChainKPresheaf (X := TopCat.of (OnePoint X)) S (relativeConeSupport X)
      (n + 1)).obj K).ExactAt i := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]
  intro k hk
  exact isZero_localHomology_of_isClosed_euclideanHalfSpace (m := n + 1) S
    (isClosed_relativeConeSupport hX K.unop) (by omega)

/-- For a closed subset `X` of a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary
subset `N` and coefficients in a module, the cohomology of `K ↦ C_(n + 1 - •)(N, N ∖ (K ∩ X))`
vanishes in degrees `≤ -1` on every compact subset `K` of `OnePoint X`, since `Hₖ(N, N ∖ Z)`
vanishes for `k > n + 1` and every closed `Z ⊆ N`. -/
theorem exactAt_localChainKPresheaf_relativeConeSupportOf_obj (hX : IsClosed X)
    (hN : IsTameBoundarySubset n N) (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) {i : ℤ}
    (hi : i ≤ -1) :
    ((localChainKPresheaf (X := TopCat.of (OnePoint X)) S (relativeConeSupportOf X N)
      (n + 1)).obj K).ExactAt i := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hX.weaklyLocallyCompactSpace
  rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]
  intro k hk
  exact hN.isZero_localHomology_of_isClosed S
    ((isClosed_relativeConeSupport hX K.unop).preimage continuous_subtypeVal) (by omega)

variable [WeaklyLocallyCompactSpace X]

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
    (relativeConeKPresheaf S X N (n + 1)).IsPure where
  toIsHomotopyKSheaf := isHomotopyKSheaf_relativeConeKPresheaf S N _ hX
  exactAt_singleton x _ hi := exactAt_relativeConeKPresheaf_obj_singleton S hN x hi
  locallyBoundedBelow := TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor _
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -2,
      fun K _ _ hi ↦ exactAt_localChainKPresheaf_relativeConeSupportOf_obj S hX hN (op K)
        (by omega)⟩)
    (TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -2,
      fun K _ _ hi ↦ exactAt_localChainKPresheaf_relativeConeSupport_obj S hX (op K) hi⟩)

end Pure

end SymplecticGeometry

end
