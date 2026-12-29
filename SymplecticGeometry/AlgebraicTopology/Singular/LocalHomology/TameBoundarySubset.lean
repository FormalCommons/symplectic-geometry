/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.OnePoint
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Duality
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.Geometry.Manifold.Corners.RangeChart
import TauCeti.Topology.Homeomorph.ULift

/-!
# Tame boundary subsets and their local homology

Let `M` be an `(n + 1)`-manifold with boundary, modelled on Mathlib's
`EuclideanHalfSpace (n + 1)`. A *tame boundary subset* of `M`
(`SymplecticGeometry.IsTameBoundarySubset`) is a closed subset `N` of the boundary `∂M` that, in
suitable charts of `∂M` (Tau Ceti's `TauCeti.boundaryChartedSpace` makes `∂M` an `n`-manifold),
is empty, a half-space or everything: the condition on `N` in [Pardon2016, Lemma A.6.4]. This
file defines them, gives their local models as spaces of their own, and computes the local
homology of `N` that the purity of the relative cone K-presheaf
(`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/Basic.lean`) needs.

## Main definitions

* `SymplecticGeometry.IsTameBoundarySubset n N`: `N` is a closed subset of the boundary of an
  `(n + 1)`-manifold with boundary which, read in a suitable chart of the boundary near any
  boundary point, is empty, a closed half-space or the whole chart. The empty set and the whole
  boundary are examples (`SymplecticGeometry.isTameBoundarySubset_empty`,
  `SymplecticGeometry.isTameBoundarySubset_boundary`), and so is the boundary of a space charted
  on the half-space `{x | 0 ≤ f x}` of a nonzero functional, for the half-space model
  (`SymplecticGeometry.isTameBoundarySubset_boundary_halfSpaceModelWithCorners`).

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
  in a module, `Hₖ(N, N ∖ K)` vanishes for `k > n` when `K ⊆ N` is compact, and also when `K` is
  only closed. The first is local, by Tau Ceti's
  `TauCeti.isZero_localHomology_of_isCompact_of_forall_mem_nhds`, and near a point it is Tau
  Ceti's `TauCeti.isZero_localHomology_of_subset_source_halfSpace` in a half-space model, or
  `TauCeti.isZero_localHomology_of_isCompact` read in a chart to the whole space. The second
  follows from the first and the bound at points: the local chains along `K` on `OnePoint K` are
  then pure, by Tau Ceti's `TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`, and
  `SymplecticGeometry.isZero_localHomology_of_isPure_localChainKPresheaf` concludes.
* `SymplecticGeometry.IsTameBoundarySubset.exactAt_localChainKPresheaf_obj_of_isClosed`: with
  coefficients in a module, the cohomology of the K-presheaf of relative chains of `N` along a
  support map vanishes in degrees `≤ 0` on every compact set whose support is closed, through
  Tau Ceti's `TauCeti.localChainComplex_extend_exactAt_iff`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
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

section HalfSpace

open scoped Manifold

variable {n : ℕ} (M : Type*) [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]

/-- **The boundary of a space charted on a half-space is a tame boundary subset.** For `M`
charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space of dimension
`n + 1`, read in `EuclideanHalfSpace (n + 1)` through
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`, the boundary for the half-space model
`f.halfSpaceModelWithCorners hf` is a tame boundary subset. -/
theorem isTameBoundarySubset_boundary_halfSpaceModelWithCorners
    (hn : Module.finrank ℝ E = n + 1) :
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
    IsTameBoundarySubset n ((f.halfSpaceModelWithCorners hf).boundary M) := by
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  rw [← ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M]
  exact isTameBoundarySubset_boundary n M

end HalfSpace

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
  have hE : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = n :=
    Module.finrank_ulift_euclideanSpace_fin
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
  have hE : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = n :=
    finrank_ulift_euclideanSpace_fin
  refine isZero_localHomology_of_isCompact_of_forall_mem_nhds R (fun x ↦ ?_) hK hk
  rcases hN.exists_openPartialHomeomorph x with ⟨f, φ, hf, hx, -⟩ | ⟨⟨φ, hx⟩, -⟩
  · exact ⟨φ.source, φ.open_source.mem_nhds hx, fun B hB hBc k hk ↦
      isZero_localHomology_of_subset_source_halfSpace R hf hE φ hBc hB hk⟩
  · exact ⟨φ.source, φ.open_source.mem_nhds hx, fun B hB hBc k hk ↦
      φ.isZero_localHomology_of_isCompact_of_subset_source R
        (fun _ hK _ hk ↦ TauCeti.isZero_localHomology_of_isCompact R hE hK hk) hBc hB hk⟩

/-- **Local homology of a tame boundary subset along closed sets vanishes above its
dimension.** For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary,
seen as a space of its own, and a closed `Z ⊆ N`, compact or not, `Hₖ(N, N ∖ Z)` vanishes for
`k > n`, with coefficients in a module. The local chains along `Z` on `OnePoint Z` are pure
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`, from the bounds at points and
along compact sets), and `isZero_localHomology_of_isPure_localChainKPresheaf` turns that purity
into the vanishing. -/
theorem IsTameBoundarySubset.isZero_localHomology_of_isClosed (hN : IsTameBoundarySubset n N)
    {Z : Set N} (hZ : IsClosed Z) {k : ℕ} (hk : n < k) : IsZero (localHomology R Z k) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := hN.isClosed.weaklyLocallyCompactSpace
  have := hZ.weaklyLocallyCompactSpace
  isZero_localHomology_of_isPure_localChainKPresheaf R
    (isPure_localChainKPresheaf_onePointPreimage_of_isZero R hZ (m := n)
      (fun x _ _ hk ↦ hN.isZero_localHomology_singleton R x hk)
      fun _ hK _ hk ↦ hN.isZero_localHomology_of_isCompact R hK hk) hk

end Bounds

section Presheaf

open scoped Manifold

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Y : TopCat.{w}} {Λ : Type w}
  [Ring Λ] (S : ModuleCat.{w} Λ)

/-- For a tame boundary subset `N` of a Hausdorff `(n + 1)`-manifold with boundary, coefficients
in a module and a monotone map `Z'` from the compact subsets of a space `Y` to the subsets of `N`,
the cohomology of `K ↦ C_(n + 1 - •)(N, N ∖ Z' K)` vanishes in degrees `≤ 0` on every `K` with
`Z' K` closed in `N`, since `Hₖ(N, N ∖ Z' K)` then vanishes for `k > n`
(`IsTameBoundarySubset.isZero_localHomology_of_isClosed`). -/
theorem IsTameBoundarySubset.exactAt_localChainKPresheaf_obj_of_isClosed
    (hN : IsTameBoundarySubset n N) (Z' : Compacts Y →o Set N) (K : (Compacts Y)ᵒᵖ)
    (hZ' : IsClosed (Z' K.unop)) {i : ℤ} (hi : i ≤ 0) :
    ((localChainKPresheaf S Z' (n + 1)).obj K).ExactAt i :=
  (localChainComplex_extend_exactAt_iff S _ _ _).2 fun _ hk ↦
    hN.isZero_localHomology_of_isClosed S hZ' (by omega)

end Presheaf

end SymplecticGeometry

end
