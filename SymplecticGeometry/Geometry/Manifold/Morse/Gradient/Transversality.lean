/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import Mathlib.Analysis.LocallyConvex.HahnBanach
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.TangentCone.LocalHomeomorph
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# Transverse intersections of the stable and unstable sets of a Morse–Smale negative gradient

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, and `f` a function whose negative gradient for `g` is
Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`). Write `φ` for the flow of `-∇f`, and let
`a` and `b` be nondegenerate critical points of `f`, of Morse indices `ind a` and `ind b`. The
unstable set `W^u(a)` and the stable set `W^s(b)` of `φ` are embedded submanifolds of `M`
(`SymplecticGeometry.exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow` and its
stable analogue), and the Morse–Smale condition says that they are transverse at each common
point `z`. This file draws the consequences at such a point.

* Near `z`, a chart of the maximal smooth atlas flattens `W^u(a) ∩ W^s(b)` onto the intersection
  of the tangent spaces of `W^u(a)` and `W^s(b)` at `z`, which is the tangent space of
  `W^u(a) ∩ W^s(b)` at `z`; it has dimension `ind a - ind b`.
* The set `W^u(a) ∩ W^s(b)` is invariant under the flow, so the velocity `-∇f z` is tangent to it.
* If `a ≠ b`, then `z` is not a critical point, so `-∇f z ≠ 0` and `ind b < ind a`. Hence
  `W^u(a) ∩ W^s(b)` is empty when `a ≠ b` and `ind a ≤ ind b`.
* If `a ≠ b` and `f z = c`, the level `{f = c}` is transverse to `W^u(a) ∩ W^s(b)` at `z`, since
  `df_z (-∇f z) = -‖∇f z‖² < 0`; a chart of the maximal smooth atlas flattens the level slice
  `W^u(a) ∩ W^s(b) ∩ f ⁻¹' {c}` near `z`, onto a subspace of dimension `ind a - ind b - 1`. So
  a nonempty level slice is a smooth submanifold of `M` of that dimension.

Tangent spaces of subsets of `M` are spans of tangent cones (`TauCeti.mtangentConeAt`), as in
`SymplecticGeometry.IsMorseSmaleGradient`.

## Main declarations

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `exists_isSliceChart_unstableSet_inter_stableSet`: the slice chart of `W^u(a) ∩ W^s(b)` near
  `z`;
* `span_mtangentConeAt_unstableSet_inter_stableSet` and
  `finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex`: its tangent
  space and the dimension of that space;
* `manifoldMorseIndex_lt` and `unstableSet_inter_stableSet_eq_empty`: the Morse index drops
  strictly along a connecting trajectory;
* `exists_isSliceChart_unstableSet_inter_stableSet_level` and
  `finrank_inf_ker_add_manifoldMorseIndex_add_one`: the slice chart of a level slice, and the
  dimension of its slice; `exists_isSliceChart_unstableSet_inter_stableSet_level_finrank`
  combines the two: when `ind a = k + 1 + ind b`, a slice chart of the level slice onto a
  subspace of dimension `k`;
* `span_mtangentConeAt_unstableSet_inter_stableSet_level` and
  `finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex`: the
  tangent space of the level slice at `z` is that of `W^u(a) ∩ W^s(b)` cut by `ker df_z`, and it
  has dimension `ind a - ind b - 1`;
* `finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq`: so any two level slices
  between `a` and `b` have tangent spaces of the same dimension;
* `exists_continuousLinearMap_ker_inf_span_mtangentConeAt_level_eq_bot`: a continuous linear map
  `E → ℝ^d`, `d = ind a - ind b - 1`, injective on that tangent space;
* `exists_openPartialHomeomorph_comp_extChartAt_level`: a map to `ℝ^d`, read in the extended
  chart at `z`, whose derivative is injective on the tangent space of the level slice, of
  dimension `d`, is a local homeomorphism of the level slice near `z`;
* `exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`: a nonempty level slice is a smooth
  manifold of dimension `ind a - ind b - 1`, smoothly embedded in `M`;
* `isDiscrete_unstableSet_inter_stableSet_level`: so when `ind a = ind b + 1`, every level slice
  is discrete.

These rest on statements, in the namespace `SymplecticGeometry`, that need no transversality:

* `neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet`: the velocity of the flow
  is tangent to `W^u(a) ∩ W^s(b)`;
* `mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow`: for `a ≠ b`, the points
  of `W^u(a) ∩ W^s(b)` are not critical
  (`notMem_criticalPoints_of_mem_unstableSet_inter_stableSet_negGradientFlow`), and the gradient
  vanishes at none of them (`mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow`),
  so `f` decreases at nonzero speed along their orbits
  (`mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow`);
* `span_mtangentConeAt_sup_ker_eq_top_of_isInvariant_negGradientFlow`: at a point of a set `S`
  invariant under the flow where `df ≠ 0`, the levels of `f` are transverse to `S`;
* `span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow`:
  for `a ≠ b`, the levels of `f` are transverse to `W^u(a) ∩ W^s(b)`, the case
  `S = W^u(a) ∩ W^s(b)` of the previous one.

The first and the third are the negative gradient cases of `Flow.mem_mtangentConeAt_of_isInvariant`
and `Flow.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`), with
`TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff`.

The file also gives `range_prod_fderiv_comp_extChartAt_symm_eq_top_of_isInvariant_negGradientFlow`:
at a point `z` of an invariant set `S` with `df_z ≠ 0`, a surjection whose kernel contains the
tangent space of `S`, paired with `df_z` read in the extended chart at `z`, is onto. Like the
fourth, it rests on the third, and `ParamChainNear/LevelNormal/Basic.lean` and
`ParamChainNear/LevelNormal/End.lean` use it for the normal coordinates of an inner level and of
an end level.

## Implementation notes

The proofs follow those that Tau Ceti gives, in the namespace `TauCeti.IsAdaptedPseudoGradient`,
for an adapted pseudo-gradient, which near each critical point is the linear field of a Morse
chart. In `TauCeti.Geometry.Manifold.Morse.Stable.Transversality` these are
`exists_unstableSet_inter_stableSet_chart`, `span_mtangentConeAt_unstableSet_inter_stableSet`,
`finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex`,
`mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet` and
`manifoldMorseIndex_lt_of_mem_unstableSet_inter_stableSet`; in
`TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice` they are
`exists_unstableSet_inter_stableSet_level_chart` and the dimension count
`finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex`. The
latter go through the Morse–Bott statement
`TauCeti.IsBottAdaptedPseudoGradient.exists_isSliceChart_inter_level_of_isInvariant`
(`TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing`). The manifold structure on a level slice
follows `IsMorseSmale.exists_unstableSet_inter_stableSet_level_isManifold` of
`TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`, with Tau Ceti's
`TauCeti.exists_isSmoothEmbedding_of_finrankSubspaceCharts` in place of
`TauCeti.exists_isManifold_of_finrankSubspaceCharts`. The discreteness of index-one level slices
follows `TauCeti.IsAdaptedPseudoGradient.isDiscrete_unstableSet_inter_stableSet_level` of
`TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`. Here they are run for the negative gradient
of an arbitrary smooth metric, with the slice charts of the stable and
unstable sets of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold` in place of those of an
adapted pseudo-gradient.

A level slice is written `W^u(a) ∩ W^s(b) ∩ f ⁻¹' {c}` where it is a set, and with
`{x | f x = c}` in `exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`, where it is the
type of a manifold: that is the form of the slices in
`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph` and `Flow.levelSliceDiffeomorph`, which
take the structures that it gives, and of Tau Ceti's `Flow.orbitQuotientHomeomorphLevelSlice` and
`Flow.levelSliceHomeomorph`, on which the library's `Flow.levelSliceDiffeomorph` is built.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 6.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
-/

public section

open Bundle Filter Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {a b z : M}

/-! ### Invariant sets and connecting trajectories -/

/-- **The velocity of the flow is tangent to `W^u(a) ∩ W^s(b)`.** At a point `z` of the
intersection of the unstable set of `a` and the stable set of `b` for the flow of `-∇f`, the
vector `-∇f z` lies in the span of the tangent cone of that intersection. -/
theorem neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
    -mgradient 𝓘(ℝ, E) f z ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z) :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  Submodule.subset_span (Flow.mem_mtangentConeAt_of_isInvariant
    (isMIntegralCurve_negGradientFlow g hf) (Flow.isInvariant_unstableSet_inter_stableSet _ a b) hz)

/-- **Connecting trajectories avoid the critical points.** A point on a trajectory of the flow of
`-∇f` from `a` to a different point `b` is not a critical point of `f`: a critical point is fixed
by the flow, and a fixed point lies on no unstable or stable set but its own. -/
theorem mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z ≠ 0 := fun h0 ↦ by
  have hfix : ∀ t, negGradientFlow g hf t z = z :=
    negGradientFlow_eq_self g hf (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)
  exact hab (Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hfix hz)

/-- A point on a trajectory of the flow of `-∇f` from `a` to a different point `b` is not a
critical point of `f`. -/
theorem notMem_criticalPoints_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    z ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
  mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 h)

/-- The gradient of `f` does not vanish at a point on a trajectory of the flow of `-∇f` from `a`
to a different point `b`. -/
theorem mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mgradient 𝓘(ℝ, E) f z ≠ 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [ne_eq, mgradient_eq_zero_iff, mvfderiv_eq_zero_iff]
  exact mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz

/-- Along a trajectory of the flow of `-∇f` from `a` to a different point `b`, `f` decreases at
nonzero speed: `df_z (-∇f z) < 0` at each point `z` of `W^u(a) ∩ W^s(b)`. -/
theorem mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mvfderiv 𝓘(ℝ, E) f z (-mgradient 𝓘(ℝ, E) f z) < 0 :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  mvfderiv_apply_neg_mgradient_lt_zero_iff_notMem_criticalPoints.2
    (notMem_criticalPoints_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz)

/-- **Levels are transverse to invariant sets away from the critical points.** Let `S` be
invariant under the flow of `-∇f` and `z ∈ S` with `df_z ≠ 0`. Then the tangent space of `S` at
`z` and the kernel of `df_z`, the tangent space of the level of `f` through `z`, span the tangent
space of `M`: the velocity `-∇f z` is tangent to `S`, and `df_z (-∇f z) < 0`. -/
theorem span_mtangentConeAt_sup_ker_eq_top_of_isInvariant_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {S : Set M} (hS : IsInvariant (negGradientFlow g hf) S)
    (hzS : z ∈ S) (hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z ≠ 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z) ⊔ (mvfderiv 𝓘(ℝ, E) f z).ker = ⊤ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact Flow.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (isMIntegralCurve_negGradientFlow g hf) hS hzS
    (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 (mvfderiv_eq_zero_iff.not.2 hdf)).ne

/-- **Levels are transverse to connecting trajectories.** At a point `z` of `W^u(a) ∩ W^s(b)`
with `a ≠ b`, the tangent space of `W^u(a) ∩ W^s(b)` and the kernel of `df_z`, the tangent space of
the level of `f` through `z`, span the tangent space of `M`: the velocity `-∇f z` is tangent to
`W^u(a) ∩ W^s(b)`, and `df_z (-∇f z) < 0`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z) ⊔
      (mvfderiv 𝓘(ℝ, E) f z).ker = ⊤ :=
  span_mtangentConeAt_sup_ker_eq_top_of_isInvariant_negGradientFlow g hf
    (Flow.isInvariant_unstableSet_inter_stableSet _ a b) hz
    (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz)

/-- **A level is transverse to an invariant set, in a chart.** Let `S` be invariant under the
flow of `-∇f`, let `z ∈ S` with `df_z ≠ 0`, and let `A` be a linear map onto a space `F` whose
kernel contains the span of the tangent cone of `S` at `z`. Then `A`, paired with the derivative
of `f` read in the extended chart at `z`, is onto `F × ℝ`: the flow direction lies in the kernel
of `A`, and `df_z` does not vanish on it. -/
theorem range_prod_fderiv_comp_extChartAt_symm_eq_top_of_isInvariant_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (hA : Function.Surjective A) {S : Set M}
    (hS : IsInvariant (negGradientFlow g hf) S) (hzS : z ∈ S)
    (hker : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z) ≤ A.ker)
    (hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z ≠ 0) :
    (A.prod (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z))).range =
      ⊤ := by
  have htop := span_mtangentConeAt_sup_ker_eq_top_of_isInvariant_negGradientFlow g hf hS hzS hdf
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm] at htop
  have hs : Function.Surjective
      (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)) := by
    have := LinearMap.range_eq_top.1 (range_mvfderiv_eq_top_of_mfderiv_ne_zero hdf)
    rwa [mvfderiv_eq_fderiv_comp_extChartAt_symm] at this
  rw [ContinuousLinearMap.range_prod_eq (top_unique (htop.ge.trans (sup_le_sup_right hker _))),
    LinearMap.range_eq_top.2 hA, LinearMap.range_eq_top.2 hs, Submodule.prod_top]

/-! ### Transverse intersections -/

variable {g}

/-- Smooth slice charts at a point `z` of `W^u(a) ∩ W^s(b)` for `W^u(a)` and for `W^s(b)`, when
`f` is smooth and `a`, `b` are nondegenerate critical points. -/
private theorem exists_isSliceChart_unstableSet_and_stableSet (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    ∃ (L₁ L₂ : Submodule ℝ E) (q₁ q₂ : OpenPartialHomeomorph M E), z ∈ q₁.source ∧
      z ∈ q₂.source ∧ q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q₁ (L₁ : Set E) ((negGradientFlow g hf).unstableSet a) ∧
      IsSliceChart q₂ (L₂ : Set E) ((negGradientFlow g hf).stableSet b) := by
  obtain ⟨L₁, -, hS₁⟩ := exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow g hf ha
  obtain ⟨L₂, -, hS₂⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf hb
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) f := hfs.of_le (by simp)
  obtain ⟨q₁, hz₁, hq₁, h₁⟩ := hS₁ ⊤ hf' z hz.1
  obtain ⟨q₂, hz₂, hq₂, h₂⟩ := hS₂ ⊤ hf' z hz.2
  exact ⟨L₁, L₂, q₁, q₂, hz₁, hz₂, hq₁, hq₂, h₁, h₂⟩

namespace IsMorseSmaleGradient

/-- **Transverse unstable and stable sets meet in an embedded submanifold.** Let the negative
gradient of `f` for `g` be Morse–Smale, and `a`, `b` nondegenerate critical points of `f`. Near a
point `z` of `W^u(a) ∩ W^s(b)`, a chart of the maximal smooth atlas flattens `W^u(a) ∩ W^s(b)`
onto the intersection of the tangent spaces of `W^u(a)` and `W^s(b)` at `z`. -/
theorem exists_isSliceChart_unstableSet_inter_stableSet
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    ∃ q : OpenPartialHomeomorph M E, z ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) z) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) z) :
          Submodule ℝ E) : Set E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) := by
  obtain ⟨L₁, L₂, q₁, q₂, hz₁, hz₂, hq₁, hq₂, h₁, h₂⟩ :=
    exists_isSliceChart_unstableSet_and_stableSet hf h.contMDiff ha hb hz
  exact exists_isSliceChart_inter_of_span_mtangentConeAt_sup_eq_top (by simp) hq₁ hq₂ h₁ h₂ hz₁
    hz₂ (h.span_mtangentConeAt_sup_eq_top hf (mem_criticalPoints_iff_mfderiv_eq_zero.1
      ha.mem_criticalPoints) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hb.mem_criticalPoints) hz)
    (.of_finiteDimensional _) (.of_finiteDimensional _)
    (.of_finiteDimensional _)


/-- **The tangent space of a transverse intersection.** Let the negative gradient of `f` for `g`
be Morse–Smale, and `a`, `b` nondegenerate critical points of `f`. At a point `z` of
`W^u(a) ∩ W^s(b)`, the tangent space of `W^u(a) ∩ W^s(b)` is the intersection of the tangent
spaces of `W^u(a)` and `W^s(b)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) z) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) z) := by
  obtain ⟨L₁, L₂, q₁, q₂, hz₁, hz₂, hq₁, hq₂, h₁, h₂⟩ :=
    exists_isSliceChart_unstableSet_and_stableSet hf h.contMDiff ha hb hz
  exact span_mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top (by simp) hq₁ hq₂ h₁ h₂ hz₁
    hz₂ (h.span_mtangentConeAt_sup_eq_top hf (mem_criticalPoints_iff_mfderiv_eq_zero.1
      ha.mem_criticalPoints) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hb.mem_criticalPoints) hz)
    (.of_finiteDimensional _) (.of_finiteDimensional _)
    (.of_finiteDimensional _)

/-- **A transverse intersection has dimension the index difference.** Let the negative gradient
of `f` for `g` be Morse–Smale, and `a`, `b` nondegenerate critical points of `f`. At a point `z` of
`W^u(a) ∩ W^s(b)`, the tangent space of `W^u(a) ∩ W^s(b)` has dimension `ind a - ind b`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z)) +
      manifoldMorseIndex 𝓘(ℝ, E) f b = manifoldMorseIndex 𝓘(ℝ, E) f a := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) z))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) z))
  rw [h.span_mtangentConeAt_sup_eq_top hf (mem_criticalPoints_iff_mfderiv_eq_zero.1
      ha.mem_criticalPoints) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hb.mem_criticalPoints) hz,
    finrank_top, finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf ha hz.1,
    ← h.span_mtangentConeAt_unstableSet_inter_stableSet hf ha hb hz] at hdim
  have hs := finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hb hz.2
  have hle : manifoldMorseIndex 𝓘(ℝ, E) f b ≤ finrank ℝ E := manifoldMorseIndex_le_finrank
  omega

/-- **The Morse index drops strictly along a connecting trajectory.** Let the negative gradient of
`f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. If some trajectory of
`-∇f` runs from `a` to `b`, then `ind b < ind a`: the tangent space of `W^u(a) ∩ W^s(b)` contains
the velocity `-∇f z`, which is nonzero. -/
theorem manifoldMorseIndex_lt
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    manifoldMorseIndex 𝓘(ℝ, E) f b < manifoldMorseIndex 𝓘(ℝ, E) f a := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hdim :=
    h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf ha hb hz
  have hmem := neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz
  have h0 : -mgradient 𝓘(ℝ, E) f z ≠ 0 :=
    neg_ne_zero.2 (mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz)
  have hpos : 0 < finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z)) :=
    Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨_, hmem, h0⟩)
  omega

/-- **No trajectory runs up in index.** Let the negative gradient of `f` for `g` be Morse–Smale,
and `a ≠ b` nondegenerate critical points of `f` with `ind a ≤ ind b`. Then no trajectory of
`-∇f` runs from `a` to `b`. -/
theorem unstableSet_inter_stableSet_eq_empty
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f b) :
    (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hz ↦ (h.manifoldMorseIndex_lt hf ha hb hab hz).not_ge hind

/-! ### Level slices -/

/-- **The level slice of a transverse intersection is an embedded submanifold.** Let the negative
gradient of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. Near a
point `z` of `W^u(a) ∩ W^s(b)` with `f z = c`, a chart of the maximal smooth atlas flattens the
level slice `W^u(a) ∩ W^s(b) ∩ f ⁻¹' {c}` onto the intersection of the tangent spaces of `W^u(a)`
and `W^s(b)` at `z` with the kernel of `df_z`. That subspace has dimension `ind a - ind b - 1`
(`SymplecticGeometry.IsMorseSmaleGradient.finrank_inf_ker_add_manifoldMorseIndex_add_one`). -/
theorem exists_isSliceChart_unstableSet_inter_stableSet_level
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    {c : ℝ} (hzc : f z = c) :
    ∃ q : OpenPartialHomeomorph M E, z ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) z) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) z) ⊓
        (mvfderiv 𝓘(ℝ, E) f z).ker : Submodule ℝ E) : Set E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) := by
  obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf ha hb hz
  rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf ha hb hz]
  -- Stated for submodules of `E`, so that it applies to the kernel of `df_z`, a submodule of
  -- `TangentSpace 𝓘(ℝ, E) z`, on which instance search sees neither the norm nor the finite
  -- dimension of `E`.
  have hcc (V : Submodule ℝ E) : V.ClosedComplemented := .of_finiteDimensional V
  exact exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hq hs
    hzq isOpen_univ (mem_univ z) h.contMDiff.contMDiffOn hzc
    (range_mvfderiv_eq_top_of_mfderiv_ne_zero
      (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz))
    (span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow g hf hab hz)
    (hcc _) (hcc _) (hcc _)

/-- **The level slice has dimension the index difference minus one.** Let the negative gradient
of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. At a point `z` of
`W^u(a) ∩ W^s(b)`, the intersection of the tangent spaces of `W^u(a)` and `W^s(b)` with the kernel
of `df_z`, the slice of the chart of
`SymplecticGeometry.IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level`,
has dimension `ind a - ind b - 1`. -/
theorem finrank_inf_ker_add_manifoldMorseIndex_add_one
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    finrank ℝ ↥(Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) z) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) z) ⊓
        (mvfderiv 𝓘(ℝ, E) f z).ker) + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f a := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf ha hb hz]
  -- Cutting by the hyperplane `ker df_z`, which misses the velocity `-∇f z`, drops one dimension.
  have hcut : finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z) ⊓
        (mvfderiv 𝓘(ℝ, E) f z).ker) + 1 = finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z)) :=
    Flow.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant
    (isMIntegralCurve_negGradientFlow g hf) (Flow.isInvariant_unstableSet_inter_stableSet _ a b) hz
    (mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hab hz).ne
  have hW :=
    h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf ha hb hz
  omega

/-- **Slice charts of a level slice of the right dimension.** Let the negative gradient of `f` for
`g` be Morse–Smale, and `a`, `b` nondegenerate critical points of `f` with
`ind a = k + 1 + ind b`. Around each point `z` of the level slice `W^u(a) ∩ W^s(b) ∩ f ⁻¹' {c}`, a
chart of the maximal smooth atlas flattens the slice onto a subspace `L` of `E` of dimension
`k`. -/
theorem exists_isSliceChart_unstableSet_inter_stableSet_level_finrank
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) {k : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f a = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f b) {c : ℝ}
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c}) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, z ∈ q.source ∧ ∃ L : Submodule ℝ E,
      IsSliceChart q (L : Set E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩ f ⁻¹' {c}) ∧
      finrank ℝ L = k := by
  have hab : a ≠ b := by
    rintro rfl
    omega
  obtain ⟨q, hzq, hq, hs⟩ :=
    h.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb hab hz.1 hz.2
  have hdim := h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz.1
  exact ⟨q, hq, hzq, _, hs, by omega⟩

/-- **The tangent space of a level slice has dimension the index difference minus one.** Let the
negative gradient of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of
`f`. At a point `z` of the level slice `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`, the span of its tangent cone
has dimension `ind a - ind b - 1`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : ℝ}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c}) :
    finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z)) + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f a := by
  obtain ⟨q, hzq, hq, hsl⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb
    hab hz.1 hz.2
  rw [hsl.finrank_span_mtangentConeAt (by simp) hq (Submodule.isClosed_of_finiteDimensional _) hzq
    hz]
  exact h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz.1

/-- **Level slices between two critical points have the same dimension.** Let the negative
gradient of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. The
tangent spaces of the level slices `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}` at `z` and
`Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c'}` at `z'` have the same dimension. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : ℝ} {z' : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c})
    (hz' : z' ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c'}) :
    finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z)) =
      finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c'}) z')) := by
  have h₁ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    hf ha hb hab hz
  have h₂ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    hf ha hb hab hz'
  omega

/-- **The tangent space of a level slice.** Let the negative gradient of `f` for `g` be
Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. At a point `z` of the level slice
`Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`, its tangent space is the tangent space of `Wᵘ(a) ∩ Wˢ(b)` at `z` cut
by the kernel of `df_z`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_level
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : ℝ}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c}) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) z) ⊓
        (mvfderiv 𝓘(ℝ, E) f z).ker := by
  obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf ha hb hz.1
  rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf ha hb hz.1] at hs
  -- Stated for submodules of `E`, as in `exists_isSliceChart_unstableSet_inter_stableSet_level`.
  have hcc (V : Submodule ℝ E) : V.ClosedComplemented := .of_finiteDimensional V
  exact span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hq hs
    hzq isOpen_univ (mem_univ z) h.contMDiff.contMDiffOn hz.2
    (range_mvfderiv_eq_top_of_mfderiv_ne_zero
      (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz.1))
    (span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow g hf hab hz.1)
    (hcc _) (hcc _) (hcc _)

/-- **Linear coordinates on a level slice.** Let the negative gradient of `f` for `g` be
Morse–Smale, let `a ≠ b` be nondegenerate critical points of `f`, let `z` lie in the level
slice `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`, and let `d + ind b + 1 = ind a`. Then some continuous linear
map `φ : E →L[ℝ] ℝ^d` has kernel meeting the tangent space of the level slice at `z` (the span of
`TauCeti.mtangentConeAt`) only in `0`. As `φ` is its own derivative at every point, it is a
map to which `exists_openPartialHomeomorph_comp_extChartAt_level` applies. -/
theorem exists_continuousLinearMap_ker_inf_span_mtangentConeAt_level_eq_bot
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : ℝ}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c})
    {d : ℕ} (hd : d + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 = manifoldMorseIndex 𝓘(ℝ, E) f a) :
    ∃ φ : E →L[ℝ] EuclideanSpace ℝ (Fin d), φ.ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z) = ⊥ := by
  have hdim :=
    h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf ha hb
      hab hz
  exact Submodule.exists_continuousLinearMap_ker_inf_eq_bot (E := E) _
    (by rw [finrank_euclideanSpace_fin]; omega)

/-- **A coordinate map on a stratum of a level is a local homeomorphism of it.** Let the negative
gradient of `f` for `g` be Morse–Smale, let `a ≠ b` be nondegenerate critical points and let `z`
lie in the stratum `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`. Let `φ : E → ℝ^d` be `C¹` at the point
`extChartAt 𝓘(ℝ, E) z z`, with derivative there injective on the tangent space of the stratum at
`z` (the span of `TauCeti.mtangentConeAt`), and `d + ind b + 1 = ind a`, the dimension of that
space. Then `φ` read in the extended chart at `z` is, near `z`, a local homeomorphism of the
stratum: an `OpenPartialHomeomorph` of the stratum into `ℝ^d`, defined at `z`, whose source lies
in the source of the extended chart and which agrees there with `φ ∘ extChartAt 𝓘(ℝ, E) z`. -/
theorem exists_openPartialHomeomorph_comp_extChartAt_level
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : ℝ}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c})
    {d : ℕ} {φ : E → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 1 φ (extChartAt 𝓘(ℝ, E) z z))
    (hker : (fderiv ℝ φ (extChartAt 𝓘(ℝ, E) z z)).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z) = ⊥)
    (hd : d + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 = manifoldMorseIndex 𝓘(ℝ, E) f a) :
    ∃ e : OpenPartialHomeomorph ((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ f ⁻¹' {c} : Set M) (EuclideanSpace ℝ (Fin d)),
      ⟨z, hz⟩ ∈ e.source ∧ ∀ w ∈ e.source, (w : M) ∈ (extChartAt 𝓘(ℝ, E) z).source ∧
        e w = φ (extChartAt 𝓘(ℝ, E) z w) := by
  obtain ⟨q, hzq, hq, hsl⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb
    hab hz.1 hz.2
  have hdim :=
    h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf ha hb
      hab hz
  exact hsl.exists_openPartialHomeomorph_comp_extChartAt (by simp) hq hzq hz
    (hφ.hasStrictFDerivAt_fderiv one_ne_zero)
    (LinearMap.injOn_of_disjoint_ker subset_rfl (disjoint_iff.2 (by rw [inf_comm]; exact hker)))
    (by rw [finrank_euclideanSpace_fin]; omega)

/-- **The level slice of a transverse intersection is a smooth submanifold.** Let the negative
gradient of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f`. If the
level slice `W^u(a) ∩ W^s(b) ∩ {f = c}` is nonempty, it carries the structure of a smooth manifold
modelled on a subspace `L` of `E` of dimension `ind a - ind b - 1`, for which its inclusion into
`M` is a smooth embedding. -/
theorem exists_isSmoothEmbedding_unstableSet_inter_stableSet_level
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b) {c : ℝ}
    (hne : ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c}).Nonempty) :
    ∃ L : Submodule ℝ E,
      finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 = manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∃ C : ChartedSpace L ↥((negGradientFlow g hf).unstableSet a ∩
          (negGradientFlow g hf).stableSet b ∩ {x | f x = c}),
        letI := C
        IsManifold 𝓘(ℝ, L) ∞ ↥((negGradientFlow g hf).unstableSet a ∩
          (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E) ∞
          (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
            (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M) := by
  obtain ⟨z₀, hz₀, -⟩ := hne
  -- Every slice has dimension `ind a - ind b - 1`; model the level slice on the one at `z₀`.
  refine ⟨_, h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz₀,
    exists_isSmoothEmbedding_of_finrankSubspaceCharts fun z hz ↦ ?_⟩
  obtain ⟨q, hzq, hq, hs⟩ :=
    h.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb hab hz.1 hz.2
  have hdim := h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz.1
  have hdim₀ := h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz₀
  exact ⟨q, _, hzq, fun y hy ↦ contMDiffAt_of_mem_maximalAtlas hq hy,
    fun y hy ↦ contMDiffAt_symm_of_mem_maximalAtlas hq hy, isSliceChart_iff.1 hs, by omega⟩

/-- **Index-one level slices are discrete.** Let the negative gradient of `f` for `g` be
Morse–Smale, and `a`, `b` nondegenerate critical points of `f` with `ind a = ind b + 1`. Then each
level slice `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}` is discrete: it is a submanifold of dimension zero. -/
theorem isDiscrete_unstableSet_inter_stableSet_level (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = manifoldMorseIndex 𝓘(ℝ, E) f b + 1) (c : ℝ) :
    IsDiscrete ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c}) := by
  have hab : a ≠ b := by rintro rfl; omega
  refine isDiscrete_of_forall_exists_isSliceChart_zero (F := E) fun y hy ↦ ?_
  obtain ⟨φ, hyφ, -, hφ⟩ :=
    h.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb hab hy.1 hy.2
  -- The slice is zero-dimensional, so the chart at `y` flattens it onto the point `0`.
  have key (L : Submodule ℝ E)
      (hL : Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) f a)
      (hs : IsSliceChart φ (L : Set E) ((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ f ⁻¹' {c})) :
      IsSliceChart φ {0} ((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ f ⁻¹' {c}) := by
    have hL0 : L = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rwa [hL0, Submodule.bot_coe] at hs
  exact ⟨φ, hyφ, key _ (h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hy.1) hφ⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
