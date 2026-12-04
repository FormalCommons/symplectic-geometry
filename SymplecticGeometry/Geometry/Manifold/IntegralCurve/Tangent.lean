/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorField.Immersion
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Superlevel

/-!
# Forward integral curves of a field tangent to an immersion

Let `ι : M → N` be a map which at the points of an open set `U ⊆ M` is `C²` with split-injective
differential, and `V` a vector field on `N` tangent to `ι` along `U`: `V (ι y)` lies in the range
of `dι_y`. Then `V` pulls back to a unique field `W` on `U` with `dι (W y) = V (ι y)`, and `W`
is `C¹` at `y` when `V` is `C¹` at `ι y`, by Tau Ceti's `ContMDiffAt.vectorField_of_mfderiv`.
Along `W`, the derivative of `g ∘ ι` is that of `g` along `V`.

So the convergence statement for compact relative superlevel sets
(`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le`) applies to `W`
and `g ∘ ι`, and its curves, carried to `N` by `ι` (Tau Ceti's
`IsMIntegralCurveOn.map_of_mfderiv_eq`), are integral curves of `V`. This gives
`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv`: if the set
`K = U ∩ {c ≤ g ∘ ι}` is compact, `g` increases strictly along `V` off its zeros at the points of
`ι '' U`, and `p` is the only point of `K` where `V ∘ ι` vanishes, then through each point of
`ι '' K` there is an integral curve of `V` on `[0, ∞)` which stays in `ι '' K` and tends to
`ι p`. The main example is a closed ball of a finite-dimensional space, embedded in a manifold.

## Main results

* `SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv`: forward
  integral curves of a field tangent to the image of a compact relative superlevel set by an
  immersion stay in that image and converge to the image of its only zero.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 9, on gradient-like vector fields and Lyapunov functions.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 8 (restriction of tangent vector fields).
-/

public section

open Filter Set
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {E' G N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G]
  {J : ModelWithCorners ℝ E' G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- **Forward integral curves of a field tangent to an immersed superlevel set converge.** Let
`ι : M → N` be `C²` with split-injective differential at the points of an open set `U`, and `V` a
vector field on `N`, `C¹` at the points `ι y` for `y ∈ U`, where `V (ι y)` lies in the range of
`dι_y`. Let `g` be differentiable at these points, with `dg(V) > 0` where `V` does not vanish.
If `K = U ∩ {y | c ≤ g (ι y)}` is compact and `p` is the only point of `K` at which `V ∘ ι`
vanishes, then through each point `ι x`, `x ∈ K`, there is an integral curve of `V` on `[0, ∞)`
which stays in `ι '' K` and tends to `ι p`. -/
theorem exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv {ι : M → N} {U K : Set M}
    {V : (y : N) → TangentSpace J y} {g : N → ℝ} {c : ℝ} {p x : M} (hU : IsOpen U)
    (hι : ∀ y ∈ U, ContMDiffAt I J 2 ι y) (hιd : ∀ y ∈ U, (mfderiv I J ι y).HasLeftInverse)
    (hV : ∀ y ∈ U, CMDiffAt 1 (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) (ι y))
    (htan : ∀ y ∈ U, V (ι y) ∈ LinearMap.range (mfderiv I J ι y).toLinearMap)
    (hK : IsCompact K) (hKU : K = U ∩ {y | c ≤ g (ι y)})
    (hg : ∀ y ∈ U, MDifferentiableAt J 𝓘(ℝ) g (ι y))
    (hgV : ∀ y ∈ U, V (ι y) ≠ 0 → 0 < mvfderiv J g (ι y) (V (ι y)))
    (hp : ∀ y ∈ K, V (ι y) = 0 → y = p) (hx : x ∈ K) :
    ∃ γ : ℝ → N, γ 0 = ι x ∧ IsMIntegralCurveOn γ V (Ici 0) ∧ MapsTo γ (Ici 0) (ι '' K) ∧
      Tendsto γ atTop (𝓝 (ι p)) := by
  classical
  -- The pulled-back field: a preimage of `V (ι y)` under `dι_y` where there is one.
  let W : (y : M) → TangentSpace I y := fun y ↦
    if h : V (ι y) ∈ LinearMap.range (mfderiv I J ι y).toLinearMap then h.choose else 0
  have hWV (y : M) (hy : y ∈ U) : mfderiv I J ι y (W y) = V (ι y) := by
    simp only [W, dite_eq_left (htan y hy)]
    exact (htan y hy).choose_spec
  have hιm (y : M) (hy : y ∈ U) : MDifferentiableAt I J ι y :=
    (hι y hy).mdifferentiableAt two_ne_zero
  have hW (y : M) (hy : y ∈ U) : CMDiffAt 1 (fun z ↦ (⟨z, W z⟩ : TangentBundle I M)) y := by
    refine (hι y hy).vectorField_of_mfderiv (by norm_num) (hιd y hy) ?_
    have hpush : (fun z ↦ (⟨ι z, mfderiv I J ι z (W z)⟩ : TangentBundle J N)) =ᶠ[𝓝 y]
        (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) ∘ ι := by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp only [Function.comp_apply, hWV z hz]
    exact ((hV y hy).comp y ((hι y hy).of_le one_le_two)).congr_of_eventuallyEq hpush
  have hgW (y : M) (hy : y ∈ U) :
      mvfderiv I (g ∘ ι) y (W y) = mvfderiv J g (ι y) (V (ι y)) := by
    rw [mvfderiv_comp_apply y (hg y hy) (hιm y hy), hWV y hy]
  have hW0 (y : M) (hy : y ∈ U) (h : W y ≠ 0) : V (ι y) ≠ 0 := by
    rw [← hWV y hy, ← map_zero (mfderiv I J ι y)]
    exact fun h' ↦ h ((hιd y hy).injective h')
  have hKsub : K ⊆ U := hKU ▸ inter_subset_left
  obtain ⟨γ, hγ0, hγ, hmaps, hlim⟩ := exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le
    (v := W) (g := g ∘ ι) hW hU hK hKU (fun y hy ↦ (hg y hy).comp y (hιm y hy))
    (fun y hy h ↦ hgW y hy ▸ hgV y hy (hW0 y hy h))
    (fun y hy h ↦ hp y hy (by simpa [h] using (hWV y (hKsub hy)).symm)) hx
  have hpK : p ∈ K := hK.isClosed.mem_of_tendsto hlim
    (eventually_atTop.2 ⟨0, fun t ht ↦ hmaps (mem_Ici.2 ht)⟩)
  refine ⟨ι ∘ γ, by simp [hγ0], hγ.map_of_mfderiv_eq
    (fun t ht ↦ hιm _ (hKsub (hmaps ht))) (fun t ht ↦ hWV _ (hKsub (hmaps ht))),
    (mapsTo_image ι K).comp hmaps, ?_⟩
  exact ((hιm p (hKsub hpK)).continuousAt.tendsto).comp hlim

end SymplecticGeometry

end
