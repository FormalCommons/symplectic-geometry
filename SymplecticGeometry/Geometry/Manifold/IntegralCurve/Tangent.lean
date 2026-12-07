/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Superlevel
import SymplecticGeometry.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Integral curves of a field tangent to an immersion

Let `ι : M → N` be a map which at the points of an open set `U ⊆ M` is `C²` with split-injective
differential, and `V` a vector field on `N` tangent to `ι` along `U`: `V (ι y)` lies in the range
of `dι_y`. If `V` is `C¹` at the points of `ι '' U`, it pulls back to a field `W` on `U`, `C¹`
at each point of `U`, with `dι (W y) = V (ι y)`: this is `IsOpen.exists_vectorField_mfderiv_eq`,
which glues the local lifts of Tau Ceti's `ContMDiffAt.exists_vectorField_mfderiv_eventuallyEq`.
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

Backwards in time, the same pulled-back field gives
`SymplecticGeometry.mapsTo_image_of_isMIntegralCurveOn_Icc_of_mem_range_mfderiv`: an integral
curve of `V` on `[a, 0]` that starts on `ι '' U`, such that every point of `U` which `ι` sends
onto the curve lies in a compact set `K ⊆ U`, stays in `ι '' K`. Its proof follows the
maximal integral curve of the pulled-back field on the open submanifold `U`, identifies its
image with the given curve by uniqueness (Tau Ceti's
`IsMIntegralCurveOn.eqOn_of_isPreconnected`), and keeps it alive up to time `a` by the escape
criterion `mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc`.

## Main results

* `SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv`: forward
  integral curves of a field tangent to the image of a compact relative superlevel set by an
  immersion stay in that image and converge to the image of its only zero.
* `SymplecticGeometry.mapsTo_image_of_isMIntegralCurveOn_Icc_of_mem_range_mfderiv`: backward
  integral curves of a field tangent to an immersion stay on the image of a compact set that
  contains every point of `U` which `ι` sends onto the curve.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 9, on gradient-like vector fields and Lyapunov functions.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 8 (restriction of tangent vector fields).
-/

public section

open Filter Set TopologicalSpace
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
  -- The pulled-back field: a `C¹` field on `U` that `dι` carries to `V ∘ ι`.
  obtain ⟨W, hW, hWV⟩ := hU.exists_vectorField_mfderiv_eq hι (by norm_num) hιd hV htan
  have hιm (y : M) (hy : y ∈ U) : MDifferentiableAt I J ι y :=
    (hι y hy).mdifferentiableAt two_ne_zero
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

/-- **Backward integral curves of a field tangent to an immersion stay on a compact part of
it.** Let `ι : M → N`, `U` and `V` be as in
`exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv`, with `N` Hausdorff, and let `K ⊆ U`
be compact. Let `γ` be an integral curve of `V` on `[a, 0]`, `a ≤ 0`, with `γ 0 = ι x` for some
`x ∈ U`. If every `y ∈ U` that `ι` sends to a point `γ τ`, `τ ∈ [a, 0]`, lies in `K`, then `γ`
maps `[a, 0]` into `ι '' K`. -/
theorem mapsTo_image_of_isMIntegralCurveOn_Icc_of_mem_range_mfderiv [T2Space N] {ι : M → N}
    {U K : Set M} {V : (y : N) → TangentSpace J y} (hU : IsOpen U)
    (hι : ∀ y ∈ U, ContMDiffAt I J 2 ι y) (hιd : ∀ y ∈ U, (mfderiv I J ι y).HasLeftInverse)
    (hV : ∀ y ∈ U, CMDiffAt 1 (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) (ι y))
    (htan : ∀ y ∈ U, V (ι y) ∈ LinearMap.range (mfderiv I J ι y).toLinearMap)
    (hK : IsCompact K) (hKU : K ⊆ U) {γ : ℝ → N} {a : ℝ} (ha : a ≤ 0)
    (hγ : IsMIntegralCurveOn γ V (Icc a 0)) {x : M} (hx : x ∈ U) (hγ0 : γ 0 = ι x)
    (hγK : ∀ y ∈ U, ∀ τ ∈ Icc a 0, ι y = γ τ → y ∈ K) :
    MapsTo γ (Icc a 0) (ι '' K) := by
  -- The pulled-back field, restricted to the open submanifold `U`.
  obtain ⟨W, hW, hWV⟩ := hU.exists_vectorField_mfderiv_eq hι (by norm_num) hιd hV htan
  obtain ⟨B, rfl⟩ : ∃ B : Opens M, (B : Set M) = U := ⟨⟨U, hU⟩, rfl⟩
  have hWB : CMDiff 1 (fun y : B ↦ (⟨y, W y⟩ : TangentBundle I B)) := fun y ↦ by
    simpa using TauCeti.Manifold.contMDiffAt_restrictOpen_vectorField (hW y y.property)
  -- Its maximal integral curve through `x`, carried to `N`, is an integral curve of `V`.
  set δ := maximalIntegralCurve (I := I) (fun y : B ↦ W y) ⟨x, hx⟩
  set D := maximalIntegralCurveInterval (I := I) (fun y : B ↦ W y) ⟨x, hx⟩
  have hδ := isMIntegralCurveOn_maximalIntegralCurve (x := (⟨x, hx⟩ : B)) hWB
  have hιm (y : B) : MDifferentiableAt I J ι y := (hι y y.property).mdifferentiableAt two_ne_zero
  have hιδ : IsMIntegralCurveOn (ι ∘ Subtype.val ∘ δ) V D :=
    (hδ.map_of_mfderiv_eq (fun _ _ ↦ (contMDiff_subtypeVal (n := 1)).mdifferentiableAt
      one_ne_zero) (fun _ _ ↦ TauCeti.Manifold.mfderiv_subtype_val_apply _ _)).map_of_mfderiv_eq
      (fun τ _ ↦ hιm (δ τ)) (fun τ _ ↦ hWV _ (δ τ).property)
  have h0 : (0 : ℝ) ∈ D := zero_mem_maximalIntegralCurveInterval hWB.contMDiffAt
  -- By uniqueness, it agrees with `γ` where both are defined.
  have heq : EqOn (ι ∘ Subtype.val ∘ δ) γ (D ∩ Icc a 0) :=
    (hιδ.mono inter_subset_left).eqOn_of_isPreconnected (hγ.mono inter_subset_right)
      (ordConnected_maximalIntegralCurveInterval.inter ordConnected_Icc).isPreconnected
      ⟨h0, ha, le_rfl⟩ (fun τ _ ↦ hV _ (δ τ).property)
      (by rw [Function.comp_apply, Function.comp_apply,
        show δ 0 = ⟨x, hx⟩ from maximalIntegralCurve_zero, hγ0])
  have hmem (τ : ℝ) (hτ : τ ∈ D ∩ Icc a 0) : ((δ τ : B) : M) ∈ K :=
    hγK _ (δ τ).property τ hτ.2 (heq hτ)
  -- So `δ` stays in the compact set `K` on `[a, 0]`, and is defined at `a`.
  have hKB : IsCompact (Subtype.val ⁻¹' K : Set B) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)
  have haD : a ∈ D := mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hWB hKB ha
    fun τ hτ ↦ hmem τ ⟨hτ.1, hτ.2.1.le, hτ.2.2⟩
  intro τ hτ
  have hτD : τ ∈ D := ordConnected_maximalIntegralCurveInterval.out haD h0 hτ
  exact ⟨δ τ, hmem τ ⟨hτD, hτ⟩, heq ⟨hτD, hτ⟩⟩

end SymplecticGeometry

end
