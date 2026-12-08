/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
import SymplecticGeometry.Geometry.Manifold.Morse.CutoffFamily
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Morse.Lemma
import SymplecticGeometry.Geometry.Manifold.Morse.ChartEstimates
import SymplecticGeometry.Geometry.Manifold.Morse.PrimitiveEstimate

/-!
# Changing the function near a critical point, with the field fixed

Let `X` be gradient-like for a smooth `f : M → ℝ`, let `p` be a critical point of `f`, and let
`f'` be smooth on an open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'` near `p`.
If `p` is a nondegenerate critical point of `f`, or the centre of a birth–death chart of `f`,
then for every `ε > 0` there are a compact `K ⊆ U` with `p` in its interior and a smooth family
`F t`, `t ∈ [0, 1]`, of functions on `M` such that

* `F 0 = f`, and every `F t` equals `f` outside `K`;
* `F t` equals `(1 - t) f + t f'` near `p`, so `F 1` equals `f'` near `p`;
* `X` is gradient-like for every `F t`;
* every `F t` maps `K` into `(f p - ε, f p + ε)`;
* `p` is the only critical point of any `F t` in `K`.

The family is that of
`SymplecticGeometry.IsGradientLike.exists_family_eventuallyEq_one_sub_smul_add_smul`
(`Morse/CutoffFamily.lean`), in a chart where the estimates of `Morse/ChartEstimates.lean` or
`Morse/PrimitiveEstimate.lean` hold, with a radius small enough that `K = e.symm '' closedBall 0 r`
meets no critical point of `f` but `p` and that `|f - f p|` and the bound `A ‖z‖ ‖Df̃(z)‖` on
`|F t - f|` are small there. Since `X` is gradient-like both for `f` and for `F t`, its zeros are
the critical points of each, so `F t` has no critical point in `K` other than `p`.

This is Proposition 9.23 (a) of [CieliebakEliashberg2012], for the function alone.

## Main results

* `SymplecticGeometry.IsGradientLike.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul`:
  the family in a chart where the chart estimates hold, near an isolated critical point.
* `TauCeti.MorseBottChart.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul`: in a
  Morse–Bott chart at an isolated critical point.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.
  exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul`: at a nondegenerate critical point.
* `SymplecticGeometry.BirthDeathChart.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul`:
  at the centre of a birth–death chart.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23
-/

public section

open Set Metric Filter Function
open scoped ContDiff Manifold Topology
open TauCeti TauCeti.Manifold SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace SymplecticGeometry

/-- **Changing the function near an isolated critical point, in a chart.** On a σ-compact
Hausdorff manifold, let `X` be gradient-like for a smooth `f`, and let `p` be a point near which
`f` has no critical point but `p`. Let `e` be a chart of the maximal atlas with `e p = 0`, and
`f'` smooth on the source of `e`. Write `f̃ = f ∘ e.symm` and
`X̃ z = de_{e.symm z} (X (e.symm z))`. Suppose that the ball `B(0, r₀)` lies in the target of `e`
and that, for some `c > 0` and `A` and every `z` in it,
* `c (‖X̃ z‖² + ‖Df̃(z)‖²) ≤ Df̃(z) (X̃ z)`, and the same for `f' ∘ e.symm`,
* `|f' (e.symm z) - f (e.symm z)| ≤ A ‖z‖ ‖Df̃(z)‖`.

Then for every `ε > 0` there are a compact `K` in the source of `e`, with `p` in its interior,
and a family `F : [0, 1] → M → ℝ`, smooth on `[0, 1] × M`, with `F 0 = f`, `F t = f` outside
`K`, `F t = (1 - t) f + t f'` near `p`, `F 1 = f'` near `p`, `X` gradient-like for every `F t`,
`F t '' K ⊆ (f p - ε, f p + ε)`, and no critical point of any `F t` in `K` other than `p`. -/
theorem IsGradientLike.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul [T2Space M]
    [SigmaCompactSpace M] {f f' : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : IsGradientLike f X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {p : M}
    (hcrit : ∀ᶠ y in 𝓝 p, y ∈ criticalPoints 𝓘(ℝ, E) f → y = p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' e.source) (hp : p ∈ e.source)
    (hep : e p = 0) {r₀ c A : ℝ} (hr₀0 : 0 < r₀) (hr₀ : ball (0 : E) r₀ ⊆ e.target) (hc : 0 < c)
    (h₁ : ∀ z ∈ ball (0 : E) r₀,
      c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))))
    (h₂ : ∀ z ∈ ball (0 : E) r₀,
      c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f' ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f' ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))))
    (h₃ : ∀ z ∈ ball (0 : E) r₀,
      |f' (e.symm z) - f (e.symm z)| ≤ A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ e.source ∧ p ∈ interior K ∧
      ∃ F : unitInterval → M → ℝ,
        ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : unitInterval × M ↦ F q.1 q.2) ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧
        (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
        F 1 =ᶠ[𝓝 p] f' ∧ (∀ t, IsGradientLike (F t) X) ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p := by
  have h0 : (0 : E) ∈ e.target := hep ▸ e.map_source hp
  have hsp : e.symm 0 = p := by rw [← hep, e.left_inv hp]
  -- The function `z ↦ |f̃ z - f p| + A ‖z‖ ‖Df̃(z)‖` is continuous at `0`, where it vanishes.
  have hft : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
    simpa using hf.contMDiffOn.contDiffOn_comp_symm_of_mem_maximalAtlas (S := univ) he
  have hcont : ContinuousAt
      (fun z ↦ |f (e.symm z) - f p| + A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖) 0 := by
    have h1 : ContinuousAt (f ∘ e.symm) 0 :=
      (hft.continuousOn.continuousAt (e.open_target.mem_nhds h0))
    have h2 : ContinuousAt (fderiv ℝ (f ∘ e.symm)) 0 :=
      ((hft.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
        (e.open_target.mem_nhds h0))
    exact ((h1.sub continuousAt_const).abs).add
      ((continuousAt_const.mul continuous_norm.continuousAt).mul h2.norm)
  have hsmall : ∀ᶠ z in 𝓝 (0 : E),
      |f (e.symm z) - f p| + A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖ < ε := by
    refine hcont.eventually (gt_mem_nhds ?_)
    simpa [hsp] using hε
  have hcrit' : ∀ᶠ z in 𝓝 (0 : E), e.symm z ∈ criticalPoints 𝓘(ℝ, E) f → e.symm z = p :=
    (e.continuousAt_symm h0).eventually (by rwa [hsp])
  have hb : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball (0 : E) r₀ := ball_mem_nhds (0 : E) hr₀0
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hb.and (hsmall.and hcrit'))
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : closedBall (0 : E) r ⊆ ball 0 δ := closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨F, hFc, hF0, hFK, hFp, hFX, hFe⟩ :=
    hX.exists_family_eventuallyEq_one_sub_smul_add_smul hf he hf' hp hep hr₀0 hr₀ hc h₁ h₂ h₃ hr
  set K := e.symm '' closedBall (0 : E) r
  have hKt : closedBall (0 : E) r ⊆ e.target := fun z hz ↦ hr₀ (hδ' z (hrδ hz)).1
  refine ⟨K, (isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hKt),
    image_subset_iff.2 fun z hz ↦ e.map_target (hKt hz), ?_, F, hFc, hF0, hFK, hFp, ?_, hFX,
    ?_, ?_⟩
  · -- `K` is a neighbourhood of `p`.
    rw [mem_interior_iff_mem_nhds, ← hsp]
    exact e.symm.image_mem_nhds h0 (closedBall_mem_nhds 0 hr)
  · filter_upwards [hFp 1] with x hx
    simpa using hx
  · rintro t _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨hzr₀, hzε, -⟩ := hδ' z (hrδ hz)
    have h₄ := (hFe t z hzr₀).1
    rw [abs_le] at h₄
    have h₆ := le_abs_self (f (e.symm z) - f p)
    have h₇ := neg_abs_le (f (e.symm z) - f p)
    constructor <;> linarith
  · -- A critical point of `F t` is a zero of `X`, hence a critical point of `f`.
    rintro t _ ⟨z, hz, rfl⟩ hcz
    exact (hδ' z (hrδ hz)).2.2 (((hFX t).criticalPoints_eq hX).subset hcz)

end SymplecticGeometry

namespace TauCeti

namespace MorseBottChart

/-- **Changing the function near an isolated critical point, in a Morse–Bott chart.** On a
σ-compact Hausdorff manifold, let `X` be gradient-like for a smooth `f`, let `φ` be a Morse–Bott
chart of `f` at `p`, and suppose that `f` has no critical point near `p` but `p`. Let `f'` be
smooth on an open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'` near `p`. Then for
every `ε > 0` there are a compact `K ⊆ U`, with `p` in its interior, and a family
`F : [0, 1] → M → ℝ`, smooth on `[0, 1] × M`, with `F 0 = f`, `F t = f` outside `K`,
`F t = (1 - t) f + t f'` near `p`, `F 1 = f'` near `p`, `X` gradient-like for every `F t`,
`F t '' K ⊆ (f p - ε, f p + ε)`, and no critical point of any `F t` in `K` other than `p`. -/
theorem exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul [T2Space M]
    [SigmaCompactSpace M] {f f' : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M}
    (φ : MorseBottChart E f p) (hX : IsGradientLike f X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hcrit : ∀ᶠ y in 𝓝 p, y ∈ criticalPoints 𝓘(ℝ, E) f → y = p) {U : Set M} (hU : IsOpen U)
    (hpU : p ∈ U) (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' U) (hX' : IsGradientLikeAt f' X p)
    (hff' : f' p = f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ F : unitInterval → M → ℝ,
        ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : unitInterval × M ↦ F q.1 q.2) ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧
        (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
        F 1 =ᶠ[𝓝 p] f' ∧ (∀ t, IsGradientLike (F t) X) ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p := by
  set ψ := φ.restr hU hpU
  have hsU : ψ.toChart.source ⊆ U := by rw [restr_source]; exact inter_subset_right
  have hf'd : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f' y := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact (hf'.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨r₀, hr₀, c, hc, A, -, ht, -, -, h⟩ :=
    ψ.exists_abs_sub_comp_symm_le (hX.isGradientLikeAt p) hX' hf'd hff'
  obtain ⟨K, hK, hKs, hpK, hF⟩ :=
    hX.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hf hcrit ψ.mem_maximalAtlas
      (hf'.mono hsU) ψ.mem_source ψ.apply_self hr₀ ht hc (fun z hz ↦ (h z hz).1)
      (fun z hz ↦ (h z hz).2.1) (fun z hz ↦ (h z hz).2.2) hε
  exact ⟨K, hK, hKs.trans hsU, hpK, hF⟩

end MorseBottChart

namespace IsManifoldNondegenerateCriticalPoint

/-- **Changing the function near a nondegenerate critical point.** On a σ-compact Hausdorff
manifold, let `X` be gradient-like for a smooth `f`, and let `p` be a nondegenerate critical point
of `f`. Let `f'` be smooth on an open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'`
near `p`. Then for every `ε > 0` there are a compact `K ⊆ U`, with `p` in its interior, and a
family `F : [0, 1] → M → ℝ`, smooth on `[0, 1] × M`, with `F 0 = f`, `F t = f` outside `K`,
`F t = (1 - t) f + t f'` near `p`, `F 1 = f'` near `p`, `X` gradient-like for every `F t`,
`F t '' K ⊆ (f p - ε, f p + ε)`, and no critical point of any `F t` in `K` other than `p`. -/
theorem exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul
    [T2Space M] [SigmaCompactSpace M] {f f' : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (hX : IsGradientLike f X)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {U : Set M} (hU : IsOpen U)
    (hpU : p ∈ U) (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' U) (hX' : IsGradientLikeAt f' X p)
    (hff' : f' p = f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ F : unitInterval → M → ℝ,
        ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : unitInterval × M ↦ F q.1 q.2) ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧
        (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
        F 1 =ᶠ[𝓝 p] f' ∧ (∀ t, IsGradientLike (F t) X) ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p := by
  obtain ⟨φ⟩ := hp.nonempty_morseChart (Eventually.of_forall fun y ↦ hf.contMDiffAt)
  have hcrit :=
    TauCeti.eventually_eq_of_mem_criticalPoints (hf.contMDiffAt.of_le (by simp)) fun _ ↦ hp
  exact φ.toMorseBottChart.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hX hf hcrit
    hU hpU hf' hX' hff' hε

end IsManifoldNondegenerateCriticalPoint

end TauCeti

namespace SymplecticGeometry

namespace BirthDeathChart

/-- **Changing the function near the centre of a birth–death chart.** On a σ-compact Hausdorff
manifold, let `X` be gradient-like for a smooth `f`, and let `φ` be a birth–death chart of `f` at
`p`. Let `f'` be smooth on an open `U ∋ p`, with `f' p = f p` and `X` gradient-like for `f'` near
`p`. Then for every `ε > 0` there are a compact `K ⊆ U`, with `p` in its interior, and a family
`F : [0, 1] → M → ℝ`, smooth on `[0, 1] × M`, with `F 0 = f`, `F t = f` outside `K`,
`F t = (1 - t) f + t f'` near `p`, `F 1 = f'` near `p`, `X` gradient-like for every `F t`,
`F t '' K ⊆ (f p - ε, f p + ε)`, and no critical point of any `F t` in `K` other than `p`. -/
theorem exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul [T2Space M]
    [SigmaCompactSpace M] {f f' : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M}
    (φ : BirthDeathChart E f p) (hX : IsGradientLike f X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' U)
    (hX' : IsGradientLikeAt f' X p) (hff' : f' p = f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ F : unitInterval → M → ℝ,
        ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : unitInterval × M ↦ F q.1 q.2) ∧
        F 0 = f ∧ (∀ t, ∀ x ∉ K, F t x = f x) ∧
        (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
        F 1 =ᶠ[𝓝 p] f' ∧ (∀ t, IsGradientLike (F t) X) ∧
        (∀ t, F t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (F t) → x = p := by
  set ψ := φ.restr hU hpU
  have hsU : ψ.toMorseBottChart.toChart.source ⊆ U := by
    rw [restr_toMorseBottChart, MorseBottChart.restr_source]; exact inter_subset_right
  have hf'd : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f' y := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact (hf'.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨r₀, hr₀, c, hc, A, -, ht, -, -, h₁, h₂, h₃⟩ :=
    ψ.exists_abs_sub_le_mul_norm_mul_norm_fderiv_comp_symm (hX.isGradientLikeAt p) hX' hf'd hff'
  obtain ⟨K, hK, hKs, hpK, hF⟩ :=
    hX.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hf
      φ.eventually_eq_of_mem_criticalPoints ψ.toMorseBottChart.mem_maximalAtlas (hf'.mono hsU)
      ψ.toMorseBottChart.mem_source ψ.toMorseBottChart.apply_self hr₀ ht hc h₁ h₂ h₃ hε
  exact ⟨K, hK, hKs.trans hsU, hpK, hF⟩

end BirthDeathChart

end SymplecticGeometry

end
