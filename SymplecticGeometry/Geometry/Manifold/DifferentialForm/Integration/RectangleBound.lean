/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart

/-!
# Bounds on the integral of a two-form over a rectangle read in a chart

Let `φ` be a two-form on a manifold `M` modelled on `I`, and let `u : ℝ × ℝ → M` agree on a
rectangle `R = [[a.1, b.1]] ×ˢ [[a.2, b.2]]` with `ψ ∘ g`, for a map `g : ℝ × ℝ → V` into a normed
space and a map `ψ : V → M`, such as the inverse of a chart. The integral of `φ` over `u` on `R`
(`TauCeti.rectangleIntegral`) is then the integral of the form `ψ^* φ` on `V` over `g`, so it is
at most `B A₁ A₂ |b.1 - a.1| |b.2 - a.2|` when `‖ψ^* φ‖ ≤ B` on the values of `g` and the partial
derivatives of `g` are bounded by `A₁` and `A₂` inside `R`.

For the inverse of an extended chart `e = extChartAt I p`, with `g` taking values in the interior
of the target of `e`, the form `ψ^* φ` is the coordinate expression `φ.inChartAt p` there. For a
continuous form this is continuous on the target (`TauCeti.IsSmoothForm.continuousOn_inChartAt`),
so a bound `B` exists on each compact subset of the target, by
`IsCompact.exists_bound_of_continuousOn`.

Finally, the integral over a strip `[[a, b]] × [[τ 0, τ n]]` is the sum of the integrals over the
strips `[[a, b]] × [[τ k, τ (k + 1)]]`. This sums Tau Ceti's
`TauCeti.rectangleIntegral_add_adjacent_snd` over a subdivision. For a map that is periodic in the
second variable, Tau Ceti's `TauCeti.rectangleIntegral_comp_add_snd_of_periodic` moves the integral
over one period to any other period, so it is the sum over the strips of a subdivision of any
period.

The estimate adapts the last step of Tau Ceti's collar estimate `norm_rectangleIntegral_blend_le`,
with its helpers `chartForm` and `norm_chartForm_apply_le`, all private in
`TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area`. There the map is a blend of a cylinder
into a loop, read through a partial diffeomorphism. Here it is any map read through any map `ψ`
that is differentiable where `g` takes its values.

## Main results

* `TauCeti.norm_rectangleIntegral_le_of_eqOn_comp`: the estimate, through any map `ψ`.
* `TauCeti.norm_rectangleIntegral_le_of_eqOn_extChartAt_symm_comp`: the estimate, through the
  inverse of an extended chart, for a map with values in the interior of its target.
* `TauCeti.sum_rectangleIntegral_adjacent_snd`: additivity over a subdivision of the second
  variable.
* `TauCeti.rectangleIntegral_eq_sum_of_periodic`: for a map periodic in the second variable, the
  integral over one period as a sum over the strips of a subdivision of a period.
-/

public section

open Set MeasureTheory
open scoped Manifold Interval Topology

namespace TauCeti

variable {E H M F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The integral over a rectangle read through a map.** Let `u : ℝ × ℝ → M` agree on the
rectangle `[[a.1, b.1]] ×ˢ [[a.2, b.2]]` with `ψ ∘ g`, where `g : ℝ × ℝ → V` is differentiable
inside the rectangle with values in a set `K` on which `ψ : V → M` is differentiable. If the form
`ψ^* φ` has norm at most `B` on `K`, and the partial derivatives of `g` have norms at most `A₁` and
`A₂` inside the rectangle, then the integral of `φ` over `u` on the rectangle has norm at most
`B A₁ A₂ |b.1 - a.1| |b.2 - a.2|`. -/
theorem norm_rectangleIntegral_le_of_eqOn_comp {φ : RoughForm I M F 2} {ψ : V → M}
    {g : ℝ × ℝ → V} {u : ℝ × ℝ → M} {a b : ℝ × ℝ} {K : Set V} {B A₁ A₂ : ℝ}
    (hu : EqOn u (ψ ∘ g) ([[a.1, b.1]] ×ˢ [[a.2, b.2]]))
    (hψ : ∀ q ∈ K, MDifferentiableAt 𝓘(ℝ, V) I ψ q)
    (hg : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, DifferentiableAt ℝ g z)
    (hgK : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, g z ∈ K)
    (hB : ∀ q ∈ K, @norm (V [⋀^Fin 2]→L[ℝ] F) _ (mpullback 𝓘(ℝ, V) I ψ φ q) ≤ B)
    (hA₁ : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, ‖fderiv ℝ g z (1, 0)‖ ≤ A₁)
    (hA₂ : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, ‖fderiv ℝ g z (0, 1)‖ ≤ A₂) :
    ‖rectangleIntegral φ u a b‖ ≤ B * A₁ * A₂ * |b.1 - a.1| * |b.2 - a.2| := by
  rw [rectangleIntegral_congr hu, ← rectangleIntegral_mpullback (I := 𝓘(ℝ, V)) φ
    (fun z hz ↦ hψ _ (hgK z hz)) (fun z hz ↦ (hg z hz).mdifferentiableAt), rectangleIntegral_eq]
  simp only [mfderiv_eq_fderiv]
  -- The integrand is bounded inside the rectangle.
  have hK (z : ℝ × ℝ) (hz : z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2) :
      ‖mpullback 𝓘(ℝ, V) I ψ φ (g z) ![fderiv ℝ g z (1, 0), fderiv ℝ g z (0, 1)]‖ ≤
        B * A₁ * A₂ := by
    have hBz := hB _ (hgK z hz)
    have h₁ := hA₁ z hz
    have h₂ := hA₂ z hz
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans hBz
    calc _ ≤ @norm (V [⋀^Fin 2]→L[ℝ] F) _ (mpullback 𝓘(ℝ, V) I ψ φ (g z)) *
          (‖fderiv ℝ g z (1, 0)‖ * ‖fderiv ℝ g z (0, 1)‖) := by
          refine (ContinuousAlternatingMap.le_opNorm (E := V) (F := F)
            (mpullback 𝓘(ℝ, V) I ψ φ (g z)) ![fderiv ℝ g z (1, 0), fderiv ℝ g z (0, 1)]).trans_eq ?_
          simp [Fin.prod_univ_two]
      _ ≤ B * (A₁ * A₂) := by gcongr; exact (norm_nonneg _).trans h₁
      _ = B * A₁ * A₂ := (mul_assoc _ _ _).symm
  -- The intervals `Ι c d` of the interval integrals are `uIoo c d` up to one point.
  have hae (c d : ℝ) : ∀ᵐ x ∂volume, x ∈ Ι c d → x ∈ uIoo c d := by
    filter_upwards [(countable_singleton (max c d)).ae_notMem volume] with x hx hxcd
    exact ⟨hxcd.1, lt_of_le_of_ne hxcd.2 hx⟩
  calc _ ≤ B * A₁ * A₂ * |b.2 - a.2| * |b.1 - a.1| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        filter_upwards [hae a.1 b.1] with s hs hsI
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        filter_upwards [hae a.2 b.2] with t ht htI
        exact hK (s, t) ⟨hs hsI, ht htI⟩
    _ = B * A₁ * A₂ * |b.1 - a.1| * |b.2 - a.2| := by ring

/-- **The integral over a rectangle read in a chart.** Let `u : ℝ × ℝ → M` agree on the rectangle
`[[a.1, b.1]] ×ˢ [[a.2, b.2]]` with `(extChartAt I p).symm ∘ g`, where `g` is differentiable inside
the rectangle with values in a subset `K` of the interior of the target of the chart. If the
coordinate expression `φ.inChartAt p` of `φ` in the chart has norm at most `B` on `K`, and the
partial derivatives of `g` have norms at most `A₁` and `A₂` inside the rectangle, then the integral
of `φ` over `u` on the rectangle has norm at most `B A₁ A₂ |b.1 - a.1| |b.2 - a.2|`.

For a continuous form `φ` and a compact `K` in the target of the chart, such a `B` exists, by
`IsCompact.exists_bound_of_continuousOn` and `TauCeti.IsSmoothForm.continuousOn_inChartAt`. -/
theorem norm_rectangleIntegral_le_of_eqOn_extChartAt_symm_comp [IsManifold I 1 M]
    {φ : RoughForm I M F 2} {p : M} {g : ℝ × ℝ → E} {u : ℝ × ℝ → M} {a b : ℝ × ℝ} {K : Set E}
    {B A₁ A₂ : ℝ} (hu : EqOn u ((extChartAt I p).symm ∘ g) ([[a.1, b.1]] ×ˢ [[a.2, b.2]]))
    (hK : K ⊆ interior (extChartAt I p).target)
    (hg : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, DifferentiableAt ℝ g z)
    (hgK : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, g z ∈ K)
    (hB : ∀ q ∈ K, ‖φ.inChartAt p q‖ ≤ B)
    (hA₁ : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, ‖fderiv ℝ g z (1, 0)‖ ≤ A₁)
    (hA₂ : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, ‖fderiv ℝ g z (0, 1)‖ ≤ A₂) :
    ‖rectangleIntegral φ u a b‖ ≤ B * A₁ * A₂ * |b.1 - a.1| * |b.2 - a.2| := by
  refine norm_rectangleIntegral_le_of_eqOn_comp hu
    (fun _ hq ↦ ((contMDiffOn_extChartAt_symm (n := 1) p).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (hK hq))).mdifferentiableAt one_ne_zero) hg hgK
    (fun q hq ↦ ?_) hA₁ hA₂
  -- In the interior of the target, `φ` read through the inverse chart is `φ.inChartAt p`.
  rw [RoughForm.mpullback_extChartAt_symm_eq_inChartAt φ p
    (interior_mono (extChartAt_target_subset_range p) (hK hq))]
  exact hB q hq

/-- For a continuous form `φ` and a `C¹` map `u`, the integral over `u` on the strip
`[[a, b]] × [[τ 0, τ n]]` is the sum of the integrals over the strips
`[[a, b]] × [[τ k, τ (k + 1)]]` for `k < n`. -/
theorem sum_rectangleIntegral_adjacent_snd [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (a b : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, rectangleIntegral φ u (a, τ k) (b, τ (k + 1)) =
      rectangleIntegral φ u (a, τ 0) (b, τ n) := by
  induction n with
  | zero => simp [rectangleIntegral_def]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact rectangleIntegral_add_adjacent_snd hφ hu (a, τ 0) (b, τ (n + 1)) (τ n)

/-- **The integral over one period as a sum over strips.** Let `u : ℝ × ℝ → M` be a `C¹` map of
period `T` in its second variable, and let `τ : Fin (n + 1) → ℝ` satisfy
`τ (Fin.last n) = τ 0 + T`. Then, for every `c`, the integral of `φ` over `u` on
`[[a, b]] × [[c, c + T]]` is the sum of its integrals on the strips
`[[a, b]] × [[τ i, τ (i + 1)]]`. -/
theorem rectangleIntegral_eq_sum_of_periodic [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {T : ℝ}
    (hT : ∀ z : ℝ × ℝ, u (z.1, z.2 + T) = u z) {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hl : τ (Fin.last n) = τ 0 + T) (a b c : ℝ) :
    rectangleIntegral φ u (a, c) (b, c + T) =
      ∑ i : Fin n, rectangleIntegral φ u (a, τ i.castSucc) (b, τ i.succ) := by
  have hmd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u := hu.mdifferentiable one_ne_zero
  -- By periodicity, the integral over `[[c, c + T]]` is that over `[[τ 0, τ 0 + T]]`.
  have hrot := rectangleIntegral_comp_add_snd_of_periodic φ hmd hT (τ 0 - c) a b c
  rw [rectangleIntegral_comp_add_right φ hmd] at hrot
  -- Extend `τ` to `ℕ`, constant after `n`, to apply `sum_rectangleIntegral_adjacent_snd`.
  have hadd := sum_rectangleIntegral_adjacent_snd hφ hu a b (fun k ↦ τ ⟨min k n, by omega⟩) n
  rw [← Fin.sum_univ_eq_sum_range] at hadd
  have h0 : c + (τ 0 - c) = τ 0 := by ring
  have h1 : c + T + (τ 0 - c) = τ (Fin.last n) := by rw [hl]; ring
  rw [← hrot, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, h0, h1]
  convert hadd.symm using 4 <;> first
    | exact Fin.ext (by simp)
    | exact congrArg τ (Fin.ext (by simp))

end TauCeti

end
