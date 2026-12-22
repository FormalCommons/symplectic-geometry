/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Algebra.Order.Field

/-!
# Point-set steps: the middles of necks seen from the bubble, and the limit at a bubbling point

Let `uₙ` be maps from the plane, with a bubble at centres `sₙ` and scales `εₙ` inside an outer
rescaling at centres `c'ₙ` and scales `κₙ > 0`, `εₙ / κₙ → 0⁺`. The middles of the necks are the
annuli `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4`, for large `R` and then small `r > 0`. This file proves two
point-set steps about them, read through a map `e : M → F` to a metric space:

* `SymplecticGeometry.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale`:
  if the middles have small diameters, and the rescalings `w ↦ uₙ(sₙ + εₙ w)` converge near
  infinity to `g` with `g(w) → q` as `w → ∞`, then the middles are eventually mapped close to `q`;
* `SymplecticGeometry.tendsto_nhdsNE_of_forall_eventually_dist_lt_annulus_nested`: if the
  middles are eventually mapped close to `q`, and the outer rescalings `z ↦ uₙ(c'ₙ + κₙ z)`
  converge off the bubbling point `z₀` to `f`, then `f(z) → q` as `z → z₀`, through `e`.

Together with the neck estimates, they show that the limit of the outer rescaling has a limit at
the bubbling point, which is the bubble's limit at infinity, without a removal of singularities.

The first is the inner counterpart of Tau Ceti's
`TauCeti.SmoothTwoForm.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested`
(of `TauCeti/Geometry/Symplectic/Floer/Compactness/Attachment.lean`, copied in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Attachment.lean`): it uses the points
`sₙ + εₙ · 2R` at the inner ends of the middles, as Tau Ceti's
`TauCeti.SmoothTwoForm.eq_of_forall_eventually_dist_lt_annulus_nested` does, where Tau Ceti's lemma
uses points at their outer ends. The second adapts the step of
`TauCeti.SmoothTwoForm.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested` that
places the points `c'ₙ + κₙ z` in the middles, for every `z` near `z₀` rather than for
`z = z₀ + r / 2`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect).
-/

public section

open Complex Filter Metric Set Topology

namespace SymplecticGeometry

variable {M F : Type*} [MetricSpace F] {e : M → F} {ι : Type*} {l : Filter ι}
  {u : ι → ℝ × ℝ → M} {s : ι → ℂ} {ε κ : ι → ℝ}

/-- **The middles of the necks map close to the bubble's limit at infinity, from their
diameters.** Let `κₙ > 0` and `εₙ / κₙ → 0⁺`. Suppose that for every `ε > 0`, for all large `R`
and then all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` eventually have images of
diameter less than `ε` through `e`, and that the rescaled maps `w ↦ uₙ(sₙ + εₙ w)` converge
through `e` near infinity to `g`, with `g(w) → q` as `w → ∞`. Then the middles are eventually
mapped into the `ε`-neighbourhood of `q`, through `e`, for all large `R` and then all small `r`:
their inner ends contain the points `sₙ + εₙ · 2R`, whose images converge to `g(2R)`, close to
`q`. -/
theorem forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale
    [TopologicalSpace M] (he : Continuous e) {g : ℂ → M} {q : M}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n)
    (hdiam : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w₁ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
      ∀ w₂ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w₁))) (e (u n (equivRealProdCLM w₂))) < ε')
    (hg : ∀ᶠ w in cocompact ℂ,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w))))
    (hq : Tendsto g (cocompact ℂ) (𝓝 q)) :
    ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e q) < ε' := by
  intro ε' hε'
  -- The points `2R` of the rescaled plane tend to infinity.
  have hray : Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)) atTop (cocompact ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp
      ((tendsto_id.const_mul_atTop two_pos).mono_right atTop_le_cocompact)
  have hgq := ((he.tendsto q).comp hq).eventually
    (ball_mem_nhds (e q) (by positivity : 0 < ε' / 3))
  filter_upwards [hdiam (ε' / 3) (by positivity), hray.eventually (hg.and hgq),
    eventually_ge_atTop 0] with R hR ⟨hRg, hRq⟩ hR0
  filter_upwards [hR, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  filter_upwards [hr, hRg.eventually (ball_mem_nhds _ (by positivity : 0 < ε' / 3)),
    hεκ self_mem_nhdsWithin, hκ, TauCeti.eventually_mul_le_mul_of_tendsto_div
      (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ (2 * R) (by positivity : 0 < 3 * r / 4)]
    with n hn hcn (hεκn : 0 < ε n / κ n) hκn hRn w hw
  have hεn : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  -- The point `sₙ + εₙ · 2R` lies at the inner end of the middle of the neck.
  have hnorm : ‖s n + ε n • ((2 * R : ℝ) : ℂ) - s n‖ = 2 * R * ε n := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεn.le,
      Real.norm_of_nonneg (by positivity), mul_comm]
  have h₁ := hn w hw (s n + ε n • ((2 * R : ℝ) : ℂ))
    ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
  have h₂ : dist (e (g ((2 * R : ℝ) : ℂ))) (e q) < ε' / 3 := hRq
  linarith [dist_triangle4 (e (u n (equivRealProdCLM w)))
    (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ))))) (e (g ((2 * R : ℝ) : ℂ))) (e q),
    mem_ball.1 hcn]

/-- **The limit of the outer rescaling tends to the value of the middles of the necks at the
bubbling point.** Let `κₙ > 0` and `εₙ / κₙ → 0⁺` along a nontrivial filter, let the centres `sₙ`,
read in the outer rescaling, tend to `z₀`, `κₙ⁻¹ (sₙ - c'ₙ) → z₀`, and let the outer rescalings
converge off `z₀` through `e`, `e (uₙ(c'ₙ + κₙ z)) → e (f(z))` for every `z ≠ z₀` near `z₀`. If for
every `ε > 0`, for all large `R` and then all small `r > 0`, the middles
`2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` are eventually mapped into the `ε`-neighbourhood of `q` through
`e`, then `e (f(z)) → e q` as `z → z₀`: for `z` near `z₀`, the points `c'ₙ + κₙ z` eventually lie
in the middles. -/
theorem tendsto_nhdsNE_of_forall_eventually_dist_lt_annulus_nested [l.NeBot] {c' : ι → ℂ}
    {z₀ : ℂ} {f : ℂ → M} {q : M} (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0))
    (hκ : ∀ᶠ n in l, 0 < κ n) (hs : Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀))
    (hf : ∀ᶠ z in 𝓝[≠] z₀,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z))))
    (hneck : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e q) < ε') :
    Tendsto (fun z ↦ e (f z)) (𝓝[≠] z₀) (𝓝 (e q)) := by
  refine Metric.tendsto_nhds.2 fun ε' hε' ↦ ?_
  obtain ⟨R, hR⟩ := (hneck (ε' / 2) (by positivity)).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hR.and self_mem_nhdsWithin).exists
  filter_upwards [hf, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds z₀ (by positivity : 0 < r / 2))]
    with z hz (hz₀ : z ≠ z₀) hzr
  have hd : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₀)
  rw [mem_ball, dist_eq_norm] at hzr
  have hsz : ∀ᶠ n in l, ‖(κ n)⁻¹ • (s n - c' n) - z₀‖ < ‖z - z₀‖ / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs).eventually (gt_mem_nhds (by positivity))
  refine lt_of_le_of_lt (le_of_tendsto (hz.dist tendsto_const_nhds) ?_) (half_lt_self hε')
  filter_upwards [hr, hsz, hκ, TauCeti.eventually_mul_le_mul_of_tendsto_div
    (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ (2 * R) (by positivity : 0 < ‖z - z₀‖ / 2)]
    with n hn hszn hκn hRn
  set a := (κ n)⁻¹ • (s n - c' n)
  -- The point `c'ₙ + κₙ z` lies in the middle of the neck.
  have hnorm : ‖c' n + κ n • z - s n‖ = κ n * ‖z - a‖ := by
    have hcz : c' n + κ n • z - s n = κ n • (z - a) := by
      rw [smul_sub, smul_inv_smul₀ hκn.ne']
      abel
    rw [hcz, norm_smul, Real.norm_of_nonneg hκn.le]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub z a z₀
  have h₂ := norm_sub_le_norm_sub_add_norm_sub z z₀ a
  rw [norm_sub_rev z₀ a] at h₂
  have hmem : 2 * (R * ε n) ≤ ‖c' n + κ n • z - s n‖ ∧
      ‖c' n + κ n • z - s n‖ ≤ 3 * (r * κ n) / 4 := by
    rw [hnorm]
    constructor <;> nlinarith
  exact (hn _ hmem).le

end SymplecticGeometry

end
