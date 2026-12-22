/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Algebra.Order.Field

/-!
# Point-set steps of the attachment of a bubble in an outer rescaling

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Compactness/Attachment.lean`, as of the commit
`9417c6f053b8` of Tau Ceti, from which every declaration here was copied. It contains steps of
the proofs of Tau Ceti's neck estimates and attachment statements in an outer rescaling,
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`,
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested`
and `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`, in the namespace
`TauCeti.SmoothTwoForm`, and not those theorems, which the library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.tendsto_add_ofReal_div_two_nhdsNE` and
  `TauCeti.SmoothTwoForm.le_norm_add_ofReal_div_two_sub_and_le`: the points `z₀ + r / 2` tend to
  `z₀` from outside, and lie in the middle of an annulus about a nearby centre;
* `TauCeti.SmoothTwoForm.eventually_eventually_mul_sq_lt_of_annulus_subset`: if the annuli
  `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` eventually lie in a bounded set, with `εₙ / κₙ → 0⁺`, then for
  small `r > 0` the squares `(r κₙ) ^ 2` are eventually small;
* `TauCeti.SmoothTwoForm.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested`:
  middles of necks of small diameter map close to the value at the bubbling point of the limit of
  the outer rescaling;
* `TauCeti.SmoothTwoForm.eq_of_forall_eventually_dist_lt_annulus_nested`: the bubble's limit at
  infinity is then that value.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The changes are these: they are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Energy.lean` and
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Attachment.lean` use them; and the
variables are declared by `variable {M F : Type*} [TopologicalSpace M]`, the part of Tau Ceti's
`variable` line that these declarations use; and the `open` line opens only what they use, without
Tau Ceti's `MeasureTheory`, `open scoped Manifold` and `open SmoothAlmostComplexStructure`. Because
of the first change, a move of Tau Ceti past this commit keeps this file: a declaration can be
deleted only once Tau Ceti makes it public.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbles connect: the energy and the image of
  the necks in the soft rescaling), Section 5.3 and the proof of Theorem 5.3.1 (marked points in the
  limit of a bubble tree and their ghost components) and Section 8.1 (the inhomogeneous
  Cauchy–Riemann equation).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98 (no energy is lost in the necks of a bubble tree).
-/

public section

open Bornology Complex Filter Function Metric Set Topology

namespace TauCeti.SmoothTwoForm

variable {M F : Type*} [TopologicalSpace M]

/-- The points `z₀ + r / 2` tend to `z₀` from outside as `r → 0⁺`. -/
theorem tendsto_add_ofReal_div_two_nhdsNE (z₀ : ℂ) :
    Tendsto (fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Continuous fun r : ℝ ↦ z₀ + ((r / 2 : ℝ) : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'

/-- If the centre `s` is within `r / 4` of `z₀` and `2a ≤ r / 4`, the point `z₀ + r / 2` lies in
the annulus `2a ≤ |w - s| ≤ 3r / 4`. -/
theorem le_norm_add_ofReal_div_two_sub_and_le {z₀ s : ℂ} {r a : ℝ} (hr : 0 ≤ r)
    (hs : ‖s - z₀‖ < r / 4) (ha : 2 * a ≤ r / 4) :
    2 * a ≤ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ∧ ‖z₀ + ((r / 2 : ℝ) : ℂ) - s‖ ≤ 3 * r / 4 := by
  have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : z₀ + ((r / 2 : ℝ) : ℂ) - s = ((r / 2 : ℝ) : ℂ) - (s - z₀) := by ring
  have h1 := norm_sub_norm_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  have h2 := norm_sub_le ((r / 2 : ℝ) : ℂ) (s - z₀)
  rw [heq]
  constructor <;> linarith

/-- If the annuli `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ`, `ρ > 0`, eventually lie in a bounded set `D`,
with `κₙ > 0` and `εₙ / κₙ → 0⁺`, then for small `r > 0` the squares `(r κₙ) ^ 2` are eventually
less than any given `a > 0`. The outer scales `κₙ` are eventually bounded above: the annuli contain
the points `sₙ ± 2ρ κₙ`, at distance `4ρ κₙ` from each other. -/
theorem eventually_eventually_mul_sq_lt_of_annulus_subset {ι : Type*} {l : Filter ι}
    {Ω : ι → Set (ℝ × ℝ)} {D : Set (ℝ × ℝ)} (hD : IsBounded D) {s : ι → ℂ} {ε κ : ι → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0))
    (hκ : ∀ᶠ n in l, 0 < κ n) (hΩD : ∀ᶠ n in l, Ω n ⊆ D)
    (hAΩ : ∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
      equivRealProdCLM w ∈ Ω n) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l, (r * κ n) ^ 2 < a := by
  obtain ⟨C, hC⟩ := hD.subset_closedBall 0
  have hK : ∀ᶠ n in l, κ n ≤ C / (2 * ρ) := by
    filter_upwards [hκ, hΩD, hAΩ, eventually_mul_le_mul_of_tendsto_div
      (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ 1 (by positivity : 0 < 8 * ρ)]
      with n hκn hΩDn hAΩn hεn
    -- The points `sₙ ± 2ρ κₙ` of the annulus lie in `D`, so their real parts are at most `C`.
    have hre (x : ℝ) (hx : |x| = 2 * (ρ * κ n)) : |(s n + x).re| ≤ C := by
      have hx' : ‖s n + x - s n‖ = 2 * (ρ * κ n) := by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hx]
      have hmem := hC (hΩDn (hAΩn (s n + x) ⟨by rw [hx']; linarith, hx'.le⟩))
      rw [mem_closedBall_zero_iff] at hmem
      exact (norm_fst_le _).trans hmem
    have h₁ := hre (2 * (ρ * κ n)) (abs_of_pos (by positivity))
    have h₂ := hre (-(2 * (ρ * κ n))) (by rw [abs_neg, abs_of_pos (by positivity)])
    simp only [Complex.add_re, Complex.ofReal_re] at h₁ h₂
    rw [le_div_iff₀ (by positivity)]
    have := abs_le.1 h₁
    have := abs_le.1 h₂
    nlinarith
  -- For small `r`, `(r K) ^ 2 < a` for the bound `K` of the outer scales.
  have hsq : ∀ᶠ r in 𝓝[>] 0, (r * (C / (2 * ρ))) ^ 2 < a :=
    (((by fun_prop : Continuous fun r : ℝ ↦ (r * (C / (2 * ρ))) ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using ha))
  filter_upwards [hsq, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  filter_upwards [hκ, hK] with n hκn hKn
  exact (pow_le_pow_left₀ (mul_nonneg hr0.le hκn.le) (mul_le_mul_of_nonneg_left hKn hr0.le)
    2).trans_lt hr

/-- **The middles of the necks map close to the bubbling point, from their diameters.** Let the
maps rescaled at centres `c'ₙ` by scales `κₙ > 0`, `z ↦ uₙ(c'ₙ + κₙ z)`, converge through `e` to
`f(z)` for every `z ≠ z₀` near `z₀`, let `f(z) → p` as `z → z₀`, and let the centres `sₙ`, read in
the outer rescaling, tend to `z₀`, with `εₙ / κₙ → 0⁺`. If for every `ε > 0`, for all large `R` and
then all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` eventually have images of
diameter less than `ε` through `e`, then they are eventually mapped into the `ε`-neighbourhood of
`p`: their outer ends contain the points `c'ₙ + κₙ (z₀ + r / 2)`, whose images converge to
`f(z₀ + r / 2)`, close to `p`. With `c'ₙ = 0` and `κₙ = 1` this is the case of the limit of the
maps themselves. -/
theorem forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested
    [MetricSpace F] {e : M → F} (he : Continuous e) {ι : Type*} {l : Filter ι}
    {u : ι → ℝ × ℝ → M} {s c' : ι → ℂ} {ε κ : ι → ℝ} {z₀ : ℂ} {f : ℂ → M} {p : M}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n)
    (hs : Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀))
    (hf : ∀ᶠ z in 𝓝[≠] z₀,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z))))
    (hp : Tendsto f (𝓝[≠] z₀) (𝓝 p))
    (hdiam : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w₁ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
      ∀ w₂ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w₁))) (e (u n (equivRealProdCLM w₂))) < ε') :
    ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε' := by
  intro ε' hε'
  -- For small `r`, the point `z = z₀ + r / 2` has `f z` close to `p`, and `uₙ(c'ₙ + κₙ z) → f z`
  -- through `e`.
  have hfp := (tendsto_add_ofReal_div_two_nhdsNE z₀).eventually
    ((((he.tendsto p).comp hp).eventually
      (ball_mem_nhds (e p) (by positivity : 0 < ε' / 3))).and hf)
  filter_upwards [hdiam (ε' / 3) (by positivity)] with R hR
  filter_upwards [hR, hfp, self_mem_nhdsWithin] with r hr ⟨hfr, hlim⟩ (hr0 : 0 < r)
  set z := z₀ + ((r / 2 : ℝ) : ℂ)
  have hzn := hlim.eventually (ball_mem_nhds (e (f z)) (by positivity : 0 < ε' / 3))
  have hsz : ∀ᶠ n in l, ‖(κ n)⁻¹ • (s n - c' n) - z₀‖ < r / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hr, hzn, hsz, hκ,
    eventually_mul_le_mul_of_tendsto_div (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ (2 * R)
      (by positivity : 0 < r / 4)]
    with n hn hzn hszn hκn hRεn w hw
  -- The point `c'ₙ + κₙ z` lies in the middle of the neck, whose image has diameter less than
  -- `ε' / 3`.
  obtain ⟨h₁, h₂⟩ : 2 * (r / 8) ≤ ‖z - (κ n)⁻¹ • (s n - c' n)‖ ∧
      ‖z - (κ n)⁻¹ • (s n - c' n)‖ ≤ 3 * r / 4 :=
    le_norm_add_ofReal_div_two_sub_and_le hr0.le hszn (by linarith)
  have hnorm : ‖c' n + κ n • z - s n‖ = κ n * ‖z - (κ n)⁻¹ • (s n - c' n)‖ := by
    have hcz : c' n + κ n • z - s n = κ n • (z - (κ n)⁻¹ • (s n - c' n)) := by
      rw [smul_sub, smul_inv_smul₀ hκn.ne']
      abel
    rw [hcz, norm_smul, Real.norm_of_nonneg hκn.le]
  have hmem : 2 * (R * ε n) ≤ ‖c' n + κ n • z - s n‖ ∧
      ‖c' n + κ n • z - s n‖ ≤ 3 * (r * κ n) / 4 := by
    rw [hnorm]
    constructor <;> nlinarith
  have hwz := hn w hw (c' n + κ n • z) hmem
  have hfr' : dist (e (f z)) (e p) < ε' / 3 := mem_ball.1 hfr
  linarith [dist_triangle4 (e (u n (equivRealProdCLM w)))
    (e (u n (equivRealProdCLM (c' n + κ n • z)))) (e (f z)) (e p), mem_ball.1 hzn]

/-- **A bubble is attached where the middles of the necks accumulate.** Let `κₙ > 0` and
`εₙ / κₙ → 0⁺` along a nontrivial filter, and suppose that for every `ε > 0`, for all large `R` and
then all small `r > 0`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` are eventually mapped into the
`ε`-neighbourhood of `p` through an injective continuous `e`. If the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge through `e` near infinity to `g` and `g(w) → q` as `w → ∞`, then
`p = q`: the inner ends of the middles contain the points `sₙ + εₙ · 2R`, whose images converge to
`g(2R)`, close to `q`. -/
theorem eq_of_forall_eventually_dist_lt_annulus_nested [MetricSpace F] {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ × ℝ → M} {s : ι → ℂ} {ε κ : ι → ℝ} {p : M} {g : ℂ → M} {q : M}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n)
    (hneck : ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
      ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        dist (e (u n (equivRealProdCLM w))) (e p) < ε')
    (hg : ∀ᶠ w in cocompact ℂ,
      Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w))))
    (hq : Tendsto g (cocompact ℂ) (𝓝 q)) : p = q := by
  by_contra hpq
  set d := dist (e p) (e q)
  have hd : 0 < d := dist_pos.2 (he_inj.ne hpq)
  -- The points `2R` of the rescaled plane tend to infinity.
  have hray : Tendsto (fun R : ℝ ↦ ((2 * R : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hgq := ((he.tendsto q).comp hq).eventually (ball_mem_nhds (e q) (by positivity : 0 < d / 3))
  obtain ⟨R, hRneck, ⟨hRg, hRq⟩, hR0⟩ :=
    ((hneck (d / 3) (by positivity)).and
      ((hray.eventually (hg.and hgq)).and (eventually_gt_atTop 0))).exists
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hRneck.and self_mem_nhdsWithin).exists
  have hconv := hRg.eventually (ball_mem_nhds _ (by positivity : 0 < d / 3))
  have hεκ' : ∀ᶠ n in l, 0 < ε n / κ n := hεκ self_mem_nhdsWithin
  obtain ⟨n, hn, hcn, hεn, hεκn, hκn⟩ :=
    (hr.and (hconv.and ((eventually_mul_le_mul_of_tendsto_div
      (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ (2 * R)
      (by positivity : 0 < 3 * r / 4)).and (hεκ'.and hκ)))).exists
  have hεpos : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  -- The point `sₙ + εₙ · 2R` lies at the inner end of the middle of the neck.
  have hw : ‖s n + ε n • ((2 * R : ℝ) : ℂ) - s n‖ = 2 * R * ε n := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le,
      Real.norm_of_nonneg (by positivity), mul_comm]
  have h1 := hn (s n + ε n • ((2 * R : ℝ) : ℂ))
    ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩
  have h3 : dist (e (g ((2 * R : ℝ) : ℂ))) (e q) < d / 3 := mem_ball.1 hRq
  have h4 := dist_triangle4 (e p) (e (u n (equivRealProdCLM (s n + ε n • ((2 * R : ℝ) : ℂ)))))
    (e (g ((2 * R : ℝ) : ℂ))) (e q)
  rw [dist_comm (e p) (e (u n _))] at h4
  linarith [mem_ball.1 hcn]

end TauCeti.SmoothTwoForm

end
