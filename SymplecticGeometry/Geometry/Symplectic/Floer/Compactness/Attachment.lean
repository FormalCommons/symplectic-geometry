/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Algebra.Order.Field

/-!
# A point-set step of the neck estimates in an outer rescaling

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Compactness/Attachment.lean`, as of the commit
`9417c6f053b8` of Tau Ceti, from which every declaration here was copied. It contains a step of
the proof of Tau Ceti's neck estimate in an outer rescaling,
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`, in the
namespace `TauCeti.SmoothTwoForm`, and not that theorem, which the library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.eventually_eventually_mul_sq_lt_of_annulus_subset`: if the annuli
  `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` eventually lie in a bounded set, with `εₙ / κₙ → 0⁺`, then for
  small `r > 0` the squares `(r κₙ) ^ 2` are eventually small.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring. The changes are these: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Energy.lean` and
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Attachment.lean` use it; Tau
Ceti's `variable` line is left out, since the declaration uses none of its variables; and the
`open` line opens only what it uses, without Tau Ceti's `Function`, `Set`, `MeasureTheory`,
`open scoped Manifold` and `open SmoothAlmostComplexStructure`. Because of the first change, a
move of Tau Ceti past this commit keeps this file: the declaration can be deleted only once Tau
Ceti makes it public.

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

open Bornology Complex Filter Metric Topology

namespace TauCeti.SmoothTwoForm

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

end TauCeti.SmoothTwoForm

end
