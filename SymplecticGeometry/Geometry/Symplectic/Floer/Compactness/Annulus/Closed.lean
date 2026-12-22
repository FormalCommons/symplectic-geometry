/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Shrinking annuli in a compact window of the domain

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Compactness/Annulus/Closed.lean`, as of the commit
`9417c6f053b8` of Tau Ceti, from which it was copied. It contains one step of the proofs of Tau
Ceti's neck estimates in a closed manifold,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt` and
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`,
and not those theorems, which the library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.exists_strictMono_tendsto_of_shrinking_annuli`: along a subsequence, the
  images of the marked points of a sequence of annuli converge, and the annuli shrink to a point.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring. The one change is that it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Closed.lean` uses it. Because of it,
a move of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes
this declaration public.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

open Complex Filter Function Metric Set Topology

namespace TauCeti.SmoothTwoForm

/-- Along a subsequence the images of the marked points `w₀ₙ + aₙ / 2` converge, and the
whole annuli shrink to a single point of `D`. No regularity of the maps is needed. -/
theorem exists_strictMono_tendsto_of_shrinking_annuli {X : Type*} [TopologicalSpace X]
    [SeqCompactSpace X] (u : ℕ → ℝ × ℝ → X) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    {w₀ : ℕ → ℂ} {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ 4 * b n)
    (hA : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ D) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q z₁, z₁ ∈ D ∧
      Tendsto (fun k ↦ u (σ k) (equivRealProdCLM (w₀ (σ k) + ((a (σ k) / 2 : ℝ) : ℂ))))
        atTop (𝓝 q) ∧
      ∀ ⦃r : ℝ⦄, 0 < r → ∀ᶠ k in atTop,
        ∀ w ∈ {w : ℂ | a (σ k) / 4 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 2 * b (σ k)},
          equivRealProdCLM w ∈ closedBall z₁ r := by
  let p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  have hp (n : ℕ) : ‖p n - w₀ n‖ = a n / 2 := by
    simp only [p, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (ha n) zero_le_two)]
  obtain ⟨z₁, hz₁, τ, hτ, hz⟩ := hD.tendsto_subseq (x := fun n ↦ equivRealProdCLM (p n))
    fun n ↦ hA n _ ⟨by rw [hp]; linarith [ha n], by rw [hp]; linarith [hab n]⟩
  obtain ⟨q, φ, hφ, hq⟩ := SeqCompactSpace.tendsto_subseq
    (fun n ↦ u (τ n) (equivRealProdCLM (p (τ n))))
  refine ⟨τ ∘ φ, hτ.comp hφ, q, z₁, hz₁, hq, fun r hr ↦ ?_⟩
  have hR : Tendsto (fun n ↦ 4 * b (τ n)) atTop (𝓝 0) := by
    simpa using (hb.comp hτ.tendsto_atTop).const_mul 4
  have hdisc := eventually_forall_equivRealProdCLM_mem_closedBall (p := p ∘ τ) hz hR hr
  filter_upwards [hφ.tendsto_atTop.eventually hdisc] with k hk w hw
  apply hk
  refine (norm_sub_le_norm_sub_add_norm_sub w (w₀ (τ (φ k))) _).trans ?_
  rw [Function.comp_apply, norm_sub_rev (w₀ _), hp]
  simp only [Function.comp_apply] at hw
  linarith [hw.2, hab (τ (φ k))]

end TauCeti.SmoothTwoForm

end
