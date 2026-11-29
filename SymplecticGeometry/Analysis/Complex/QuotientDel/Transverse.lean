/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Data.Sym.Card
import SymplecticGeometry.Analysis.Complex.Avoidance
import SymplecticGeometry.Analysis.Complex.QuotientDel.NearImage
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LocalTransversality

/-!
# Quantitative transversality for the derivative of a quotient

Let `g` and `h` be `C³` on the unit ball of `EuclideanSpace ℂ σ`, with `3`-jet norms at most
`A ≥ 1` and `‖h‖ ≥ A⁻¹` there, and approximately holomorphic: the `2`-jets of the functions
`y ↦ \bar∂g(y) eⱼ` and `y ↦ \bar∂h(y) eⱼ` are at most `ε = δ / log (1 / δ) ^ p`. Then a parameter
`w` of `quadraticPerturbation` with `‖w‖ ≤ δ` makes the vector
`u = (∂ᵢ ((g - quadraticPerturbation w) / h))ᵢ` quantitatively transverse to zero on a fixed
small ball: at each of its points `z`, either `ε ≤ ‖u z‖` or `ε ‖v‖ ≤ ‖∂u(z) v‖` for every `v`.
The radius, the exponent `p` and the threshold on `δ` depend only on `A` and `card σ`.

This is the derivative step of Donaldson's construction of Lefschetz pencils [Donaldson1999],
with Auroux's estimate [Auroux2000, Proposition 2] in the form of
`SymplecticGeometry.exists_infDist_iUnion_image_ge`.

## Main results

* `SymplecticGeometry.exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel`: the
  estimate.

## Implementation notes

By `SymplecticGeometry.exists_norm_sub_badParameterMap_le_and_norm_conjWirtingerDeriv_le`, the
parameters `w` for which both `‖u z‖` and `‖∂u(z) v‖ / ‖v‖` are below `θ` at some `z` lie within
`C * θ` of the images of compact sets under finitely many approximately holomorphic maps
`badParameterMap g h a`, one for each `a : σ`, read on `EuclideanSpace ℂ (Fin m)` for
`m = card (σ ⊕ Sym2 σ) - 1`: one complex dimension fewer than the parameters. The avoidance
estimate `SymplecticGeometry.exists_infDist_iUnion_image_ge`, applied to these maps divided by
their bound `K`, gives `w'` with `‖w'‖ ≤ δ / K` far from their images, and `w = K w'`. The
constants are absorbed by one more power of `log (1 / δ)`, through
`SymplecticGeometry.exists_pos_forall_mul_div_log_pow_le`, as in the proof of
`SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

open TauCeti Metric

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Quantitative transversality for the derivative of a quotient.** For `1 ≤ A` there are a
radius `r₀ > 0`, an exponent `p > 0` and `δ₀ > 0`, depending only on `A` and `card σ`, with the
following property for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`. Let `g` and `h` be `C³` on
the unit ball with `3`-jet norms at most `A` and `‖h‖ ≥ A⁻¹` there, and let the `2`-jet norms on
the unit ball of the functions `y ↦ \bar∂g(y) eⱼ` and `y ↦ \bar∂h(y) eⱼ` be at most `ε`. Then
some `w` with `‖w‖ ≤ δ` has the following property, for `u` the vector of the Wirtinger
derivatives `∂ᵢ ((g - quadraticPerturbation w) / h)`: at every `z` with `‖z‖ ≤ r₀`, either
`ε ≤ ‖u z‖`, or `ε ‖v‖ ≤ ‖∂u(z) v‖` for every `v`. -/
theorem exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel {A : ℝ} (hA : 1 ≤ A) :
    ∃ r₀ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ g h : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
          jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        (∀ z ∈ ball 0 1, ∀ j,
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p ∧
            jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p) →
        ∃ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 r₀,
          let u := fun y ↦ WithLp.toLp 2 fun i ↦ wirtingerDeriv
            (fun y ↦ (g y - quadraticPerturbation w y) / h y) y (EuclideanSpace.single i 1)
          δ / Real.log (1 / δ) ^ p ≤ ‖u z‖ ∨
            ∀ v, δ / Real.log (1 / δ) ^ p * ‖v‖ ≤ ‖wirtingerDeriv u z v‖ := by
  cases isEmpty_or_nonempty σ with
  | inl hσ =>
    -- in dimension zero every vector `v` vanishes
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun δ hδ _ g h _ _ ↦
      ⟨0, by simpa using hδ.le, fun z _ ↦ Or.inr fun v ↦ ?_⟩⟩
    rw [Subsingleton.elim v 0, norm_zero, mul_zero]
    exact norm_nonneg _
  | inr hσ =>
  -- the bad parameters lie near the images of the maps `badParameterMap g h a`, read on
  -- `EuclideanSpace ℂ (Fin m)`
  -- for each `a`, the domain `σ ⊕ (τ ⊕ Sym2 τ)`, `τ = {i // i ≠ a}`, has one element fewer
  -- than the parameters
  have hcard₁ (a : σ) :
      Fintype.card (σ ⊕ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) + 1 =
        Fintype.card (σ ⊕ Sym2 σ) := by
    have hn : Fintype.card σ = Fintype.card {i // i ≠ a} + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have := Fintype.card_pos_iff.2 ⟨a⟩
      omega
    simp only [Fintype.card_sum, Sym2.card, hn, Nat.choose_succ_succ' (_ + 1),
      Nat.choose_one_right]
    ring
  set m := Fintype.card (σ ⊕ Sym2 σ) - 1
  have hcard (a : σ) :
      Fintype.card (σ ⊕ ({i // i ≠ a} ⊕ Sym2 {i // i ≠ a})) = Fintype.card (Fin m) := by
    have := hcard₁ a
    rw [Fintype.card_fin]
    omega
  have hι : Fintype.card (σ ⊕ Sym2 σ) = Fintype.card (Fin m) + 1 := by
    rw [← hcard (Classical.arbitrary σ), hcard₁]
  obtain ⟨r₀, hr₀, B, hB, C, r, hr, H⟩ :=
    exists_norm_sub_badParameterMap_le_and_norm_conjWirtingerDeriv_le (σ := σ) (ρ := Fin m) hA
  have H := H fun a ↦ (Fintype.equivOfCardEq (hcard a)).symm
  extract_lets Φ S at H
  obtain ⟨hS, H⟩ := H
  have hS₀ : (⋃ a, S a).Nonempty := ⟨0, Set.mem_iUnion.2 ⟨Classical.arbitrary σ,
    by simp [S, hr₀.le, (zero_le_one.trans hB)]⟩⟩
  -- the avoidance estimate for these maps, and the choice of the constants
  obtain ⟨c, hc, δ₁, hδ₁, havoid⟩ := exists_infDist_iUnion_image_ge hι hS hS₀ hr
  set p₀ := 2 * Fintype.card (Fin m) * Fintype.card (σ ⊕ Sym2 σ)
  set K : ℝ := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have hKn : ‖((K : ℂ)⁻¹)‖ = K⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hK0.le]
  obtain ⟨δ₂, hδ₂, hsmall⟩ := exists_pos_forall_mul_div_log_pow_le (C := 2) hc hδ₁ hK p₀
  refine ⟨r₀, hr₀, p₀ + 1, Nat.succ_pos _, min δ₂ 1, by positivity,
    fun δ hδ hδδ₀ g h hgh hb ↦ ?_⟩
  obtain ⟨hδK, hL, hε⟩ := hsmall δ hδ (hδδ₀.trans_le (min_le_left _ _))
  have hδ1 : δ ≤ 1 := (hδδ₀.trans_le (min_le_right _ _)).le
  set ε := δ / Real.log (1 / δ) ^ (p₀ + 1)
  set η := c * (δ / K) / Real.log (1 / (δ / K)) ^ p₀
  have hε0 : 0 < ε := by positivity
  obtain ⟨hbad, hreg⟩ := H g h hgh
  have hreg := hreg ε hε0.le hb
  -- the avoidance estimate for the maps `K⁻¹ G_a` gives `w'`, and the perturbation is `K w'`
  set G : σ → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
    fun a ↦ ((K : ℂ)⁻¹) • fun x ↦ badParameterMap g h a (Φ a x)
  have hKC {t : ℝ} (ht : 0 ≤ t) : K⁻¹ * (C * t) ≤ t := by
    rw [inv_mul_le_iff₀ hK0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  have hGc (a : σ) (x) (hx : x ∈ thickening r (S a)) : ContDiffAt ℝ 1 (G a) x :=
    (hreg a x hx).1.const_smul ((K : ℂ)⁻¹)
  have hGn (a : σ) (x) (hx : x ∈ thickening r (S a)) : ‖G a x‖ ≤ 1 := by
    simp only [G, Pi.smul_apply]
    rw [norm_smul, hKn, inv_mul_le_iff₀ hK0, mul_one]
    exact (hreg a x hx).2.1.trans (le_max_left _ _)
  have hGd (a : σ) (x) (hx : x ∈ thickening r (S a)) (j : Fin m) :
      ‖conjWirtingerDeriv (G a) x (EuclideanSpace.single j 1)‖ ≤ η := by
    simp only [G]
    rw [conjWirtingerDeriv_const_smul, smul_apply, norm_smul, hKn]
    calc _ ≤ K⁻¹ * (C * ε) := mul_le_mul_of_nonneg_left ((hreg a x hx).2.2 j) (by positivity)
      _ ≤ ε := hKC hε0.le
      _ ≤ 2 * ε := by linarith
      _ ≤ η := hε
  obtain ⟨w', hw', hdist⟩ := havoid (δ / K) (by positivity) hδK G hGc hGn hGd
  have hKw : ‖(K : ℂ) • w'‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK0.le]
    calc K * ‖w'‖ ≤ K * (δ / K) := mul_le_mul_of_nonneg_left hw' hK0.le
      _ = δ := by field_simp
  refine ⟨(K : ℂ) • w', hKw, fun z hz ↦ ?_⟩
  set w := (K : ℂ) • w' with hw_def
  intro u
  have hu : u = quotientDel (fun y ↦ g y - quadraticPerturbation w y) h :=
    (quotientDel_def (fun y ↦ g y - quadraticPerturbation w y) h).symm
  -- at `z`, either `ε ≤ ‖u z‖`, or suppose that `‖∂u(z) v‖ < ε ‖v‖` for some `v`
  by_cases h1 : ε ≤ ‖u z‖
  · exact Or.inl h1
  refine Or.inr fun v ↦ ?_
  by_contra hv
  rw [not_le] at h1 hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  -- then `w` is within `C ε` of the image of some `G_a`, so `w'` is within `ε < η` of it
  obtain ⟨a, x, hxS, hx⟩ := hbad z hz w (hKw.trans hδ1) ε (by rw [← hu]; exact h1.le) v hv0
    (by rw [← hu]; exact hv.le)
  have h1' : η ≤ ‖G a x - w'‖ := by
    rw [← dist_eq_norm']
    exact hdist.trans (infDist_le_dist_of_mem (Set.mem_iUnion.2 ⟨a, Set.mem_image_of_mem _ hxS⟩))
  have h2' : ‖G a x - w'‖ ≤ ε := by
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    have : G a x - w' = ((K : ℂ)⁻¹) • (badParameterMap g h a (Φ a x) - w) := by
      simp only [G, Pi.smul_apply, hw_def, smul_sub, smul_smul, inv_mul_cancel₀ hKc, one_smul]
    rw [this, norm_smul, hKn, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (hKC hε0.le)
  linarith

end SymplecticGeometry

end
