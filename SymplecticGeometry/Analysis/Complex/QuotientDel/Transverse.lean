/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Avoidance
import SymplecticGeometry.Analysis.Complex.QuotientDel.NearImage
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Data.Sym.Card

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
`SymplecticGeometry.exists_norm_le_lt_infDist_iUnion_image_of_norm_le`.

## Main results

* `SymplecticGeometry.exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel`: the
  estimate.
* `SymplecticGeometry.exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel_ball`: the
  same estimate with the hypotheses asked on a ball of radius `R ≤ 1` and the conclusion on the
  closed ball of radius `R * r₀`.

## Implementation notes

By `SymplecticGeometry.exists_norm_sub_badParameterMap_le_and_norm_conjWirtingerDeriv_le`, the
parameters `w` for which both `‖u z‖` and `‖∂u(z) v‖ / ‖v‖` are below `θ` at some `z` lie within
`C * θ` of the images of compact sets under finitely many approximately holomorphic maps
`badParameterMap g h a`, one for each `a : σ`, read on `EuclideanSpace ℂ (Fin m)` for
`m = card (σ ⊕ Sym2 σ) - 1`: one complex dimension fewer than the parameters. The avoidance
estimate for maps bounded by a constant,
`SymplecticGeometry.exists_norm_le_lt_infDist_iUnion_image_of_norm_le`, applied to these maps
with the constant `C`, gives `w` with `‖w‖ ≤ δ` at distance more than `C ε` from their images.

The form on a ball of radius `R` applies the estimate to `g (R • ·)` and `h (R • ·)` with
`R ^ 2 * δ` in place of `δ`, and reads the parameter it gives through
`SymplecticGeometry.quadraticPerturbationDilate R⁻¹`. The dilation multiplies `\bar∂` and the
vector `u` by `R` and the derivative of `u` by `R ^ 2`
(`TauCeti.conjWirtingerDeriv_comp_smul`, `TauCeti.wirtingerDeriv_comp_smul`), and raising the
exponent by one absorbs these powers of `R` once `δ` is small.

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
    rw [Fintype.card_sum (α := σ), Fintype.card_sum (α := σ),
      ← Fintype.card_sum_sym2_subtype_ne_add_one a, add_assoc]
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
  -- the avoidance estimate, rescaled, for the maps `G_a = badParameterMap g h a ∘ Φ a`
  obtain ⟨p, hp, δ₀, hδ₀, hδ₀1, havoid⟩ :=
    exists_norm_le_lt_infDist_iUnion_image_of_norm_le hι hS hS₀ hr C
  refine ⟨r₀, hr₀, p, hp, δ₀, hδ₀, fun δ hδ hδδ₀ g h hgh hb ↦ ?_⟩
  have hδ1 : δ < 1 := hδδ₀.trans_le hδ₀1
  obtain ⟨hL, havoid⟩ := havoid δ hδ hδδ₀
  set ε := δ / Real.log (1 / δ) ^ p
  have hε0 : 0 < ε := div_pos hδ (pow_pos hL _)
  obtain ⟨hbad, hreg⟩ := H g h hgh
  have hreg := hreg ε hε0.le hb
  obtain ⟨w, hw, hdist⟩ := havoid (fun a x ↦ badParameterMap g h a (Φ a x))
    (fun a x hx ↦ (hreg a x hx).1)
    (fun a x hx ↦ (hreg a x hx).2.1) (fun a x hx ↦ (hreg a x hx).2.2)
  refine ⟨w, hw, fun z hz ↦ ?_⟩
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
  -- then `w` is within `C ε` of the image of some `G_a`, against the choice of `w`
  obtain ⟨a, x, hxS, hx⟩ := hbad z hz w (hw.trans hδ1.le) ε (by rw [← hu]; exact h1.le) v hv0
    (by rw [← hu]; exact hv.le)
  have := hdist.trans_le (infDist_le_dist_of_mem
    (Set.mem_iUnion.2 ⟨a, Set.mem_image_of_mem _ hxS⟩))
  rw [dist_eq_norm] at this
  linarith

/-- **Quantitative transversality for the derivative of a quotient, on a ball of radius `R`.**
The form of `exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel` for `0 < R ≤ 1` with
the hypotheses on `g` and `h` asked only on the ball of radius `R` and the conclusion holding on
the closed ball of radius `R * r₀`. The radius `r₀` and the exponent `p` depend only on `A` and
`card σ`, the threshold `δ₀` also on `R`. -/
theorem exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel_ball {A R : ℝ} (hA : 1 ≤ A)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ r₀ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ g h : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 R, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
          jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        (∀ z ∈ ball 0 R, ∀ j,
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p ∧
            jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p) →
        ∃ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 (R * r₀),
          let u := fun y ↦ WithLp.toLp 2 fun i ↦ wirtingerDeriv
            (fun y ↦ (g y - quadraticPerturbation w y) / h y) y (EuclideanSpace.single i 1)
          δ / Real.log (1 / δ) ^ p ≤ ‖u z‖ ∨
            ∀ v, δ / Real.log (1 / δ) ^ p * ‖v‖ ≤ ‖wirtingerDeriv u z v‖ := by
  obtain ⟨r₀, hr₀, p, -, δ₁, hδ₁, H⟩ :=
    exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel (σ := σ) hA
  set M := max (Real.log (1 / R ^ 2)) (2 ^ p / R ^ 2)
  refine ⟨r₀, hr₀, p + 1, p.succ_pos, min δ₁ (Real.exp (-M)), lt_min hδ₁ (Real.exp_pos _),
    fun δ hδ hδδ₀ g h hgh hb ↦ ?_⟩
  -- the threshold `δ₀` makes `L = log (1 / δ)` larger than `M`
  set L := Real.log (1 / δ)
  have hLM : M < L := by
    have := Real.log_lt_log hδ (hδδ₀.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    have hLδ : L = -Real.log δ := by simp only [L, one_div, Real.log_inv]
    linarith
  have hM₁ : Real.log (1 / R ^ 2) ≤ M := le_max_left _ _
  have hM₂ : 2 ^ p / R ^ 2 ≤ M := le_max_right _ _
  have hlogR : 0 ≤ Real.log (1 / R ^ 2) :=
    Real.log_nonneg (one_le_one_div (by positivity) (pow_le_one₀ hR.le hR1))
  have hL : 0 < L := hlogR.trans_lt (hM₁.trans_lt hLM)
  -- apply the estimate on the unit ball with `δ' = R ^ 2 * δ`
  set δ' := R ^ 2 * δ
  have hδ' : 0 < δ' := by positivity
  have hδ'δ : δ' ≤ δ := mul_le_of_le_one_left hδ.le (pow_le_one₀ hR.le hR1)
  have hlog' : Real.log (1 / δ') = Real.log (1 / R ^ 2) + L := by
    rw [show 1 / δ' = 1 / R ^ 2 * (1 / δ) by simp [δ', mul_comm], Real.log_mul (by positivity)
      (by positivity)]
  set ε := δ / L ^ (p + 1)
  set ε' := δ' / Real.log (1 / δ') ^ p
  have hε : 0 ≤ ε := by positivity
  have hεε' : ε ≤ ε' := by
    have h2p : 2 ^ p ≤ R ^ 2 * L := by
      rw [div_le_iff₀ (by positivity)] at hM₂
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (pow_pos (by rw [hlog']; linarith) _)]
    calc δ * Real.log (1 / δ') ^ p ≤ δ * (2 * L) ^ p := by
          gcongr
          · rw [hlog']; linarith
          · rw [hlog']; linarith
      _ = δ * 2 ^ p * L ^ p := by ring
      _ ≤ δ * (R ^ 2 * L) * L ^ p := by gcongr
      _ = δ' * L ^ (p + 1) := by ring
  -- the rescaled functions `g (R • ·)` and `h (R • ·)`
  have hRn : ‖R‖ ≤ 1 := by rwa [Real.norm_of_nonneg hR.le]
  have hball {y : EuclideanSpace ℂ σ} (hy : y ∈ ball 0 1) : R • y ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith [norm_nonneg y]
  have hsmul (y : EuclideanSpace ℂ σ) : (R : ℂ) • y = R • y := Complex.coe_smul R y
  have hcw (f : EuclideanSpace ℂ σ → ℂ) (y : EuclideanSpace ℂ σ) :
      conjWirtingerDeriv (fun y ↦ f (R • y)) y = (R : ℂ) • conjWirtingerDeriv f (R • y) := by
    simpa [hsmul] using conjWirtingerDeriv_comp_smul f (R : ℂ) y
  have hjet (f : EuclideanSpace ℂ σ → ℂ) (y : EuclideanSpace ℂ σ) (j : σ)
      (hf : jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) (R • y) ≤
        ε) :
      jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv (fun y ↦ f (R • y)) y
        (EuclideanSpace.single j 1)) y ≤ ε' := by
    have he : (fun y ↦ conjWirtingerDeriv (fun y ↦ f (R • y)) y (EuclideanSpace.single j 1)) =
        (R : ℂ) • fun y ↦ conjWirtingerDeriv f (R • y) (EuclideanSpace.single j 1) := by
      funext y
      simp [hcw]
    rw [he, jetNormAt_smul, Complex.norm_real]
    calc _ ≤ ‖R‖ * ε := by
          gcongr
          exact (jetNormAt_comp_const_smul_le 2
            (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) hRn y).trans hf
      _ ≤ 1 * ε := by gcongr
      _ ≤ ε' := by rwa [one_mul]
  obtain ⟨w', hw', hu'⟩ := H δ' hδ' (hδ'δ.trans_lt (hδδ₀.trans_le (min_le_left _ _)))
    (fun y ↦ g (R • y)) (fun y ↦ h (R • y))
    (fun y hy ↦ by
      obtain ⟨hg, hh, hgA, hhA, hhb⟩ := hgh _ (hball hy)
      exact ⟨hg.comp y (contDiff_const_smul R).contDiffAt,
        hh.comp y (contDiff_const_smul R).contDiffAt,
        (jetNormAt_comp_const_smul_le 3 g hRn y).trans hgA,
        (jetNormAt_comp_const_smul_le 3 h hRn y).trans hhA, hhb⟩)
    (fun y hy j ↦ ⟨hjet g y j (hb _ (hball hy) j).1, hjet h y j (hb _ (hball hy) j).2⟩)
  -- the parameter `w'` read before the dilation by `R⁻¹`
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnR : ‖(R : ℂ)⁻¹‖ = R⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine ⟨quadraticPerturbationDilate (R : ℂ)⁻¹ w', ?_, fun z hz ↦ ?_⟩
  · refine (norm_quadraticPerturbationDilate_le (by rw [hnR]; exact one_le_inv₀ hR |>.2 hR1)
      w').trans ?_
    rw [hnR]
    calc R⁻¹ ^ 2 * ‖w'‖ ≤ R⁻¹ ^ 2 * δ' := by gcongr
      _ = δ := by rw [show δ' = R ^ 2 * δ from rfl]; field_simp
  intro u
  set w := quadraticPerturbationDilate (R : ℂ)⁻¹ w'
  set f := fun y ↦ (g y - quadraticPerturbation w y) / h y
  -- the quotient of the rescaled functions is the rescaled quotient
  have hf : (fun y ↦ (g (R • y) - quadraticPerturbation w' y) / h (R • y)) =
      fun y ↦ f (R • y) := by
    funext y
    simp only [f, w, quadraticPerturbation_quadraticPerturbationDilate, ← hsmul, smul_smul,
      inv_mul_cancel₀ hR0, one_smul]
  have hu'eq : (fun y ↦ WithLp.toLp 2 fun i ↦ wirtingerDeriv
      (fun y ↦ (g (R • y) - quadraticPerturbation w' y) / h (R • y)) y
        (EuclideanSpace.single i 1)) = (R : ℂ) • fun y ↦ u (R • y) := by
    funext y
    rw [hf]
    ext i
    simpa [hsmul, u] using congr($(wirtingerDeriv_comp_smul f (R : ℂ) y)
      (EuclideanSpace.single i 1))
  have hdu (y : EuclideanSpace ℂ σ) : wirtingerDeriv ((R : ℂ) • fun y ↦ u (R • y)) y =
      (R : ℂ) • (R : ℂ) • wirtingerDeriv u (R • y) := by
    rw [wirtingerDeriv_const_smul]
    congr 1
    simpa only [hsmul] using wirtingerDeriv_comp_smul u (R : ℂ) y
  -- the point `y = R⁻¹ • z` of the closed ball of radius `r₀`
  set y := R⁻¹ • z
  have hy : y ∈ closedBall 0 r₀ := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR]
    exact hz
  have hRy : R • y = z := smul_inv_smul₀ hR.ne' z
  have key := hu' y hy
  simp only [hu'eq, congrFun hu'eq y, hdu, hRy, Pi.smul_apply, norm_smul, smul_apply,
    Complex.norm_real, Real.norm_of_nonneg hR.le] at key
  rcases key with h1 | h2
  · refine Or.inl (hεε'.trans (h1.trans ?_))
    exact mul_le_of_le_one_left (norm_nonneg _) hR1
  · refine Or.inr fun v ↦
      (mul_le_mul_of_nonneg_right hεε' (norm_nonneg v)).trans ((h2 v).trans ?_)
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)

end SymplecticGeometry

end
