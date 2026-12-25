/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.SecondDerivative
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.RCLike.OperatorNorm

/-!
# Pointwise interior `C¹` bounds for linear Cauchy–Riemann equations

We consider a map `ξ : ℂ → F` into a complex Hilbert space, smooth on an open set `U ⊆ ℂ`, with

`∂ₛξ + A(z) ∂ₜξ = f(z)`

on `U`. Here `A` is a differentiable family of real-linear operators on `F`, each within `δ` of
multiplication by `i`, with `‖DA‖ ≤ M`, and the right-hand side `f` is arbitrary. On a compact
set `K ⊆ U`, the derivative of `ξ` is bounded by `Lᵖ` norms over `U` of `ξ`, `f` and `Df`
only; no pointwise bound on `ξ` or `Dξ` enters.

## Main results

* `SymplecticGeometry.exists_eLpNorm_fderiv_le_of_forall_fderiv_add_eq`: for `1 < p < ∞`,
  `‖Dξ‖_{Lᵖ(K)} ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)})`.
* `SymplecticGeometry.exists_eLpNorm_fderiv_fderiv_apply_le_eLpNorm`: for `1 < p < ∞`, every
  directional derivative `∂ₑξ` with `‖e‖ ≤ 1` satisfies
  `‖D(∂ₑξ)‖_{Lᵖ(K)} ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`.
* `SymplecticGeometry.exists_enorm_fderiv_le_eLpNorm`: for `2 < p < ∞`, at every point `z ∈ K`,
  `‖Dξ(z)‖ ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`.
* `SymplecticGeometry.exists_eLpNorm_fderiv_fderiv_apply_preimage_sub_le_eLpNorm` and
  `SymplecticGeometry.exists_enorm_fderiv_le_eLpNorm_preimage_sub`: the second and the third
  results on the translates `(· - c) ⁻¹' K ⊆ (· - c) ⁻¹' U`, with constants that do not depend
  on `c`.
* `ContDiffAt.norm_fderiv_fderiv_le_add`: the norm of the second derivative of a map on `ℂ` is
  at most the sum of those of the derivatives of `∂ₛu` and `∂ₜu`.

The first is the interior estimate `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le`,
with no zeroth-order term, written for the equation: the operator `(∂ₛξ + A ∂ₜξ) / 2` of that
estimate is `f / 2` on `U`.

The second is Tau Ceti's `TauCeti.exists_eLpNorm_fderiv_fderiv_apply_le` with its pointwise
bound on `Dξ` replaced by `Lᵖ` norms, and its proof follows that one: the directional derivative
`∂ₑξ` solves the same equation with right-hand side `∂ₑf - (∂ₑA) ∂ₜξ`
(`TauCeti.fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq`), so the first result, applied to
`∂ₑξ` on a neighbourhood of `K`, bounds `‖D(∂ₑξ)‖_{Lᵖ}` by `‖Df‖_{Lᵖ}` and `M ‖Dξ‖_{Lᵖ}` there.
The first result again, on a larger compact set, bounds that `‖Dξ‖_{Lᵖ}`.

The third follows the last steps of Tau Ceti's `TauCeti.exists_pos_forall_equicontinuousOn_fderiv`,
with Morrey's supremum bound `TauCeti.exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv` in place of
its oscillation bound. On a ball of fixed radius about each point `z` of `K`, Morrey's bound turns
the `Lᵖ` bounds on `∂ₑξ` and `D(∂ₑξ)` into a bound on `‖∂ₑξ(z)‖` for `‖e‖ ≤ 1`, and
`ContinuousLinearMap.norm_apply_le_norm_one_add_norm_I`, for `e = 1, i`, gives one on `‖Dξ(z)‖`.

The last two are the second and the third moved to the translates of `K` and `U` by
`z ↦ z + c`, which preserves `volume`
(`MeasureTheory.MeasurePreserving.eLpNorm_comp_restrict_preimage`), so their constants are those
of the second and the third.

The regularity of `ξ` is that of the interior estimate, which asks for maps smooth on `U`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.4 (elliptic bootstrapping, as cited by Tau Ceti's
  `TauCeti.Analysis.Complex.Wirtinger.SecondDerivative`).
-/

public section

open Complex MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff

namespace SymplecticGeometry

/-- The second derivative of a map `u : ℂ → G` that is `C²` at `z` has norm at most the sum of
the norms of the derivatives of `∂ₛu` and `∂ₜu` at `z`. -/
theorem _root_.ContDiffAt.norm_fderiv_fderiv_le_add {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : ℂ → G} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ‖fderiv ℝ (fderiv ℝ u) z‖ ≤
      ‖fderiv ℝ (fun z ↦ fderiv ℝ u z 1) z‖ + ‖fderiv ℝ (fun z ↦ fderiv ℝ u z I) z‖ := by
  rw [(hu.hasFDerivAt_fderiv_apply le_rfl 1).fderiv, (hu.hasFDerivAt_fderiv_apply le_rfl I).fderiv,
    ← ContinuousLinearMap.opNorm_flip]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
  simpa using (fderiv ℝ (fderiv ℝ u) z).flip.norm_apply_le_norm_one_add_norm_I e

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Interior `Lᵖ` bound on the derivative of a solution.** For `1 < p < ∞` there is `δ > 0`
with the following property. For `U ⊆ ℂ` open and `K ⊆ U` compact there is a constant `C` such
that whenever a map `ξ` smooth on `U` solves `∂ₛξ + A(z) ∂ₜξ = f(z)` on `U`, with
`‖A z w - i w‖ ≤ δ ‖w‖` on `U`, it satisfies `‖Dξ‖_{Lᵖ(K)} ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)})`.
This is `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le`, with no zeroth-order term,
stated for the equation rather than for the operator. -/
theorem exists_eLpNorm_fderiv_le_of_forall_fderiv_add_eq {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U →
      ∃ C : ℝ≥0, ∀ (ξ f : ℂ → F) (A : ℂ → F →L[ℝ] F), ContDiffOn ℝ ∞ ξ U →
        (∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ z ∈ U, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = f z) →
        eLpNorm (fderiv ℝ ξ) p (volume.restrict K) ≤
          C * (eLpNorm ξ p (volume.restrict U) + eLpNorm f p (volume.restrict U)) := by
  obtain ⟨δ, hδ0, hδ⟩ :=
    TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le (F := F) hp hp_top
  refine ⟨δ, hδ0, fun U K hU hK hKU ↦ ?_⟩
  obtain ⟨C, hC⟩ := hδ hU hK hKU 0
  refine ⟨C, fun ξ f A hξ hAI heq ↦ ?_⟩
  have h := hC ξ A (fun _ ↦ 0) hξ hAI (fun _ _ ↦ by simp)
  simp only [IsZeroApply.zero_apply, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_comm (eLpNorm ξ _ _)]
  refine add_le_add_left ?_ _
  rw [eLpNorm_congr_ae (g := (2 : ℂ)⁻¹ • f)
    (ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦ by simp [heq z hz]),
    eLpNorm_const_smul]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← ofReal_norm, norm_inv, Complex.norm_two]
  norm_num

/-- **Interior `Lᵖ` bound on second derivatives from `Lᵖ` norms.** For `1 < p < ∞` there is
`δ > 0` with the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0` there is a
constant `C` such that whenever a map `ξ` smooth on `U` solves `∂ₛξ + A(z) ∂ₜξ = f(z)` on `U`,
with `A` differentiable on `U`, `‖A z w - i w‖ ≤ δ ‖w‖` and `‖DA‖ ≤ M` on `U`, every
directional derivative `∂ₑξ` with `‖e‖ ≤ 1` satisfies
`‖D(∂ₑξ)‖_{Lᵖ(K)} ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`. -/
theorem exists_eLpNorm_fderiv_fderiv_apply_le_eLpNorm {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ (ξ f : ℂ → F) (A : ℂ → F →L[ℝ] F), ContDiffOn ℝ ∞ ξ U →
        DifferentiableOn ℝ A U →
        (∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) → (∀ z ∈ U, ‖fderiv ℝ A z‖ ≤ M) →
        (∀ z ∈ U, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = f z) →
        ∀ e : ℂ, ‖e‖ ≤ 1 →
          eLpNorm (fderiv ℝ (fun z ↦ fderiv ℝ ξ z e)) p (volume.restrict K) ≤
            C * (eLpNorm ξ p (volume.restrict U) + eLpNorm f p (volume.restrict U) +
              eLpNorm (fderiv ℝ f) p (volume.restrict U)) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_eLpNorm_fderiv_le_of_forall_fderiv_add_eq (F := F) hp hp_top
  refine ⟨δ, hδ, fun U K hU hK hKU M ↦ ?_⟩
  -- An open neighbourhood `U₁` of `K` inside a compact set `K₁ ⊆ U`.
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K₁ := cthickening ε K
  set U₁ := thickening ε K
  have hU₁ : IsOpen U₁ := isOpen_thickening
  have hU₁K₁ : U₁ ⊆ K₁ := thickening_subset_cthickening ε K
  have hU₁U : U₁ ⊆ U := hU₁K₁.trans hεU
  obtain ⟨C₁, hC₁⟩ := hδ' hU (hK.cthickening (r := ε)) hεU
  obtain ⟨C₂, hC₂⟩ := hδ' hU₁ hK (self_subset_thickening hε K)
  refine ⟨C₂ * (1 + (M + 1) * C₁), fun ξ f A hξ hA hAI hdA heq e he ↦ ?_⟩
  set S := eLpNorm ξ p (volume.restrict U) + eLpNorm f p (volume.restrict U) +
    eLpNorm (fderiv ℝ f) p (volume.restrict U)
  have hdξc : ContinuousOn (fderiv ℝ ξ) U := hξ.continuousOn_fderiv_of_isOpen hU (by simp)
  -- The bound on `Dξ` on `U₁ ⊆ K₁`.
  have hDξ : eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁) ≤ C₁ * S :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hU₁K₁ le_rfl)).trans
      ((hC₁ ξ f A hξ hAI heq).trans (mul_le_mul_of_nonneg_left le_self_add (by positivity)))
  -- The first theorem for `∂ₑξ` on `K ⊆ U₁`, with forcing `∂ₑf - (∂ₑA) ∂ₜξ`.
  set ζ : ℂ → F := fun z ↦ fderiv ℝ ξ z e
  set g : ℂ → F := fun z ↦ fderiv ℝ f z e - fderiv ℝ A z e (fderiv ℝ ξ z I)
  have hζs : ContDiffOn ℝ ∞ ζ U₁ :=
    ((hξ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).mono hU₁U
  have hdζc : ContinuousOn (fderiv ℝ ζ) U₁ := hζs.continuousOn_fderiv_of_isOpen hU₁ (by simp)
  have heqζ : ∀ z ∈ U₁, fderiv ℝ ζ z 1 + A z (fderiv ℝ ζ z I) = g z := fun z hz ↦
    TauCeti.fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq hU (hξ.of_le (by simp)) hA heq
      (hU₁U hz) e
  have h₂ := hC₂ ζ g A hζs (fun z hz ↦ hAI z (hU₁U hz)) heqζ
  have hg : eLpNorm g p (volume.restrict U₁) ≤
      eLpNorm (fderiv ℝ f) p (volume.restrict U) +
        M * eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁) := by
    have hgm : AEStronglyMeasurable g (volume.restrict U₁) :=
      (((hdζc.clm_apply continuousOn_const).add ((hA.continuousOn.mono hU₁U).clm_apply
        (hdζc.clm_apply continuousOn_const))).aestronglyMeasurable hU₁.measurableSet).congr
          (ae_restrict_of_forall_mem hU₁.measurableSet heqζ)
    have hbound : ∀ᵐ z ∂volume.restrict U₁,
        ‖g z‖ ≤ ‖fderiv ℝ f z‖ + (M : ℝ) • ‖fderiv ℝ ξ z‖ := by
      refine ae_restrict_of_forall_mem hU₁.measurableSet fun z hz ↦ ?_
      have h2 : ‖fderiv ℝ A z e (fderiv ℝ ξ z I)‖ ≤ M * ‖fderiv ℝ ξ z‖ :=
        calc ‖fderiv ℝ A z e (fderiv ℝ ξ z I)‖
            ≤ ‖fderiv ℝ A z‖ * ‖fderiv ℝ ξ z‖ :=
              ((fderiv ℝ A z e).le_opNorm _).trans (by
                gcongr
                exacts [(fderiv ℝ A z).unit_le_opNorm e he,
                  (fderiv ℝ ξ z).unit_le_opNorm I (by simp)])
          _ ≤ M * ‖fderiv ℝ ξ z‖ := by
              gcongr
              exact hdA z (hU₁U hz)
      exact (norm_sub_le _ _).trans
        (add_le_add ((fderiv ℝ f z).unit_le_opNorm e he) (by rwa [smul_eq_mul]))
    refine (eLpNorm_mono_ae_real hgm hbound).trans ((eLpNorm_add_le hp.le).trans ?_)
    rw [← Pi.smul_def, eLpNorm_const_smul,
      eLpNorm_norm _ ((hdξc.mono hU₁U).aestronglyMeasurable hU₁.measurableSet),
      Real.eNorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine add_le_add ((eLpNorm_mono (measurable_fderiv ℝ f).norm.aestronglyMeasurable
      fun z ↦ (norm_norm _).le).trans ?_) le_rfl
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hU₁U le_rfl)
  have hζp : eLpNorm ζ p (volume.restrict U₁) ≤ eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁) :=
    eLpNorm_mono ((hdξc.mono hU₁U).clm_apply continuousOn_const |>.aestronglyMeasurable
      hU₁.measurableSet) fun z ↦ (fderiv ℝ ξ z).unit_le_opNorm e he
  calc eLpNorm (fderiv ℝ ζ) p (volume.restrict K)
      ≤ C₂ * (eLpNorm (fderiv ℝ f) p (volume.restrict U) +
          (M + 1) * eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁)) := by
        refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc _ ≤ eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁) +
              (eLpNorm (fderiv ℝ f) p (volume.restrict U) +
                M * eLpNorm (fderiv ℝ ξ) p (volume.restrict U₁)) := add_le_add hζp hg
          _ = _ := by ring
    _ ≤ C₂ * (S + (M + 1) * (C₁ * S)) := by
        gcongr
        exact le_add_self
    _ = ((C₂ * (1 + (M + 1) * C₁) : ℝ≥0) : ℝ≥0∞) * S := by push_cast; ring

/-- **Pointwise interior `C¹` bound from `Lᵖ` norms.** For `2 < p < ∞` there is `δ > 0` with
the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0` there is a constant `C`
such that whenever a map `ξ` smooth on `U` solves `∂ₛξ + A(z) ∂ₜξ = f(z)` on `U`, with `A`
differentiable on `U`, `‖A z w - i w‖ ≤ δ ‖w‖` and `‖DA‖ ≤ M` on `U`, every `z ∈ K` satisfies
`‖Dξ(z)‖ ≤ C (‖ξ‖_{Lᵖ(U)} + ‖f‖_{Lᵖ(U)} + ‖Df‖_{Lᵖ(U)})`. -/
theorem exists_enorm_fderiv_le_eLpNorm {p : ℝ≥0} (hp : 2 < p) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ (ξ f : ℂ → F) (A : ℂ → F →L[ℝ] F), ContDiffOn ℝ ∞ ξ U →
        DifferentiableOn ℝ A U →
        (∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) → (∀ z ∈ U, ‖fderiv ℝ A z‖ ≤ M) →
        (∀ z ∈ U, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = f z) →
        ∀ z ∈ K, ‖fderiv ℝ ξ z‖ₑ ≤
          C * (eLpNorm ξ p (volume.restrict U) + eLpNorm f p (volume.restrict U) +
            eLpNorm (fderiv ℝ f) p (volume.restrict U)) := by
  have hp1 : 1 < (p : ℝ≥0∞) := by exact_mod_cast one_lt_two.trans hp
  have hpn : ((Module.finrank ℝ ℂ : ℕ) : ℝ≥0) < p := by
    rwa [Complex.finrank_real_complex, Nat.cast_two]
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ :=
    exists_eLpNorm_fderiv_le_of_forall_fderiv_add_eq (F := F) hp1 ENNReal.coe_ne_top
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ :=
    exists_eLpNorm_fderiv_fderiv_apply_le_eLpNorm (F := F) hp1 ENNReal.coe_ne_top
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun U K hU hK hKU M ↦ ?_⟩
  -- Balls of radius `ρ` about the points of `K` lie in the compact set `K' ⊆ U`.
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  set K' := cthickening ρ K
  have hK'U : K' ⊆ U := (cthickening_mono (half_le_self hε.le) K).trans hεU
  have hball : ∀ z ∈ K, ball z ρ ⊆ K' := fun z hz ↦
    ball_subset_closedBall.trans (closedBall_subset_cthickening hz ρ)
  obtain ⟨C₁, hC₁⟩ := hδ₁' hU (hK.cthickening (r := ρ)) hK'U
  obtain ⟨C₂, hC₂⟩ := hδ₂' hU (hK.cthickening (r := ρ)) hK'U M
  obtain ⟨C₃, hC₃⟩ := TauCeti.exists_enorm_le_mul_eLpNorm_add_eLpNorm_fderiv (μ := volume)
    (F := F) (by exact_mod_cast hp1.le) hpn ρ (measure_ball_pos volume (0 : ℂ) hρ).ne'
  refine ⟨2 * (C₃ * (C₁ + C₂)), fun ξ f A hξ hA hAI hdA heq z hz ↦ ?_⟩
  have hAI₁ : ∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ₁ * ‖w‖ := fun z hz w ↦
    (hAI z hz w).trans (by gcongr; exact_mod_cast min_le_left _ _)
  have hAI₂ : ∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ₂ * ‖w‖ := fun z hz w ↦
    (hAI z hz w).trans (by gcongr; exact_mod_cast min_le_right _ _)
  set S := eLpNorm ξ p (volume.restrict U) + eLpNorm f p (volume.restrict U) +
    eLpNorm (fderiv ℝ f) p (volume.restrict U)
  have hDξ : eLpNorm (fderiv ℝ ξ) p (volume.restrict K') ≤ C₁ * S :=
    (hC₁ ξ f A hξ hAI₁ heq).trans (mul_le_mul_of_nonneg_left le_self_add (by positivity))
  have hdξc : ContinuousOn (fderiv ℝ ξ) U := hξ.continuousOn_fderiv_of_isOpen hU (by simp)
  -- Morrey's supremum bound on `ball z ρ` for each directional derivative `∂ₑξ`, `‖e‖ ≤ 1`.
  have hdir : ∀ e : ℂ, ‖e‖ ≤ 1 → ‖fderiv ℝ ξ z e‖ₑ ≤ C₃ * (C₁ + C₂) * S := by
    intro e he
    have hζ : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ ξ w e) (ball z ρ) :=
      ((hξ.fderiv_of_isOpen (m := 1) hU (by simp)).clm_apply contDiffOn_const)
        |>.mono ((hball z hz).trans hK'U)
    have hmor := hC₃ (ball z ρ) (fun w ↦ fderiv ℝ ξ w e) z isOpen_ball
      ((convex_ball z ρ).starConvex (mem_ball_self hρ)) hζ
      (by rw [inter_self, Measure.addHaar_ball_center volume z ρ])
    have hmono : volume.restrict (ball z ρ) ≤ volume.restrict K' :=
      Measure.restrict_mono (hball z hz) le_rfl
    refine hmor.trans ?_
    rw [mul_assoc, add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine (eLpNorm_mono_measure _ hmono).trans ((eLpNorm_mono ?_ fun w ↦ ?_).trans hDξ)
      · exact ((hdξc.mono hK'U).clm_apply continuousOn_const).aestronglyMeasurable
          (hK.cthickening (r := ρ)).measurableSet
      · exact (fderiv ℝ ξ w).unit_le_opNorm e he
    · exact (eLpNorm_mono_measure _ hmono).trans
        (hC₂ ξ f A hξ hA hAI₂ hdA heq e he)
  -- The values on `1` and `i` bound the operator norm.
  have hop : ‖fderiv ℝ ξ z‖ₑ ≤ ‖fderiv ℝ ξ z 1‖ₑ + ‖fderiv ℝ ξ z I‖ₑ := by
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_add, coe_nnNorm]
    exact (fderiv ℝ ξ z).opNorm_le_bound (by positivity)
      ((fderiv ℝ ξ z).norm_apply_le_norm_one_add_norm_I)
  calc ‖fderiv ℝ ξ z‖ₑ ≤ C₃ * (C₁ + C₂) * S + C₃ * (C₁ + C₂) * S :=
        hop.trans (add_le_add (hdir 1 (by simp)) (hdir I (by simp)))
    _ = ((2 * (C₃ * (C₁ + C₂)) : ℝ≥0) : ℝ≥0∞) * S := by push_cast; ring

/-- **Interior `Lᵖ` bound on second derivatives, uniform under translation.** For `1 < p < ∞`
there is `δ > 0` with the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0`
there is a constant `C`, the same for every `c`, such that whenever a map `ξ` smooth on the
translate `(· - c) ⁻¹' U` of `U` by `c` solves `∂ₛξ + A(z) ∂ₜξ = f(z)` there, with `A`
differentiable, `‖A z w - i w‖ ≤ δ ‖w‖` and `‖DA‖ ≤ M` on that translate, every directional
derivative `∂ₑξ` with `‖e‖ ≤ 1` satisfies
`‖D(∂ₑξ)‖_{Lᵖ(K + c)} ≤ C (‖ξ‖_{Lᵖ(U + c)} + ‖f‖_{Lᵖ(U + c)} + ‖Df‖_{Lᵖ(U + c)})`, where
`K + c = (· - c) ⁻¹' K` and `U + c = (· - c) ⁻¹' U`. This is
`exists_eLpNorm_fderiv_fderiv_apply_le_eLpNorm` on `K ⊆ U`, carried to `K + c ⊆ U + c` by the
translation `z ↦ z + c`, which preserves `volume`. -/
theorem exists_eLpNorm_fderiv_fderiv_apply_preimage_sub_le_eLpNorm {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ (c : ℂ) (ξ f : ℂ → F) (A : ℂ → F →L[ℝ] F),
        ContDiffOn ℝ ∞ ξ ((· - c) ⁻¹' U) → DifferentiableOn ℝ A ((· - c) ⁻¹' U) →
        (∀ z ∈ (· - c) ⁻¹' U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ z ∈ (· - c) ⁻¹' U, ‖fderiv ℝ A z‖ ≤ M) →
        (∀ z ∈ (· - c) ⁻¹' U, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = f z) →
        ∀ e : ℂ, ‖e‖ ≤ 1 →
          eLpNorm (fderiv ℝ (fun z ↦ fderiv ℝ ξ z e)) p (volume.restrict ((· - c) ⁻¹' K)) ≤
            C * (eLpNorm ξ p (volume.restrict ((· - c) ⁻¹' U)) +
              eLpNorm f p (volume.restrict ((· - c) ⁻¹' U)) +
              eLpNorm (fderiv ℝ f) p (volume.restrict ((· - c) ⁻¹' U))) := by
  obtain ⟨δ, hδ, h⟩ := exists_eLpNorm_fderiv_fderiv_apply_le_eLpNorm (F := F) hp hp_top
  refine ⟨δ, hδ, fun U K hU hK hKU M ↦ ?_⟩
  obtain ⟨C, hC⟩ := h hU hK hKU M
  refine ⟨C, fun c ξ f A hξ hA hAI hdA heq e he ↦ ?_⟩
  -- The translation `z ↦ z + c` carries `U` and `K` to their translates by `c`.
  have hpre : ∀ s : Set ℂ, (· + c) ⁻¹' ((· - c) ⁻¹' s) = s := fun s ↦ by ext; simp
  have hmem : ∀ z ∈ U, z + c ∈ (· - c) ⁻¹' U := fun z hz ↦ by simpa using hz
  have htr {E : Type _} [NormedAddCommGroup E] (g : ℂ → E) (s : Set ℂ) :
      eLpNorm (fun z ↦ g (z + c)) p (volume.restrict ((· + c) ⁻¹' s)) =
        eLpNorm g p (volume.restrict s) :=
    (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) _ p _
  have htrans : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z + c) U :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hξ' : ContDiffOn ℝ ∞ (fun z ↦ ξ (z + c)) U := hξ.comp htrans hmem
  have hA' : DifferentiableOn ℝ (fun z ↦ A (z + c)) U :=
    hA.comp (htrans.differentiableOn (by simp)) hmem
  have hdξ : ∀ z, fderiv ℝ (fun z ↦ ξ (z + c)) z = fderiv ℝ ξ (z + c) := fun z ↦
    fderiv_comp_add_right c
  have hdζ : fderiv ℝ (fun z ↦ fderiv ℝ (fun z ↦ ξ (z + c)) z e) =
      fun z ↦ fderiv ℝ (fun z ↦ fderiv ℝ ξ z e) (z + c) := by
    simp only [hdξ]
    exact funext fun z ↦ fderiv_comp_add_right (f := fun z ↦ fderiv ℝ ξ z e) c
  have hdf : fderiv ℝ (fun z ↦ f (z + c)) = fun z ↦ fderiv ℝ f (z + c) :=
    funext fun z ↦ fderiv_comp_add_right c
  have key := hC (fun z ↦ ξ (z + c)) (fun z ↦ f (z + c)) (fun z ↦ A (z + c)) hξ' hA'
    (fun z hz ↦ hAI _ (hmem z hz))
    (fun z hz ↦ by simpa only [fderiv_comp_add_right] using hdA _ (hmem z hz))
    (fun z hz ↦ by simpa only [hdξ] using heq _ (hmem z hz)) e he
  rw [hdζ, hdf, ← hpre K, ← hpre U, htr, htr, htr, htr] at key
  exact key

/-- **Pointwise interior `C¹` bound, uniform under translation.** For `2 < p < ∞` there is
`δ > 0` with the following property. For `U ⊆ ℂ` open, `K ⊆ U` compact and `M ≥ 0` there is a
constant `C`, the same for every `c`, such that whenever a map `ξ` smooth on the translate
`U + c = (· - c) ⁻¹' U` solves `∂ₛξ + A(z) ∂ₜξ = f(z)` there, with `A` differentiable,
`‖A z w - i w‖ ≤ δ ‖w‖` and `‖DA‖ ≤ M` on `U + c`, every `z ∈ K + c = (· - c) ⁻¹' K` satisfies
`‖Dξ(z)‖ ≤ C (‖ξ‖_{Lᵖ(U + c)} + ‖f‖_{Lᵖ(U + c)} + ‖Df‖_{Lᵖ(U + c)})`. This is
`exists_enorm_fderiv_le_eLpNorm` on `K ⊆ U`, carried to `K + c ⊆ U + c` by the translation
`z ↦ z + c`, which preserves `volume`. -/
theorem exists_enorm_fderiv_le_eLpNorm_preimage_sub {p : ℝ≥0} (hp : 2 < p) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U K : Set ℂ⦄, IsOpen U → IsCompact K → K ⊆ U → ∀ M : ℝ≥0,
      ∃ C : ℝ≥0, ∀ (c : ℂ) (ξ f : ℂ → F) (A : ℂ → F →L[ℝ] F),
        ContDiffOn ℝ ∞ ξ ((· - c) ⁻¹' U) → DifferentiableOn ℝ A ((· - c) ⁻¹' U) →
        (∀ z ∈ (· - c) ⁻¹' U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ z ∈ (· - c) ⁻¹' U, ‖fderiv ℝ A z‖ ≤ M) →
        (∀ z ∈ (· - c) ⁻¹' U, fderiv ℝ ξ z 1 + A z (fderiv ℝ ξ z I) = f z) →
        ∀ z ∈ (· - c) ⁻¹' K, ‖fderiv ℝ ξ z‖ₑ ≤
          C * (eLpNorm ξ p (volume.restrict ((· - c) ⁻¹' U)) +
            eLpNorm f p (volume.restrict ((· - c) ⁻¹' U)) +
            eLpNorm (fderiv ℝ f) p (volume.restrict ((· - c) ⁻¹' U))) := by
  obtain ⟨δ, hδ, h⟩ := exists_enorm_fderiv_le_eLpNorm (F := F) hp
  refine ⟨δ, hδ, fun U K hU hK hKU M ↦ ?_⟩
  obtain ⟨C, hC⟩ := h hU hK hKU M
  refine ⟨C, fun c ξ f A hξ hA hAI hdA heq z hz ↦ ?_⟩
  -- The translation `z ↦ z + c` carries `U` to its translate by `c`.
  have hpre : (· + c) ⁻¹' ((· - c) ⁻¹' U) = U := by ext; simp
  have hmem : ∀ z ∈ U, z + c ∈ (· - c) ⁻¹' U := fun z hz ↦ by simpa using hz
  have htr {E : Type _} [NormedAddCommGroup E] (g : ℂ → E) (s : Set ℂ) :
      eLpNorm (fun z ↦ g (z + c)) p (volume.restrict ((· + c) ⁻¹' s)) =
        eLpNorm g p (volume.restrict s) :=
    (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) _ p _
  have htrans : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z + c) U :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hξ' : ContDiffOn ℝ ∞ (fun z ↦ ξ (z + c)) U := hξ.comp htrans hmem
  have hA' : DifferentiableOn ℝ (fun z ↦ A (z + c)) U :=
    hA.comp (htrans.differentiableOn (by simp)) hmem
  have hdξ : ∀ z, fderiv ℝ (fun z ↦ ξ (z + c)) z = fderiv ℝ ξ (z + c) := fun z ↦
    fderiv_comp_add_right c
  have hdf : fderiv ℝ (fun z ↦ f (z + c)) = fun z ↦ fderiv ℝ f (z + c) :=
    funext fun z ↦ fderiv_comp_add_right c
  have key := hC (fun z ↦ ξ (z + c)) (fun z ↦ f (z + c)) (fun z ↦ A (z + c)) hξ' hA'
    (fun z hz ↦ hAI _ (hmem z hz))
    (fun z hz ↦ by simpa only [fderiv_comp_add_right] using hdA _ (hmem z hz))
    (fun z hz ↦ by simpa only [hdξ] using heq _ (hmem z hz)) (z - c) hz
  rw [hdξ, sub_add_cancel, hdf, ← hpre, htr, htr, htr] at key
  exact key

end SymplecticGeometry

end
