/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Analysis.ODE.ReturnMap
import SymplecticGeometry.Analysis.ODE.VariationOfConstants
import SymplecticGeometry.Analysis.Sobolev.Circle.LinearODE.SpectralGap
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Eigenmode
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.RightHandSide
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Slice
import SymplecticGeometry.Geometry.Symplectic.Floer.Sobolev.Stationary

/-!
# Decay of the slices of a solution of a linear Floer equation at a nondegenerate end

Let `F` be a finite-dimensional complex inner product space, `S` a loop of infinitesimally
symplectic maps of `F`, and `a` a field `ℝ × ℝ → F × F × F →L[ℝ] F` of period one in `t` with
principal part `(0, b, c) ↦ b + i c`, which tends uniformly in `t` to Tau Ceti's stationary
operator `TauCeti.Floer.stationaryJetCoeff` of `S`, `(v, v_s, v_t) ↦ v_s + i (v_t - S_t v)`, at an
end of the cylinder. Take `ζ` of class `C¹` and `1`-periodic in `t`, bounded near the end, with
`‖a z (jet ζ z)‖ ≤ C e^{-ν |s|}` there. If the shifted loops `S ∓ δ i`, for every `δ ∈ [0, μ]`,
have return maps without eigenvalue one, and `0 ≤ μ ≤ ν`, then the `L²` norms of the slices of
`ζ` decay at the rate `μ`: `∫₀¹ |ζ(s, t)|² dt ≤ C' e^{-2 μ |s|}` near the end.

## Main results

* `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop`: the decay at `+∞`.
* `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atBot`: the decay at `-∞`.

## Proof

On the slices, `∂ₛζ = -A ζ + g`, with `A = i (∂ₜ - S)` the asymptotic operator and
`‖g(s)‖ ≤ ε(s) ‖ζ(s)‖ + C e^{-ν s}` in `L²(S¹)`, `ε → 0`
(`SymplecticGeometry.Floer.exists_eventually_norm_ofContinuousMap_slice_le`). The coefficients of
the slices along an eigenbasis of `A` solve scalar equations
(`SymplecticGeometry.Floer.hasDerivAt_real_inner_inclusion_circleSobolevSlice`), and the
condition on the shifted loops leaves no eigenvalue of `A` near `[0, μ]`
(`TauCeti.CircleSobolev.`
`exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate`).
Variation of constants, forward for the eigenvalues above `μ` and backward from `+∞` for the
negative ones, and the absorption of the term in `ε`, give the decay
(`HilbertBasis.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner`). At `-∞` the bound on `g` holds
along `atBot`, and the same argument runs in the variable `-s`: the slices then solve
`∂ₛζ = A ζ - g`, the eigenvalues of `-A` are those of `A` with the opposite sign, and the
condition on `S + δ i` leaves none of them near `[0, μ]`
(`TauCeti.CircleSobolev.`
`exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_isNondegenerate`).
No reflection of the loop is needed.

The theorems bound only `L²` norms of slices; they assume neither bounds on the derivatives of
`a` nor that `ζ` tends to zero, only that it is bounded near the end.

These theorems are linear versions, for the `L²` norms of the slices, of the exponential decay
results for holomorphic strips and Floer trajectories of Robbin–Salamon [RobbinSalamon2001] and
of Salamon's lectures [Salamon1999]. They were not compared with the statements or proofs of
those sources.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Topology Complex TauCeti TauCeti.Floer TauCeti.CircleSobolev
open TauCeti.StripSobolev (jet)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- **Decay of the slices of a solution of a linear Floer equation at `+∞`.** Let `S` be a loop
of maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, let `0 ≤ μ ≤ ν`, and suppose that for
every `δ ∈ [0, μ]` the return map of `ζ' = (S_t - δ i) ζ` over a period has no eigenvalue one.
Let `a` be a field of period one in `t` with principal part `a z (0, b, c) = b + i c`, tending to
`stationaryJetCoeff i S (0, t)` uniformly in `t ∈ [0, 1]` as `s → ∞`. If `ζ` is `C¹`, of period
one in `t`, bounded by `M` on `[s₀, ∞) × ℝ`, and `‖a z (jet ζ z)‖ ≤ C e^{-ν s}` for `s ≥ s₀`, then
`∫₀¹ |ζ(s, t)|² dt ≤ C' e^{-2 μ s}` for some `C'` and every `s ≥ s₀`. -/
theorem exists_intervalIntegral_norm_sq_le_mul_exp_atTop
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atTop (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1)) :
    ∃ C', ∀ s ≥ s₀, ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ C' * Real.exp (-2 * μ * s) := by
  obtain ⟨ι, b, e, lam, c, hc, hab⟩ :=
    exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate 1 S hS le_rfl
      hμ fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ)
  have hηc := continuous_stationaryCylinderOperator_ofComplexModule (S := S) hζ
  have hηp := stationaryCylinderOperator_ofComplexModule_add_one (S := S) hζper
  obtain ⟨ε, -, hε, hεg⟩ := exists_eventually_norm_ofContinuousMap_slice_le
    (S := fun t : ℝ ↦ S t) (fun t ↦ by simp) hper ha hlim hζ.continuous hζper hηc hηp
    (stationaryCylinderOperator_ofComplexModule _ ζ) (r := fun s ↦ C * Real.exp (-ν * s))
    ((eventually_ge_atTop s₀).mono fun s hs t ↦ hC (s, t) hs)
  obtain ⟨C', hC'⟩ := b.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner hc
    (fun i ↦ (hab i).2.1.imp_left fun h ↦ by rwa [zero_sub] at h) hμν
    (u := fun s ↦ inclusion zero_le_one (circleSobolevSlice hζ hζper s))
    (g := fun s ↦ ofContinuousMap 1 (AddCircle.liftCurry _ hηc hηp s))
    ⟨M, fun s hs ↦ norm_inclusion_circleSobolevSlice_le hζ hζper s fun t ↦ hM (s, t) hs⟩
    ((ofContinuousMap 1).continuous.comp
      (AddCircle.liftCurry _ hηc hηp).continuous).aestronglyMeasurable
    (fun i s _ ↦ by
      have h := hasDerivAt_real_inner_inclusion_circleSobolevSlice S hζ hζper s hS
        (a := e i) (lam := lam i) (by rw [(hab i).1]; exact (hab i).2.2)
      rw [(hab i).1] at h
      exact h.hasDerivWithinAt)
    hε (by simpa only [inclusion_circleSobolevSlice] using hεg)
  refine ⟨C' ^ 2, fun s hs ↦ ?_⟩
  refine (intervalIntegral_norm_sq_le_of_norm_inclusion_circleSobolevSlice_le hζ hζper s
    (hC' s hs)).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  ring_nf

/-- **Decay of the slices of a solution of a linear Floer equation at `-∞`.** Let `S` be a loop
of maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, let `0 ≤ μ ≤ ν`, and suppose that for
every `δ ∈ [0, μ]` the return map of `ζ' = (S_t + δ i) ζ` over a period has no eigenvalue one.
Let `a` be a field of period one in `t` with principal part `a z (0, b, c) = b + i c`, tending to
`stationaryJetCoeff i S (0, t)` uniformly in `t ∈ [0, 1]` as `s → -∞`. If `ζ` is `C¹`, of period
one in `t`, bounded by `M` on `(-∞, s₀] × ℝ`, and `‖a z (jet ζ z)‖ ≤ C e^{ν s}` for `s ≤ s₀`, then
`∫₀¹ |ζ(s, t)|² dt ≤ C' e^{2 μ s}` for some `C'` and every `s ≤ s₀`. -/
theorem exists_intervalIntegral_norm_sq_le_mul_exp_atBot
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ ν : ℝ} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν)
    (hdet : ∀ δ ∈ Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) 1) : F →ₗ[ℝ] F)) ≠ 0)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) (0, t)) atBot (Icc 0 1))
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    {s₀ M C : ℝ} (hM : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖ζ z‖ ≤ M)
    (hC : ∀ z : ℝ × ℝ, z.1 ≤ s₀ → ‖a z (jet ζ z)‖ ≤ C * Real.exp (ν * z.1)) :
    ∃ C', ∀ s ≤ s₀, ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ C' * Real.exp (2 * μ * s) := by
  obtain ⟨ι, b, e, lam, c, hc, hab⟩ :=
    exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_isNondegenerate 1 S hS
      hμ fun δ hδ ↦ isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.2 (hdet δ hδ)
  have hηc := continuous_stationaryCylinderOperator_ofComplexModule (S := S) hζ
  have hηp := stationaryCylinderOperator_ofComplexModule_add_one (S := S) hζper
  obtain ⟨ε, -, hε, hεg⟩ := exists_eventually_norm_ofContinuousMap_slice_le
    (S := fun t : ℝ ↦ S t) (fun t ↦ by simp) hper ha hlim hζ.continuous hζper hηc hηp
    (stationaryCylinderOperator_ofComplexModule _ ζ) (r := fun s ↦ C * Real.exp (ν * s))
    ((eventually_le_atBot s₀).mono fun s hs t ↦ hC (s, t) hs)
  -- In the variable `-s`, the slices solve `∂ₛζ = A ζ - g`, a diagonal system with the
  -- eigenvalues `-λ i`, which avoid `(-c, μ + c)`.
  obtain ⟨C', hC'⟩ := b.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner hc
    (lam := fun i ↦ -lam i) (s₀ := -s₀)
    (fun i ↦ ((hab i).2.1.imp (fun h ↦ by linarith) (fun h ↦ by linarith)).symm) hμν
    (u := fun s ↦ inclusion zero_le_one (circleSobolevSlice hζ hζper (-s)))
    (g := fun s ↦ -ofContinuousMap 1 (AddCircle.liftCurry _ hηc hηp (-s)))
    ⟨M, fun s hs ↦ norm_inclusion_circleSobolevSlice_le hζ hζper (-s) fun t ↦
      hM (-s, t) (by dsimp only; linarith [mem_Ici.1 hs])⟩
    (((ofContinuousMap 1).continuous.comp
      (AddCircle.liftCurry _ hηc hηp).continuous).comp continuous_neg).neg.aestronglyMeasurable
    (fun i s _ ↦ by
      have h := hasDerivAt_real_inner_inclusion_circleSobolevSlice S hζ hζper (-s) hS
        (a := e i) (lam := lam i) (by rw [(hab i).1]; exact (hab i).2.2)
      rw [(hab i).1] at h
      refine ((h.comp s (hasDerivAt_neg s)).congr_deriv ?_).hasDerivWithinAt
      rw [inner_neg_right]
      ring)
    (ε := fun s ↦ ε (-s)) (hε.comp tendsto_neg_atTop_atBot)
    (by
      filter_upwards [tendsto_neg_atTop_atBot.eventually hεg] with s hs
      simpa only [norm_neg, inclusion_circleSobolevSlice, neg_mul, mul_neg] using hs)
  refine ⟨C' ^ 2, fun s hs ↦ ?_⟩
  have h := hC' (-s) (by linarith)
  simp only [neg_neg] at h
  refine (intervalIntegral_norm_sq_le_of_norm_inclusion_circleSobolevSlice_le hζ hζper s
    h).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  ring_nf

end SymplecticGeometry.Floer

end
