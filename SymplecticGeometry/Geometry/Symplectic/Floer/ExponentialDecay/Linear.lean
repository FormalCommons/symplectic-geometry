/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Analysis.ODE.VariationOfConstants
import SymplecticGeometry.Analysis.Sobolev.Circle.LinearODE.SpectralGap
import SymplecticGeometry.Analysis.Sobolev.Circle.OfContinuousMap
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Eigenmode
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.RightHandSide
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

* `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_exp_atTop`: the decay at `+∞`.
* `SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_exp_atBot`: the decay at `-∞`.

## Proof

On the slices, `∂ₛζ = -A ζ + g`, with `A = i (∂ₜ - S)` the asymptotic operator and
`‖g(s)‖ ≤ ε(s) ‖ζ(s)‖ + C e^{-ν s}` in `L²(S¹)`, `ε → 0`
(`SymplecticGeometry.Floer.exists_eventually_norm_ofContinuousMap_slice_le`). The coefficients of
the slices along an eigenbasis of `A` solve scalar equations
(`SymplecticGeometry.Floer.hasDerivAt_real_inner_inclusion_circleSobolevSlice`), and the
condition on the shifted loops leaves no eigenvalue of `A` near `[0, μ]`
(`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc`).
Variation of constants, forward for the eigenvalues above `μ` and backward from `+∞` for the
negative ones, and the absorption of the term in `ε`, give the decay
(`HilbertBasis.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner`). At `-∞` the same argument runs
in the variable `-s`: the slices then solve `∂ₛζ = A ζ - g`, the eigenvalues of `-A` are those of
`A` with the opposite sign, and the condition on `S + δ i` leaves none of them near `[0, μ]`.
No reflection of the loop is needed.

The theorems bound only `L²` norms of slices; they assume neither bounds on the derivatives of
`a` nor that `ζ` tends to zero, only that it is bounded near the end.

The method, an expansion of the slices in eigenfunctions of the asymptotic operator with the
right-hand side treated as a small perturbation, is that of Robbin–Salamon's study of the
asymptotic behaviour of holomorphic strips [RobbinSalamon2001]; Salamon's lectures
[Salamon1999] prove the exponential decay of Floer trajectories at nondegenerate ends with the
two-sided rate given by the spectral gap around `0`, by a convexity argument. Here the rate is
one-sided, the end is a half-cylinder, the coefficients converge only uniformly, and the right-hand
side is not zero but decays at the rate `ν`; the conclusion is the decay of the `L²` norms of the
slices, not a pointwise or `C^k` bound.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Topology Complex TauCeti TauCeti.Floer TauCeti.CircleSobolev
open TauCeti.StripSobolev (jet jet_apply)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The loop of a continuous map `η` of period one in `t`, at `s`, as a function of `s` with
values in `H⁰`, is continuous. -/
private theorem continuous_ofContinuousMap_liftCurry {η : ℝ × ℝ → F} (hη : Continuous η)
    (hper : ∀ s t, η (s, t + 1) = η (s, t)) :
    Continuous fun s ↦ ofContinuousMap 1 (AddCircle.liftCurry η hη hper s) :=
  (ofContinuousMap 1).continuous.comp (AddCircle.liftCurry η hη hper).continuous

/-- The squared norm in `H⁰` of a slice, bounded by `C' e^{-μ s}`, gives the bound
`C'² e^{-2 μ s}` on `∫₀¹ |ζ(s, t)|² dt`. -/
private theorem intervalIntegral_norm_sq_le_of_norm_le {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ)
    (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) {s C' r : ℝ}
    (h : ‖inclusion zero_le_one (circleSobolevSlice hζ hper s)‖ ≤ C' * Real.exp r) :
    ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ C' ^ 2 * Real.exp (2 * r) := by
  rw [← norm_inclusion_circleSobolevSlice_sq hζ hper s]
  calc _ ≤ (C' * Real.exp r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = C' ^ 2 * Real.exp (2 * r) := by rw [mul_pow, sq (Real.exp r), ← Real.exp_add, two_mul]

/-- **Decay of the slices of a solution of a linear Floer equation at `+∞`.** Let `S` be a loop
of maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, let `0 ≤ μ ≤ ν`, and suppose that for
every `δ ∈ [0, μ]` the return map of `ζ' = (S_t - δ i) ζ` over a period has no eigenvalue one.
Let `a` be a field of period one in `t` with principal part `a z (0, b, c) = b + i c`, tending to
`stationaryJetCoeff i S (0, t)` uniformly in `t ∈ [0, 1]` as `s → ∞`. If `ζ` is `C¹`, of period
one in `t`, bounded by `M` on `[s₀, ∞) × ℝ`, and `‖a z (jet ζ z)‖ ≤ C e^{-ν s}` for `s ≥ s₀`, then
`∫₀¹ |ζ(s, t)|² dt ≤ C' e^{-2 μ s}` for some `C'` and every `s ≥ s₀`.

Unlike the decay results of Robbin–Salamon and Salamon, the rate is one-sided, set by the
eigenvalues of the asymptotic operator outside `[0, μ]`, the right-hand side `a (jet ζ)` need
only decay, and the conclusion bounds the `L²` norms of the slices only. -/
theorem exists_intervalIntegral_norm_sq_le_exp_atTop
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
    exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_det 1 S hS hμ hdet
  have hηc := continuous_stationaryCylinderOperator_ofComplexModule (S := S) hζ
  have hηp := stationaryCylinderOperator_ofComplexModule_add_one (S := S) hζper
  obtain ⟨ε, -, hε, hεg⟩ := exists_eventually_norm_ofContinuousMap_slice_le
    (S := fun t : ℝ ↦ S t) (fun t ↦ by simp) hper ha hlim hζ.continuous hζper hηc hηp
    (stationaryCylinderOperator_ofComplexModule _ ζ) hC
  obtain ⟨C', hC'⟩ := b.exists_norm_le_mul_exp_of_hasDerivWithinAt_inner hc
    (fun i ↦ (hab i).2.1) hμ hμν
    (u := fun s ↦ inclusion zero_le_one (circleSobolevSlice hζ hζper s))
    ⟨M, fun s hs ↦ by
      rw [inclusion_circleSobolevSlice]
      exact norm_ofContinuousMap_le_of_forall_norm_le_const fun x ↦ by
        induction x using QuotientAddGroup.induction_on with
        | H t => simpa using hM (s, t) hs⟩
    (continuous_ofContinuousMap_liftCurry hηc hηp).aestronglyMeasurable
    (fun i s _ ↦ by
      have h := hasDerivAt_real_inner_inclusion_circleSobolevSlice S hζ hζper s hS
        (a := e i) (lam := lam i) (by rw [(hab i).1]; exact (hab i).2.2)
      rw [(hab i).1] at h
      exact h.hasDerivWithinAt)
    hε (by simpa only [inclusion_circleSobolevSlice] using hεg)
  refine ⟨C' ^ 2, fun s hs ↦ ?_⟩
  convert intervalIntegral_norm_sq_le_of_norm_le hζ hζper (hC' s hs) using 3
  ring

end SymplecticGeometry.Floer

end
