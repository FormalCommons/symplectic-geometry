/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainEstimate
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.ExhaustionCutoff
import SymplecticGeometry.Analysis.InnerProductSpace.LinearPMap.Hormander
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Closed
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# Weighted `L²` solutions of `∂̄ u = g` for one level of the exhaustion

Let `M` be a complex manifold with a Riemannian metric and its volume `μ`, `Ω ⊆ M` open, and
`T = weakDbar E Ω φ₁ φ₂`, `S = weakDbarOne E Ω φ₂ φ₃` the weak `∂̄` operators between the
weighted `L²` spaces of weights `φ₁`, `φ₂`, `φ₃` with `2 φ₂ = φ₁ + φ₃` on `Ω`. This file solves
`T u = g` with an `L²` bound, in the step of Hörmander's existence theorem that comes before the
passage to the limit along the exhaustion.

* `SymplecticGeometry.exists_weakDbar_eq_of_mem_ker_weakDbarOne`: if
  `κ ∫_Ω |F|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)` on the domains of `T†` and `S`, with `κ > 0`, then
  every `g` in the kernel of `S` with `∫_Ω |g|² e^{-φ₁} dμ < ∞` is `T u` for some `u` with
  `∫_Ω |u|² e^{-φ₁} dμ ≤ C / κ ∫_Ω |g|² e^{-φ₁} dμ`.
* `SymplecticGeometry.exists_weakDbar_eq_dbarFunction_lintegral_le`: on a domain `Ω` with compact
  closure, with `ρ` smooth near `closure Ω` and strictly plurisubharmonic on it, `ρ < c` on `Ω` and
  `ρ = c` on `frontier Ω`, there are `a > 0`, `A ≥ 0` and `C ≥ 0` such that for every level `N`
  of the exhaustion `s = -log (c - ρ)` there are weights `σ`, `χ` vanishing where `s ≤ N`, with
  `0 ≤ σ` and `2 σ ≤ χ`, for which, with `w = e^{2σ - χ}`, every `F₀` smooth near `closure Ω` and
  every `t ≥ 0` with `a t > A` give `u` in the domain of `T = weakDbar E Ω φ₁ φ₂` with
  `T u = ∂̄F₀` and `∫_Ω |u|² w e^{-tρ} dμ ≤ C / (a t - A) ∫_Ω |∂̄F₀|² w e^{-tρ} dμ`, where
  `φ₁ = t ρ + χ - 2 σ` and `φ₂ = t ρ + χ - σ`.

For the first, write `⟪g, f⟫_{φ₂} = ∫_Ω ⟪g, f⟫ e^{-φ₂} dμ` and `e^{-φ₂} = e^{-φ₁ / 2} e^{-φ₃ / 2}`;
the Cauchy–Schwarz inequality for lower integrals (`MeasureTheory.sq_lintegral_le`) and the
estimate, in which `S f = 0` for `f` in the kernel of `S`, give
`‖⟪g, f⟫_{φ₂}‖² ≤ (C / κ) (∫_Ω |g|² e^{-φ₁} dμ) ‖T† f‖²`. The kernel of `S` is closed, since `S`
is (`SymplecticGeometry.isClosed_weakDbarOne`), and contains the range of `T`
(`SymplecticGeometry.weakDbarOne_weakDbar`), so
`LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem` gives `u`.

For the second, the constants are those of the basic estimate on the domains of `T†` and `S`
(`SymplecticGeometry.exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add`) for `L = closure Ω`,
and the weights and cut-offs are those of
`SymplecticGeometry.exists_weight_cutoff_neg_log_sub`. The class of `F₀` lies in the domain of `T`
and `T` sends it to the class of `∂̄F₀` (`SymplecticGeometry.weakDbar_apply_of_contMDiffOn`), which
is the `g` of the first result; `φ₁ = 2 φ₂ - φ₃` gives `e^{-φ₁} = w e^{-tρ}`. When
`∫_Ω |∂̄F₀|² w e^{-tρ} dμ` is infinite the class of `F₀` itself is a solution, as the constant is
taken positive.

## Main results

* `SymplecticGeometry.exists_weakDbar_eq_of_mem_ker_weakDbarOne`: the solution of `T u = g` for
  `g` in the kernel of `S`, from the basic estimate.
* `SymplecticGeometry.exists_weakDbar_eq_dbarFunction_lintegral_le`: the solution of
  `∂̄ u = ∂̄ F₀` for one level of the exhaustion.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.2 and §5.2.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII,
  §6.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold InnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

section Kernel

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **Solving `∂̄ u = g` from the basic estimate.** Let `Ω` be open, `φ₁`, `φ₂`, `φ₃` weights
continuous on `Ω` with `2 φ₂ = φ₁ + φ₃` on `Ω`, `T = weakDbar E Ω φ₁ φ₂` and
`S = weakDbarOne E Ω φ₂ φ₃`. Suppose that `κ > 0` and `C ≥ 0` satisfy
`κ ∫_Ω |F|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)` for every `F` in the domains of the Hilbert adjoint
`T†` and of `S`. Then every `g` in the kernel of `S` with `∫_Ω |g|² e^{-φ₁} dμ < ∞` is `T u` for
some `u` in the domain of `T` with `∫_Ω |u|² e^{-φ₁} dμ ≤ C / κ ∫_Ω |g|² e^{-φ₁} dμ`. The
integrals are lower Lebesgue integrals for the Riemannian volume `μ`, and `|g|` is the Hermitian
Gram norm. -/
theorem exists_weakDbar_eq_of_mem_ker_weakDbarOne {Ω : Set M} (hΩ : IsOpen Ω)
    {φ₁ φ₂ φ₃ : M → ℝ} (hφ₁ : ContinuousOn φ₁ Ω) (hφ₂ : ContinuousOn φ₂ Ω)
    (hφ₃ : ContinuousOn φ₃ Ω) (hφ : ∀ x ∈ Ω, 2 * φ₂ x = φ₁ x + φ₃ x) {κ C : ℝ} (hκ : 0 < κ)
    (hC : 0 ≤ C)
    (hest : ∀ (F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂))
      (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂)).domain)
      (hS : F ∈ (weakDbarOne E Ω φ₂ φ₃).domain),
      ENNReal.ofReal κ *
          ∫⁻ x in Ω, ‖F.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal (C * (‖LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω φ₂ φ₃ ⟨F, hS⟩‖ ^ 2)))
    {g : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂)}
    (hg : g ∈ (weakDbarOne E Ω φ₂ φ₃).ker)
    (hgfin : ∫⁻ x in Ω, ‖g.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))
      ∂riemannianVolume 𝓘(ℝ, E) M ≠ (∞ : ℝ≥0∞)) :
    ∃ (u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₁))
      (hu : u ∈ (weakDbar E Ω φ₁ φ₂).domain), weakDbar E Ω φ₁ φ₂ ⟨u, hu⟩ = g ∧
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal (C / κ) *
          ∫⁻ x in Ω, ‖g.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))
            ∂riemannianVolume 𝓘(ℝ, E) M := by
  set T := weakDbar E Ω φ₁ φ₂
  set S := weakDbarOne E Ω φ₂ φ₃
  have hφ₁m : AEMeasurable φ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) := hφ₁.aemeasurable hΩ.measurableSet
  have hφ₂m : AEMeasurable φ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) := hφ₂.aemeasurable hΩ.measurableSet
  have := (LinearPMap.IsClosed.isClosed_ker (isClosed_weakDbarOne (E := E) hΩ hφ₂ hφ₃)).completeSpace_coe
  set I := ∫⁻ x in Ω, ‖g.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M
  set K := Real.sqrt (C / κ * I.toReal)
  -- The weights `e^{φ₂ - φ₁}` and `e^{φ₂ - φ₃}`, whose product is `1` on `Ω`.
  have hwm (φ : M → ℝ) (hφc : ContinuousOn φ Ω) : AEMeasurable
      (fun x ↦ ENNReal.ofReal (Real.exp (φ₂ x - φ x))) ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) :=
    ((Real.continuous_exp.comp_continuousOn (hφ₂.sub hφc)).aemeasurable
      hΩ.measurableSet).ennreal_ofReal.mono_ac weightedRestrict_absolutelyContinuous
  have hint (φ : M → ℝ) (G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold
      E M) 0 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂)) :
      ∫⁻ x, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (φ₂ x - φ x)) ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂ =
        ∫⁻ x in Ω, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [lintegral_weightedRestrict hφ₂m]
    refine setLIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have key (f : (LinearPMap.adjoint (𝕜 := ℂ) T).domain) (hf : f.1 ∈ S.ker) :
      ‖⟪g, f.1⟫_ℂ‖ ≤ K * ‖LinearPMap.adjoint (𝕜 := ℂ) T f‖ := by
    obtain ⟨f', hff', hf'0⟩ := LinearPMap.mem_ker_iff.1 hf
    have hS : f.1 ∈ S.domain := hff' ▸ f'.2
    have hS0 : S ⟨f, hS⟩ = 0 := by
      convert hf'0
    set Y := ‖LinearPMap.adjoint (𝕜 := ℂ) T f‖
    -- The estimate for `f`, in which `S f = 0`.
    have hJ : ∫⁻ x in Ω, ‖f.1.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x)) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal (C / κ * Y ^ 2) := by
      have h := hest f f.2 hS
      rw [hS0, norm_zero] at h
      calc _ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ *
            ∫⁻ x in Ω, ‖f.1.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x)) ∂riemannianVolume 𝓘(ℝ, E) M) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (C * (Y ^ 2 + 0 ^ 2)) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le)]
            congr 1
            ring
    -- Cauchy–Schwarz for the weighted measure of weight `φ₂`.
    have hCS : ‖⟪g, f.1⟫_ℂ‖ₑ ^ 2 ≤ I * ENNReal.ofReal (C / κ * Y ^ 2) := by
      have h1 : ‖⟪g, f.1⟫_ℂ‖ₑ ≤
          ∫⁻ x, ‖g.val x‖ₑ * ‖f.1.val x‖ₑ ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂ := by
        rw [Submodule.coe_inner, LpSection.inner_def]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)
      have hm (G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
          ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂)) (φ : M → ℝ) (hφc : ContinuousOn φ Ω) :
          AEMeasurable (fun x ↦ ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (φ₂ x - φ x)))
            ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) := by
        simp_rw [← ofReal_norm]
        exact (G.val.aestronglyMeasurable_norm.aemeasurable.ennreal_ofReal.pow_const 2).mul
          (hwm φ hφc)
      have h2 := sq_lintegral_le (h := fun x ↦ ‖g.val x‖ₑ * ‖f.1.val x‖ₑ) (hm g φ₁ hφ₁)
        (hm f φ₃ hφ₃) ((ae_weightedRestrict_mem hΩ.measurableSet).mono fun x hx ↦ by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show φ₂ x - φ₁ x + (φ₂ x - φ₃ x) = 0 by linarith [hφ x hx], Real.exp_zero,
            ENNReal.ofReal_one, mul_one, mul_pow])
      rw [hint φ₁ g, hint φ₃ f] at h2
      calc _ ≤ (∫⁻ x, ‖g.val x‖ₑ * ‖f.1.val x‖ₑ ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) ^ 2 := by gcongr
        _ ≤ _ := h2.trans (by gcongr)
    have hK : 0 ≤ K * Y := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 <|
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine hCS.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (div_nonneg hC hκ.le) ENNReal.toReal_nonneg)]
    conv_lhs => rw [← ENNReal.ofReal_toReal hgfin]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    ring
  have hP : S.ker.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hTc := isClosed_weakDbar (E := E) hΩ hφ₁ hφ₂
  have hd := dense_domain_weakDbar (E := E) hΩ hφ₁ hφ₂
  have hV := weakDbarOne_weakDbar (E := E) (ψ₃ := φ₃) hΩ hφ₁m hφ₂m
  obtain ⟨u, hu, hnorm⟩ := LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem
    (T := T) (V := S.ker) hTc hd hV (Real.sqrt_nonneg _) hg key
  refine ⟨u, u.2, hu, ?_⟩
  have hu2 : ∫⁻ x in Ω, ‖u.1 x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M = ‖u.1‖ₑ ^ 2 := by
    rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
      lintegral_weightedRestrict hφ₁m]
    simp only [mul_comm]
  rw [hu2]
  calc ‖u.1‖ₑ ^ 2 ≤ ENNReal.ofReal K ^ 2 := by
        rw [← ofReal_norm]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg (div_nonneg hC hκ.le) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hgfin]

end Kernel

end SymplecticGeometry

end
