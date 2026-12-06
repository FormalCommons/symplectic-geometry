/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.DomainEstimate
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.ExhaustionCutoff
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
  have hφ₁m : AEMeasurable φ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₁.aemeasurable hΩ.measurableSet
  have hφ₂m : AEMeasurable φ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₂.aemeasurable hΩ.measurableSet
  have :=
    (LinearPMap.IsClosed.isClosed_ker (isClosed_weakDbarOne (E := E) hΩ hφ₂ hφ₃)).completeSpace_coe
  set I := ∫⁻ x in Ω, ‖g.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))
    ∂riemannianVolume 𝓘(ℝ, E) M
  set K := Real.sqrt (C / κ * I.toReal)
  -- The weights `e^{φ₂ - φ₁}` and `e^{φ₂ - φ₃}`, whose product is `1` on `Ω`.
  have hwm (φ : M → ℝ) (hφc : ContinuousOn φ Ω) : AEMeasurable
      (fun x ↦ ENNReal.ofReal (Real.exp (φ₂ x - φ x)))
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) :=
    ((Real.continuous_exp.comp_continuousOn (hφ₂.sub hφc)).aemeasurable
      hΩ.measurableSet).ennreal_ofReal.mono_ac weightedRestrict_absolutelyContinuous
  have hint (φ : M → ℝ) (G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold
      E M) 0 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂)) :
      ∫⁻ x, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (φ₂ x - φ x))
          ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂ =
        ∫⁻ x in Ω, ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))
          ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [lintegral_weightedRestrict hφ₂m]
    refine setLIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have key (f : (LinearPMap.adjoint (𝕜 := ℂ) T).domain) (hf : f.val ∈ S.ker) :
      ‖⟪g, f.val⟫_ℂ‖ ≤ K * ‖LinearPMap.adjoint (𝕜 := ℂ) T f‖ := by
    obtain ⟨f', hff', hf'0⟩ := LinearPMap.mem_ker_iff.1 hf
    have hS : f.val ∈ S.domain := hff' ▸ f'.property
    have hS0 : S ⟨f, hS⟩ = 0 := by
      convert hf'0
    set Y := ‖LinearPMap.adjoint (𝕜 := ℂ) T f‖
    -- The estimate for `f`, in which `S f = 0`.
    have hJ : ∫⁻ x in Ω, ‖f.val.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x))
        ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal (C / κ * Y ^ 2) := by
      have h := hest f f.property hS
      rw [hS0, norm_zero] at h
      calc _ = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ *
            ∫⁻ x in Ω, ‖f.val.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x))
              ∂riemannianVolume 𝓘(ℝ, E) M) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (C * (Y ^ 2 + 0 ^ 2)) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le)]
            congr 1
            ring
    -- Cauchy–Schwarz for the weighted measure of weight `φ₂`.
    have hCS : ‖⟪g, f.val⟫_ℂ‖ₑ ^ 2 ≤ I * ENNReal.ofReal (C / κ * Y ^ 2) := by
      have h1 : ‖⟪g, f.val⟫_ℂ‖ₑ ≤
          ∫⁻ x, ‖g.val x‖ₑ * ‖f.val.val x‖ₑ
            ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂ := by
        rw [Submodule.coe_inner, LpSection.inner_def]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)
      have hm (G : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
          ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂)) (φ : M → ℝ)
          (hφc : ContinuousOn φ Ω) :
          AEMeasurable (fun x ↦ ‖G.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (φ₂ x - φ x)))
            ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) := by
        simp_rw [← ofReal_norm]
        exact (G.val.aestronglyMeasurable_norm.aemeasurable.ennreal_ofReal.pow_const 2).mul
          (hwm φ hφc)
      have h2 := sq_lintegral_le (h := fun x ↦ ‖g.val x‖ₑ * ‖f.val.val x‖ₑ) (hm g φ₁ hφ₁)
        (hm f φ₃ hφ₃) ((ae_weightedRestrict_mem hΩ.measurableSet).mono fun x hx ↦ by
          rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show φ₂ x - φ₁ x + (φ₂ x - φ₃ x) = 0 by linarith [hφ x hx], Real.exp_zero,
            ENNReal.ofReal_one, mul_one, mul_pow])
      rw [hint φ₁ g, hint φ₃ f] at h2
      calc _ ≤ (∫⁻ x, ‖g.val x‖ₑ * ‖f.val.val x‖ₑ
            ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂) ^ 2 := by gcongr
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
  refine ⟨u, u.property, hu, ?_⟩
  have hu2 : ∫⁻ x in Ω, ‖u.val x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M = ‖u.val‖ₑ ^ 2 := by
    rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
      lintegral_weightedRestrict hφ₁m]
    simp only [mul_comm]
  rw [hu2]
  calc ‖u.val‖ₑ ^ 2 ≤ ENNReal.ofReal K ^ 2 := by
        rw [← ofReal_norm]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg (div_nonneg hC hκ.le) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hgfin]

end Kernel
section Level

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/DomainEstimate.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **The weighted `L²` solution of `∂̄ u = ∂̄ F₀` for one level of the exhaustion.** Let `M` be
a complex manifold with a smooth Riemannian metric and its volume `μ`, `Ω` open with compact
closure, and `ρ` smooth on an open set `W ⊇ closure Ω`, strictly plurisubharmonic at every point
of `closure Ω`, with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`. There are `a > 0`, `A ≥ 0` and
`C ≥ 0` such that for every level `N` of the exhaustion `s = -log (c - ρ)` of `Ω` there are
`σ`, `χ` smooth on `Ω`, with `0 ≤ σ` and `2 σ ≤ χ` on `Ω` and `σ = χ = 0` where `s ≤ N`, with
the following property. Let `w = e^{2σ - χ}`, `t ≥ 0` with `A < a t`, and `F₀` smooth on an open
set `U ⊇ closure Ω`. Then some `u` in the domain of `T = weakDbar E Ω φ₁ φ₂`, for
`φ₁ = t ρ + χ - 2 σ` and `φ₂ = t ρ + χ - σ`, has `T u = ∂̄F₀` (at almost every point, the value
of `T u` on `v` is `∂̄F₀ (v)`, `TauCeti.SmoothAlmostComplexStructure.dbarFunction`), and
`∫_Ω |u|² w e^{-tρ} dμ ≤ C / (a t - A) ∫_Ω |∂̄F₀|² w e^{-tρ} dμ`, the integrals being lower
Lebesgue integrals and `|∂̄F₀|` the Hermitian Gram norm. -/
theorem exists_weakDbar_eq_dbarFunction_lintegral_le {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {ρ : M → ℝ} {c : ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0, ∀ N : ℝ, ∃ σ χ : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω ∧
      (∀ x ∈ Ω, 0 ≤ σ x) ∧ (∀ x ∈ Ω, 2 * σ x ≤ χ x) ∧
      (∀ x ∈ Ω, -Real.log (c - ρ x) ≤ N → σ x = 0 ∧ χ x = 0) ∧
      ∀ t : ℝ, 0 ≤ t → A < a * t → ∀ U : Set M, IsOpen U → closure Ω ⊆ U →
      ∀ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U →
      ∃ (u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + χ - 2 • σ)))
        (hu : u ∈ (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ)).domain),
        (∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + χ - σ),
          ∀ v : TangentSpace 𝓘(ℝ, E) x,
          (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              ((weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ) ⟨u, hu⟩).val x) ![v] =
            (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction F₀ x v) ∧
        ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
            ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂riemannianVolume 𝓘(ℝ, E) M ≤
          ENNReal.ofReal (C / (a * t - A)) *
            ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
                ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
              ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨a, ha, A, hA, C₀, hC₀, hest⟩ :=
    exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add hΩc hW hΩW hρ hsp
  refine ⟨a, ha, A, hA, C₀ + 1, by positivity, fun N ↦ ?_⟩
  obtain ⟨σ, χ, l, η, hσ, hχ, hσ0, hN, h2σ, -, -, -, -, hlL, hCl, hη, hηflat, hη1⟩ :=
    exists_weight_cutoff_neg_log_sub hΩ hΩc hW hΩW hρ hsp hρc hfr ha C₀ N
  refine ⟨σ, χ, hσ, hχ, hσ0, h2σ, hN, fun t ht hat U hU hΩU F₀ hF₀ ↦ ?_⟩
  -- The term in `‖dσ‖²` is absorbed by the Levi form of `χ`.
  have habs (x : M) (hx : x ∈ Ω) (v : TangentSpace 𝓘(ℝ, E) x) :
      C₀ * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫_ℝ ≤ a * (manifoldLeviForm E χ x v v).re :=
    calc C₀ * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫_ℝ ≤ a * l x * ⟪v, v⟫_ℝ :=
          mul_le_mul_of_nonneg_right (hCl x hx) real_inner_self_nonneg
      _ = a * (l x * ⟪v, v⟫_ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlL x hx v) ha.le
  have hdη0 (x : M) (hx : x ∈ Ω) :
      Tendsto (fun ν ↦ ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖) atTop (𝓝 0) :=
    tendsto_nhds_of_eventually_eq ((hηflat x hx).mono fun ν h ↦ by
      rw [h.mvfderiv_eq]
      simpa [Pi.one_def] using mvfderiv_const (I := 𝓘(ℝ, E)) (x := x) (1 : ℝ))
  have hest' := hest Ω hΩ subset_closure t ht χ σ hχ hσ habs η (fun ν ↦ (hη ν).1.contMDiffOn)
    (fun ν ↦ (hη ν).2.2.1) (fun ν ↦ (hη ν).2.2.2.1) (fun ν ↦ (hη ν).2.2.2.2) hη1 hdη0
  clear hest
  set φ₁ : M → ℝ := t • ρ + χ - 2 • σ
  set φ₂ : M → ℝ := t • ρ + χ - σ
  set φ₃ : M → ℝ := t • ρ + χ
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  -- The weights are continuous and bounded below on `Ω`.
  have hρΩ : ContinuousOn ρ Ω := hρ.continuousOn.mono (subset_closure.trans hΩW)
  have hφ₃c : ContinuousOn φ₃ Ω :=
    (hρΩ.const_smul t).add hχ.continuousOn
  have hφ₁c : ContinuousOn φ₁ Ω := hφ₃c.sub (hσ.continuousOn.const_smul 2)
  have hφ₂c : ContinuousOn φ₂ Ω := hφ₃c.sub hσ.continuousOn
  obtain ⟨m₀, hm₀⟩ := hΩc.bddBelow_image (hρ.continuousOn.mono hΩW)
  have hρm (x : M) (hx : x ∈ Ω) : t * m₀ ≤ t * ρ x :=
    mul_le_mul_of_nonneg_left (hm₀ ⟨x, subset_closure hx, rfl⟩) ht
  have hφ₁b : BddBelow (φ₁ '' Ω) := ⟨t * m₀, by
    rintro _ ⟨x, hx, rfl⟩
    simp only [φ₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
    linarith [hρm x hx, h2σ x hx]⟩
  have hφ₂b : BddBelow (φ₂ '' Ω) := ⟨t * m₀, by
    rintro _ ⟨x, hx, rfl⟩
    simp only [φ₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hρm x hx, h2σ x hx, hσ0 x hx]⟩
  have hφ₁m : AEMeasurable φ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₁c.aemeasurable hΩ.measurableSet
  have hφ₂m : AEMeasurable φ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₂c.aemeasurable hΩ.measurableSet
  -- `e^{-φ₁} = w e^{-tρ}`.
  have hw (x : M) : ENNReal.ofReal (Real.exp (-φ₁ x)) =
      ENNReal.ofReal (Real.exp (2 * σ x - χ x)) * ENNReal.ofReal (Real.exp (-(t * ρ x))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [φ₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
    ring
  -- The class of `F₀` and its weak `∂̄`, the class of `∂̄F₀`.
  obtain ⟨u₀, hu₀, -, hval⟩ :=
    weakDbar_apply_of_contMDiffOn hΩ hΩc hφ₁c hφ₁b hφ₂c hφ₂b hU hΩU hF₀
  set g := weakDbar E Ω φ₁ φ₂ ⟨u₀, hu₀⟩
  have hgeq : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω,
      g.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (J.dbarRoughForm F₀ x) := (ae_weightedRestrict_iff hφ₂m).1 <| hval.mono fun x hx ↦ by
    rw [← ContinuousLinearEquiv.symm_apply_eq]
    ext v
    rw [J.dbarRoughForm_apply, ← hx (v 0)]
    exact congrArg _ (funext fun i ↦ by fin_cases i; rfl)
  set Ig := ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm F₀ x)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
      ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂riemannianVolume 𝓘(ℝ, E) M
  have hIg : ∫⁻ x in Ω, ‖g.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))
      ∂riemannianVolume 𝓘(ℝ, E) M = Ig :=
    lintegral_congr_ae (hgeq.mono fun x hx ↦ by dsimp only; rw [hx, hw, mul_assoc])
  have hlhs (u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₁)) :
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
        ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M :=
    lintegral_congr fun x ↦ by rw [hw, mul_assoc]
  have hκ : 0 < a * t - A := sub_pos.2 hat
  -- If the right side is infinite, the class of `F₀` is a solution.
  by_cases hfin : Ig = (∞ : ℝ≥0∞)
  · refine ⟨u₀, hu₀, hval, ?_⟩
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos (by positivity) hκ)).ne']
    exact le_top
  have hest'' (F : ComplexL2Form.ofType J 0 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂))
      (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂)).domain)
      (hS : F ∈ (weakDbarOne E Ω φ₂ φ₃).domain) :
      ENNReal.ofReal (a * t - A) *
          ∫⁻ x in Ω, ‖F.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal ((C₀ + 1) * (‖LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω φ₂ φ₃ ⟨F, hS⟩‖ ^ 2)) :=
    (hest' F hT hS).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  obtain ⟨u, hu, hTu, hb⟩ := exists_weakDbar_eq_of_mem_ker_weakDbarOne hΩ hφ₁c hφ₂c hφ₃c
    (fun x _ ↦ by
      simp only [φ₁, φ₂, φ₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
      ring)
    hκ (by positivity) hest''
    (weakDbarOne_weakDbar hΩ hφ₁m hφ₂m (LinearMap.mem_range_self _ _)) (hIg ▸ hfin)
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hTu]
    exact hval
  · rw [hlhs, ← hIg]
    exact hb

end Level

end SymplecticGeometry

end
