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
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weyl
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviBound
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# Weighted `L²` solutions of `∂̄ u = g`

Let `M` be a complex manifold with a Riemannian metric and its volume `μ`, `Ω ⊆ M` open, and
`T = weakDbar E Ω φ₁ φ₂`, `S = weakDbarOne E Ω φ₂ φ₃` the weak `∂̄` operators between the
weighted `L²` spaces of weights `φ₁`, `φ₂`, `φ₃` with `2 φ₂ = φ₁ + φ₃` on `Ω`. This file solves
`T u = g` with an `L²` bound for each level of an exhaustion of `Ω`, and then passes to the limit
along the levels, as in Hörmander's existence theorem. With Weyl's lemma, this approximates a
smooth `F₀` in weighted `L²` by functions holomorphic on `Ω`.

* `SymplecticGeometry.exists_weakDbar_eq_of_mem_ker_weakDbarOne`: if
  `κ ∫_Ω |F|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)` on the domains of `T†` and `S`, with `κ > 0`, then
  every `g` in the kernel of `S` with `∫_Ω |g|² e^{-φ₁} dμ < ∞` is `T u` for some `u` with
  `∫_Ω |u|² e^{-φ₁} dμ ≤ C / κ ∫_Ω |g|² e^{-φ₁} dμ`.
* `SymplecticGeometry.exists_weakDbar_eq_dbarRoughForm_lintegral_le`: on a domain `Ω` with compact
  closure, with `ρ` smooth near `closure Ω` and strictly plurisubharmonic on it, `ρ < c` on `Ω` and
  `ρ = c` on `frontier Ω`, there are `a > 0`, `A ≥ 0`, `D ≥ 0` and `C > 0` such that for every
  level `N` of the exhaustion `s = -log (c - ρ)` there are weights `σ`, `χ` vanishing where
  `s ≤ N`, with `0 ≤ σ` and `2 σ ≤ χ`, for which, with `w = e^{2σ - χ}`, every added weight `ψ`
  smooth near `closure Ω` with Levi form at least `-B` on `Ω` (`B ≥ 0`), every `F₀` smooth near
  `closure Ω` and every `t` with `a t > A + D B` give `u` in the domain of
  `T = weakDbar E Ω φ₁ φ₂` with `T u = ∂̄F₀` and
  `∫_Ω |u|² w e^{-(tρ + ψ)} dμ ≤ C / (a t - A - D B) ∫_Ω |∂̄F₀|² w e^{-(tρ + ψ)} dμ`, where
  `φ₁ = t ρ + ψ + χ - 2 σ` and `φ₂ = t ρ + ψ + χ - σ`.
* `SymplecticGeometry.exists_hasWeakDbarOn_dbarRoughForm_lintegral_le`: under the hypotheses
  of the second result, there are `a > 0`, `A ≥ 0`, `D ≥ 0` and `C > 0` such that every such `ψ`,
  `F₀` and `t` give `u : M → ℂ`, a.e.-strongly measurable on `Ω`, with `∂̄u = ∂̄F₀` weakly on `Ω`
  (`SymplecticGeometry.HasWeakDbarOn`) and
  `∫_Ω |u|² e^{-(tρ + ψ)} dμ ≤ C / (a t - A - D B) ∫_Ω |∂̄F₀|² e^{-(tρ + ψ)} dμ`. The constants
  do not depend on `ψ`, so the bound is uniform over a family of added weights with one lower bound
  `-B` on their Levi forms, whatever their differentials.
* `SymplecticGeometry.exists_mdifferentiableOn_lintegral_sub_le`: under the same hypotheses,
  there are `A` and `C > 0` such that for `t > A` and `F₀` as above, with
  `‖dF₀ v + i dF₀ (J v)‖ ^ 2 ≤ b x ‖v‖ ^ 2` on `Ω`, some `H` holomorphic on `Ω` has
  `∫_Ω |F₀ - H|² e^{-tρ} dμ ≤ C / (t - A) ∫_Ω b e^{-tρ} dμ`.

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
`SymplecticGeometry.exists_weight_cutoff_neg_log_sub`. The added weight enters the basic estimate
through its `χ`: with `m > 0` a lower bound of the Levi form of `ρ` on `closure Ω`
(`IsCompact.exists_pos_forall_mul_inner_le_re_manifoldLeviForm`) and `s = B / m`, write
`t ρ + ψ + χ = (t - s) ρ + (χ + s ρ + ψ)`. The Levi form of `s ρ + ψ` is nonnegative on `Ω`, so
`χ + s ρ + ψ` still absorbs the term in `‖dσ‖²`, and `a (t - s) - A = a t - A - (a / m) B`; only
the lower bound on the Levi form of `ψ` is used. The class of `F₀` lies in the domain of `T`
and `T` sends it to the class of `∂̄F₀` (`SymplecticGeometry.weakDbar_apply_of_contMDiffOn`), which
is the `g` of the first result; `φ₁ = 2 φ₂ - φ₃` gives `e^{-φ₁} = w e^{-(tρ + ψ)}`. When
`∫_Ω |∂̄F₀|² w e^{-(tρ + ψ)} dμ` is infinite the class of `F₀` itself is a solution, as the constant
is taken positive.

For the third, take `Ω_m = Ω ∩ {s < m}`, open sets increasing to `Ω`. On `Ω_N` the weights of
level `N` are those of `t ρ + ψ`, and `w ≤ 1` on `Ω`, so the solution of level `N` truncated to
`Ω_N` lies in the weighted `L²` space of weight `t ρ + ψ` on `Ω`, with norm at most the square root
of the right-hand side (`MeasureTheory.Lp.exists_ae_eq_indicator_weightedRestrict`), and solves
the weak equation on `Ω_N` (`SymplecticGeometry.hasWeakDbarOn_of_weakDbar_eq`).
Bounded solutions on the increasing open sets `Ω_N` give one on their union `Ω`, by
`SymplecticGeometry.exists_norm_le_hasWeakDbarOn_iUnion` of `Dbar/Closed.lean`. When the
right-hand side is infinite, `F₀` itself is a solution
(`SymplecticGeometry.hasWeakDbarOn_dbarRoughForm`).

For the fourth, take the `u` of the third for `ψ = 0` and `B = 0`, whose Levi form vanishes
(`TauCeti.manifoldLeviForm_zero`). `F₀ - u` has weak `∂̄` zero on `Ω`, so Weyl's lemma
(`SymplecticGeometry.HasWeakDbarOn.exists_mdifferentiableOn_ae_eq`) gives `H` holomorphic on `Ω`
and equal to `F₀ - u` almost everywhere there. The squared Gram norm of `∂̄F₀` is at most half
of `b` (`TauCeti.SmoothAlmostComplexStructure.norm_toWithHermitianGram_dbarRoughForm_sq_le`),
and `C / (a t - A) = (C / a) / (t - A / a)`.

## Main results

* `SymplecticGeometry.exists_weakDbar_eq_of_mem_ker_weakDbarOne`: the solution of `T u = g` for
  `g` in the kernel of `S`, from the basic estimate.
* `SymplecticGeometry.exists_weakDbar_eq_dbarRoughForm_lintegral_le`: the solution of
  `∂̄ u = ∂̄ F₀` for one level of the exhaustion, with an added weight.
* `SymplecticGeometry.exists_hasWeakDbarOn_dbarRoughForm_lintegral_le`: the weighted
  solution of `∂̄ u = ∂̄ F₀` on `Ω`, with an added weight and constants independent of it.
* `SymplecticGeometry.exists_mdifferentiableOn_lintegral_sub_le`: the weighted `L²`
  approximation of `F₀` by a function holomorphic on `Ω`.
* `SymplecticGeometry.exists_mdifferentiableOn_lintegral_sub_le_of_mul_exp_le`: the same, when
  `b e^{-tρ} ≤ β` on `Ω`, with the bound `C β μ(Ω) / (t - A)` for some `C ≥ 0`.

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  3rd ed., North-Holland, 1990, §4.2, §4.4 and §5.2.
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
    aemeasurable_ofReal_exp_sub_weightedRestrict hφ₂m (hφc.aemeasurable hΩ.measurableSet)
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
      rw [lintegral_mul_exp_sub_weightedRestrict hφ₂m φ₁,
        lintegral_mul_exp_sub_weightedRestrict hφ₂m φ₃] at h2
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
  rw [← Lp.eNorm_sq_weightedRestrict hφ₁m]
  calc ‖u.val‖ₑ ^ 2 ≤ ENNReal.ofReal K ^ 2 := by
        rw [← ofReal_norm]
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_sqrt_sq, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hgfin]

end Kernel
section Level

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/DomainEstimate.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **The weighted `L²` solution of `∂̄ u = ∂̄ F₀` for one level of the exhaustion, with an added
weight.** Let `M` be a complex manifold with a smooth Riemannian metric `⟪·, ·⟫` and its volume
`μ`, `Ω` open with compact closure, and `ρ` smooth on an open set `W ⊇ closure Ω`, strictly
plurisubharmonic at every point of `closure Ω`, with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`.
There are `a > 0`, `A ≥ 0`, `D ≥ 0` and `C > 0` such that for every level `N` of the exhaustion
`s = -log (c - ρ)` of `Ω` there are `σ`, `χ` smooth on `Ω`, with `0 ≤ σ` and `2 σ ≤ χ` on `Ω` and
`σ = χ = 0` where `s ≤ N`, with the following property. Let `B ≥ 0`, `ψ` smooth on `W` with
`-B ⟪v, v⟫ ≤ Re L_ψ(x)(v, v)` for every tangent vector `v` at `x ∈ Ω` (`L_ψ` being the Levi form),
`w = e^{2σ - χ}`, `t` with `A + D B < a t`, and `F₀` smooth on an open set `U ⊇ closure Ω`. Then
some `u` in the domain of `T = weakDbar E Ω φ₁ φ₂`, for `φ₁ = t ρ + ψ + χ - 2 σ` and
`φ₂ = t ρ + ψ + χ - σ`, has `T u = ∂̄F₀` (at almost every point, the value of `T u` is the
`1`-form `∂̄F₀`, `TauCeti.SmoothAlmostComplexStructure.dbarRoughForm`), and
`∫_Ω |u|² w e^{-(tρ + ψ)} dμ ≤ C / (a t - A - D B) ∫_Ω |∂̄F₀|² w e^{-(tρ + ψ)} dμ`, the integrals
being lower Lebesgue integrals and `|∂̄F₀|` the Hermitian Gram norm. The constants do not depend
on `N`, `B`, `ψ`, `t` or `F₀`, and `σ`, `χ` depend only on `N`. -/
theorem exists_weakDbar_eq_dbarRoughForm_lintegral_le {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {ρ : M → ℝ} {c : ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ a > 0, ∃ A ≥ 0, ∃ D ≥ 0, ∃ C > 0, ∀ N : ℝ, ∃ σ χ : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω ∧
      (∀ x ∈ Ω, 0 ≤ σ x) ∧ (∀ x ∈ Ω, 2 * σ x ≤ χ x) ∧
      (∀ x ∈ Ω, -Real.log (c - ρ x) ≤ N → σ x = 0 ∧ χ x = 0) ∧
      ∀ B : ℝ, 0 ≤ B → ∀ ψ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ W →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        -(B * ⟪v, v⟫_ℝ) ≤ (manifoldLeviForm E ψ x v v).re) →
      ∀ t : ℝ, A + D * B < a * t → ∀ U : Set M, IsOpen U → closure Ω ⊆ U →
      ∀ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U →
      ∃ (u : Lp ℂ 2
          ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + ψ + χ - 2 • σ)))
        (hu : u ∈ (weakDbar E Ω (t • ρ + ψ + χ - 2 • σ) (t • ρ + ψ + χ - σ)).domain),
        (∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω (t • ρ + ψ + χ - σ),
          (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
              ((weakDbar E Ω (t • ρ + ψ + χ - 2 • σ) (t • ρ + ψ + χ - σ) ⟨u, hu⟩).val x) =
            (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x) ∧
        ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
            ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂riemannianVolume 𝓘(ℝ, E) M ≤
          ENNReal.ofReal (C / (a * t - A - D * B)) *
            ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
                ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
              ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨a, ha, A, hA, C₀, hC₀, hest⟩ :=
    exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add hΩc hW hΩW hρ hsp
  -- A uniform lower bound `m` for the Levi form of `ρ` on `closure Ω`.
  obtain ⟨m, hm, hmL⟩ := hΩc.exists_pos_forall_mul_inner_le_re_manifoldLeviForm
    (fun p hp ↦ ((hρ p (hΩW hp)).contMDiffAt (hW.mem_nhds (hΩW hp))).of_le (by simp)) hsp
  refine ⟨a, ha, A, hA, a / m, by positivity, C₀ + 1, by positivity, fun N ↦ ?_⟩
  obtain ⟨σ, χ, l, η, hσ, hχ, hσ0, hN, h2σ, -, -, -, -, hlL, hCl, hη, hηflat, hη1⟩ :=
    exists_weight_cutoff_neg_log_sub hΩ hΩc hW hΩW hρ hsp hρc hfr ha C₀ N
  refine ⟨σ, χ, hσ, hχ, hσ0, h2σ, hN, fun B hB ψ hψ hψL t hat U hU hΩU F₀ hF₀ ↦ ?_⟩
  -- The negative part of the Levi form of `ψ` is absorbed by `s ρ`, with `s m = B`: the basic
  -- estimate is applied with `t - s` in place of `t` and `χ + (s ρ + ψ)` in place of `χ`.
  set s := B / m
  have hs0 : 0 ≤ s := div_nonneg hB hm.le
  have has : a * s = a / m * B := by simp only [s]; ring
  have hts : s ≤ t := le_of_mul_le_mul_left (by linarith) ha
  have ht : 0 ≤ t := hs0.trans hts
  set χ' : M → ℝ := χ + (s • ρ + ψ)
  have hρΩ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ Ω := hρ.mono (subset_closure.trans hΩW)
  have hψΩ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω := hψ.mono (subset_closure.trans hΩW)
  have hsρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (s • ρ) Ω :=
    ((contMDiffOn_const (c := s)).mul hρΩ').congr fun x _ ↦ by simp
  have hχ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ' Ω := hχ.add (hsρ.add hψΩ)
  have hLχ' (x : M) (hx : x ∈ Ω) (v : TangentSpace 𝓘(ℝ, E) x) :
      (manifoldLeviForm E χ x v v).re ≤ (manifoldLeviForm E χ' x v v).re := by
    have hat (f : M → ℝ) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f Ω) :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
      ((hf x hx).contMDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
    have h := hmL x (subset_closure hx) v
    have h' := hψL x hx v
    have key (w : E) : (manifoldLeviForm E χ' x w w).re = (manifoldLeviForm E χ x w w).re +
        (s * (manifoldLeviForm E ρ x w w).re + (manifoldLeviForm E ψ x w w).re) := by
      rw [manifoldLeviForm_add (hat χ hχ) (hat _ (hsρ.add hψΩ)), LinearMap.add_apply,
        LinearMap.add_apply, Complex.add_re, manifoldLeviForm_add (hat _ hsρ) (hat ψ hψΩ),
        LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, manifoldLeviForm_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    rw [key v]
    have : B * ⟪v, v⟫_ℝ ≤ s * (manifoldLeviForm E ρ x v v).re := by
      calc B * ⟪v, v⟫_ℝ = s * (m * ⟪v, v⟫_ℝ) := by simp only [s]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h hs0
    linarith
  -- The term in `‖dσ‖²` is absorbed by the Levi form of `χ`, hence by that of `χ'`.
  have habs (x : M) (hx : x ∈ Ω) (v : TangentSpace 𝓘(ℝ, E) x) :
      C₀ * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫_ℝ ≤ a * (manifoldLeviForm E χ' x v v).re :=
    calc C₀ * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * ⟪v, v⟫_ℝ ≤ a * l x * ⟪v, v⟫_ℝ :=
          mul_le_mul_of_nonneg_right (hCl x hx) real_inner_self_nonneg
      _ = a * (l x * ⟪v, v⟫_ℝ) := by ring
      _ ≤ a * (manifoldLeviForm E χ x v v).re := mul_le_mul_of_nonneg_left (hlL x hx v) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLχ' x hx v) ha.le
  have hdη0 (x : M) (hx : x ∈ Ω) :
      Tendsto (fun ν ↦ ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖) atTop (𝓝 0) :=
    tendsto_nhds_of_eventually_eq ((hηflat x hx).mono fun ν h ↦ by
      rw [h.mvfderiv_eq]
      simpa [Pi.one_def] using mvfderiv_const (I := 𝓘(ℝ, E)) (x := x) (1 : ℝ))
  have hest' := hest Ω hΩ subset_closure (t - s) (sub_nonneg.2 hts) χ' σ hχ' hσ habs η
    (fun ν ↦ (hη ν).1.contMDiffOn) (fun ν ↦ (hη ν).2.2.1) (fun ν ↦ (hη ν).2.2.2.1)
    (fun ν ↦ (hη ν).2.2.2.2) hη1 hdη0
  clear hest
  have hshift : (t - s) • ρ + χ' = t • ρ + ψ + χ := by
    funext x
    simp only [χ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hshift] at hest'
  set φ₁ : M → ℝ := t • ρ + ψ + χ - 2 • σ
  set φ₂ : M → ℝ := t • ρ + ψ + χ - σ
  set φ₃ : M → ℝ := t • ρ + ψ + χ
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  -- The weights are continuous and bounded below on `Ω`.
  have hρΩ : ContinuousOn ρ Ω := hρΩ'.continuousOn
  have hφ₃c : ContinuousOn φ₃ Ω :=
    ((hρΩ.const_smul t).add hψΩ.continuousOn).add hχ.continuousOn
  have hφ₁c : ContinuousOn φ₁ Ω := hφ₃c.sub (hσ.continuousOn.const_smul 2)
  have hφ₂c : ContinuousOn φ₂ Ω := hφ₃c.sub hσ.continuousOn
  obtain ⟨m₀, hm₀⟩ := hΩc.bddBelow_image (hρ.continuousOn.mono hΩW)
  obtain ⟨m₁, hm₁⟩ := hΩc.bddBelow_image (hψ.continuousOn.mono hΩW)
  have hρm (x : M) (hx : x ∈ Ω) : t * m₀ + m₁ ≤ t * ρ x + ψ x :=
    add_le_add (mul_le_mul_of_nonneg_left (hm₀ ⟨x, subset_closure hx, rfl⟩) ht)
      (hm₁ ⟨x, subset_closure hx, rfl⟩)
  have hφ₁b : BddBelow (φ₁ '' Ω) := ⟨t * m₀ + m₁, by
    rintro _ ⟨x, hx, rfl⟩
    simp only [φ₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
    linarith [hρm x hx, h2σ x hx]⟩
  have hφ₂b : BddBelow (φ₂ '' Ω) := ⟨t * m₀ + m₁, by
    rintro _ ⟨x, hx, rfl⟩
    simp only [φ₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hρm x hx, h2σ x hx, hσ0 x hx]⟩
  have hφ₁m : AEMeasurable φ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₁c.aemeasurable hΩ.measurableSet
  have hφ₂m : AEMeasurable φ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hφ₂c.aemeasurable hΩ.measurableSet
  -- `e^{-φ₁} = w e^{-(tρ + ψ)}`.
  have hw (x : M) : ENNReal.ofReal (Real.exp (-φ₁ x)) =
      ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
        ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [φ₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
    ring
  -- The class of `F₀` and its weak `∂̄`, the class of `∂̄F₀`.
  obtain ⟨u₀, hu₀, -, hval⟩ :=
    weakDbar_apply_of_contMDiffOn hΩ hΩc hφ₁c hφ₁b hφ₂c hφ₂b hU hΩU hF₀
  set β := weakDbar E Ω φ₁ φ₂ ⟨u₀, hu₀⟩
  have hβeq : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω,
      β.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        (J.dbarRoughForm F₀ x) :=
    (ae_weightedRestrict_iff hφ₂m).1 <|
      hval.mono fun _ hx ↦ (ContinuousLinearEquiv.symm_apply_eq _).1 hx
  set Ig := ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm F₀ x)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
      ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂riemannianVolume 𝓘(ℝ, E) M
  have hIg : ∫⁻ x in Ω, ‖β.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))
      ∂riemannianVolume 𝓘(ℝ, E) M = Ig :=
    lintegral_congr_ae (hβeq.mono fun x hx ↦ by dsimp only; rw [hx, hw, mul_assoc])
  have hlhs (u : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₁)) :
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * σ x - χ x)) *
        ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ∂riemannianVolume 𝓘(ℝ, E) M :=
    lintegral_congr fun x ↦ by rw [hw, mul_assoc]
  have hκeq : a * (t - s) - A = a * t - A - a / m * B := by linarith
  have hκ : 0 < a * t - A - a / m * B := by linarith
  -- If the right side is infinite, the class of `F₀` is a solution.
  by_cases hfin : Ig = (∞ : ℝ≥0∞)
  · refine ⟨u₀, hu₀, hval, ?_⟩
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos (by positivity) hκ)).ne']
    exact le_top
  have hest'' (F : ComplexL2Form.ofType J 0 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω φ₂))
      (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂)).domain)
      (hS : F ∈ (weakDbarOne E Ω φ₂ φ₃).domain) :
      ENNReal.ofReal (a * t - A - a / m * B) *
          ∫⁻ x in Ω, ‖F.val x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₃ x))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ENNReal.ofReal ((C₀ + 1) * (‖LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω φ₁ φ₂) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω φ₂ φ₃ ⟨F, hS⟩‖ ^ 2)) :=
    hκeq ▸ (hest' F hT hS).trans (ENNReal.ofReal_le_ofReal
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

/-- **The weighted `L²` solution of `∂̄ u = ∂̄ F₀` on `Ω`, with an added weight.** Let `M` be a
complex manifold with a smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `Ω` open with compact
closure, and `ρ` smooth on an open set `W ⊇ closure Ω`, strictly plurisubharmonic at every point
of `closure Ω`, with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`. There are `a > 0`, `A ≥ 0`,
`D ≥ 0` and `C > 0` with the following property. Let `B ≥ 0` and `ψ` smooth on `W` with
`-B ⟪v, v⟫ ≤ Re L_ψ(x)(v, v)` for every tangent vector `v` at `x ∈ Ω` (`L_ψ` being the Levi form).
Then for every `t` with `A + D B < a t` and every `F₀` smooth on an open set `U ⊇ closure Ω`, some
`u : M → ℂ`, a.e.-strongly measurable for `μ` restricted to `Ω`, satisfies
`∂̄u = ∂̄F₀` weakly on `Ω` (`HasWeakDbarOn`, with
`TauCeti.SmoothAlmostComplexStructure.dbarRoughForm` for `∂̄F₀`) and
`∫_Ω |u|² e^{-(tρ + ψ)} dμ ≤ C / (a t - A - D B) ∫_Ω |∂̄F₀|² e^{-(tρ + ψ)} dμ`, the integrals being
lower Lebesgue integrals and `|∂̄F₀|` the Hermitian Gram norm.

The constants do not depend on `B` or `ψ`, and only a lower bound on the Levi form of `ψ` enters,
not a bound on its differential. So for a family of weights `ψ δ`, each smooth on `M` with support
in a compact subset of `Ω` and Levi form at least `-B` on it (hence on `Ω`), the bounds are uniform
in `δ`. -/
theorem exists_hasWeakDbarOn_dbarRoughForm_lintegral_le {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {ρ : M → ℝ} {c : ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ a > 0, ∃ A ≥ 0, ∃ D ≥ 0, ∃ C > 0,
      ∀ B : ℝ, 0 ≤ B → ∀ ψ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ W →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        -(B * ⟪v, v⟫_ℝ) ≤ (manifoldLeviForm E ψ x v v).re) →
      ∀ t : ℝ, A + D * B < a * t → ∀ U : Set M, IsOpen U →
      closure Ω ⊆ U → ∀ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U →
      ∃ u : M → ℂ, AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) ∧
        HasWeakDbarOn Ω u ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀) ∧
        ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x)))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
          ENNReal.ofReal (C / (a * t - A - D * B)) *
            ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
                ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm F₀ x)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨a, ha, A, hA, D, hD, C, hC, hlev⟩ :=
    exists_weakDbar_eq_dbarRoughForm_lintegral_le hΩ hΩc hW hΩW hρ hsp hρc hfr
  refine ⟨a, ha, A, hA, D, hD, C, hC, fun B hB ψ hψ hψL t hat U hU hΩU F₀ hF₀ ↦ ?_⟩
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set f := J.dbarRoughForm F₀
  set Ig := ∫⁻ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f x)‖ₑ ^ 2 *
    ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂μ
  have hκ : 0 < a * t - A - D * B := by linarith
  -- If the right side is infinite, `F₀` itself is a solution.
  by_cases hfin : Ig = (∞ : ℝ≥0∞)
  · have hF₀Ω := hF₀.mono (subset_closure.trans hΩU)
    refine ⟨F₀, hF₀Ω.continuousOn.aestronglyMeasurable hΩ.measurableSet,
      hasWeakDbarOn_dbarRoughForm hΩ (hF₀Ω.of_le (by simp)), ?_⟩
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos (by positivity) hκ)).ne']
    exact le_top
  -- The levels `Ω' m = Ω ∩ {s < m}` of the exhaustion `s = -log (c - ρ)` of `Ω`.
  have hρΩ : ContinuousOn ρ Ω := hρ.continuousOn.mono (subset_closure.trans hΩW)
  have hsc : ContinuousOn (fun x ↦ -Real.log (c - ρ x)) Ω :=
    ((continuousOn_const.sub hρΩ).log fun x hx ↦ (sub_pos.2 (hρc x hx)).ne').neg
  set Ω' : ℕ → Set M := fun m ↦ Ω ∩ (fun x ↦ -Real.log (c - ρ x)) ⁻¹' Iio (m : ℝ)
  have hΩ'o (m : ℕ) : IsOpen (Ω' m) := hsc.isOpen_inter_preimage hΩ isOpen_Iio
  have hΩ'm : Monotone Ω' := fun m m' h ↦
    inter_subset_inter_right _ (preimage_mono (Iio_subset_Iio (Nat.cast_le.2 h)))
  have hΩ'u : ⋃ m, Ω' m = Ω := by
    refine subset_antisymm (iUnion_subset fun m ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (-Real.log (c - ρ x))
    exact mem_iUnion.2 ⟨m, hx, hm⟩
  -- The weighted `L²` space of weight `t ρ + ψ` on `Ω`, and the bound `K` of the solutions.
  set φ : M → ℝ := t • ρ + ψ
  have hψΩ : ContinuousOn ψ Ω := hψ.continuousOn.mono (subset_closure.trans hΩW)
  have hφc : ContinuousOn φ Ω := (hρΩ.const_smul t).add hψΩ
  have hφm : AEMeasurable φ (μ.restrict Ω) := hφc.aemeasurable hΩ.measurableSet
  set K := ENNReal.ofReal (C / (a * t - A - D * B)) * Ig
  have hK : K ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  set R := Real.sqrt K.toReal
  have hnorm (v : Lp ℂ 2 (μ.weightedRestrict Ω φ)) :
      ∫⁻ x in Ω, ‖v x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x + ψ x))) ∂μ =
        ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_sq_weightedRestrict hφm]
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hR (v : Lp ℂ 2 (μ.weightedRestrict Ω φ)) : ‖v‖ ≤ R ↔ ENNReal.ofReal (‖v‖ ^ 2) ≤ K := by
    rw [ENNReal.ofReal_le_iff_le_toReal hK, Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg]
  -- For each level `N`, the truncation to `Ω' N` of the solution for that level.
  have hlevel (N : ℕ) : ∃ v : Lp ℂ 2 (μ.weightedRestrict Ω φ),
      ‖v‖ ≤ R ∧ HasWeakDbarOn (Ω' N) v f := by
    obtain ⟨σ, χ, hσ, hχ, -, h2σ, hN, hsol⟩ := hlev N
    obtain ⟨u, hu, hTu, hb⟩ := hsol B hB ψ hψ hψL t hat U hU hΩU F₀ hF₀
    have hφ₁m : AEMeasurable (t • ρ + ψ + χ - 2 • σ) (μ.restrict Ω) :=
      ((hφc.add hχ.continuousOn).sub
        (hσ.continuousOn.const_smul 2)).aemeasurable hΩ.measurableSet
    have hφ₂m : AEMeasurable (t • ρ + ψ + χ - σ) (μ.restrict Ω) :=
      ((hφc.add hχ.continuousOn).sub hσ.continuousOn).aemeasurable hΩ.measurableSet
    -- The truncation of `u` to `Ω' N`, where `σ = χ = 0`, lies in the space of weight `φ`.
    obtain ⟨v, hv, hvb⟩ := Lp.exists_ae_eq_indicator_weightedRestrict hφ₁m hφm
      (hΩ'o N).measurableSet (fun x hx ↦ by
        obtain ⟨h₁, h₂⟩ := hN x hx.1 hx.2.le
        simp [φ, h₁, h₂]) u
    refine ⟨v, (hR v).2 ?_, ((hasWeakDbarOn_of_weakDbar_eq hΩ hφ₁m hφ₂m hu hTu).mono
      inter_subset_left).congr_ae (hΩ'o N) ?_ (ae_of_all _ fun _ ↦ rfl)⟩
    · rw [← hnorm]
      refine (hvb.trans_eq (setLIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_)).trans
        (hb.trans (mul_le_mul_of_nonneg_left
          (setLIntegral_mono' hΩ.measurableSet fun x hx ↦ ?_) zero_le))
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      · refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le
          (ENNReal.ofReal_le_one.2 ?_)) zero_le
        exact Real.exp_le_one_iff.2 (by linarith [h2σ x hx])
    · refine ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hv).and
        (ae_restrict_mem (hΩ'o N).measurableSet)).mono fun x ⟨hx, hxN⟩ ↦ ?_
      rw [hx, indicator_of_mem hxN]
  obtain ⟨v, hvR, hv⟩ := exists_norm_le_hasWeakDbarOn_iUnion hΩ hφc hΩ'm hΩ'o
    (fun m ↦ inter_subset_left) f hlevel
  refine ⟨v, (Lp.aestronglyMeasurable v).mono_ac (absolutelyContinuous_weightedRestrict hφm),
    hv.mono hΩ'u.ge, ?_⟩
  rw [hnorm]
  exact (hR v).1 hvR

/-- **Weighted `L²` approximation by holomorphic functions on `Ω`.** Let `M` be a complex
manifold with a smooth Riemannian metric and its volume `μ`, `Ω` open with compact closure, and
`ρ` smooth on an open set `W ⊇ closure Ω`, strictly plurisubharmonic at every point of
`closure Ω`, with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`. There are `A` and `C > 0` with
the following property. Let `t > A`, `F₀ : M → ℂ` smooth on an open set `U ⊇ closure Ω`, and
`b : M → ℝ` with `‖dF₀ v + i dF₀ (J v)‖ ^ 2 ≤ b x ‖v‖ ^ 2` for every `x ∈ Ω` and every tangent
vector `v` at `x`, where `J` is the complex structure of `M` and `‖v‖` the norm of the metric.
Then some `H : M → ℂ`, holomorphic on `Ω`, satisfies
`∫_Ω |F₀ - H|² e^{-tρ} dμ ≤ C / (t - A) ∫_Ω b e^{-tρ} dμ`, the integrals being lower Lebesgue
integrals. -/
theorem exists_mdifferentiableOn_lintegral_sub_le {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {ρ : M → ℝ} {c : ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ A C : ℝ, 0 < C ∧ ∀ t : ℝ, A < t → ∀ U : Set M, IsOpen U → closure Ω ⊆ U →
      ∀ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U → ∀ b : M → ℝ,
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        ‖mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x
            (SmoothAlmostComplexStructure.ofComplexManifold E M x v)‖ ^ 2 ≤ b x * ‖v‖ ^ 2) →
      ∃ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω ∧
        ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
          ENNReal.ofReal (C / (t - A)) *
            ∫⁻ x in Ω, ENNReal.ofReal (b x * Real.exp (-(t * ρ x)))
              ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨a, ha, A, -, D, -, C, hC, hsol⟩ :=
    exists_hasWeakDbarOn_dbarRoughForm_lintegral_le hΩ hΩc hW hΩW hρ hsp hρc hfr
  refine ⟨A / a, C / (2 * a), by positivity, fun t ht U hU hΩU F₀ hF₀ b hb ↦ ?_⟩
  have hat : A < a * t := (div_lt_iff₀' ha).1 ht
  -- The added weight `0`, whose Levi form vanishes. The tangent vector is taken in `E`, which
  -- `TangentSpace 𝓘(ℝ, E) x` unfolds to, so that `simp` can apply `LinearMap.zero_apply`.
  obtain ⟨u, -, hu, hle⟩ := hsol 0 le_rfl 0 contMDiffOn_const (fun x _ (v : E) ↦ by simp) t
    (by simpa using hat) U hU hΩU F₀ hF₀
  simp only [Pi.zero_apply, add_zero, mul_zero, sub_zero] at hle
  -- `F₀ - u` has weak `∂̄` zero on `Ω`, so Weyl's lemma gives `H`.
  have h0 : HasWeakDbarOn Ω (F₀ - u) (0 : RoughForm 𝓘(ℝ, E) M ℂ 1) := by
    simpa using (hasWeakDbarOn_dbarRoughForm hΩ ((hF₀.mono (subset_closure.trans hΩU)).of_le
      (by simp))).sub hu
  obtain ⟨H, hH, hae⟩ := h0.exists_mdifferentiableOn_ae_eq hΩ
  refine ⟨H, hH, ?_⟩
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hlhs : ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂μ =
      ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x))) ∂μ := by
    refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
    simp only [← hx, Pi.sub_apply, sub_sub_cancel]
  -- Pointwise, `|∂̄F₀|² e^{-tρ}` is at most half of `b e^{-tρ}`.
  have hpt : ∀ x ∈ Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
      (J.dbarRoughForm F₀ x)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x))) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (b x * Real.exp (-(t * ρ x))) := by
    intro x hx
    set G := WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (J.dbarRoughForm F₀ x)
    have hG : ‖G‖ ^ 2 ≤ max (b x) 0 / 2 :=
      J.norm_toWithHermitianGram_dbarRoughForm_sq_le (le_max_right (b x) 0)
        fun v ↦ (hb x hx v).trans (by gcongr; exact le_max_left _ _)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff']
    have he := Real.exp_pos (-(t * ρ x))
    rcases le_total (b x) 0 with h | h
    · rw [max_eq_right h] at hG
      exact Or.inr (mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
    · rw [max_eq_left h] at hG
      exact Or.inl (by nlinarith)
  rw [hlhs]
  refine hle.trans ?_
  calc _ ≤ ENNReal.ofReal (C / (a * t - A)) * ∫⁻ x in Ω,
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (b x * Real.exp (-(t * ρ x))) ∂μ :=
      mul_le_mul_of_nonneg_left (setLIntegral_mono' hΩ.measurableSet hpt) zero_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hC.le (sub_pos.2 hat).le)]
      congr 2
      field_simp

/-- **Weighted `L²` approximation, with the volume of `Ω` in the bound.** Under the hypotheses of
`exists_mdifferentiableOn_lintegral_sub_le`, there are `A` and `C ≥ 0` with the following
property. Let `t > A`, `F₀` and `b` as there, and `β` a real number with
`b x e^{-tρ x} ≤ β` for every `x ∈ Ω`. Then some `H : M → ℂ`, holomorphic on `Ω`, satisfies
`∫_Ω |F₀ - H|² e^{-tρ} dμ ≤ C β μ(Ω) / (t - A)`; the volume `μ(Ω)` is finite, since `Ω` has
compact closure. -/
theorem exists_mdifferentiableOn_lintegral_sub_le_of_mul_exp_le {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {ρ : M → ℝ} {c : ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, A < t → ∀ U : Set M, IsOpen U → closure Ω ⊆ U →
      ∀ F₀ : M → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ U → ∀ b : M → ℝ,
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        ‖mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x
            (SmoothAlmostComplexStructure.ofComplexManifold E M x v)‖ ^ 2 ≤ b x * ‖v‖ ^ 2) →
      ∀ β : ℝ, (∀ x ∈ Ω, b x * Real.exp (-(t * ρ x)) ≤ β) →
      ∃ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω ∧
        ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤
          ENNReal.ofReal (C * β * (riemannianVolume 𝓘(ℝ, E) M Ω).toReal / (t - A)) := by
  obtain ⟨A, C, hC, hsol⟩ :=
    exists_mdifferentiableOn_lintegral_sub_le hΩ hΩc hW hΩW hρ hsp hρc hfr
  refine ⟨A, C, hC.le, fun t ht U hU hΩU F₀ hF₀ b hb β hβ ↦ ?_⟩
  obtain ⟨H, hH, hint⟩ := hsol t ht U hU hΩU F₀ hF₀ b hb
  refine ⟨H, hH, hint.trans ?_⟩
  set μ := riemannianVolume 𝓘(ℝ, E) M
  have hμΩ : μ Ω ≠ ⊤ := ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  calc _ ≤ ENNReal.ofReal (C / (t - A)) * (ENNReal.ofReal β * μ Ω) := by
        gcongr
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hΩ.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal (hβ x hx)
    _ = _ := by
        rw [← ENNReal.ofReal_toReal hμΩ, mul_comm (ENNReal.ofReal β), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        ring

end Level

end SymplecticGeometry

end
