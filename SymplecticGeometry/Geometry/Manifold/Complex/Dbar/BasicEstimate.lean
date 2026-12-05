/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.LocalBasicEstimate
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.AlmostComplexType
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Support
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.Algebra.Order.Chebyshev

/-!
# The basic estimate on a compact set, for one weight

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
smooth Riemannian metric `⟪·, ·⟫` on its real tangent spaces and its volume `μ`. This file glues
the basic estimate near a point
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exists_setIntegral_mul_norm_sq_mul_exp_le`) into
one on a compact set.

* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_of_isCompact`: let `L` be
  compact and `ρ` smooth on an open `W ⊇ L` and strictly plurisubharmonic at every point of `L`.
  There are constants `a > 0`, `A ≥ 0` and `C ≥ 0` such that for every open `Ω`, every `t ≥ 0`,
  every `χ` smooth on `Ω`, every `l ≥ 0` on `Ω` with `l x ⟪v, v⟫ ≤ Re L_χ(x)(v, v)`, and every
  smooth `(0,1)`-form `f` with support in `L ∩ Ω`, the weight `ψ = t ρ + χ` satisfies
  `∫_Ω (a t - A + a l) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`.

The proof covers `L` by the open sets of the local estimate and takes a finite smooth partition of
unity `θⱼ` subordinate to them (`IsCompact.exists_finset_contMDiff_sum_eq_one`). The local
estimate applies to each `θⱼ f`. Since `∑ⱼ θⱼ = 1` on `L`, `∑ⱼ θⱼ² ≥ 1 / N` there, `N` being the
number of the `θⱼ`, so the left sides add up to at least the left side for `f`, with `a` divided
by `N + 1`. On the right, `ϑ_ψ (θⱼ f) - θⱼ ϑ_ψ f` and `∂̄(θⱼ f) - θⱼ ∂̄f` are bounded by a
multiple of `|f|`
(`TauCeti.SmoothAlmostComplexStructure.norm_dbarFormalAdjointFun_sub_mul_le` and
`TauCeti.SmoothAlmostComplexStructure.exists_norm_delBar_sub_smul_le_of_isCompact`), and these
errors go into `A`.

## Main results

* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_of_isCompact`: the basic estimate
  for one weight, for forms supported in a fixed compact set.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SymplecticGeometry

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The basic estimate on a compact set, for one weight.** Let `M` be a complex manifold with a
smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `L ⊆ M` compact, and `ρ` smooth on an open
set `W ⊇ L` and strictly plurisubharmonic at every point of `L`. Then there are constants
`a > 0`, `A ≥ 0` and `C ≥ 0` with the following property. Let `Ω ⊆ M` be open, `t ≥ 0`, `χ`
smooth on `Ω`, and `l : M → ℝ` nonnegative on `Ω` with `l x * ⟪v, v⟫ ≤ Re L_χ(x)(v, v)` for all
`x ∈ Ω` and all tangent vectors `v` at `x`, `L_χ` being the Levi form. Let `ψ = t • ρ + χ`. Then
every smooth `(0,1)`-form `f` whose support lies in `L ∩ Ω` satisfies
`∫_Ω (a t - A + a l) |f|² e^{-ψ} dμ ≤ C (∫_Ω |ϑ_ψ f|² e^{-ψ} dμ + ∫_Ω |∂̄f|² e^{-ψ} dμ)`, where
`ϑ_ψ` is the formal adjoint of `∂̄` for the weight `ψ` and the norms of forms are those of the
Hermitian Gram products. -/
theorem exists_setIntegral_mul_norm_sq_mul_exp_le_of_isCompact {L W : Set M} (hL : IsCompact L)
    (hW : IsOpen W) (hLW : L ⊆ W) {ρ : M → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0,
      ∀ Ω : Set M, IsOpen Ω → ∀ t : ℝ, 0 ≤ t → ∀ χ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω →
      ∀ l : M → ℝ, (∀ x ∈ Ω, 0 ≤ l x) →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x, l x * ⟪v, v⟫ ≤ (manifoldLeviForm E χ x v v).re) →
      ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 1,
      f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 →
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ L ∩ Ω →
      ∫ x in Ω, (a * t - A + a * l x) *
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        C * (∫ x in Ω, ‖(SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun
              (t • ρ + χ) f x‖ ^ 2 * Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M +
          ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
              (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val x)‖ ^ 2 *
            Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M) := by
  classical
  have : FiniteDimensional ℝ E := .complexToReal E
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set μ := riemannianVolume 𝓘(ℝ, E) M
  -- The local estimate at each point of `L`, and a partition of unity subordinate to it.
  choose U hUo hpU a ha A hA C hC hest using fun p : L ↦
    (hsp p p.property).exists_setIntegral_mul_norm_sq_mul_exp_le hW (hLW p.property) hρ
  obtain ⟨s, θ, hθU, hθc, hθ0, hθ1, hθL⟩ := hL.exists_finset_contMDiff_sum_eq_one 𝓘(ℝ, E)
    (n := (∞ : ℕ∞ω)) le_rfl (U := fun p ↦ U p ∩ W) (fun p ↦ (hUo p).inter hW)
    fun x hx ↦ ⟨⟨x, hx⟩, hpU _, hLW hx⟩
  have hθle (j : L) (hj : j ∈ s) (x : M) : θ j x ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ hθ0 i x) hj).trans (hθ1 x)
  choose D _hD hθD using fun j ↦ (hθc j).exists_pos_bound_norm_mvfderiv
    ((θ j).contMDiff.of_le (by simp))
  obtain ⟨K₁, hK₁, hθK₁⟩ := J.exists_norm_toWithHermitianGram_dbarFunction_ofReal_le_of_isCompact hL
  obtain ⟨K₂, hK₂, hθK₂⟩ := J.exists_norm_delBar_sub_smul_le_of_isCompact hL
  -- The constants.
  set a₀ := (∑ j ∈ s, (a j)⁻¹ + 1)⁻¹
  have hsa : 0 ≤ ∑ j ∈ s, (a j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.2 (ha j)).le
  have ha₀ : 0 < a₀ := inv_pos.2 (by linarith)
  have ha₀j (j : L) (hj : j ∈ s) : a₀ ≤ a j := by
    rw [inv_le_comm₀ (by linarith) (ha j)]
    linarith [Finset.single_le_sum (f := fun j ↦ (a j)⁻¹) (fun i _ ↦ (inv_pos.2 (ha i)).le) hj]
  set N : ℝ := (s.card : ℝ)
  have hN1 : (0 : ℝ) < N + 1 := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
  set Er : L → ℝ := fun j ↦ 2 * ((K₁ * D j) ^ 2 + (K₂ * D j) ^ 2)
  refine ⟨a₀ / (N + 1), div_pos ha₀ hN1, ∑ j ∈ s, (A j + C j * Er j),
    Finset.sum_nonneg fun j _ ↦ add_nonneg (hA j) (mul_nonneg (hC j) (by positivity)),
    2 * ∑ j ∈ s, C j, mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ ↦ hC j),
    fun Ω hΩ t ht χ hχ l hl0 hlL f hf hfL ↦ ?_⟩
  set ψ := t • ρ + χ
  set O := Ω ∩ W
  have hO : IsOpen O := hΩ.inter hW
  have hψO : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ O :=
    (((contMDiffOn_const : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M ↦ t) O).mul
      (hρ.mono inter_subset_right)).congr fun x _ ↦ by simp).add (hχ.mono inter_subset_left)
  set Kf := tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hKfL : Kf ⊆ L := fun x hx ↦ (hfL hx).1
  have hKfO : Kf ⊆ O := fun x hx ↦ ⟨(hfL hx).2, hLW (hfL hx).1⟩
  have hKf : IsCompact Kf := hL.of_isClosed_subset (isClosed_tsupport _) hKfL
  have hf0 {x : M} (hx : x ∉ Kf) : f.val x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hdf0 {x : M} (hx : x ∉ Kf) : (J.delBar f).val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (J.tsupport_delBar_subset f h)
  -- Functions continuous on `O` and vanishing off the support of `f` are integrable.
  have hint {g : M → ℝ} (hg : ContinuousOn g O) (h0 : ∀ x ∉ Kf, g x = 0) : Integrable g μ :=
    (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h0)).1
      ((hg.mono hKfO).integrableOn_compact hKf)
  set q : M → ℝ := fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2
  set P : M → ℝ := fun x ↦ ‖J.dbarFormalAdjointFun ψ f x‖ ^ 2
  set Q : M → ℝ := fun x ↦
    ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar f).val x)‖ ^ 2
  set e : M → ℝ := fun x ↦ Real.exp (-ψ x)
  have hq0 {x : M} (hx : x ∉ Kf) : q x = 0 := by simp [q, hf0 hx]
  have hP0 {x : M} (hx : x ∉ Kf) : P x = 0 := by simp [P, J.dbarFormalAdjointFun_eq_zero ψ hx]
  have hQ0 {x : M} (hx : x ∉ Kf) : Q x = 0 := by simp [Q, hdf0 hx]
  have hqc : Continuous q :=
    (SmoothForm.continuous_toWithHermitianGram f).norm_bundle_of_continuousFiberNorm.pow 2
  have hQc : Continuous Q :=
    (SmoothForm.continuous_toWithHermitianGram (J.delBar f)).norm_bundle_of_continuousFiberNorm.pow
      2
  have hPc : ContinuousOn P O :=
    (J.contMDiffOn_dbarFormalAdjointFun hO hψO f).continuousOn.norm.pow 2
  have hec : ContinuousOn e O := Real.continuous_exp.comp_continuousOn hψO.continuousOn.neg
  have hθc' (j : L) : Continuous fun x ↦ θ j x ^ 2 := (θ j).contMDiff.continuous.pow 2
  have iq : Integrable (fun x ↦ q x * e x) μ :=
    hint (hqc.continuousOn.mul hec) fun x hx ↦ by simp [hq0 hx]
  have iP (j : L) : Integrable (fun x ↦ θ j x ^ 2 * P x * e x) μ :=
    hint (((hθc' j).continuousOn.mul hPc).mul hec) fun x hx ↦ by simp [hP0 hx]
  have iQ (j : L) : Integrable (fun x ↦ θ j x ^ 2 * Q x * e x) μ :=
    hint (((hθc' j).continuousOn.mul hQc.continuousOn).mul hec) fun x hx ↦ by simp [hQ0 hx]
  have he0 (x : M) : 0 ≤ e x := (Real.exp_pos _).le
  -- The norm of a real multiple of a form.
  have hsm (k : ℕ) (x : M) (r : ℝ) (v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ) :
      ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M k x (r • v)‖ =
        |r| * ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M k x v‖ := by
    rw [show r • v = (r : ℂ) • v from (Complex.coe_smul r v).symm, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
  -- The integrals for each `θⱼ f`.
  set g : L → SmoothForm 𝓘(ℝ, E) M ℂ 1 := fun j ↦ SmoothForm.funSMulₗ (θ j) f
  have hg (j : L) (x : M) : (g j).val x = θ j x • f.val x :=
    congrFun (SmoothForm.coe_funSMulₗ (θ j) f) x
  have hgK (j : L) : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (g j).val ⊆ Kf := by
    rw [show (g j).val = fun x ↦ θ j x • f.val x from funext (hg j)]
    exact tsupport_smul_subset_right (X := M) (α := E [⋀^Fin 1]→L[ℝ] ℂ) (fun x ↦ θ j x) f.val
  have hgU (j : L) : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (g j).val ⊆ U j ∩ Ω := by
    intro x hx
    have hθx : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (g j).val ⊆ tsupport (θ j) := by
      rw [show (g j).val = fun x ↦ θ j x • f.val x from funext (hg j)]
      exact tsupport_smul_subset_left (X := M) (α := E [⋀^Fin 1]→L[ℝ] ℂ) (fun x ↦ θ j x) f.val
    exact ⟨(hθU j (hθx hx)).1, (hfL (hgK j hx)).2⟩
  have hθd (j : L) : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ) (θ j) univ :=
    ((θ j).contMDiff.mdifferentiable (by simp)).mdifferentiableOn
  have hloc (j : L) : ∫ x in Ω, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x ∂μ ≤
      C j * (∫ x in Ω, ‖J.dbarFormalAdjointFun ψ (g j) x‖ ^ 2 * e x ∂μ +
        ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar (g j)).val x)‖
          ^ 2 * e x ∂μ) := by
    refine le_of_eq_of_le (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_)
      (hest j Ω hΩ t ht χ hχ l hl0 hlL (g j) (hf.funSMulₗ _) (hgU j))
    simp only [q, e, ψ, hg, hsm, mul_pow, sq_abs]
  have hϑ (j : L) (hj : j ∈ s) :
      ∫ x in Ω, ‖J.dbarFormalAdjointFun ψ (g j) x‖ ^ 2 * e x ∂μ ≤
        2 * ∫ x in Ω, P x * e x ∂μ + 2 * (K₁ * D j) ^ 2 * ∫ x in Ω, q x * e x ∂μ := by
    have hpt (x : M) : ‖J.dbarFormalAdjointFun ψ (g j) x‖ ^ 2 * e x ≤
        2 * (θ j x ^ 2 * P x * e x) + 2 * (K₁ * D j) ^ 2 * (q x * e x) := by
      by_cases hx : x ∈ Kf
      · have h1 := J.norm_dbarFormalAdjointFun_sub_mul_le ψ isOpen_univ (hθd j) (subset_univ _)
          (hg j) x
        have h2 := (hθK₁ x (hKfL hx) (θ j)).trans
          (mul_le_mul_of_nonneg_left (hθD j x) hK₁)
        have h3 := norm_sub_norm_le (J.dbarFormalAdjointFun ψ (g j) x)
          ((θ j x : ℂ) * J.dbarFormalAdjointFun ψ f x)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h3
        have hn : 0 ≤ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ :=
          norm_nonneg _
        have h2' := mul_le_mul_of_nonneg_right h2 hn
        set n := ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖
        have h4 : ‖J.dbarFormalAdjointFun ψ (g j) x‖ ≤
            |θ j x| * ‖J.dbarFormalAdjointFun ψ f x‖ + K₁ * D j * n := by
          linarith
        have h5 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans add_sq_le
        simp only [mul_pow, sq_abs] at h5
        have h6 := mul_le_mul_of_nonneg_right h5 (he0 x)
        simp only [P, q]
        linear_combination h6
      · rw [J.dbarFormalAdjointFun_eq_zero ψ fun h ↦ hx (hgK j h)]
        simp [hP0 hx, hq0 hx]
    have hθP : ∫ x in Ω, θ j x ^ 2 * P x * e x ∂μ ≤ ∫ x in Ω, P x * e x ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) ?_
        (ae_of_all _ fun x ↦ ?_)
      · exact (hint (hPc.mul hec) fun x hx ↦ by simp [hP0 hx]).integrableOn
      · beta_reduce
        rw [mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hθ0 j x) (hθle j hj x))
    calc ∫ x in Ω, ‖J.dbarFormalAdjointFun ψ (g j) x‖ ^ 2 * e x ∂μ
        ≤ ∫ x in Ω, (2 * (θ j x ^ 2 * P x * e x) + 2 * (K₁ * D j) ^ 2 * (q x * e x)) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) ?_ (ae_of_all _ hpt)
          exact (((iP j).const_mul 2).add (iq.const_mul (2 * (K₁ * D j) ^ 2))).integrableOn
      _ = 2 * ∫ x in Ω, θ j x ^ 2 * P x * e x ∂μ +
          2 * (K₁ * D j) ^ 2 * ∫ x in Ω, q x * e x ∂μ := by
          rw [integral_add ((iP j).const_mul 2).integrableOn
            (iq.const_mul (2 * (K₁ * D j) ^ 2)).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by gcongr
  have hdel (j : L) (hj : j ∈ s) :
      ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar (g j)).val x)‖
          ^ 2 * e x ∂μ ≤
        2 * ∫ x in Ω, Q x * e x ∂μ + 2 * (K₂ * D j) ^ 2 * ∫ x in Ω, q x * e x ∂μ := by
    have hpt (x : M) :
        ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar (g j)).val x)‖ ^ 2 *
          e x ≤ 2 * (θ j x ^ 2 * Q x * e x) + 2 * (K₂ * D j) ^ 2 * (q x * e x) := by
      by_cases hx : x ∈ Kf
      · have h1 := hθK₂ isOpen_univ (θ j).contMDiff.contMDiffOn (subset_univ _) (hg j) x
          (hKfL hx)
        have h3 := norm_add_le (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
          ((J.delBar (g j)).val x - θ j x • (J.delBar f).val x))
          (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x (θ j x • (J.delBar f).val x))
        rw [← map_add, sub_add_cancel, hsm] at h3
        have hn : 0 ≤ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ :=
          norm_nonneg _
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hθD j x) hK₂) hn
        set n := ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖
        set m := ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar f).val x)‖
        have h4 : ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar (g j)).val x)‖
            ≤ |θ j x| * m + K₂ * D j * n := by
          linarith
        have h5 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans add_sq_le
        simp only [mul_pow, sq_abs] at h5
        have h6 := mul_le_mul_of_nonneg_right h5 (he0 x)
        simp only [Q, q]
        linear_combination h6
      · have h0 : (J.delBar (g j)).val x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hx (hgK j (J.tsupport_delBar_subset (g j) h))
        simp [h0, hQ0 hx, hq0 hx]
    have hθQ : ∫ x in Ω, θ j x ^ 2 * Q x * e x ∂μ ≤ ∫ x in Ω, Q x * e x ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) ?_
        (ae_of_all _ fun x ↦ ?_)
      · exact (hint (hQc.continuousOn.mul hec) fun x hx ↦ by simp [hQ0 hx]).integrableOn
      · beta_reduce
        rw [mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hθ0 j x) (hθle j hj x))
    calc ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
            ((J.delBar (g j)).val x)‖ ^ 2 * e x ∂μ
        ≤ ∫ x in Ω, (2 * (θ j x ^ 2 * Q x * e x) + 2 * (K₂ * D j) ^ 2 * (q x * e x)) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) ?_ (ae_of_all _ hpt)
          exact (((iQ j).const_mul 2).add (iq.const_mul (2 * (K₂ * D j) ^ 2))).integrableOn
      _ = 2 * ∫ x in Ω, θ j x ^ 2 * Q x * e x ∂μ +
          2 * (K₂ * D j) ^ 2 * ∫ x in Ω, q x * e x ∂μ := by
          rw [integral_add ((iQ j).const_mul 2).integrableOn
            (iq.const_mul (2 * (K₂ * D j) ^ 2)).integrableOn, integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by gcongr
  set IP := ∫ x in Ω, P x * e x ∂μ
  set IQ := ∫ x in Ω, Q x * e x ∂μ
  set Iq := ∫ x in Ω, q x * e x ∂μ
  have hloc₂ (j : L) (hj : j ∈ s) :
      ∫ x in Ω, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x ∂μ ≤
        C j * (2 * (IP + IQ) + Er j * Iq) := by
    refine (hloc j).trans (mul_le_mul_of_nonneg_left ?_ (hC j))
    have := add_le_add (hϑ j hj) (hdel j hj)
    simp only [Er]
    linarith
  have hIP : 0 ≤ IP := integral_nonneg fun x ↦ mul_nonneg (by simp only [P]; positivity) (he0 x)
  have hIQ : 0 ≤ IQ := integral_nonneg fun x ↦ mul_nonneg (by simp only [Q]; positivity) (he0 x)
  set a' := a₀ / (N + 1)
  set A' := ∑ j ∈ s, (A j + C j * Er j)
  -- The goal, written with the abbreviations above (which the `set`s did not fold into it).
  change ∫ x in Ω, (a' * t - A' + a' * l x) * q x * e x ∂μ ≤ (2 * ∑ j ∈ s, C j) * (IP + IQ)
  by_cases hG : IntegrableOn (fun x ↦ (a' * t - A' + a' * l x) * q x * e x) Ω μ
  swap
  · rw [integral_undef hG]
    exact mul_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ ↦ hC j))
      (add_nonneg hIP hIQ)
  have hTq : IntegrableOn (fun x ↦ (t + l x) * q x * e x) Ω μ := by
    have := (hG.add (iq.integrableOn.const_mul A')).const_mul a'⁻¹
    refine IntegrableOn.congr_fun this (fun x _ ↦ ?_) hΩ.measurableSet
    have : a' ≠ 0 := (div_pos ha₀ hN1).ne'
    simp only [Pi.add_apply]
    field_simp
    ring
  have hH (j : L) (hj : j ∈ s) :
      IntegrableOn (fun x ↦ (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x) Ω μ := by
    have := ((hTq.const_mul (a j)).sub (iq.integrableOn.const_mul (A j))).bdd_mul
      (c := 1) (hθc' j).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (hθ0 j x) (hθle j hj x))
    refine IntegrableOn.congr_fun this (fun x _ ↦ ?_) hΩ.measurableSet
    simp only [Pi.sub_apply]
    ring
  have hpt (x : M) (hx : x ∈ Ω) :
      (a' * t - A' + a' * l x) * q x * e x + (∑ j ∈ s, C j * Er j) * (q x * e x) ≤
        ∑ j ∈ s, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x := by
    by_cases hxK : x ∈ Kf
    swap
    · simp [hq0 hxK]
    have hxL := hKfL hxK
    set S := ∑ j ∈ s, θ j x ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hS1 : 1 ≤ N * S := by
      have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j ↦ θ j x)
      rw [hθL x hxL, one_pow] at this
      exact this
    have hT : 0 ≤ t + l x := add_nonneg ht (hl0 x hx)
    have ha' : a' ≤ a₀ * S := by
      have hS1' : 1 ≤ S * (N + 1) := by rw [mul_add, mul_one, mul_comm]; linarith
      rw [div_le_iff₀ hN1, mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hS1' ha₀.le
    have hSa : a₀ * S ≤ ∑ j ∈ s, a j * θ j x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (ha₀j j hj) (sq_nonneg _)
    have hSA : ∑ j ∈ s, A j * θ j x ^ 2 ≤ ∑ j ∈ s, A j := Finset.sum_le_sum fun j hj ↦
      mul_le_of_le_one_right (hA j) (pow_le_one₀ (hθ0 j x) (hθle j hj x))
    have hsum : ∑ j ∈ s, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x =
        ((t + l x) * ∑ j ∈ s, a j * θ j x ^ 2 - ∑ j ∈ s, A j * θ j x ^ 2) * (q x * e x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hk : (t + l x) * a' - ∑ j ∈ s, A j ≤
        (t + l x) * ∑ j ∈ s, a j * θ j x ^ 2 - ∑ j ∈ s, A j * θ j x ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (ha'.trans hSa) hT]
    have hqe : 0 ≤ q x * e x := mul_nonneg (by simp only [q]; positivity) (he0 x)
    have := mul_le_mul_of_nonneg_right hk hqe
    rw [hsum]
    simp only [A', Finset.sum_add_distrib] at this ⊢
    linear_combination this
  have h1 : ∫ x in Ω, (a' * t - A' + a' * l x) * q x * e x ∂μ + (∑ j ∈ s, C j * Er j) * Iq =
      ∫ x in Ω, ((a' * t - A' + a' * l x) * q x * e x +
        (∑ j ∈ s, C j * Er j) * (q x * e x)) ∂μ := by
    rw [integral_add hG (iq.integrableOn.const_mul _), integral_const_mul]
  have h2 : ∫ x in Ω, ((a' * t - A' + a' * l x) * q x * e x +
        (∑ j ∈ s, C j * Er j) * (q x * e x)) ∂μ ≤
      ∫ x in Ω, ∑ j ∈ s, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x ∂μ := by
    refine setIntegral_mono_on ?_ (integrable_finsetSum _ fun j hj ↦ hH j hj)
      hΩ.measurableSet hpt
    exact hG.add (iq.integrableOn.const_mul _)
  have h3 := integral_finsetSum (μ := μ.restrict Ω) s fun j hj ↦ hH j hj
  have h4 := Finset.sum_le_sum hloc₂
  have h5 : ∑ j ∈ s, C j * (2 * (IP + IQ) + Er j * Iq) =
      (2 * ∑ j ∈ s, C j) * (IP + IQ) + (∑ j ∈ s, C j * Er j) * Iq := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

end SymplecticGeometry

end
