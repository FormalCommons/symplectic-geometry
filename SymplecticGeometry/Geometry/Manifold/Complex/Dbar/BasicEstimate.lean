/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.LocalBasicEstimate
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.WeakFormalAdjoint
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.AlmostComplexType
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Support
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.Algebra.Order.Chebyshev
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Smooth

/-!
# The basic estimate for compactly supported `(0,1)`-forms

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
by `N + 1`. On the right, `|ϑ_ψ (θⱼ f)|² ≤ 2 (θⱼ² |ϑ_ψ f|² + (B |f|)²)` and
`|∂̄(θⱼ f)|² ≤ 2 (θⱼ² |∂̄f|² + (B |f|)²)` where `|∂̄θⱼ| ≤ B`
(`TauCeti.SmoothAlmostComplexStructure.norm_dbarFormalAdjointFun_sq_le_of_val_eq_smul` and
`TauCeti.SmoothAlmostComplexStructure.norm_delBar_sq_le_of_val_eq_smul`), with `B` a multiple of
a bound on `‖dθⱼ‖` (`exists_norm_toWithHermitianGram_dbarFunction_ofReal_le_of_isCompact`), and
these errors go into `A`.

* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add`:
  the same estimate for the three weights `φ₁ = t ρ + χ - 2 σ`, `φ₂ = t ρ + χ - σ` and
  `φ₃ = t ρ + χ` of Hörmander's density argument, with `l` measurable, in terms of the weak
  operators `T = weakDbar E Ω φ₁ φ₂` and `S = weakDbarOne E Ω φ₂ φ₃` of
  `Geometry/Manifold/Complex/Dbar/Weak.lean`: for the class `F` of `f` of weight `φ₂`,
  `∫_Ω (a t - A + a l - C ‖dσ‖²) |f|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)`.

For the second, the first is applied with `ψ = φ₃`. Changing the weight of `ϑ` from `φ₃` to
`φ₂ = φ₃ - σ` costs `2 K² ∫_Ω ‖dσ‖² |f|² e^{-φ₃} dμ`
(`exists_setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_le_of_isCompact`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`), which goes into the term in `‖dσ‖²`. Since
`φ₁ - 2 φ₂ = -φ₃`, `‖T† F‖²` is `∫_Ω |ϑ_{φ₂} f|² e^{-φ₃} dμ`
(`SymplecticGeometry.norm_adjoint_weakDbar_sq`), and `‖S F‖²` is `∫_Ω |∂̄f|² e^{-φ₃} dμ`
(`SymplecticGeometry.norm_weakDbarOne_sq_of_isOfType`). The measurability of `l` makes the term
in `‖dσ‖²` integrable whenever the left side is.

## Main results

* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_of_isCompact`: the basic estimate
  for one weight, for forms supported in a fixed compact set.
* `SymplecticGeometry.exists_setIntegral_mul_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add`: the
  basic estimate for compactly supported `(0,1)`-forms, for the three weights and the weak
  operators.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.2 and §5.2.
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

/-- The pointwise step of the gluing: if `0 ≤ θⱼ ≤ 1` and `∑ⱼ θⱼ = 1` over `s`, `0 < a₀ ≤ aⱼ`,
`0 ≤ Aⱼ` and `0 ≤ T`, then `a₀ / (N + 1) * T - ∑ⱼ Aⱼ ≤ ∑ⱼ (aⱼ T - Aⱼ) θⱼ²`, for `N` the
cardinality of `s`. -/
private theorem div_card_add_one_mul_sub_sum_le_sum_mul_sq {ι : Type*} {s : Finset ι}
    {θ a A : ι → ℝ} {a₀ T : ℝ} (hθ0 : ∀ j ∈ s, 0 ≤ θ j) (hθ1 : ∀ j ∈ s, θ j ≤ 1)
    (hθ : ∑ j ∈ s, θ j = 1) (ha₀ : 0 < a₀) (ha : ∀ j ∈ s, a₀ ≤ a j) (hA : ∀ j ∈ s, 0 ≤ A j)
    (hT : 0 ≤ T) :
    a₀ / ((s.card : ℝ) + 1) * T - ∑ j ∈ s, A j ≤ ∑ j ∈ s, (a j * T - A j) * θ j ^ 2 := by
  set S := ∑ j ∈ s, θ j ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  -- By the Cauchy–Schwarz inequality, `1 = (∑ⱼ θⱼ)² ≤ N ∑ⱼ θⱼ²`.
  have hS1 : 1 ≤ S * ((s.card : ℝ) + 1) := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := θ)
    rw [hθ, one_pow] at this
    rw [mul_add, mul_one, mul_comm]
    linarith
  have ha' : a₀ / ((s.card : ℝ) + 1) ≤ a₀ * S := by
    rw [div_le_iff₀ (by positivity), mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hS1 ha₀.le
  have hSa : a₀ * S ≤ ∑ j ∈ s, a j * θ j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (ha j hj) (sq_nonneg _)
  have hSA : ∑ j ∈ s, A j * θ j ^ 2 ≤ ∑ j ∈ s, A j := Finset.sum_le_sum fun j hj ↦
    mul_le_of_le_one_right (hA j hj) (pow_le_one₀ (hθ0 j hj) (hθ1 j hj))
  have hsum : ∑ j ∈ s, (a j * T - A j) * θ j ^ 2 =
      T * ∑ j ∈ s, a j * θ j ^ 2 - ∑ j ∈ s, A j * θ j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_left (ha'.trans hSa) hT]

/-- The summation step of the gluing. Let `0 ≤ θⱼ ≤ 1` be a.e. strongly measurable, with
`∑ⱼ θⱼ = 1` where `q ≠ 0`, let `0 < a₀ ≤ aⱼ`, `0 ≤ Aⱼ`, `0 ≤ Cⱼ`, `0 ≤ t`, `0 ≤ l` on `Ω` and
`0 ≤ X`, with `q` and `e` nonnegative and `q e` integrable on `Ω`. If each piece satisfies
`∫_Ω (aⱼ t - Aⱼ + aⱼ l) θⱼ² q e ≤ Cⱼ (2 X + Erⱼ ∫_Ω q e)`, then
`∫_Ω (a t - A + a l) q e ≤ 2 (∑ⱼ Cⱼ) X` for `a = a₀ / (N + 1)` and `A = ∑ⱼ (Aⱼ + Cⱼ Erⱼ)`, `N`
being the cardinality of `s`. -/
private theorem setIntegral_le_of_forall_setIntegral_mul_sq_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Finset ι} {θ : ι → α → ℝ} {q e l : α → ℝ} {a A C Er : ι → ℝ}
    {a₀ t X : ℝ} {Ω : Set α} (hΩ : MeasurableSet Ω)
    (hθm : ∀ j ∈ s, AEStronglyMeasurable (θ j) μ)
    (hθ0 : ∀ j ∈ s, ∀ x, 0 ≤ θ j x) (hθ1 : ∀ j ∈ s, ∀ x, θ j x ≤ 1)
    (hθ : ∀ x, q x ≠ 0 → ∑ j ∈ s, θ j x = 1) (hq0 : ∀ x, 0 ≤ q x) (he0 : ∀ x, 0 ≤ e x)
    (iq : IntegrableOn (fun x ↦ q x * e x) Ω μ) (ha₀ : 0 < a₀) (ha : ∀ j ∈ s, a₀ ≤ a j)
    (hA : ∀ j ∈ s, 0 ≤ A j) (hC : ∀ j ∈ s, 0 ≤ C j) (ht : 0 ≤ t) (hl : ∀ x ∈ Ω, 0 ≤ l x)
    (hX : 0 ≤ X)
    (hloc : ∀ j ∈ s, ∫ x in Ω, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x ∂μ ≤
      C j * (2 * X + Er j * ∫ x in Ω, q x * e x ∂μ)) :
    ∫ x in Ω, (a₀ / ((s.card : ℝ) + 1) * t - ∑ j ∈ s, (A j + C j * Er j) +
        a₀ / ((s.card : ℝ) + 1) * l x) * q x * e x ∂μ ≤ (2 * ∑ j ∈ s, C j) * X := by
  set a' := a₀ / ((s.card : ℝ) + 1)
  set A' := ∑ j ∈ s, (A j + C j * Er j)
  set Iq := ∫ x in Ω, q x * e x ∂μ
  have ha' : 0 < a' := div_pos ha₀ (by positivity)
  by_cases hG : IntegrableOn (fun x ↦ (a' * t - A' + a' * l x) * q x * e x) Ω μ
  swap
  · rw [integral_undef hG]
    exact mul_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg hC)) hX
  -- Each piece is integrable, as `θⱼ² ≤ 1` and `(t + l) q e` is integrable.
  have hTq : IntegrableOn (fun x ↦ (t + l x) * q x * e x) Ω μ := by
    refine IntegrableOn.congr_fun ((hG.add (iq.const_mul A')).const_mul a'⁻¹)
      (fun x _ ↦ ?_) hΩ
    simp only [Pi.add_apply]
    field_simp
    ring
  have hH (j : ι) (hj : j ∈ s) :
      IntegrableOn (fun x ↦ (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x) Ω μ := by
    have := ((hTq.const_mul (a j)).sub (iq.const_mul (A j))).bdd_mul
      (c := 1) ((hθm j hj).pow 2).restrict (ae_of_all _ fun x ↦ by
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hθ0 j hj x) (hθ1 j hj x))
    refine IntegrableOn.congr_fun this (fun x _ ↦ ?_) hΩ
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hpt (x : α) (hx : x ∈ Ω) :
      (a' * t - A' + a' * l x) * q x * e x + (∑ j ∈ s, C j * Er j) * (q x * e x) ≤
        ∑ j ∈ s, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x := by
    by_cases hqx : q x = 0
    · simp [hqx]
    have hk := div_card_add_one_mul_sub_sum_le_sum_mul_sq (fun j hj ↦ hθ0 j hj x)
      (fun j hj ↦ hθ1 j hj x) (hθ x hqx) ha₀ ha hA (add_nonneg ht (hl x hx))
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg (hq0 x) (he0 x))
    rw [Finset.sum_mul] at this
    simp only [A', a', Finset.sum_add_distrib]
    refine le_of_le_of_eq (le_of_eq_of_le ?_ this) (Finset.sum_congr rfl fun j _ ↦ by ring)
    ring
  have h1 : ∫ x in Ω, (a' * t - A' + a' * l x) * q x * e x ∂μ + (∑ j ∈ s, C j * Er j) * Iq =
      ∫ x in Ω, ((a' * t - A' + a' * l x) * q x * e x +
        (∑ j ∈ s, C j * Er j) * (q x * e x)) ∂μ := by
    rw [integral_add hG (iq.const_mul _), integral_const_mul]
  have h2 : ∫ x in Ω, ((a' * t - A' + a' * l x) * q x * e x +
        (∑ j ∈ s, C j * Er j) * (q x * e x)) ∂μ ≤
      ∫ x in Ω, ∑ j ∈ s, (a j * t - A j + a j * l x) * (θ j x ^ 2 * q x) * e x ∂μ :=
    setIntegral_mono_on (hG.add (iq.const_mul _)) (integrable_finsetSum _ hH) hΩ hpt
  have h3 := integral_finsetSum (μ := μ.restrict Ω) s hH
  have h4 := Finset.sum_le_sum hloc
  have h5 : ∑ j ∈ s, C j * (2 * X + Er j * Iq) =
      (2 * ∑ j ∈ s, C j) * X + (∑ j ∈ s, C j * Er j) * Iq := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

omit [T2Space M] in
/-- The integrated cut-off step. Let `f` be a smooth `1`-form, `θ² ≤ 1`, and `G`, `R`
nonnegative, with `G = 0` off the support of `f` and `G ≤ 2 (θ² R + (c |f|)²)` on it. If
`R e^{-ψ}` and `|f|² e^{-ψ}` are integrable on `Ω`, then
`∫_Ω G e^{-ψ} ≤ 2 ∫_Ω R e^{-ψ} + 2 c² ∫_Ω |f|² e^{-ψ}`. -/
private theorem setIntegral_mul_exp_le_of_le_sq_mul_add {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    {ψ : M → ℝ} {Ω : Set M} {θ G R : M → ℝ} {c : ℝ}
    (hqi : IntegrableOn (fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x
      (f.val x)‖ ^ 2 * Real.exp (-ψ x)) Ω (riemannianVolume 𝓘(ℝ, E) M))
    (hθ : ∀ x, θ x ^ 2 ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hR0 : ∀ x, 0 ≤ R x)
    (hRi : IntegrableOn (fun x ↦ R x * Real.exp (-ψ x)) Ω (riemannianVolume 𝓘(ℝ, E) M))
    (hG : ∀ x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val,
      G x ≤ 2 * (θ x ^ 2 * R x +
        (c * ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖) ^ 2))
    (hG' : ∀ x ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val, G x = 0) :
    ∫ x in Ω, G x * Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
      2 * ∫ x in Ω, R x * Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M +
        2 * c ^ 2 * ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hRi.const_mul 2) (hqi.const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (hG0 x) (Real.exp_pos _).le)
    ((hRi.const_mul 2).add (hqi.const_mul _)) (ae_of_all _ fun x ↦ ?_)
  have he := (Real.exp_pos (-ψ x)).le
  have hRe := mul_nonneg (hR0 x) he
  dsimp only
  by_cases hx : x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  · have h1 := mul_le_mul_of_nonneg_right (hG x hx) he
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hR0 x) (hθ x)) he
    linear_combination h1 + 2 * h2
  · rw [hG' x hx, zero_mul]
    positivity

/-- One piece of the gluing. Let `f` be a smooth `1`-form with compact support, `ψ` smooth on an
open set `O` containing that support, `θ` smooth with `θ² ≤ 1` and `|∂̄θ| ≤ B` on the support of
`f`, and `g = θ f`. If `∫_Ω w |g|² e^{-ψ} ≤ C (∫_Ω |ϑ_ψ g|² e^{-ψ} + ∫_Ω |∂̄g|² e^{-ψ})` with
`C ≥ 0`, and `|f|² e^{-ψ}` is integrable on `Ω`, then
`∫_Ω w θ² |f|² e^{-ψ} ≤ C (2 (∫_Ω |ϑ_ψ f|² e^{-ψ} + ∫_Ω |∂̄f|² e^{-ψ}) + 4 B² ∫_Ω |f|² e^{-ψ})`.
-/
private theorem setIntegral_mul_sq_mul_le_of_val_eq_smul
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) {f g : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : IsCompact (tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)) {O : Set M} (hO : IsOpen O)
    (hfO : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ O) {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ O) {Ω : Set M}
    (hqi : IntegrableOn (fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x
      (f.val x)‖ ^ 2 * Real.exp (-ψ x)) Ω (riemannianVolume 𝓘(ℝ, E) M))
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hθ : ∀ x, θ x ^ 2 ≤ 1) (hg : ∀ x, g.val x = θ x • f.val x)
    {B : ℝ} (hB : ∀ x ∈ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val,
      ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          (J.dbarFunction (fun y ↦ (θ y : ℂ)) x))‖ ≤ B)
    {w : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hest : ∫ x in Ω, w x * ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (g.val x)‖ ^ 2 *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
      C * (∫ x in Ω, ‖J.dbarFormalAdjointFun ψ g x‖ ^ 2 * Real.exp (-ψ x)
          ∂riemannianVolume 𝓘(ℝ, E) M +
        ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar g).val x)‖ ^ 2 *
          Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M)) :
    ∫ x in Ω, w x * (θ x ^ 2 *
        ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2) *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
      C * (2 * (∫ x in Ω, ‖J.dbarFormalAdjointFun ψ f x‖ ^ 2 * Real.exp (-ψ x)
          ∂riemannianVolume 𝓘(ℝ, E) M +
        ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar f).val x)‖ ^ 2 *
          Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M) +
        4 * B ^ 2 * ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M) := by
  set K := tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hψK : ContinuousOn ψ K := hψ.continuousOn.mono hfO
  have heK : ContinuousOn (fun x ↦ Real.exp (-ψ x)) K :=
    Real.continuous_exp.comp_continuousOn hψK.neg
  -- Functions continuous on `K` and vanishing off it are integrable.
  have hint {u : M → ℝ} (hu : ContinuousOn u K) (h0 : ∀ x ∉ K, u x = 0) :
      IntegrableOn u Ω (riemannianVolume 𝓘(ℝ, E) M) :=
    ((integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h0)).1
      (hu.integrableOn_compact hf)).integrableOn
  have hP := hint ((((J.contMDiffOn_dbarFormalAdjointFun hO hψ f).continuousOn.norm.pow
    2).mono hfO).mul heK) fun x hx ↦ by simp [J.dbarFormalAdjointFun_eq_zero ψ hx]
  have hQ := hint (((SmoothForm.continuous_toWithHermitianGram
    (J.delBar f)).norm_bundle_of_continuousFiberNorm.pow 2).continuousOn.mul heK) fun x hx ↦ by
      simp [show (J.delBar f).val x = 0 from
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (J.tsupport_delBar_subset f h)]
  have hgK : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) g.val ⊆
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := by
    rw [show g.val = fun x ↦ θ x • f.val x from funext hg]
    exact tsupport_smul_subset_right (X := M) (α := E [⋀^Fin 1]→L[ℝ] ℂ) (fun x ↦ θ x) f.val
  have h1 := setIntegral_mul_exp_le_of_le_sq_mul_add hqi hθ (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) hP (fun x hx ↦ J.norm_dbarFormalAdjointFun_sq_le_of_val_eq_smul ψ
      isOpen_univ (θ.contMDiff.mdifferentiable (by simp)).mdifferentiableOn (subset_univ _) hg x
      (hB x hx))
    fun x hx ↦ by simp [J.dbarFormalAdjointFun_eq_zero ψ fun h ↦ hx (hgK h)]
  have h2 := setIntegral_mul_exp_le_of_le_sq_mul_add hqi hθ (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) hQ (fun x hx ↦ J.norm_delBar_sq_le_of_val_eq_smul isOpen_univ
      θ.contMDiff.contMDiffOn (subset_univ _) hg x (hB x hx))
    fun x hx ↦ by
      simp [show (J.delBar g).val x = 0 from
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgK (J.tsupport_delBar_subset g h))]
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    (hest.trans (mul_le_mul_of_nonneg_left ?_ hC))
  · simp only [hg, WithHermitianGram.norm_toWithHermitianGram_real_smul, mul_pow, sq_abs]
  · linarith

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
  -- The local estimate at each point of `L`, and a partition of unity subordinate to it.
  choose U hUo hpU a ha A hA C hC hest using fun p : L ↦
    (hsp p p.property).exists_setIntegral_mul_norm_sq_mul_exp_le hW (hLW p.property) hρ
  obtain ⟨s, θ, hθU, hθc, hθ0, hθ1, hθL⟩ := hL.exists_finset_contMDiff_sum_eq_one 𝓘(ℝ, E)
    (n := (∞ : ℕ∞ω)) le_rfl (U := fun p ↦ U p ∩ W) (fun p ↦ (hUo p).inter hW)
    fun x hx ↦ ⟨⟨x, hx⟩, hpU _, hLW hx⟩
  have hθle (j : L) (hj : j ∈ s) (x : M) : θ j x ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ hθ0 i x) hj).trans (hθ1 x)
  choose D _ hθD using fun j ↦ (hθc j).exists_pos_bound_norm_mvfderiv
    ((θ j).contMDiff.of_le (by simp))
  obtain ⟨K, hK, hθK⟩ := J.exists_norm_toWithHermitianGram_dbarFunction_ofReal_le_of_isCompact hL
  -- The constants: `a₀ ≤ aⱼ` for every `j`.
  set a₀ := (∑ j ∈ s, (a j)⁻¹ + 1)⁻¹
  have hsa : 0 ≤ ∑ j ∈ s, (a j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.2 (ha j)).le
  have ha₀ : 0 < a₀ := inv_pos.2 (by linarith)
  have ha₀j (j : L) (hj : j ∈ s) : a₀ ≤ a j := by
    rw [inv_le_comm₀ (by linarith) (ha j)]
    linarith [Finset.single_le_sum (f := fun j ↦ (a j)⁻¹) (fun i _ ↦ (inv_pos.2 (ha i)).le) hj]
  refine ⟨a₀ / ((s.card : ℝ) + 1), div_pos ha₀ (by positivity),
    ∑ j ∈ s, (A j + C j * (4 * (K * D j) ^ 2)),
    Finset.sum_nonneg fun j _ ↦ add_nonneg (hA j) (mul_nonneg (hC j) (by positivity)),
    2 * ∑ j ∈ s, C j, mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ ↦ hC j),
    fun Ω hΩ t ht χ hχ l hl0 hlL f hf hfL ↦ ?_⟩
  set ψ := t • ρ + χ
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ (Ω ∩ W) :=
    (((contMDiffOn_const : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M ↦ t) (Ω ∩ W)).mul
      (hρ.mono inter_subset_right)).congr fun x _ ↦ by simp).add (hχ.mono inter_subset_left)
  set Kf := tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hKfO : Kf ⊆ Ω ∩ W := fun x hx ↦ ⟨(hfL hx).2, hLW (hfL hx).1⟩
  have hKf : IsCompact Kf := hL.of_isClosed_subset (isClosed_tsupport _) fun x hx ↦ (hfL hx).1
  have hψK : ContinuousOn ψ Kf := hψ.continuousOn.mono hKfO
  have iq : IntegrableOn (fun x ↦ ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x
      (f.val x)‖ ^ 2 * Real.exp (-ψ x)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
    ((integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 fun x hx ↦ by
      simp [show f.val x = 0 from image_eq_zero_of_notMem_tsupport hx])).1
      (((f.continuous_toWithHermitianGram.norm_bundle_of_continuousFiberNorm.pow 2).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hψK.neg)).integrableOn_compact hKf)).integrableOn
  refine setIntegral_le_of_forall_setIntegral_mul_sq_le hΩ.measurableSet
    (fun j _ ↦ (θ j).contMDiff.continuous.aestronglyMeasurable) (fun j _ ↦ hθ0 j) hθle
    (fun x hx ↦ hθL x (hfL (by_contra fun h ↦ hx (by
      simp [show f.val x = 0 from image_eq_zero_of_notMem_tsupport h]))).1)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ (Real.exp_pos _).le)
    iq ha₀ ha₀j (fun j _ ↦ hA j) (fun j _ ↦ hC j)
    ht hl0 (add_nonneg (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity)) fun j hj ↦ ?_
  -- The piece `θⱼ f`.
  have hg (x : M) : (SmoothForm.funSMulₗ (θ j) f).val x = θ j x • f.val x :=
    congrFun (SmoothForm.coe_funSMulₗ (θ j) f) x
  have hgU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (SmoothForm.funSMulₗ (θ j) f).val ⊆ U j ∩ Ω := by
    rw [show (SmoothForm.funSMulₗ (θ j) f).val = fun x ↦ θ j x • f.val x from funext hg]
    exact fun x hx ↦ ⟨(hθU j (tsupport_smul_subset_left (X := M) (α := E [⋀^Fin 1]→L[ℝ] ℂ)
      (fun x ↦ θ j x) f.val hx)).1, (hfL (tsupport_smul_subset_right (X := M)
        (α := E [⋀^Fin 1]→L[ℝ] ℂ) (fun x ↦ θ j x) f.val hx)).2⟩
  have := setIntegral_mul_sq_mul_le_of_val_eq_smul J hKf (hΩ.inter hW) hKfO hψ iq (θ j)
    (fun x ↦ pow_le_one₀ (hθ0 j x) (hθle j hj x)) hg
    (fun x hx ↦ (hθK x (hfL hx).1 (θ j)).trans (mul_le_mul_of_nonneg_left (hθD j x) hK))
    (hC j) (hest j Ω hΩ t ht χ hχ l hl0 hlL _ (hf.funSMulₗ _) hgU)
  linarith

section ThreeWeights

variable [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E]

/-- **The basic estimate for compactly supported `(0,1)`-forms.** Let `M` be a complex manifold
with a smooth Riemannian metric `⟪·, ·⟫` and its volume `μ`, `L ⊆ M` compact, and `ρ` smooth on an
open set `W ⊇ L` and strictly plurisubharmonic at every point of `L`. Then there are constants
`a > 0`, `A ≥ 0` and `C ≥ 0` with the following property. Let `Ω ⊆ M` be open with `ρ` smooth on
`Ω`, `t ≥ 0`, `χ` and `σ` smooth on `Ω`, and `l : M → ℝ` measurable and nonnegative on `Ω` with
`l x * ⟪v, v⟫ ≤ Re L_χ(x)(v, v)` for all `x ∈ Ω` and all tangent vectors `v` at `x`, `L_χ` being
the Levi form. Consider the weights `φ₁ = t ρ + χ - 2 σ`, `φ₂ = t ρ + χ - σ` and `φ₃ = t ρ + χ`,
the weak `∂̄` operators `T = weakDbar E Ω φ₁ φ₂` and `S = weakDbarOne E Ω φ₂ φ₃`, and a smooth
`(0,1)`-form `f` whose support lies in `L ∩ Ω`, represented by `F` among the square-integrable
`(0,1)`-forms of weight `φ₂`. If `F` lies in the domains of the Hilbert adjoint `T†` and of `S`
(as it always does, by `SymplecticGeometry.mem_domain_adjoint_weakDbar` and
`SymplecticGeometry.mem_domain_weakDbarOne_of_isOfType`), then
`∫_Ω (a t - A + a l - C ‖dσ‖²) |f|² e^{-φ₃} dμ ≤ C (‖T† F‖² + ‖S F‖²)`, where the norms of forms
are those of the Hermitian Gram products and `‖dσ‖` is the Riemannian norm of `dσ`. -/
theorem exists_setIntegral_mul_norm_sq_mul_exp_le_norm_adjoint_weakDbar_sq_add {L W : Set M}
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) {ρ : M → ℝ}
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ a > 0, ∃ A ≥ 0, ∃ C ≥ 0,
      ∀ Ω : Set M, IsOpen Ω → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ Ω → ∀ t : ℝ, 0 ≤ t →
      ∀ χ σ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω →
      ∀ l : M → ℝ, Measurable l → (∀ x ∈ Ω, 0 ≤ l x) →
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x, l x * ⟪v, v⟫ ≤ (manifoldLeviForm E χ x v v).re) →
      ∀ f : SmoothForm 𝓘(ℝ, E) M ℂ 1,
      f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 →
      tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ L ∩ Ω →
      ∀ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω (t • ρ + χ - σ)),
      (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω (t • ρ + χ - σ),
        F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x)) →
      ∀ (hT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ)
          (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ))).domain)
        (hS : F ∈ (weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ)).domain),
      ∫ x in Ω, (a * t - A + a * l x - C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2) *
          ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
          Real.exp (-(t • ρ + χ) x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        C * (‖LinearPMap.adjoint (𝕜 := ℂ)
              (weakDbar E Ω (t • ρ + χ - 2 • σ) (t • ρ + χ - σ)) ⟨F, hT⟩‖ ^ 2 +
          ‖weakDbarOne E Ω (t • ρ + χ - σ) (t • ρ + χ) ⟨F, hS⟩‖ ^ 2) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨a, ha, A, hA, C, hC, hest⟩ :=
    exists_setIntegral_mul_norm_sq_mul_exp_le_of_isCompact hL hW hLW hρ hsp
  obtain ⟨K, -, -, hKσ⟩ :=
    J.exists_setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_le_of_isCompact hL
  refine ⟨a, ha, A, hA, 2 * (C + 1) * (1 + K ^ 2), by positivity,
    fun Ω hΩ hρΩ t ht χ σ hχ hσ l hlm hl0 hlL f hf hfL F hF hT hS ↦ ?_⟩
  set C' := 2 * (C + 1) * (1 + K ^ 2) with hC'
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (t • ρ + χ) Ω :=
    (((contMDiffOn_const : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M ↦ t) Ω).mul hρΩ).congr
      fun x _ ↦ by simp).add hχ
  have h1 := hest Ω hΩ t ht χ hχ l hl0 hlL f hf hfL
  generalize t • ρ + χ = ψ at F hF hT hS hψ h1 ⊢
  have hφ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ - σ) Ω := hψ.sub hσ
  have hφ₁ : ContinuousOn (ψ - 2 • σ) Ω := hψ.continuousOn.sub (hσ.continuousOn.const_smul 2)
  set Kf := tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  have hKfΩ : Kf ⊆ Ω := fun x hx ↦ (hfL hx).2
  have hKf : IsCompact Kf := hL.of_isClosed_subset (isClosed_tsupport _) fun x hx ↦ (hfL hx).1
  have hf0 (x : M) (hx : x ∉ Kf) : f.val x = 0 := image_eq_zero_of_notMem_tsupport hx
  set q : M → ℝ := fun x ↦
    ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2
  set e : M → ℝ := fun x ↦ Real.exp (-ψ x)
  -- Functions continuous on `Kf` and vanishing off it are integrable.
  have hint {u : M → ℝ} (hu : ContinuousOn u Kf) (h0 : ∀ x ∉ Kf, u x = 0) :
      IntegrableOn u Ω μ :=
    ((integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 h0)).1
      (hu.integrableOn_compact hKf)).integrableOn
  have heK : ContinuousOn e Kf :=
    (Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg).mono hKfΩ
  have iq : IntegrableOn (fun x ↦ q x * e x) Ω μ :=
    hint ((f.continuous_toWithHermitianGram.norm_bundle_of_continuousFiberNorm.pow
      2).continuousOn.mul heK) fun x hx ↦ by simp [q, hf0 x hx]
  -- The term in `‖dσ‖²`, which is bounded on `Kf`.
  obtain ⟨B, -, hσB⟩ := hKf.exists_pos_bound_norm_mvfderiv (I := 𝓘(ℝ, E)) (f := σ)
    fun x hx ↦ (hσ.contMDiffAt (hΩ.mem_nhds (hKfΩ hx))).of_le (by simp)
  set d : M → ℝ := fun x ↦ ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 * q x * e x
  have hd0 (x : M) : 0 ≤ d x := by positivity
  by_cases hG : IntegrableOn (fun x ↦ (a * t - A + a * l x - C' * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2) *
      q x * e x) Ω μ
  swap
  · rw [integral_undef hG]
    positivity
  -- As `l` is measurable and the left side is integrable, so is the term in `‖dσ‖²`.
  have hHm : AEStronglyMeasurable (fun x ↦ (a * t - A + a * l x) * q x * e x) (μ.restrict Ω) :=
    (((hlm.const_mul a).const_add (a * t - A)).aestronglyMeasurable.mul
      iq.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hdi : IntegrableOn d Ω μ := by
    refine Integrable.mono' (iq.const_mul (B ^ 2))
      (((hHm.sub hG.aestronglyMeasurable).const_mul C'⁻¹).congr
        (ae_of_all _ fun x ↦ ?_)) (ae_of_all _ fun x ↦ ?_)
    · have : C' ≠ 0 := by positivity
      simp only [Pi.sub_apply, d]
      field_simp
      ring
    · by_cases hx : x ∈ Kf
      · rw [Real.norm_of_nonneg (hd0 x), show d x = _ * (q x * e x) from mul_assoc _ _ _]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hσB x hx) 2)
          (by positivity)
      · simp [d, q, hf0 x hx]
  have hHG : ∫ x in Ω, (a * t - A + a * l x) * q x * e x ∂μ =
      ∫ x in Ω, (a * t - A + a * l x - C' * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2) * q x * e x ∂μ +
        C' * ∫ x in Ω, d x ∂μ := by
    rw [← integral_const_mul, ← integral_add hG (hdi.const_mul _)]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by simp only [d]; ring
  -- Changing the weight of the formal adjoint from `ψ` to `ψ - σ`.
  have hP : ∫ x in Ω, ‖J.dbarFormalAdjointFun ψ f x‖ ^ 2 * e x ∂μ ≤
      2 * ∫ x in Ω, ‖J.dbarFormalAdjointFun (ψ - σ) f x‖ ^ 2 * e x ∂μ +
        2 * K ^ 2 * ∫ x in Ω, d x ∂μ :=
    hKσ Ω hΩ ψ σ hψ hσ f hfL
  -- The norms of `T† F` and `S F`; for the first, `φ₁ - 2 φ₂ = -ψ`.
  have hTn : ‖LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω (ψ - 2 • σ) (ψ - σ)) ⟨F, hT⟩‖ ^ 2 =
      ∫ x in Ω, ‖J.dbarFormalAdjointFun (ψ - σ) f x‖ ^ 2 * e x ∂μ := by
    rw [norm_adjoint_weakDbar_sq hΩ hφ₁ hφ₂ hKf hKfΩ hF]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    simp only [e, Pi.sub_apply, Pi.smul_apply]
    congr 2
    ring
  have hSn := norm_weakDbarOne_sq_of_isOfType hΩ (hφ₂.continuousOn.aemeasurable hΩ.measurableSet)
    hψ.continuousOn (hF.mono fun x hx ↦ by rw [hx, ContinuousLinearEquiv.symm_apply_apply]) hf hKf
    hKfΩ hf0 hS
  -- Putting the pieces together.
  replace h1 : ∫ x in Ω, (a * t - A + a * l x) * q x * e x ∂μ ≤
      C * (∫ x in Ω, ‖J.dbarFormalAdjointFun ψ f x‖ ^ 2 * e x ∂μ +
        ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x ((J.delBar f).val x)‖ ^ 2 *
          e x ∂μ) := h1
  rw [hTn, hSn]
  have hD : 0 ≤ ∫ x in Ω, d x ∂μ := integral_nonneg hd0
  have hP₂ : 0 ≤ ∫ x in Ω, ‖J.dbarFormalAdjointFun (ψ - σ) f x‖ ^ 2 * e x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hQ : 0 ≤ ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
      ((J.delBar f).val x)‖ ^ 2 * e x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have k1 := mul_nonneg (show 0 ≤ C' - 2 * C * K ^ 2 by rw [hC']; nlinarith [sq_nonneg K]) hD
  have k2 := mul_nonneg (show 0 ≤ C' - 2 * C by rw [hC']; nlinarith [sq_nonneg K]) hP₂
  have k3 := mul_nonneg (show 0 ≤ C' - C by rw [hC']; nlinarith [sq_nonneg K]) hQ
  nlinarith [mul_le_mul_of_nonneg_left hP hC]

end ThreeWeights

end SymplecticGeometry

end
