/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Liouville field of a sum that changes only to second order

Let `M` be a complex manifold, `J` its complex structure, and for a smooth real function `f` let
`ω_f = d(-df ∘ J)` and `X_f = dCLiouvilleField f` its Liouville field. This file shows that
adding to `φ₁` a weighted sum `∑ ρᵢ qᵢ` of corrections `qᵢ` that vanish to first order at `x`
keeps strict plurisubharmonicity and the Liouville field at `x`, as soon as each
`φ₁ + qᵢ` with `ρᵢ(x) > 0`, and `φ₁` itself where the weights sum to less than `1`, have them.

At `x` the sum has the differential of `φ₁`, and its Levi form is
`(1 - ∑ ρᵢ(x)) L_φ₁ + ∑ ρᵢ(x) L_(φ₁ + qᵢ)`, by Tau Ceti's
`TauCeti.manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero` for each term whose weight does
not vanish near `x`. A convex combination of positive Levi forms is positive, and the identity
`ω_f(v, J w) = 4 Re L_f(v, w)` (`mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`)
turns the equations `ω(v, J w) = dφ₁(w)` of the pieces into that of the sum, so that
`dCLiouvilleField_eq_of_forall` gives its field.

This is the step of the proof of Cieliebak–Eliashberg, Lemma 8.7, that glues local Stein germs
with a partition of unity.

## Main results

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq`:
  the sum `φ₁ + ∑ ρᵢ qᵢ` is strictly plurisubharmonic at `x` with Liouville field `v`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7
-/

public section

noncomputable section

open Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Each term `ρ q` of the sum, with `q` vanishing to first order at `x` wherever `ρ` does not
vanish near `x`, has Levi form `ρ(x) L_q` and differential `0` at `x`. -/
private theorem manifoldLeviForm_mul_eq_and_mvfderiv_eq_zero {ρ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hq : x ∈ tsupport ρ → q x = 0 ∧ mvfderiv 𝓘(ℝ, E) q x = 0) :
    manifoldLeviForm E (ρ * q) x = (ρ x : ℂ) • manifoldLeviForm E q x ∧
      mvfderiv 𝓘(ℝ, E) (ρ * q) x = 0 := by
  rw [ContMDiffMap.coe_mul]
  by_cases hx : x ∈ tsupport ρ
  · obtain ⟨h₀, h₁⟩ := hq hx
    refine ⟨manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero
      (ρ.contMDiff.contMDiffAt.of_le (by simp)) (q.contMDiff.contMDiffAt.of_le (by simp)) h₀ h₁,
      ?_⟩
    rw [mvfderiv_mul (ρ.contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff.mdifferentiableAt (by simp)), h₀, h₁, smul_zero, zero_smul, add_zero]
  · -- Off the support of `ρ`, the product vanishes near `x`.
    have hev : (ρ * q : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    rw [manifoldLeviForm_congr_of_eventuallyEq hev, manifoldLeviForm_const, hev.mvfderiv_eq,
      mvfderiv_const, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_smul]
    exact ⟨rfl, rfl⟩

variable [FiniteDimensional ℂ E]

/-- **The Liouville field of a sum that changes only to second order.** Let `ρᵢ` be smooth
weights with `ρᵢ(x) ≥ 0` and `∑ ρᵢ(x) ≤ 1`, and `qᵢ` smooth functions that vanish with their
differentials at `x` whenever `x` lies in the support of `ρᵢ`. Suppose that `φ₁ + qᵢ`, for each
`i` with `ρᵢ(x) > 0`, and `φ₁` itself if `∑ ρᵢ(x) < 1`, are strictly plurisubharmonic at `x`
with Liouville field `v` there. Then so is `φ₁ + ∑ ρᵢ qᵢ`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq
    {α : Type*} {s : Finset α} {φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ρ q : α → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i x) (hρ1 : ∑ i ∈ s, ρ i x ≤ 1)
    (hq : ∀ i ∈ s, x ∈ tsupport (ρ i) → q i x = 0 ∧ mvfderiv 𝓘(ℝ, E) (q i) x = 0)
    (h₁ : ∑ i ∈ s, ρ i x < 1 →
      IsManifoldStrictlyPlurisubharmonicAt E φ₁ x ∧ dCLiouvilleField φ₁ x = v)
    (hi : ∀ i ∈ s, 0 < ρ i x →
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q i) x ∧ dCLiouvilleField (φ₁ + q i) x = v) :
    IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + ∑ i ∈ s, ρ i * q i) x ∧
      dCLiouvilleField (φ₁ + ∑ i ∈ s, ρ i * q i) x = v := by
  have hC (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
    f.contMDiff.contMDiffAt.of_le (by simp)
  have hterm (i : α) (hi : i ∈ s) := manifoldLeviForm_mul_eq_and_mvfderiv_eq_zero (hq i hi)
  -- The Levi form of the sum is the convex combination of those of the pieces.
  have hre (a b : E) : (manifoldLeviForm E (φ₁ + ∑ i ∈ s, ρ i * q i) x a b).re =
      (1 - ∑ i ∈ s, ρ i x) * (manifoldLeviForm E φ₁ x a b).re +
        ∑ i ∈ s, ρ i x * (manifoldLeviForm E (φ₁ + q i) x a b).re := by
    rw [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), ContMDiffMap.coe_sum,
      manifoldLeviForm_sum fun i _ ↦ hC _,
      Finset.sum_congr rfl fun i hi ↦ (hterm i hi).1]
    simp only [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Complex.add_re,
      Complex.re_sum, smul_eq_mul,
      Complex.re_ofReal_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  -- The sum has the differential of `φ₁` at `x`, and so does each `φ₁ + qᵢ` with `ρᵢ(x) > 0`.
  have hd : mvfderiv 𝓘(ℝ, E) (φ₁ + ∑ i ∈ s, ρ i * q i) x = mvfderiv 𝓘(ℝ, E) φ₁ x := by
    rw [ContMDiffMap.coe_add, mvfderiv_add (φ₁.contMDiff.mdifferentiableAt (by simp))
      ((∑ i ∈ s, ρ i * q i).contMDiff.mdifferentiableAt (by simp)), ContMDiffMap.coe_sum,
      Finset.sum_fn, mvfderiv_fun_sum fun i _ ↦ (ρ i * q i).contMDiff.mdifferentiableAt (by simp),
      Finset.sum_eq_zero fun i hi ↦ (hterm i hi).2, add_zero]
  have hdi (i : α) (hi : i ∈ s) (hpos : 0 < ρ i x) :
      mvfderiv 𝓘(ℝ, E) (φ₁ + q i) x = mvfderiv 𝓘(ℝ, E) φ₁ x := by
    rw [ContMDiffMap.coe_add, mvfderiv_add (φ₁.contMDiff.mdifferentiableAt (by simp))
      ((q i).contMDiff.mdifferentiableAt (by simp)),
      (hq i hi (subset_tsupport _ hpos.ne')).2, add_zero]
  -- A weighted term `c * a` is nonnegative when `a > 0` wherever `c > 0`.
  have hnn {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < c → 0 < a) : 0 ≤ c * a := by
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · exact (mul_pos hc (ha hc)).le
  have hS : 0 ≤ 1 - ∑ i ∈ s, ρ i x := sub_nonneg.2 hρ1
  have hpsh : IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + ∑ i ∈ s, ρ i * q i) x := by
    rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    intro a ha
    rw [hre]
    have h₁' : 0 < 1 - ∑ i ∈ s, ρ i x → 0 < (manifoldLeviForm E φ₁ x a a).re := fun h ↦
      isManifoldStrictlyPlurisubharmonicAt_iff.1 (h₁ (sub_pos.1 h)).1 a ha
    have hi' (i : α) (hi' : i ∈ s) : 0 < ρ i x → 0 < (manifoldLeviForm E (φ₁ + q i) x a a).re :=
      fun h ↦ isManifoldStrictlyPlurisubharmonicAt_iff.1 (hi i hi' h).1 a ha
    rcases hρ1.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) (h₁' (sub_pos.2 hlt)))
        (Finset.sum_nonneg fun i hi ↦ hnn (hρ i hi) (hi' i hi))
    · -- The weights sum to `1`, so one of them is positive.
      obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ s, 0 < ρ j x :=
        Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ)) (by simp [heq])
      exact add_pos_of_nonneg_of_pos (hnn hS h₁')
        (Finset.sum_pos' (fun i hi ↦ hnn (hρ i hi) (hi' i hi))
          ⟨j, hj, mul_pos hjpos (hi' j hj hjpos)⟩)
  refine ⟨hpsh, dCLiouvilleField_eq_of_forall hpsh fun w ↦ ?_⟩
  -- `ω(v, J w) = 4 Re L(v, w)` for each function, and each piece of positive weight has field `v`.
  have h₁w : (1 - ∑ i ∈ s, ρ i x) * (4 * (manifoldLeviForm E φ₁ x v w).re) =
      (1 - ∑ i ∈ s, ρ i x) * mvfderiv 𝓘(ℝ, E) φ₁ x w := by
    rcases hS.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    obtain ⟨hpsh₁, hv₁⟩ := h₁ (sub_pos.1 h)
    rw [← mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, ← hv₁,
      apply_dCLiouvilleField_toEndomorphism φ₁
        (isInvertible_flat_mextDerivₗ_covectorComplexStructure hpsh₁)]
  have hiw (i : α) (hi' : i ∈ s) : ρ i x * (4 * (manifoldLeviForm E (φ₁ + q i) x v w).re) =
      ρ i x * mvfderiv 𝓘(ℝ, E) φ₁ x w := by
    rcases (hρ i hi').eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    obtain ⟨hpshi, hvi⟩ := hi i hi' h
    rw [← mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, ← hvi,
      apply_dCLiouvilleField_toEndomorphism (φ₁ + q i)
        (isInvertible_flat_mextDerivₗ_covectorComplexStructure hpshi), hdi i hi' h]
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, hre v w, hd, mul_add,
    Finset.mul_sum]
  simp_rw [← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
  rw [h₁w, Finset.sum_congr rfl hiw, ← Finset.sum_mul]
  ring

end SymplecticGeometry

end
