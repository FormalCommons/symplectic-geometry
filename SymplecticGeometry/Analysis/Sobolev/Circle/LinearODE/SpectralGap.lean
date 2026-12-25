/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
import SymplecticGeometry.Topology.Order.NhdsSet
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# A spectral gap of the asymptotic operator around an interval of shifts

Let `S` be a loop of period `T` of real linear maps of a finite-dimensional complex inner product
space `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, and let `A = J₀ (d/dt - S_t)` be its
asymptotic operator from `H¹` to `H⁰`, with `J₀` multiplication by `i`. Passing from `S` to the
shifted loop `S - δ J₀` turns `A` into `A - δ ι`, for the inclusion `ι : H¹ → H⁰`
(`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`). So an eigenvalue `λ` of `A` is a
shift `δ = λ` at which the shifted loop operator has a kernel, and is not invertible.

This file shows that if the shifted loop operators are invertible for every shift `δ` in an
interval `[0, μ]`, then the orthonormal eigenbasis of `A` given by
`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul` has its eigenvalues
outside a neighbourhood `(-c, μ + c)` of `[0, μ]`, for some `c > 0`. Invertibility is an open
condition, so it holds on a neighbourhood of the compact interval `[0, μ]`, and no eigenvalue lies
in that neighbourhood.

## Main results

* `TauCeti.CircleSobolev.not_isInvertible_loopOperator_sub_smul_const_I`: an eigenvalue `λ` of `A`
  is a shift at which the loop operator of `S - λ J₀` is not invertible.
* `TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc`: the
  spectral gap around `[0, μ]`, with invertible shifted loop operators as hypothesis.
* `TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_det`:
  the same, with nondegenerate return maps of the shifted loops as hypothesis.
* `TauCeti.CircleSobolev.`
  `exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_det`: the gap around
  `[-μ, 0]`, when the return maps of the loops `S + δ J₀`, `δ ∈ [0, μ]`, are nondegenerate, from
  the gap around `[0, μ]` for `S + μ J₀`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the spectrum of the asymptotic
  operator).
-/

public section

open Complex

universe u

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [Fact (0 < T)]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (S : C(AddCircle T, E →L[ℝ] E))

/-- **Eigenvalues of the asymptotic operator are non-invertible shifts.** If a nonzero `a ∈ H¹`
satisfies `A a = λ a` for the asymptotic operator `A = J₀ (d/dt - S_t)`, then the loop operator
`ζ ↦ ζ' - (S_t - λ J₀) ζ` of the shifted loop is not invertible from `H¹` to `H⁰`. -/
theorem not_isInvertible_loopOperator_sub_smul_const_I {a : CircleSobolev 1 E} (ha : a ≠ 0)
    {lam : ℝ} (h : I • loopOperator T S a = lam • inclusion zero_le_one a) :
    ¬ (loopOperator T
      (S - lam • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ E))).IsInvertible := by
  rw [← ContinuousLinearMap.isInvertible_I_smul_iff, I_smul_loopOperator_sub_smul_const_I]
  refine fun hL ↦ ha (hL.injective ?_)
  simp [h]

end NormedSpace

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (S : C(AddCircle T, F →L[ℝ] F))

/-- **A spectral gap of the asymptotic operator around `[0, μ]`.** Let every `S_t` be
infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫`, let `0 ≤ μ`, and let the loop operator
`ζ ↦ ζ' - (S_t - δ J₀) ζ` be invertible from `H¹` to `H⁰` for every `δ ∈ [0, μ]`. Then `H⁰`, with
its real inner product, has a Hilbert basis `b` of eigenvectors of `A = J₀ (d/dt - S_t)`: each
`b i` is the image of some `a i ∈ H¹` with `A (a i) = λ i • b i`, and for a constant `c > 0` every
eigenvalue satisfies `λ i ≤ -c` or `μ + c ≤ λ i`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hL : ∀ δ ∈ Set.Icc 0 μ, (loopOperator T
      (S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F))).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ -c ∨ μ + c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℂ F
  -- The shifts at which the loop operator is invertible form an open set containing `[0, μ]`.
  set U : Set ℝ := {δ | (loopOperator T
    (S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F))).IsInvertible}
  have hUo : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((continuous_loopOperator T).comp (continuous_const.sub (continuous_id.smul continuous_const)))
  obtain ⟨ε, hε, hεU⟩ := hUo.exists_pos_Ioo_subset_of_Icc_subset hL
  have h0 : (loopOperator T S).IsInvertible := by
    convert hL 0 ⟨le_rfl, hμ⟩ using 2
    ext t v
    simp
  obtain ⟨ι, b, a, lam, _, -, hab⟩ := exists_hilbertBasis_I_smul_loopOperator_eq_smul T S hS h0
  refine ⟨ι, b, a, lam, ε, hε, fun i ↦ ⟨(hab i).1, ?_, (hab i).2.2⟩⟩
  obtain ⟨hai, -, hev⟩ := hab i
  by_contra hlam
  push Not at hlam
  have hmem : lam i ∈ U := hεU ⟨by linarith [hlam.1], hlam.2⟩
  have ha : a i ≠ 0 := by
    rintro h
    apply b.orthonormal.ne_zero i
    rw [← hai, h, map_zero]
  rw [← hai] at hev
  exact not_isInvertible_loopOperator_sub_smul_const_I T S ha hev hmem

/-- **A spectral gap of the asymptotic operator around `[0, μ]`, for nondegenerate return maps.**
The form of `exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc` in which the
hypothesis is that for every `δ ∈ [0, μ]` the return map `Ψ_δ(T)` of the propagator of
`ζ' = (S_t - δ J₀) ζ` has `det (1 - Ψ_δ(T)) ≠ 0`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_det
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hdet : ∀ δ ∈ Set.Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) T) : F →ₗ[ℝ] F)) ≠ 0) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ -c ∨ μ + c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i :=
  exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc T S hS hμ fun δ hδ ↦
    (isInvertible_loopOperator_iff_det_ne_zero T _).2 (by simpa using hdet δ hδ)

/-- **A spectral gap of the asymptotic operator around `[-μ, 0]`, for nondegenerate return
maps.** Let every `S_t` be infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫`, let `0 ≤ μ`, and for
every `δ ∈ [0, μ]` let the return map `Ψ_δ(T)` of the propagator of `ζ' = (S_t + δ J₀) ζ` have
`det (1 - Ψ_δ(T)) ≠ 0`. Then `H⁰` has a Hilbert basis `b` of eigenvectors of
`A = J₀ (d/dt - S_t)`, `A (a i) = λ i • b i` with `b i` the image of `a i ∈ H¹`, and for a constant
`c > 0` every eigenvalue satisfies `λ i ≤ -μ - c` or `c ≤ λ i`. It is
`exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc` for the loop `S + μ J₀`,
whose asymptotic operator is `A + μ`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_det
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hdet : ∀ δ ∈ Set.Icc 0 μ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) T) : F →ₗ[ℝ] F)) ≠ 0) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ -μ - c ∨ c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i := by
  set K : C(AddCircle T, F →L[ℝ] F) := ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)
    with hK
  set S' : C(AddCircle T, F →L[ℝ] F) := S - (-μ) • K with hS'
  have hsymp : ∀ t v w, (inner ℂ (S' t v) w).im + (inner ℂ v (S' t w)).im = 0 := by
    intro t v w
    have := hS t v w
    simp [hS', hK, inner_add_left, inner_add_right, ← Complex.coe_smul, inner_smul_left,
      inner_smul_right]
    linarith
  have hL : ∀ δ ∈ Set.Icc 0 μ, (loopOperator T (S' - δ • K)).IsInvertible := fun δ hδ ↦ by
    rw [isInvertible_loopOperator_iff_det_ne_zero]
    convert hdet (μ - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ using 5
    funext t
    simp only [hS', hK, sub_apply, smul_apply, ContinuousMap.const_apply]
    module
  obtain ⟨ι, b, a, lam, c, hc, hab⟩ :=
    exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc T S' hsymp hμ hL
  refine ⟨ι, b, a, fun i ↦ lam i - μ, c, hc, fun i ↦ ⟨(hab i).1, ?_, ?_⟩⟩
  · rcases (hab i).2.1 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have h := (hab i).2.2
    have h2 := congr($(I_smul_loopOperator_sub_smul_const_I T S (-μ)) (a i))
    rw [← (hab i).1] at h ⊢
    simp only [smul_apply, sub_apply,
      ContinuousLinearMap.coe_restrictScalars'] at h2 h ⊢
    rw [h] at h2
    rw [sub_smul, h2]
    module

end CircleSobolev

end TauCeti

end
