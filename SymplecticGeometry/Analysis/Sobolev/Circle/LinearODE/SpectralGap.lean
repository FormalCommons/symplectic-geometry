/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import SymplecticGeometry.Analysis.ODE.ReturnMap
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
interval `[α, β]` containing `0`, then the orthonormal eigenbasis of `A` given by
`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul` has its eigenvalues
outside a neighbourhood `(α - c, β + c)` of `[α, β]`, for some `c > 0`. Invertibility is an open
condition, so it holds on a neighbourhood of the compact interval `[α, β]`, and no eigenvalue lies
in that neighbourhood.

## Main results

* `TauCeti.CircleSobolev.not_isInvertible_loopOperator_sub_smul_const_I`: an eigenvalue `λ` of `A`
  is a shift at which the loop operator of `S - λ J₀` is not invertible.
* `TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc`: the
  spectral gap around `[α, β]`, with invertible shifted loop operators as hypothesis.
* `TauCeti.CircleSobolev.`
  `exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate`:
  the same, with nondegenerate return maps of the shifted loops as hypothesis.
* `TauCeti.CircleSobolev.`
  `exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_isNondegenerate`:
  the gap around `[-μ, 0]`, when the return maps of the loops `S + δ J₀`, `δ ∈ [0, μ]`, are
  nondegenerate.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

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

/-- **A spectral gap of the asymptotic operator around an interval of shifts.** Let every `S_t` be
infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫`, let `α ≤ 0 ≤ β`, and let the loop operator
`ζ ↦ ζ' - (S_t - δ J₀) ζ` be invertible from `H¹` to `H⁰` for every `δ ∈ [α, β]`. Then `H⁰`, with
its real inner product, has a Hilbert basis `b` of eigenvectors of `A = J₀ (d/dt - S_t)`: each
`b i` is the image of some `a i ∈ H¹` with `A (a i) = λ i • b i`, and for a constant `c > 0` every
eigenvalue satisfies `λ i ≤ α - c` or `β + c ≤ λ i`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {α β : ℝ} (hα : α ≤ 0)
    (hβ : 0 ≤ β)
    (hL : ∀ δ ∈ Set.Icc α β, (loopOperator T
      (S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F))).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ α - c ∨ β + c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℂ F
  -- The shifts at which the loop operator is invertible form an open set containing `[α, β]`.
  set U : Set ℝ := {δ | (loopOperator T
    (S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F))).IsInvertible}
  have hUo : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((continuous_loopOperator T).comp (continuous_const.sub (continuous_id.smul continuous_const)))
  obtain ⟨ε, hε, hεU⟩ := hUo.exists_pos_Ioo_subset_of_Icc_subset hL
  have h0 : (loopOperator T S).IsInvertible := by
    convert hL 0 ⟨hα, hβ⟩ using 2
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

/-- **A spectral gap of the asymptotic operator around an interval of shifts, for nondegenerate
return maps.** The form of `exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc` in
which the hypothesis is that for every `δ ∈ [α, β]` the return map `Ψ_δ(T)` of the propagator of
`ζ' = (S_t - δ J₀) ζ` has no eigenvalue one (`SymplecticGeometry.IsNondegenerateDysonSeriesLeft`).
-/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {α β : ℝ} (hα : α ≤ 0)
    (hβ : 0 ≤ β)
    (hnd : ∀ δ ∈ Set.Icc α β, SymplecticGeometry.IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ S t - δ • I • ContinuousLinearMap.id ℝ F) T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ α - c ∨ β + c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i :=
  exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc T S hS hα hβ fun δ hδ ↦
    (isInvertible_loopOperator_iff_det_ne_zero T _).2 (by
      simpa using SymplecticGeometry.isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero.1
        (hnd δ hδ))

/-- **A spectral gap of the asymptotic operator around `[-μ, 0]`, for nondegenerate return
maps.** The form of
`exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate` on
`[-μ, 0]` with the shifts written as `S + δ J₀`: if `0 ≤ μ` and for every `δ ∈ [0, μ]` the return
map `Ψ_δ(T)` of the propagator of `ζ' = (S_t + δ J₀) ζ` has no eigenvalue one, then for a
constant `c > 0` every eigenvalue satisfies `λ i ≤ -μ - c` or `c ≤ λ i`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_add_isNondegenerate
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hnd : ∀ δ ∈ Set.Icc 0 μ, SymplecticGeometry.IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ S t + δ • I • ContinuousLinearMap.id ℝ F) T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        (lam i ≤ -μ - c ∨ c ≤ lam i) ∧ I • loopOperator T S (a i) = lam i • b i := by
  simpa using exists_hilbertBasis_I_smul_loopOperator_eq_smul_of_forall_mem_Icc_isNondegenerate T S
    hS (neg_nonpos.2 hμ) le_rfl fun δ hδ ↦ by
      simpa [sub_eq_add_neg, neg_smul] using hnd (-δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

end CircleSobolev

end TauCeti

end
