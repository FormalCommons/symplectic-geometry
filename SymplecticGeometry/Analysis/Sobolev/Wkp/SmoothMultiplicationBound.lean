/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication

/-!
# Norm bounds for smooth multiplication on `W^{k,p}(Ω)`

Let `Ω` be an open set whose closure is compact and contained in a set `U` of unique
differentiability, and let `ψ` be smooth on `U`. Tau Ceti shows that multiplication by `ψ` is a
bounded operator on `W^{k,p}(Ω)` (`TauCeti.Wkp.contDiffOnSMulL`), through the closed graph
theorem, which gives no bound on its norm. This file bounds it: there is a constant `C`,
depending only on `k` and `E`, such that

`‖ψ u‖_{W^{k,p}(Ω)} ≤ C M ‖u‖_{W^{k,p}(Ω)}`

whenever `‖D^j ψ‖ ≤ M` on `Ω` for all `j ≤ k`, the derivatives being taken within `U`
(`TauCeti.Wkp.exists_norm_contDiffOnSMulL_le`). The same holds for multiplication by a smooth
operator-valued coefficient in fixed bases (`TauCeti.Wkp.exists_norm_contDiffOnCLMApplyL_le`),
with a constant that also depends on the bases.

The proof views `ψ` as an element of `W^{k,∞}(Ω)` whose seminorms are at most `M`, by Tau Ceti's
`TauCeti.Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn`, bounds each seminorm of `ψ u`
by Tau Ceti's Leibniz bound `TauCeti.Wkp.seminorm_le_of_value_ae_eq_mul`, and sums them with
`TauCeti.Wkp.norm_le_sum_seminorm`.

## Main declarations

* `TauCeti.Wkp.exists_norm_contDiffOnSMulL_le`,
  `TauCeti.Wkp.exists_norm_contDiffOnCLMApplyL_le`: the `C^k` bounds.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.2.3, Theorem 1(iv)
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ContDiff InnerProductSpace

namespace TauCeti

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

variable {ι : Type*} [Fintype ι]

/-! ### Smooth multiplication -/

variable (E) in
/-- **A `C^k` bound for smooth multiplication on `W^{k,p}(Ω)`.** For every order `k` there is a
constant `C`, depending only on `k` and `E`, such that for every open `Ω` with compact closure in
a set `U` of unique differentiability, every exponent `1 ≤ p ≤ ∞`, and every `ψ` smooth on `U`
whose derivatives within `U` of order at most `k` are bounded by `M` on `Ω`, multiplication by
`ψ` on `W^{k,p}(Ω)` has norm at most `C M`. -/
theorem exists_norm_contDiffOnSMulL_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ENNReal}
      [Fact (1 ≤ p)] {U : Set E} {psi : E → ℝ} (hU : UniqueDiffOn ℝ U)
      (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U)
      (hpsi : ContDiffOn ℝ ∞ psi U) {M : ℝ},
      (∀ j ≤ k, ∀ x ∈ (Omega : Set E), ‖iteratedFDerivWithin ℝ j psi U x‖ ≤ M) →
      ∀ u : Wkp mu Omega p k, ‖contDiffOnSMulL hU hΩ hΩU k hpsi u‖ ≤ C * M * ‖u‖ := by
  refine ⟨(k + 1) * (((finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k), by positivity,
    fun {mu} _ {Omega} {p} _ {U} {psi} hU hΩ hΩU hpsi M hM u => ?_⟩
  -- on an empty `Ω` both sides vanish; otherwise `M ≥ 0`
  rcases (Omega : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · have := subsingleton_of_eq_empty (mu := mu) (p := p) k hΩe
    simp [Subsingleton.elim u 0]
  have hMnn : 0 ≤ M := (norm_nonneg _).trans <| by
    simpa only [norm_iteratedFDerivWithin_zero] using hM 0 (Nat.zero_le _) x₀ hx₀
  -- on the open set `Ω`, the derivatives within `U` are the ordinary ones
  have hb : ∀ l ≤ k, ∀ x ∈ (Omega : Set E), ‖iteratedFDeriv ℝ l psi x‖ ≤ M := fun l hl x hx => by
    have h := hM l hl x hx
    rwa [← Set.univ_inter U, iteratedFDerivWithin_inter (Filter.mem_of_superset
      (Omega.isOpen.mem_nhds hx) (subset_closure.trans hΩU)), iteratedFDerivWithin_univ] at h
  -- `ψ` as an element of `W^{k,∞}(Ω)` whose seminorms are at most `M`
  obtain ⟨w, hw, hws⟩ := exists_value_ae_eq_and_seminorm_le_of_contDiffOn (mu := mu) k
    ((hpsi.mono (subset_closure.trans hΩU)).of_le (by exact_mod_cast le_top))
    (fun _ _ => hMnn) hb
  have hz : (value k (contDiffOnSMulL hU hΩ hΩU k hpsi u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k u x * value k w x := by
    filter_upwards [value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi u, hw] with x hx hwx
    rw [hx, hwx, mul_comm]
  refine (norm_le_sum_seminorm k _).trans ?_
  calc ∑ j : Fin (k + 1), seminorm k j j.is_le (contDiffOnSMulL hU hΩ hΩU k hpsi u)
      ≤ ∑ _j : Fin (k + 1), ((finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k * |M| * ‖u‖ :=
        Finset.sum_le_sum fun j _ => seminorm_le_of_value_ae_eq_mul j.is_le hz
          (fun i _ => hws i _) (fun i _ => seminorm_le_norm _ _) (norm_nonneg _)
    _ = (k + 1) * (((finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k) * M * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          abs_of_nonneg hMnn]
        push_cast
        ring

/-! ### Smooth operator coefficients -/

variable {κ F F' : Type*} [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

variable (E) in
/-- **A `C^k` bound for smooth operator coefficients on `W^{k,p}(Ω)`.** For every order `k` and
bases `b` of `F` and `b'` of `F'` there is a constant `C`, depending only on `k`, `E` and the
bases, such that for every open `Ω` with compact closure in a set `U` of unique
differentiability, every exponent `1 ≤ p ≤ ∞`, and every `g : E → F →L[ℝ] F'` smooth on `U`
whose derivatives within `U` of order at most `k` are bounded by `M` on `Ω`, multiplication by
the matrix of `g` on tuples in `W^{k,p}(Ω)` has norm at most `C M`. -/
theorem exists_norm_contDiffOnCLMApplyL_le (k : ℕ) (b : Basis ι ℝ F) (b' : Basis κ ℝ F') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ENNReal}
      [Fact (1 ≤ p)] {U : Set E} {g : E → F →L[ℝ] F'} (hU : UniqueDiffOn ℝ U)
      (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U)
      (hg : ContDiffOn ℝ ∞ g U) {M : ℝ},
      (∀ j ≤ k, ∀ x ∈ (Omega : Set E), ‖iteratedFDerivWithin ℝ j g U x‖ ≤ M) →
      ∀ u : ι → Wkp mu Omega p k,
        ‖contDiffOnCLMApplyL hU hΩ hΩU k b b' hg u‖ ≤ C * M * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_contDiffOnSMulL_le E k
  -- the entry `(m, l)` of the matrix of `g` is `L m l ∘ g`
  set L : κ → ι → (F →L[ℝ] F') →L[ℝ] ℝ := fun m l =>
    (b'.coord m).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ F' (b l))
  set K : ℝ := ∑ m, ∑ l, ‖L m l‖
  refine ⟨C * K, by positivity, fun {mu} _ {Omega} {p} _ {U} {g} hU hΩ hΩU hg M hM u => ?_⟩
  -- on an empty `Ω` both sides vanish; otherwise `M ≥ 0`
  rcases (Omega : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · have := subsingleton_of_eq_empty (mu := mu) (p := p) k hΩe
    simp [Subsingleton.elim u 0]
  have hMnn : 0 ≤ M := (norm_nonneg _).trans <| by
    simpa only [norm_iteratedFDerivWithin_zero] using hM 0 (Nat.zero_le _) x₀ hx₀
  have hentry : ∀ m l, ‖contDiffOnSMulL hU hΩ hΩU k
      ((hg.clm_apply (contDiffOn_const (c := b l))).continuousLinearMap_comp
        (b'.coord m).toContinuousLinearMap) (u l)‖ ≤ C * (‖L m l‖ * M) * ‖u‖ := fun m l => by
    refine (hC (M := ‖L m l‖ * M) hU hΩ hΩU _ (fun j hj x hx => ?_) (u l)).trans ?_
    · have hxU : x ∈ U := hΩU (subset_closure hx)
      exact ((L m l).norm_iteratedFDerivWithin_comp_left (f := g) (N := ∞) (n := j) (hg x hxU) hU
        hxU (by exact_mod_cast le_top)).trans
        (mul_le_mul_of_nonneg_left (hM j hj x hx) (norm_nonneg _))
    · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u l) (by positivity)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  rw [contDiffOnCLMApplyL_apply]
  refine (norm_sum_le_of_le _ fun l _ => hentry m l).trans ?_
  have hK : ∑ l, ‖L m l‖ ≤ K :=
    Finset.single_le_sum (f := fun m => ∑ l, ‖L m l‖) (fun m _ => by positivity)
      (Finset.mem_univ m)
  calc ∑ l, C * (‖L m l‖ * M) * ‖u‖ = C * (∑ l, ‖L m l‖) * M * ‖u‖ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ C * K * M * ‖u‖ := by gcongr

end Wkp

end TauCeti
