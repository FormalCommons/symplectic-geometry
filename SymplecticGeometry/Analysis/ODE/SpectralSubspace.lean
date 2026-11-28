/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
public import TauCeti.Analysis.ODE.Linear
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Stable subspaces of a linear flow and spectral subspaces

For an operator `A` on a finite-dimensional real normed space, this file compares Tau Ceti's
stable and unstable subspaces `ContinuousLinearMap.stableSubspace` and
`ContinuousLinearMap.unstableSubspace`, defined through the flow `exp (t • A)`, with the real
spectral subspaces `Module.End.spectralSubspace` of `A` for the open left and right half-planes.

The spectral subspace for `{z | z.re < 0}` always lies in the stable subspace. It is the kernel of
`p(A)` for a real polynomial `p` with roots of negative real part, and has a complement on which
`A` is killed by a polynomial with no such root. The operator `B` equal to `A` on the first and
to `-1` on the second is a polynomial in `A`, killed by `p(X) (X + 1)`, so its flow decays
exponentially (Tau Ceti's `ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero`); and
`B - A` is a polynomial in `A` vanishing on the spectral subspace, so there the flows of `A` and
`B` agree. Applied to `-A`, the spectral subspace for `{z | 0 < z.re}` lies in the unstable
subspace.

If `A` is hyperbolic, in the real form of Tau Ceti's
`ContinuousLinearMap.exists_projection_exponential_bounds` (no `v, w`, not both zero, with
`A v = -ω • w` and `A w = ω • v`), then the spectral subspace for the imaginary axis is `⊥`, so
the two half-plane spectral subspaces are complementary. So are the stable and unstable subspaces,
by the exponential dichotomy. Hence the two inclusions are equalities.

The operator `B` follows the one in the proof of Tau Ceti's
`ContinuousLinearMap.exists_projection_exponential_bounds_of_aeval_eq_zero`, written here as a
polynomial in `A` through a Bézout identity instead of through an idempotent.

## Main results

* `Module.End.spectralSubspace_re_eq_zero_eq_bot`: a hyperbolic operator has no nonzero vector in
  its spectral subspace for the imaginary axis.
* `ContinuousLinearMap.spectralSubspace_re_neg_le_stableSubspace` and
  `ContinuousLinearMap.spectralSubspace_re_pos_le_unstableSubspace`: the inclusions.
* `ContinuousLinearMap.isCompl_stableSubspace_unstableSubspace` and
  `ContinuousLinearMap.isCompl_spectralSubspace_re_neg_re_pos`: for a hyperbolic operator, the
  two splittings.
* `ContinuousLinearMap.stableSubspace_eq_spectralSubspace_re_neg` and
  `ContinuousLinearMap.unstableSubspace_eq_spectralSubspace_re_pos`: the equalities for a
  hyperbolic operator, and `ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace`.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 4 (hyperbolic linear systems).
-/

public section

open Polynomial NormedSpace Filter Topology

namespace Module.End

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- If no pair `v, w`, not both zero, has `f v = -ω • w` and `f w = ω • v`, then the spectral
subspace of `f` for the imaginary axis is `⊥`. -/
theorem spectralSubspace_re_eq_zero_eq_bot {f : Module.End ℝ E}
    (hf : ∀ (ω : ℝ) (v w : E), f v = -ω • w → f w = ω • v → v = 0 ∧ w = 0) :
    f.spectralSubspace {z | z.re = 0} = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hdisj := disjoint_spectralSubspace_maxGenEigenspace_aeval (A := f) (S := {z | z.re = 0})
    (q := minpoly ℝ f) fun z hz => re_ne_zero_of_aeval_minpoly_eq_zero hf hz
  refine Submodule.disjoint_def.1 hdisj x hx ((mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩)
  simp [minpoly.aeval]

end Module.End

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spectral subspace of `A` for the open left half-plane lies in the stable subspace of `A`:
along it the flow `exp (t • A)` tends to `0`. -/
theorem spectralSubspace_re_neg_le_stableSubspace (A : E →L[ℝ] E) :
    Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re < 0} ≤ A.stableSubspace := by
  have := FiniteDimensional.completeSpace ℝ E
  set S : Set ℂ := {z | z.re < 0}
  have hS : ∀ z ∈ S, (starRingEnd ℂ) z ∈ S := fun z hz => by simpa [S] using hz
  obtain ⟨p, -, hpS, hp⟩ := Module.End.exists_spectralSubspace_eq_ker_aeval (A : E →ₗ[ℝ] E) S
  obtain ⟨q, -, hqS, hq⟩ := Module.End.exists_spectralSubspace_eq_ker_aeval (A : E →ₗ[ℝ] E) Sᶜ
  have hcompl := Module.End.isCompl_spectralSubspace_compl (A : E →ₗ[ℝ] E) hS
  rw [hp, hq] at hcompl
  -- `p q` kills `A`, since the kernels of `p(A)` and `q(A)` span the space.
  have hpq : aeval A (p * q) = 0 := by
    refine coe_injective ?_
    rw [toLinearMap_aeval, toLinearMap_zero, ← LinearMap.ker_eq_top, eq_top_iff,
      ← hcompl.sup_eq_top]
    exact sup_ker_aeval_le_ker_aeval_mul
  obtain ⟨u, v, huv⟩ := isCoprime_of_forall_aeval_eq_zero_mem (S := S) hpS hqS
  -- `B = s(A)` is `A` on the kernel of `p(A)` and `-1` on that of `q(A)`.
  set c : ℝ[X] := (X + 1) * u * p
  set s : ℝ[X] := X - c
  have hdvd : p * q ∣ (p * (X + 1)).comp s := by
    have h1 : p ∣ p.comp s := by
      have h := sub_dvd_eval_sub s X (p.map C)
      rw [eval_map, eval_map, eval₂_C_X] at h
      have hc : p ∣ s - X := ⟨-((X + 1) * u), by simp only [s, c]; ring⟩
      rw [comp_eq_aeval, aeval_def, algebraMap_eq]
      exact dvd_sub_self_right.1 (hc.trans h)
    have h2 : q ∣ s + 1 :=
      ⟨(X + 1) * v, by simp only [s, c]; linear_combination (-(X + 1)) * huv⟩
    simpa [mul_comp, add_comp] using mul_dvd_mul h1 h2
  obtain ⟨K, α, -, hα, hK⟩ := exists_norm_exp_smul_le_of_aeval_eq_zero (aeval A s)
    (p := p * (X + 1)) (by
      obtain ⟨r, hr⟩ := hdvd
      rw [← aeval_comp, hr, map_mul, hpq, zero_mul])
    fun z hz => by
      rw [map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact hpS z hz
      · have : z = -1 := by simpa [eq_neg_iff_add_eq_zero] using hz
        simp [this]
  have hcomm (t : ℝ) : Commute (t • A) (t • -aeval A c) := by
    refine ((Commute.neg_right ?_).smul_left t).smul_right t
    exact (commute_iff_eq _ _).2 (by simpa using congrArg (aeval A) (mul_comm X c))
  intro x hx
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [hp, LinearMap.mem_ker, ← toLinearMap_aeval, coe_coe] at hx
  -- On the kernel of `p(A)`, the flows of `A` and `B` agree.
  have hflow (t : ℝ) : exp (t • aeval A s) x = exp (t • A) x := by
    have hcx : (t • -aeval A c) x = 0 := by
      simp [c, map_mul, mul_apply_eq_comp, hx]
    rw [show aeval A s = A + -aeval A c by simp [s, sub_eq_add_neg], smul_add,
      exp_add_of_commute (hcomm t), mul_apply_eq_comp, exp_apply_of_apply_eq_zero hcx]
  rw [mem_stableSubspace]
  refine squeeze_zero_norm' (a := fun t => K * Real.exp (-α * t) * ‖x‖)
    (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) ?_
  · rw [← hflow]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg x))
  · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.2 hα))).const_mul K).mul_const ‖x‖

/-- The spectral subspace of `A` for the open right half-plane lies in the unstable subspace of
`A`: along it the flow `exp (t • A)` tends to `0` as `t → -∞`. -/
theorem spectralSubspace_re_pos_le_unstableSubspace (A : E →L[ℝ] E) :
    Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | 0 < z.re} ≤ A.unstableSubspace := by
  have h := (-A).spectralSubspace_re_neg_le_stableSubspace
  rw [stableSubspace_neg, toLinearMap_neg, Module.End.spectralSubspace_neg] at h
  convert h using 2
  ext z
  simp

variable {A : E →L[ℝ] E}

/-- If no pair `v, w`, not both zero, has `A v = -ω • w` and `A w = ω • v`, then the stable and
unstable subspaces of `A` are complementary. -/
theorem isCompl_stableSubspace_unstableSubspace
    (hA : ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0) :
    IsCompl A.stableSubspace A.unstableSubspace := by
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ := A.exists_projection_exponential_bounds hA
  exact isCompl_stableSubspace_unstableSubspace_of_exponential_bounds (K := K) hα hP hAP hs hu

/-- If no pair `v, w`, not both zero, has `A v = -ω • w` and `A w = ω • v`, then the spectral
subspaces of `A` for the open left and right half-planes are complementary. -/
theorem isCompl_spectralSubspace_re_neg_re_pos
    (hA : ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0) :
    IsCompl (Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re < 0})
      (Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | 0 < z.re}) := by
  have h0 := Module.End.spectralSubspace_re_eq_zero_eq_bot (f := (A : E →ₗ[ℝ] E)) hA
  refine ⟨Module.End.disjoint_spectralSubspace (Set.disjoint_left.2
    fun z (h1 : z.re < 0) (h2 : 0 < z.re) => lt_asymm h1 h2), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  rw [← Module.End.spectralSubspace_univ]
  refine (Module.End.spectralSubspace_le_sup (S := Set.univ) (T := {z | z.re < 0})
    (by simp)).trans (sup_le_sup (Module.End.spectralSubspace_mono Set.inter_subset_right) ?_)
  refine (Module.End.spectralSubspace_le_sup (T := {z | 0 < z.re}) (by simp)).trans
    (sup_le (Module.End.spectralSubspace_mono Set.inter_subset_right) ?_)
  refine (Module.End.spectralSubspace_mono (T := {z | z.re = 0}) fun z hz => ?_).trans
    (h0 ▸ bot_le)
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, true_and, not_lt] at hz ⊢
  exact le_antisymm hz.2 hz.1

/-- If no pair `v, w`, not both zero, has `A v = -ω • w` and `A w = ω • v`, then the stable
subspace of `A` is its spectral subspace for the open left half-plane. -/
theorem stableSubspace_eq_spectralSubspace_re_neg
    (hA : ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0) :
    A.stableSubspace = Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re < 0} := by
  have h1 := Submodule.finrank_add_eq_of_isCompl (isCompl_stableSubspace_unstableSubspace hA)
  have h2 := Submodule.finrank_add_eq_of_isCompl (isCompl_spectralSubspace_re_neg_re_pos hA)
  have h3 := Submodule.finrank_mono A.spectralSubspace_re_neg_le_stableSubspace
  have h4 := Submodule.finrank_mono A.spectralSubspace_re_pos_le_unstableSubspace
  exact (Submodule.eq_of_le_of_finrank_eq A.spectralSubspace_re_neg_le_stableSubspace
    (by omega)).symm

/-- If no pair `v, w`, not both zero, has `A v = -ω • w` and `A w = ω • v`, then the unstable
subspace of `A` is its spectral subspace for the open right half-plane. -/
theorem unstableSubspace_eq_spectralSubspace_re_pos
    (hA : ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0) :
    A.unstableSubspace = Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | 0 < z.re} := by
  have h1 := Submodule.finrank_add_eq_of_isCompl (isCompl_stableSubspace_unstableSubspace hA)
  have h2 := Submodule.finrank_add_eq_of_isCompl (isCompl_spectralSubspace_re_neg_re_pos hA)
  have h3 := Submodule.finrank_mono A.spectralSubspace_re_neg_le_stableSubspace
  have h4 := Submodule.finrank_mono A.spectralSubspace_re_pos_le_unstableSubspace
  exact (Submodule.eq_of_le_of_finrank_eq A.spectralSubspace_re_pos_le_unstableSubspace
    (by omega)).symm

/-- If no pair `v, w`, not both zero, has `A v = -ω • w` and `A w = ω • v`, then the dimension of
the stable subspace of `A` is that of its spectral subspace for the open left half-plane. -/
theorem finrank_stableSubspace_eq_finrank_spectralSubspace
    (hA : ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0) :
    Module.finrank ℝ A.stableSubspace =
      Module.finrank ℝ (Module.End.spectralSubspace (A : E →ₗ[ℝ] E) {z | z.re < 0}) := by
  rw [stableSubspace_eq_spectralSubspace_re_neg hA]

end ContinuousLinearMap
