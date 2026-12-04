/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Group.Bounded
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ArrowCongr
import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# `∂̄ (g ∘ D)` and its derivative after a holomorphic map

For a real-differentiable map `D : V → W` and a map `g : W → X` that is complex differentiable
near `D z`, Tau Ceti's `TauCeti.conjWirtingerDeriv_comp` gives `∂̄ (g ∘ D) = dg (D ·) ∘ ∂̄ D`
near `z`. When `g` is complex `C¹` at `D z`, the norm of `dg` stays below `‖dg (D z)‖ + 1` near
`z`, so a bound on `‖∂̄ D‖` near `z` gives one of the same form on `‖∂̄ (g ∘ D)‖`.

This file also differentiates that identity once more, by the product rule for composition
of operators (`HasFDerivAt.clm_comp`), and bounds the result. The defect `∂̄` is taken in the form
`ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ D z)`, a real-linear map, so that its
derivative is a real derivative of a map into `V →L[ℝ] W`.

For `g` only real differentiable, the chain rule has a second term, `-I • dg (D z) (I • ∂̄ D z v)`;
read backwards, it bounds `∂̄ g` at `D z` through `∂̄ (g ∘ D)` and `∂̄ D` at `z`, when `dD z` has
a right inverse, as for a local inverse `g = h ∘ P.symm` of an open partial homeomorphism `P`.

The file ends with `∂̄` and its derivative before a complex-linear change of variables, which
need no differentiability. The bound on the derivative is the case of order one of
`ContinuousLinearEquiv.norm_iteratedFDeriv_arrowCongr_comp_le`.

## Main results

* `TauCeti.eventually_norm_conjWirtingerDeriv_comp_le`: for `g` complex `C¹` at `D z` and a
  bound `‖∂̄ D‖ ≤ b` near `z`, the bound `‖∂̄ (g ∘ D)‖ ≤ (‖dg (D z)‖ + 1) b` near `z`.
* `TauCeti.complexAntilinearPartL_fderiv_comp`: `TauCeti.conjWirtingerDeriv_comp` for
  `complexAntilinearPartL` of the real derivative.
* `TauCeti.hasFDerivAt_complexAntilinearPartL_fderiv_comp`: for `D` real `C²` at `z` and `g`
  complex differentiable near `D z` and real `C²` at `D z`, the derivative of
  `w ↦ complexAntilinearPartL (fderiv ℝ (g ∘ D) w)` at `z` in the direction `a` is
  `D²g(D z)(dD z a) ∘ ∂̄ D z + dg(D z) ∘ d(∂̄ D)(z)(a)`.
* `TauCeti.norm_fderiv_complexAntilinearPartL_fderiv_comp_le`: the resulting pointwise bound
  `‖d(∂̄ (g ∘ D))(z)‖ ≤ ‖D²g(D z)‖ ‖dD z‖ ‖∂̄ D z‖ + ‖dg(D z)‖ ‖d(∂̄ D)(z)‖`.
* `TauCeti.exists_norm_fderiv_complexAntilinearPartL_fderiv_comp_le`: for `g` holomorphic and
  real `C²` on an open set `O`, a compact `K ⊆ O` and a bound `B`, there is `C` with
  `‖d(∂̄ (g ∘ D))(z)‖ ≤ C (‖∂̄ D z‖ + ‖d(∂̄ D)(z)‖)` at every point `z` of the open set where `D`
  is `C²` with `D z ∈ K` and `‖dD z‖ ≤ B`. Thus a holomorphic change of coordinates, defined near
  a compact set, keeps the derivative of `∂̄` of a map small where `∂̄` and its derivative are
  small and the derivative of the map is bounded.
* `TauCeti.conjWirtingerDeriv_comp_apply_of_differentiableAt`: the chain rule
  `∂̄ (g ∘ D) z v = ∂̄ g (D z) (dD z v) - I • dg (D z) (I • ∂̄ D z v)` for `g` only real
  differentiable at `D z`.
* `TauCeti.norm_conjWirtingerDeriv_comp_le_of_differentiableAt`: the bound it gives,
  `‖∂̄ (g ∘ D) z‖ ≤ ‖∂̄ g (D z)‖ ‖dD z‖ + ‖dg (D z)‖ ‖∂̄ D z‖`.
* `TauCeti.exists_norm_conjWirtingerDeriv_comp_le_of_norm_conjWirtingerDeriv_le`: for `g` and `D`
  real `C¹`, a weight `φ ≥ 0` continuous at `z` and `k ≤ N`, bounds
  `‖∂̄ g (D w)‖ = O(φ w ^ k)` and `‖∂̄ D w‖ = O(φ w ^ N)` near `z` give
  `‖∂̄ (g ∘ D) w‖ = O(φ w ^ k)` near `z`.
* `TauCeti.norm_conjWirtingerDeriv_le_of_fderiv_apply_eq`: conversely, a bound on `‖∂̄ g (D z)‖`
  by `‖∂̄ (g ∘ D) z‖` and `‖∂̄ D z‖`, when `dD z` has a right inverse `L`.
* `OpenPartialHomeomorph.norm_conjWirtingerDeriv_comp_symm_le`: the case `g = h ∘ P.symm`,
  `D = P`, for an open partial homeomorphism `P`, with `L = dP.symm (P z)`.
* `TauCeti.complexAntilinearPartL_fderiv_comp_continuousLinearEquiv`: the complex-antilinear
  part of the real derivative of `g ∘ L`, for a complex-linear equivalence `L`.
* `TauCeti.norm_fderiv_complexAntilinearPartL_fderiv_comp_continuousLinearEquiv_le`: before a
  complex-linear equivalence `L`, the derivative of `∂̄` grows at most by `‖L‖ ^ 2`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 composes its charts with holomorphic maps.
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter Topology

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup X] [NormedSpace ℂ X] {g : W → X} {D : V → W} {z : V}

/-- For `g` complex differentiable at `D z` and `D` real differentiable at `z`, the
complex-antilinear part of the real derivative of `g ∘ D` at `z` is `dg (D z) ∘ ∂̄ D z`: the form
of `TauCeti.conjWirtingerDeriv_comp` for `ContinuousLinearMap.complexAntilinearPartL`. -/
theorem complexAntilinearPartL_fderiv_comp (hg : DifferentiableAt ℂ g (D z))
    (hD : DifferentiableAt ℝ D z) :
    complexAntilinearPartL (fderiv ℝ (g ∘ D) z) =
      (fderiv ℝ g (D z)).comp (complexAntilinearPartL (fderiv ℝ D z)) := by
  rw [fderiv_comp z (hg.restrictScalars ℝ) hD, hg.fderiv_restrictScalars ℝ,
    complexAntilinearPartL_restrictScalars_comp]

/-- **The derivative of `∂̄ (g ∘ D)`.** For `D` real `C²` at `z`, and `g` complex differentiable
near `D z` and real `C²` at `D z`, the derivative at `z` of
`w ↦ complexAntilinearPartL (fderiv ℝ (g ∘ D) w)` in the direction `a` is
`D²g(D z)(dD z a) ∘ ∂̄ D z + dg(D z) ∘ d(∂̄ D)(z)(a)`. -/
theorem hasFDerivAt_complexAntilinearPartL_fderiv_comp
    (hg : ∀ᶠ w in 𝓝 (D z), DifferentiableAt ℂ g w) (hg₂ : ContDiffAt ℝ 2 g (D z))
    (hD : ContDiffAt ℝ 2 D z) :
    HasFDerivAt (fun w ↦ complexAntilinearPartL (fderiv ℝ (g ∘ D) w))
      ((compL ℝ V W X (fderiv ℝ g (D z))).comp
          (fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z) +
        ((compL ℝ V W X).flip (complexAntilinearPartL (fderiv ℝ D z))).comp
          ((fderiv ℝ (fderiv ℝ g) (D z)).comp (fderiv ℝ D z))) z := by
  have hD₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ D w :=
    hD.eventually_differentiableAt (by norm_num)
  have hdD : DifferentiableAt ℝ (fderiv ℝ D) z :=
    (hD.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) (D z) :=
    (hg₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun w ↦ fderiv ℝ g (D w))
      ((fderiv ℝ (fderiv ℝ g) (D z)).comp (fderiv ℝ D z)) z :=
    hdg.hasFDerivAt.comp z (hD.differentiableAt (by norm_num)).hasFDerivAt
  -- `show` states the composite in the form `fun w ↦ _` of the goal, not as `_ ∘ _`.
  have hd : HasFDerivAt (fun w ↦ complexAntilinearPartL (fderiv ℝ D w))
      (fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z) z :=
    (show DifferentiableAt ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z from
      (complexAntilinearPartL (E := V) (F := W)).differentiableAt.comp z hdD).hasFDerivAt
  refine (hc.clm_comp hd).congr_of_eventuallyEq ?_
  filter_upwards [hD.continuousAt.eventually hg, hD₁] with w hgw hDw
  exact complexAntilinearPartL_fderiv_comp hgw hDw

/-- For `D` real `C²` at `z`, and `g` complex differentiable near `D z` and real `C²` at `D z`,
the derivative of `∂̄ (g ∘ D)` at `z` is at most
`‖D²g(D z)‖ ‖dD z‖ ‖∂̄ D z‖ + ‖dg(D z)‖ ‖d(∂̄ D)(z)‖`, with `∂̄` written as
`complexAntilinearPartL` of the real derivative where it is differentiated. -/
theorem norm_fderiv_complexAntilinearPartL_fderiv_comp_le
    (hg : ∀ᶠ w in 𝓝 (D z), DifferentiableAt ℂ g w) (hg₂ : ContDiffAt ℝ 2 g (D z))
    (hD : ContDiffAt ℝ 2 D z) :
    ‖fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ (g ∘ D) w)) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (D z)‖ * ‖fderiv ℝ D z‖ * ‖conjWirtingerDeriv D z‖ +
        ‖fderiv ℝ g (D z)‖ * ‖fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z‖ := by
  rw [(hasFDerivAt_complexAntilinearPartL_fderiv_comp hg hg₂ hD).fderiv,
    conjWirtingerDeriv_eq_complexAntilinearPart, ← (fderiv ℝ D z).norm_complexAntilinearPartL_apply]
  set dg := fderiv ℝ g (D z)
  set d2g := fderiv ℝ (fderiv ℝ g) (D z)
  set dD := fderiv ℝ D z
  set A := complexAntilinearPartL dD
  set dA := fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z
  refine opNorm_le_bound _ (by positivity) fun a ↦ ?_
  simp only [add_apply, coe_comp, Function.comp_apply, compL_apply, flip_apply]
  calc ‖dg.comp (dA a) + (d2g (dD a)).comp A‖
      ≤ ‖dg‖ * (‖dA‖ * ‖a‖) + ‖d2g‖ * (‖dD‖ * ‖a‖) * ‖A‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((opNorm_comp_le _ _).trans (by gcongr; exact le_opNorm _ _))
          ((opNorm_comp_le _ _).trans (by
            gcongr; exact d2g.le_opNorm_of_le (dD.le_opNorm a))))
    _ = (‖d2g‖ * ‖dD‖ * ‖A‖ + ‖dg‖ * ‖dA‖) * ‖a‖ := by ring

/-- **The derivative of `∂̄ (g ∘ D)` near a compact set.** Let `D` be real `C²` on an open set
`U`, and `g` be complex differentiable and real `C²` on an open set `O` containing a compact set
`K`. For every bound `B` there is `C` such that, at every `z ∈ U` with `D z ∈ K` and
`‖dD z‖ ≤ B`, the derivative of `∂̄ (g ∘ D)` at `z` is at most `C (‖∂̄ D z‖ + ‖d(∂̄ D)(z)‖)`, with
`∂̄` written as `complexAntilinearPartL` of the real derivative where it is differentiated. -/
theorem exists_norm_fderiv_complexAntilinearPartL_fderiv_comp_le {U : Set V} {O K : Set W}
    (hU : IsOpen U) (hD : ContDiffOn ℝ 2 D U) (hO : IsOpen O) (hg : DifferentiableOn ℂ g O)
    (hg₂ : ContDiffOn ℝ 2 g O) (hK : IsCompact K) (hKO : K ⊆ O) (B : ℝ) :
    ∃ C, ∀ z ∈ U, D z ∈ K → ‖fderiv ℝ D z‖ ≤ B →
      ‖fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ (g ∘ D) w)) z‖ ≤
        C * (‖conjWirtingerDeriv D z‖ +
          ‖fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z‖) := by
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((hg₂.continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hKO)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (((hg₂.fderiv_of_isOpen hO (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hO
      le_rfl).mono hKO)
  refine ⟨M₂ * |B| + M₁, fun z hz hDz hB ↦ ?_⟩
  refine (norm_fderiv_complexAntilinearPartL_fderiv_comp_le
    (hg.eventually_differentiableAt (hO.mem_nhds (hKO hDz)))
    (hg₂.contDiffAt (hO.mem_nhds (hKO hDz))) (hD.contDiffAt (hU.mem_nhds hz))).trans ?_
  have h₁ := hM₁ _ hDz
  have h₂ := hM₂ _ hDz
  have h₀ : 0 ≤ ‖fderiv ℝ (fderiv ℝ g) (D z)‖ * ‖fderiv ℝ D z‖ :=
    mul_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ g) (D z))) (norm_nonneg (fderiv ℝ D z))
  have h₃ : ‖fderiv ℝ (fderiv ℝ g) (D z)‖ * ‖fderiv ℝ D z‖ ≤ M₂ * |B| :=
    mul_le_mul h₂ (hB.trans (le_abs_self B)) (norm_nonneg (fderiv ℝ D z))
      ((norm_nonneg (fderiv ℝ (fderiv ℝ g) (D z))).trans h₂)
  have h₅ : 0 ≤ ‖fderiv ℝ g (D z)‖ := norm_nonneg (fderiv ℝ g (D z))
  have ha := norm_nonneg (conjWirtingerDeriv D z)
  have hb := norm_nonneg (fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ D w)) z)
  nlinarith

/-- **The bound on `∂̄ (g ∘ D)` near a point.** Let `g` be complex `C¹` at `D z`, and let `D` be
real differentiable near `z`. If `‖∂̄ D‖ ≤ b` near `z`, then
`‖∂̄ (g ∘ D)‖ ≤ (‖dg (D z)‖ + 1) b` near `z`. -/
theorem eventually_norm_conjWirtingerDeriv_comp_le (hg : ContDiffAt ℂ 1 g (D z))
    (hD : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ D w) {b : V → ℝ}
    (hb : ∀ᶠ w in 𝓝 z, ‖conjWirtingerDeriv D w‖ ≤ b w) :
    ∀ᶠ w in 𝓝 z, ‖conjWirtingerDeriv (g ∘ D) w‖ ≤ (‖fderiv ℂ g (D z)‖ + 1) * b w := by
  have hDc : ContinuousAt D z := hD.self_of_nhds.continuousAt
  have hgd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g (D w) :=
    hDc.eventually (hg.eventually_differentiableAt le_rfl)
  have hgc : ∀ᶠ w in 𝓝 z, ‖fderiv ℂ g (D w)‖ < ‖fderiv ℂ g (D z)‖ + 1 :=
    ((hg.continuousAt_fderiv one_ne_zero).comp hDc).norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hgd, hgc, hD, hb] with w hgw hcw hDw hbw
  rw [conjWirtingerDeriv_comp hgw hDw]
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ (‖fderiv ℂ g (D z)‖ + 1) * ‖conjWirtingerDeriv D w‖ := by gcongr
    _ ≤ _ := by gcongr

/-- **The chain rule for the conjugate Wirtinger derivative**, for real-differentiable maps: if
`g` is real differentiable at `D z` and `D` at `z`, then
`\bar∂(g ∘ D)(z) v = \bar∂g(D z)(dD z v) - I • dg(D z)(I • \bar∂D(z) v)`. When `g` is complex
differentiable, the last term is `dg(D z)(\bar∂D(z) v)`, as in Tau Ceti's
`TauCeti.conjWirtingerDeriv_comp`. -/
theorem conjWirtingerDeriv_comp_apply_of_differentiableAt (hg : DifferentiableAt ℝ g (D z))
    (hD : DifferentiableAt ℝ D z) (v : V) :
    conjWirtingerDeriv (g ∘ D) z v = conjWirtingerDeriv g (D z) (fderiv ℝ D z v) -
      Complex.I • fderiv ℝ g (D z) (Complex.I • conjWirtingerDeriv D z v) := by
  have h2 : (2 : ℂ) • conjWirtingerDeriv D z v =
      fderiv ℝ D z v + Complex.I • fderiv ℝ D z (Complex.I • v) := by
    rw [conjWirtingerDeriv_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hB : (2 : ℂ) • fderiv ℝ g (D z) (Complex.I • conjWirtingerDeriv D z v) =
      fderiv ℝ g (D z) (Complex.I • fderiv ℝ D z v - fderiv ℝ D z (Complex.I • v)) := by
    rw [two_smul, ← map_add, ← two_smul ℂ, smul_comm, h2, smul_add, Complex.I_smul_I_smul,
      sub_eq_add_neg]
  apply smul_right_injective X (two_ne_zero (α := ℂ))
  simp only
  rw [smul_sub, smul_comm (2 : ℂ) Complex.I (fderiv ℝ g (D z) _), hB, conjWirtingerDeriv_apply,
    conjWirtingerDeriv_apply, fderiv_comp z hg hD, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_sub]
  module

/-- **A bound on the conjugate Wirtinger derivative of a composition.** If `g` is real
differentiable at `D z` and `D` at `z`, then
`‖\bar∂(g ∘ D)(z)‖ ≤ ‖\bar∂g(D z)‖ ‖dD z‖ + ‖dg(D z)‖ ‖\bar∂D(z)‖`. -/
theorem norm_conjWirtingerDeriv_comp_le_of_differentiableAt (hg : DifferentiableAt ℝ g (D z))
    (hD : DifferentiableAt ℝ D z) :
    ‖conjWirtingerDeriv (g ∘ D) z‖ ≤ ‖conjWirtingerDeriv g (D z)‖ * ‖fderiv ℝ D z‖ +
      ‖fderiv ℝ g (D z)‖ * ‖conjWirtingerDeriv D z‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [conjWirtingerDeriv_comp_apply_of_differentiableAt hg hD]
  calc _ ≤ ‖conjWirtingerDeriv g (D z) (fderiv ℝ D z v)‖ +
        ‖fderiv ℝ g (D z) (Complex.I • conjWirtingerDeriv D z v)‖ := by
        grw [norm_sub_le, norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖conjWirtingerDeriv g (D z)‖ * (‖fderiv ℝ D z‖ * ‖v‖) +
        ‖fderiv ℝ g (D z)‖ * (‖conjWirtingerDeriv D z‖ * ‖v‖) := by
        grw [le_opNorm (conjWirtingerDeriv g (D z)), le_opNorm (fderiv ℝ D z),
          le_opNorm (fderiv ℝ g (D z)), norm_smul, Complex.norm_I, one_mul,
          le_opNorm (conjWirtingerDeriv D z)]
    _ = _ := by ring

/-- **A `∂̄` bound by a weight through a map with small `∂̄`.** Let `g` be real `C¹` at `D z`,
`D` real `C¹` at `z`, `φ` a weight continuous at `z` and nonnegative near `z`, and `k ≤ N`. If
`‖\bar∂g(D w)‖ ≤ a φ(w) ^ k` and `‖\bar∂D(w)‖ ≤ C₁ φ(w) ^ N` for `w` near `z`, then there is
`C'` with `‖\bar∂(g ∘ D)(w)‖ ≤ C' φ(w) ^ k` for `w` near `z`. -/
theorem exists_norm_conjWirtingerDeriv_comp_le_of_norm_conjWirtingerDeriv_le {φ : V → ℝ}
    {k N : ℕ} (hkN : k ≤ N) {a C₁ : ℝ} (hg : ContDiffAt ℝ 1 g (D z)) (hD : ContDiffAt ℝ 1 D z)
    (hφ : ContinuousAt φ z) (hφ0 : ∀ᶠ w in 𝓝 z, 0 ≤ φ w)
    (hgbar : ∀ᶠ w in 𝓝 z, ‖conjWirtingerDeriv g (D w)‖ ≤ a * φ w ^ k)
    (hDbar : ∀ᶠ w in 𝓝 z, ‖conjWirtingerDeriv D w‖ ≤ C₁ * φ w ^ N) :
    ∃ C', ∀ᶠ w in 𝓝 z, ‖conjWirtingerDeriv (g ∘ D) w‖ ≤ C' * φ w ^ k := by
  have hDt : Tendsto D (𝓝 z) (𝓝 (D z)) := hD.continuousAt.tendsto
  -- Bounds on the derivatives of `g` at `D w` and of `D` at `w`, and on the weight.
  have hdg := ((hg.fderiv_right (m := 0) le_rfl).continuousAt.tendsto.comp hDt).norm
  have hdD := (hD.fderiv_right (m := 0) le_rfl).continuousAt.norm
  set B₂ := ‖fderiv ℝ g (D z)‖ + 1
  set B₃ := ‖fderiv ℝ D z‖ + 1
  set T := |φ z| + 1
  set a' := max a 0
  set C₁' := max C₁ 0
  refine ⟨a' * B₃ + B₂ * (C₁' * T ^ (N - k)), ?_⟩
  filter_upwards [hgbar, hDbar, hφ0, hDt.eventually (hg.eventually (by simp)),
    hD.eventually (by simp), hdg.eventually (gt_mem_nhds (lt_add_one _)),
    hdD.eventually (gt_mem_nhds (lt_add_one _)),
    hφ.eventually (gt_mem_nhds ((le_abs_self (φ z)).trans_lt (lt_add_one _)))] with
    w hwg hwD hw0 hwgd hwDd hwB₂ hwB₃ hwT
  have h1 : ‖conjWirtingerDeriv g (D w)‖ ≤ a' * φ w ^ k :=
    hwg.trans (by gcongr; exact le_max_left _ _)
  have hN : φ w ^ N ≤ T ^ (N - k) * φ w ^ k := by
    rw [← Nat.sub_add_cancel hkN, pow_add, Nat.add_sub_cancel]
    gcongr
  have h4 : ‖conjWirtingerDeriv D w‖ ≤ C₁' * T ^ (N - k) * φ w ^ k := by
    grw [hwD, le_max_left C₁ 0, hN, mul_assoc]
  calc _ ≤ ‖conjWirtingerDeriv g (D w)‖ * ‖fderiv ℝ D w‖ +
        ‖fderiv ℝ g (D w)‖ * ‖conjWirtingerDeriv D w‖ :=
        norm_conjWirtingerDeriv_comp_le_of_differentiableAt (hwgd.differentiableAt one_ne_zero)
          (hwDd.differentiableAt one_ne_zero)
    _ ≤ a' * φ w ^ k * B₃ + B₂ * (C₁' * T ^ (N - k) * φ w ^ k) := by
        grw [h1, show ‖fderiv ℝ g (D w)‖ ≤ B₂ from hwB₂.le, hwB₃.le, h4]
    _ = _ := by ring

/-- **The conjugate Wirtinger derivative of `g` read through a composition `g ∘ D`.** If `g` is
real differentiable at `D z`, `D` at `z`, and `L` is a right inverse of the real derivative of
`D` at `z`, then `‖\bar∂g(D z)‖ ≤ (‖\bar∂(g ∘ D)(z)‖ + ‖dg(D z)‖ ‖\bar∂D(z)‖) ‖L‖`. So `g` is
almost holomorphic at `D z` where `g ∘ D` and `D` are almost holomorphic at `z` and `dD z` has a
right inverse of bounded norm. -/
theorem norm_conjWirtingerDeriv_le_of_fderiv_apply_eq (hg : DifferentiableAt ℝ g (D z))
    (hD : DifferentiableAt ℝ D z) {L : W →L[ℝ] V} (hL : ∀ u, fderiv ℝ D z (L u) = u) :
    ‖conjWirtingerDeriv g (D z)‖ ≤
      (‖conjWirtingerDeriv (g ∘ D) z‖ + ‖fderiv ℝ g (D z)‖ * ‖conjWirtingerDeriv D z‖) * ‖L‖ := by
  refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h := conjWirtingerDeriv_comp_apply_of_differentiableAt hg hD (L u)
  rw [hL, eq_sub_iff_add_eq] at h
  rw [← h]
  calc _ ≤ ‖conjWirtingerDeriv (g ∘ D) z (L u)‖ +
        ‖fderiv ℝ g (D z) (Complex.I • conjWirtingerDeriv D z (L u))‖ := by
        grw [norm_add_le, norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖conjWirtingerDeriv (g ∘ D) z‖ * ‖L u‖ +
        ‖fderiv ℝ g (D z)‖ * (‖conjWirtingerDeriv D z‖ * ‖L u‖) := by
        grw [le_opNorm (conjWirtingerDeriv (g ∘ D) z), le_opNorm (fderiv ℝ g (D z)), norm_smul,
          Complex.norm_I, one_mul, le_opNorm (conjWirtingerDeriv D z)]
    _ = (‖conjWirtingerDeriv (g ∘ D) z‖ + ‖fderiv ℝ g (D z)‖ * ‖conjWirtingerDeriv D z‖) *
        ‖L u‖ := by ring
    _ ≤ _ := by grw [le_opNorm L, mul_assoc]

/-- **The conjugate Wirtinger derivative of `h ∘ P.symm`, for a local inverse `P.symm`.** At a
point `z` of the source of an open partial homeomorphism `P` between complex normed spaces,
where `P` and `h` are real differentiable at `z` and `P.symm` at `P z`, the bound
`‖\bar∂(h ∘ P.symm)(P z)‖ ≤ (‖\bar∂h(z)‖ + ‖d(h ∘ P.symm)(P z)‖ ‖\bar∂P(z)‖) ‖dP.symm(P z)‖`
holds. -/
theorem _root_.OpenPartialHomeomorph.norm_conjWirtingerDeriv_comp_symm_le
    (P : OpenPartialHomeomorph V W) {h : V → X} (hz : z ∈ P.source)
    (hP : DifferentiableAt ℝ P z) (hPs : DifferentiableAt ℝ P.symm (P z))
    (hh : DifferentiableAt ℝ h z) :
    ‖conjWirtingerDeriv (h ∘ P.symm) (P z)‖ ≤
      (‖conjWirtingerDeriv h z‖ + ‖fderiv ℝ (h ∘ P.symm) (P z)‖ * ‖conjWirtingerDeriv P z‖) *
        ‖fderiv ℝ P.symm (P z)‖ := by
  have hd : DifferentiableAt ℝ (h ∘ P.symm) (P z) :=
    DifferentiableAt.comp _ (by rwa [P.left_inv hz]) hPs
  have hb := norm_conjWirtingerDeriv_le_of_fderiv_apply_eq hd hP
    (P.fderiv_apply_fderiv_symm_apply_of_mem_source hz hP hPs)
  have hev : (h ∘ P.symm) ∘ P =ᶠ[𝓝 z] h := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw
    simp [P.left_inv hw]
  rwa [hev.conjWirtingerDeriv_eq] at hb

/-- For a complex-linear equivalence `L`, the complex-antilinear part of the real derivative of
`g ∘ L` at `y` is that of `g` at `L y`, composed with `L`: the form of Tau Ceti's
`TauCeti.conjWirtingerDeriv_comp_continuousLinearEquiv` for
`ContinuousLinearMap.complexAntilinearPartL`. No differentiability is needed. -/
theorem complexAntilinearPartL_fderiv_comp_continuousLinearEquiv (L : V ≃L[ℂ] W) (g : W → X)
    (y : V) :
    complexAntilinearPartL (fderiv ℝ (g ∘ L) y) =
      (complexAntilinearPartL (fderiv ℝ g (L y))).comp ((L : V →L[ℂ] W).restrictScalars ℝ) := by
  ext v
  simpa [← restrictScalarsₛₗLI_comp_complexAntilinearPartCLM,
    ← conjWirtingerDeriv_eq_complexAntilinearPart]
    using DFunLike.congr_fun (conjWirtingerDeriv_comp_continuousLinearEquiv L g y) v

/-- **The derivative of `∂̄` before a complex-linear change of variables, in norm.** For a
complex-linear equivalence `L`, the derivative at `x` of
`y ↦ complexAntilinearPartL (fderiv ℝ (g ∘ L) y)` has norm at most `‖L‖ ^ 2` times that of
`w ↦ complexAntilinearPartL (fderiv ℝ g w)` at `L x`. No differentiability is needed. -/
theorem norm_fderiv_complexAntilinearPartL_fderiv_comp_continuousLinearEquiv_le
    (L : V ≃L[ℂ] W) (g : W → X) (x : V) :
    ‖fderiv ℝ (fun y ↦ complexAntilinearPartL (fderiv ℝ (g ∘ L) y)) x‖ ≤
      ‖(L : V →L[ℂ] W)‖ ^ 2 *
        ‖fderiv ℝ (fun w ↦ complexAntilinearPartL (fderiv ℝ g w)) (L x)‖ := by
  set Lr : W ≃L[ℝ] V := (L.restrictScalars' ℝ).symm
  have hLr : ⇑(L.restrictScalars' ℝ : V ≃L[ℝ] W) = ⇑L :=
    ContinuousLinearEquiv.coe_restrictScalars' _ _
  have hLc : ((L.restrictScalars' ℝ : V ≃L[ℝ] W) : V →L[ℝ] W) =
      (L : V →L[ℂ] W).restrictScalars ℝ := by
    ext v
    simp
  set F : W → W →L[ℝ] X := fun w ↦ complexAntilinearPartL (fderiv ℝ g w)
  have hf : (fun y ↦ complexAntilinearPartL (fderiv ℝ (g ∘ L) y)) =
      fun y ↦ Lr.arrowCongr (.refl ℝ X) (F (Lr.symm y + 0)) := by
    funext y
    rw [complexAntilinearPartL_fderiv_comp_continuousLinearEquiv, add_zero]
    ext v
    simp [Lr, F, hLr]
  have h := Lr.norm_iteratedFDeriv_arrowCongr_comp_le (.refl ℝ X) F 0 1 x
  rw [← hf, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, add_zero] at h
  refine h.trans ?_
  have hn : ‖(Lr.symm : V →L[ℝ] W)‖ = ‖(L : V →L[ℂ] W)‖ := by
    rw [ContinuousLinearEquiv.symm_symm, hLc, ContinuousLinearMap.norm_restrictScalars]
  rw [hn, show Lr.symm x = L x by simp [Lr, hLr]]
  calc _ ≤ 1 * ‖(L : V →L[ℂ] W)‖ ^ 2 * ‖fderiv ℝ F (L x)‖ := by
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ = _ := by ring

end TauCeti

end
