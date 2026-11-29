/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import SymplecticGeometry.Analysis.Complex.QuotientDel.BadParameters
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.Calculus.FDeriv.LeftInverseAlong
import SymplecticGeometry.Analysis.Calculus.FDeriv.Mul
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Coordinates
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.LeftInverseAlong
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2

/-!
# Approximate holomorphy of the jet map and of its building blocks

The coefficients of `SymplecticGeometry.quotientDelJetMap h z` are polynomials in the coordinates
of `z` and in three families of scalar functions of `z`: `(h z)⁻¹`, the Wirtinger derivatives
`∂ᵢh z` and the second Wirtinger derivatives `∂ⱼ∂ᵢh z`. This file shows that each of these is
approximately holomorphic on the unit ball of `EuclideanSpace ℂ σ` when `h` is: if `h` is `C³`
with `3`-jet norm at most `A` there (and `‖h‖ ≥ A⁻¹` for the inverse), and the `2`-jets of the
functions `y ↦ \bar∂h(y) eₖ` are at most `ε`, then each function of the three families is real
differentiable on the ball, its value and its derivative are bounded by a constant `C` that
depends only on `A` and `card σ`, and its conjugate Wirtinger derivative is bounded by `C * ε`.
From these it follows that `z ↦ quotientDelJetMap h z` itself is approximately holomorphic on
the ball, with a derivative bounded by `C` and a conjugate Wirtinger derivative bounded by
`C * ε`. On the closed ball `closedBall 0 r₀` on which the composition
`symmetrizedJetProj ∘L quotientDelJetMap h z` is invertible, the left inverse
`(quotientDelJetMap h z).leftInverseAlong symmetrizedJetProj` is then approximately holomorphic
too. Both maps are moreover `C^m` where `h` is `C^(m+2)`. This is a step of the quantitative
transversality argument of Donaldson [Donaldson1999] and Auroux [Auroux2000, Proposition 2].

The conjugate derivatives are computed through Tau Ceti's
`TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`: `\bar∂` commutes with `∂` on `C²` maps, so on
the coordinate vectors the conjugate derivatives of `∂ᵢh` and `∂ⱼ∂ᵢh` are first and second
Wirtinger derivatives of the functions `y ↦ \bar∂h(y) eₖ`, which their `2`-jets bound. For the
inverse, `TauCeti.norm_conjWirtingerDeriv_inv_le` bounds `\bar∂(h⁻¹)` by `‖h⁻¹‖² ‖\bar∂h‖`.

## Main results

* `SymplecticGeometry.norm_conjWirtingerDeriv_wirtingerDeriv_apply_le`,
  `SymplecticGeometry.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le`: at a point,
  the conjugate Wirtinger derivatives of `y ↦ ∂g(y) u` and of `y ↦ ∂(∂g(·) u)(y) v` are bounded
  by the first and the second derivatives there of the functions `y ↦ \bar∂g(y) eₖ`. The
  operator norm is bounded through the values on the coordinate vectors by
  `ContinuousLinearMap.opNorm_le_sum_norm_apply_single`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_inv_le`,
  `SymplecticGeometry.exists_norm_conjWirtingerDeriv_wirtingerDeriv_apply_le`,
  `SymplecticGeometry.exists_norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le`: the
  three families on the unit ball, each with a constant `C` depending only on `A` and `card σ`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_quotientDelJetMap_le`: the jet map on the
  unit ball, with a constant `C` depending only on `A` and `σ`. Its entries, given by
  `quotientDelJetMap_apply_fst_apply` and `quotientDelJetMap_apply_snd_apply_single_apply`, are
  sums of products of the three families, of constants and of coordinates, so
  `exists_quotientDelJetMap_entries_of_closure`, applied to a private predicate closed under sums
  and products, bounds them, as it does for `exists_norm_quotientDelJetMap_le`; Tau Ceti's
  `TauCeti.conjWirtingerDeriv_fun_mul` is the Leibniz rule for
  `\bar∂`. `EuclideanSpace.norm_fderiv_clm_prod_apply_le` and
  `EuclideanSpace.norm_conjWirtingerDeriv_clm_prod_le` then pass from the entries to the map.
  The derivative is bounded on each vector, `‖Df(z) v‖ ≤ C ‖v‖`: instance search finds no norm
  on the real-linear maps into the complex-linear maps into
  `EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_leftInverseAlong_quotientDelJetMap_le`:
  the left inverse of the jet map along `symmetrizedJetProj` on `closedBall 0 r₀`, with the
  radius `r₀` of `exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap` and a constant
  `C` depending only on `A` and `σ`. Its derivative and its conjugate Wirtinger derivative are
  at most `‖L z‖ ^ 2` times those of the jet map, by
  `DifferentiableAt.norm_fderiv_leftInverseAlong_of_complex_apply_le` and
  `TauCeti.norm_conjWirtingerDeriv_leftInverseAlong_le`.
  As for the jet map, its derivative is bounded on each vector.
* `SymplecticGeometry.contDiffAt_quotientDelJetMap`,
  `SymplecticGeometry.contDiffAt_leftInverseAlong_quotientDelJetMap`: where `h` is `C^(m+2)` and
  `h z ≠ 0`, the jet map is `C^m` at `z`, and so is its left inverse along `symmetrizedJetProj`
  where `symmetrizedJetProj ∘L quotientDelJetMap h z` is invertible. The entries of the jet map
  are `C^m` by `exists_quotientDelJetMap_entries_of_closure`, applied to `ContDiffAt`, and
  `EuclideanSpace.contDiffAt_clm_iff` passes from the entries to the map; the left inverse
  follows by `ContDiffAt.leftInverseAlong_of_complex`, from Tau Ceti's
  `ContDiffAt.leftInverseAlong`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

namespace SymplecticGeometry

open TauCeti Metric

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section Pointwise

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {z : EuclideanSpace ℂ σ} {ε : ℝ}

/-- **The conjugate Wirtinger derivative of a Wirtinger derivative.** For `g` real `C²` at `z`,
if the derivatives at `z` of the functions `y ↦ \bar∂g(y) eₖ` have norm at most `ε`, then the
conjugate Wirtinger derivative of `y ↦ ∂g(y) u` at `z` has norm at most `card σ * ε * ‖u‖`. -/
theorem norm_conjWirtingerDeriv_wirtingerDeriv_apply_le {g : EuclideanSpace ℂ σ → W}
    (hg : ContDiffAt ℝ 2 g z) (u : EuclideanSpace ℂ σ)
    (hb : ∀ k, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single k 1)) z‖ ≤ ε) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv g y u) z‖ ≤ Fintype.card σ * ε * ‖u‖ := by
  refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_single _).trans ?_
  calc ∑ k, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv g y u) z (EuclideanSpace.single k 1)‖
      ≤ ∑ _k : σ, ε * ‖u‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [← wirtingerDeriv_conjWirtingerDeriv_comm hg]
        exact (norm_wirtingerDeriv_apply_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
    _ = Fintype.card σ * ε * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **The conjugate Wirtinger derivative of a second Wirtinger derivative.** For `g` real `C³` at
`z`, if the second derivatives at `z` of the functions `y ↦ \bar∂g(y) eₖ` have norm at most `ε`,
then the conjugate Wirtinger derivative of `y ↦ ∂(∂g(·) u)(y) v` at `z` has norm at most
`card σ * ε * ‖u‖ * ‖v‖`. -/
theorem norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le
    {g : EuclideanSpace ℂ σ → W} (hg : ContDiffAt ℝ 3 g z) (u v : EuclideanSpace ℂ σ)
    (hb : ∀ k, ‖iteratedFDeriv ℝ 2
      (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single k 1)) z‖ ≤ ε) :
    ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv g y u) y v) z‖ ≤
      Fintype.card σ * ε * ‖u‖ * ‖v‖ := by
  have hu : ContDiffAt ℝ 2 (fun y ↦ wirtingerDeriv g y u) z :=
    hg.wirtingerDeriv_apply (by norm_num) u
  refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_single _).trans ?_
  calc ∑ k, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv g y u) y v) z
        (EuclideanSpace.single k 1)‖
      ≤ ∑ _k : σ, ε * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun k _ ↦ by
        set e := EuclideanSpace.single k (1 : ℂ)
        -- Near `z`, `\bar∂ (∂g(·) u)(y) e = ∂(\bar∂g(·) e)(y) u`, since `g` is `C²` there.
        have hev : (fun y ↦ conjWirtingerDeriv (fun y ↦ wirtingerDeriv g y u) y e) =ᶠ[nhds z]
            fun y ↦ wirtingerDeriv (fun y ↦ conjWirtingerDeriv g y e) y u :=
          (hg.eventually (by simp)).mono fun y hy ↦
            (wirtingerDeriv_conjWirtingerDeriv_comm (hy.of_le (by norm_num)) e u).symm
        have hbk : ContDiffAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y e) z :=
          hg.conjWirtingerDeriv_apply (by norm_num) e
        rw [← wirtingerDeriv_conjWirtingerDeriv_comm hu, hev.wirtingerDeriv_eq]
        refine (norm_wirtingerDeriv_apply_le _ _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (hbk.norm_fderiv_wirtingerDeriv_apply_le u).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact hb k
    _ = Fintype.card σ * ε * ‖u‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Pointwise

section Ball

variable {A : ℝ}

/-- **Approximate holomorphy of `h⁻¹`.** For `1 ≤ A` there is a constant `C`, depending only on
`A` and `σ`, such that the following holds for every `h` and every `0 ≤ ε`. If on the unit ball
of `EuclideanSpace ℂ σ` the function `h` is `C³` with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹`,
and the `2`-jet norms of the functions `y ↦ \bar∂h(y) eⱼ` are at most `ε`, then at every point
of the ball `y ↦ (h y)⁻¹` is real differentiable, its value and its derivative have norm at most
`C`, and its conjugate Wirtinger derivative has norm at most `C * ε`. -/
theorem exists_norm_conjWirtingerDeriv_inv_le (hA : 1 ≤ A) :
    ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      (∀ z ∈ ball 0 1, ∀ j,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
      ∀ z ∈ ball 0 1, DifferentiableAt ℝ (fun y ↦ (h y)⁻¹) z ∧ ‖(h z)⁻¹‖ ≤ C ∧
        ‖fderiv ℝ (fun y ↦ (h y)⁻¹) z‖ ≤ C ∧
        ‖conjWirtingerDeriv (fun y ↦ (h y)⁻¹) z‖ ≤ C * ε := by
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hA₃ : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
  have hA₂ : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA (by norm_num)
  refine ⟨(Fintype.card σ + 1) * A ^ 3, fun h ε hε hh hb z hz ↦ ?_⟩
  obtain ⟨h3, hJ, hL⟩ := hh z hz
  have hd : DifferentiableAt ℝ h z := h3.differentiableAt (by norm_num)
  have hne : h z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hA₀).trans_le hL)
  have hinv : ‖(h z)⁻¹‖ ≤ A := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ hA₀ hL
  have hC : A ^ 3 ≤ (Fintype.card σ + 1) * A ^ 3 := le_mul_of_one_le_left (by positivity)
    (by linarith)
  refine ⟨hd.inv hne, hinv.trans (hA₃.trans hC), ?_, ?_⟩
  · refine ((norm_fderiv_inv_le hd hne).trans ?_).trans hC
    calc ‖(h z)⁻¹‖ ^ 2 * ‖fderiv ℝ h z‖ ≤ A ^ 2 * A :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv 2)
            ((norm_fderiv_le_jetNormAt (by norm_num) h z).trans hJ) (norm_nonneg _)
            (by positivity)
      _ = A ^ 3 := by ring
  · have hc : ‖conjWirtingerDeriv h z‖ ≤ Fintype.card σ * ε := by
      refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_single _).trans ?_
      simpa using Finset.sum_le_card_nsmul Finset.univ _ ε fun k _ ↦
        (norm_le_jetNormAt 2 _ z).trans (hb z hz k)
    calc ‖conjWirtingerDeriv (fun y ↦ (h y)⁻¹) z‖
        ≤ ‖(h z)⁻¹‖ ^ 2 * ‖conjWirtingerDeriv h z‖ := norm_conjWirtingerDeriv_inv_le hd hne
      _ ≤ A ^ 2 * (Fintype.card σ * ε) := by gcongr
      _ ≤ A ^ 3 * ((Fintype.card σ + 1) * ε) := by gcongr; linarith
      _ = (Fintype.card σ + 1) * A ^ 3 * ε := by ring

/-- **Approximate holomorphy of `∂ᵢh`.** For every `A` there is a constant `C`, depending only on
`A` and `σ`, such that the following holds for every `h` and every `0 ≤ ε`. If on the unit ball
of `EuclideanSpace ℂ σ` the function `h` is `C³` with `3`-jet norm at most `A`, and the `2`-jet
norms of the functions `y ↦ \bar∂h(y) eⱼ` are at most `ε`, then at every point of the ball and
for every `i` the function `y ↦ ∂h(y) eᵢ` is real differentiable, its value and its derivative
have norm at most `C`, and its conjugate Wirtinger derivative has norm at most `C * ε`. -/
theorem exists_norm_conjWirtingerDeriv_wirtingerDeriv_apply_le (A : ℝ) :
    ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A) →
      (∀ z ∈ ball 0 1, ∀ j,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
      ∀ z ∈ ball 0 1, ∀ i,
        DifferentiableAt ℝ (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z ∧
        ‖wirtingerDeriv h z (EuclideanSpace.single i 1)‖ ≤ C ∧
        ‖fderiv ℝ (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z‖ ≤ C ∧
        ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z‖ ≤
          C * ε := by
  refine ⟨A + Fintype.card σ, fun h ε hε hh hb z hz i ↦ ?_⟩
  obtain ⟨h3, hJ⟩ := hh z hz
  have hA₀ : 0 ≤ A := (jetNormAt_nonneg 3 h z).trans hJ
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hAC : A ≤ A + Fintype.card σ := le_add_of_nonneg_right hn
  have h2 : ContDiffAt ℝ 2 h z := h3.of_le (by norm_num)
  have hD (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k h z‖ ≤ A :=
    (norm_iteratedFDeriv_le_jetNormAt (by omega) h z).trans hJ
  refine ⟨(h3.wirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt one_ne_zero,
    ?_, ?_, ?_⟩
  · refine ((norm_wirtingerDeriv_apply_le h z _).trans ?_).trans hAC
    rw [PiLp.norm_single, norm_one, mul_one]
    simpa using hD 1 (by norm_num)
  · refine ((h2.norm_fderiv_wirtingerDeriv_apply_le _).trans ?_).trans hAC
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hD 2 le_rfl
  · refine (norm_conjWirtingerDeriv_wirtingerDeriv_apply_le h2 _ fun k ↦
      (norm_fderiv_le_jetNormAt (by norm_num) _ z).trans (hb z hz k)).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, mul_comm _ ε, mul_comm _ ε]
    gcongr
    exact le_add_of_nonneg_left hA₀

/-- **Approximate holomorphy of `∂ⱼ∂ᵢh`.** For every `A` there is a constant `C`, depending only
on `A` and `σ`, such that the following holds for every `h` and every `0 ≤ ε`. If on the unit
ball of `EuclideanSpace ℂ σ` the function `h` is `C³` with `3`-jet norm at most `A`, and the
`2`-jet norms of the functions `y ↦ \bar∂h(y) eₖ` are at most `ε`, then at every point of the
ball and for all `i` and `j` the function `y ↦ ∂(∂h(·) eᵢ)(y) eⱼ` is real differentiable, its
value and its derivative have norm at most `C`, and its conjugate Wirtinger derivative has norm
at most `C * ε`. -/
theorem exists_norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le (A : ℝ) :
    ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A) →
      (∀ z ∈ ball 0 1, ∀ k,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single k 1)) z ≤ ε) →
      ∀ z ∈ ball 0 1, ∀ i j,
        DifferentiableAt ℝ (fun y ↦ wirtingerDeriv
          (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single j 1)) z ∧
        ‖wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1)‖ ≤ C ∧
        ‖fderiv ℝ (fun y ↦ wirtingerDeriv
          (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single j 1)) z‖ ≤ C ∧
        ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv
          (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single j 1)) z‖ ≤ C * ε := by
  refine ⟨A + Fintype.card σ, fun h ε hε hh hb z hz i j ↦ ?_⟩
  obtain ⟨h3, hJ⟩ := hh z hz
  have hA₀ : 0 ≤ A := (jetNormAt_nonneg 3 h z).trans hJ
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hAC : A ≤ A + Fintype.card σ := le_add_of_nonneg_right hn
  have hu : ContDiffAt ℝ 2 (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z :=
    h3.wirtingerDeriv_apply (by norm_num) _
  -- The `k`-th derivative of `y ↦ ∂h(y) eᵢ` is bounded by the `(k + 1)`-th of `h`.
  have hD (k : ℕ) (hk : k ≤ 2) :
      ‖iteratedFDeriv ℝ k (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z‖ ≤ A := by
    refine ((h3.of_le (by norm_cast; omega)).norm_iteratedFDeriv_wirtingerDeriv_apply_le
      _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact (norm_iteratedFDeriv_le_jetNormAt (by omega) h z).trans hJ
  refine ⟨(hu.wirtingerDeriv_apply (m := 1) (by norm_num) _).differentiableAt one_ne_zero,
    ?_, ?_, ?_⟩
  · refine ((norm_wirtingerDeriv_apply_le _ z _).trans ?_).trans hAC
    rw [PiLp.norm_single, norm_one, mul_one]
    simpa using hD 1 (by norm_num)
  · refine ((hu.norm_fderiv_wirtingerDeriv_apply_le _).trans ?_).trans hAC
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hD 2 le_rfl
  · refine (norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le h3 _ _ fun k ↦
      (norm_iteratedFDeriv_le_jetNormAt le_rfl _ z).trans (hb z hz k)).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, PiLp.norm_single, norm_one, mul_one,
      mul_comm _ ε, mul_comm _ ε]
    gcongr
    exact le_add_of_nonneg_left hA₀

end Ball

/-! ### The jet map -/

section JetMap

/-- On the unit ball, `f` is real differentiable, its value and its derivative have norm at most
`C`, and its conjugate Wirtinger derivative has norm at most `C * ε`: the bookkeeping of the
proof of `exists_norm_conjWirtingerDeriv_quotientDelJetMap_le`, closed under sums and
products. -/
private def IsApproxHol (ε C : ℝ) (f : EuclideanSpace ℂ σ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : EuclideanSpace ℂ σ) 1, DifferentiableAt ℝ f z ∧ ‖f z‖ ≤ C ∧
    ‖fderiv ℝ f z‖ ≤ C ∧ ‖conjWirtingerDeriv f z‖ ≤ C * ε

namespace IsApproxHol

omit [DecidableEq σ]

variable {ε a b : ℝ} {f₁ f₂ : EuclideanSpace ℂ σ → ℂ}

private theorem nonneg (hf : IsApproxHol ε a f₁) : 0 ≤ a :=
  (norm_nonneg _).trans (hf 0 (mem_ball_self one_pos)).2.1

private theorem mono (hε : 0 ≤ ε) (hf : IsApproxHol ε a f₁) (hab : a ≤ b) :
    IsApproxHol ε b f₁ := fun z hz ↦
  ⟨(hf z hz).1, (hf z hz).2.1.trans hab, (hf z hz).2.2.1.trans hab,
    (hf z hz).2.2.2.trans (mul_le_mul_of_nonneg_right hab hε)⟩

private theorem const (hε : 0 ≤ ε) {c : ℂ} (hc : ‖c‖ ≤ 2) :
    IsApproxHol (σ := σ) ε 2 fun _ ↦ c := fun _ _ ↦ by
  refine ⟨differentiableAt_const _, hc, by simp, ?_⟩
  rw [(differentiableAt_const (𝕜 := ℂ) c).conjWirtingerDeriv_eq_zero, norm_zero]
  positivity

private theorem coord (hε : 0 ≤ ε) (j : σ) :
    IsApproxHol ε 1 fun z : EuclideanSpace ℂ σ ↦ z j := fun z hz ↦ by
  have hF : HasFDerivAt (fun y : EuclideanSpace ℂ σ ↦ y j)
      (EuclideanSpace.proj j : EuclideanSpace ℂ σ →L[ℂ] ℂ) z :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ σ →L[ℂ] ℂ).hasFDerivAt
  have hL := hF.differentiableAt
  refine ⟨hL.restrictScalars ℝ, (PiLp.norm_apply_le z j).trans (mem_ball_zero_iff.1 hz).le,
    ?_, by rw [hL.conjWirtingerDeriv_eq_zero, norm_zero]; positivity⟩
  rw [hL.fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars, hF.fderiv]
  exact PiLp.norm_proj_le j

private theorem add (hf : IsApproxHol ε a f₁) (hg : IsApproxHol ε b f₂) :
    IsApproxHol ε (a + b) fun z ↦ f₁ z + f₂ z := fun z hz ↦ by
  obtain ⟨hd₁, hv₁, hD₁, hc₁⟩ := hf z hz
  obtain ⟨hd₂, hv₂, hD₂, hc₂⟩ := hg z hz
  refine ⟨hd₁.add hd₂, (norm_add_le _ _).trans (add_le_add hv₁ hv₂), ?_, ?_⟩
  · rw [fderiv_fun_add hd₁ hd₂]
    exact (norm_add_le _ _).trans (add_le_add hD₁ hD₂)
  · rw [← Pi.add_def, conjWirtingerDeriv_add hd₁ hd₂, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hc₁ hc₂)

private theorem sub (hf : IsApproxHol ε a f₁) (hg : IsApproxHol ε b f₂) :
    IsApproxHol ε (a + b) fun z ↦ f₁ z - f₂ z := fun z hz ↦ by
  obtain ⟨hd₁, hv₁, hD₁, hc₁⟩ := hf z hz
  obtain ⟨hd₂, hv₂, hD₂, hc₂⟩ := hg z hz
  refine ⟨hd₁.sub hd₂, (norm_sub_le _ _).trans (add_le_add hv₁ hv₂), ?_, ?_⟩
  · rw [fderiv_fun_sub hd₁ hd₂]
    exact (norm_sub_le _ _).trans (add_le_add hD₁ hD₂)
  · rw [conjWirtingerDeriv_fun_sub hd₁ hd₂, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hc₁ hc₂)

private theorem mul (hf : IsApproxHol ε a f₁) (hg : IsApproxHol ε b f₂) :
    IsApproxHol ε (2 * a * b) fun z ↦ f₁ z * f₂ z := fun z hz ↦ by
  have ha := hf.nonneg
  have hb := hg.nonneg
  obtain ⟨hd₁, hv₁, hD₁, hc₁⟩ := hf z hz
  obtain ⟨hd₂, hv₂, hD₂, hc₂⟩ := hg z hz
  have hab : ‖f₁ z‖ * ‖f₂ z‖ ≤ a * b := mul_le_mul hv₁ hv₂ (norm_nonneg _) ha
  refine ⟨hd₁.mul hd₂, ?_, ?_, ?_⟩
  · rw [norm_mul]
    nlinarith [mul_nonneg ha hb]
  · refine (norm_fderiv_mul_le hd₁ hd₂).trans ?_
    nlinarith [mul_le_mul hv₁ hD₂ (norm_nonneg _) ha, mul_le_mul hv₂ hD₁ (norm_nonneg _) hb]
  · rw [conjWirtingerDeriv_fun_mul hd₁ hd₂]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    nlinarith [mul_le_mul hv₁ hc₂ (norm_nonneg _) ha, mul_le_mul hv₂ hc₁ (norm_nonneg _) hb]

private theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} {f : ι → EuclideanSpace ℂ σ → ℂ}
    (h : ∀ i ∈ s, IsApproxHol ε (a i) (f i)) :
    IsApproxHol ε (∑ i ∈ s, a i) fun z ↦ ∑ i ∈ s, f i z := fun z hz ↦ by
  have hd (i) (hi : i ∈ s) : DifferentiableAt ℝ (f i) z := (h i hi z hz).1
  refine ⟨DifferentiableAt.fun_sum hd, norm_sum_le_of_le _ fun i hi ↦ (h i hi z hz).2.1, ?_, ?_⟩
  · rw [fderiv_fun_sum hd]
    exact norm_sum_le_of_le _ fun i hi ↦ (h i hi z hz).2.2.1
  · rw [conjWirtingerDeriv_fun_sum hd, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i hi ↦ (h i hi z hz).2.2.2

end IsApproxHol

variable {A : ℝ}

/-- The hypotheses on `h` and `ε` of `exists_norm_conjWirtingerDeriv_quotientDelJetMap_le`. -/
private abbrev ApproxHolHyp (A ε : ℝ) (h : EuclideanSpace ℂ σ → ℂ) : Prop :=
  0 ≤ ε ∧ (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) ∧
    ∀ z ∈ ball 0 1, ∀ j,
      jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε

/-- The three families of building blocks of the jet map, with one constant. -/
private theorem exists_isApproxHol_blocks (hA : 1 ≤ A) :
    ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), ApproxHolHyp A ε h →
      IsApproxHol ε C (fun z ↦ (h z)⁻¹) ∧
      (∀ i, IsApproxHol ε C fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1)) ∧
      ∀ i j, IsApproxHol ε C fun z ↦ wirtingerDeriv
        (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_conjWirtingerDeriv_inv_le (σ := σ) hA
  obtain ⟨C₂, hC₂⟩ := exists_norm_conjWirtingerDeriv_wirtingerDeriv_apply_le (σ := σ) A
  obtain ⟨C₃, hC₃⟩ := exists_norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le
    (σ := σ) A
  refine ⟨max (max C₁ C₂) C₃, fun h ε ⟨hε, hh, hb⟩ ↦ ?_⟩
  have hh' (z) (hz : z ∈ ball (0 : EuclideanSpace ℂ σ) 1) :=
    And.intro (hh z hz).1 (hh z hz).2.1
  refine ⟨IsApproxHol.mono hε (hC₁ h ε hε hh hb) ((le_max_left _ _).trans (le_max_left _ _)),
    fun i ↦ IsApproxHol.mono hε (fun z hz ↦ hC₂ h ε hε hh' hb z hz i)
      ((le_max_right _ _).trans (le_max_left _ _)),
    fun i j ↦ IsApproxHol.mono hε (fun z hz ↦ hC₃ h ε hε hh' hb z hz i j) (le_max_right _ _)⟩

/-- **Approximate holomorphy of the jet map.** For `1 ≤ A` there is a constant `C`, depending
only on `A` and `σ`, such that the following holds for every `h` and every `0 ≤ ε`. If on the
unit ball of `EuclideanSpace ℂ σ` the function `h` is `C³` with `3`-jet norm at most `A` and
`‖h‖ ≥ A⁻¹`, and the `2`-jet norms of the functions `y ↦ \bar∂h(y) eⱼ` are at most `ε`, then at
every point `z` of the ball the map `y ↦ quotientDelJetMap h y` is real differentiable, its
derivative at `z` has operator norm at most `C` (stated as `‖D(z) v‖ ≤ C ‖v‖` for every `v`), and
its conjugate Wirtinger derivative at `z` has norm at most `C * ε`. Its value is bounded by
`exists_norm_quotientDelJetMap_le`. -/
theorem exists_norm_conjWirtingerDeriv_quotientDelJetMap_le (hA : 1 ≤ A) :
    ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      (∀ z ∈ ball 0 1, ∀ j,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
      ∀ z ∈ ball 0 1, DifferentiableAt ℝ (quotientDelJetMap h) z ∧
        (∀ v, ‖fderiv ℝ (quotientDelJetMap h) z v‖ ≤ C * ‖v‖) ∧
        ‖conjWirtingerDeriv (quotientDelJetMap h) z‖ ≤ C * ε := by
  obtain ⟨C₀, hC₀⟩ := exists_isApproxHol_blocks (σ := σ) hA
  obtain ⟨C₁, hC₁⟩ := exists_quotientDelJetMap_entries_of_closure (σ := σ) C₀
  set C := max C₁ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨Fintype.card (σ ⊕ Sym2 σ) *
    ((Fintype.card σ + Fintype.card σ * Fintype.card σ) * C), fun h ε hε hh hb z hz ↦ ?_⟩
  obtain ⟨hk, hd, hH⟩ := hC₀ h ε ⟨hε, hh, hb⟩
  have he := hC₁ (IsApproxHol ε) (fun _ _ _ hf hab ↦ hf.mono hε hab)
    (fun _ hc ↦ IsApproxHol.const hε hc) (IsApproxHol.coord hε)
    (fun _ _ _ _ ↦ IsApproxHol.add) (fun _ _ _ _ ↦ IsApproxHol.sub)
    (fun _ _ _ _ ↦ IsApproxHol.mul) (fun _ _ hf ↦ IsApproxHol.sum Finset.univ fun i _ ↦ hf i) h
    hk hd hH
  have hw (k : σ ⊕ Sym2 σ) : ‖EuclideanSpace.single k (1 : ℂ)‖ ≤ 1 := by simp
  have e₁ (k : σ ⊕ Sym2 σ) (i : σ) :=
    ((he _ (hw k)).1 i).mono hε (le_max_left C₁ 0) z hz
  have e₂ (k : σ ⊕ Sym2 σ) (i j : σ) :=
    ((he _ (hw k)).2 i j).mono hε (le_max_left C₁ 0) z hz
  refine ⟨EuclideanSpace.differentiableAt_clm_iff.2 fun k ↦
      ((differentiableAt_piLp 2).2 fun i ↦ (e₁ k i).1).prodMk
        (EuclideanSpace.differentiableAt_clm_iff.2 fun j ↦
          (differentiableAt_piLp 2).2 fun i ↦ (e₂ k i j).1),
    EuclideanSpace.norm_fderiv_clm_prod_apply_le hC (fun k i ↦ (e₁ k i).2.2.1)
      fun k i j ↦ (e₂ k i j).2.2.1,
    ?_⟩
  simpa only [mul_assoc] using
    EuclideanSpace.norm_conjWirtingerDeriv_clm_prod_le (T := quotientDelJetMap h)
      (x := z) (mul_nonneg hC hε) (fun k i ↦ (e₁ k i).2.2.2) fun k i j ↦ (e₂ k i j).2.2.2


/-- **Regularity of the jet map.** Where `h` is `C^(m+2)` and does not vanish, the map
`y ↦ quotientDelJetMap h y` is `C^m`. -/
theorem contDiffAt_quotientDelJetMap {h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}
    {m n : WithTop ℕ∞} (hh : ContDiffAt ℝ n h z) (hz : h z ≠ 0) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (quotientDelJetMap h) z := by
  have h₁ : m + 1 ≤ n := le_trans (by gcongr; norm_num) hmn
  have h₂ : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  obtain ⟨_, hC⟩ := exists_quotientDelJetMap_entries_of_closure (σ := σ) 0
  have he := hC (fun _ f ↦ ContDiffAt ℝ m f z) (fun _ _ _ hf _ ↦ hf)
    (fun _ _ ↦ contDiffAt_const) (fun _ ↦ contDiffAt_piLp_apply 2)
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun _ _ _ _ hf hg ↦ hf.sub hg)
    (fun _ _ _ _ hf hg ↦ hf.mul hg) (fun _ _ hf ↦ ContDiffAt.sum fun i _ ↦ hf i) h
    ((hh.of_le (le_trans le_self_add hmn)).inv hz) (fun i ↦ hh.wirtingerDeriv_apply h₁ _)
    (fun i j ↦ (hh.wirtingerDeriv_apply h₂ _).wirtingerDeriv_apply le_rfl _)
  have hw (k : σ ⊕ Sym2 σ) : ‖EuclideanSpace.single k (1 : ℂ)‖ ≤ 1 := by simp
  exact EuclideanSpace.contDiffAt_clm_iff.2 fun k ↦
    ((contDiffAt_piLp 2).2 fun i ↦ (he _ (hw k)).1 i).prodMk
      (EuclideanSpace.contDiffAt_clm_iff.2 fun j ↦
        (contDiffAt_piLp 2).2 fun i ↦ (he _ (hw k)).2 i j)

end JetMap

/-! ### The left inverse of the jet map -/

section LeftInverse

variable {A : ℝ}

/-- **Approximate holomorphy of the left inverse of the jet map.** For `1 ≤ A` there are
`0 < r₀ < 1` and a constant `C`, depending only on `A` and `σ`, such that the following holds
for every `h` and every `0 ≤ ε`. If on the unit ball of `EuclideanSpace ℂ σ` the function `h` is
`C³` with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹`, and the `2`-jet norms of the functions
`y ↦ \bar∂h(y) eⱼ` are at most `ε`, then at every point `z` of `closedBall 0 r₀` the map
`L z = leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj` is a left inverse of
`quotientDelJetMap h z` with norm at most `C`, the map `y ↦ L y` is real differentiable at `z`,
its derivative at `z` has operator norm at most `C` (stated as `‖D(z) v‖ ≤ C ‖v‖` for every `v`),
and its conjugate Wirtinger derivative at `z` has norm at most `C * ε`. -/
theorem exists_norm_conjWirtingerDeriv_leftInverseAlong_quotientDelJetMap_le (hA : 1 ≤ A) :
    ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ ∃ C, ∀ (h : EuclideanSpace ℂ σ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
      (∀ z ∈ ball 0 1, ∀ j,
        jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
      ∀ z ∈ closedBall 0 r₀,
        (quotientDelJetMap h z).leftInverseAlong symmetrizedJetProj ∘L quotientDelJetMap h z =
            .id ℂ _ ∧
          ‖(quotientDelJetMap h z).leftInverseAlong symmetrizedJetProj‖ ≤ C ∧
          DifferentiableAt ℝ
            (fun y ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj) z ∧
          (∀ v, ‖fderiv ℝ (fun y ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj)
            z v‖ ≤ C * ‖v‖) ∧
          ‖conjWirtingerDeriv
            (fun y ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj) z‖ ≤
            C * ε := by
  obtain ⟨r₀, hr₀, hr₁, C₀, hC₀⟩ :=
    exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap (σ := σ) hA
  obtain ⟨C₂, hC₂⟩ := exists_norm_conjWirtingerDeriv_quotientDelJetMap_le (σ := σ) hA
  set K := max C₀ 0 * Fintype.card (σ ⊕ Sym2 σ)
  have hK : 0 ≤ K := by positivity
  refine ⟨r₀, hr₀, hr₁, K + K ^ 2 * max C₂ 0, fun h ε hε hh hb z hz ↦ ?_⟩
  obtain ⟨hinv, hn⟩ := hC₀ h hh z hz
  obtain ⟨hd, hD, hc⟩ := hC₂ h ε hε hh hb z (closedBall_subset_ball hr₁ hz)
  have hL : ‖(quotientDelJetMap h z).leftInverseAlong symmetrizedJetProj‖ ≤ K :=
    (norm_leftInverseAlong_quotientDelJetMap_le h z).trans <|
      mul_le_mul_of_nonneg_right (hn.trans (le_max_left _ _)) (Nat.cast_nonneg _)
  have hL₂ : ‖(quotientDelJetMap h z).leftInverseAlong symmetrizedJetProj‖ ^ 2 ≤ K ^ 2 :=
    by gcongr
  refine ⟨ContinuousLinearMap.leftInverseAlong_comp_self hinv,
    hL.trans (le_add_of_nonneg_right (by positivity)), hd.leftInverseAlong_of_complex hinv,
    fun v ↦ ?_, ?_⟩
  · refine (hd.norm_fderiv_leftInverseAlong_of_complex_apply_le hinv v).trans ?_
    calc _ ≤ K ^ 2 * (max C₂ 0 * ‖v‖) :=
          mul_le_mul hL₂ ((hD v).trans (by gcongr; exact le_max_left _ _)) (by positivity)
            (by positivity)
      _ ≤ (K + K ^ 2 * max C₂ 0) * ‖v‖ := by nlinarith [norm_nonneg v]
  · refine (norm_conjWirtingerDeriv_leftInverseAlong_le hd hinv).trans ?_
    calc _ ≤ K ^ 2 * (max C₂ 0 * ε) :=
          mul_le_mul hL₂ (hc.trans (by gcongr; exact le_max_left _ _)) (by positivity)
            (by positivity)
      _ ≤ (K + K ^ 2 * max C₂ 0) * ε := by nlinarith


/-- **Regularity of the left inverse of the jet map.** Where `h` is `C^(m+2)` and does not
vanish, and `symmetrizedJetProj ∘L quotientDelJetMap h z` is invertible, the map
`y ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj` is `C^m` at `z`. -/
theorem contDiffAt_leftInverseAlong_quotientDelJetMap {h : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} {m n : WithTop ℕ∞} (hh : ContDiffAt ℝ n h z) (hz : h z ≠ 0)
    (hmn : m + 2 ≤ n) (hinv : (symmetrizedJetProj ∘L quotientDelJetMap h z).IsInvertible) :
    ContDiffAt ℝ m (fun y ↦ (quotientDelJetMap h y).leftInverseAlong symmetrizedJetProj) z :=
  (contDiffAt_quotientDelJetMap hh hz hmn).leftInverseAlong_of_complex hinv

end LeftInverse

end SymplecticGeometry

end
