/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.Mul
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# Approximate holomorphy of the building blocks of the jet map

The coefficients of `SymplecticGeometry.quotientDelJetMap h z` are polynomials in the coordinates
of `z` and in three families of scalar functions of `z`: `(h z)⁻¹`, the Wirtinger derivatives
`∂ᵢh z` and the second Wirtinger derivatives `∂ⱼ∂ᵢh z`. This file shows that each of these is
approximately holomorphic on the unit ball of `EuclideanSpace ℂ σ` when `h` is: if `h` is `C³`
with `3`-jet norm at most `A` there (and `‖h‖ ≥ A⁻¹` for the inverse), and the `2`-jets of the
functions `y ↦ \bar∂h(y) eₖ` are at most `ε`, then each function of the three families is real
differentiable on the ball, its value and its derivative are bounded by a constant `C` that
depends only on `A` and `card σ`, and its conjugate Wirtinger derivative is bounded by `C * ε`.
This is a step of the proof that the jet map is approximately holomorphic, in the quantitative
transversality argument of Donaldson [Donaldson1999] and Auroux [Auroux2000, Proposition 2].

The conjugate derivatives are computed through Tau Ceti's
`TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`: `\bar∂` commutes with `∂` on `C²` maps, so on
the coordinate vectors the conjugate derivatives of `∂ᵢh` and `∂ⱼ∂ᵢh` are first and second
Wirtinger derivatives of the functions `y ↦ \bar∂h(y) eₖ`, which their `2`-jets bound. For the
inverse, `TauCeti.conjWirtingerDeriv_inv_apply` gives `\bar∂(h⁻¹) = -\bar∂h / h²`.

## Main results

* `ContinuousLinearMap.opNorm_le_sum_norm_apply_single`: a semilinear map on `EuclideanSpace 𝕜 ι`,
  for an isometric ring homomorphism such as the conjugation of `ℂ`, has operator norm at most
  the sum of the norms of its values on the coordinate vectors. The proof is that of Tau Ceti's
  `ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`, for semilinear maps and the
  standard basis.
* `SymplecticGeometry.norm_conjWirtingerDeriv_inv_le`,
  `SymplecticGeometry.norm_conjWirtingerDeriv_wirtingerDeriv_apply_le`,
  `SymplecticGeometry.norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le`: the bounds
  on the conjugate Wirtinger derivatives of `h⁻¹`, of `y ↦ ∂h(y) u` and of
  `y ↦ ∂(∂h(·) u)(y) v` at a point, by the values and the first and second derivatives there of
  the functions `y ↦ \bar∂h(y) eₖ`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_inv_le`,
  `SymplecticGeometry.exists_norm_conjWirtingerDeriv_wirtingerDeriv_apply_le`,
  `SymplecticGeometry.exists_norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le`: the
  three families on the unit ball, with one constant `C` depending only on `A` and `card σ`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

namespace ContinuousLinearMap

/-- A semilinear map on `EuclideanSpace 𝕜 ι`, for an isometric ring homomorphism `σ₁₂` (such as
the conjugation of `ℂ`), has operator norm at most the sum of the norms of its values on the
coordinate vectors. -/
theorem opNorm_le_sum_norm_apply_single {𝕜 ι G : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {σ₁₂ : 𝕜 →+* 𝕜} [RingHomIsometric σ₁₂]
    (L : EuclideanSpace 𝕜 ι →SL[σ₁₂] G) :
    ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : 𝕜) := by
    simpa using ((EuclideanSpace.basisFun ι 𝕜).toBasis.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map, mul_comm]
  gcongr
  exact PiLp.norm_apply_le v i

end ContinuousLinearMap

namespace SymplecticGeometry

open TauCeti Metric

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section Pointwise

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {z : EuclideanSpace ℂ σ} {ε : ℝ}

/-- **The conjugate Wirtinger derivative of an inverse.** If `h` is real differentiable at `z`
with `A⁻¹ ≤ ‖h z‖` for some `0 < A`, and `‖\bar∂h(z) eₖ‖ ≤ ε` on each coordinate vector `eₖ`,
then `\bar∂(h⁻¹)(z)` has norm at most `card σ * A² * ε`. -/
theorem norm_conjWirtingerDeriv_inv_le {h : EuclideanSpace ℂ σ → ℂ} {A : ℝ}
    (hh : DifferentiableAt ℝ h z) (hA : 0 < A) (hz : A⁻¹ ≤ ‖h z‖)
    (hb : ∀ k, ‖conjWirtingerDeriv h z (EuclideanSpace.single k 1)‖ ≤ ε) :
    ‖conjWirtingerDeriv (fun y ↦ (h y)⁻¹) z‖ ≤ Fintype.card σ * A ^ 2 * ε := by
  have hne : h z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hA).trans_le hz)
  have hinv : ‖(h z)⁻¹‖ ≤ A := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ hA hz
  refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_single _).trans ?_
  calc ∑ k, ‖conjWirtingerDeriv (fun y ↦ (h y)⁻¹) z (EuclideanSpace.single k 1)‖
      ≤ ∑ _k : σ, A ^ 2 * ε := Finset.sum_le_sum fun k _ ↦ by
        rw [conjWirtingerDeriv_inv_apply hh hne, norm_div, norm_neg, norm_pow, div_eq_mul_inv,
          ← inv_pow, ← norm_inv, mul_comm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv 2) (hb k) (norm_nonneg _)
          (by positivity)
    _ = Fintype.card σ * A ^ 2 * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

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
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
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
  · refine (norm_conjWirtingerDeriv_inv_le hd hA₀ hL fun k ↦
      (norm_le_jetNormAt 2 _ z).trans (hb z hz k)).trans ?_
    gcongr
    nlinarith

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
    rw [PiLp.norm_single, norm_one, mul_one, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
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
    rw [PiLp.norm_single, norm_one, mul_one, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
    exact hD 2 le_rfl
  · refine (norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le h3 _ _ fun k ↦
      (norm_iteratedFDeriv_le_jetNormAt le_rfl _ z).trans (hb z hz k)).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, PiLp.norm_single, norm_one, mul_one,
      mul_comm _ ε, mul_comm _ ε]
    gcongr
    exact le_add_of_nonneg_left hA₀

end Ball

end SymplecticGeometry

end
