/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.Wirtinger.Holder
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The derivative of a quotient perturbed by a quadratic polynomial

For complex-valued functions `f` and `h` on `EuclideanSpace ℂ σ`, `quotientDel f h` is the vector
`y ↦ (∂ᵢ (f / h) y)ᵢ` of Wirtinger derivatives of the quotient, and `quotientDelJet f h z` is
the pair formed by its value and its Wirtinger derivative at `z`: a vector and a complex-linear
endomorphism of `EuclideanSpace ℂ σ`. Where `f` and `h` are `C²` at `z` and `h z ≠ 0`, the matrix
of the endomorphism has the entries `∂ⱼ ∂ᵢ (f / h) z`.

Subtracting the holomorphic quadratic polynomial `quadraticPerturbation w` from the numerator
moves this pair affinely in `w`: where `g` and `h` are `C²` and `h z ≠ 0`,
`quotientDelJet (g - quadraticPerturbation w) h z = quotientDelJet g h z - quotientDelJetMap h z w`
for the complex-linear map `quotientDelJetMap h z`, whose coefficients are explicit in `z`, `h z`,
and the first and second Wirtinger derivatives of `h` at `z`. This is the first step of the
quantitative transversality argument for the derivative of a quotient in Donaldson's
construction of Lefschetz pencils [Donaldson1999], [Auroux2000, Proposition 2]: the parameters
`w` for which the pair is small are then controlled through this affine map.

Second Wirtinger derivatives of a `C²` function commute exactly (Tau Ceti's
`TauCeti.wirtingerDeriv_wirtingerDeriv_comm`), so the matrix of the second component is
symmetric, with no correction by conjugate derivatives.

## Main definitions

* `SymplecticGeometry.quotientDel`: the vector `(∂ᵢ (f / h))ᵢ`.
* `SymplecticGeometry.quotientDelJet`: its value and Wirtinger derivative at a point.
* `SymplecticGeometry.quotientDelJetMap`: the complex-linear map `w ↦ M z w`.
* `SymplecticGeometry.symmetrizedJetProj`: the projection `π` that keeps the vector and the
  symmetrised entries indexed by `Sym2 σ` of the endomorphism, so that `π ∘L M z` is an
  endomorphism of `EuclideanSpace ℂ (σ ⊕ Sym2 σ)`.
* `SymplecticGeometry.quotientDelJetMapZeroEquiv`: where `h 0 ≠ 0`, `π ∘L M 0` as a continuous
  linear automorphism.

## Main results

* `SymplecticGeometry.quotientDel_apply_of_differentiableAt`: `∂ᵢ (f / h) = ∂ᵢf / h - f ∂ᵢh / h²`.
* `Filter.EventuallyEq.quotientDel`: `quotientDel` is a local operator; near a point it depends
  only on the quotient `f / h` near that point
  (`SymplecticGeometry.quotientDel_eventuallyEq_of_div_eventuallyEq`).
* `SymplecticGeometry.quotientDel_div_eventuallyEq`: a common factor of `f` and `h` that does not
  vanish near a point does not change `quotientDel f h` there.
* `SymplecticGeometry.quotientDel_comp_smul`: after the dilation `y ↦ c • y` of the variable,
  `quotientDel` is multiplied by `c`.
* `SymplecticGeometry.quotientDelJet_snd_apply_single_apply`: the entry `∂ⱼ ∂ᵢ (f / h)` in terms
  of `f`, `h` and their first and second Wirtinger derivatives.
* `SymplecticGeometry.quotientDel_sub`, `SymplecticGeometry.quotientDelJet_sub`: `quotientDel`
  and `quotientDelJet` are additive in the numerator.
* `SymplecticGeometry.quotientDelJetMap_eq_quotientDelJet`: `M z w` is the pair of
  `quadraticPerturbation w / h`.
* `SymplecticGeometry.quotientDelJet_sub_quadraticPerturbation`: the identity
  `quotientDelJet (g - quadraticPerturbation w) h z = quotientDelJet g h z - M z w`.
* `SymplecticGeometry.quotientDelJet_snd_apply_single_apply_comm`,
  `SymplecticGeometry.quotientDelJetMap_snd_apply_single_apply_comm`: the matrices of the second
  components are symmetric.
* `SymplecticGeometry.isSymm_toEuclideanCLM_symm_quotientDelJet_snd`: the same for
  `quotientDelJet`, as a `Matrix.IsSymm` statement.
* `SymplecticGeometry.exists_quotientDelJetMap_entries_of_closure`: each coordinate and each matrix
  entry of `z ↦ M z w`, for `‖w‖ ≤ 1`, is a sum of products of constants, coordinates of `z`,
  `1 / h z`, `∂ᵢh z` and `∂ⱼ∂ᵢh z`. So any property `P C f` of a constant and a function that is
  monotone in `C`, holds for constants and coordinates, is preserved by sums and products with
  explicit constants, and holds with constant `K` for these three families, holds for the entries
  with a constant depending only on `K` and `σ`. This is the bookkeeping shared by the bounds on
  `M z` below and by its approximate holomorphy in
  `SymplecticGeometry/Analysis/Complex/QuotientDel/ApproxHolomorphic.lean`.
* `SymplecticGeometry.exists_norm_quotientDelJetMap_le`: for `h` that is `C³` on the unit ball
  with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹`, the norm of `M z` is bounded on the ball and
  `‖M z - M 0‖ ≤ C ‖z‖`, with `C` depending only on `A` and `σ`. Each coefficient of `M z` is a
  polynomial in `z`, `1 / h z`, `∂ᵢh z` and `∂ⱼ∂ᵢh z`; these are bounded on the ball, and move by
  at most a constant times `‖z‖` from their values at `0` by the mean value inequality for
  iterated derivatives (`Convex.norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le`) and
  the bounds on the next derivative of `h`; `exists_quotientDelJetMap_entries_of_closure` carries
  these bounds to the coefficients. The operator norm is then bounded through the matrix entries
  (`EuclideanSpace.norm_clm_prod_le`).
* `SymplecticGeometry.symmetrizedJetProj_quotientDelJetMap_zero_apply_inl`,
  `SymplecticGeometry.symmetrizedJetProj_quotientDelJetMap_zero_apply_inr_mk`: `π ∘L M 0` is
  block lower triangular in the linear and quadratic coordinates of `w`, with diagonal `1 / h 0`,
  except `2 / h 0` on the coordinates `s(i, i)`.
* `SymplecticGeometry.norm_symmetrizedJetProj_le`,
  `SymplecticGeometry.norm_quotientDelJetMapZeroEquiv_symm_le_of_jetNormAt_le`: `‖π‖` is at most
  `card (σ ⊕ Sym2 σ)`, and the inverse of `π ∘L M 0` has norm at most
  `3 * card (σ ⊕ Sym2 σ) * A` when `jetNormAt ℝ r h 0 ≤ A` for some `r ≥ 1`.
* `SymplecticGeometry.exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap`,
  `SymplecticGeometry.exists_leftInverseAlong_quotientDelJetMap_comp_self`: under the
  hypotheses of `exists_norm_quotientDelJetMap_le`, there are `0 < r₀ < 1` and `C`, depending
  only on `A` and `σ`, such that on `closedBall 0 r₀` the map `π ∘L M z` is invertible with
  inverse of norm at most `C`, and Tau Ceti's
  `ContinuousLinearMap.leftInverseAlong (M z) π = (π ∘L M z)⁻¹ ∘L π` is a left inverse of
  `M z` whose norm is bounded in the same way (`norm_leftInverseAlong_quotientDelJetMap_le`).
  Since `‖π ∘L M z - π ∘L M 0‖ ≤ ‖π‖ * C' * ‖z‖`, this is a perturbation of the inverse at `0`,
  through Tau Ceti's
  `ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt` and
  `ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt` (the Neumann series).

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

open TauCeti Filter Topology

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The vector of Wirtinger derivatives of a quotient -/

/-- The vector `(∂ᵢ (f / h) y)ᵢ` of the Wirtinger derivatives of the quotient `f / h` at `y`,
along the coordinate vectors of `EuclideanSpace ℂ σ`. -/
noncomputable def quotientDel (f h : EuclideanSpace ℂ σ → ℂ) (y : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ σ :=
  WithLp.toLp 2 fun i ↦ wirtingerDeriv (fun y ↦ f y / h y) y (EuclideanSpace.single i 1)

theorem quotientDel_def (f h : EuclideanSpace ℂ σ → ℂ) :
    quotientDel f h = fun y ↦
      WithLp.toLp 2 fun i ↦ wirtingerDeriv (fun y ↦ f y / h y) y (EuclideanSpace.single i 1) :=
  (rfl)

@[simp]
theorem quotientDel_apply (f h : EuclideanSpace ℂ σ → ℂ) (y : EuclideanSpace ℂ σ) (i : σ) :
    quotientDel f h y i = wirtingerDeriv (fun y ↦ f y / h y) y (EuclideanSpace.single i 1) := by
  simp [quotientDel_def]

/-- `quotientDel f h` near `z` depends only on the quotient `f / h` near `z`. -/
theorem quotientDel_eventuallyEq_of_div_eventuallyEq {f f' h h' : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hq : (fun y ↦ f y / h y) =ᶠ[𝓝 z] fun y ↦ f' y / h' y) :
    quotientDel f h =ᶠ[𝓝 z] quotientDel f' h' := by
  filter_upwards [hq.eventuallyEq_nhds] with y hy
  ext i
  simp only [quotientDel_apply, hy.wirtingerDeriv_eq]

/-- `quotientDel` is a local operator: if `f = f'` and `h = h'` near `z`, then
`quotientDel f h = quotientDel f' h'` near `z`. -/
theorem _root_.Filter.EventuallyEq.quotientDel {f f' h h' : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : f =ᶠ[𝓝 z] f') (hh : h =ᶠ[𝓝 z] h') :
    quotientDel f h =ᶠ[𝓝 z] quotientDel f' h' :=
  quotientDel_eventuallyEq_of_div_eventuallyEq (hf.div hh)

/-- After a complex dilation of the variable, `quotientDel` gets the factor `c`:
`(∂ᵢ (f (c ·) / h (c ·)) y)ᵢ = c (∂ᵢ (f / h) (c y))ᵢ`. -/
theorem quotientDel_comp_smul (f h : EuclideanSpace ℂ σ → ℂ) (c : ℂ) (y : EuclideanSpace ℂ σ) :
    quotientDel (fun y ↦ f (c • y)) (fun y ↦ h (c • y)) y = c • quotientDel f h (c • y) := by
  ext i
  simpa using congr($(wirtingerDeriv_comp_smul (fun y ↦ f y / h y) c y)
    (EuclideanSpace.single i 1))

variable {f g h : EuclideanSpace ℂ σ → ℂ} {y z : EuclideanSpace ℂ σ}

/-- Where `f` and `h` are real differentiable and `h` does not vanish,
`∂ᵢ (f / h) = ∂ᵢf / h - f ∂ᵢh / h²`. -/
theorem quotientDel_apply_of_differentiableAt (hf : DifferentiableAt ℝ f y)
    (hh : DifferentiableAt ℝ h y) (hy : h y ≠ 0) (i : σ) :
    quotientDel f h y i = wirtingerDeriv f y (EuclideanSpace.single i 1) / h y -
      f y * wirtingerDeriv h y (EuclideanSpace.single i 1) / h y ^ 2 := by
  rw [quotientDel_apply, wirtingerDeriv_div_apply hf hh hy]
  field_simp

/-- Dividing the numerator and the denominator by a common factor `G` does not change
`quotientDel` near a point where `G` does not vanish. -/
theorem quotientDel_div_eventuallyEq {G : EuclideanSpace ℂ σ → ℂ} (hG : ∀ᶠ w in 𝓝 z, G w ≠ 0) :
    quotientDel (fun w ↦ f w / G w) (fun w ↦ h w / G w) =ᶠ[𝓝 z] quotientDel f h := by
  refine quotientDel_eventuallyEq_of_div_eventuallyEq ?_
  filter_upwards [hG] with w hw
  exact div_div_div_cancel_right₀ hw _ _

/-- Where `f` and `h` are `C^(m+1)` and `h` does not vanish, `quotientDel f h` is `C^m`. -/
theorem contDiffAt_quotientDel {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f z)
    (hh : ContDiffAt ℝ n h z) (hz : h z ≠ 0) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (quotientDel f h) z := by
  refine (contDiffAt_piLp 2).2 fun i ↦ ?_
  simp only [quotientDel_apply]
  have hq : ContDiffAt ℝ n (fun y ↦ f y / h y) z := by
    simpa only [div_eq_mul_inv] using hf.mul (hh.fun_inv hz)
  exact hq.wirtingerDeriv_apply hmn _

/-! ### The value and the Wirtinger derivative of `quotientDel` -/

/-- The value at `z` of `quotientDel f h` together with its Wirtinger derivative there: a vector
of `EuclideanSpace ℂ σ` and a complex-linear endomorphism of it. Where `f` and `h` are `C²` and
`h z ≠ 0`, the matrix of the endomorphism has the entries `∂ⱼ ∂ᵢ (f / h) z`
(`quotientDelJet_snd_apply_single_apply_eq`). -/
noncomputable def quotientDelJet (f h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ) :=
  (quotientDel f h z, wirtingerDeriv (quotientDel f h) z)

theorem quotientDelJet_def (f h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    quotientDelJet f h z = (quotientDel f h z, wirtingerDeriv (quotientDel f h) z) :=
  (rfl)

@[simp]
theorem quotientDelJet_fst (f h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    (quotientDelJet f h z).1 = quotientDel f h z := by
  rw [quotientDelJet_def]

@[simp]
theorem quotientDelJet_snd (f h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    (quotientDelJet f h z).2 = wirtingerDeriv (quotientDel f h) z := by
  rw [quotientDelJet_def]

/-- Where `f` and `h` are `C²` and `h` does not vanish, the entry `(i, j)` of the matrix of the
second component of `quotientDelJet f h z` is the second Wirtinger derivative
`∂ⱼ ∂ᵢ (f / h) z`. -/
theorem quotientDelJet_snd_apply_single_apply_eq (hf : ContDiffAt ℝ 2 f z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) (i j : σ) :
    (quotientDelJet f h z).2 (EuclideanSpace.single j 1) i =
      wirtingerDeriv (fun y ↦ wirtingerDeriv (fun y ↦ f y / h y) y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1) := by
  rw [quotientDelJet_snd, wirtingerDeriv_euclidean_apply
    ((contDiffAt_quotientDel hf hh hz (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp only [quotientDel_apply]

/-- The matrix of the second component of `quotientDelJet f h z` is symmetric where `f` and `h`
are `C²` and `h` does not vanish: second Wirtinger derivatives of a `C²` function commute. -/
theorem quotientDelJet_snd_apply_single_apply_comm (hf : ContDiffAt ℝ 2 f z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) (i j : σ) :
    (quotientDelJet f h z).2 (EuclideanSpace.single j 1) i =
      (quotientDelJet f h z).2 (EuclideanSpace.single i 1) j := by
  rw [quotientDelJet_snd_apply_single_apply_eq hf hh hz,
    quotientDelJet_snd_apply_single_apply_eq hf hh hz,
    wirtingerDeriv_wirtingerDeriv_comm
      (by simpa only [div_eq_mul_inv] using hf.mul (hh.fun_inv hz))]

/-- Where `f` and `h` are `C²` and `h` does not vanish, the matrix of the second component of
`quotientDelJet f h z` is symmetric. -/
theorem isSymm_toEuclideanCLM_symm_quotientDelJet_snd (hf : ContDiffAt ℝ 2 f z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) :
    ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm (quotientDelJet f h z).2).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simpa only [ContinuousLinearMap.toEuclideanCLM_symm_apply_single] using
      quotientDelJet_snd_apply_single_apply_comm hf hh hz j i

/-- Where `f` and `h` are `C²` and `h` does not vanish, the entry `(i, j)` of the matrix of the
second component of `quotientDelJet f h z` is
`∂ⱼ∂ᵢf / h - (∂ᵢf ∂ⱼh + ∂ⱼf ∂ᵢh) / h² - f ∂ⱼ∂ᵢh / h² + 2 f ∂ᵢh ∂ⱼh / h³`, all at `z`. -/
theorem quotientDelJet_snd_apply_single_apply (hf : ContDiffAt ℝ 2 f z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) (i j : σ) :
    (quotientDelJet f h z).2 (EuclideanSpace.single j 1) i =
      wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) / h z -
        (wirtingerDeriv f z (EuclideanSpace.single i 1) *
            wirtingerDeriv h z (EuclideanSpace.single j 1) +
          wirtingerDeriv f z (EuclideanSpace.single j 1) *
            wirtingerDeriv h z (EuclideanSpace.single i 1)) / h z ^ 2 -
        f z * wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) / h z ^ 2 +
        2 * f z * wirtingerDeriv h z (EuclideanSpace.single i 1) *
          wirtingerDeriv h z (EuclideanSpace.single j 1) / h z ^ 3 := by
  set ei : EuclideanSpace ℂ σ := EuclideanSpace.single i 1
  set ej : EuclideanSpace ℂ σ := EuclideanSpace.single j 1
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  have hh1 : DifferentiableAt ℝ h z := hh.differentiableAt two_ne_zero
  have hfi : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv f y ei) z :=
    (hf.wirtingerDeriv_apply (m := 1) (by norm_num) ei).differentiableAt one_ne_zero
  have hhi : DifferentiableAt ℝ (fun y ↦ wirtingerDeriv h y ei) z :=
    (hh.wirtingerDeriv_apply (m := 1) (by norm_num) ei).differentiableAt one_ne_zero
  -- near `z`, the quotient rule writes `∂ᵢ (f / h)` as a quotient of differentiable functions
  have heq : (fun y ↦ wirtingerDeriv (fun y ↦ f y / h y) y ei) =ᶠ[𝓝 z]
      fun y ↦ (wirtingerDeriv f y ei * h y - f y * wirtingerDeriv h y ei) / (h y * h y) := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp),
      hh.continuousAt.eventually_ne hz] with y hfy hhy hy
    rw [wirtingerDeriv_div_apply (hfy.differentiableAt two_ne_zero)
      (hhy.differentiableAt two_ne_zero) hy, sq]
  rw [quotientDelJet_snd_apply_single_apply_eq hf hh hz, heq.wirtingerDeriv_eq,
    wirtingerDeriv_div_apply
      (f := fun y ↦ wirtingerDeriv f y ei * h y - f y * wirtingerDeriv h y ei)
      (h := fun y ↦ h y * h y) ((hfi.mul hh1).sub (hf1.mul hhi)) (hh1.mul hh1) (mul_ne_zero hz hz)]
  have hs := wirtingerDeriv_sub (hfi.fun_mul hh1) (hf1.fun_mul hhi)
  simp only [Pi.sub_def] at hs
  rw [hs]
  simp only [sub_apply]
  have h₁ := wirtingerDeriv_smul_apply hfi hh1 ej
  have h₂ := wirtingerDeriv_smul_apply hf1 hhi ej
  have h₃ := wirtingerDeriv_smul_apply hh1 hh1 ej
  simp only [smul_eq_mul] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  field_simp
  ring

/-- `quotientDel` is additive in the numerator, at a point where both numerators and the
denominator are real differentiable and the denominator does not vanish. -/
theorem quotientDel_sub {f₁ f₂ : EuclideanSpace ℂ σ → ℂ} (hf₁ : DifferentiableAt ℝ f₁ y)
    (hf₂ : DifferentiableAt ℝ f₂ y) (hh : DifferentiableAt ℝ h y) (hy : h y ≠ 0) :
    quotientDel (fun y ↦ f₁ y - f₂ y) h y = quotientDel f₁ h y - quotientDel f₂ h y := by
  rw [← Pi.sub_def]
  ext i
  rw [PiLp.sub_apply, quotientDel_apply_of_differentiableAt (hf₁.sub hf₂) hh hy,
    quotientDel_apply_of_differentiableAt hf₁ hh hy,
    quotientDel_apply_of_differentiableAt hf₂ hh hy, wirtingerDeriv_sub hf₁ hf₂]
  simp only [Pi.sub_apply, sub_apply]
  ring

/-- `quotientDelJet` is additive in the numerator, at a point where both numerators and the
denominator are `C²` and the denominator does not vanish. -/
theorem quotientDelJet_sub {f₁ f₂ : EuclideanSpace ℂ σ → ℂ} (hf₁ : ContDiffAt ℝ 2 f₁ z)
    (hf₂ : ContDiffAt ℝ 2 f₂ z) (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) :
    quotientDelJet (fun y ↦ f₁ y - f₂ y) h z = quotientDelJet f₁ h z - quotientDelJet f₂ h z := by
  have heq : quotientDel (fun y ↦ f₁ y - f₂ y) h =ᶠ[𝓝 z]
      quotientDel f₁ h - quotientDel f₂ h := by
    filter_upwards [hf₁.eventually (by simp), hf₂.eventually (by simp),
      hh.eventually (by simp), hh.continuousAt.eventually_ne hz] with y h₁ h₂ hhy hy
    exact quotientDel_sub (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero)
      (hhy.differentiableAt two_ne_zero) hy
  have hd (f : EuclideanSpace ℂ σ → ℂ) (hf : ContDiffAt ℝ 2 f z) :
      DifferentiableAt ℝ (quotientDel f h) z :=
    (contDiffAt_quotientDel hf hh hz (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [quotientDelJet_def, quotientDelJet_def, quotientDelJet_def, heq.eq_of_nhds,
    heq.wirtingerDeriv_eq, Prod.mk_sub_mk,
    wirtingerDeriv_sub (hd f₁ hf₁) (hd f₂ hf₂)]
  rw [Pi.sub_apply]

/-! ### The jet map -/

/-- The complex-linear map `M z` of the parameters `w` of `quadraticPerturbation` into the pairs
of a vector and an endomorphism of `EuclideanSpace ℂ σ`. With `P = quadraticPerturbation w z`,
`pᵢ = w (.inl i) + ∑ⱼ Aᵢⱼ zⱼ` the coordinates of its Wirtinger derivative, `A` its holomorphic
Hessian, and `dᵢ = ∂ᵢh z`, `Hᵢⱼ = ∂ⱼ ∂ᵢh z`, the vector has the coordinates
`pᵢ / h z - P dᵢ / h z ²` and the endomorphism has the matrix with entries
`Aᵢⱼ / h z - (pᵢ dⱼ + pⱼ dᵢ) / h z ² - P Hᵢⱼ / h z ² + 2 P dᵢ dⱼ / h z ³`.
Where `h` is `C²` and `h z ≠ 0`, it is `quotientDelJet (quadraticPerturbation w) h z`
(`quotientDelJetMap_eq_quotientDelJet`). -/
noncomputable def quotientDelJetMap (h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ) :
    EuclideanSpace ℂ (σ ⊕ Sym2 σ) →L[ℂ]
      EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ) :=
  let p : EuclideanSpace ℂ (σ ⊕ Sym2 σ) → σ → ℂ :=
    fun w i ↦ w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j
  let d : σ → ℂ := fun i ↦ wirtingerDeriv h z (EuclideanSpace.single i 1)
  let H : σ → σ → ℂ := fun i j ↦
    wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1)
  let mat : EuclideanSpace ℂ (σ ⊕ Sym2 σ) → Matrix σ σ ℂ := fun w ↦ Matrix.of fun i j ↦
    quadraticPerturbationMatrix w i j / h z - (p w i * d j + p w j * d i) / h z ^ 2 -
      quadraticPerturbation w z * H i j / h z ^ 2 +
      2 * quadraticPerturbation w z * d i * d j / h z ^ 3
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (WithLp.toLp 2 fun i ↦
          p w i / h z - quadraticPerturbation w z * d i / h z ^ 2,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (mat w))
      map_add' := fun w w' ↦ by
        have hm : mat (w + w') = mat w + mat w' := by
          ext i j
          simp only [mat, p, Matrix.of_apply, Matrix.add_apply, quadraticPerturbationMatrix_add,
            quadraticPerturbation_add, PiLp.add_apply, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]
          ring
        refine Prod.ext ?_ ?_
        · ext i
          simp only [p, Prod.fst_add, PiLp.add_apply,
            quadraticPerturbationMatrix_add, quadraticPerturbation_add, Pi.add_apply,
            Matrix.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        · simp only [Prod.snd_add, hm, map_add]
      map_smul' := fun c w ↦ by
        have hm : mat (c • w) = c • mat w := by
          ext i j
          simp only [mat, p, Matrix.of_apply, Matrix.smul_apply, quadraticPerturbationMatrix_smul,
            quadraticPerturbation_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum]
          ring
        refine Prod.ext ?_ ?_
        · ext i
          simp only [p, Prod.smul_fst, PiLp.smul_apply,
            quadraticPerturbationMatrix_smul, quadraticPerturbation_smul, Pi.smul_apply,
            Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          ring
        · simp only [Prod.smul_snd, hm, map_smul, RingHom.id_apply] }

/-- The coordinates of the first component of `quotientDelJetMap h z w`. -/
theorem quotientDelJetMap_apply_fst_apply (h : EuclideanSpace ℂ σ → ℂ) (z : EuclideanSpace ℂ σ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i : σ) :
    (quotientDelJetMap h z w).1 i =
      (w (.inl i) + ∑ j, quadraticPerturbationMatrix w i j * z j) / h z -
        quadraticPerturbation w z * wirtingerDeriv h z (EuclideanSpace.single i 1) / h z ^ 2 := by
  simp [quotientDelJetMap]

/-- The entry `(i, j)` of the matrix of the second component of `quotientDelJetMap h z w`. -/
theorem quotientDelJetMap_apply_snd_apply_single_apply (h : EuclideanSpace ℂ σ → ℂ)
    (z : EuclideanSpace ℂ σ) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    (quotientDelJetMap h z w).2 (EuclideanSpace.single j 1) i =
      quadraticPerturbationMatrix w i j / h z -
        ((w (.inl i) + ∑ k, quadraticPerturbationMatrix w i k * z k) *
            wirtingerDeriv h z (EuclideanSpace.single j 1) +
          (w (.inl j) + ∑ k, quadraticPerturbationMatrix w j k * z k) *
            wirtingerDeriv h z (EuclideanSpace.single i 1)) / h z ^ 2 -
        quadraticPerturbation w z *
          wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single j 1) / h z ^ 2 +
        2 * quadraticPerturbation w z * wirtingerDeriv h z (EuclideanSpace.single i 1) *
          wirtingerDeriv h z (EuclideanSpace.single j 1) / h z ^ 3 := by
  simp [quotientDelJetMap, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Where `h` is `C²` and does not vanish, `quotientDelJetMap h z w` is the value and the
Wirtinger derivative at `z` of `quotientDel (quadraticPerturbation w) h`. -/
theorem quotientDelJetMap_eq_quotientDelJet (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quotientDelJetMap h z w = quotientDelJet (quadraticPerturbation w) h z := by
  have hP : ContDiffAt ℝ 2 (quadraticPerturbation w) z :=
    ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt
  refine Prod.ext ?_ ?_
  · ext i
    rw [quotientDelJetMap_apply_fst_apply, quotientDelJet_fst,
      quotientDel_apply_of_differentiableAt (hP.differentiableAt two_ne_zero)
        (hh.differentiableAt two_ne_zero) hz, wirtingerDeriv_quadraticPerturbation_apply_single]
  · refine EuclideanSpace.ext_continuousLinearMap_single fun j ↦ ?_
    ext i
    rw [quotientDelJetMap_apply_snd_apply_single_apply,
      quotientDelJet_snd_apply_single_apply hP hh hz,
      wirtingerDeriv_wirtingerDeriv_quadraticPerturbation_apply_single,
      wirtingerDeriv_quadraticPerturbation_apply_single,
      wirtingerDeriv_quadraticPerturbation_apply_single]

/-- **The jet of the derivative of a perturbed quotient is affine in the perturbation.** Where
`g` and `h` are `C²` and `h z ≠ 0`, subtracting `quadraticPerturbation w` from the numerator
moves the value and the Wirtinger derivative at `z` of `quotientDel g h` by
`-quotientDelJetMap h z w`. -/
theorem quotientDelJet_sub_quadraticPerturbation (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quotientDelJet (fun y ↦ g y - quadraticPerturbation w y) h z =
      quotientDelJet g h z - quotientDelJetMap h z w := by
  rw [quotientDelJet_sub hg ((contDiff_quadraticPerturbation w).restrict_scalars ℝ).contDiffAt
    hh hz, quotientDelJetMap_eq_quotientDelJet hh hz]

/-- The matrix of the second component of `quotientDelJetMap h z w` is symmetric where `h` is
`C²`. -/
theorem quotientDelJetMap_snd_apply_single_apply_comm (hh : ContDiffAt ℝ 2 h z)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    (quotientDelJetMap h z w).2 (EuclideanSpace.single j 1) i =
      (quotientDelJetMap h z w).2 (EuclideanSpace.single i 1) j := by
  rw [quotientDelJetMap_apply_snd_apply_single_apply,
    quotientDelJetMap_apply_snd_apply_single_apply,
    wirtingerDeriv_wirtingerDeriv_comm hh, (isSymm_quadraticPerturbationMatrix w).apply i j]
  ring

/-! ### Bounds on the jet map on the unit ball -/

section Bounds

open Metric

variable {A : ℝ}

section Pinned

omit [DecidableEq σ]

/-- `f` is bounded by `C` on the unit ball and moves by at most `C ‖z‖` from `f 0` there: the
bookkeeping of the proof of `exists_norm_quotientDelJetMap_le`, closed under sums and products. -/
private def IsPinned (C : ℝ) (f : EuclideanSpace ℂ σ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : EuclideanSpace ℂ σ) 1, ‖f z‖ ≤ C ∧ ‖f z - f 0‖ ≤ C * ‖z‖

namespace IsPinned

variable {a b : ℝ} {f₁ f₂ : EuclideanSpace ℂ σ → ℂ}

private theorem nonneg (hf : IsPinned a f₁) : 0 ≤ a :=
  (norm_nonneg _).trans (hf 0 (mem_ball_self one_pos)).1

private theorem mono (hf : IsPinned a f₁) (hab : a ≤ b) : IsPinned b f₁ := fun z hz ↦
  ⟨(hf z hz).1.trans hab, (hf z hz).2.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

private theorem const {c : ℂ} (hc : ‖c‖ ≤ 2) : IsPinned (σ := σ) 2 fun _ ↦ c :=
  fun z _ ↦ ⟨hc, by simp only [sub_self, norm_zero]; positivity⟩

private theorem coord (j : σ) : IsPinned 1 fun z : EuclideanSpace ℂ σ ↦ z j := fun z hz ↦
  ⟨(PiLp.norm_apply_le z j).trans (mem_ball_zero_iff.1 hz).le, by
    simpa using PiLp.norm_apply_le z j⟩

private theorem add (hf : IsPinned a f₁) (hg : IsPinned b f₂) :
    IsPinned (a + b) fun z ↦ f₁ z + f₂ z := fun z hz ↦
  ⟨(norm_add_le _ _).trans (add_le_add (hf z hz).1 (hg z hz).1), by
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf z hz).2 (hg z hz).2)⟩

private theorem sub (hf : IsPinned a f₁) (hg : IsPinned b f₂) :
    IsPinned (a + b) fun z ↦ f₁ z - f₂ z := fun z hz ↦
  ⟨(norm_sub_le _ _).trans (add_le_add (hf z hz).1 (hg z hz).1), by
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf z hz).2 (hg z hz).2)⟩

private theorem mul (hf : IsPinned a f₁) (hg : IsPinned b f₂) :
    IsPinned (2 * a * b) fun z ↦ f₁ z * f₂ z := by
  intro z hz
  have ha := hf.nonneg
  have hb := hg.nonneg
  obtain ⟨hf₁, hf₂⟩ := hf z hz
  obtain ⟨hg₁, hg₂⟩ := hg z hz
  have hg₀ := (hg 0 (mem_ball_self one_pos)).1
  have h₁ : ‖f₁ z‖ * ‖f₂ z - f₂ 0‖ ≤ a * (b * ‖z‖) :=
    mul_le_mul hf₁ hg₂ (norm_nonneg _) ha
  have h₂ : ‖f₁ z - f₁ 0‖ * ‖f₂ 0‖ ≤ a * ‖z‖ * b :=
    mul_le_mul hf₂ hg₀ (norm_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [norm_mul]
    nlinarith [mul_le_mul hf₁ hg₁ (norm_nonneg _) ha]
  · rw [show f₁ z * f₂ z - f₁ 0 * f₂ 0 = f₁ z * (f₂ z - f₂ 0) + (f₁ z - f₁ 0) * f₂ 0 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith

private theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} {f : ι → EuclideanSpace ℂ σ → ℂ}
    (h : ∀ i ∈ s, IsPinned (a i) (f i)) : IsPinned (∑ i ∈ s, a i) fun z ↦ ∑ i ∈ s, f i z :=
  fun z hz ↦
    ⟨norm_sum_le_of_le _ fun i hi ↦ (h i hi z hz).1, by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun i hi ↦ (h i hi z hz).2⟩

end IsPinned

/-- The hypotheses of the bounds on the jet map: on the unit ball, `h` is `C³`, its `3`-jet norm
is at most `A`, and `‖h‖ ≥ A⁻¹`. -/
private abbrev JetBounded (A : ℝ) (h : EuclideanSpace ℂ σ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : EuclideanSpace ℂ σ) 1,
    ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖

/-- On the unit ball, `‖D^k h z - D^k h 0‖ ≤ A ‖z‖` for `k < 3`. -/
private theorem norm_iteratedFDeriv_sub_le (hh : JetBounded A h) {k : ℕ} (hk : k < 3)
    {z : EuclideanSpace ℂ σ} (hz : z ∈ ball (0 : EuclideanSpace ℂ σ) 1) :
    ‖iteratedFDeriv ℝ k h z - iteratedFDeriv ℝ k h 0‖ ≤ A * ‖z‖ := by
  simpa using Convex.norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le (convex_ball _ _)
    (fun y hy ↦ (hh y hy).1.of_le (by exact_mod_cast hk))
    (fun y hy ↦ (norm_iteratedFDeriv_le_jetNormAt hk h y).trans (hh y hy).2.1)
    (mem_ball_self one_pos) hz

private theorem isPinned_inv (hA : 1 ≤ A) (hh : JetBounded A h) :
    IsPinned (A ^ 3) fun z ↦ (h z)⁻¹ := by
  have hA₀ : 0 < A := one_pos.trans_le hA
  have h₀ := mem_ball_self (x := (0 : EuclideanSpace ℂ σ)) one_pos
  have hinv (y) (hy : y ∈ ball (0 : EuclideanSpace ℂ σ) 1) : ‖(h y)⁻¹‖ ≤ A := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ hA₀ (hh y hy).2.2
  have hne (y) (hy : y ∈ ball (0 : EuclideanSpace ℂ σ) 1) : h y ≠ 0 := by
    rw [← norm_pos_iff]
    exact (inv_pos.2 hA₀).trans_le (hh y hy).2.2
  intro z hz
  have hmv : ‖h z - h 0‖ ≤ A * ‖z‖ := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map] using norm_iteratedFDeriv_sub_le hh (k := 0) (by norm_num) hz
  refine ⟨(hinv z hz).trans (le_self_pow₀ hA (by norm_num)), ?_⟩
  rw [show (h z)⁻¹ - (h 0)⁻¹ = -(h z - h 0) * ((h z)⁻¹ * (h 0)⁻¹) by
    field_simp [hne z hz, hne 0 h₀]; ring, norm_mul, norm_neg, norm_mul]
  calc ‖h z - h 0‖ * (‖(h z)⁻¹‖ * ‖(h 0)⁻¹‖) ≤ A * ‖z‖ * (A * A) :=
        mul_le_mul hmv (mul_le_mul (hinv z hz) (hinv 0 h₀) (norm_nonneg _) hA₀.le)
          (by positivity) (by positivity)
    _ = A ^ 3 * ‖z‖ := by ring

end Pinned

private theorem isPinned_wirtingerDeriv (hh : JetBounded A h) (i : σ) :
    IsPinned A fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1) := fun z hz ↦ by
  refine ⟨?_, ?_⟩
  · exact (norm_wirtingerDeriv_apply_single_le h z i).trans
      ((norm_fderiv_le_jetNormAt (by norm_num) h z).trans (hh z hz).2.1)
  · refine (norm_wirtingerDeriv_apply_sub_le z 0 _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    simpa only [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using
      norm_iteratedFDeriv_sub_le hh (k := 1) (by norm_num) hz

private theorem isPinned_wirtingerDeriv_wirtingerDeriv (hh : JetBounded A h) (i j : σ) :
    IsPinned A fun z ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1) := fun z hz ↦ by
  have h₀ := mem_ball_self (x := (0 : EuclideanSpace ℂ σ)) one_pos
  have h2 (y) (hy : y ∈ ball (0 : EuclideanSpace ℂ σ) 1) : ContDiffAt ℝ 2 h y :=
    (hh y hy).1.of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · exact ((h2 z hz).norm_wirtingerDeriv_wirtingerDeriv_apply_single_le i j).trans
      ((norm_iteratedFDeriv_le_jetNormAt (by norm_num) h z).trans (hh z hz).2.1)
  · refine (norm_wirtingerDeriv_apply_sub_le z 0 _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    refine (norm_fderiv_wirtingerDeriv_apply_sub_le (h2 z hz) (h2 0 h₀) _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_iteratedFDeriv_sub_le hh (k := 2) (by norm_num) hz

omit [DecidableEq σ] in
/-- The linear coefficients of `w` and the entries of `quadraticPerturbationMatrix w` have norm at
most `2` for `‖w‖ ≤ 1`. -/
private theorem norm_apply_le_two {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} (hw : ‖w‖ ≤ 1)
    (k : σ ⊕ Sym2 σ) : ‖w k‖ ≤ 2 :=
  (PiLp.norm_apply_le w k).trans (hw.trans one_le_two)

private theorem norm_quadraticPerturbationMatrix_apply_le_two
    {w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)} (hw : ‖w‖ ≤ 1) (i j : σ) :
    ‖quadraticPerturbationMatrix w i j‖ ≤ 2 :=
  (norm_quadraticPerturbationMatrix_apply_le w i j).trans (by linarith)

private theorem exists_quotientDelJetMap_fst_of_closure (K : ℝ) :
    ∃ C, ∀ P : ℝ → (EuclideanSpace ℂ σ → ℂ) → Prop,
      (∀ c : ℂ, ‖c‖ ≤ 2 → P 2 fun _ ↦ c) →
      (∀ j, P 1 fun z ↦ z j) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z + g z) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z - g z) →
      (∀ a b f g, P a f → P b g → P (2 * a * b) fun z ↦ f z * g z) →
      (∀ (a : σ → ℝ) (f : σ → EuclideanSpace ℂ σ → ℂ), (∀ i, P (a i) (f i)) →
        P (∑ i, a i) fun z ↦ ∑ i, f i z) →
      ∀ h : EuclideanSpace ℂ σ → ℂ, P K (fun z ↦ (h z)⁻¹) →
        (∀ i, P K fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1)) →
        ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
          ∀ i, P C fun z ↦ (quotientDelJetMap h z w).1 i := by
  apply Exists.intro
  · intro P hc hz hadd hsub hmul hsum h hk hd w hw i
    simp only [quotientDelJetMap_apply_fst_apply,
      quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix, div_eq_mul_inv, sq, mul_inv]
    repeat' first
      | exact hk | exact hd _ | exact hz _
      | apply hadd | apply hsub | apply hmul | (apply hsum; intro _) | apply hc
    all_goals first
      | exact norm_apply_le_two hw _ | exact norm_quadraticPerturbationMatrix_apply_le_two hw _ _
      | norm_num

private theorem exists_quotientDelJetMap_snd_of_closure (K : ℝ) :
    ∃ C, ∀ P : ℝ → (EuclideanSpace ℂ σ → ℂ) → Prop,
      (∀ c : ℂ, ‖c‖ ≤ 2 → P 2 fun _ ↦ c) →
      (∀ j, P 1 fun z ↦ z j) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z + g z) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z - g z) →
      (∀ a b f g, P a f → P b g → P (2 * a * b) fun z ↦ f z * g z) →
      (∀ (a : σ → ℝ) (f : σ → EuclideanSpace ℂ σ → ℂ), (∀ i, P (a i) (f i)) →
        P (∑ i, a i) fun z ↦ ∑ i, f i z) →
      ∀ h : EuclideanSpace ℂ σ → ℂ, P K (fun z ↦ (h z)⁻¹) →
        (∀ i, P K fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1)) →
        (∀ i j, P K fun z ↦ wirtingerDeriv
          (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single j 1)) →
        ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
          ∀ i j, P C fun z ↦ (quotientDelJetMap h z w).2 (EuclideanSpace.single j 1) i := by
  apply Exists.intro
  · intro P hc hz hadd hsub hmul hsum h hk hd hH w hw i j
    simp only [quotientDelJetMap_apply_snd_apply_single_apply,
      quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix, div_eq_mul_inv, sq,
      pow_three, mul_inv]
    repeat' first
      | exact hk | exact hd _ | exact hH _ _ | exact hz _
      | apply hadd | apply hsub | apply hmul | (apply hsum; intro _) | apply hc
    all_goals first
      | exact norm_apply_le_two hw _ | exact norm_quadraticPerturbationMatrix_apply_le_two hw _ _
      | norm_num

/-- **The entries of the jet map from its building blocks.** For every `K` there is a constant
`C`, depending only on `K` and `σ`, with the following property. Let `P C f` be a property of a
constant `C` and a function `f : EuclideanSpace ℂ σ → ℂ` that is monotone in `C`, holds with
`C = 2` for the constants of norm at most `2` and with `C = 1` for the coordinate functions, and
passes from `f` and `g` with constants `a` and `b` to `f + g` and `f - g` with `a + b`, to
`f * g` with `2 * a * b`, and to sums over `σ` with the sum of the constants. If `P K` holds for
`z ↦ (h z)⁻¹`, for the Wirtinger derivatives `z ↦ ∂ᵢh z` and for the second Wirtinger
derivatives `z ↦ ∂ⱼ∂ᵢh z`, then `P C` holds for every coordinate and every matrix entry of
`z ↦ quotientDelJetMap h z w`, for every `w` with `‖w‖ ≤ 1`. -/
theorem exists_quotientDelJetMap_entries_of_closure (K : ℝ) :
    ∃ C, ∀ P : ℝ → (EuclideanSpace ℂ σ → ℂ) → Prop,
      (∀ a b f, P a f → a ≤ b → P b f) →
      (∀ c : ℂ, ‖c‖ ≤ 2 → P 2 fun _ ↦ c) →
      (∀ j, P 1 fun z ↦ z j) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z + g z) →
      (∀ a b f g, P a f → P b g → P (a + b) fun z ↦ f z - g z) →
      (∀ a b f g, P a f → P b g → P (2 * a * b) fun z ↦ f z * g z) →
      (∀ (a : σ → ℝ) (f : σ → EuclideanSpace ℂ σ → ℂ), (∀ i, P (a i) (f i)) →
        P (∑ i, a i) fun z ↦ ∑ i, f i z) →
      ∀ h : EuclideanSpace ℂ σ → ℂ, P K (fun z ↦ (h z)⁻¹) →
        (∀ i, P K fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1)) →
        (∀ i j, P K fun z ↦ wirtingerDeriv
          (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single j 1)) →
        ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
          (∀ i, P C fun z ↦ (quotientDelJetMap h z w).1 i) ∧
            ∀ i j, P C fun z ↦ (quotientDelJetMap h z w).2 (EuclideanSpace.single j 1) i := by
  obtain ⟨C₁, hC₁⟩ := exists_quotientDelJetMap_fst_of_closure (σ := σ) K
  obtain ⟨C₂, hC₂⟩ := exists_quotientDelJetMap_snd_of_closure (σ := σ) K
  exact ⟨max C₁ C₂, fun P hm hc hz hadd hsub hmul hsum h hk hd hH w hw ↦
    ⟨fun i ↦ hm _ _ _ (hC₁ P hc hz hadd hsub hmul hsum h hk hd w hw i) (le_max_left _ _),
      fun i j ↦ hm _ _ _ (hC₂ P hc hz hadd hsub hmul hsum h hk hd hH w hw i j)
        (le_max_right _ _)⟩⟩

/-- **Bounds on the jet map.** For `1 ≤ A` there is a constant `C`, depending only on `A` and the
index type `σ`, such that for every `h` that is `C³` on the unit ball of `EuclideanSpace ℂ σ`
with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹` there, the map `quotientDelJetMap h z` has norm at
most `C` on the unit ball and moves from `quotientDelJetMap h 0` by at most `C ‖z‖`. -/
theorem exists_norm_quotientDelJetMap_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        ∀ z ∈ ball 0 1, ‖quotientDelJetMap h z‖ ≤ C ∧
          ‖quotientDelJetMap h z - quotientDelJetMap h 0‖ ≤ C * ‖z‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_quotientDelJetMap_entries_of_closure (σ := σ) (A ^ 3)
  set C := max C₀ 0
  refine ⟨(Fintype.card σ + Fintype.card σ * Fintype.card σ) * C, fun h hh z hz ↦ ?_⟩
  have hA₃ : A ≤ A ^ 3 := le_self_pow₀ hA (by norm_num)
  have he := hC₀ IsPinned (fun _ _ _ hf hab ↦ hf.mono hab) (fun _ hc ↦ IsPinned.const hc)
    IsPinned.coord (fun _ _ _ _ ↦ IsPinned.add) (fun _ _ _ _ ↦ IsPinned.sub)
    (fun _ _ _ _ ↦ IsPinned.mul) (fun _ _ hf ↦ IsPinned.sum Finset.univ fun i _ ↦ hf i) h
    (isPinned_inv hA hh) (fun i ↦ (isPinned_wirtingerDeriv hh i).mono hA₃)
    fun i j ↦ (isPinned_wirtingerDeriv_wirtingerDeriv hh i j).mono hA₃
  have hp₁ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (hw : ‖w‖ = 1) (i : σ) :=
    ((he w hw.le).1 i).mono (le_max_left C₀ 0) z hz
  have hp₂ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (hw : ‖w‖ = 1) (i j : σ) :=
    ((he w hw.le).2 i j).mono (le_max_left C₀ 0) z hz
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨EuclideanSpace.norm_clm_prod_le hC (fun w hw i ↦ (hp₁ w hw i).1)
    fun w hw i j ↦ (hp₂ w hw i j).1, ?_⟩
  rw [mul_assoc]
  refine EuclideanSpace.norm_clm_prod_le (by positivity) (fun w hw i ↦ ?_) fun w hw i j ↦ ?_
  · simpa using (hp₁ w hw i).2
  · simpa using (hp₂ w hw i j).2

end Bounds

/-! ### The symmetrised projection and the jet map at the origin -/

section Projection

/-- The symmetrised projection of the pairs of a vector and an endomorphism of
`EuclideanSpace ℂ σ` onto `EuclideanSpace ℂ (σ ⊕ Sym2 σ)`: it keeps the coordinates `v i` of the
vector `v`, and sends the endomorphism `T` to its symmetrised entries `(T eⱼ i + T eᵢ j) / 2`,
indexed by `s(i, j)`, where `eⱼ` is the `j`-th coordinate vector. -/
noncomputable def symmetrizedJetProj :
    EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ) →L[ℂ]
      EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 <| Sum.elim (fun i ↦ x.1 i)
        (Sym2.lift ⟨fun i j ↦ (x.2 (EuclideanSpace.single j 1) i +
          x.2 (EuclideanSpace.single i 1) j) / 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩)
      map_add' := fun x y ↦ by
        ext (i | e)
        · simp
        · induction e using Sym2.ind with
          | h i j => simp only [Prod.snd_add, add_apply, PiLp.add_apply,
              Sum.elim_inr, Sym2.lift_mk]; ring
      map_smul' := fun c x ↦ by
        ext (i | e)
        · simp
        · induction e using Sym2.ind with
          | h i j => simp only [Prod.smul_snd, smul_apply, PiLp.smul_apply,
              smul_eq_mul, Sum.elim_inr, Sym2.lift_mk, RingHom.id_apply]; ring }

/-- The linear coordinates of `symmetrizedJetProj x` are those of the vector `x.1`. -/
@[simp]
theorem symmetrizedJetProj_apply_inl
    (x : EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)) (i : σ) :
    symmetrizedJetProj x (.inl i) = x.1 i := by
  simp [symmetrizedJetProj]

/-- The coordinate `s(i, j)` of `symmetrizedJetProj x` is the mean of the entries `(i, j)` and
`(j, i)` of the matrix of the endomorphism `x.2`. -/
@[simp]
theorem symmetrizedJetProj_apply_inr_mk
    (x : EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)) (i j : σ) :
    symmetrizedJetProj x (.inr s(i, j)) =
      (x.2 (EuclideanSpace.single j 1) i + x.2 (EuclideanSpace.single i 1) j) / 2 := by
  simp [symmetrizedJetProj]

/-- The symmetrised projection has norm at most `card (σ ⊕ Sym2 σ)`. -/
theorem norm_symmetrizedJetProj_le :
    ‖(symmetrizedJetProj : EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)
      →L[ℂ] EuclideanSpace ℂ (σ ⊕ Sym2 σ))‖ ≤ Fintype.card (σ ⊕ Sym2 σ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
  have hT (i j : σ) : ‖x.2 (EuclideanSpace.single j 1) i‖ ≤ ‖x‖ :=
    (PiLp.norm_apply_le _ i).trans <| (x.2.le_opNorm _).trans <| by simpa using norm_snd_le x
  refine PiLp.norm_le_card_mul_of_norm_apply_le fun k ↦ ?_
  rcases k with i | e
  · rw [symmetrizedJetProj_apply_inl]
    exact (PiLp.norm_apply_le x.1 i).trans (norm_fst_le x)
  · induction e using Sym2.ind with
    | h i j =>
      rw [symmetrizedJetProj_apply_inr_mk, norm_div, Complex.norm_two]
      linarith [norm_add_le (x.2 (EuclideanSpace.single j 1) i)
        (x.2 (EuclideanSpace.single i 1) j), hT i j, hT j i]

/-- The linear coordinates of `symmetrizedJetProj (quotientDelJetMap h 0 w)`: `w (.inl i) / h 0`.
-/
theorem symmetrizedJetProj_quotientDelJetMap_zero_apply_inl (h : EuclideanSpace ℂ σ → ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i : σ) :
    symmetrizedJetProj (quotientDelJetMap h 0 w) (.inl i) = w (.inl i) / h 0 := by
  simp [quotientDelJetMap_apply_fst_apply]

/-- The quadratic coordinates of `symmetrizedJetProj (quotientDelJetMap h 0 w)`: the coordinate
`s(i, j)` is `c * w (.inr s(i, j)) / h 0 - (w (.inl i) ∂ⱼh 0 + w (.inl j) ∂ᵢh 0) / h 0 ^ 2`, with
`c = 2` if `i = j` and `c = 1` otherwise. So `symmetrizedJetProj ∘L quotientDelJetMap h 0` is
block lower triangular, with diagonal `1 / h 0` on the linear coordinates and on the coordinates
`s(i, j)` with `i ≠ j`, and `2 / h 0` on the coordinates `s(i, i)`. -/
theorem symmetrizedJetProj_quotientDelJetMap_zero_apply_inr_mk (h : EuclideanSpace ℂ σ → ℂ)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    symmetrizedJetProj (quotientDelJetMap h 0 w) (.inr s(i, j)) =
      (if i = j then 2 else 1) * w (.inr s(i, j)) / h 0 -
        (w (.inl i) * wirtingerDeriv h 0 (EuclideanSpace.single j 1) +
          w (.inl j) * wirtingerDeriv h 0 (EuclideanSpace.single i 1)) / h 0 ^ 2 := by
  rw [symmetrizedJetProj_apply_inr_mk, quotientDelJetMap_apply_snd_apply_single_apply,
    quotientDelJetMap_apply_snd_apply_single_apply]
  simp only [quadraticPerturbationMatrix_apply, eq_comm (a := j), Sym2.eq_swap (a := j),
    quadraticPerturbation_apply_zero, PiLp.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_div, sub_zero]
  ring

/-- The inverse of `symmetrizedJetProj ∘L quotientDelJetMap h 0`, for `c = h 0` and
`d j = ∂ⱼh 0`. -/
private noncomputable def jetMapZeroInv (c : ℂ) (d : σ → ℂ) :
    EuclideanSpace ℂ (σ ⊕ Sym2 σ) →L[ℂ] EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 <| Sum.elim (fun i ↦ c * u (.inl i))
        (Sym2.lift ⟨fun i j ↦ (c * u (.inr s(i, j)) + u (.inl i) * d j + u (.inl j) * d i) /
          (if i = j then 2 else 1), fun i j ↦ by
            dsimp only; simp only [eq_comm (a := j), Sym2.eq_swap (a := j)]; ring⟩)
      map_add' := fun u v ↦ by
        ext (i | e)
        · simp [mul_add]
        · induction e using Sym2.ind with
          | h i j => simp only [PiLp.add_apply, Sum.elim_inr, Sym2.lift_mk]; ring
      map_smul' := fun a u ↦ by
        ext (i | e)
        · simp [mul_left_comm]
        · induction e using Sym2.ind with
          | h i j => simp only [PiLp.smul_apply, smul_eq_mul, Sum.elim_inr, Sym2.lift_mk,
              RingHom.id_apply]; ring }

private theorem jetMapZeroInv_apply_inl (c : ℂ) (d : σ → ℂ) (u : EuclideanSpace ℂ (σ ⊕ Sym2 σ))
    (i : σ) : jetMapZeroInv c d u (.inl i) = c * u (.inl i) := by
  simp [jetMapZeroInv]

private theorem jetMapZeroInv_apply_inr_mk (c : ℂ) (d : σ → ℂ)
    (u : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    jetMapZeroInv c d u (.inr s(i, j)) =
      (c * u (.inr s(i, j)) + u (.inl i) * d j + u (.inl j) * d i) / (if i = j then 2 else 1) := by
  simp [jetMapZeroInv]

private theorem comp_jetMapZeroInv {h : EuclideanSpace ℂ σ → ℂ} (hz : h 0 ≠ 0) :
    (symmetrizedJetProj ∘L quotientDelJetMap h 0) ∘L
        jetMapZeroInv (h 0) (fun j ↦ wirtingerDeriv h 0 (EuclideanSpace.single j 1)) =
      .id ℂ _ := by
  ext1 u
  ext (i | e)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      jetMapZeroInv_apply_inl, symmetrizedJetProj_quotientDelJetMap_zero_apply_inl]
    field_simp
  · induction e using Sym2.ind with
    | h i j =>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        jetMapZeroInv_apply_inl, jetMapZeroInv_apply_inr_mk,
        symmetrizedJetProj_quotientDelJetMap_zero_apply_inr_mk]
      split_ifs <;> field_simp <;> ring

/-- Where `h 0 ≠ 0`, `symmetrizedJetProj ∘L quotientDelJetMap h 0` as a continuous linear
automorphism of `EuclideanSpace ℂ (σ ⊕ Sym2 σ)`. -/
noncomputable def quotientDelJetMapZeroEquiv (h : EuclideanSpace ℂ σ → ℂ) (hz : h 0 ≠ 0) :
    EuclideanSpace ℂ (σ ⊕ Sym2 σ) ≃L[ℂ] EuclideanSpace ℂ (σ ⊕ Sym2 σ) :=
  .ofContinuousLinearMap (symmetrizedJetProj ∘L quotientDelJetMap h 0)
    (jetMapZeroInv (h 0) fun j ↦ wirtingerDeriv h 0 (EuclideanSpace.single j 1))
    (comp_jetMapZeroInv hz) <| ContinuousLinearMap.coe_injective <|
      (LinearMap.comp_eq_id_comm _ _).1
        (congrArg ContinuousLinearMap.toLinearMap (comp_jetMapZeroInv hz))

@[simp]
theorem coe_quotientDelJetMapZeroEquiv (h : EuclideanSpace ℂ σ → ℂ) (hz : h 0 ≠ 0) :
    (quotientDelJetMapZeroEquiv h hz : EuclideanSpace ℂ (σ ⊕ Sym2 σ) →L[ℂ] _) =
      symmetrizedJetProj ∘L quotientDelJetMap h 0 :=
  ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _

@[simp]
theorem quotientDelJetMapZeroEquiv_apply (h : EuclideanSpace ℂ σ → ℂ) (hz : h 0 ≠ 0)
    (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) :
    quotientDelJetMapZeroEquiv h hz w = symmetrizedJetProj (quotientDelJetMap h 0 w) := by
  rw [quotientDelJetMapZeroEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    ContinuousLinearMap.comp_apply]

/-- The linear coordinates of the inverse of `symmetrizedJetProj ∘L quotientDelJetMap h 0`. -/
@[simp]
theorem quotientDelJetMapZeroEquiv_symm_apply_inl (h : EuclideanSpace ℂ σ → ℂ) (hz : h 0 ≠ 0)
    (u : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i : σ) :
    (quotientDelJetMapZeroEquiv h hz).symm u (.inl i) = h 0 * u (.inl i) := by
  rw [quotientDelJetMapZeroEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, jetMapZeroInv_apply_inl]

/-- The quadratic coordinates of the inverse of `symmetrizedJetProj ∘L quotientDelJetMap h 0`:
the coordinate `s(i, j)` is `(h 0 * u (.inr s(i, j)) + u (.inl i) ∂ⱼh 0 + u (.inl j) ∂ᵢh 0) / c`,
with `c = 2` if `i = j` and `c = 1` otherwise. -/
@[simp]
theorem quotientDelJetMapZeroEquiv_symm_apply_inr_mk (h : EuclideanSpace ℂ σ → ℂ)
    (hz : h 0 ≠ 0) (u : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (i j : σ) :
    (quotientDelJetMapZeroEquiv h hz).symm u (.inr s(i, j)) =
      (h 0 * u (.inr s(i, j)) + u (.inl i) * wirtingerDeriv h 0 (EuclideanSpace.single j 1) +
        u (.inl j) * wirtingerDeriv h 0 (EuclideanSpace.single i 1)) /
          (if i = j then 2 else 1) := by
  rw [quotientDelJetMapZeroEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, jetMapZeroInv_apply_inr_mk]

/-- If the Wirtinger derivatives `∂ⱼh 0` have norm at most `D`, the inverse of
`symmetrizedJetProj ∘L quotientDelJetMap h 0` has norm at most
`card (σ ⊕ Sym2 σ) * (‖h 0‖ + 2 * D)`. -/
theorem norm_quotientDelJetMapZeroEquiv_symm_le {h : EuclideanSpace ℂ σ → ℂ} (hz : h 0 ≠ 0)
    {D : ℝ} (hD : ∀ j, ‖wirtingerDeriv h 0 (EuclideanSpace.single j 1)‖ ≤ D) :
    ‖((quotientDelJetMapZeroEquiv h hz).symm :
      EuclideanSpace ℂ (σ ⊕ Sym2 σ) →L[ℂ] EuclideanSpace ℂ (σ ⊕ Sym2 σ))‖ ≤
      Fintype.card (σ ⊕ Sym2 σ) * (‖h 0‖ + 2 * D) := by
  have hM : 0 ≤ (Fintype.card (σ ⊕ Sym2 σ) : ℝ) * (‖h 0‖ + 2 * D) := by
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨j⟩⟩
    · simp
    · have := (norm_nonneg _).trans (hD j)
      positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
  rw [mul_assoc]
  refine PiLp.norm_le_card_mul_of_norm_apply_le fun k ↦ ?_
  have hu (k) : ‖u k‖ ≤ ‖u‖ := PiLp.norm_apply_le u k
  rcases k with i | e
  · have hD0 := (norm_nonneg _).trans (hD i)
    rw [ContinuousLinearEquiv.coe_coe, quotientDelJetMapZeroEquiv_symm_apply_inl, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hu (.inl i)) (norm_nonneg (h 0)), norm_nonneg u]
  · induction e using Sym2.ind with
    | h i j =>
      have hD0 := (norm_nonneg _).trans (hD i)
      rw [ContinuousLinearEquiv.coe_coe, quotientDelJetMapZeroEquiv_symm_apply_inr_mk]
      have hc : ‖((if i = j then 2 else 1 : ℂ))‖⁻¹ ≤ 1 := by split_ifs <;> norm_num
      have hnum : ‖h 0 * u (.inr s(i, j)) + u (.inl i) * wirtingerDeriv h 0
          (EuclideanSpace.single j 1) + u (.inl j) * wirtingerDeriv h 0
            (EuclideanSpace.single i 1)‖ ≤ (‖h 0‖ + 2 * D) * ‖u‖ := by
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_mul, norm_mul]
        nlinarith [mul_le_mul_of_nonneg_left (hu (.inr s(i, j))) (norm_nonneg (h 0)),
          mul_le_mul (hu (.inl i)) (hD j) (norm_nonneg _) (norm_nonneg u),
          mul_le_mul (hu (.inl j)) (hD i) (norm_nonneg _) (norm_nonneg u)]
      rw [norm_div, div_eq_mul_inv]
      calc _ ≤ (‖h 0‖ + 2 * D) * ‖u‖ * 1 :=
            mul_le_mul hnum hc (inv_nonneg.2 (norm_nonneg _)) (by positivity)
        _ = _ := mul_one _

/-- **The projected jet map at the origin is invertible, with a bounded inverse.** If
`h 0 ≠ 0` and `jetNormAt ℝ r h 0 ≤ A` for some `r ≥ 1` (such as `r = 3`), the inverse of
`symmetrizedJetProj ∘L quotientDelJetMap h 0` has norm at most `3 * card (σ ⊕ Sym2 σ) * A`. -/
theorem norm_quotientDelJetMapZeroEquiv_symm_le_of_jetNormAt_le {h : EuclideanSpace ℂ σ → ℂ}
    (hz : h 0 ≠ 0) {r : ℕ} (hr : 1 ≤ r) {A : ℝ} (hA : jetNormAt ℝ r h 0 ≤ A) :
    ‖((quotientDelJetMapZeroEquiv h hz).symm :
      EuclideanSpace ℂ (σ ⊕ Sym2 σ) →L[ℂ] EuclideanSpace ℂ (σ ⊕ Sym2 σ))‖ ≤
      3 * Fintype.card (σ ⊕ Sym2 σ) * A := by
  have hD (j : σ) : ‖wirtingerDeriv h 0 (EuclideanSpace.single j 1)‖ ≤ A := by
    exact (norm_wirtingerDeriv_apply_single_le h 0 j).trans
      ((norm_fderiv_le_jetNormAt hr h 0).trans hA)
  refine (norm_quotientDelJetMapZeroEquiv_symm_le hz hD).trans ?_
  have h0 : ‖h 0‖ + 2 * A ≤ 3 * A := by
    linarith [(norm_le_jetNormAt (𝕜 := ℝ) r h 0).trans hA]
  have := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) (Fintype.card (σ ⊕ Sym2 σ)))
  linarith

end Projection

/-! ### The left inverse of the jet map near the origin -/

section LeftInverse

open Metric ContinuousLinearMap

/-- The left inverse `leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj`, that is
`(π ∘L M z)⁻¹ ∘L π`, has norm at most `card (σ ⊕ Sym2 σ)` times that of the inverse of
`symmetrizedJetProj ∘L quotientDelJetMap h z`. -/
theorem norm_leftInverseAlong_quotientDelJetMap_le (h : EuclideanSpace ℂ σ → ℂ)
    (z : EuclideanSpace ℂ σ) :
    ‖leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj‖ ≤
      ‖(symmetrizedJetProj ∘L quotientDelJetMap h z).inverse‖ * Fintype.card (σ ⊕ Sym2 σ) := by
  rw [leftInverseAlong_def]
  grw [opNorm_comp_le, norm_symmetrizedJetProj_le]

/-- **The projected jet map is invertible near the origin, with a bounded inverse.** For
`1 ≤ A` there are `0 < r₀ < 1` and `C`, depending only on `A` and the index type `σ`, such that
for every `h` that is `C³` on the unit ball of `EuclideanSpace ℂ σ` with `3`-jet norm at most
`A` and `‖h‖ ≥ A⁻¹` there, `symmetrizedJetProj ∘L quotientDelJetMap h z` is invertible for
`z ∈ closedBall 0 r₀`, and its inverse has norm at most `C`. -/
theorem exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap {A : ℝ} (hA : 1 ≤ A) :
    ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        ∀ z ∈ closedBall 0 r₀, (symmetrizedJetProj ∘L quotientDelJetMap h z).IsInvertible ∧
          ‖(symmetrizedJetProj ∘L quotientDelJetMap h z).inverse‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_quotientDelJetMap_le (σ := σ) hA
  set N : ℝ := (Fintype.card (σ ⊕ Sym2 σ) : ℝ)
  set K : ℝ := 3 * N * A + 1
  set D : ℝ := N * max C₁ 0 + 1
  have hK : 0 < K := by positivity
  have hD : 0 < D := by positivity
  refine ⟨min (1 / 2) (1 / (8 * K * D)), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), 2 * K, fun h hh z hz ↦ ?_⟩
  have hz₁ : z ∈ ball (0 : EuclideanSpace ℂ σ) 1 :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by norm_num)) hz
  obtain ⟨-, hA₀, hh₀⟩ := hh 0 (mem_ball_self one_pos)
  have h0 : h 0 ≠ 0 := norm_pos_iff.1 <| (inv_pos.2 (zero_lt_one.trans_le hA)).trans_le hh₀
  -- `π ∘L M 0` is invertible, and its inverse has norm at most `K`.
  have hP₀ : (symmetrizedJetProj ∘L quotientDelJetMap h 0).IsInvertible := by
    rw [← coe_quotientDelJetMapZeroEquiv h h0]
    exact isInvertible_equiv
  have he : ‖(symmetrizedJetProj ∘L quotientDelJetMap h 0).inverse‖ ≤ K := by
    rw [← coe_quotientDelJetMapZeroEquiv h h0, inverse_equiv]
    exact (norm_quotientDelJetMapZeroEquiv_symm_le_of_jetNormAt_le h0 (by norm_num) hA₀).trans
      (le_add_of_nonneg_right zero_le_one)
  -- `π ∘L M z` is within `1 / (8 K)` of `π ∘L M 0`.
  have hPe : K * ‖symmetrizedJetProj ∘L quotientDelJetMap h z -
      symmetrizedJetProj ∘L quotientDelJetMap h 0‖ ≤ 1 / 8 := by
    have hnz : ‖z‖ ≤ 1 / (8 * K * D) := by
      simpa using (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
    rw [← comp_sub]
    calc _ ≤ K * (N * (max C₁ 0 * ‖z‖)) := by
          grw [opNorm_comp_le, norm_symmetrizedJetProj_le, (hC₁ h hh z hz₁).2,
            ← le_max_left C₁ 0]
      _ ≤ K * (D * (1 / (8 * K * D))) := by rw [← mul_assoc N]; gcongr; linarith
      _ = 1 / 8 := by field_simp
  have hlt := hPe.trans_lt (by norm_num : (1 / 8 : ℝ) < 1)
  refine ⟨hP₀.of_mul_norm_sub_lt he hlt, (hP₀.norm_inverse_le_of_mul_norm_sub_lt he hlt).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **A bounded left inverse of the jet map near the origin.** For `1 ≤ A` there are
`0 < r₀ < 1` and `C`, depending only on `A` and the index type `σ`, such that for every `h` that
is `C³` on the unit ball of `EuclideanSpace ℂ σ` with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹`
there, for `z ∈ closedBall 0 r₀` the map
`leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj` is a left inverse of
`quotientDelJetMap h z` with norm at most `C`. -/
theorem exists_leftInverseAlong_quotientDelJetMap_comp_self {A : ℝ} (hA : 1 ≤ A) :
    ∃ r₀, 0 < r₀ ∧ r₀ < 1 ∧ ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        ∀ z ∈ closedBall 0 r₀,
          leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj ∘L quotientDelJetMap h z =
              .id ℂ _ ∧
            ‖leftInverseAlong (quotientDelJetMap h z) symmetrizedJetProj‖ ≤ C := by
  obtain ⟨r₀, hr₀, hr₁, C, hC⟩ :=
    exists_isInvertible_symmetrizedJetProj_comp_quotientDelJetMap (σ := σ) hA
  refine ⟨r₀, hr₀, hr₁, C * Fintype.card (σ ⊕ Sym2 σ), fun h hh z hz ↦ ?_⟩
  obtain ⟨hu, hn⟩ := hC h hh z hz
  exact ⟨leftInverseAlong_comp_self hu,
    (norm_leftInverseAlong_quotientDelJetMap_le h z).trans <|
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)⟩

end LeftInverse

end SymplecticGeometry

end
