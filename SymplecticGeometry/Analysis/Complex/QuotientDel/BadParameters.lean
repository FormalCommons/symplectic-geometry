/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.JetNorm
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.CStarAlgebra.Matrix
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.Wirtinger.Holder
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import Mathlib.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Normed.Lp.PiLp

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

## Main results

* `SymplecticGeometry.quotientDel_apply_of_differentiableAt`: `∂ᵢ (f / h) = ∂ᵢf / h - f ∂ᵢh / h²`.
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
* `SymplecticGeometry.exists_norm_quotientDelJetMap_le`: for `h` that is `C³` on the unit ball
  with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹`, the norm of `M z` is bounded on the ball and
  `‖M z - M 0‖ ≤ C ‖z‖`, with `C` depending only on `A` and `σ`. Each coefficient of `M z` is a
  polynomial in `z`, `1 / h z`, `∂ᵢh z` and `∂ⱼ∂ᵢh z`; these are bounded on the ball, and move by
  at most a constant times `‖z‖` from their values at `0` by the mean value inequality
  (`Convex.norm_image_sub_le_of_norm_fderiv_le`) and the bounds on the next derivative of `h`.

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

variable {f g h : EuclideanSpace ℂ σ → ℂ} {y z : EuclideanSpace ℂ σ}

/-- Where `f` and `h` are real differentiable and `h` does not vanish,
`∂ᵢ (f / h) = ∂ᵢf / h - f ∂ᵢh / h²`. -/
theorem quotientDel_apply_of_differentiableAt (hf : DifferentiableAt ℝ f y)
    (hh : DifferentiableAt ℝ h y) (hy : h y ≠ 0) (i : σ) :
    quotientDel f h y i = wirtingerDeriv f y (EuclideanSpace.single i 1) / h y -
      f y * wirtingerDeriv h y (EuclideanSpace.single i 1) / h y ^ 2 := by
  rw [quotientDel_apply, wirtingerDeriv_div_apply hf hh hy]
  field_simp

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
  simp [quotientDelJetMap, Matrix.mulVec, dotProduct,
    PiLp.single_apply]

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
    ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi z hz).1), by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi z hz).2)⟩

end IsPinned

/-- The hypotheses of the bounds on the jet map: on the unit ball, `h` is `C³`, its `3`-jet norm
is at most `A`, and `‖h‖ ≥ A⁻¹`. -/
private abbrev JetBounded (A : ℝ) (h : EuclideanSpace ℂ σ → ℂ) : Prop :=
  ∀ z ∈ ball (0 : EuclideanSpace ℂ σ) 1,
    ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖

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
  have hmv : ‖h z - h 0‖ ≤ A * ‖z - 0‖ :=
    (convex_ball 0 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hh y hy).1.differentiableAt (by norm_num))
      (fun y hy ↦ (norm_fderiv_le_jetNormAt (by norm_num) h y).trans (hh y hy).2.1) h₀ hz
  rw [sub_zero] at hmv
  refine ⟨(hinv z hz).trans (le_self_pow₀ hA (by norm_num)), ?_⟩
  rw [show (h z)⁻¹ - (h 0)⁻¹ = -(h z - h 0) * ((h z)⁻¹ * (h 0)⁻¹) by
    field_simp [hne z hz, hne 0 h₀]; ring, norm_mul, norm_neg, norm_mul]
  calc ‖h z - h 0‖ * (‖(h z)⁻¹‖ * ‖(h 0)⁻¹‖) ≤ A * ‖z‖ * (A * A) :=
        mul_le_mul hmv (mul_le_mul (hinv z hz) (hinv 0 h₀) (norm_nonneg _) hA₀.le)
          (by positivity) (by positivity)
    _ = A ^ 3 * ‖z‖ := by ring

/-- On the unit ball, `‖fderiv ℝ h z - fderiv ℝ h 0‖ ≤ A ‖z‖`. -/
private theorem norm_fderiv_sub_le (hh : JetBounded A h) {z : EuclideanSpace ℂ σ}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ σ) 1) : ‖fderiv ℝ h z - fderiv ℝ h 0‖ ≤ A * ‖z‖ := by
  simpa using (convex_ball (0 : EuclideanSpace ℂ σ) 1).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ h)
    (fun y hy ↦ ((hh y hy).1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
    (fun y hy ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (norm_iteratedFDeriv_le_jetNormAt (by norm_num) h y).trans (hh y hy).2.1)
    (mem_ball_self one_pos) hz

/-- On the unit ball, `‖D²h z - D²h 0‖ ≤ A ‖z‖`. -/
private theorem norm_fderiv_fderiv_sub_le (hh : JetBounded A h) {z : EuclideanSpace ℂ σ}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ σ) 1) :
    ‖fderiv ℝ (fderiv ℝ h) z - fderiv ℝ (fderiv ℝ h) 0‖ ≤ A * ‖z‖ := by
  simpa using (convex_ball (0 : EuclideanSpace ℂ σ) 1).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ (fderiv ℝ h))
    (fun y hy ↦ (((hh y hy).1.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num))
    (fun y hy ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      exact (norm_iteratedFDeriv_le_jetNormAt le_rfl h y).trans (hh y hy).2.1)
    (mem_ball_self one_pos) hz

end Pinned

private theorem isPinned_wirtingerDeriv (hh : JetBounded A h) (i : σ) :
    IsPinned A fun z ↦ wirtingerDeriv h z (EuclideanSpace.single i 1) := fun z hz ↦ by
  refine ⟨?_, ?_⟩
  · refine (norm_wirtingerDeriv_apply_le h z _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact (norm_fderiv_le_jetNormAt (by norm_num) h z).trans (hh z hz).2.1
  · refine (norm_wirtingerDeriv_apply_sub_le z 0 _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_fderiv_sub_le hh hz

private theorem isPinned_wirtingerDeriv_wirtingerDeriv (hh : JetBounded A h) (i j : σ) :
    IsPinned A fun z ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1) := fun z hz ↦ by
  have h₀ := mem_ball_self (x := (0 : EuclideanSpace ℂ σ)) one_pos
  have h2 (y) (hy : y ∈ ball (0 : EuclideanSpace ℂ σ) 1) : ContDiffAt ℝ 2 h y :=
    (hh y hy).1.of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · refine (norm_wirtingerDeriv_apply_le _ z _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    refine ((h2 z hz).norm_fderiv_wirtingerDeriv_apply_le _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
    exact (norm_iteratedFDeriv_le_jetNormAt (by norm_num) h z).trans (hh z hz).2.1
  · refine (norm_wirtingerDeriv_apply_sub_le z 0 _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    refine (norm_fderiv_wirtingerDeriv_apply_sub_le (h2 z hz) (h2 0 h₀) _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_fderiv_fderiv_sub_le hh hz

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

private theorem exists_isPinned_quotientDelJetMap_fst (hA : 1 ≤ A) :
    ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ, JetBounded A h →
      ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
        ∀ i, IsPinned C fun z ↦ (quotientDelJetMap h z w).1 i := by
  apply Exists.intro
  · intro h hh w hw i
    have hk := isPinned_inv hA hh
    have hd := isPinned_wirtingerDeriv hh
    simp only [quotientDelJetMap_apply_fst_apply,
      quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix, div_eq_mul_inv, sq, mul_inv]
    repeat' first
      | exact hk | exact hd _ | exact IsPinned.coord _
      | apply IsPinned.add | apply IsPinned.sub | apply IsPinned.mul
      | (apply IsPinned.sum; intro _ _) | apply IsPinned.const
    all_goals first
      | exact norm_apply_le_two hw _ | exact norm_quadraticPerturbationMatrix_apply_le_two hw _ _
      | norm_num

private theorem exists_isPinned_quotientDelJetMap_snd (hA : 1 ≤ A) :
    ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ, JetBounded A h →
      ∀ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ 1 →
        ∀ i j, IsPinned C fun z ↦ (quotientDelJetMap h z w).2 (EuclideanSpace.single j 1) i := by
  apply Exists.intro
  · intro h hh w hw i j
    have hk := isPinned_inv hA hh
    have hd := isPinned_wirtingerDeriv hh
    have hH := isPinned_wirtingerDeriv_wirtingerDeriv hh
    simp only [quotientDelJetMap_apply_snd_apply_single_apply,
      quadraticPerturbation_apply_eq_sum_quadraticPerturbationMatrix, div_eq_mul_inv, sq,
      pow_three, mul_inv]
    repeat' first
      | exact hk | exact hd _ | exact hH _ _ | exact IsPinned.coord _
      | apply IsPinned.add | apply IsPinned.sub | apply IsPinned.mul
      | (apply IsPinned.sum; intro _ _) | apply IsPinned.const
    all_goals first
      | exact norm_apply_le_two hw _ | exact norm_quadraticPerturbationMatrix_apply_le_two hw _ _
      | norm_num

/-- A complex-linear map into `EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)`
whose coordinates and matrix entries on unit vectors have norm at most `c` has norm at most
`(n + n * n) * c`, for `n = card σ`. -/
private theorem norm_le_of_forall_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    {T : E →L[ℂ] EuclideanSpace ℂ σ × (EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ σ)}
    {c : ℝ} (hc : 0 ≤ c) (h₁ : ∀ w, ‖w‖ = 1 → ∀ i, ‖(T w).1 i‖ ≤ c)
    (h₂ : ∀ w, ‖w‖ = 1 → ∀ i j, ‖(T w).2 (EuclideanSpace.single j 1) i‖ ≤ c) :
    ‖T‖ ≤ (Fintype.card σ + Fintype.card σ * Fintype.card σ) * c := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  refine T.opNorm_le_of_unit_norm (by positivity) fun w hw ↦ norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (PiLp.norm_le_card_mul_of_norm_apply_le (h₁ w hw)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hn hn) hc]
  · refine ((T w).2.opNorm_le_sum_norm_apply_orthonormalBasis
      (EuclideanSpace.basisFun σ ℂ)).trans ?_
    calc ∑ j, ‖(T w).2 (EuclideanSpace.basisFun σ ℂ j)‖ ≤ ∑ _j : σ, Fintype.card σ * c :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [EuclideanSpace.basisFun_apply]
            exact PiLp.norm_le_card_mul_of_norm_apply_le (h₂ w hw · j)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        nlinarith [mul_nonneg hn hc]

/-- **Bounds on the jet map.** For `1 ≤ A` there is a constant `C`, depending only on `A` and the
index type `σ`, such that for every `h` that is `C³` on the unit ball of `EuclideanSpace ℂ σ`
with `3`-jet norm at most `A` and `‖h‖ ≥ A⁻¹` there, the map `quotientDelJetMap h z` has norm at
most `C` on the unit ball and moves from `quotientDelJetMap h 0` by at most `C ‖z‖`. -/
theorem exists_norm_quotientDelJetMap_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C, ∀ h : EuclideanSpace ℂ σ → ℂ,
      (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 h z ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        ∀ z ∈ ball 0 1, ‖quotientDelJetMap h z‖ ≤ C ∧
          ‖quotientDelJetMap h z - quotientDelJetMap h 0‖ ≤ C * ‖z‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_isPinned_quotientDelJetMap_fst (σ := σ) hA
  obtain ⟨C₂, hC₂⟩ := exists_isPinned_quotientDelJetMap_snd (σ := σ) hA
  set C := max (max C₁ C₂) 0
  refine ⟨(Fintype.card σ + Fintype.card σ * Fintype.card σ) * C, fun h hh z hz ↦ ?_⟩
  have hp₁ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (hw : ‖w‖ = 1) (i : σ) :=
    (hC₁ h hh w hw.le i).mono ((le_max_left C₁ C₂).trans (le_max_left _ (0 : ℝ))) z hz
  have hp₂ (w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)) (hw : ‖w‖ = 1) (i j : σ) :=
    (hC₂ h hh w hw.le i j).mono ((le_max_right C₁ C₂).trans (le_max_left _ (0 : ℝ))) z hz
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨norm_le_of_forall_norm_apply_le hC (fun w hw i ↦ (hp₁ w hw i).1)
    fun w hw i j ↦ (hp₂ w hw i j).1, ?_⟩
  rw [mul_assoc]
  refine norm_le_of_forall_norm_apply_le (by positivity) (fun w hw i ↦ ?_) fun w hw i j ↦ ?_
  · simpa using (hp₁ w hw i).2
  · simpa using (hp₂ w hw i j).2

end Bounds

end SymplecticGeometry

end
