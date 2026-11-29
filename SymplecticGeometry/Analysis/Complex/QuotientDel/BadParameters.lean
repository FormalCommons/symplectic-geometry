/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuadraticPerturbation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.CStarAlgebra.Matrix
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2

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

end SymplecticGeometry

end
