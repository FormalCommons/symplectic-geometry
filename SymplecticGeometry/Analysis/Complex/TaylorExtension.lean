/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension

import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Symmetric
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Truncated Taylor extensions

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` in `EuclideanSpace ℝ ι'` the two components of Tau Ceti's
`TauCeti.complexEuclideanEquivRealProd ι' z`. For a map `f : EuclideanSpace ℝ ι' → W` into a
complex normed space, the truncated Taylor extension of order `N` is
`taylorExtension N f (x + i y) = ∑_{j ≤ N} (i ^ j / j!) • D^j f(x) (y, …, y)`,
the Taylor polynomial of `f` at `x`, of order `N`, evaluated at the imaginary increment `i y`.
It is the classical almost analytic extension of `f`, truncated at order `N`, and it restricts
to `f` on the real points.

## Main definitions and results

* `SymplecticGeometry.taylorExtension N f`: the truncated Taylor extension of `f`
  (`SymplecticGeometry.taylorExtension_def`);
* `SymplecticGeometry.taylorExtension_ofReal`: on a real point `x + i 0` it equals `f x`;
* `SymplecticGeometry.taylorExtension_zero`: of order zero, it is `f` applied to the real part;
* `SymplecticGeometry.contDiff_taylorExtension`: if `f` is `C^(r + N)`, then
  `taylorExtension N f` is `C^r` over `ℝ`; `SymplecticGeometry.contDiff_infty_taylorExtension`
  is its smooth case;
* `SymplecticGeometry.fderiv_taylorExtension_apply_real`,
  `SymplecticGeometry.fderiv_taylorExtension_apply_imag`: its real derivative at `x + i y` in a
  real direction `u` and in the imaginary direction `i u`, for `f` of class `C^(N + 1)`;
* `SymplecticGeometry.fderiv_taylorExtension_ofReal`: for `1 ≤ N`, its real derivative at a real
  point `x + i 0` is the complex-linear extension of the derivative of `f` at `x`;
* `SymplecticGeometry.fderiv_taylorExtension_comp_ofReal`: if `f` agrees near `x` with the
  restriction to the real points of a map `h` whose derivative at the real point `x + i 0`
  commutes with multiplication by `i`, and `1 ≤ N`, then `taylorExtension N f` and `h` have the
  same derivative at `x + i 0`;
* `SymplecticGeometry.conjWirtingerDeriv_taylorExtension_apply_real`: in a real direction `u`,
  the conjugate Wirtinger derivative of `taylorExtension N f` at `x + i y` is
  `(2⁻¹ * i ^ N / N!) • D^(N+1) f(x) (u, y, …, y)`, so it vanishes to order `N` on the real
  points; `SymplecticGeometry.conjWirtingerDeriv_taylorExtension_apply` gives it in every
  direction, by conjugate linearity;
* `SymplecticGeometry.norm_conjWirtingerDeriv_taylorExtension_le`: for `K` compact, there is `C`
  with `‖∂̄ (taylorExtension N f) (x + i y)‖ ≤ C * ‖y‖ ^ N` for `x ∈ K`;
* `SymplecticGeometry.complexAntilinearPartL_fderiv_taylorExtension`: the same defect, as the
  real-linear map `ContinuousLinearMap.complexAntilinearPartL` of the derivative, is a fixed
  real-linear map applied to `D^(N+1) f(x) (·, y, …, y)`;
* `SymplecticGeometry.norm_fderiv_complexAntilinearPartL_fderiv_taylorExtension_le`: for `f` of
  class `C^(N + 2)` and `K` compact, there is `C` with a bound `C * ‖y‖ ^ (N - 1)` on the
  derivative of `∂̄ (taylorExtension N f)` (as the real-linear map
  `ContinuousLinearMap.complexAntilinearPartL` of the derivative) at `x + i y`, for `x ∈ K` and
  `‖y‖ ≤ 1`. The derivative of `∂̄` grows like `‖y‖ ^ N` for large `y`, hence `‖y‖ ≤ 1`.
* `SymplecticGeometry.exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le`: a
  map smooth on an open set around `x₀` agrees on a ball around `x₀` with a globally smooth `f`
  (Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional`), with one constant
  `C` for the bounds `C * ‖y‖ ^ N` on `∂̄ (taylorExtension N f)` at `x + i y` and
  `C * ‖y‖ ^ (N - 1)` on its derivative for `‖y‖ ≤ 1`, for `x` in that ball.

The formula of `SymplecticGeometry.conjWirtingerDeriv_taylorExtension_apply_real` is the standard
computation for almost analytic extensions: the derivative in the direction `i u` shifts the
order of each term down by one, by the symmetry of the iterated derivatives of `f`
(`ContDiffAt.sum_iteratedFDeriv_update_const`), so that in
`Df(z) u + i • Df(z) (i u)` every term but the one with `D^(N+1) f` cancels.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 builds its charts from such extensions.
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff

variable {ι' : Type*} [Fintype ι'] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The truncated Taylor extension of order `N` of `f : ℝⁿ → W` to `ℂⁿ`: at `z = x + i y` it is
`∑_{j ≤ N} (i ^ j / j!) • D^j f(x) (y, …, y)`, the Taylor polynomial of `f` at `x` of order `N`
evaluated at the increment `i y`. -/
noncomputable def taylorExtension (N : ℕ) (f : EuclideanSpace ℝ ι' → W)
    (z : EuclideanSpace ℂ ι') : W :=
  ∑ j ∈ Finset.range (N + 1), (Complex.I ^ j / j.factorial) •
    iteratedFDeriv ℝ j f (complexEuclideanEquivRealProd ι' z).1
      (fun _ ↦ (complexEuclideanEquivRealProd ι' z).2)

theorem taylorExtension_def (N : ℕ) (f : EuclideanSpace ℝ ι' → W) (z : EuclideanSpace ℂ ι') :
    taylorExtension N f z = ∑ j ∈ Finset.range (N + 1), (Complex.I ^ j / j.factorial) •
      iteratedFDeriv ℝ j f (complexEuclideanEquivRealProd ι' z).1
        (fun _ ↦ (complexEuclideanEquivRealProd ι' z).2) :=
  (rfl)

/-- On a real point `x + i 0`, the truncated Taylor extension of `f` is `f x`. -/
@[simp]
theorem taylorExtension_ofReal (N : ℕ) (f : EuclideanSpace ℝ ι' → W)
    (x : EuclideanSpace ℝ ι') :
    taylorExtension N f ((complexEuclideanEquivRealProd ι').symm (x, 0)) = f x := by
  rw [taylorExtension_def, ContinuousLinearEquiv.apply_symm_apply,
    Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [← Pi.zero_def, ContinuousMultilinearMap.map_zero, smul_zero]

/-- The truncated Taylor extension of order zero is `f` applied to the real part. -/
@[simp]
theorem taylorExtension_zero (f : EuclideanSpace ℝ ι' → W) (z : EuclideanSpace ℂ ι') :
    taylorExtension 0 f z = f (complexEuclideanEquivRealProd ι' z).1 := by
  simp [taylorExtension_def]

/-- If `f` is `C^(r + N)`, then its truncated Taylor extension of order `N` is `C^r` over `ℝ`. -/
theorem contDiff_taylorExtension {N : ℕ} {r : WithTop ℕ∞} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (r + N) f) : ContDiff ℝ r (taylorExtension N f) := by
  have hre : ContDiff ℝ r fun z : EuclideanSpace ℂ ι' ↦ (complexEuclideanEquivRealProd ι' z).1 :=
    (complexEuclideanEquivRealProd ι').contDiff.fst
  have him : ContDiff ℝ r fun z : EuclideanSpace ℂ ι' ↦ (complexEuclideanEquivRealProd ι' z).2 :=
    (complexEuclideanEquivRealProd ι').contDiff.snd
  refine ContDiff.sum fun j hj ↦ ContDiff.const_smul _ ?_
  have hD : ContDiff ℝ r (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (add_le_add_right (by exact_mod_cast Finset.mem_range_succ_iff.1 hj) _)
  exact ContinuousMultilinearMap.analyticOnNhd_apply.contDiff.comp
    ((hD.comp hre).prodMk (contDiff_pi.2 fun _ ↦ him))

/-- If `f` is smooth, then so is its truncated Taylor extension of each order, over `ℝ`. -/
theorem contDiff_infty_taylorExtension {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (taylorExtension N f) :=
  contDiff_taylorExtension (by rwa [← WithTop.coe_natCast, ← WithTop.coe_add, top_add])

/-- The real derivative of the truncated Taylor extension at `x + i y` in a real direction `u`:
`∑_{j ≤ N} (i ^ j / j!) • D^(j+1) f(x) (u, y, …, y)`. -/
theorem fderiv_taylorExtension_apply_real {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (x y u : EuclideanSpace ℝ ι') :
    fderiv ℝ (taylorExtension N f) ((complexEuclideanEquivRealProd ι').symm (x, y))
        ((complexEuclideanEquivRealProd ι').symm (u, 0)) =
      ∑ j ∈ Finset.range (N + 1), (Complex.I ^ j / j.factorial) •
        iteratedFDeriv ℝ (j + 1) f x (Fin.cons u fun _ ↦ y) := by
  set e := complexEuclideanEquivRealProd ι'
  have hF : DifferentiableAt ℝ (taylorExtension N f) (e.symm (x, y)) :=
    ((contDiff_taylorExtension (r := 1) (by rwa [add_comm])).differentiable one_ne_zero) _
  have heq : (fun x' ↦ (taylorExtension N f ∘ e.symm) (x', y)) = fun x' ↦
      ∑ j ∈ Finset.range (N + 1), (Complex.I ^ j / j.factorial) •
        iteratedFDeriv ℝ j f x' (fun _ ↦ y) := by
    funext x'
    simp [taylorExtension_def, e]
  have hsum := HasFDerivAt.fun_sum (u := Finset.range (N + 1)) fun j hj ↦
    (((hf.differentiable_iteratedFDeriv (m := j) (by norm_cast; simp at hj; omega)) x).hasFDerivAt
      |>.continuousMultilinear_apply_const (fun _ ↦ y)).const_smul
        (Complex.I ^ j / (j.factorial : ℂ))
  have h := congrArg (· u) (fderiv_slice_left (hF.comp (x, y) e.symm.differentiableAt))
  simp only [Pi.smul_apply] at hsum
  rw [e.symm.comp_right_fderiv, heq, hsum.fderiv] at h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearEquiv.coe_coe, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.flipMultilinear_apply_apply] at h
  rw [← h]
  simp_rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]

/-- The real derivative of the truncated Taylor extension at `x + i y` in an imaginary direction
`i u`: `∑_{j < N} (i ^ (j + 1) / j!) • D^(j+1) f(x) (u, y, …, y)`. -/
theorem fderiv_taylorExtension_apply_imag {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (x y u : EuclideanSpace ℝ ι') :
    fderiv ℝ (taylorExtension N f) ((complexEuclideanEquivRealProd ι').symm (x, y))
        ((complexEuclideanEquivRealProd ι').symm (0, u)) =
      ∑ j ∈ Finset.range N, (Complex.I ^ (j + 1) / j.factorial) •
        iteratedFDeriv ℝ (j + 1) f x (Fin.cons u fun _ ↦ y) := by
  set e := complexEuclideanEquivRealProd ι'
  have hF : DifferentiableAt ℝ (taylorExtension N f) (e.symm (x, y)) :=
    ((contDiff_taylorExtension (r := 1) (by rwa [add_comm])).differentiable one_ne_zero) _
  have heq : (fun y' ↦ (taylorExtension N f ∘ e.symm) (x, y')) = fun y' ↦
      ∑ j ∈ Finset.range (N + 1), (Complex.I ^ j / j.factorial) •
        iteratedFDeriv ℝ j f x (fun _ ↦ y') := by
    funext y'
    simp [taylorExtension_def, e]
  have hsum := HasFDerivAt.fun_sum (u := Finset.range (N + 1)) fun j _ ↦
    (HasFDerivAt.multilinear_comp (f := iteratedFDeriv ℝ j f x) (g := fun _ ↦ id)
      (fun _ ↦ hasFDerivAt_id y)).const_smul (Complex.I ^ j / (j.factorial : ℂ))
  have h := congrArg (· u) (fderiv_slice_right (hF.comp (x, y) e.symm.differentiableAt))
  simp only [Pi.smul_apply, id_eq] at hsum
  rw [e.symm.comp_right_fderiv, heq, hsum.fderiv] at h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearEquiv.coe_coe, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.coe_id', id_eq] at h
  rw [← h, Finset.sum_range_succ']
  simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hf.contDiffAt.sum_iteratedFDeriv_update_const
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast; simp at hj; omega),
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

/-- At a real point `x + i 0`, the real derivative of the truncated Taylor extension of order
`N ≥ 1` of a `C^(N + 1)` map `f` is the complex-linear extension of the derivative of `f` at `x`.
For `N = 0` this fails: the extension is then constant in the imaginary directions. -/
theorem fderiv_taylorExtension_ofReal {N : ℕ} (hN : 1 ≤ N) {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (x : EuclideanSpace ℝ ι') :
    fderiv ℝ (taylorExtension N f) ((complexEuclideanEquivRealProd ι').symm (x, 0)) =
      ContinuousLinearMap.complexExtension ι' W (fderiv ℝ f x) := by
  set e := complexEuclideanEquivRealProd ι'
  -- At `y = 0`, only the first-order term of each sum survives.
  have hsum (M : ℕ) (c : ℕ → ℂ) (hM : 0 < M) (u : EuclideanSpace ℝ ι') :
      ∑ j ∈ Finset.range M, c j • iteratedFDeriv ℝ (j + 1) f x (Fin.cons u fun _ ↦ 0) =
        c 0 • fderiv ℝ f x u := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hM)]
    · simp
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [(iteratedFDeriv ℝ (k + 2) f x).map_coord_zero (1 : Fin (k + 2)) (by simp), smul_zero]
  ext z
  obtain ⟨⟨u, v⟩, rfl⟩ := e.symm.surjective z
  rw [ContinuousLinearMap.complexExtension_apply_symm,
    show e.symm (u, v) = e.symm (u, 0) + e.symm (0, v) by rw [← map_add]; simp, map_add,
    fderiv_taylorExtension_apply_real hf, fderiv_taylorExtension_apply_imag hf,
    hsum _ _ (Nat.succ_pos N), hsum _ _ hN]
  simp

/-- Let `h : ℂⁿ → W` be real differentiable at a real point `x + i 0`, with a derivative there
that commutes with multiplication by `i`, and let `f : ℝⁿ → W` be a `C^(N + 1)` map, with
`1 ≤ N`, that agrees near `x` with the restriction `y ↦ h (y + i 0)` of `h` to the real points.
Then the truncated Taylor extension of order `N` of `f` has the same real derivative as `h` at
`x + i 0`. (Their values there agree by `taylorExtension_ofReal`.) For `N = 0` this fails: the
extension is then constant in the imaginary directions. -/
theorem fderiv_taylorExtension_comp_ofReal {N : ℕ} (hN : 1 ≤ N) {h : EuclideanSpace ℂ ι' → W}
    {f : EuclideanSpace ℝ ι' → W} (hf : ContDiff ℝ (N + 1) f) {x : EuclideanSpace ℝ ι'}
    (hfh : f =ᶠ[𝓝 x] fun y ↦ h ((complexEuclideanEquivRealProd ι').symm (y, 0)))
    (hx : DifferentiableAt ℝ h ((complexEuclideanEquivRealProd ι').symm (x, 0)))
    (hI : ∀ v, fderiv ℝ h ((complexEuclideanEquivRealProd ι').symm (x, 0)) (Complex.I • v) =
      Complex.I • fderiv ℝ h ((complexEuclideanEquivRealProd ι').symm (x, 0)) v) :
    fderiv ℝ (taylorExtension N f) ((complexEuclideanEquivRealProd ι').symm (x, 0)) =
      fderiv ℝ h ((complexEuclideanEquivRealProd ι').symm (x, 0)) := by
  set e := complexEuclideanEquivRealProd ι'
  rw [fderiv_taylorExtension_ofReal hN hf, hfh.fderiv_eq]
  refine (ContinuousLinearMap.complexExtension_unique _ hI fun u ↦ ?_).symm
  -- The derivative of `h ∘ ofReal` is that of `h` in the real directions.
  rw [show (fun y ↦ h (e.symm (y, 0))) = fun y ↦ (h ∘ e.symm) (y, 0) from rfl,
    fderiv_slice_left (hx.comp _ e.symm.differentiableAt), e.symm.comp_right_fderiv]
  simp [e]

/-- The conjugate Wirtinger derivative of the truncated Taylor extension of a `C^(N + 1)` map
at `x + i y`, in a real direction `u`: only the term of order `N + 1` survives, and it is
`(2⁻¹ * i ^ N / N!) • D^(N+1) f(x) (u, y, …, y)`. -/
theorem conjWirtingerDeriv_taylorExtension_apply_real {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (x y u : EuclideanSpace ℝ ι') :
    conjWirtingerDeriv (taylorExtension N f) ((complexEuclideanEquivRealProd ι').symm (x, y))
        ((complexEuclideanEquivRealProd ι').symm (u, 0)) =
      ((2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial) •
        iteratedFDeriv ℝ (N + 1) f x (Fin.cons u fun _ ↦ y) := by
  rw [conjWirtingerDeriv_apply, I_smul_complexEuclideanEquivRealProd_symm, neg_zero,
    fderiv_taylorExtension_apply_real hf, fderiv_taylorExtension_apply_imag hf,
    Finset.sum_range_succ, Finset.smul_sum, add_right_comm, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero, zero_add, smul_smul]
  · ring_nf
  · intro j _
    rw [smul_smul, ← add_smul]
    convert zero_smul ℂ _
    linear_combination (Complex.I ^ j / j.factorial) * Complex.I_sq

/-- The conjugate Wirtinger derivative of the truncated Taylor extension of a `C^(N + 1)` map
at `x + i y`, in any direction `u + i w`: it is
`(2⁻¹ * i ^ N / N!) • (D^(N+1) f(x) (u, y, …, y) - i • D^(N+1) f(x) (w, y, …, y))`. -/
theorem conjWirtingerDeriv_taylorExtension_apply {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (z v : EuclideanSpace ℂ ι') :
    conjWirtingerDeriv (taylorExtension N f) z v =
      ((2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial) •
        (iteratedFDeriv ℝ (N + 1) f (complexEuclideanEquivRealProd ι' z).1
            (Fin.cons (complexEuclideanEquivRealProd ι' v).1
              fun _ ↦ (complexEuclideanEquivRealProd ι' z).2) -
          Complex.I • iteratedFDeriv ℝ (N + 1) f (complexEuclideanEquivRealProd ι' z).1
            (Fin.cons (complexEuclideanEquivRealProd ι' v).2
              fun _ ↦ (complexEuclideanEquivRealProd ι' z).2)) := by
  set e := complexEuclideanEquivRealProd ι'
  have hv : v = e.symm ((e v).1, 0) + Complex.I • e.symm ((e v).2, 0) := by
    rw [I_smul_complexEuclideanEquivRealProd_symm, neg_zero, ← map_add, Prod.mk_add_mk, add_zero,
      zero_add, ContinuousLinearEquiv.symm_apply_apply]
  have hz : z = e.symm ((e z).1, (e z).2) := by simp
  conv_lhs => rw [hv, map_add, map_smulₛₗ, hz, conjWirtingerDeriv_taylorExtension_apply_real hf,
    conjWirtingerDeriv_taylorExtension_apply_real hf]
  rw [Complex.conj_I, neg_smul, smul_comm Complex.I, ← sub_eq_add_neg, smul_sub]

/-- The conjugate Wirtinger derivative of the truncated Taylor extension of order `N` of a
`C^(N + 1)` map vanishes to order `N` on the real points, uniformly over a compact set of real
parts: for `K` compact there is `C` with `‖∂̄ (taylorExtension N f) (x + i y)‖ ≤ C * ‖y‖ ^ N`
whenever `x ∈ K`. -/
theorem norm_conjWirtingerDeriv_taylorExtension_le {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) {K : Set (EuclideanSpace ℝ ι')} (hK : IsCompact K) :
    ∃ C, ∀ z, (complexEuclideanEquivRealProd ι' z).1 ∈ K →
      ‖conjWirtingerDeriv (taylorExtension N f) z‖ ≤
        C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N := by
  set e := complexEuclideanEquivRealProd ι'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv le_rfl).continuousOn
  set c : ℂ := (2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial
  refine ⟨‖c‖ * (2 * max M 0), fun z hz ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hD : ∀ a, ‖iteratedFDeriv ℝ (N + 1) f (e z).1 (Fin.cons a fun _ ↦ (e z).2)‖ ≤
      max M 0 * (‖a‖ * ‖(e z).2‖ ^ N) := fun a ↦ by
    refine ((iteratedFDeriv ℝ (N + 1) f (e z).1).norm_map_cons_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    gcongr
    exact (hM _ hz).trans (le_max_left _ _)
  rw [conjWirtingerDeriv_taylorExtension_apply hf, norm_smul]
  calc ‖c‖ * ‖_ - _‖ ≤ ‖c‖ * (max M 0 * (‖(e v).1‖ * ‖(e z).2‖ ^ N) +
        max M 0 * (‖(e v).2‖ * ‖(e z).2‖ ^ N)) := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add (hD _) ?_)
        rw [norm_smul, Complex.norm_I, one_mul]
        exact hD _
    _ ≤ ‖c‖ * (max M 0 * (‖v‖ * ‖(e z).2‖ ^ N) + max M 0 * (‖v‖ * ‖(e z).2‖ ^ N)) := by
        gcongr
        · exact norm_complexEuclideanEquivRealProd_fst_le v
        · exact norm_complexEuclideanEquivRealProd_snd_le v
    _ = _ := by ring

/-- The bundled conjugate Wirtinger derivative of the truncated Taylor extension of a
`C^(N + 1)` map at `z = x + i y` is `c • (L ∘ re - i • L ∘ im)`, where `c = 2⁻¹ * i ^ N / N!`,
`re` and `im` are the real and imaginary parts, and `L` is the real-linear map
`D^(N+1) f(x) (·, y, …, y)`. -/
theorem complexAntilinearPartL_fderiv_taylorExtension {N : ℕ} {f : EuclideanSpace ℝ ι' → W}
    (hf : ContDiff ℝ (N + 1) f) (z : EuclideanSpace ℂ ι') :
    ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ (taylorExtension N f) z) =
      ((2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial) •
        (((iteratedFDeriv ℝ (N + 1) f (complexEuclideanEquivRealProd ι' z).1).curryLeft
            |>.flipMultilinear fun _ ↦ (complexEuclideanEquivRealProd ι' z).2) ∘L
            (.fst ℝ _ _ ∘L (complexEuclideanEquivRealProd ι').toContinuousLinearMap) -
          Complex.I • ((iteratedFDeriv ℝ (N + 1) f (complexEuclideanEquivRealProd ι' z).1).curryLeft
            |>.flipMultilinear fun _ ↦ (complexEuclideanEquivRealProd ι' z).2) ∘L
            (.snd ℝ _ _ ∘L (complexEuclideanEquivRealProd ι').toContinuousLinearMap)) := by
  ext v
  rw [← conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
    conjWirtingerDeriv_taylorExtension_apply hf]
  simp [smul_sub]

/-- The derivative of the conjugate Wirtinger derivative of the truncated Taylor extension of
order `N` of a `C^(N + 2)` map, taken in the bundled real-linear form
`z ↦ complexAntilinearPartL (fderiv ℝ (taylorExtension N f) z)`, vanishes to order `N - 1` on
the real points: for `K` compact there is `C` with `‖D(∂̄ (taylorExtension N f)) (x + i y)‖ ≤
C * ‖y‖ ^ (N - 1)` whenever `x ∈ K` and `‖y‖ ≤ 1`. The bound `‖y‖ ≤ 1` is needed: away from the
real points, the term of order `‖y‖ ^ N`, which comes from `D^(N+2) f`, dominates. -/
theorem norm_fderiv_complexAntilinearPartL_fderiv_taylorExtension_le {N : ℕ}
    {f : EuclideanSpace ℝ ι' → W} (hf : ContDiff ℝ (N + 2) f) {K : Set (EuclideanSpace ℝ ι')}
    (hK : IsCompact K) :
    ∃ C, ∀ z, (complexEuclideanEquivRealProd ι' z).1 ∈ K →
      ‖(complexEuclideanEquivRealProd ι' z).2‖ ≤ 1 →
      ‖fderiv ℝ (fun z ↦ ContinuousLinearMap.complexAntilinearPartL
          (fderiv ℝ (taylorExtension N f) z)) z‖ ≤
        C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1) := by
  set e := complexEuclideanEquivRealProd ι'
  have hf1 : ContDiff ℝ (N + 1) f := hf.of_le (by norm_cast; omega)
  set re : EuclideanSpace ℂ ι' →L[ℝ] EuclideanSpace ℝ ι' := .fst ℝ _ _ ∘L e.toContinuousLinearMap
  set im : EuclideanSpace ℂ ι' →L[ℝ] EuclideanSpace ℝ ι' := .snd ℝ _ _ ∘L e.toContinuousLinearMap
  -- `A L` is the map `v ↦ c • (L (re v) - i • L (im v))`.
  set A : (EuclideanSpace ℝ ι' →L[ℝ] W) →L[ℝ] EuclideanSpace ℂ ι' →L[ℝ] W :=
    ((2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial) • ((ContinuousLinearMap.compL ℝ _ _ W).flip re -
      Complex.I • (ContinuousLinearMap.compL ℝ _ _ W).flip im)
  -- `Φ M` is `M` with its first argument split off and moved to the values.
  set Φ := (ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ ι')
      (EuclideanSpace ℝ ι') W).toContinuousLinearMap ∘L
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (N + 1) ↦ EuclideanSpace ℝ ι')
      W).toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ (M) : ‖Φ M‖ ≤ ‖M‖ :=
    (ContinuousLinearMap.norm_flipMultilinear_le _).trans M.curryLeft_norm.le
  set D := iteratedFDeriv ℝ (N + 1) f
  have hD : Differentiable ℝ D := hf.differentiable_iteratedFDeriv (by norm_cast; omega)
  have hQ : (fun z ↦ ContinuousLinearMap.complexAntilinearPartL
      (fderiv ℝ (taylorExtension N f) z)) = fun z ↦ A (Φ (D (re z)) fun _ ↦ im z) := by
    funext z
    rw [complexAntilinearPartL_fderiv_taylorExtension hf1]
    ext1 v
    simp [A, Φ, re, im, D, e]
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hf1.continuous_iteratedFDeriv le_rfl).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn ((hf.iteratedFDeriv_right (i := N + 1)
    (m := 1) (le_of_eq (by push_cast; ring))).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨‖A‖ * (max M₂ 0 * ‖re‖ + N * (max M₁ 0 * ‖im‖)), fun z hz hy ↦ ?_⟩
  have hR : HasFDerivAt (fun z ↦ Φ (D (re z))) (Φ ∘L (fderiv ℝ D (re z) ∘L re)) z :=
    Φ.hasFDerivAt.comp z ((hD (re z)).hasFDerivAt.comp z re.hasFDerivAt)
  have hQd : DifferentiableAt ℝ (fun z ↦ Φ (D (re z)) fun _ ↦ im z) z :=
    (hR.continuousMultilinearMap_apply fun _ ↦ im.hasFDerivAt).differentiableAt
  have hA := A.hasFDerivAt.comp z hQd.hasFDerivAt
  simp only [Function.comp_def] at hA
  rw [hQ, hA.fderiv]
  refine (A.opNorm_comp_le _).trans ?_
  have hb := hR.norm_fderiv_continuousMultilinearMap_apply_le im.hasFDerivAt
  have h2 : ‖Φ (D (re z))‖ ≤ max M₁ 0 := (hΦ _).trans ((hM₁ _ hz).trans (le_max_left _ _))
  have him : im z = (e z).2 := by simp [im]
  have h3 : ‖im z‖ ^ N ≤ ‖im z‖ ^ (N - 1) := pow_le_pow_of_le_one (norm_nonneg _) hy (by omega)
  rw [← him, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg A)
  refine le_of_le_of_eq (b := max M₂ 0 * ‖re‖ * ‖im z‖ ^ (N - 1) +
    N * (max M₁ 0 * ‖im z‖ ^ (N - 1) * ‖im‖)) ?_ (by ring)
  gcongr ?_ * ?_ + _ * (?_ * _ * _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [mul_assoc]
    exact (hΦ _).trans <| (fderiv ℝ D (re z)).le_of_opNorm_le_of_le
      ((hM₂ _ hz).trans (le_max_left _ _)) (re.le_opNorm h)

open Metric Set in
/-- A map `g : ℝⁿ → W` that is smooth on an open set `U ∋ x₀` agrees on a ball around `x₀` with
a globally smooth map `f`, whose truncated Taylor extension of order `N` satisfies, at the points
`z = x + i y` with `x` in that ball, `‖∂̄ (taylorExtension N f) z‖ ≤ C * ‖y‖ ^ N`, and, when
moreover `‖y‖ ≤ 1`, the bound `C * ‖y‖ ^ (N - 1)` on the derivative of `∂̄`, taken in the bundled
form `w ↦ complexAntilinearPartL (fderiv ℝ (taylorExtension N f) w)`. -/
theorem exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le {N : ℕ}
    {g : EuclideanSpace ℝ ι' → W} {U : Set (EuclideanSpace ℝ ι')} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {x₀ : EuclideanSpace ℝ ι'} (hx₀ : x₀ ∈ U) :
    ∃ (f : EuclideanSpace ℝ ι' → W) (δ C : ℝ), 0 < δ ∧ ContDiff ℝ ∞ f ∧ EqOn f g (ball x₀ δ) ∧
      ∀ z, (complexEuclideanEquivRealProd ι' z).1 ∈ ball x₀ δ →
        ‖conjWirtingerDeriv (taylorExtension N f) z‖ ≤
          C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N ∧
        (‖(complexEuclideanEquivRealProd ι' z).2‖ ≤ 1 →
          ‖fderiv ℝ (fun w ↦ ContinuousLinearMap.complexAntilinearPartL
            (fderiv ℝ (taylorExtension N f) w)) z‖ ≤
            C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1)) := by
  obtain ⟨f, hf, -, hfg⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional (n := ⊤) hg (hU.mem_nhds hx₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hfg
  have hfN : ∀ n : ℕ, ContDiff ℝ n f := fun n ↦ hf.of_le (mod_cast le_top)
  -- The bounds hold over the compact ball of radius `δ / 2`.
  obtain ⟨C₁, hC₁⟩ := norm_conjWirtingerDeriv_taylorExtension_le (N := N)
    (by exact_mod_cast hfN (N + 1)) (isCompact_closedBall x₀ (δ / 2))
  obtain ⟨C₂, hC₂⟩ := norm_fderiv_complexAntilinearPartL_fderiv_taylorExtension_le (N := N)
    (by exact_mod_cast hfN (N + 2)) (isCompact_closedBall x₀ (δ / 2))
  refine ⟨f, δ / 2, max C₁ C₂, by positivity, hf,
    fun y hy ↦ hball (ball_subset_ball (by linarith) hy), fun z hz ↦ ⟨?_, fun hz1 ↦ ?_⟩⟩
  · refine (hC₁ z (ball_subset_closedBall hz)).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (hC₂ z (ball_subset_closedBall hz) hz1).trans ?_
    gcongr
    exact le_max_right _ _

end SymplecticGeometry

end
