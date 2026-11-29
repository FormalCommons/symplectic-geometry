/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Spectral subspaces of a hyperbolic real endomorphism

Let `f` be an endomorphism of a finite-dimensional real vector space with no eigenvalue on the
imaginary axis, in the real form used by Tau Ceti: no `ω` and `v, w`, not both zero, with
`f v = -ω • w` and `f w = ω • v`. Tau Ceti's `Module.End.re_ne_zero_of_aeval_minpoly_eq_zero`
says that the minimal polynomial of `f` then has no root on the imaginary axis. This file
deduces that the spectral subspace `Module.End.spectralSubspace` of `f` for the imaginary axis is
`⊥`, so that the spectral subspaces for the open left and right half-planes are complementary.

## Main results

* `Module.End.spectralSubspace_re_eq_zero_eq_bot`: the spectral subspace for the imaginary axis
  is `⊥`.
* `Module.End.spectralSubspace_re_eq_zero_eq_bot_iff`: conversely, if that spectral subspace is
  `⊥`, then `f` has no eigenvalue on the imaginary axis in the above real form, since `v` and `w`
  are then killed by `f² + ω²`.
* `LinearEquiv.eq_zero_of_conj_apply_eq_neg_smul_of_conj_apply_eq_smul`: conjugation by a linear
  equivalence keeps an endomorphism free of eigenvalues on the imaginary axis.
* `Module.End.isCompl_spectralSubspace_re_neg_re_pos`: the two half-plane spectral subspaces are
  complementary.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 4 (hyperbolic linear systems).
-/

public section

open Polynomial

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

/-- If no pair `v, w`, not both zero, has `f v = -ω • w` and `f w = ω • v`, then the spectral
subspaces of `f` for the open left and right half-planes are complementary. -/
theorem isCompl_spectralSubspace_re_neg_re_pos {f : Module.End ℝ E}
    (hf : ∀ (ω : ℝ) (v w : E), f v = -ω • w → f w = ω • v → v = 0 ∧ w = 0) :
    IsCompl (f.spectralSubspace {z | z.re < 0}) (f.spectralSubspace {z | 0 < z.re}) := by
  have h := f.isCompl_spectralSubspace_compl (S := {z | z.re < 0}) fun z hz => by simpa using hz
  rwa [show {z : ℂ | z.re < 0}ᶜ = {z | 0 < z.re} ∪ {z | z.re = 0} by ext; simp; grind,
    spectralSubspace_union_of_eq_bot (fun z hz => by simpa using hz)
      (spectralSubspace_re_eq_zero_eq_bot hf)] at h

/-- The spectral subspace of `f` for the imaginary axis is `⊥` if and only if no pair `v, w`, not
both zero, has `f v = -ω • w` and `f w = ω • v`. -/
theorem spectralSubspace_re_eq_zero_eq_bot_iff {f : Module.End ℝ E} :
    f.spectralSubspace {z | z.re = 0} = ⊥ ↔
      ∀ (ω : ℝ) (v w : E), f v = -ω • w → f w = ω • v → v = 0 ∧ w = 0 := by
  refine ⟨fun h ω v w hv hw => ?_, spectralSubspace_re_eq_zero_eq_bot⟩
  /- `v` and `w` are killed by `f² + ω²`, whose complex roots `± i ω` are on the imaginary
  axis. -/
  have hp : (X ^ 2 + C (ω ^ 2) : ℝ[X]) ≠ 0 := X_pow_add_C_ne_zero two_pos _
  have hpS (z : ℂ) (hz : aeval z (X ^ 2 + C (ω ^ 2) : ℝ[X]) = 0) : z ∈ {z : ℂ | z.re = 0} := by
    have hz' : z ^ 2 + (ω : ℂ) ^ 2 = 0 := by simpa using hz
    have h₁ := congrArg Complex.re hz'
    have h₂ := congrArg Complex.im hz'
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at h₁ h₂
    rw [Set.mem_ofPred_eq]
    rcases mul_eq_zero.1 (by linarith : z.re * z.im = 0) with h | h
    · exact h
    · rw [h] at h₁
      nlinarith [sq_nonneg z.re, sq_nonneg ω]
  have hker (u : E) (hu : aeval f (X ^ 2 + C (ω ^ 2) : ℝ[X]) u = 0) : u = 0 := by
    simpa [h] using ker_aeval_le_spectralSubspace hp hpS hu
  refine ⟨hker v ?_, hker w ?_⟩ <;>
    simp [sq, hv, hw, Algebra.algebraMap_eq_smul_one, smul_smul]
end Module.End

namespace LinearEquiv

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Conjugation by a linear equivalence `e` keeps an endomorphism free of eigenvalues on the
imaginary axis: if no pair `v, w`, not both zero, has `f v = -ω • w` and `f w = ω • v`, then no
such pair exists for `e ∘ f ∘ e⁻¹`. -/
theorem eq_zero_of_conj_apply_eq_neg_smul_of_conj_apply_eq_smul (e : E ≃ₗ[ℝ] F)
    {f : Module.End ℝ E} (hf : ∀ (ω : ℝ) (v w : E), f v = -ω • w → f w = ω • v → v = 0 ∧ w = 0)
    (ω : ℝ) (v w : F) (hv : e.conj f v = -ω • w) (hw : e.conj f w = ω • v) : v = 0 ∧ w = 0 := by
  have h := hf ω (e.symm v) (e.symm w)
    (e.injective (by simpa [LinearEquiv.conj_apply_apply] using hv))
    (e.injective (by simpa [LinearEquiv.conj_apply_apply] using hw))
  simpa using h

end LinearEquiv
