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
* `Module.End.isCompl_spectralSubspace_re_neg_re_pos`: the two half-plane spectral subspaces are
  complementary.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 4 (hyperbolic linear systems).
-/

public section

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

end Module.End
