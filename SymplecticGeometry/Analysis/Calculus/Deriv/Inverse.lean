/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivatives of a local left inverse in one variable

Let `f : 𝕂 → 𝕂`, over `𝕂 = ℝ` or `ℂ`, be `Cⁿ` at `a` with `f' a ≠ 0`, and let `g` be a local left
inverse of `f` at `a`: `g (f x) = x` for `x` near `a`.

* `ContDiffAt.of_local_left_inverse`: `g` is `Cⁿ` at `f a`. It agrees near `f a` with the local
  inverse of Mathlib's inverse function theorem (`ContDiffAt.to_localInverse`), by
  `HasStrictFDerivAt.localInverse_unique`.
* `iteratedDeriv_two_of_local_left_inverse`: for `n = 2`, `g'' (f a) = -f'' a / f' a ³`.
  Differentiating `g ∘ f = id` twice by the chain rule `iteratedDeriv_comp_two` gives
  `g'' (f a) f' a ² + g' (f a) f'' a = 0`, and `g' (f a) = 1 / f' a` by Mathlib's
  `HasStrictDerivAt.to_local_left_inverse`.
-/

public section

open Filter Topology

variable {𝕂 : Type*} [RCLike 𝕂] {f g : 𝕂 → 𝕂} {a : 𝕂}

/-- A local left inverse `g` of a function `f : 𝕂 → 𝕂` that is `Cⁿ` at `a`, `n ≠ 0`, with
`f' a ≠ 0` is `Cⁿ` at `f a`. -/
theorem ContDiffAt.of_local_left_inverse {n : WithTop ℕ∞} (hf : ContDiffAt 𝕂 n f a)
    (hf' : deriv f a ≠ 0) (hn : n ≠ 0) (hg : ∀ᶠ x in 𝓝 a, g (f x) = x) :
    ContDiffAt 𝕂 n g (f a) := by
  have hs := (hf.hasStrictDerivAt (hf.differentiableAt hn).hasDerivAt hn).hasStrictFDerivAt_equiv
    hf'
  exact (hf.to_localInverse hs.hasFDerivAt hn).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt hs.hasFDerivAt hn).localInverse_unique hg)

/-- The second derivative of a local left inverse `g` of a function `f : 𝕂 → 𝕂` that is `C²` at
`a` with `f' a ≠ 0`: `g'' (f a) = -f'' a / f' a ³`. -/
theorem iteratedDeriv_two_of_local_left_inverse (hf : ContDiffAt 𝕂 2 f a)
    (hf' : deriv f a ≠ 0) (hg : ∀ᶠ x in 𝓝 a, g (f x) = x) :
    iteratedDeriv 2 g (f a) = -iteratedDeriv 2 f a / deriv f a ^ 3 := by
  have hd : deriv g (f a) = (deriv f a)⁻¹ :=
    (HasStrictDerivAt.to_local_left_inverse (hf.hasStrictDerivAt
      (hf.differentiableAt two_ne_zero).hasDerivAt two_ne_zero) hf' hg).hasDerivAt.deriv
  have hid : g ∘ f =ᶠ[𝓝 a] id := hg
  have h₂ := iteratedDeriv_comp_two (hf.of_local_left_inverse hf' two_ne_zero hg) hf
  have h₀ : iteratedDeriv 2 (id : 𝕂 → 𝕂) a = 0 := by simp [iteratedDeriv_succ]
  rw [hid.iteratedDeriv_eq 2, hd, h₀] at h₂
  rw [eq_div_iff (pow_ne_zero 3 hf')]
  field_simp at h₂
  linear_combination -h₂
