/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Derivatives of a local left inverse in one variable

Let `f : 𝕂 → 𝕂`, over `𝕂 = ℝ` or `ℂ`, be `Cⁿ` at `a`, `n ≠ 0`, with `f' a ≠ 0`, and let `g` be a
local left inverse of `f` at `a`: `g (f x) = x` for `x` near `a`.

* `ContDiffAt.hasStrictDerivAt_to_local_left_inverse`: `g` has the strict derivative
  `(f' a)⁻¹` at `f a`, by Mathlib's `HasStrictDerivAt.to_local_left_inverse`.
* `ContDiffAt.deriv_to_local_left_inverse`: `g' (f a) = (f' a)⁻¹`.
* `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`: for `n = 2`, `g'' (f a) = -f'' a / f' a ³`.
  The map `g` is `C²` at `f a` by `ContDiffAt.to_local_left_inverse`, and differentiating
  `g ∘ f = id` twice by the chain rule `iteratedDeriv_comp_two` gives
  `g'' (f a) f' a ² + g' (f a) f'' a = 0`.
-/

public section

open Filter Topology

variable {𝕂 : Type*} [RCLike 𝕂] {f g : 𝕂 → 𝕂} {a : 𝕂}

/-- The strict derivative of a local left inverse `g` of a function `f : 𝕂 → 𝕂` that is `Cⁿ` at
`a`, `n ≠ 0`, with `f' a ≠ 0`: `g` has the strict derivative `(f' a)⁻¹` at `f a`. -/
theorem ContDiffAt.hasStrictDerivAt_to_local_left_inverse {n : WithTop ℕ∞}
    (hf : ContDiffAt 𝕂 n f a) (hn : n ≠ 0) (hf' : deriv f a ≠ 0)
    (hg : ∀ᶠ x in 𝓝 a, g (f x) = x) : HasStrictDerivAt g (deriv f a)⁻¹ (f a) :=
  (hf.hasStrictDerivAt_deriv hn).to_local_left_inverse hf' hg

/-- The derivative of a local left inverse `g` of a function `f : 𝕂 → 𝕂` that is `Cⁿ` at `a`,
`n ≠ 0`, with `f' a ≠ 0`: `g' (f a) = (f' a)⁻¹`. -/
theorem ContDiffAt.deriv_to_local_left_inverse {n : WithTop ℕ∞} (hf : ContDiffAt 𝕂 n f a)
    (hn : n ≠ 0) (hf' : deriv f a ≠ 0) (hg : ∀ᶠ x in 𝓝 a, g (f x) = x) :
    deriv g (f a) = (deriv f a)⁻¹ :=
  (hf.hasStrictDerivAt_to_local_left_inverse hn hf' hg).hasDerivAt.deriv

/-- The second derivative of a local left inverse `g` of a function `f : 𝕂 → 𝕂` that is `C²` at
`a` with `f' a ≠ 0`: `g'' (f a) = -f'' a / f' a ³`. -/
theorem ContDiffAt.iteratedDeriv_two_to_local_left_inverse (hf : ContDiffAt 𝕂 2 f a)
    (hf' : deriv f a ≠ 0) (hg : ∀ᶠ x in 𝓝 a, g (f x) = x) :
    iteratedDeriv 2 g (f a) = -iteratedDeriv 2 f a / deriv f a ^ 3 := by
  have hid : g ∘ f =ᶠ[𝓝 a] id := hg
  have h₂ := iteratedDeriv_comp_two (hf.to_local_left_inverse
    ((hf.differentiableAt two_ne_zero).hasDerivAt.hasFDerivAt_equiv hf') two_ne_zero hg) hf
  have h₀ : iteratedDeriv 2 (id : 𝕂 → 𝕂) a = 0 := by simp [iteratedDeriv_succ]
  rw [hid.iteratedDeriv_eq 2, hf.deriv_to_local_left_inverse two_ne_zero hf' hg, h₀] at h₂
  rw [eq_div_iff (pow_ne_zero 3 hf')]
  field_simp at h₂
  linear_combination -h₂
