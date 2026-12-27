/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Continuity of `Complex.mk`

A complex number built from real and imaginary parts that depend continuously on a parameter
depends continuously on it: `Continuous.complex_mk`, tagged `fun_prop`. It is the composition of
the continuous `Complex.equivRealProdCLM.symm` with the pair of the two parts.
-/

public section

open Complex

variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ}

/-- A complex number whose real and imaginary parts depend continuously on a parameter depends
continuously on it. -/
@[fun_prop]
theorem Continuous.complex_mk (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (⟨f x, g x⟩ : ℂ) :=
  (equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)).congr fun x ↦
    Complex.ext (by simp [equivRealProdCLM_symm_apply]) (by simp [equivRealProdCLM_symm_apply])

end
