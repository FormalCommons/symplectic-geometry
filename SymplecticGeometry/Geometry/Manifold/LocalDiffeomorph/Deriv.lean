/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The inverse function theorem in one variable, at a point

A function `g : 𝕂 → 𝕂` that is `C^n`, `1 ≤ n`, on an open neighbourhood of `a` and has a
nonzero derivative at `a` is a `C^n` local diffeomorphism at `a`
(`HasDerivAt.isLocalDiffeomorphAt`). Its differential at `a` is multiplication by the
derivative, a continuous linear equivalence of `𝕂`, so Tau Ceti's inverse function theorem
`TauCeti.isLocalDiffeomorphAt_of_fderiv_eq` applies.

This is the pointwise form of Tau Ceti's `TauCeti.isLocalDiffeomorph_of_deriv_ne_zero`
(`TauCeti/Geometry/Manifold/LocalDiffeomorph/Deriv.lean`), which asks for `g` to be `C^n`
everywhere with a derivative that vanishes nowhere; the proof follows that one.
-/

public section

open scoped Manifold ContDiff

variable {𝕂 : Type*} [RCLike 𝕂] {n : WithTop ℕ∞} {g : 𝕂 → 𝕂} {g' a : 𝕂} {s : Set 𝕂}

/-- **The inverse function theorem in one variable, at a point**: a function `g : 𝕂 → 𝕂` that is
`C^n`, `1 ≤ n`, on an open set containing `a`, and whose derivative at `a` is nonzero, is a `C^n`
local diffeomorphism at `a`. -/
theorem HasDerivAt.isLocalDiffeomorphAt (hg : ContDiffOn 𝕂 n g s) (hs : IsOpen s) (ha : a ∈ s)
    (hn : 1 ≤ n) (hd : HasDerivAt g g' a) (h0 : g' ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(𝕂) 𝓘(𝕂) n g a := by
  refine TauCeti.isLocalDiffeomorphAt_of_fderiv_eq hg hs ha hn
    (e := ContinuousLinearEquiv.unitsEquivAut 𝕂 (Units.mk0 _ h0)) ?_
  rw [hd.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext_ring (by simp)

end
