/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# The smooth circle action on the line of the character `z ↦ zᵏ`

For an integer `k`, the circle acts on Tau Ceti's line
`TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character `z ↦ zᵏ` by
`g • w = g ^ k * w`. This file shows that this action is smooth
(`TauCeti.CharacterLine.instContMDiffSMulIdZPow`), as Tau Ceti's smooth associated bundles ask of
their model fibre. The proof follows that of Tau Ceti's `Circle.instContMDiffSMul`, with the
smooth map `g ↦ g ^ k` of the Lie group `Circle` composed before the inclusion into `ℂ`.

## Main results

* `TauCeti.CharacterLine.instContMDiffSMulIdZPow`: the circle acts smoothly on the line of the
  character `z ↦ zᵏ`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.CharacterLine

variable {k : ℤ}

attribute [local instance] finrank_real_complex_fact'

/-- The circle acts smoothly on the line of the character `z ↦ zᵏ`. -/
instance instContMDiffSMulIdZPow {n : ℕ∞ω} :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, CharacterLine (ContinuousMonoidHom.id Circle ^ k)) n Circle
      (CharacterLine (ContinuousMonoidHom.id Circle ^ k)) where
  contMDiff_smul := by
    -- The action is multiplication by the image of `g ^ k` in `ℂ`.
    have hsmul : ContDiff ℝ n
        fun p : ℂ × CharacterLine (ContinuousMonoidHom.id Circle ^ k) ↦ p.1 • p.2 :=
      contDiff_fst.smul contDiff_snd
    exact (hsmul.comp_contMDiff (((contMDiff_coe_sphere.comp
      (contMDiff_zpow (I := 𝓡 1) (G := Circle) k)).comp contMDiff_fst).prodMk_space
        contMDiff_snd)).congr
      fun p ↦ by
        rw [Function.comp_apply, smul_def_id_zpow]
        exact congrArg (· • p.2) (Circle.coe_zpow p.1 k).symm

end TauCeti.CharacterLine

end
