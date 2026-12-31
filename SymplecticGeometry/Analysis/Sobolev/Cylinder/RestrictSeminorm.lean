/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.MeasureTheory.Function.LpSpace.RestrictSeminorm
public import TauCeti.Analysis.Sobolev.Cylinder

/-!
# The `W^{1,p}` seminorm of a cylinder section on a set

For a set `s ⊆ ℝ × ℝ`, `TauCeti.CylinderSobolev.W1p.restrictSeminorm V p s` is the seminorm on
Tau Ceti's `W1p V p` that takes `ζ` to the `Lᵖ` norm on `s` of its jet `(ζ, ∂_s ζ, ∂_t ζ)`, for
`stripMeasure` restricted to `s`: the seminorm `MeasureTheory.Lp.restrictSeminorm` of the jet. It
depends only on the jet almost everywhere on `s`, and is at most the `W^{1,p}` norm.
-/

public noncomputable section

open MeasureTheory
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The `W^{1,p}` seminorm on a set `s ⊆ ℝ × ℝ`: the seminorm on `W1p V p` that takes `ζ` to the
`Lᵖ` norm on `s` of its jet `(ζ, ∂_s ζ, ∂_t ζ)`. -/
def W1p.restrictSeminorm (s : Set (ℝ × ℝ)) : Seminorm ℝ (W1p V p) :=
  (Lp.restrictSeminorm ℝ s).comp (W1p V p).subtype

variable {V p}

@[simp]
theorem W1p.restrictSeminorm_apply (s : Set (ℝ × ℝ)) (ζ : W1p V p) :
    W1p.restrictSeminorm V p s ζ = Lp.restrictSeminorm ℝ s (ζ : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- The `W^{1,p}` seminorm on `s` is the `Lᵖ` norm of the jet for `stripMeasure` restricted
to `s`. -/
theorem W1p.restrictSeminorm_eq_eLpNorm (s : Set (ℝ × ℝ)) (ζ : W1p V p) :
    W1p.restrictSeminorm V p s ζ =
      (eLpNorm (ζ : Lp (V × V × V) p stripMeasure) p (stripMeasure.restrict s)).toReal := by
  rw [W1p.restrictSeminorm_apply, Lp.restrictSeminorm_eq_eLpNorm]

/-- The `W^{1,p}` seminorm on `s` of `ζ` is the `Lᵖ` norm on `s` of any function that agrees with
the jet of `ζ` almost everywhere on `s`. -/
theorem W1p.restrictSeminorm_eq_eLpNorm_of_ae_eq {s : Set (ℝ × ℝ)} {ζ : W1p V p}
    {φ : ℝ × ℝ → V × V × V}
    (h : (ζ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure.restrict s] φ) :
    W1p.restrictSeminorm V p s ζ = (eLpNorm φ p (stripMeasure.restrict s)).toReal := by
  rw [W1p.restrictSeminorm_apply, Lp.restrictSeminorm_eq_eLpNorm_of_ae_eq ℝ h]

/-- The `W^{1,p}` seminorm on `s` depends only on the jets on `s`: two elements of `W1p V p`
whose jets agree almost everywhere on `s` have the same seminorm. -/
theorem W1p.restrictSeminorm_congr {s : Set (ℝ × ℝ)} {ζ ζ' : W1p V p}
    (h : (ζ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure.restrict s]
      (ζ' : Lp (V × V × V) p stripMeasure)) :
    W1p.restrictSeminorm V p s ζ = W1p.restrictSeminorm V p s ζ' := by
  rw [W1p.restrictSeminorm_apply, W1p.restrictSeminorm_apply, Lp.restrictSeminorm_congr ℝ h]

/-- The `W^{1,p}` seminorm on a set is at most the `W^{1,p}` norm. -/
theorem W1p.restrictSeminorm_le_norm (s : Set (ℝ × ℝ)) (ζ : W1p V p) :
    W1p.restrictSeminorm V p s ζ ≤ ‖ζ‖ := by
  rw [W1p.restrictSeminorm_apply, ← Submodule.norm_coe]
  exact Lp.restrictSeminorm_le_norm ℝ s _

end TauCeti.CylinderSobolev

end
