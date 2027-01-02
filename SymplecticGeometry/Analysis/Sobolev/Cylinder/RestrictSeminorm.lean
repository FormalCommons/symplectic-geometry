/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.MeasureTheory.Function.LpSpace.RestrictSeminorm
public import TauCeti.Analysis.Sobolev.Cylinder
import SymplecticGeometry.Analysis.Sobolev.Strip.LevelSet
import TauCeti.Analysis.Sobolev.Cylinder.W1p

/-!
# The `W^{1,p}` seminorm of a cylinder section on a set

For a set `s ⊆ ℝ × ℝ`, `TauCeti.CylinderSobolev.W1p.restrictSeminorm V p s` is the seminorm on
Tau Ceti's `W1p V p` that takes `ζ` to the `Lᵖ` norm on `s` of its jet `(ζ, ∂_s ζ, ∂_t ζ)`, for
`stripMeasure` restricted to `s`: the seminorm `MeasureTheory.Lp.restrictSeminorm` of the jet. It
depends only on the jet almost everywhere on `s`, and is at most the `W^{1,p}` norm.

Two elements whose values agree almost everywhere on `s` with one function `φ`, and whose
derivatives agree almost everywhere on `s`, have the same seminorm on `s`
(`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_ae_eq`). For complete `V`, such as a
finite-dimensional one, the second condition follows from the first, by Stampacchia's theorem
(`TauCeti.StripSobolev.ae_snd_eq_of_fst_eq`), so the seminorm on `s` depends only on the values
almost everywhere on `s` (`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq`, and
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq_subtype` when the values are compared
with a function defined on `s` only).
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

/-- Two elements of `W1p V p` whose values agree almost everywhere on `s` with one function `φ`,
and whose derivatives `(∂_s, ∂_t)` agree almost everywhere on `s`, have the same `W^{1,p}`
seminorm on `s`. -/
theorem W1p.restrictSeminorm_eq_of_ae_eq {s : Set (ℝ × ℝ)} {ζ ζ' : W1p V p} {φ : ℝ × ℝ → V}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict s, ((ζ : Lp (V × V × V) p stripMeasure) q).1 = φ q)
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict s, ((ζ' : Lp (V × V × V) p stripMeasure) q).1 = φ q)
    (hd : ∀ᵐ q ∂stripMeasure.restrict s,
      ((ζ : Lp (V × V × V) p stripMeasure) q).2 = ((ζ' : Lp (V × V × V) p stripMeasure) q).2) :
    W1p.restrictSeminorm V p s ζ = W1p.restrictSeminorm V p s ζ' := by
  refine W1p.restrictSeminorm_congr ?_
  filter_upwards [hζ, hζ', hd] with q h h' hd
  exact Prod.ext (h.trans h'.symm) hd

/-- For complete `V`, two elements of `W1p V p` whose values agree almost everywhere
on `s` with one function `φ` have the same `W^{1,p}` seminorm on `s`: their derivatives then agree
almost everywhere on `s` too, by Stampacchia's theorem (`TauCeti.StripSobolev.ae_snd_eq_of_fst_eq`).
-/
theorem W1p.restrictSeminorm_eq_of_fst_ae_eq [CompleteSpace V] {s : Set (ℝ × ℝ)}
    {ζ ζ' : W1p V p} {φ : ℝ × ℝ → V}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict s, ((ζ : Lp (V × V × V) p stripMeasure) q).1 = φ q)
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict s, ((ζ' : Lp (V × V × V) p stripMeasure) q).1 = φ q) :
    W1p.restrictSeminorm V p s ζ = W1p.restrictSeminorm V p s ζ' := by
  refine W1p.restrictSeminorm_eq_of_ae_eq hζ hζ' ?_
  filter_upwards [hζ, hζ', ae_restrict_of_ae (StripSobolev.ae_snd_eq_of_fst_eq
    (W1p_le_stripW1p (V := V) (p := p) ζ.property)
    (W1p_le_stripW1p (V := V) (p := p) ζ'.property))] with q h h' hd
  exact hd (h.trans h'.symm)

/-- For complete `V`, two elements of `W1p V p` whose values agree almost everywhere on a null
measurable set `s` with one function `φ` defined on `s` only have the same `W^{1,p}` seminorm
on `s`. -/
theorem W1p.restrictSeminorm_eq_of_fst_ae_eq_subtype [CompleteSpace V] {s : Set (ℝ × ℝ)}
    (hs : NullMeasurableSet s stripMeasure) {ζ ζ' : W1p V p} {φ : ∀ q, q ∈ s → V}
    (hζ : ∀ᵐ q ∂stripMeasure.restrict s, ∀ hq : q ∈ s,
      ((ζ : Lp (V × V × V) p stripMeasure) q).1 = φ q hq)
    (hζ' : ∀ᵐ q ∂stripMeasure.restrict s, ∀ hq : q ∈ s,
      ((ζ' : Lp (V × V × V) p stripMeasure) q).1 = φ q hq) :
    W1p.restrictSeminorm V p s ζ = W1p.restrictSeminorm V p s ζ' := by
  refine W1p.restrictSeminorm_eq_of_fst_ae_eq
    (φ := fun q ↦ ((ζ : Lp (V × V × V) p stripMeasure) q).1) (ae_of_all _ fun _ ↦ rfl) ?_
  filter_upwards [hζ, hζ', ae_restrict_mem₀ hs] with q h h' hq
  exact (h' hq).trans (h hq).symm

/-- The `W^{1,p}` seminorm on a set is at most the `W^{1,p}` norm. -/
theorem W1p.restrictSeminorm_le_norm (s : Set (ℝ × ℝ)) (ζ : W1p V p) :
    W1p.restrictSeminorm V p s ζ ≤ ‖ζ‖ := by
  rw [W1p.restrictSeminorm_apply, ← Submodule.norm_coe]
  exact Lp.restrictSeminorm_le_norm ℝ s _

end TauCeti.CylinderSobolev

end
