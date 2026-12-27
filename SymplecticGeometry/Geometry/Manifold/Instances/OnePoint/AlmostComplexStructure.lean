/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The almost complex structure of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is a complex curve, with Tau Ceti's charts, so Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` gives it an almost complex structure on
the underlying real surface, multiplication by `i` on every tangent plane. This file names it:

* `OnePoint.almostComplexStructure`: the reducible abbreviation
  `SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)`, so that the lemmas of Tau Ceti
  about `ofComplexManifold` apply to it as they are;
* `OnePoint.almostComplexStructure_def`, which unfolds it, and
  `OnePoint.almostComplexStructure_apply`: it is multiplication by `i`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1.5.
-/

public section

open TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace OnePoint

/-- The standard almost complex structure of the Riemann sphere `OnePoint ℂ`: that of its complex
manifold structure, multiplication by `i` on every tangent plane, as a smooth almost complex
structure of the underlying real surface. -/
noncomputable abbrev almostComplexStructure : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
  SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)

theorem almostComplexStructure_def :
    almostComplexStructure = SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) :=
  (rfl)

/-- The standard almost complex structure of the Riemann sphere is multiplication by `i` on every
tangent plane. -/
theorem almostComplexStructure_apply (x : OnePoint ℂ) (v : ℂ) :
    almostComplexStructure x v = Complex.I • v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply x v

end OnePoint

end
