/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Pullback of smooth forms along a surjective submersion is injective

A smooth form on `M'` is determined by its pullback along a surjective smooth submersion
`f : M → M'` (`Manifold.IsSubmersion.mpullback_injective`): every point of `M'` is a value of `f`,
and every derivative of `f` is surjective, so Tau Ceti's
`TauCeti.SmoothForm.mpullback_injective_of_surjective` applies. This is the submersion analogue of
Tau Ceti's `TauCeti.IsLocalDiffeomorph.mpullback_injective`, and it is how uniqueness of a form on
a quotient, such as a reduced form, follows from its pullback to the level set.

The lemma is in the namespace `Manifold.IsSubmersion`, beside Tau Ceti's lemmas on pullbacks along
submersions, so that it can move to Tau Ceti unchanged.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 14 (pullbacks of differential forms).
-/

public section

noncomputable section

open scoped Manifold ContDiff

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I 1 M] [IsManifold I' 1 M'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {f : M → M'}

namespace Manifold.IsSubmersion

/-- Pullback of smooth `k`-forms along a surjective smooth submersion is injective: two smooth
forms on `M'` with the same pullback to `M` are equal. -/
theorem mpullback_injective (hf : IsSubmersion I I' ∞ f) (hsurj : Function.Surjective f) :
    Function.Injective (TauCeti.SmoothForm.mpullback (F := F) (k := k) f hf.contMDiff) :=
  TauCeti.SmoothForm.mpullback_injective_of_surjective hf.contMDiff hsurj
    (hf.surjective_mfderiv (by simp))

end Manifold.IsSubmersion

end
