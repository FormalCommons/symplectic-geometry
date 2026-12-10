/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Analysis.Calculus.Morse.NormSq

/-!
# The quadratic model of a Morse critical point, on a manifold

On a product `E × F` of real inner product spaces, with its self-model, the function
`q (u, v) = -‖u‖ ^ 2 + ‖v‖ ^ 2` is the normal form of a nondegenerate critical point of index
`dim E` given by the Morse lemma. This file reads Tau Ceti's facts about `q` as a function on a
normed space, from `TauCeti.Analysis.Calculus.Morse.NormSq`, as facts about a function on a
manifold.

* `SymplecticGeometry.criticalPoints_neg_norm_sq_add_norm_sq`: the origin is the only critical
  point of `q`, from Tau Ceti's `TauCeti.fderiv_neg_norm_sq_add_norm_sq_eq_zero_iff`.
* `SymplecticGeometry.isMorse_neg_norm_sq_add_norm_sq`: for `E` and `F` finite-dimensional, `q`
  is a Morse function, since its only critical point is nondegenerate
  (`TauCeti.isNondegenerateCriticalPoint_neg_norm_sq_add_norm_sq`).

The Morse index of `q` at the origin is Tau Ceti's `TauCeti.morseIndex_neg_norm_sq_add_norm_sq`,
read on the manifold by `TauCeti.manifoldMorseIndex_modelSpace`.

## Implementation notes

Tau Ceti proves both facts, with the same proofs, in its example module
`TauCeti.Geometry.Manifold.Morse.Examples.Saddle`, which illustrates its API and which library
files do not import. The proofs here follow those of that module. They are in the namespace
`SymplecticGeometry`, since that module declares them in `TauCeti` under the same names.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §2, Lemma 2.2 (the Morse lemma), whose normal form this model is.
-/

public section

open Set
open scoped ContDiff Manifold

namespace SymplecticGeometry

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The origin is the only critical point of the quadratic model `(u, v) ↦ -‖u‖ ^ 2 + ‖v‖ ^ 2`
on `E × F`. -/
@[simp]
theorem criticalPoints_neg_norm_sq_add_norm_sq :
    criticalPoints 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) = {0} := by
  ext p
  rw [mem_criticalPoints_iff_fderiv_eq_zero, fderiv_neg_norm_sq_add_norm_sq_eq_zero_iff,
    mem_singleton_iff]

/-- For finite-dimensional `E` and `F`, the quadratic model `(u, v) ↦ -‖u‖ ^ 2 + ‖v‖ ^ 2` on
`E × F` is a Morse function: it is smooth, and its only critical point, the origin, is
nondegenerate. -/
theorem isMorse_neg_norm_sq_add_norm_sq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    IsMorse 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  refine isMorse_modelSpace_iff.2 ⟨((contDiff_norm_sq ℝ).comp contDiff_fst).neg.add
    ((contDiff_norm_sq ℝ).comp contDiff_snd), hasNondegenerateCriticalPointsOn_iff.2
      fun p _ hp ↦ ?_⟩
  rw [fderiv_neg_norm_sq_add_norm_sq_eq_zero_iff.1 hp]
  exact isNondegenerateCriticalPoint_neg_norm_sq_add_norm_sq

end SymplecticGeometry

end
