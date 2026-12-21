/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Manifold.InvarianceOfDomain

/-!
# The dimension of the model of a charted space

An open partial homeomorphism between two spaces charted on real models with corners, over
finite-dimensional normed spaces, forces the two model spaces to have the same dimension as soon
as its source is nonempty (`OpenPartialHomeomorph.finrank_eq_of_chartedSpace`). The models may
have boundary or corners, and no smooth structure is involved.

The proof restricts the open partial homeomorphism to a homeomorphism between its source and its
target, which are open and so charted on the same models, and applies Tau Ceti's invariance of
dimension for homeomorphic charted spaces, `Homeomorph.finrank_eq_of_chartedSpace`.
-/

public section

open Module

namespace OpenPartialHomeomorph

/-- **Invariance of dimension for open partial homeomorphisms.** An open partial homeomorphism
with nonempty source between spaces charted on real models with corners `I` and `I'`, over
finite-dimensional normed spaces `E` and `E'`, forces `finrank ℝ E = finrank ℝ E'`. -/
theorem finrank_eq_of_chartedSpace {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (e : OpenPartialHomeomorph M N)
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (he : e.source.Nonempty) :
    finrank ℝ E = finrank ℝ E' := by
  let U : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
  let V : TopologicalSpace.Opens N := ⟨e.target, e.open_target⟩
  have : Nonempty U := he.to_subtype
  let Φ : U ≃ₜ V := e.toHomeomorphSourceTarget
  exact Φ.finrank_eq_of_chartedSpace I I'

end OpenPartialHomeomorph

end
