/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace

/-!
# The Siegel upper half space

Tau Ceti's `TauCeti.SiegelUpperHalfSpace g` is the set of complex symmetric `g × g` matrices whose
imaginary part is positive definite, with the subspace topology. This file adds what the library
needs of it beyond Tau Ceti.

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.homeomorphUpperHalfPlane`: in genus one, the homeomorphism with
  Mathlib's `UpperHalfPlane`, whose underlying equivalence is the inverse of Tau Ceti's
  `TauCeti.siegelUpperHalfSpaceOneEquiv`.

Tau Ceti's `TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_upperEntries`, in its
`SiegelUpperHalfSpace/Manifold.lean`, identifies the space with an open subset of the
upper-triangular entries of the symmetric matrices.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Complex Matrix Topology

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The Siegel upper half space is inhabited by its base point `i𝟙`. -/
instance : Inhabited (SiegelUpperHalfSpace g) := ⟨basePoint⟩

/-! ### Genus one: the upper half plane -/

/-- In genus one, the Siegel upper half space is homeomorphic to the upper half plane, by the
only entry of its matrices. -/
def homeomorphUpperHalfPlane : SiegelUpperHalfSpace 1 ≃ₜ UpperHalfPlane where
  toEquiv := siegelUpperHalfSpaceOneEquiv.symm
  continuous_toFun := UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 <| by
    simpa [Function.comp_def] using continuous_subtypeVal.matrix_elem 0 0
  continuous_invFun := continuous_induced_rng.2 <| continuous_matrix fun i j ↦ by
    simpa [Function.comp_def] using UpperHalfPlane.continuous_coe

@[simp]
theorem toEquiv_homeomorphUpperHalfPlane :
    homeomorphUpperHalfPlane.toEquiv = siegelUpperHalfSpaceOneEquiv.symm := by
  ext
  rfl

@[simp]
theorem coe_homeomorphUpperHalfPlane :
    ⇑homeomorphUpperHalfPlane = ⇑siegelUpperHalfSpaceOneEquiv.symm :=
  (rfl)

@[simp]
theorem coe_homeomorphUpperHalfPlane_symm :
    ⇑homeomorphUpperHalfPlane.symm = ⇑siegelUpperHalfSpaceOneEquiv :=
  (rfl)

@[simp]
theorem homeomorphUpperHalfPlane_basePoint :
    homeomorphUpperHalfPlane (basePoint : SiegelUpperHalfSpace 1) = UpperHalfPlane.I := by
  ext
  simp [UpperHalfPlane.coe_I]

end TauCeti.SiegelUpperHalfSpace

end
