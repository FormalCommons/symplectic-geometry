/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# The Siegel upper half space in the symmetric matrices

Tau Ceti's `TauCeti.SiegelUpperHalfSpace g` is the set of complex symmetric `g × g` matrices whose
imaginary part is positive definite, with the subspace topology. This file adds what the library
needs of it beyond Tau Ceti.

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.toSymm`: the inclusion into the complex symmetric matrices.
* `TauCeti.SiegelUpperHalfSpace.homeomorphUpperHalfPlane`: in genus one, the homeomorphism with
  Mathlib's `UpperHalfPlane`, whose underlying equivalence is the inverse of Tau Ceti's
  `TauCeti.siegelUpperHalfSpaceOneEquiv`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_toSymm`: the Siegel upper half space is
  homeomorphic to an open subset of the complex symmetric matrices; hence it is locally compact.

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

/-! ### The Siegel upper half space in the symmetric matrices -/

/-- The inclusion of the Siegel upper half space into the complex symmetric matrices. -/
def toSymm (Z : SiegelUpperHalfSpace g) : {Z : Matrix (Fin g) (Fin g) ℂ // Z.IsSymm} :=
  ⟨Z, transpose_eq Z.property⟩

@[simp]
theorem coe_toSymm (Z : SiegelUpperHalfSpace g) :
    (toSymm Z : Matrix (Fin g) (Fin g) ℂ) = Z :=
  (rfl)

theorem toSymm_injective : Function.Injective (toSymm : SiegelUpperHalfSpace g → _) :=
  fun Z W h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- The image of the Siegel upper half space in the complex symmetric matrices consists of the
matrices with positive definite imaginary part. -/
theorem range_toSymm :
    Set.range (toSymm : SiegelUpperHalfSpace g → _) =
      {Z : {Z : Matrix (Fin g) (Fin g) ℂ // Z.IsSymm} |
        ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im).PosDef} := by
  ext ⟨Z, hZ⟩
  exact ⟨fun ⟨W, hW⟩ ↦ hW ▸ posDef_im W.property,
    fun h ↦ ⟨⟨Z, mem_siegelUpperHalfSpace_iff.2 ⟨hZ.eq, h⟩⟩, rfl⟩⟩

theorem isEmbedding_toSymm : IsEmbedding (toSymm : SiegelUpperHalfSpace g → _) :=
  .of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal IsEmbedding.subtypeVal

/-- The Siegel upper half space is homeomorphic, by its inclusion, to an open subset of the
complex symmetric matrices. -/
theorem isOpenEmbedding_toSymm : IsOpenEmbedding (toSymm : SiegelUpperHalfSpace g → _) := by
  refine ⟨isEmbedding_toSymm, range_toSymm.symm ▸ ?_⟩
  -- The imaginary part, as a self-adjoint real matrix, is continuous, and the positive definite
  -- self-adjoint matrices are open.
  let f : {Z : Matrix (Fin g) (Fin g) ℂ // Z.IsSymm} → selfAdjoint (Matrix (Fin g) (Fin g) ℝ) :=
    fun Z ↦ ⟨(Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im,
      selfAdjoint.mem_iff.2 (isHermitian_iff_isSymm.2 (Z.property.map _))⟩
  have hf : Continuous f :=
    (continuous_subtypeVal.matrix_map Complex.continuous_im).subtype_mk _
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf

/-- The Siegel upper half space is locally compact: it is homeomorphic to an open subset of the
complex symmetric matrices, a closed subset of the finite-dimensional space of complex
matrices. -/
instance : LocallyCompactSpace (SiegelUpperHalfSpace g) :=
  haveI : LocallyCompactSpace {Z : Matrix (Fin g) (Fin g) ℂ // Z.IsSymm} :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).locallyCompactSpace
  isOpenEmbedding_toSymm.locallyCompactSpace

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
