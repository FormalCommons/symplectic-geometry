/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder

/-!
# The strata of codimension one of the cell of a simplex along an assignment

Let `τ` be a triangulation of an MF-set `Y` and `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`. For an index `i` of `Y` and a simplex `σ` of the triangulation of
`τ.cell i` with at least two vertices, the strata of codimension one of `S.cell (a.idx i σ)` are
indexed by the vertices of `σ`
(`SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.codimOneEquiv`): the identification
`a.iso i σ` of the standard simplex on the vertices of `σ` with that cell maps the face opposite
to a vertex `v` to a stratum of codimension one, and every such stratum arises once.

The faces of `S.cell (a.idx i σ)` are read, in the compatibilities of `a` and in the maps of
families along `a` (`SymplecticGeometry.MFSet.Family.HomAlong`), through strata `t` of the face of
the cylinder on `τ.cell i` at `σ × {1}` with `t.val = ρ × {1}`. The stratum of `v` is the image of
such a `t` under `PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` exactly when `ρ` has the vertices
of `σ` other than `v`. This is how the boundary of the generator of `σ` in the chains of `S`, a sum
over the strata of codimension one of its cell, is a sum over the faces of `σ` with one vertex
fewer, as in the simplicial boundary.

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.codimOneEquiv`: the vertices of `σ`
  correspond to the strata of codimension one of `S.cell (a.idx i σ)`.

## Main results

* The vertex of a stratum of codimension one is the one whose opposite face maps to it:
`SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.stdSimplexFacet_codimOneEquiv_symm_apply`
* `SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.coe_codimOneEquiv_apply_eq_idxIso_iff`:
  the stratum of `v` is the image of `t` with `t.val = ρ × {1}` exactly when `ρ` has the vertices
  of `σ` other than `v`.
* `SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.exists_coe_codimOneEquiv_apply`:
  the stratum of each vertex is such an image.
* `SymplecticGeometry.MFSet.Triangulation.SimplexAssignment.coe_eq_erase_codimOneEquiv_symm_apply`:
  the vertex of a stratum of codimension one is the vertex of `σ` that its face misses.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

universe u

namespace MFSet

open PLCell PLCell.CylinderIdx

variable {Y S : MFSet.{u}} {τ : Y.Triangulation}

namespace Triangulation.SimplexAssignment

variable (a : τ.SimplexAssignment S) (i : Y.ι) (σ : Face (τ.cell i).triangulation.K)
  [Nontrivial σ.val]

/-- **The strata of codimension one of the cell of a simplex along an assignment**: for a simplex
`σ` of the triangulation of `τ.cell i` with at least two vertices, the vertex `v` of `σ` goes to
the image under `a.iso i σ` of the face of the standard simplex on the vertices of `σ` opposite to
`v`, a stratum of codimension one of `S.cell (a.idx i σ)`. -/
def codimOneEquiv :
    σ.val ≃ {s : (S.cell (a.idx i σ)).Idx //
      (S.cell (a.idx i σ)).dim ⊤ = (S.cell (a.idx i σ)).dim s + 1} :=
  (stdSimplexFacetEquiv σ.val).trans (a.iso i σ).codimOneEquiv

/-- `codimOneEquiv` is the correspondence of vertices of the standard simplex with its strata of
codimension one, followed by the one that `a.iso i σ` gives between strata of codimension one.
Through it `simp` proves `coe_codimOneEquiv_apply` and
`stdSimplexFacet_codimOneEquiv_symm_apply`. -/
@[simp]
theorem codimOneEquiv_eq :
    a.codimOneEquiv i σ = (stdSimplexFacetEquiv σ.val).trans (a.iso i σ).codimOneEquiv :=
  (rfl)

/-- The stratum of a vertex `v` of `σ` is the image under `a.iso i σ` of the face of the standard
simplex opposite to `v`. -/
theorem coe_codimOneEquiv_apply (v : σ.val) :
    (a.codimOneEquiv i σ v).val = (a.iso i σ).idxIso (stdSimplexFacet v) :=
  (Iso.coe_codimOneEquiv_apply _ _).trans
    (congrArg (a.iso i σ).idxIso (coe_stdSimplexFacetEquiv_apply v))

/-- The inverse of `codimOneEquiv` sends a stratum `s` of codimension one of `S.cell (a.idx i σ)`
to the vertex of `σ` whose opposite face of the standard simplex is the preimage of `s` under
`a.iso i σ`. -/
theorem stdSimplexFacet_codimOneEquiv_symm_apply
    (s : {s : (S.cell (a.idx i σ)).Idx //
      (S.cell (a.idx i σ)).dim ⊤ = (S.cell (a.idx i σ)).dim s + 1}) :
    stdSimplexFacet ((a.codimOneEquiv i σ).symm s) = (a.iso i σ).idxIso.symm s.val := by
  rw [← (a.iso i σ).idxIso.symm_apply_apply (stdSimplexFacet _), ← coe_codimOneEquiv_apply,
    Equiv.apply_symm_apply]

example (v : σ.val) :
    (a.codimOneEquiv i σ v).val = (a.iso i σ).idxIso (stdSimplexFacet v) := by
  simp

example (s : {s : (S.cell (a.idx i σ)).Idx //
      (S.cell (a.idx i σ)).dim ⊤ = (S.cell (a.idx i σ)).dim s + 1}) :
    stdSimplexFacet ((a.codimOneEquiv i σ).symm s) = (a.iso i σ).idxIso.symm s.val := by
  simp

variable {a i σ}

/-- For a stratum `t = ρ × {1}` of the face of the cylinder on `τ.cell i` at `σ × {1}`, the
stratum of a vertex `v` of `σ` is the image of `t` under
`PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` exactly when `ρ` has the vertices of `σ` other
than `v`. -/
theorem coe_codimOneEquiv_apply_eq_idxIso_iff
    {t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx}
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ) {v : σ.val} :
    (a.codimOneEquiv i σ v).val = (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t ↔
      ρ.val = σ.val.erase v.val := by
  rw [coe_codimOneEquiv_apply, comp_idxIso, OrderIso.trans_apply,
    (a.iso i σ).idxIso.injective.eq_iff, eq_comm]
  exact cylinderFaceAtOneIso_idxIso_eq_stdSimplexFacet_iff ht

/-- The stratum of a vertex `v` of `σ` is the image under
`PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` of a stratum `t = ρ × {1}` of the face of the cylinder
on `τ.cell i` at `σ × {1}`, for a face `ρ` with the vertices of `σ` other than `v`. -/
theorem exists_coe_codimOneEquiv_apply (v : σ.val) :
    ∃ (t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx)
      (ρ : Face (τ.cell i).triangulation.K), t.val = atOne ρ ∧ ρ.val = σ.val.erase v.val ∧
        (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t = (a.codimOneEquiv i σ v).val :=
  let ⟨ρ, ht, hρ⟩ := exists_coe_cylinderFaceAtOneIso_idxIso_symm_stdSimplexFacet v
  ⟨_, ρ, ht, hρ, ((coe_codimOneEquiv_apply_eq_idxIso_iff ht).mpr hρ).symm⟩

/-- The vertex of `σ` that the inverse of `codimOneEquiv` gives a stratum `s` of codimension one
of `S.cell (a.idx i σ)` is the one that `ρ` misses, for `s` the image under
`PLCell.cylinderFaceAtOneIso σ ≫ a.iso i σ` of a stratum `t = ρ × {1}`: `ρ` has the other
vertices of `σ`. -/
theorem coe_eq_erase_codimOneEquiv_symm_apply
    (s : {s : (S.cell (a.idx i σ)).Idx //
      (S.cell (a.idx i σ)).dim ⊤ = (S.cell (a.idx i σ)).dim s + 1})
    {t : ((τ.cell i).cylinder.face (atOne σ : (τ.cell i).CylinderIdx)).Idx}
    {ρ : Face (τ.cell i).triangulation.K} (ht : t.val = atOne ρ)
    (hts : (cylinderFaceAtOneIso σ ≫ a.iso i σ).idxIso t = s.val) :
    ρ.val = σ.val.erase ((a.codimOneEquiv i σ).symm s).val :=
  (coe_codimOneEquiv_apply_eq_idxIso_iff ht).mp (by rw [Equiv.apply_symm_apply, hts])

end Triangulation.SimplexAssignment

end MFSet

end SymplecticGeometry

end
