/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.Topology.PL.Triangulation.StdSimplex

/-!
# Standard orientations on the faces of the standard simplex

The face of the standard simplex on `ι` at a nonempty set `V` of vertices is the standard simplex
on `V`, through `SymplecticGeometry.PLCell.stdSimplexFaceIso`. This file shows that this
identification keeps the standard generators of orientations: the standard generator of the
stratum `V` of the standard simplex on `ι`, read on the face at `V` by
`PLCell.faceOrientationEquiv` and transported along `stdSimplexFaceIso V`, is the standard
generator of the greatest stratum of the standard simplex on `V`. It is the analogue, for the
standard simplex on any finite linear order, of
`SymplecticGeometry.MFSet.simplicial_faceOrientationEquiv_stdSimplexOrientation`, and its proof
follows the same steps: both sides are compared as functions on finite sets of vertices.

## Main results

* `SymplecticGeometry.PLCell.realizes_stdSimplexFaceIso`: `stdSimplexFaceIso V` is realized by the
  inclusion of the vertices of the face into `V`.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_stdSimplexFaceIso_stdSimplexOrientation`: the
  transport of the standard generator of `V` along `stdSimplexFaceIso V`.
-/

public section

noncomputable section

open CategoryTheory TauCeti.OrderedSimplicialChain

namespace SymplecticGeometry

universe u

namespace PLCell

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The map of vertices of `stdSimplexFaceIso V`: a vertex of the face of the standard simplex at
`V` is a vertex of `V`. -/
def stdSimplexFaceVertexEmb (V : (stdSimplex ι).Idx) :
    ((stdSimplex ι).face V).triangulation.ι ↪ V.val where
  toFun j := ⟨(stdSimplex ι).faceVertexEmb V j, by
    rw [faceVertexEmb_apply]
    refine PreAbstractSimplicialComplex.mem_vertices_simplex_iff.mp ?_
    rw [← stdSimplex_subcomplex]
    exact j.property⟩
  inj' _ _ h := ((stdSimplex ι).faceVertexEmb V).injective (congrArg Subtype.val h)

/-- The vertex of `V` of a vertex `j` of the face at `V` is `j`, read in the vertices of the
standard simplex. -/
@[simp]
theorem coe_stdSimplexFaceVertexEmb_apply (V : (stdSimplex ι).Idx)
    (j : ((stdSimplex ι).face V).triangulation.ι) :
    (stdSimplexFaceVertexEmb V j : ι) = (stdSimplex ι).faceVertexEmb V j :=
  (rfl)

/-- The map of vertices of `stdSimplexFaceIso V` is strictly increasing. -/
theorem strictMono_stdSimplexFaceVertexEmb (V : (stdSimplex ι).Idx) :
    StrictMono (stdSimplexFaceVertexEmb V) := fun _ _ h =>
  Subtype.coe_lt_coe.mp ((stdSimplex ι).strictMono_faceVertexEmb h)

/-- The isomorphism `stdSimplexFaceIso V` from the face of the standard simplex at `V` to the
standard simplex on `V` is realized by the inclusion of the vertices of the face into `V`. -/
theorem realizes_stdSimplexFaceIso (V : (stdSimplex ι).Idx) :
    ((stdSimplex ι).face V).triangulation.Realizes (stdSimplex V.val).triangulation
      (stdSimplexFaceVertexEmb V) (stdSimplexFaceIso V) := by
  -- `realizes_stdSimplex_map` is stated for `OrderedTriangulation.stdSimplex`, the triangulation
  -- of `stdSimplex` by definition (`stdSimplex_triangulation`).
  have hmap : (stdSimplex V.val).triangulation.Realizes (stdSimplex ι).triangulation Subtype.val
      (Convexity.StdSimplex.map (R := ℝ) Subtype.val) :=
    OrderedTriangulation.realizes_stdSimplex_map _
  refine OrderedTriangulation.Realizes.of_comp (u := (stdSimplex ι).triangulation)
    (g' := (Subtype.val : V.val → ι)) (Subtype.val_injective (p := (· ∈ V.val)))
    (f' := Convexity.StdSimplex.map (R := ℝ) Subtype.val)
    hmap ?_
  -- Pushed forward along the inclusion of `V`, the image of a point `x` of the face is `x`.
  have h : Convexity.StdSimplex.map (R := ℝ) (Subtype.val : V.val → ι) ∘ stdSimplexFaceIso V =
      Subtype.val := funext fun x => by
    rw [Function.comp_apply, ← coe_inv_stdSimplexFaceIso_apply, IsIso.hom_inv_id_apply]
  rw [h]
  exact realizes_faceVertexEmb

namespace Iso

/-- **`stdSimplexFaceIso` keeps the standard generators.** The standard generator of the stratum
`V` of the standard simplex on `ι`, read on the face at `V` by `PLCell.faceOrientationEquiv` and
transported along `stdSimplexFaceIso V`, is the standard generator of the greatest stratum of the
standard simplex on `V`. -/
theorem orientationEquiv_stdSimplexFaceIso_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    (stdSimplexFaceIso V).orientationEquiv (OrderIso.map_top _)
        (((stdSimplex ι).faceOrientationEquiv V ⊤).symm (stdSimplexOrientation V)) =
      stdSimplexOrientation ⊤ := by
  set y := ((stdSimplex ι).faceOrientationEquiv V ⊤).symm (stdSimplexOrientation V)
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  refine (toFinsetFinsupp_orientationEquiv_apply _ (realizes_stdSimplexFaceIso V)
    (fun _ _ => (strictMono_stdSimplexFaceVertexEmb V).strictMonoOn _) _ y).trans ?_
  rw [toFinsetFinsupp_stdSimplexOrientation]
  -- Pushed forward to the vertices of the standard simplex on `ι`, both sides are the function
  -- `1` on `V`.
  refine Finsupp.mapDomain_injective (Finset.map_injective (Function.Embedding.subtype _)) ?_
  have hc : Finset.map (Function.Embedding.subtype (· ∈ V.val)) ∘
      Finset.map (stdSimplexFaceVertexEmb V) = Finset.map ((stdSimplex ι).faceVertexEmb V) :=
    funext fun s => Finset.map_map _ _ s
  rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_single, hc,
    ← toFinsetFinsupp_faceOrientationEquiv]
  refine ((congrArg (fun z => toFinsetFinsupp ℤ _ (Subtype.val z))
    (LinearEquiv.apply_symm_apply _ _)).trans (toFinsetFinsupp_stdSimplexOrientation V)).trans ?_
  rw [coe_top_stdSimplex]
  congr 1
  ext a
  simp

end Iso

end PLCell

end SymplecticGeometry

end
