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
    (fun _ _ => (stdSimplexFaceVertexIso V).strictMono.strictMonoOn _) _ y).trans ?_
  rw [toFinsetFinsupp_stdSimplexOrientation]
  -- Pushed forward to the vertices of the standard simplex on `ι`, both sides are the function
  -- `1` on `V`.
  refine Finsupp.mapDomain_injective (Finset.map_injective (Function.Embedding.subtype _)) ?_
  have hc : Finset.map (Function.Embedding.subtype (· ∈ V.val)) ∘
      Finset.map (stdSimplexFaceVertexIso V).toEquiv.toEmbedding =
        Finset.map ((stdSimplex ι).faceVertexEmb V) :=
    funext fun s => (Finset.map_map _ _ s).trans (congrArg (Finset.map · s)
      (Function.Embedding.ext (coe_stdSimplexFaceVertexIso_apply V)))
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
