/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.HomOver
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family

/-!
# Cylinder data of a map of families along an assignment of simplices

Let `τ` be a triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`, and `φ : F.HomAlong a G` a map along `a` from a family `F` over `Y` to
a family `G` over `S`. For a family `H` over the cylinder MF-set
`SymplecticGeometry.MFSet.triangulationCylinder a`, **cylinder data of `φ` in `H`**
(`SymplecticGeometry.MFSet.Family.CylinderData φ H`) consist of

* a morphism `ψ₀` of families from `F` to `H` over the inclusion `triangulationCylinderι₀ a` of the
  end `0`, and a morphism `ψ₁` from `G` to `H` over the inclusion `triangulationCylinderι₁ a` of
  the end `1`;
* for each index `i` of `Y`, a map `app i : F.obj i → H.obj (cyl i)` to the elements of `H` over
  the cylinder on the triangulated cell `τ.cell i`,

such that the restrictions of `app i x` to the three kinds of faces of the cylinder are given by
the rest of the data: at the end `⊤ × {0}` it is `ψ₀.app i x`, up to the cast along
`Y.faceIdx i ⊤ = i`; along `s × Δ¹` it is the map of `Y.faceIdx i s` at the restriction of `x` to
`s`; and at `σ × {1}` it is `ψ₁` at the image of `x` under the map of `φ` at `σ`.

These are the inputs of the cylinder homotopy, in the form of a family, between the map of chains
along `φ` followed by the pushforward along `ψ₁` and the pushforward along `ψ₀`: the cylinder
generator of a generator `(i, x)` of `F` is `(cyl i, app i x)`, and the three compatibilities
compute its faces.

The families of continuous maps from the cells to a space `X` have cylinder data
(`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`): the map along `a` is
`cellMapFamilyHomAlong X a`, the morphisms over the two ends are the cell-map morphisms
`cellMapFamilyHomOver X`, and the map at `i` is the cylinder lift `cylinderLift X a i`, the map on
the cell after the first projection of the cylinder. At these data and the assignment by
dimension, the cylinder homotopy of a family,
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy`, is the homotopy between
the chain map to simplicial chains `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`
followed by the inclusion of the end `1` and the inclusion of the end `0`. The computation at the
end `0` unfolds the cylinder lift on the copy of the cell at that end, and those along the
interval and at the end `1` are `SymplecticGeometry.MFSet.cylinderLift_res` and
`SymplecticGeometry.MFSet.cellMapFamilyHomAlong_app`. The cylinder lift commutes with the
composite with a continuous map (`SymplecticGeometry.MFSet.cellMapFamilyMap_app_cylinderLift`),
which makes that homotopy natural in the space.

## Main definitions

* `SymplecticGeometry.MFSet.Family.CylinderData`: cylinder data of a map of families along an
  assignment of simplices, in a family over the cylinder MF-set.
* `SymplecticGeometry.MFSet.cellMapFamilyCylinderData`: the cylinder data of the families of
  continuous maps from the cells.

## Main results

* `SymplecticGeometry.MFSet.Family.CylinderData.ext`: cylinder data are equal when their
  morphisms over the end `1` and their maps agree.
* `SymplecticGeometry.MFSet.Family.CylinderData.res_atZero_top_heq`: the compatibility at the end
  `0` as a heterogeneous equality.
* `SymplecticGeometry.MFSet.cellMapFamilyHomOver_triangulationCylinderι₀_app`,
  `SymplecticGeometry.MFSet.cellMapFamilyHomOver_triangulationCylinderι₁_app`: the cell-map
  morphisms over the inclusions of the two ends are the identity at each index.
* `SymplecticGeometry.MFSet.cellMapFamilyCylinderData_ψ₀`,
  `SymplecticGeometry.MFSet.cellMapFamilyCylinderData_ψ₁`,
  `SymplecticGeometry.MFSet.cellMapFamilyCylinderData_app`: the data of the cell-map case.
* `SymplecticGeometry.MFSet.cellMapFamilyMap_app_cylinderLift`: the cylinder lift commutes with
  the composite with a continuous map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open TauCeti.SetLike

namespace SymplecticGeometry

universe u v v' v''

namespace MFSet

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation} {a : τ.SimplexAssignment S}

namespace Family

/-- **Cylinder data** of a map `φ` of families along an assignment `a : τ.SimplexAssignment S`,
from a family `F` over `Y` to a family `G` over `S`, in a family `H` over the cylinder MF-set
`triangulationCylinder a`: morphisms of families `ψ₀` from `F` to `H` over the inclusion of the
end `0` and `ψ₁` from `G` to `H` over the inclusion of the end `1`, and a map
`app i : F.obj i → H.obj (cyl i)` for each index `i` of `Y`, such that the restriction of
`app i x` in `H`

* at the end `⊤ × {0}` of the cylinder is `ψ₀.app i x`, up to the cast along `Y.faceIdx i ⊤ = i`;
* at `s × Δ¹` is `app (Y.faceIdx i s) (F.res i s x)`;
* at `σ × {1}` is `ψ₁.app (a.idx i σ) (φ.app i σ x)`.

The types of `F`, `G` and `H` may live in different universes. -/
structure CylinderData {F : Family.{u, v} Y} {G : Family.{u, v'} S} (φ : F.HomAlong a G)
    (H : Family.{u, v''} (triangulationCylinder a)) where
  /-- The morphism of families over the inclusion of the end `0`. -/
  ψ₀ : F.HomOver (triangulationCylinderι₀ a) H
  /-- The morphism of families over the inclusion of the end `1`. -/
  ψ₁ : G.HomOver (triangulationCylinderι₁ a) H
  /-- The map to the elements of `H` over the cylinder on the triangulated cell of an index. -/
  app : ∀ i : Y.ι, F.obj i → H.obj (cyl i)
  /-- The restriction of the map of `i` at the end `⊤ × {0}` is `ψ₀` at `i`, up to the cast along
  `Y.faceIdx i ⊤ = i`. -/
  cast_res_atZero_top : ∀ (i : Y.ι) (x : F.obj i),
    cast (congrArg H.obj ((triangulationCylinder_faceIdx_cyl_atZero a i ⊤).trans
        (congrArg zero (Y.faceIdx_top i))))
      (H.res (cyl i) (atZero ⊤ : (τ.cell i).CylinderIdx) (app i x)) = ψ₀.app i x
  /-- The restriction of the map of `i` at `s × Δ¹` is the map of `Y.faceIdx i s` after the
  restriction of `F` at `s`. -/
  res_interval : ∀ (i : Y.ι) (s : (τ.cell i).Idx) (x : F.obj i),
    H.res (cyl i) (interval s : (τ.cell i).CylinderIdx) (app i x) =
      app (Y.faceIdx i s) (F.res i s x)
  /-- The restriction of the map of `i` at `σ × {1}` is `ψ₁` after the map of `φ` at `σ`. -/
  res_atOne : ∀ (i : Y.ι) (σ : Face (τ.cell i).triangulation.K) (x : F.obj i),
    H.res (cyl i) (atOne σ : (τ.cell i).CylinderIdx) (app i x) = ψ₁.app (a.idx i σ) (φ.app i σ x)

namespace CylinderData

variable {F : Family.{u, v} Y} {G : Family.{u, v'} S} {φ : F.HomAlong a G}
  {H : Family.{u, v''} (triangulationCylinder a)}

/-- Two cylinder data of `φ` in `H` are equal when their morphisms over the end `1` are equal and
their maps agree at every element. Their morphisms over the end `0` then agree too, since the
compatibility at that end determines them from the maps. -/
@[ext]
theorem ext {d d' : CylinderData φ H} (h₁ : d.ψ₁ = d'.ψ₁)
    (h : ∀ (i : Y.ι) (x : F.obj i), d.app i x = d'.app i x) : d = d' := by
  have h₀ : d.ψ₀ = d'.ψ₀ := HomOver.ext fun i x => by
    rw [← d.cast_res_atZero_top, ← d'.cast_res_atZero_top, h]
  obtain ⟨ψ₀, ψ₁, m, _, _, _⟩ := d
  obtain ⟨ψ₀', ψ₁', m', _, _, _⟩ := d'
  obtain rfl : ψ₀ = ψ₀' := h₀
  obtain rfl : ψ₁ = ψ₁' := h₁
  obtain rfl : m = m' := funext fun i => funext (h i)
  rfl

/-- The compatibility of cylinder data at the end `0` as a heterogeneous equality, without the
cast: the restriction of the map of `i` at `⊤ × {0}` is `ψ₀.app i x`. -/
theorem res_atZero_top_heq (d : CylinderData φ H) (i : Y.ι) (x : F.obj i) :
    H.res (cyl i) (atZero ⊤ : (τ.cell i).CylinderIdx) (d.app i x) ≍ d.ψ₀.app i x :=
  (cast_heq _ _).symm.trans (heq_of_eq (d.cast_res_atZero_top i x))

end CylinderData

end Family

/-! ### The families of continuous maps from the cells -/

section CellMapFamily

variable (X : Type v) [TopologicalSpace X] (a : τ.SimplexAssignment S)

/-- The cell-map morphism over the inclusion `triangulationCylinderι₀ a` of the end `0` is the
identity at each index: the isomorphisms of cells of that inclusion are identities. -/
theorem cellMapFamilyHomOver_triangulationCylinderι₀_app (i : Y.ι) (x : C(Y.cell i, X)) :
    (cellMapFamilyHomOver X (triangulationCylinderι₀ a)).app i x = x :=
  ContinuousMap.ext fun y => (cellMapFamilyHomOver_app_apply _ i x y).trans
    (congrArg x (inv_triangulationCylinderι₀_iso_apply a i y))

/-- The cell-map morphism over the inclusion `triangulationCylinderι₁ a` of the end `1` is the
identity at each index: the isomorphisms of cells of that inclusion are identities. -/
theorem cellMapFamilyHomOver_triangulationCylinderι₁_app (k : S.ι) (x : C(S.cell k, X)) :
    (cellMapFamilyHomOver X (triangulationCylinderι₁ a)).app k x = x :=
  ContinuousMap.ext fun y => (cellMapFamilyHomOver_app_apply _ k x y).trans
    (congrArg x (inv_triangulationCylinderι₁_iso_apply a k y))

/-- The restriction of the cylinder lift of `x` at the end `⊤ × {0}` of the cylinder is `x`, read
on the copy of `Y.cell i` at the end `0`, up to the cast along `Y.faceIdx i ⊤ = i`. -/
private theorem cast_res_cylinderLift_atZero_top (i : Y.ι) (x : C(Y.cell i, X)) :
    cast (congrArg ((triangulationCylinder a).cellMapFamily X).obj
        ((triangulationCylinder_faceIdx_cyl_atZero a i ⊤).trans
          (congrArg zero (Y.faceIdx_top i))))
      (((triangulationCylinder a).cellMapFamily X).res (cyl i)
        (atZero ⊤ : (τ.cell i).CylinderIdx) (cylinderLift X a i x)) =
      (cellMapFamilyHomOver X (triangulationCylinderι₀ a)).app i x := by
  refine Eq.trans ?_ (cellMapFamilyHomOver_triangulationCylinderι₀_app X a i x).symm
  refine (cast_continuousMap_eq_iff ((triangulationCylinder_faceIdx_cyl_atZero a i ⊤).trans
    (congrArg zero (Y.faceIdx_top i))) _ _).mpr fun y => ?_
  rw [cellMapFamily_res_apply, cylinderLift_apply,
    inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe, PLCell.fst_cylinderAtZero,
    τ.inv_faceIso_apply_coe, inv_faceIso_top_apply_coe, PLCell.PLTriangulation.isoToPLCell_apply]

/-- The **cylinder data of the families of continuous maps** from the cells to a space `X`, for
the map `cellMapFamilyHomAlong X a` along `a`: the morphisms over the two ends are the cell-map
morphisms `cellMapFamilyHomOver X` over the inclusions of the ends, and the map at `i` is the
cylinder lift `cylinderLift X a i`, which takes a continuous map on `Y.cell i` to the map on the
cylinder on `τ.cell i` given by its first coordinate. -/
def cellMapFamilyCylinderData :
    Family.CylinderData (cellMapFamilyHomAlong X a) ((triangulationCylinder a).cellMapFamily X)
    where
  ψ₀ := cellMapFamilyHomOver X (triangulationCylinderι₀ a)
  ψ₁ := cellMapFamilyHomOver X (triangulationCylinderι₁ a)
  app := cylinderLift X a
  cast_res_atZero_top := cast_res_cylinderLift_atZero_top X a
  res_interval i s x := (cylinderLift_res X a i s x).symm
  res_atOne i σ x :=
    (cellMapFamilyHomAlong_app X a i σ x).symm.trans
      (cellMapFamilyHomOver_triangulationCylinderι₁_app X a _ _).symm

/-- The morphism over the end `0` of the cylinder data of the families of continuous maps is the
cell-map morphism over the inclusion of that end. -/
@[simp]
theorem cellMapFamilyCylinderData_ψ₀ :
    (cellMapFamilyCylinderData X a).ψ₀ = cellMapFamilyHomOver X (triangulationCylinderι₀ a) :=
  (rfl)

/-- The morphism over the end `1` of the cylinder data of the families of continuous maps is the
cell-map morphism over the inclusion of that end. -/
@[simp]
theorem cellMapFamilyCylinderData_ψ₁ :
    (cellMapFamilyCylinderData X a).ψ₁ = cellMapFamilyHomOver X (triangulationCylinderι₁ a) :=
  (rfl)

/-- The map at `i` of the cylinder data of the families of continuous maps is the cylinder lift. -/
@[simp]
theorem cellMapFamilyCylinderData_app (i : Y.ι) (x : C(Y.cell i, X)) :
    (cellMapFamilyCylinderData X a).app i x = cylinderLift X a i x :=
  (rfl)

/-- The cylinder lift commutes with the composite with a continuous map `f : X → X'`: the image of
the cylinder lift of `x` under the morphism of families induced by `f` is the cylinder lift of
the image of `x`. -/
theorem cellMapFamilyMap_app_cylinderLift {X' : Type*} [TopologicalSpace X'] (f : C(X, X'))
    (i : Y.ι) (x : C(Y.cell i, X)) :
    ((triangulationCylinder a).cellMapFamilyMap f).app (cyl i) (cylinderLift X a i x) =
      cylinderLift X' a i ((Y.cellMapFamilyMap f).app i x) :=
  ContinuousMap.ext fun p => by
    rw [cellMapFamilyMap_app, ContinuousMap.comp_apply, cylinderLift_apply, cylinderLift_apply,
      cellMapFamilyMap_app, ContinuousMap.comp_apply]

end CellMapFamily

end MFSet

end SymplecticGeometry

end
