/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.CodimOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtZero
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso.Orientation
import TauCeti.Algebra.Homology.Homotopy

/-!
# The cylinder homotopy of the chain map from a triangulated MF-set to simplicial chains

Let `τ` be an ordered triangulation of an MF-set `Y`, and let `T` be its chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` to the chains of the standard
simplicial MF-set. This file builds the homotopy that compares `T` with the inclusions of the
two ends of the cylinder MF-set of `τ`.

The chain map is homotopic, after the inclusion of the standard simplicial MF-set at the end `1`
of the cylinder MF-set `SymplecticGeometry.MFSet.triangulationCylinder`, for the assignment by
dimension `τ.simplicialAssignment hτ`, to the inclusion of `Y` at its end `0`. Towards that
homotopy, a generator `g` of degree `n` of `Y` has a **cylinder generator**
`SymplecticGeometry.MFSet.Triangulation.cylinderGenerator` of degree `n + 1` of the cylinder
MF-set: the cylinder `cyl g.idx` on the triangulated cell `τ.cell g.idx`, with the map of `g`
after the first projection. On orientations, `z` goes to `w × [0, 1]`
(`PLCell.orientationCylinderInterval ⊤`) for `w` the transport of `z` along `τ.cellIso g.idx`.
Its face at the end `⊤ × {0}` is the image of `g` at the end `0`, with the sign
`(-1) ^ (n + 1)` of the incidence `PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero`,
read through `τ.cellIso`
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top`).
Its face at `s × Δ¹`, for `s` of codimension one, is the cylinder generator of the face of `g` at
`s`, with no sign: the incidence of the cylinder along the interval is that of the cell
(`PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder`), carried along the cylinder
of `τ.faceIso` (`PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval`), and the
incidence of the triangulated cell is the face coefficient of `Y`, as for the chain map
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval`). Its
faces at the strata `σ × {1}` of codimension one are indexed by the cells `c` of the triangulating
complex of the dimension `n` of the cell. The face at `c × {1}` is the image at the end `1` of the
generator `SymplecticGeometry.MFSet.cellGenerator` of `c`, read through
`PLCell.cylinderFaceAtOneIso` and `PLCell.stdSimplexIsoSimplex`
(`SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atOne`), and its coefficient is
`(-1) ^ n` times the coefficient of `c` in `w`, by the incidence
`PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`, carried to the standard simplex by
`PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`. Summed over `c`, these faces
give `(-1) ^ n` times the image at the end `1` of the image of `g` under the chain map, written as
a sum over the same cells by `SymplecticGeometry.MFSet.fundamentalSimplicialChain_eq_finsum`
(`SymplecticGeometry.MFSet.Triangulation.finsum_intChainsLof_face_cylinderGenerator_atOne`).

The coefficients of the faces of a cylinder cell `cyl i` concern only the cylinder MF-set, and are
computed for any assignment `a` of the simplices of `τ`
(`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`,
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval`,
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`). At a stratum `σ × {1}`, the
coefficient is a multiple of the standard orientation of the standard simplex on the vertices of
`σ`, carried along `a.iso i σ`; for the assignment by dimension, that is the standard orientation
of the standard simplex, by `PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`.

These faces together make up the boundary of the cylinder generator, since the strata of
codimension one of the cylinder on a cell are `⊤ × {0}`, the `σ × {1}` and the `s × Δ¹`
(`PLCell.finsum_codimOne_cylinder`). The **cylinder map**
`SymplecticGeometry.MFSet.Triangulation.intChainsCylinder` `P` sends the summand of a generator to
that of its cylinder generator, through the map of orientations above, and satisfies
`∂ ∘ P = (-1) ^ n • (ι₁ ∘ T - ι₀) + P ∘ ∂` in degree `n`, without the last term for `n = 0`
(`SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder`), where `T` is
the map over `ℤ` along `cellMapFamilyHomAlong` and `ι₀`, `ι₁` are the maps of chains induced
by the inclusions of the two ends. So the maps `(-1) ^ n • P` form a chain homotopy from `T`
followed by `ι₁` to `ι₀`, in Mathlib's convention
(`SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`), and its base change
gives the same over any commutative ring
(`SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy`). The null-homotopy over `ℤ` is
built by Tau Ceti's `Homotopy.mkChainComplex`, and the one over `R` by `ModuleCat.baseChange`.
The cylinder generator of the image of a generator under a continuous map is the image of its
cylinder generator (`SymplecticGeometry.MFSet.Triangulation.cylinderGenerator_postcomp`), so the
cylinder map and the cylinder homotopy are natural in the space
(`SymplecticGeometry.MFSet.Triangulation.intChainsCylinder_comp_intChainsMap`,
`SymplecticGeometry.MFSet.Triangulation.chainsMap_f_comp_chainsCylinderHomotopy_hom`).
For the standard triangulation of the standard simplicial MF-set, whose chain map is the
identity, this is a homotopy between the pushforwards along the two ends, the prism homotopy
that `SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward` uses.

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation.cylinderGenerator`: the cylinder generator of a
  generator, in the cylinder MF-set of `τ`.
* `SymplecticGeometry.MFSet.Triangulation.intChainsCylinder`: the cylinder map of chains over
  `ℤ`.
* `SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`,
  `SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy`: the homotopy from the chain
  map followed by the pushforward along the end `1` to the pushforward along the end `0`, over
  `ℤ` and over a commutative ring.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atZero_top`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top`: the face
  of the cylinder generator at the end `0`, its coefficient, and both together as a chain.
* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_interval`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval`: the same
  along the interval.
* `SymplecticGeometry.MFSet.Triangulation.face_cylinderGenerator_atOne`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`,
  `SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atOne`: the same at
  a stratum `c × {1}` of the end `1`.
* `SymplecticGeometry.MFSet.Triangulation.finsum_intChainsLof_face_cylinderGenerator_atOne`: the
  sum of the faces at the end `1` is `(-1) ^ n` times the image at the end `1` of the chain map.
* `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder`,
  `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsCylinder_zero`: the
  boundary of the cylinder map.
* `SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy_hom_intChainsLof`,
  `SymplecticGeometry.MFSet.Triangulation.chainsCylinderHomotopy_hom_chainsLof_tmul`: the
  homotopy on the summand of a generator, over `ℤ` and over a commutative ring.
* `SymplecticGeometry.MFSet.Triangulation.intChainsCylinder_comp_intChainsMap`,
  `SymplecticGeometry.MFSet.Triangulation.chainsMap_f_comp_chainsCylinderHomotopy_hom`: the
  cylinder map and the cylinder homotopy are natural in the space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti Simplicial
open scoped TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

namespace Triangulation

variable {Y : MFSet.{u}} (τ : Y.Triangulation) {X : Type v} [TopologicalSpace X]

variable (R : Type w) [CommRing R]

/-! ### The face coefficients of the cylinder cells -/

section CylinderCell

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero one)

variable {τ} {S : MFSet.{u}} (a : τ.SimplexAssignment S)

/-- The cylinder on the triangulated cell of a generator of degree `n` has a greatest stratum of
dimension `n + 1`. -/
theorem dim_top_cylinder_cell {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    ((triangulationCylinder a).cell (cyl g.idx)).dim ⊤ = n + 1 :=
  (PLCell.cylinder_dim_interval (X := τ.cell g.idx) ⊤).trans
    (congrArg (· + 1) (g.dim_top_triangulation τ))

/-- The coefficient of the face of the cylinder `cyl i` at the end `0`, on the orientation
`w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an
orientation `z` of `Y.cell i` along `τ.cellIso i`, is `(-1) ^ (d + 1)` times the transport of `z`
to the face of the copy `zero i` of `Y.cell i` at its greatest stratum, where `d` is the dimension
of `Y.cell i`. -/
theorem faceCoeff_cyl_atZero_top (i : Y.ι)
    (hs : ((triangulationCylinder a).cell (cyl i)).dim ⊤ =
      ((triangulationCylinder a).cell (cyl i)).dim (atZero ⊤ : (τ.cell i).CylinderIdx) + 1)
    (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (atZero ⊤) hs
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (-1 : ℤ) ^ ((Y.cell i).dim ⊤ + 1) •
        (triangulationCylinder a).faceOrientationEquiv (zero i) ⊤ z := by
  have hsl : (atZero ⊤ : (τ.cell i).CylinderIdx) < interval ⊤ :=
    atZero_lt_interval_iff.mpr le_rfl
  refine (faceCoeff_apply (Y := triangulationCylinder a) (cyl i) _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_atZero a i ⊤) _
        (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (OrderIso.map_top _)
    (PLCell.Iso.idxIso _).map_top _) _).trans ?_
  refine (congrArg _ (PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero _ _ _)).trans
    ?_
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  refine congrArg₂ (· • ·) (congrArg (fun d => (-1 : ℤ) ^ (d + 1))
    (PLCell.PLTriangulation.toPLCell_dim _ ⊤)) ((τ.orientationEquiv_faceIso_comp_inv_cellIso i ⊤
      _).trans ?_)
  -- The cell of `zero i` and its face identification at `⊤` are `Y.cell i` and `Y.faceIso i ⊤`
  -- by definition (`triangulationCylinder_faceIso_zero` holds by `rfl`), and the two sides of the
  -- goal are not type-correct otherwise; so the transport is matched up to unfolding.
  refine Eq.trans ?_ (faceOrientationEquiv_apply (Y := triangulationCylinder a) (zero i) ⊤ z).symm
  refine congrArg _ (congrArg _ ?_)
  rw [PLCell.Iso.orientationEquiv_inv _ (PLCell.Iso.idxIso _).map_top, LinearEquiv.symm_apply_apply]

/-- The coefficient of the face of the cylinder `cyl i` at `s × Δ¹`, for a stratum `s` of
codimension one of `Y.cell i`, on the orientation `w × [0, 1]` given by
`PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an orientation `z` of `Y.cell i`
along `τ.cellIso i`, is `w' × [0, 1]`, for `w'` the transport along `τ.cellIso` of the coefficient
of the face of `Y.cell i` at `s` applied to `z`. There is no sign. -/
theorem faceCoeff_cyl_interval (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell i) hs)
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (τ.cell (Y.faceIdx i s)).orientationCylinderInterval ⊤
        ((τ.cellIso (Y.faceIdx i s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
          (Y.faceCoeff i s hs z)) := by
  have hslt : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hsl : (interval s : (τ.cell i).CylinderIdx) < interval ⊤ :=
    interval_lt_interval_iff.mpr hslt
  have hS : (PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s)).idxIso (interval ⊤) =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) :=
    (PLCell.Iso.cylinder_idxIso_interval _ _ _ ⊤).trans (congrArg interval (OrderIso.map_top _))
  have hR : PLCell.Iso.idxIso (PLCell.cylinderFaceIntervalIso (τ.cell i) s ≫
      PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)) ⊤ =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) := by
    rw [PLCell.comp_idxIso, OrderIso.trans_apply, PLCell.cylinderFaceIntervalIso_idxIso_top, hS]
  refine (faceCoeff_apply (Y := triangulationCylinder a) (cyl i) _ _ hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_interval a i s) _ hR) _).trans ?_
  -- The strata of the cell of `cyl i` are those of the cylinder on `τ.cell i` only by unfolding,
  -- so the goal is not type-correct at the transparency of `rw`; hence `erw`.
  erw [PLCell.Iso.orientationEquiv_comp _ _ PLCell.cylinderFaceIntervalIso_idxIso_top hS,
    LinearEquiv.trans_apply, PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder,
    PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval _ _ _ (OrderIso.map_top _),
    τ.orientationEquiv_faceIso_incidence i s hs hslt]

/-- The coefficient of the face of the cylinder `cyl i` at the stratum `σ × {1}`, on the
orientation `w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ d` times the
coefficient of `σ` in `w`, read as a chain of the triangulating complex, times the standard
orientation of the standard simplex on the vertices of `σ` carried along `a.iso i σ` to the cell of
`a.idx i σ`, where `d` is the dimension of `τ.cell i`. -/
theorem faceCoeff_cyl_atOne (i : Y.ι) (σ : TauCeti.SetLike.Face (τ.cell i).triangulation.K)
    (hs : ((triangulationCylinder a).cell (cyl i)).dim ⊤ =
      ((triangulationCylinder a).cell (cyl i)).dim (atOne σ : (τ.cell i).CylinderIdx) + 1)
    (w : (τ.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (atOne σ) hs
        ((τ.cell i).orientationCylinderInterval ⊤ w) =
      ((-1 : ℤ) ^ (τ.cell i).dim ⊤ *
          OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell i).dim ⊤) w.val σ.val) •
        (a.iso i σ).orientationEquiv (OrderIso.map_top _) (PLCell.stdSimplexOrientation ⊤) := by
  have hsl : (atOne σ : (τ.cell i).CylinderIdx) < interval ⊤ :=
    atOne_lt_interval_iff.mpr (by rw [PLCell.subcomplex_top]; exact σ.prop)
  refine (faceCoeff_apply (Y := triangulationCylinder a) _ _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_atOne a i σ) _ (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
    (OrderIso.map_top _) _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  -- The incidence and the transport of orientations to the face are those of the cylinder on
  -- `τ.cell i`, the cell of `cyl i` by definition; they are restated on the cylinder before the
  -- incidence at `σ × {1}` is rewritten, since checking the rewritten goal against the cell of
  -- the cylinder MF-set directly does not terminate within the default limits.
  have h1 : ((triangulationCylinder a).cell (cyl i)).incidence hsl hs
      ((τ.cell i).orientationCylinderInterval ⊤ w) =
      (τ.cell i).cylinder.incidence hsl hs ((τ.cell i).orientationCylinderInterval ⊤ w) :=
    rfl
  have h2 : ∀ x, (((triangulationCylinder a).cell (cyl i)).faceOrientationEquiv (atOne σ) ⊤).symm
      x = ((τ.cell i).cylinder.faceOrientationEquiv (atOne σ) ⊤).symm x :=
    fun _ => rfl
  erw [h1, h2]
  rw [PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne (X := τ.cell i) hsl hs w]
  exact LinearEquiv.map_smul _ _ _

end CylinderCell

/-! ### The cylinder generator of a generator -/

section Cylinder

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero one)

variable (hτ : τ.IsOrdered)

/-- The **cylinder generator** of a generator `g` of degree `n` of the chains of `Y`: the
generator of degree `n + 1` of the chains of the cylinder MF-set
`triangulationCylinder (τ.simplicialAssignment hτ)` with
the index `cyl g.idx` of the cylinder on the triangulated cell `τ.cell g.idx`, and the map of `g`
after the first projection of that cylinder, its cylinder lift `MFSet.cylinderLift`.

It is `implicit_reducible`, so that its summand, the orientation module of the greatest stratum of
the cylinder, is seen as such wherever it is the type of an argument. -/
@[expose, implicit_reducible]
def cylinderGenerator {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).Generator (n + 1) where
  idx := cyl g.idx
  dim_top := dim_top_cylinder_cell (τ.simplicialAssignment hτ) g
  val := cylinderLift X (τ.simplicialAssignment hτ) g.idx g.val

/-- The index of the cylinder generator of `g` is the cylinder `cyl g.idx`. -/
@[simp]
theorem cylinderGenerator_idx {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    (τ.cylinderGenerator hτ g).idx = cyl g.idx :=
  (rfl)

/-- The map of the cylinder generator of `g` is the cylinder lift of the map of `g`. -/
theorem cylinderGenerator_val {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    (τ.cylinderGenerator hτ g).val = cylinderLift X (τ.simplicialAssignment hτ) g.idx g.val :=
  (rfl)

/-- The map of the cylinder generator of `g` is the map of `g`, read on the triangulated cell,
after the first projection.

It is a pre-lemma, applied by `simp only [↓cylinderGenerator_val_apply]`, as the value lemmas of
generators are (see `SymplecticGeometry.MFSet.cellMapFamily`). -/
@[simp↓]
theorem cylinderGenerator_val_apply {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (p : (τ.cell g.idx).cylinder) :
    (τ.cylinderGenerator hτ g).val p = τ.generatorMap g p.1 :=
  (cylinderLift_apply X _ g.idx g.val p).trans (τ.generatorMap_apply g p.1).symm

example {n : ℕ} (g : (Y.cellMapFamily X).Generator n) (p : (τ.cell g.idx).cylinder) :
    (τ.cylinderGenerator hτ g).val p = τ.generatorMap g p.1 := by
  simp only [↓cylinderGenerator_val_apply]

/-- The cylinder generator of the image of a generator under a continuous map `φ` is the image
under `φ` of its cylinder generator. -/
@[simp]
theorem cylinderGenerator_postcomp {X' : Type*} [TopologicalSpace X'] (φ : C(X, X')) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n) :
    τ.cylinderGenerator hτ (CellMapFamily.postcomp φ g) =
      CellMapFamily.postcomp φ (τ.cylinderGenerator hτ g) :=
  CellMapFamily.generator_ext rfl fun p => by
    rw [cylinderGenerator_val_apply, CellMapFamily.postcomp_val, ContinuousMap.comp_apply,
      cylinderGenerator_val_apply, generatorMap_apply, generatorMap_apply,
          CellMapFamily.postcomp_val,
      ContinuousMap.comp_apply]
    exact congrArg (fun x => φ (g.val x.1))
      ((ConcreteCategory.congr_hom (eqToHom_refl _ _) p).trans (id_apply p)).symm

/-- The face of the cylinder generator of `g` at the end `0`, the stratum `⊤ × {0}`, is the face
at the greatest stratum of the image of `g` under the inclusion `triangulationCylinderι₀` of the
end `0`. -/
theorem face_cylinderGenerator_atZero_top {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (hs : ((triangulationCylinder (τ.simplicialAssignment hτ)).cell
        (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder (τ.simplicialAssignment hτ)).cell (τ.cylinderGenerator hτ g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1) :
    (τ.cylinderGenerator hτ g).face (atZero ⊤) hs =
      (CellMapFamily.pushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) g).faceAt ⊤
        (CellMapFamily.pushforward
          (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) g).dim_top :=
  -- Both faces have the index `zero (Y.faceIdx g.idx ⊤)`, by definition, and `x` is given the
  -- type of the cell of the face of `cyl g.idx`. The goal is not type-correct at the transparency
  -- of `rw`, since `x` is read in the cell of either index; so the face maps are unfolded by term
  -- steps with explicit arguments, and `rw` takes over once both sides are maps of `g`.
  CellMapFamily.generator_ext rfl fun (x : (triangulationCylinder (τ.simplicialAssignment hτ)).cell
      ((triangulationCylinder (τ.simplicialAssignment hτ)).faceIdx (cyl g.idx) (atZero ⊤))) => by
    refine (CellMapFamily.face_val_apply (τ.cylinderGenerator hτ g) (atZero ⊤) hs x).trans ?_
    refine Eq.trans ?_
        ((CellMapFamily.faceAt_val_apply
          (CellMapFamily.pushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) g)
          ⊤ _ x).symm.trans
            (congrArg _ (CategoryTheory.id_apply x).symm))
    refine (cylinderGenerator_val_apply τ hτ g _).trans ?_
    refine (congrArg (fun p => τ.generatorMap g p.1)
      (inv_triangulationCylinder_faceIso_cyl_atZero_apply_coe (τ.simplicialAssignment hτ)
        g.idx ⊤ x)).trans ?_
    rw [PLCell.fst_cylinderAtZero, τ.generatorMap_apply, CellMapFamily.pushforward_val_apply,
      inv_triangulationCylinderι₀_iso_apply, τ.inv_faceIso_apply_coe,
      PLCell.PLTriangulation.isoToPLCell_apply]
    -- The face identification of `zero g.idx` at `⊤` is `Y.faceIso g.idx ⊤`
    -- (`triangulationCylinder_faceIso_zero`, which holds by `rfl`), but `rw` cannot use it: `x`
    -- lies in the cell of the face of `cyl g.idx`, so the motive is not type-correct.
    rfl

/-- **The face of the cylinder generator at the end `0`.** The face of the cylinder generator of a
generator `g` of degree `n` at the stratum `⊤ × {0}` of the cylinder, on the coefficient of that
face applied to the orientation `w × [0, 1]`, for `w` the transport of `z` along
`τ.cellIso g.idx`, is `(-1) ^ (n + 1)` times the image of `g` under the inclusion
`triangulationCylinderι₀` of the end `0`, on `z`. -/
theorem intChainsLof_face_cylinderGenerator_atZero_top {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (hs : ((triangulationCylinder (τ.simplicialAssignment hτ)).cell
        (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder (τ.simplicialAssignment hτ)).cell (τ.cylinderGenerator hτ g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    Family.intChainsLof ((τ.cylinderGenerator hτ g).face (atZero ⊤) hs)
        ((triangulationCylinder (τ.simplicialAssignment hτ)).faceCoeff
            (τ.cylinderGenerator hτ g).idx (atZero ⊤) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ (n + 1) • Family.intChainsLof
        (CellMapFamily.pushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) g)
        (PLCell.Iso.orientationEquiv
            ((triangulationCylinderι₀ (τ.simplicialAssignment hτ)).iso g.idx)
          (PLCell.Iso.idxIso _).map_top z) := by
  refine (Family.intChainsLof_congr (τ.face_cylinderGenerator_atZero_top hτ g hs) HEq.rfl).trans ?_
  refine (congrArg _ (faceCoeff_cyl_atZero_top (τ.simplicialAssignment hτ) g.idx hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [g.dim_top])
    ((Family.intChainsLof_faceAt_top
      (CellMapFamily.pushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) g) _ z).trans
      (congrArg _
          (orientationEquiv_triangulationCylinderι₀_iso_apply (τ.simplicialAssignment hτ)
            g.idx ⊤ _ z).symm))

/-- The face of the cylinder generator of a generator `g` of degree `n + 1` at the stratum
`s × Δ¹` of the cylinder, for a stratum `s` of codimension one of the cell of `g`, is the cylinder
generator of the face of `g` at `s`. -/
theorem face_cylinderGenerator_interval {n : ℕ} (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (τ.cylinderGenerator hτ g).face (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs) =
      τ.cylinderGenerator hτ (g.face s hs) :=
  -- Both generators have the index `cyl (Y.faceIdx g.idx s)`, by definition, and their maps are
  -- the restriction at `s × Δ¹` of the cylinder lift of the map of `g` and the cylinder lift of
  -- its restriction at `s`.
  Family.Generator.ext rfl
    ((cylinderLift_res X (τ.simplicialAssignment hτ) g.idx s g.val).symm.trans
      (congrArg (cylinderLift X (τ.simplicialAssignment hτ) (Y.faceIdx g.idx s))
        (Family.Generator.face_val g s hs).symm))

/-- **The face of the cylinder generator along the interval.** For a generator `g` of degree
`n + 1` and a stratum `s` of codimension one of its cell, the face of the cylinder generator of `g`
at the stratum `s × Δ¹` of the cylinder, on the coefficient of that face applied to the
orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`, is the cylinder
generator of the face of `g` at `s`, on the orientation `w' × [0, 1]`, for `w'` the transport
along `τ.cellIso` of the coefficient of that face of `g` on `z`. There is no sign. -/
theorem intChainsLof_face_cylinderGenerator_interval {n : ℕ}
    (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    Family.intChainsLof
        ((τ.cylinderGenerator hτ g).face (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs))
        ((triangulationCylinder (τ.simplicialAssignment hτ)).faceCoeff
            (τ.cylinderGenerator hτ g).idx (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      Family.intChainsLof (τ.cylinderGenerator hτ (g.face s hs))
        ((τ.cell (Y.faceIdx g.idx s)).orientationCylinderInterval ⊤
          ((τ.cellIso (Y.faceIdx g.idx s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
            (Y.faceCoeff g.idx s hs z))) :=
  (Family.intChainsLof_congr (τ.face_cylinderGenerator_interval hτ g s hs) HEq.rfl).trans
    (congrArg _ (faceCoeff_cyl_interval (τ.simplicialAssignment hτ) g.idx s hs z))

/-- The face of the cylinder generator of a generator `g` of degree `n` at the stratum `c × {1}`,
for a cell `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`, is the image under
the inclusion `triangulationCylinderι₁` of the end `1` of the generator `cellGenerator` of `c`
along the map of `g`. -/
theorem face_cylinderGenerator_atOne {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder (τ.simplicialAssignment hτ)).cell
        (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder (τ.simplicialAssignment hτ)).cell (τ.cylinderGenerator hτ g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1) :
    (τ.cylinderGenerator hτ g).face (atOne c.val) hs =
      CellMapFamily.pushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ))
        (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c) :=
  -- The two indices are `one (c.card - 1)` and `one n`, equal since `c` has `n + 1` vertices. The
  -- point `x` is read in the face of `cyl g.idx` at `c × {1}`. The goal is not type-correct at the
  -- transparency of `rw`, since the cell of the face is the standard simplex only by unfolding;
  -- so the steps are terms, and `h` reads the right side as the map of `cellGenerator`.
  CellMapFamily.generator_ext
      (congrArg one (by
        have := c.prop
        simp only [cellGenerator_idx, Triangulation.simplicialAssignment_idx]
        exact congrArg ULift.up (by omega)))
    fun (x : (triangulationCylinder (τ.simplicialAssignment hτ)).cell
        ((triangulationCylinder (τ.simplicialAssignment hτ)).faceIdx (cyl g.idx)
          (atOne c.val))) => by
      have h (y : PLCell.simplex.{u} n) :
          (CellMapFamily.pushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ))
            (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c)).val y =
              (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c).val y :=
        (CellMapFamily.pushforward_val_apply (triangulationCylinderι₁ (τ.simplicialAssignment hτ))
          (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c) y).trans
          (congrArg (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c).val
            (inv_triangulationCylinderι₁_iso_apply (τ.simplicialAssignment hτ) _ y))
      -- The map of the face is the restriction at `c × {1}` of the cylinder lift of the map of
      -- `g` (`Family.Generator.face_val`), which is the map of `cellMapFamilyHomAlong` at `c`.
      refine ((ContinuousMap.congr_fun ((Family.Generator.face_val (τ.cylinderGenerator hτ g)
        (atOne c.val) hs).trans (cellMapFamilyHomAlong_app X (τ.simplicialAssignment hτ) g.idx
          c.val g.val).symm) x).trans ((cellMapFamilyHomAlong_app_apply X
          (τ.simplicialAssignment hτ) g.idx c.val g.val x).trans
            (τ.generatorMap_apply g _).symm)).trans ?_
      refine Eq.trans ?_ (h _).symm
      exact (cellGenerator_val_apply_eqToHom _ _ c _
        (by have := c.prop; simp only [Triangulation.simplicialAssignment_idx]; omega) x).symm

/-- The face of the cylinder generator of a generator `g` of degree `n` at the stratum `c × {1}`,
for a cell `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`, on the
coefficient of that face applied to `w × [0, 1]`, is `(-1) ^ n` times the coefficient of `c` in
`w` times the image under the inclusion `triangulationCylinderι₁` of the end `1` of the standard
generator of the summand of `cellGenerator` of `c` along the map of `g`. -/
theorem intChainsLof_face_cylinderGenerator_atOne {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder (τ.simplicialAssignment hτ)).cell
        (τ.cylinderGenerator hτ g).idx).dim ⊤ =
      ((triangulationCylinder (τ.simplicialAssignment hτ)).cell (τ.cylinderGenerator hτ g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1)
    (w : (τ.cell g.idx).orientation ⊤) :
    Family.intChainsLof ((τ.cylinderGenerator hτ g).face (atOne c.val) hs)
        ((triangulationCylinder (τ.simplicialAssignment hτ)).faceCoeff
            (τ.cylinderGenerator hτ g).idx (atOne c.val) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤ w)) =
      ((-1 : ℤ) ^ n * OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤) w.val
          c.val.val) •
        intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) n
          (Family.intChainsLof (cellGenerator (τ.cell g.idx) (τ.generatorMap g) c)
            (PLCell.stdSimplexOrientation ⊤)) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := g.dim_top_triangulation τ
  -- The assignment by dimension carries the standard orientation of the standard simplex on the
  -- vertices of `c` to the standard orientation, through the increasing identification.
  have := AbstractSimplicialComplex.instNonemptyCoeSortFace _ c.val
  have ho : ((τ.simplicialAssignment hτ).iso g.idx c.val).orientationEquiv (OrderIso.map_top _)
      (PLCell.stdSimplexOrientation ⊤) =
        (PLCell.stdSimplexOrientation ⊤ :
          (PLCell.simplex.{u} (c.val.val.card - 1)).orientation ⊤) :=
    (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
      ((Triangulation.simplicialAssignment_iso hτ g.idx c.val).trans
        (PLCell.stdSimplexIsoSimplex_def _)) _ (OrderIso.map_top _)) _).trans
      (PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation _ _)
  refine (congrArg _ (faceCoeff_cyl_atOne (τ.simplicialAssignment hτ) g.idx c.val hs w)).trans ?_
  rw [ho]
  refine (map_zsmul _ _ _).trans ?_
  rw [intChainsPushforward_intChainsLof,
    show ((-1 : ℤ) ^ (τ.cell g.idx).dim ⊤) = (-1) ^ n by rw [hn]]
  refine congrArg (_ • ·) ?_
  -- The standard orientations of the standard simplices of dimensions `c.card - 1` and `n` are
  -- heterogeneously equal, as `c` has `n + 1` vertices.
  exact (Family.intChainsLof_congr (τ.face_cylinderGenerator_atOne hτ g c hs)
    (congr_arg_heq (fun k => (PLCell.stdSimplexOrientation ⊤ :
      (PLCell.simplex.{u} k).orientation ⊤))
      (by
        have := c.prop
        simp only [cellGenerator_idx, Triangulation.simplicialAssignment_idx]
        omega))).trans
    (congrArg _
        (orientationEquiv_triangulationCylinderι₁_iso_apply (τ.simplicialAssignment hτ)
          _ _ _ _).symm)

/-- **The faces of the cylinder generator at the end `1`.** For a generator `g` of degree `n` and
an orientation `z` of its cell, the sum, over the strata `σ × {1}` of codimension one of the
cylinder on `τ.cell g.idx`, of the faces of the cylinder generator of `g` at `σ × {1}`, on the
coefficients of those faces applied to `w × [0, 1]` for `w` the transport of `z` along
`τ.cellIso g.idx`, is `(-1) ^ n` times the image under the map of chains induced by the inclusion
`triangulationCylinderι₁` of the end `1` of the image of `g` on `z` under the map over `ℤ` along
`cellMapFamilyHomAlong`.
The strata of codimension one at the end `1` are those of the cells `σ` of the triangulating
complex with `n + 1` vertices, which index the terms of the fundamental simplicial chain
(`SymplecticGeometry.MFSet.fundamentalSimplicialChain_eq_finsum`). -/
theorem finsum_intChainsLof_face_cylinderGenerator_atOne {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ∑ᶠ σ : {σ : TauCeti.SetLike.Face (τ.cell g.idx).triangulation.K //
        (τ.cell g.idx).cylinder.dim ⊤ =
          (τ.cell g.idx).cylinder.dim (atOne σ : (τ.cell g.idx).CylinderIdx) + 1},
      Family.intChainsLof
        ((τ.cylinderGenerator hτ g).face (atOne σ.val) σ.prop)
        ((triangulationCylinder (τ.simplicialAssignment hτ)).faceCoeff
            (τ.cylinderGenerator hτ g).idx (atOne σ.val)
          σ.prop ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) n
        (Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) n
          (Family.intChainsLof g z)) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := g.dim_top_triangulation τ
  let e := (τ.cell g.idx).codimOneAtOneCylinderEquiv.trans
    (Equiv.subtypeEquivRight fun σ => by rw [hn] :
      AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K
          ((τ.cell g.idx).dim ⊤) ≃
        AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
  rw [τ.intChainsAlong_cellMapFamilyHomAlong_intChainsLof hτ, fundamentalSimplicialChain_eq_finsum,
    map_finsum _ (Set.toFinite _), smul_finsum' _ (Set.toFinite _), ← finsum_comp_equiv e]
  refine finsum_congr fun σ => ?_
  refine (τ.intChainsLof_face_cylinderGenerator_atOne hτ g (e σ) σ.prop _).trans ?_
  rw [map_zsmul, smul_smul, PLCell.toFinsetFinsupp_fundamentalChain]

/-! ### The cylinder map and its boundary -/

variable (X) in
open scoped Classical in
/-- The **cylinder map** of chains over `ℤ`, from degree `n` of a triangulated MF-set to degree
`n + 1` of its cylinder MF-set `triangulationCylinder (τ.simplicialAssignment hτ)`: it sends the
summand of a generator
`g` to that of its cylinder generator, through the transport of orientations along
`τ.cellIso g.idx` followed by `PLCell.orientationCylinderInterval ⊤`, `w ↦ w × [0, 1]`. -/
def intChainsCylinder (n : ℕ) :
    (Y.cellMapFamily X).intChains n →ₗ[ℤ]
        ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intChains
        (n + 1) :=
  DirectSum.toModule ℤ ((Y.cellMapFamily X).Generator n) _ fun g =>
    Family.intChainsLof (τ.cylinderGenerator hτ g) ∘ₗ
      ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap

variable (X) in
open scoped Classical in
/-- The cylinder map is the map out of the direct sum that sends the summand of each generator `g`
to that of its cylinder generator, through the transport of orientations along `τ.cellIso g.idx`
followed by `PLCell.orientationCylinderInterval ⊤`. -/
theorem intChainsCylinder_def (n : ℕ) :
    τ.intChainsCylinder X hτ n =
      DirectSum.toModule ℤ ((Y.cellMapFamily X).Generator n) _ fun g =>
        Family.intChainsLof (τ.cylinderGenerator hτ g) ∘ₗ
          ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap :=
  (rfl)

/-- The cylinder map on the summand of a generator `g`: the summand of its cylinder generator, on
the orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainsCylinder_intChainsLof {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsCylinder X hτ n (Family.intChainsLof g z) =
      Family.intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  classical
  rw [intChainsCylinder_def, Family.intChainsLof_def, DirectSum.toModule_lof]
  -- The summand of the cylinder generator is the orientation module of `interval ⊤` only up to
  -- unfolding the cylinder MF-set, so `LinearMap.comp_apply` is applied as a term.
  exact LinearMap.comp_apply ..

/-- **Naturality of the cylinder map in the space**: the cylinder maps commute with the maps of
chains over `ℤ` induced by a continuous map, since taking the cylinder generator commutes with
the image of a generator (`SymplecticGeometry.MFSet.Triangulation.cylinderGenerator_postcomp`).
-/
theorem intChainsCylinder_comp_intChainsMap {X' : Type*} [TopologicalSpace X'] (φ : C(X, X'))
    (n : ℕ) :
    τ.intChainsCylinder X' hτ n ∘ₗ Y.intChainsMap φ n =
      (triangulationCylinder (τ.simplicialAssignment hτ)).intChainsMap φ (n + 1) ∘ₗ
          τ.intChainsCylinder X hτ n :=
  Family.intChains_hom_ext fun g => LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, intChainsMap_intChainsLof]
    refine (τ.intChainsCylinder_intChainsLof hτ (CellMapFamily.postcomp φ g) z).trans ?_
    refine Eq.trans ?_ (congrArg _ (τ.intChainsCylinder_intChainsLof hτ g z)).symm
    refine Eq.trans ?_ (intChainsMap_intChainsLof φ (τ.cylinderGenerator hτ g) _).symm
    refine (Family.intChainsLof_eq_of_eq (τ.cylinderGenerator_postcomp hτ φ g) _).trans ?_
    simp only [eqToHom_refl, PLCell.Iso.orientationEquiv_id]
    -- What is left is `LinearEquiv.refl` applied to an orientation. `LinearEquiv.refl_apply` does
    -- not match it: the module of `LinearEquiv.refl` is the orientation module of the cylinder
    -- MF-set, and the orientation is in that of the cylinder on the triangulated cell, which agree
    -- only after unfolding `triangulationCylinder`.
    rfl

/-- The boundary of the cylinder generator of a generator `g` of degree `n`, on the orientation
`w × [0, 1]` for `w` the transport of `z` along `τ.cellIso g.idx`: `(-1) ^ n` times the
difference of the image under `triangulationCylinderι₁` of the image of `g` on `z` under
the map over `ℤ` along `cellMapFamilyHomAlong` and the image of `g` on `z` under
`triangulationCylinderι₀`, plus the sum, over the strata `s` of codimension one of the cell of
`g`, of the faces of the cylinder generator at `s × Δ¹` on the coefficients of those faces. -/
theorem intDifferential_intChainsLof_cylinderGenerator {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intDifferential n
        (Family.intChainsLof (τ.cylinderGenerator hτ g)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • (intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) n
          (Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) n
          (Family.intChainsLof g z)) -
        intChainsPushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) n
            (Family.intChainsLof g z)) +
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        Family.intChainsLof
          ((τ.cylinderGenerator hτ g).face (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property))
          ((triangulationCylinder (τ.simplicialAssignment hτ)).faceCoeff
              (τ.cylinderGenerator hτ g).idx (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property)
            ((τ.cell g.idx).orientationCylinderInterval ⊤
              ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  refine (Family.intDifferential_intChainsLof _ _).trans
    ((PLCell.finsum_codimOne_cylinder (τ.cell g.idx) _).trans ?_)
  refine congrArg₂ (· + ·) ?_ rfl
  refine (congrArg₂ (· + ·) (τ.intChainsLof_face_cylinderGenerator_atZero_top hτ g _ z)
    (τ.finsum_intChainsLof_face_cylinderGenerator_atOne hτ g z)).trans ?_
  rw [intChainsPushforward_intChainsLof (triangulationCylinderι₀ (τ.simplicialAssignment hτ)),
      pow_succ, mul_neg_one,
    neg_smul, smul_sub]
  abel

variable (X) in
/-- **The boundary of the cylinder map in degree `0`.** The differential of the cylinder MF-set
after the cylinder map, from the chains of degree `0` of `Y`, is the difference of
the map over `ℤ` along `cellMapFamilyHomAlong` followed by the map of chains induced by
`triangulationCylinderι₁` and the map of chains induced by `triangulationCylinderι₀`:
`∂ ∘ P = ι₁ ∘ T - ι₀`. -/
theorem intDifferential_comp_intChainsCylinder_zero :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intDifferential 0 ∘ₗ
        τ.intChainsCylinder X hτ 0 =
      intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) 0 ∘ₗ
          Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) 0 -
        intChainsPushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) 0 := by
  refine Family.intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator, pow_zero,
    one_smul, g.finsum_codimOne_eq_zero, add_zero]

/-- The boundary of the cylinder map in degree `0`, on a chain `x`:
`∂ (P x) = ι₁ (T x) - ι₀ x`. -/
theorem intDifferential_intChainsCylinder_zero (x : (Y.cellMapFamily X).intChains 0) :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intDifferential 0
        (τ.intChainsCylinder X hτ 0 x)
        =
      intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) 0
          (Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) 0 x) -
        intChainsPushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) 0 x :=
  LinearMap.congr_fun (τ.intDifferential_comp_intChainsCylinder_zero X hτ) x

variable (X) in
/-- **The boundary of the cylinder map.** The differential of the cylinder MF-set after the
cylinder map, from the chains of degree `n + 1` of `Y`, is `(-1) ^ (n + 1)` times the difference
of the map over `ℤ` along `cellMapFamilyHomAlong` followed by the map of chains induced by
`triangulationCylinderι₁` and the map of chains induced by `triangulationCylinderι₀`, plus the
cylinder map after the differential: `∂ ∘ P = (-1) ^ (n + 1) • (ι₁ ∘ T - ι₀) + P ∘ ∂`. -/
theorem intDifferential_comp_intChainsCylinder (n : ℕ) :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intDifferential (n + 1) ∘ₗ
        τ.intChainsCylinder X
        hτ (n + 1) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) (n + 1) ∘ₗ
              Family.intChainsAlong
                (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) (n + 1) -
            intChainsPushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) (n + 1)) +
        τ.intChainsCylinder X hτ n ∘ₗ (Y.cellMapFamily X).intDifferential n := by
  refine Family.intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator,
    Family.intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  refine congrArg _ (finsum_congr fun s => ?_)
  exact (τ.intChainsLof_face_cylinderGenerator_interval hτ g s.val s.property z).trans
    (τ.intChainsCylinder_intChainsLof hτ _ _).symm

/-- The boundary of the cylinder map, on a chain `x` of degree `n + 1`:
`∂ (P x) = (-1) ^ (n + 1) (ι₁ (T x) - ι₀ x) + P (∂ x)`. -/
theorem intDifferential_intChainsCylinder {n : ℕ} (x : (Y.cellMapFamily X).intChains (n + 1)) :
    ((triangulationCylinder (τ.simplicialAssignment hτ)).cellMapFamily X).intDifferential (n + 1)
        (τ.intChainsCylinder X hτ (n + 1) x) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward (triangulationCylinderι₁ (τ.simplicialAssignment hτ)) (n + 1)
              (Family.intChainsAlong
                (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) (n + 1) x) -
            intChainsPushforward (triangulationCylinderι₀ (τ.simplicialAssignment hτ)) (n + 1) x) +
        τ.intChainsCylinder X hτ n ((Y.cellMapFamily X).intDifferential n x) :=
  LinearMap.congr_fun (τ.intDifferential_comp_intChainsCylinder X hτ n) x

/-! ### The cylinder homotopy -/

variable (X) in
/-- **The cylinder homotopy over `ℤ`.** For an ordered triangulation `τ` of `Y`, the chain
homotopy, on the chains over `ℤ` of `Y`, from the map of complexes over `ℤ` along
`cellMapFamilyHomAlong` followed by the pushforward along the inclusion `triangulationCylinderι₁`
of the end `1` of the cylinder MF-set, to the pushforward along the inclusion
`triangulationCylinderι₀` of the end `0`. From degree `n` to degree `n + 1` it is `(-1) ^ n`
times the cylinder map `SymplecticGeometry.MFSet.Triangulation.intChainsCylinder`. -/
def intChainComplexCylinderHomotopy :
    Homotopy (Family.intChainComplexAlong hτ (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) ≫
        intChainComplexPushforward X (triangulationCylinderι₁ (τ.simplicialAssignment hτ)))
      (intChainComplexPushforward X (triangulationCylinderι₀ (τ.simplicialAssignment hτ))) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex _
      (fun n => ModuleCat.ofHom ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n))
      (by
        rw [Family.intChainComplex_d, HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
          Family.intChainComplexAlong_f, intChainComplexPushforward_f,
          intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.comp_apply, pow_zero, one_smul,
          intDifferential_intChainsCylinder_zero])
      (fun n => by
        rw [Family.intChainComplex_d, Family.intChainComplex_d, HomologicalComplex.sub_f_apply,
          HomologicalComplex.comp_f, Family.intChainComplexAlong_f, intChainComplexPushforward_f,
          intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.map_smul, intDifferential_intChainsCylinder]
        rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
          pow_succ, mul_neg_one]
        module)

variable (X) in
/-- The cylinder homotopy over `ℤ` from degree `n` to degree `n + 1` is `(-1) ^ n` times the
cylinder map. -/
theorem intChainComplexCylinderHomotopy_hom (n : ℕ) :
    (τ.intChainComplexCylinderHomotopy X hτ).hom n (n + 1) =
      ModuleCat.ofHom ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n) := by
  simp only [intChainComplexCylinderHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.mkChainComplex_hom_succ]

/-- The cylinder homotopy over `ℤ` on the summand of a generator `g` of degree `n`: `(-1) ^ n`
times the summand of the cylinder generator of `g`, on the orientation `w × [0, 1]`, for `w` the
transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainComplexCylinderHomotopy_hom_intChainsLof {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.intChainComplexCylinderHomotopy X hτ).hom n (n + 1)).hom (Family.intChainsLof g z) =
      (-1 : ℤ) ^ n • Family.intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  rw [intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    intChainsCylinder_intChainsLof]

section Chains

variable (X) in
/-- **The cylinder homotopy over `R`.** For an ordered triangulation `τ` of `Y`, the chain
homotopy, on the chains over a commutative ring `R` of `Y`, from `chainsToSimplicial` followed by
the pushforward along `triangulationCylinderι₁` to the pushforward along
`triangulationCylinderι₀`: the base change of
`SymplecticGeometry.MFSet.Triangulation.intChainComplexCylinderHomotopy`, its image under
`ModuleCat.baseChange`. -/
def chainsCylinderHomotopy :
    Homotopy (τ.chainsToSimplicial X R hτ ≫ chainsPushforward X R
        (triangulationCylinderι₁ (τ.simplicialAssignment hτ)))
      (chainsPushforward X R (triangulationCylinderι₀ (τ.simplicialAssignment hτ))) where
  hom i j :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).hom i j
  zero i j hij :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).zero i j hij
  comm i := by
    -- The maps of chains over `R` are the images of those over `ℤ` under the base change, so
    -- the composite is matched with `Functor.map_comp`. It is taken in `Y.chains X R`, which is
    -- the image of the complex over `ℤ` only by definition, so `rw` cannot fold it.
    rw [chainsToSimplicial_def, Family.chainsAlong_eq_map, chainsPushforward_eq_map,
      chainsPushforward_eq_map]
    exact (congrArg (fun φ => HomologicalComplex.Hom.f φ i) (Functor.map_comp _ _ _)).symm.trans
      (((ModuleCat.baseChange ℤ R).mapHomotopy (τ.intChainComplexCylinderHomotopy X hτ)).comm i)

variable (X) in
/-- The cylinder homotopy over `R` is, in each pair of degrees, the base change of the cylinder
homotopy over `ℤ`. -/
@[simp]
theorem chainsCylinderHomotopy_hom (i j : ℕ) :
    (τ.chainsCylinderHomotopy X R hτ).hom i j =
      ModuleCat.ofHom (((τ.intChainComplexCylinderHomotopy X hτ).hom i j).hom.baseChange R) :=
  (rfl)

/-- The cylinder homotopy over `R` from degree `n` to degree `n + 1` on an element `x` is the
base change of `(-1) ^ n` times the cylinder map at `x`. -/
theorem chainsCylinderHomotopy_hom_apply (n : ℕ) (x : R ⊗[ℤ] (Y.cellMapFamily X).intChains n) :
    ((τ.chainsCylinderHomotopy X R hτ).hom n (n + 1)).hom x =
      ((-1 : ℤ) ^ n • τ.intChainsCylinder X hτ n).baseChange R x := by
  rw [chainsCylinderHomotopy_hom, intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom]

/-- **The cylinder homotopy over `R` on the summand of a generator.** It sends `r ⊗ z` in the
summand of a generator `g` of degree `n` to `(-1) ^ n` times `r` tensor the summand of the
cylinder generator of `g` on the orientation `w × [0, 1]`, for `w` the transport of `z` along
`τ.cellIso g.idx`. -/
theorem chainsCylinderHomotopy_hom_chainsLof_tmul {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsCylinderHomotopy X R hτ).hom n (n + 1)).hom (Family.chainsLof R g (r ⊗ₜ z)) =
      (-1 : ℤ) ^ n • (r ⊗ₜ Family.intChainsLof (τ.cylinderGenerator hτ g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  rw [chainsCylinderHomotopy_hom_apply, Family.chainsLof_tmul, LinearMap.baseChange_tmul,
    LinearMap.smul_apply, intChainsCylinder_intChainsLof, TensorProduct.tmul_smul]

variable (X) in
/-- **Naturality of the cylinder homotopy in the space**: for a continuous map `φ : X → X'`, the
components of the cylinder homotopies over `R` on `X` and on `X'` commute with the maps of
chains induced by `φ`, on `Y` and on the cylinder MF-set. -/
@[reassoc]
theorem chainsMap_f_comp_chainsCylinderHomotopy_hom {X' : Type v} [TopologicalSpace X']
    (φ : C(X, X')) (i j : ℕ) :
    (chainsMap R φ).f i ≫ (τ.chainsCylinderHomotopy X' R hτ).hom i j =
      (τ.chainsCylinderHomotopy X R hτ).hom i j ≫
        ((triangulationCylinder (τ.simplicialAssignment hτ)).chainsMap R φ).f j := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [chainsMap_f, chainsMap_f, chainsCylinderHomotopy_hom, chainsCylinderHomotopy_hom,
      intChainComplexCylinderHomotopy_hom, intChainComplexCylinderHomotopy_hom]
    ext1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ← LinearMap.baseChange_comp,
      LinearMap.smul_comp, LinearMap.comp_smul, intChainsCylinder_comp_intChainsMap]
  · rw [(τ.chainsCylinderHomotopy X' R hτ).zero i j hij,
      (τ.chainsCylinderHomotopy X R hτ).zero i j hij, Limits.comp_zero, Limits.zero_comp]

end Chains

end Cylinder

end Triangulation

end MFSet

end SymplecticGeometry

end
