/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtZero
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Simplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial

/-!
# The prism of a generator in the chains of the MF-set of simplices and their cylinders

A generator `g` of degree `n` of the chains of the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial` on a space `X` is a standard simplex `Δᵏ`, with `k = n`, and a
map `σ : Δᵏ → X`. Its **prism** (`SymplecticGeometry.MFSet.Generator.prism`) is the generator of
degree `n + 1` of the chains of `SymplecticGeometry.MFSet.simplicialCylinder` on the cylinder
`Δᵏ × Δ¹`, with the map `σ ∘ pr₁`. On orientations, the summand of `g` goes to that of its prism
by `PLCell.orientationCylinderInterval ⊤`, which sends an orientation `z` of `Δᵏ` to the product
orientation `z × [0, 1]`. Together these give the `ℤ`-linear prism map
`SymplecticGeometry.MFSet.intChainsPrism` from the chains of degree `n` of `simplicial` to the
chains of degree `n + 1` of `simplicialCylinder`.

The face of the prism at the end `0`, the stratum `⊤ × {0}` of the cylinder, is the image of `g`
under the inclusion `SymplecticGeometry.MFSet.simplicialCylinderι₀` of the end `0`, with the sign
`(-1) ^ (n + 1)` (`SymplecticGeometry.MFSet.intChainsLof_face_prism_atZero_top`). This sign is
that of the incidence of the cylinder from `⊤ × Δ¹` to `⊤ × {0}`
(`PLCell.incidence_orientationCylinderInterval_atZero`). It is the term `z × 0` of the boundary
`∂(z × I) = ∂z × I + (-1) ^ n (z × 1 - z × 0)` of a prism, which Pardon uses in the proof of
[Pardon2016, Lemma 8.7.7].

The face of the prism at the end `1` is the image of `g` under the inclusion
`SymplecticGeometry.MFSet.simplicialCylinderι₁` of the end `1`, with the sign `(-1) ^ n`
(`SymplecticGeometry.MFSet.intChainsLof_face_prism_atOne`): the term `z × 1` of the same
boundary. The strata `σ × {1}` of the cylinder are indexed by the faces `σ` of the triangulation
of `Δᵏ`, and only the set of all vertices gives a stratum of codimension one
(`PLCell.coe_eq_univ_of_card_face_simplex_eq`). The sign comes from the incidence of the cylinder
from `⊤ × Δ¹` to `σ × {1}` (`PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`), read
on the standard simplex through `PLCell.cylinderFaceAtOneSimplexIso`, an increasing relabelling of
vertices that keeps the standard generator
(`PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`).

## Main definitions

* `SymplecticGeometry.MFSet.Generator.prism`: the prism of a generator of `simplicial`.
* `SymplecticGeometry.MFSet.intChainsPrism`: the prism map of chains over `ℤ`.

## Main results

* `SymplecticGeometry.MFSet.intChainsPrism_intChainsLof`: the prism map on the summand of a
  generator.
* `SymplecticGeometry.MFSet.Generator.face_prism_atZero_top`: the face of the prism at the end `0`
  is the face at the greatest stratum of the image of the generator at the end `0`.
* `SymplecticGeometry.MFSet.faceCoeff_cyl_atZero_top`: the coefficient of that face.
* `SymplecticGeometry.MFSet.intChainsLof_face_prism_atZero_top`: the face of the prism at the
  end `0`, with its coefficient, as a chain.
* `SymplecticGeometry.MFSet.Generator.face_prism_atOne_univ`,
  `SymplecticGeometry.MFSet.faceCoeff_cyl_atOne_univ`,
  `SymplecticGeometry.MFSet.intChainsLof_face_prism_atOne`: the same at the end `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u v

open PLCell PLCell.CylinderIdx SimplicialCylinderIdx

variable {X : Type v} [TopologicalSpace X]

namespace Generator

/-- The cylinder on the cell of a generator of the standard simplicial MF-set has a greatest
stratum of dimension one more than the degree of the generator. -/
theorem dim_top_cylinder_cell {n : ℕ} (g : simplicial.{u}.Generator X n) :
    (simplicialCylinder.{u}.cell (cyl g.idx.down)).dim ⊤ = n + 1 :=
  (cylinder_dim_interval (X := simplex.{u} g.idx.down) ⊤).trans (congrArg (· + 1) g.dim_top)

/-- The **prism** of a generator `g` of degree `n` of the standard simplicial MF-set, on the
standard simplex `Δᵏ` with the map `σ`: the generator of degree `n + 1` of
`SymplecticGeometry.MFSet.simplicialCylinder` with the index `cyl k` of the cylinder `Δᵏ × Δ¹`,
and the map `σ ∘ pr₁`.

It is `implicit_reducible`, so that the summand of the prism, the orientation module of the
greatest stratum of the cylinder, is seen as such wherever it is the type of an argument. -/
@[expose, implicit_reducible]
def prism {n : ℕ} (g : simplicial.{u}.Generator X n) :
    simplicialCylinder.{u}.Generator X (n + 1) where
  idx := cyl g.idx.down
  dim_top := g.dim_top_cylinder_cell
  map := g.map.comp ⟨fun p : (simplex.{u} g.idx.down).cylinder => p.1, continuous_fst⟩

/-- The index of the prism of a generator `g` is the cylinder `cyl k` on its standard simplex. -/
@[simp]
theorem prism_idx {n : ℕ} (g : simplicial.{u}.Generator X n) : g.prism.idx = cyl g.idx.down :=
  (rfl)

/-- The map of the prism of a generator is the map of the generator after the first
projection. -/
@[simp]
theorem prism_map_apply {n : ℕ} (g : simplicial.{u}.Generator X n)
    (p : (simplex.{u} g.idx.down).cylinder) : g.prism.map p = g.map p.1 :=
  (rfl)

/-- The face of the prism of a generator `g` at the end `0`, the stratum `⊤ × {0}`, is the face at
the greatest stratum of the image of `g` under the inclusion `simplicialCylinderι₀` of the
end `0`. -/
theorem face_prism_atZero_top {n : ℕ} (g : simplicial.{u}.Generator X n)
    (hs : (simplicialCylinder.{u}.cell g.prism.idx).dim ⊤ =
      (simplicialCylinder.{u}.cell g.prism.idx).dim
        (atZero ⊤ : (simplex.{u} g.idx.down).CylinderIdx) + 1) :
    g.prism.face (atZero ⊤) hs =
      (g.pushforward simplicialCylinderι₀).faceAt ⊤ (g.pushforward simplicialCylinderι₀).dim_top :=
  -- Both faces have the index `zero (⊤.card - 1)`, by definition. The goal is not type-correct
  -- at the transparency of `rw`, since `x` lies in the cell of either index; hence `erw`.
  Generator.ext rfl fun x => by
    erw [eqToHom_refl, CategoryTheory.id_apply, face_map_apply, faceAt_map_apply,
      pushforward_map_apply, prism_map_apply, simplicialCylinder_faceIso_cyl_atZero,
      cylinderFaceAtZeroSimplexIso_def, IsIso.inv_comp, CategoryTheory.comp_apply,
      inv_cylinderFaceAtZeroIso_apply_coe, fst_cylinderAtZero, simplicialCylinderι₀_iso,
      IsIso.inv_id, CategoryTheory.id_apply, simplicialCylinder_faceIso_zero]
    -- The two sides differ only in the cell, equal by definition, in which `x` is read.
    rfl

/-- The face of the prism of a generator `g` at the end `1`, the stratum `σ × {1}` for the set `σ`
of all vertices of the standard simplex, is the face at the greatest stratum of the image of `g`
under the inclusion `simplicialCylinderι₁` of the end `1`. -/
theorem face_prism_atOne_univ {n : ℕ} (g : simplicial.{u}.Generator X n)
    (hV : (Finset.univ : Finset (ULift.{u} (Fin (g.idx.down + 1)))) ∈
      (simplex.{u} g.idx.down).triangulation.K)
    (hs : (simplicialCylinder.{u}.cell g.prism.idx).dim ⊤ =
      (simplicialCylinder.{u}.cell g.prism.idx).dim
        (atOne ⟨_, hV⟩ : (simplex.{u} g.idx.down).CylinderIdx) + 1) :
    g.prism.face (atOne ⟨_, hV⟩) hs =
      (g.pushforward simplicialCylinderι₁).faceAt ⊤ (g.pushforward simplicialCylinderι₁).dim_top :=
  -- Both faces have the index `one (univ.card - 1)`, by definition. As at the end `0`, the goal
  -- is not type-correct at the transparency of `rw`; hence `erw`.
  Generator.ext rfl fun x => by
    erw [eqToHom_refl, CategoryTheory.id_apply, face_map_apply, faceAt_map_apply,
      pushforward_map_apply, prism_map_apply, simplicialCylinder_faceIso_cyl_atOne,
      fst_inv_cylinderFaceAtOneSimplexIso_apply, simplicialCylinderι₁_iso, IsIso.inv_id,
      CategoryTheory.id_apply, simplicialCylinder_faceIso_one, coe_inv_simplexFaceIso_apply]
    -- The two sides differ only in the cell, equal by definition, in which `x` is read.
    rfl

end Generator

open Generator

/-- The coefficient of the face of the cylinder `cyl k` at the end `0`, on the orientation
`z × [0, 1]` of the cylinder given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ (k + 1)`
times the transport of `z` to the face at the greatest stratum of the simplex `zero k`. -/
theorem faceCoeff_cyl_atZero_top (k : ℕ)
    (hs : (simplicialCylinder.{u}.cell (cyl k)).dim ⊤ =
      (simplicialCylinder.{u}.cell (cyl k)).dim (atZero ⊤ : (simplex.{u} k).CylinderIdx) + 1)
    (z : (simplex.{u} k).orientation ⊤) :
    simplicialCylinder.faceCoeff (cyl k) (atZero ⊤) hs
        ((simplex.{u} k).orientationCylinderInterval ⊤ z) =
      (-1 : ℤ) ^ (k + 1) • simplicialCylinder.faceOrientationEquiv (zero k) ⊤ z := by
  have hsl : (atZero ⊤ : (simplex.{u} k).CylinderIdx) < interval ⊤ :=
    atZero_lt_interval_iff.mpr le_rfl
  -- The goal is not type-correct at the transparency of `rw`, since the greatest stratum of the
  -- cylinder is `interval ⊤` only up to unfolding `PLCell.cylinder`; so the steps are terms.
  refine (faceCoeff_apply _ _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (cylinderFaceAtZeroSimplexIso_def ⊤)
    _ (Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_comp _ _ (Iso.idxIso _).map_top
    (Iso.idxIso _).map_top _) _).trans ?_
  refine (congrArg _ (orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero _ _ z)).trans ?_
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [simplex_dim_top])
    (faceOrientationEquiv_apply (Y := simplicialCylinder) (zero k) ⊤ z).symm

/-- The coefficient of the face of the cylinder `cyl k` at the end `1`, the stratum `σ × {1}` for
the set `σ` of all vertices of the standard simplex, on the orientation `z × [0, 1]` of the
cylinder given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ k` times the transport of
`z` to the face at the greatest stratum of the simplex `one k`. -/
theorem faceCoeff_cyl_atOne_univ (k : ℕ)
    (hV : (Finset.univ : Finset (ULift.{u} (Fin (k + 1)))) ∈ (simplex.{u} k).triangulation.K)
    (hs : (simplicialCylinder.{u}.cell (cyl k)).dim ⊤ =
      (simplicialCylinder.{u}.cell (cyl k)).dim (atOne ⟨_, hV⟩ : (simplex.{u} k).CylinderIdx) + 1)
    (z : (simplex.{u} k).orientation ⊤) :
    simplicialCylinder.faceCoeff (cyl k) (atOne ⟨_, hV⟩) hs
        ((simplex.{u} k).orientationCylinderInterval ⊤ z) =
      (-1 : ℤ) ^ k • simplicialCylinder.faceOrientationEquiv (one k) ⊤ z := by
  have hsl : (atOne ⟨_, hV⟩ : (simplex.{u} k).CylinderIdx) < interval ⊤ :=
    atOne_lt_interval_iff.mpr (PreAbstractSimplicialComplex.self_mem_simplex.mpr
      (Finset.univ_nonempty (α := ULift.{u} (Fin (k + 1)))))
  refine (faceCoeff_apply _ _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (cylinderFaceAtOneSimplexIso_def _)
    _ (Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_comp _ _ (Iso.idxIso _).map_top
    (Iso.idxIso _).map_top _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  -- The incidence lemma is stated on `(simplex k).cylinder`, which is the cell of `cyl k` only by
  -- definition; hence `erw`.
  erw [orientationEquiv_cylinderFaceAtOneIso_incidence_atOne (X := simplex.{u} k) hsl hs z]
  -- The cell of `one k` and its face identifications are those of `simplicial` by definition.
  have h1 : simplicialCylinder.faceOrientationEquiv (one k) ⊤ (stdSimplexOrientation ⊤) =
      stdSimplexOrientation ⊤ :=
    (faceOrientationEquiv_apply _ _ _).trans <|
      (faceOrientationEquiv_apply (Y := simplicial) ⟨k⟩ ⊤ _).symm.trans
        (simplicial_faceOrientationEquiv_stdSimplexOrientation (n := k) ⊤)
  -- The two sides are not type-correct at the transparency of `rw`, so the steps are terms. The
  -- vertices of the face `univ` form a nonempty type by `instNonemptyCoeSortFace`, which instance
  -- search does not find through the anonymous constructor, so it is put in context.
  have := AbstractSimplicialComplex.instNonemptyCoeSortFace _ ⟨_, hV⟩
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  refine (congrArg₂ (fun (a : ℤ) w => a • w) rfl
    (Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation
      (ULift.orderIso.{u}.trans
        ((⟨_, hV⟩ : TauCeti.SetLike.Face (simplex.{u} k).triangulation.K).val.orderIsoOfFin
          (card_face_simplex_eq _))).symm (OrderIso.map_top _))).trans ?_
  obtain ⟨c, rfl⟩ := exists_zsmul_stdSimplexOrientation_eq (V := (⊤ : (simplex.{u} k).Idx)) z
  refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ k • ·)
    (((simplicialCylinder.faceOrientationEquiv (one k) ⊤).map_smul c _).trans
      (congrArg (c • ·) h1))).symm
  refine (congrArg (· • _) ?_).trans (smul_smul _ _ _).symm
  rw [Submodule.coe_smul, map_zsmul, toFinsetFinsupp_stdSimplexOrientation_simplex,
    simplex_dim_top, smul_apply, coe_top_simplex, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **The face of the prism at the end `0`.** The face of the prism of a generator `g` of degree
`n` of the standard simplicial MF-set at the stratum `⊤ × {0}` of the cylinder, on the coefficient
of that face applied to the orientation `z × [0, 1]` of the prism, is `(-1) ^ (n + 1)` times the
image of `g` under the inclusion `simplicialCylinderι₀` of the end `0`, on `z`. -/
theorem intChainsLof_face_prism_atZero_top {n : ℕ} (g : simplicial.{u}.Generator X n)
    (hs : (simplicialCylinder.{u}.cell g.prism.idx).dim ⊤ =
      (simplicialCylinder.{u}.cell g.prism.idx).dim
        (atZero ⊤ : (simplex.{u} g.idx.down).CylinderIdx) + 1)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    simplicialCylinder.intChainsLof (g.prism.face (atZero ⊤) hs)
        (simplicialCylinder.faceCoeff g.prism.idx (atZero ⊤) hs
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      (-1 : ℤ) ^ (n + 1) • simplicialCylinder.intChainsLof (g.pushforward simplicialCylinderι₀)
        (Iso.orientationEquiv (simplicialCylinderι₀.iso g.idx) (Iso.idxIso _).map_top z) := by
  have hn : g.idx.down = n := simplex_dim_top.symm.trans g.dim_top
  have hι : Iso.orientationEquiv (simplicialCylinderι₀.iso g.idx) (Iso.idxIso _).map_top z = z :=
    (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (simplicialCylinderι₀_iso g.idx) _
      (Iso.idxIso _).map_top) z).trans (LinearEquiv.congr_fun (Iso.orientationEquiv_id _ _) z)
  refine (intChainsLof_eq_of_eq (face_prism_atZero_top g hs) _).trans ?_
  refine (congrArg _ ((LinearEquiv.congr_fun (Iso.orientationEquiv_congr (eqToHom_refl _ _) _
    (Iso.idxIso _).map_top) _).trans
      (LinearEquiv.congr_fun (Iso.orientationEquiv_id _ _) _))).trans ?_
  refine (congrArg _ (faceCoeff_cyl_atZero_top _ hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [hn])
    ((intChainsLof_faceAt_top (g.pushforward simplicialCylinderι₀) _ z).trans (congrArg _ hι.symm))

/-- **The face of the prism at the end `1`.** Let `g` be a generator of degree `n` of the standard
simplicial MF-set, and `σ` a face of the triangulation of its simplex such that `σ × {1}` is a
stratum of codimension one of the cylinder (the proof shows that `σ` is then the set of all
vertices). The face of the prism of `g` at `σ × {1}`, on the coefficient of that face applied to
the orientation `z × [0, 1]` of the prism, is `(-1) ^ n` times the image of `g` under the inclusion
`simplicialCylinderι₁` of the end `1`, on `z`. -/
theorem intChainsLof_face_prism_atOne {n : ℕ} (g : simplicial.{u}.Generator X n)
    (σ : TauCeti.SetLike.Face (simplex.{u} g.idx.down).triangulation.K)
    (hs : (simplicialCylinder.{u}.cell g.prism.idx).dim ⊤ =
      (simplicialCylinder.{u}.cell g.prism.idx).dim
        (atOne σ : (simplex.{u} g.idx.down).CylinderIdx) + 1)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    simplicialCylinder.intChainsLof (g.prism.face (atOne σ) hs)
        (simplicialCylinder.faceCoeff g.prism.idx (atOne σ) hs
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      (-1 : ℤ) ^ n • simplicialCylinder.intChainsLof (g.pushforward simplicialCylinderι₁)
        (Iso.orientationEquiv (simplicialCylinderι₁.iso g.idx) (Iso.idxIso _).map_top z) := by
  have hn : g.idx.down = n := simplex_dim_top.symm.trans g.dim_top
  -- The face `σ` has `n + 1` vertices, so it is the set of all vertices.
  obtain ⟨V, hV⟩ := σ
  obtain rfl : V = (Finset.univ : Finset (ULift.{u} (Fin (g.idx.down + 1)))) := by
    have h1 : (simplicialCylinder.{u}.cell g.prism.idx).dim ⊤ = n + 1 := g.dim_top_cylinder_cell
    have h2 : (simplicialCylinder.{u}.cell g.prism.idx).dim
        (atOne ⟨V, hV⟩ : (simplex.{u} g.idx.down).CylinderIdx) = V.card - 1 :=
      cylinder_dim_atOne _
    have h3 : V.card = V.card - 1 + 1 := card_face_simplex_eq ⟨V, hV⟩
    have h4 : V.card = g.idx.down + 1 := by omega
    exact coe_eq_univ_of_card_face_simplex_eq (σ := ⟨V, hV⟩) h4
  have hι : Iso.orientationEquiv (simplicialCylinderι₁.iso g.idx) (Iso.idxIso _).map_top z = z :=
    (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (simplicialCylinderι₁_iso g.idx) _
      (Iso.idxIso _).map_top) z).trans (LinearEquiv.congr_fun (Iso.orientationEquiv_id _ _) z)
  refine (intChainsLof_eq_of_eq (face_prism_atOne_univ g hV hs) _).trans ?_
  refine (congrArg _ ((LinearEquiv.congr_fun (Iso.orientationEquiv_congr (eqToHom_refl _ _) _
    (Iso.idxIso _).map_top) _).trans
      (LinearEquiv.congr_fun (Iso.orientationEquiv_id _ _) _))).trans ?_
  refine (congrArg _ (faceCoeff_cyl_atOne_univ _ hV hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [hn])
    ((intChainsLof_faceAt_top (g.pushforward simplicialCylinderι₁) _ z).trans (congrArg _ hι.symm))

/-! ### The prism map of chains -/

variable (X) in
open scoped Classical in
/-- The **prism map** of chains over `ℤ`, from degree `n` of the standard simplicial MF-set to
degree `n + 1` of `SymplecticGeometry.MFSet.simplicialCylinder`: it sends the summand of a
generator `g` to that of its prism, through the transport of orientations
`PLCell.orientationCylinderInterval ⊤`, `z ↦ z × [0, 1]`. -/
def intChainsPrism (n : ℕ) :
    simplicial.{u}.intChains X n →ₗ[ℤ] simplicialCylinder.{u}.intChains X (n + 1) :=
  DirectSum.toModule ℤ (simplicial.{u}.Generator X n) _ fun g =>
    simplicialCylinder.intChainsLof g.prism ∘ₗ
      ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap

variable (X) in
open scoped Classical in
/-- The prism map of chains is the sum over the generators `g` of the maps `z ↦ z × [0, 1]`
from the summand of `g` to that of its prism. -/
theorem intChainsPrism_def (n : ℕ) :
    intChainsPrism X n =
      (DirectSum.toModule ℤ (simplicial.{u}.Generator X n) _ fun g =>
        simplicialCylinder.intChainsLof g.prism ∘ₗ
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap :
        simplicial.{u}.intChains X n →ₗ[ℤ] simplicialCylinder.{u}.intChains X (n + 1)) :=
  (rfl)

/-- The prism map on the summand of a generator `g`: the summand of its prism, on the orientation
`z × [0, 1]`. -/
@[simp]
theorem intChainsPrism_intChainsLof {n : ℕ} (g : simplicial.{u}.Generator X n)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    intChainsPrism X n (simplicial.intChainsLof g z) =
      simplicialCylinder.intChainsLof g.prism
        ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z) := by
  classical
  rw [intChainsPrism_def, intChainsLof_def, DirectSum.toModule_lof]
  -- The summand of the prism is the orientation module of `interval ⊤` only up to unfolding
  -- `PLCell.cylinder`, so `LinearMap.comp_apply` is applied as a term.
  exact LinearMap.comp_apply ..

end MFSet

end SymplecticGeometry

end
