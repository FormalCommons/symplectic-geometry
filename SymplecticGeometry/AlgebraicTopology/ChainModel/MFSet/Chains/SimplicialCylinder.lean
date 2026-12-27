/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.CodimOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtOne

/-!
# The prism of a generator in the chains of the MF-set of simplices and their cylinders

A generator `g` of degree `n` of the chains of the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial` on a space `X` is a standard simplex `Δᵏ`, with `k = n`, and a
map `σ : Δᵏ → X`. Its **prism** (`SymplecticGeometry.MFSet.Generator.prism`) is its cylinder
generator `SymplecticGeometry.MFSet.Triangulation.cylinderGenerator` for the standard
triangulation: the generator of degree `n + 1` of the chains of the cylinder MF-set
`triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation` of the standard
triangulation `SymplecticGeometry.MFSet.simplicialTriangulation`, on the cylinder
`Δᵏ × Δ¹`, with the map `σ ∘ pr₁`. On orientations, the summand of `g` goes to that of its prism
by `PLCell.orientationCylinderInterval ⊤`, which sends an orientation `z` of `Δᵏ` to the product
orientation `z × [0, 1]`. Together these give the `ℤ`-linear prism map
`SymplecticGeometry.MFSet.intChainsPrism` from the chains of degree `n` of `simplicial` to the
chains of degree `n + 1` of the cylinder MF-set.

The face of the prism at the end `0`, the stratum `⊤ × {0}` of the cylinder, is the image of `g`
under the inclusion `SymplecticGeometry.MFSet.triangulationCylinderι₀` of the end `0`, with the sign
`(-1) ^ (n + 1)` (`SymplecticGeometry.MFSet.intChainsLof_face_prism_atZero_top`). This is the
face of the cylinder generator at the end `0`
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top`), on
which the transports of orientations along `simplicialTriangulation.cellIso` are identities
(`SymplecticGeometry.MFSet.orientationEquiv_simplicialTriangulation_cellIso_apply`). Its sign is
that of the incidence of the cylinder from `⊤ × Δ¹` to `⊤ × {0}`
(`PLCell.incidence_orientationCylinderInterval_atZero`). It is the term `z × 0` of the boundary
`∂(z × I) = ∂z × I + (-1) ^ n (z × 1 - z × 0)` of a prism, which Pardon uses in the proof of
[Pardon2016, Lemma 8.7.7].

The face of the prism at the end `1` is the image of `g` under the inclusion
`SymplecticGeometry.MFSet.triangulationCylinderι₁` of the end `1`, with the sign `(-1) ^ n`
(`SymplecticGeometry.MFSet.intChainsLof_face_prism_atOne`): the term `z × 1` of the same
boundary. The strata `σ × {1}` of the cylinder are indexed by the faces `σ` of the triangulation
of `Δᵏ`, and only the set of all vertices gives a stratum of codimension one
(`PLCell.coe_eq_univ_of_cylinder_dim_top_eq_dim_atOne_add_one`). The sign comes from the incidence
of the cylinder from `⊤ × Δ¹` to `σ × {1}`
(`PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`), read on the standard simplex
through `PLCell.cylinderFaceAtOneSimplexIso`, an increasing relabelling of vertices that keeps the
standard generator
(`PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`).

The face of the prism of a generator `g` of degree `n + 1` at the stratum `V × Δ¹` of the
cylinder, for a stratum `V` of codimension one of the simplex, is the prism of the face of `g` at
`V`, and its coefficient is `w × [0, 1]` for `w` the coefficient of that face of `g` on `z`, with
no sign (`SymplecticGeometry.MFSet.intChainsLof_face_prism_interval`), as for the cylinder
generator of any ordered triangulation
(`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval`). These
are the terms `∂z × I` of the boundary of a prism above.

The boundary of the prism map assembles these three computations
(`SymplecticGeometry.MFSet.intDifferential_comp_intChainsPrism`): the strata of codimension one of
the cylinder `Δᵏ × Δ¹` are the end `⊤ × {0}`, the end `σ × {1}` for the set `σ` of all vertices, and
the strata `V × Δ¹` for `V` of codimension one in `Δᵏ`
(`SymplecticGeometry.PLCell.finsum_codimOne_cylinder`), so that, as linear maps,
`∂ ∘ P = (-1) ^ n • (ι₁ - ι₀) + P ∘ ∂` in degree `n`, where the last term is absent for `n = 0`
(`SymplecticGeometry.MFSet.intDifferential_comp_intChainsPrism_zero`). These are proved on the
summands of the generators by `SymplecticGeometry.MFSet.intChains_hom_ext`.

## Main definitions

* `SymplecticGeometry.MFSet.Generator.prism`: the prism of a generator of `simplicial`.
* `SymplecticGeometry.MFSet.intChainsPrism`: the prism map of chains over `ℤ`.

## Main results

* `SymplecticGeometry.MFSet.intChainsPrism_intChainsLof`: the prism map on the summand of a
  generator.
* `SymplecticGeometry.MFSet.intChainsLof_face_prism_atZero_top`: the face of the prism at the
  end `0`, with its coefficient, as a chain.
* `SymplecticGeometry.MFSet.Generator.face_prism_atOne_univ`,
  `SymplecticGeometry.MFSet.faceCoeff_cyl_atOne_univ`,
  `SymplecticGeometry.MFSet.intChainsLof_face_prism_atOne`: the face of the prism at the end `1`,
  its coefficient, and both together as a chain.
* `SymplecticGeometry.MFSet.intChainsLof_face_prism_interval`: the face of the prism at
  `V × Δ¹`, with its coefficient, as a chain.
* `SymplecticGeometry.MFSet.intDifferential_intChainsLof_prism`: the boundary of the prism of a
  generator, as the faces at the two ends and a sum over the faces along the interval.
* `SymplecticGeometry.MFSet.intDifferential_comp_intChainsPrism`,
  `SymplecticGeometry.MFSet.intDifferential_comp_intChainsPrism_zero`: the boundary of the prism
  map, `∂ ∘ P = (-1) ^ n • (ι₁ - ι₀) + P ∘ ∂` in degree `n`, as an equality of linear maps.
* `SymplecticGeometry.MFSet.intDifferential_intChainsPrism`,
  `SymplecticGeometry.MFSet.intDifferential_intChainsPrism_zero`: the same on a chain `x`,
  `∂ (P x) = (-1) ^ n (ι₁ x - ι₀ x) + P (∂ x)`.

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

open PLCell PLCell.CylinderIdx TriangulationCylinderIdx

variable {X : Type v} [TopologicalSpace X]

/-- The cylinder MF-set `stdCyl` of the standard triangulation of the standard simplices. -/
local notation "stdCyl" =>
  triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation

/-- The inclusion of the standard simplicial MF-set at the end `0` of `stdCyl`. -/
local notation "stdCylι₀" =>
  triangulationCylinderι₀ simplicialTriangulation isOrdered_simplicialTriangulation

/-- The inclusion of the standard simplicial MF-set at the end `1` of `stdCyl`. -/
local notation "stdCylι₁" =>
  triangulationCylinderι₁ simplicialTriangulation isOrdered_simplicialTriangulation

/-- The transport of orientations along the isomorphism `simplicialTriangulation.cellIso n` from
the standard simplex to itself is the identity. -/
theorem orientationEquiv_simplicialTriangulation_cellIso_apply (n : simplicial.{u}.ι)
    (s : (simplex.{u} n.down).Idx) (h : (simplicialTriangulation.cellIso n).idxIso s = s)
    (z : (simplex.{u} n.down).orientation s) :
    Iso.orientationEquiv (simplicialTriangulation.cellIso n) h z = z :=
  (LinearEquiv.congr_fun (Iso.orientationEquiv_congr (simplicialTriangulation_cellIso n) h
    -- `OrderIso.refl_apply` does not match the coercion that `id_idxIso` leaves.
    (by rw [id_idxIso]; rfl)) z).trans
    (LinearEquiv.congr_fun (Iso.orientationEquiv_id s _) z)

namespace Generator

/-- The **prism** of a generator `g` of degree `n` of the standard simplicial MF-set, on the
standard simplex `Δᵏ` with the map `σ`: the cylinder generator
(`SymplecticGeometry.MFSet.Triangulation.cylinderGenerator`) of `g` for the standard
triangulation, of degree `n + 1`, with the index `cyl ⟨k⟩` of the cylinder `Δᵏ × Δ¹` and the map
`σ ∘ pr₁`. -/
abbrev prism {n : ℕ} (g : simplicial.{u}.Generator X n) : (stdCyl).Generator X (n + 1) :=
  simplicialTriangulation.cylinderGenerator isOrdered_simplicialTriangulation g

/-- The face of the prism of a generator `g` at the end `1`, the stratum `σ × {1}` for the set `σ`
of all vertices of the standard simplex, is the face at the greatest stratum of the image of `g`
under the inclusion `triangulationCylinderι₁` of the end `1`. -/
theorem face_prism_atOne_univ {n : ℕ} (g : simplicial.{u}.Generator X n)
    (hV : (Finset.univ : Finset (ULift.{u} (Fin (g.idx.down + 1)))) ∈
      (simplex.{u} g.idx.down).triangulation.K)
    (hs : ((stdCyl).cell g.prism.idx).dim ⊤ =
      ((stdCyl).cell g.prism.idx).dim
        (atOne ⟨_, hV⟩ : (simplex.{u} g.idx.down).CylinderIdx) + 1) :
    g.prism.face (atOne ⟨_, hV⟩) hs =
      (g.pushforward stdCylι₁).faceAt ⊤ (g.pushforward stdCylι₁).dim_top :=
  -- Both faces have the index `one (univ.card - 1)`, by definition. As in
  -- `Triangulation.face_cylinderGenerator_atZero_top`, the goal is not type-correct at the
  -- transparency of `rw`; hence `erw`.
  Generator.ext rfl fun x => by
    erw [eqToHom_refl, CategoryTheory.id_apply, face_map_apply, faceAt_map_apply,
      pushforward_map_apply, Triangulation.cylinderGenerator_map_apply,
      Triangulation.generatorMap_apply,
      triangulationCylinder_simplicialTriangulation_faceIso_cyl_atOne,
      fst_inv_cylinderFaceAtOneSimplexIso_apply, triangulationCylinderι₁_iso, IsIso.inv_id,
      CategoryTheory.id_apply, triangulationCylinder_faceIso_one, coe_inv_simplexFaceIso_apply]
    -- The two sides differ only in the cell, equal by definition, in which `x` is read.
    rfl

end Generator

open Generator

/-- `SymplecticGeometry.MFSet.faceCoeff_apply` for the cylinder MF-set at the index `cyl ⟨k⟩`, with
its cell written as the cylinder `(PLCell.simplex k).cylinder`, in which the incidences and
transports of orientations of the cylinder are stated. -/
theorem triangulationCylinder_simplicialTriangulation_faceCoeff_cyl_apply (k : ℕ)
    (s : (simplex.{u} k).CylinderIdx)
    (hs : (simplex.{u} k).cylinder.dim ⊤ = (simplex.{u} k).cylinder.dim s + 1) (hsl : s < ⊤)
    (z : (simplex.{u} k).cylinder.orientation ⊤) :
    (stdCyl).faceCoeff (cyl ⟨k⟩) s hs z =
      Iso.orientationEquiv ((stdCyl).faceIso (cyl ⟨k⟩) s) (Iso.idxIso _).map_top
        (((simplex.{u} k).cylinder.faceOrientationEquiv s ⊤).symm
          ((simplex.{u} k).cylinder.incidence hsl hs z)) :=
  faceCoeff_apply (Y := stdCyl) (cyl ⟨k⟩) s hs hsl z

/-- The coefficient of the face of the cylinder `cyl ⟨k⟩` at the end `1`, the stratum `σ × {1}` for
the set `σ` of all vertices of the standard simplex, on the orientation `z × [0, 1]` of the
cylinder given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ k` times the transport of
`z` to the face at the greatest stratum of the simplex `one k`. -/
theorem faceCoeff_cyl_atOne_univ (k : ℕ)
    (hV : (Finset.univ : Finset (ULift.{u} (Fin (k + 1)))) ∈ (simplex.{u} k).triangulation.K)
    (hs : ((stdCyl).cell (cyl ⟨k⟩)).dim ⊤ =
      ((stdCyl).cell (cyl ⟨k⟩)).dim (atOne ⟨_, hV⟩ : (simplex.{u} k).CylinderIdx) + 1)
    (z : (simplex.{u} k).orientation ⊤) :
    (stdCyl).faceCoeff (cyl ⟨k⟩) (atOne ⟨_, hV⟩) hs
        ((simplex.{u} k).orientationCylinderInterval ⊤ z) =
      (-1 : ℤ) ^ k • (stdCyl).faceOrientationEquiv (one k) ⊤ z := by
  have hsl : (atOne ⟨_, hV⟩ : (simplex.{u} k).CylinderIdx) < interval ⊤ :=
    atOne_lt_interval_iff.mpr (PreAbstractSimplicialComplex.self_mem_simplex.mpr
      (Finset.univ_nonempty (α := ULift.{u} (Fin (k + 1)))))
  refine (triangulationCylinder_simplicialTriangulation_faceCoeff_cyl_apply k _ hs hsl _).trans ?_
  -- `stdSimplexIsoSimplex` is unfolded to `stdSimplexCongr`, whose orientation map is known
  -- (`Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`, used below).
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_congr
    ((triangulationCylinder_simplicialTriangulation_faceIso_cyl_atOne ⟨k⟩ _).trans
      ((cylinderFaceAtOneSimplexIso_def _).trans
        (congrArg (cylinderFaceAtOneIso _ ≫ ·) (stdSimplexIsoSimplex_def _))))
    _ (Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (Iso.orientationEquiv_comp _ _ (Iso.idxIso _).map_top
    (Iso.idxIso _).map_top _) _).trans ?_
  erw [LinearEquiv.trans_apply,
    orientationEquiv_cylinderFaceAtOneIso_incidence_atOne (X := simplex.{u} k) hsl hs z]
  -- The cell of `one k` and its face identifications are those of `simplicial` by definition.
  have h1 : (stdCyl).faceOrientationEquiv (one k) ⊤ (stdSimplexOrientation ⊤) =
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
      (stdSimplexEnum ((Fintype.card_coe _).trans (card_face_simplex_eq
        (⟨_, hV⟩ : TauCeti.SetLike.Face (simplex.{u} k).triangulation.K)))).symm
      (OrderIso.map_top _))).trans ?_
  obtain ⟨c, rfl⟩ := exists_zsmul_stdSimplexOrientation_eq (V := (⊤ : (simplex.{u} k).Idx)) z
  refine Eq.trans ?_ (congrArg ((-1 : ℤ) ^ k • ·)
    ((((stdCyl).faceOrientationEquiv (one k) ⊤).map_smul c _).trans
      (congrArg (c • ·) h1))).symm
  refine (congrArg (· • _) ?_).trans (smul_smul _ _ _).symm
  rw [Submodule.coe_smul, map_zsmul, toFinsetFinsupp_stdSimplexOrientation_simplex,
    simplex_dim_top, smul_apply, coe_top_simplex, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **The face of the prism at the end `0`.** The face of the prism of a generator `g` of degree
`n` of the standard simplicial MF-set at the stratum `⊤ × {0}` of the cylinder, on the coefficient
of that face applied to the orientation `z × [0, 1]` of the prism, is `(-1) ^ (n + 1)` times the
image of `g` under the inclusion `triangulationCylinderι₀` of the end `0`, on `z`. This is
`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_atZero_top` for the
standard triangulation, whose isomorphisms `simplicialTriangulation.cellIso` are identities. -/
theorem intChainsLof_face_prism_atZero_top {n : ℕ} (g : simplicial.{u}.Generator X n)
    (hs : ((stdCyl).cell g.prism.idx).dim ⊤ =
      ((stdCyl).cell g.prism.idx).dim
        (atZero ⊤ : (simplex.{u} g.idx.down).CylinderIdx) + 1)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    (stdCyl).intChainsLof (g.prism.face (atZero ⊤) hs)
        ((stdCyl).faceCoeff g.prism.idx (atZero ⊤) hs
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      (-1 : ℤ) ^ (n + 1) • (stdCyl).intChainsLof (g.pushforward stdCylι₀)
        (Iso.orientationEquiv ((stdCylι₀).iso g.idx) (Iso.idxIso _).map_top z) := by
  have h := simplicialTriangulation.intChainsLof_face_cylinderGenerator_atZero_top
    isOrdered_simplicialTriangulation g hs z
  rw [orientationEquiv_simplicialTriangulation_cellIso_apply] at h
  -- `h` reads the cell of `g` as `simplicialTriangulation.cell g.idx`, which is the standard
  -- simplex by definition (`simplicialTriangulation_cell`).
  exact h

/-- **The face of the prism at the end `1`.** Let `g` be a generator of degree `n` of the standard
simplicial MF-set, and `σ` a face of the triangulation of its simplex such that `σ × {1}` is a
stratum of codimension one of the cylinder (the proof shows that `σ` is then the set of all
vertices). The face of the prism of `g` at `σ × {1}`, on the coefficient of that face applied to
the orientation `z × [0, 1]` of the prism, is `(-1) ^ n` times the image of `g` under the inclusion
`triangulationCylinderι₁` of the end `1`, on `z`. -/
theorem intChainsLof_face_prism_atOne {n : ℕ} (g : simplicial.{u}.Generator X n)
    (σ : TauCeti.SetLike.Face (simplex.{u} g.idx.down).triangulation.K)
    (hs : ((stdCyl).cell g.prism.idx).dim ⊤ =
      ((stdCyl).cell g.prism.idx).dim
        (atOne σ : (simplex.{u} g.idx.down).CylinderIdx) + 1)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    (stdCyl).intChainsLof (g.prism.face (atOne σ) hs)
        ((stdCyl).faceCoeff g.prism.idx (atOne σ) hs
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      (-1 : ℤ) ^ n • (stdCyl).intChainsLof (g.pushforward stdCylι₁)
        (Iso.orientationEquiv ((stdCylι₁).iso g.idx) (Iso.idxIso _).map_top z) := by
  have hn : g.idx.down = n := simplex_dim_top.symm.trans g.dim_top
  -- Only the set of all vertices gives a stratum `σ × {1}` of codimension one.
  obtain ⟨V, hV⟩ := σ
  obtain rfl : V = (Finset.univ : Finset (ULift.{u} (Fin (g.idx.down + 1)))) :=
    coe_eq_univ_of_cylinder_dim_top_eq_dim_atOne_add_one (σ := ⟨V, hV⟩) hs
  refine (intChainsLof_congr (face_prism_atOne_univ g hV hs) HEq.rfl).trans ?_
  refine (congrArg _ (faceCoeff_cyl_atOne_univ _ hV hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [hn])
    ((intChainsLof_faceAt_top (g.pushforward stdCylι₁) _ z).trans
      (congrArg _ (orientationEquiv_triangulationCylinderι₁_iso_apply _ _ g.idx ⊤ _ z).symm))

/-! ### The prism map of chains -/

variable (X) in
open scoped Classical in
/-- The **prism map** of chains over `ℤ`, from degree `n` of the standard simplicial MF-set to
degree `n + 1` of the cylinder MF-set of the standard triangulation: it sends the summand of a
generator `g` to that of its prism, through the transport of orientations
`PLCell.orientationCylinderInterval ⊤`, `z ↦ z × [0, 1]`. -/
def intChainsPrism (n : ℕ) :
    simplicial.{u}.intChains X n →ₗ[ℤ] (stdCyl).intChains X (n + 1) :=
  DirectSum.toModule ℤ (simplicial.{u}.Generator X n) _ fun g =>
    (stdCyl).intChainsLof g.prism ∘ₗ
      ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap

variable (X) in
open scoped Classical in
/-- The prism map of chains is the sum over the generators `g` of the maps `z ↦ z × [0, 1]`
from the summand of `g` to that of its prism. -/
theorem intChainsPrism_def (n : ℕ) :
    intChainsPrism X n =
      (DirectSum.toModule ℤ (simplicial.{u}.Generator X n) _ fun g =>
        (stdCyl).intChainsLof g.prism ∘ₗ
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap :
        simplicial.{u}.intChains X n →ₗ[ℤ] (stdCyl).intChains X (n + 1)) :=
  (rfl)

/-- The prism map on the summand of a generator `g`: the summand of its prism, on the orientation
`z × [0, 1]`. -/
@[simp]
theorem intChainsPrism_intChainsLof {n : ℕ} (g : simplicial.{u}.Generator X n)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    intChainsPrism X n (simplicial.intChainsLof g z) =
      (stdCyl).intChainsLof g.prism
        ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z) := by
  classical
  rw [intChainsPrism_def, intChainsLof_def, DirectSum.toModule_lof]
  -- The summand of the prism is the orientation module of `interval ⊤` only up to unfolding
  -- `PLCell.cylinder`, so `LinearMap.comp_apply` is applied as a term.
  exact LinearMap.comp_apply ..

/-! ### The faces of the prism along the interval -/

/-- **The face of the prism along the interval.** For a generator `g` of degree `n + 1` of the
standard simplicial MF-set and a stratum `V` of codimension one of its simplex, the face of the
prism of `g` at the stratum `V × Δ¹` of the cylinder, on the coefficient of that face applied to
the orientation `z × [0, 1]` of the prism, is the image under the prism map of the face of `g` at
`V`, on the coefficient of that face applied to `z`. There is no sign. This is
`SymplecticGeometry.MFSet.Triangulation.intChainsLof_face_cylinderGenerator_interval` for the
standard triangulation, whose isomorphisms `simplicialTriangulation.cellIso` are identities. -/
theorem intChainsLof_face_prism_interval {n : ℕ} (g : simplicial.{u}.Generator X (n + 1))
    (V : (simplex.{u} g.idx.down).Idx)
    (hV : (simplicial.{u}.cell g.idx).dim ⊤ = (simplicial.{u}.cell g.idx).dim V + 1)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    (stdCyl).intChainsLof
        (g.prism.face (interval V) (cylinder_dim_interval_eq_add_one hV))
        ((stdCyl).faceCoeff g.prism.idx (interval V)
          (cylinder_dim_interval_eq_add_one hV)
          ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      intChainsPrism X n
        (simplicial.intChainsLof (g.face V hV) (simplicial.faceCoeff g.idx V hV z)) := by
  -- The goal is not type-correct at the transparency of `rw`, as the cell of the prism is the
  -- cylinder on the standard simplex only by unfolding; so the steps are terms.
  refine (congrArg _ (congrArg _ (congrArg _
    (orientationEquiv_simplicialTriangulation_cellIso_apply g.idx ⊤ _ z).symm))).trans
    (((simplicialTriangulation.intChainsLof_face_cylinderGenerator_interval
      isOrdered_simplicialTriangulation g V hV z).trans (congrArg _ (congrArg _ ?_))).trans
      (intChainsPrism_intChainsLof _ _).symm)
  exact orientationEquiv_simplicialTriangulation_cellIso_apply _ ⊤ _ _

/-! ### The boundary of the prism -/

/-- The boundary of the prism of a generator `g` of degree `n`, on the orientation `z × [0, 1]`:
`(-1) ^ n` times the difference of the images of `g` on `z` under the maps of chains induced by
`triangulationCylinderι₁` and `triangulationCylinderι₀`, plus the sum, over the strata `V` of
codimension one of the simplex, of the faces of the prism at `V × Δ¹` on the coefficients of
those faces applied to `z × [0, 1]`. -/
theorem intDifferential_intChainsLof_prism {n : ℕ} (g : simplicial.{u}.Generator X n)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    (stdCyl).intDifferential X n ((stdCyl).intChainsLof g.prism
        ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) =
      (-1 : ℤ) ^ n • (intChainsPushforward stdCylι₁ n (simplicial.intChainsLof g z) -
        intChainsPushforward stdCylι₀ n (simplicial.intChainsLof g z)) +
      ∑ᶠ V : {V : (simplex.{u} g.idx.down).Idx //
          (simplex.{u} g.idx.down).dim ⊤ = (simplex.{u} g.idx.down).dim V + 1},
        (stdCyl).intChainsLof
          (g.prism.face (interval V.val) (cylinder_dim_interval_eq_add_one V.property))
          ((stdCyl).faceCoeff g.prism.idx (interval V.val)
            (cylinder_dim_interval_eq_add_one V.property)
            ((simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z)) := by
  refine (intDifferential_intChainsLof _ _).trans
    ((finsum_codimOne_cylinder (simplex.{u} g.idx.down) _).trans ?_)
  refine congrArg₂ (· + ·) ?_ rfl
  -- The only stratum `σ × {1}` of codimension one is that of the set of all vertices.
  refine (congrArg₂ (· + ·) (intChainsLof_face_prism_atZero_top g _ z)
    ((finsum_unique _).trans (intChainsLof_face_prism_atOne g _ _ z))).trans ?_
  rw [intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof, pow_succ, mul_neg_one,
    neg_smul, smul_sub]
  abel

variable (X) in
/-- **The boundary of the prism in degree `0`.** The differential of the cylinder after the prism
map, from the chains of degree `0` of the standard simplicial MF-set, is the difference of the
maps of chains induced by the inclusions `triangulationCylinderι₁` and `triangulationCylinderι₀` of
the
two ends: `∂ ∘ P = ι₁ - ι₀`. -/
theorem intDifferential_comp_intChainsPrism_zero :
    (stdCyl).intDifferential X 0 ∘ₗ intChainsPrism.{u} X 0 =
      intChainsPushforward stdCylι₁ 0 -
        intChainsPushforward stdCylι₀ 0 := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  have hn : (simplex.{u} g.idx.down).dim ⊤ = 0 := g.dim_top
  -- The standard simplex `Δ⁰` has no stratum of codimension one.
  have : IsEmpty {V : (simplex.{u} g.idx.down).Idx //
      (simplex.{u} g.idx.down).dim ⊤ = (simplex.{u} g.idx.down).dim V + 1} :=
    ⟨fun V => by have := V.property; omega⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [intChainsPrism_intChainsLof, intDifferential_intChainsLof_prism, pow_zero, one_smul,
    finsum_of_isEmpty, add_zero]

/-- The boundary of the prism in degree `0`, on a chain `x`: `∂ (P x) = ι₁ x - ι₀ x`. -/
theorem intDifferential_intChainsPrism_zero (x : simplicial.{u}.intChains X 0) :
    (stdCyl).intDifferential X 0 (intChainsPrism X 0 x) =
      intChainsPushforward stdCylι₁ 0 x -
        intChainsPushforward stdCylι₀ 0 x :=
  LinearMap.congr_fun (intDifferential_comp_intChainsPrism_zero X) x

variable (X) in
/-- **The boundary of the prism.** The differential of the cylinder after the prism map, from the
chains of degree `n + 1` of the standard simplicial MF-set, is `(-1) ^ (n + 1)` times the
difference of the maps of chains induced by the inclusions `triangulationCylinderι₁` and
`triangulationCylinderι₀` of the two ends, plus the prism map after the differential:
`∂ ∘ P = (-1) ^ (n + 1) • (ι₁ - ι₀) + P ∘ ∂`. This is the boundary of a prism
`∂(z × I) = ∂z × I + (-1) ^ (n + 1) (z × 1 - z × 0)` in the proof of [Pardon2016, Lemma 8.7.7]. -/
theorem intDifferential_comp_intChainsPrism (n : ℕ) :
    (stdCyl).intDifferential X (n + 1) ∘ₗ intChainsPrism.{u} X (n + 1) =
      (-1 : ℤ) ^ (n + 1) • (intChainsPushforward stdCylι₁ (n + 1) -
          intChainsPushforward stdCylι₀ (n + 1)) +
        intChainsPrism X n ∘ₗ simplicial.intDifferential X n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]
  rw [intChainsPrism_intChainsLof, intDifferential_intChainsLof_prism, intDifferential_intChainsLof,
    map_finsum _ (Set.toFinite _)]
  exact congrArg _ (finsum_congr fun V => intChainsLof_face_prism_interval g V.val V.property z)

/-- The boundary of the prism, on a chain `x` of degree `n + 1`:
`∂ (P x) = (-1) ^ (n + 1) (ι₁ x - ι₀ x) + P (∂ x)`. -/
theorem intDifferential_intChainsPrism {n : ℕ} (x : simplicial.{u}.intChains X (n + 1)) :
    (stdCyl).intDifferential X (n + 1) (intChainsPrism X (n + 1) x) =
      (-1 : ℤ) ^ (n + 1) • (intChainsPushforward stdCylι₁ (n + 1) x -
          intChainsPushforward stdCylι₀ (n + 1) x) +
        intChainsPrism X n (simplicial.intDifferential X n x) :=
  LinearMap.congr_fun (intDifferential_comp_intChainsPrism X n) x

end MFSet

end SymplecticGeometry

end
