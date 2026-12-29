/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Data
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.CodimOne

/-!
# The cylinder generators of a family over the cylinder MF-set

Let `τ` be a triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S`, `φ : F.HomAlong a G` a
map of families along `a`, and `d : Family.CylinderData φ H` cylinder data of `φ` in a family `H`
over the cylinder MF-set `triangulationCylinder a`. A generator `g` of degree `n` of the chains of
`F`, with index `i` and element `x`, has a **cylinder generator**
`SymplecticGeometry.MFSet.Family.CylinderData.cylinderGenerator`: the generator of degree `n + 1`
of the chains of `H` with the index `cyl i` of the cylinder on the triangulated cell `τ.cell i`,
and the element `d.app i x`.

This file computes its faces of the three kinds, from the compatibilities of the cylinder data.

* At the end `0`, the stratum `⊤ × {0}`, the face is the face at the greatest stratum of the image
  `g.pushforward d.ψ₀` of `g` under the morphism over the inclusion of the end `0`. On the
  coefficient of that face applied to the orientation `w × [0, 1]`, for `w` the transport of an
  orientation `z` of the cell of `g`, it gives `(-1) ^ (n + 1)` times that image on `z`.
* Along the interval, at the stratum `s × Δ¹` for a stratum `s` of codimension one of the cell of
  `g`, the face is the cylinder generator of the face of `g` at `s`, and with the coefficients of
  the two faces there is no sign.
* At the end `1`, at the stratum `c × {1}` for a simplex `c` of dimension `n` of the triangulating
  complex of the cell of `g`, the face is the image under the morphism `d.ψ₁` over the inclusion
  of the end `1` of the generator `φ.generator g.idx g.val c` of `G` along `φ` at `c`. With the
  coefficient of that face applied to `w × [0, 1]` it is `(-1) ^ n` times the coefficient of `c`
  in `w`, times the image under the map of chains of `d.ψ₁` of the summand of that generator on
  the standard orientation carried along `a.iso g.idx c`. Summed over the strata of codimension
  one at the end `1`, these faces give `(-1) ^ n` times the image under the map of chains of `d.ψ₁`
  of the image of `g` on `z` under the map of chains along `φ`.

The definitions and proofs follow those that the library first gave for the families of continuous
maps from the cells and the assignment by dimension, with the compatibilities of the cylinder data
in place of the computations of the cylinder lift; that case is now the instance at
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData`. The face coefficients are those of
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`,
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval` and
`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`. The expansion of the map of chains
along `φ` as a sum over the simplices follows the proof of
`SymplecticGeometry.MFSet.Triangulation.intChainsAlong_cellMapFamilyHomAlong_intChainsLof`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.CylinderData.cylinderGenerator`: the cylinder generator of a
  generator of a family, for cylinder data.

## Main results

* `SymplecticGeometry.MFSet.Family.CylinderData.cylinderGenerator_map`: the cylinder generator
  is natural in morphisms of families that carry the maps of one cylinder data to another's.
* `SymplecticGeometry.MFSet.Family.CylinderData.face_cylinderGenerator_atZero_top`,
  `SymplecticGeometry.MFSet.Family.CylinderData.intChainsLof_face_cylinderGenerator_atZero_top`:
  the face of the cylinder generator at the end `0`, and its summand with the face coefficient.
* `SymplecticGeometry.MFSet.Family.CylinderData.face_cylinderGenerator_interval`,
  `SymplecticGeometry.MFSet.Family.CylinderData.intChainsLof_face_cylinderGenerator_interval`:
  the same along the interval.
* `SymplecticGeometry.MFSet.Family.CylinderData.face_cylinderGenerator_atOne`,
  `SymplecticGeometry.MFSet.Family.CylinderData.intChainsLof_face_cylinderGenerator_atOne`: the
  same at the end `1`.
* `SymplecticGeometry.MFSet.Family.CylinderData.finsum_intChainsLof_face_cylinderGenerator_atOne`:
  the sum of the faces at the end `1`, with their coefficients.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

namespace SymplecticGeometry

universe u v v' v''

namespace MFSet

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation} {a : τ.SimplexAssignment S}

namespace Family.CylinderData

variable {F : Family.{u, v} Y} {G : Family.{u, v'} S} {φ : F.HomAlong a G}
  {H : Family.{u, v''} (triangulationCylinder a)} (d : CylinderData φ H)

/-- The **cylinder generator** of a generator `g` of degree `n` of a family `F` over `Y`, for
cylinder data `d` of a map along `a` from `F`, in a family `H` over `triangulationCylinder a`: the
generator of degree `n + 1` of `H` with the index `cyl g.idx` of the cylinder on the triangulated
cell `τ.cell g.idx`, and the element `d.app g.idx g.val`.

It is `implicit_reducible`, so that its summand, the orientation module of the greatest stratum of
the cylinder, is seen as such wherever it is the type of an argument. -/
@[expose, implicit_reducible]
def cylinderGenerator {n : ℕ} (g : F.Generator n) : H.Generator (n + 1) where
  idx := cyl g.idx
  dim_top := Triangulation.dim_top_cylinder_cell a g
  val := d.app g.idx g.val

/-- The index of the cylinder generator of `g` is the cylinder `cyl g.idx`. -/
@[simp]
theorem cylinderGenerator_idx {n : ℕ} (g : F.Generator n) :
    (d.cylinderGenerator g).idx = cyl g.idx :=
  (rfl)

/-- The element of the cylinder generator of `g` is the map of the cylinder data at the element of
`g`. -/
@[simp]
theorem cylinderGenerator_val {n : ℕ} (g : F.Generator n) :
    (d.cylinderGenerator g).val = d.app g.idx g.val :=
  (rfl)

/-- **Naturality of the cylinder generator.** For cylinder data `d` of `φ` in `H` and `d'` of `φ'`
in `H'`, and morphisms of families `α` from `F` to `F'` over `Y` and `γ` from `H` to `H'` over
the cylinder MF-set that carry the maps of `d` to those of `d'`, the cylinder generator for `d'`
of the image of `g` under `α` is the image under `γ` of the cylinder generator of `g` for `d`. -/
theorem cylinderGenerator_map {F' : Family.{u, v} Y} {G' : Family.{u, v'} S}
    {φ' : F'.HomAlong a G'} {H' : Family.{u, v''} (triangulationCylinder a)}
    (d' : CylinderData φ' H') (α : F.Hom F') (γ : H.Hom H')
    (h : ∀ (i : Y.ι) (x : F.obj i), γ.app (cyl i) (d.app i x) = d'.app i (α.app i x)) {n : ℕ}
    (g : F.Generator n) :
    d'.cylinderGenerator (g.map α) = (d.cylinderGenerator g).map γ :=
  Generator.ext rfl (h g.idx g.val).symm

/-- The face of the cylinder generator of `g` at the end `0`, the stratum `⊤ × {0}`, is the face
at the greatest stratum of the image of `g` under the morphism `d.ψ₀` over the inclusion of the
end `0`. -/
theorem face_cylinderGenerator_atZero_top {n : ℕ} (g : F.Generator n)
    (hs : ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim ⊤ =
      ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1) :
    (d.cylinderGenerator g).face (atZero ⊤) hs =
      (g.pushforward d.ψ₀).faceAt ⊤ (g.pushforward d.ψ₀).dim_top :=
  -- Both faces have the index `zero (Y.faceIdx g.idx ⊤)`; their elements are the restriction at
  -- `⊤ × {0}` of `d.app g.idx g.val` and the restriction at `⊤` of `d.ψ₀.app g.idx g.val`, which
  -- agree with `d.ψ₀.app g.idx g.val` up to casts.
  Generator.ext rfl (eq_of_heq ((cast_heq _ _).trans
    ((d.res_atZero_top_heq g.idx g.val).trans
      ((cast_heq _ _).symm.trans (heq_of_eq (H.cast_res_top _ (d.ψ₀.app g.idx g.val)))).symm)))

/-- **The face of the cylinder generator at the end `0`.** For cylinder data `d` and a generator
`g` of degree `n`, the face of the cylinder generator of `g` at the stratum `⊤ × {0}` of the
cylinder, on the coefficient of that face applied to the orientation `w × [0, 1]`, for `w` the
transport of `z` along `τ.cellIso g.idx`, is `(-1) ^ (n + 1)` times the image of `g` under the
morphism `d.ψ₀` over the inclusion of the end `0`, on the transport of `z` to its cell. -/
theorem intChainsLof_face_cylinderGenerator_atZero_top {n : ℕ} (g : F.Generator n)
    (hs : ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim ⊤ =
      ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim
        (atZero ⊤ : (τ.cell g.idx).CylinderIdx) + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    H.intChainsLof ((d.cylinderGenerator g).face (atZero ⊤) hs)
        ((triangulationCylinder a).faceCoeff (d.cylinderGenerator g).idx (atZero ⊤) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ (n + 1) • H.intChainsLof (g.pushforward d.ψ₀)
        (PLCell.Iso.orientationEquiv ((triangulationCylinderι₀ a).iso g.idx)
          (PLCell.Iso.idxIso _).map_top z) := by
  refine (intChainsLof_congr (d.face_cylinderGenerator_atZero_top g hs) HEq.rfl).trans ?_
  refine (congrArg _ (Triangulation.faceCoeff_cyl_atZero_top a g.idx hs z)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [g.dim_top])
    ((intChainsLof_faceAt_top (g.pushforward d.ψ₀) _ z).trans
      (congrArg _ (orientationEquiv_triangulationCylinderι₀_iso_apply a g.idx ⊤ _ z).symm))

/-- The face of the cylinder generator of a generator `g` of degree `n + 1` at the stratum
`s × Δ¹` of the cylinder, for a stratum `s` of codimension one of the cell of `g`, is the cylinder
generator of the face of `g` at `s`. -/
theorem face_cylinderGenerator_interval {n : ℕ} (g : F.Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (d.cylinderGenerator g).face (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs) =
      d.cylinderGenerator (g.face s hs) :=
  -- Both generators have the index `cyl (Y.faceIdx g.idx s)`, and their elements agree by the
  -- compatibility of the cylinder data along the interval.
  Generator.ext rfl ((d.res_interval g.idx s g.val).trans
    (congrArg (d.app (Y.faceIdx g.idx s)) (Generator.face_val g s hs).symm))

/-- **The face of the cylinder generator along the interval.** For cylinder data `d`, a generator
`g` of degree `n + 1` and a stratum `s` of codimension one of its cell, the face of the cylinder
generator of `g` at the stratum `s × Δ¹` of the cylinder, on the coefficient of that face applied
to the orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`, is the
cylinder generator of the face of `g` at `s`, on the orientation `w' × [0, 1]`, for `w'` the
transport along `τ.cellIso` of the coefficient of that face of `g` on `z`. There is no sign. -/
theorem intChainsLof_face_cylinderGenerator_interval {n : ℕ} (g : F.Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    H.intChainsLof
        ((d.cylinderGenerator g).face (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs))
        ((triangulationCylinder a).faceCoeff (d.cylinderGenerator g).idx (interval s)
          (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) hs)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      H.intChainsLof (d.cylinderGenerator (g.face s hs))
        ((τ.cell (Y.faceIdx g.idx s)).orientationCylinderInterval ⊤
          ((τ.cellIso (Y.faceIdx g.idx s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
            (Y.faceCoeff g.idx s hs z))) :=
  (intChainsLof_congr (d.face_cylinderGenerator_interval g s hs) HEq.rfl).trans
    (congrArg _ (Triangulation.faceCoeff_cyl_interval a g.idx s hs z))

/-- The face of the cylinder generator of a generator `g` of degree `n` at the stratum `c × {1}`,
for a simplex `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`, is the image
under the morphism `d.ψ₁` over the inclusion of the end `1` of the generator of `G` along `φ` at
`c`. -/
theorem face_cylinderGenerator_atOne {n : ℕ} (g : F.Generator n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim ⊤ =
      ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1) :
    (d.cylinderGenerator g).face (atOne c.val) hs =
      (φ.generator g.idx g.val c).pushforward d.ψ₁ :=
  -- Both generators have the index `one (a.idx g.idx c)`, and their elements agree by the
  -- compatibility of the cylinder data at the end `1`.
  Generator.ext rfl ((Generator.face_val (d.cylinderGenerator g) (atOne c.val) hs).trans
    (d.res_atOne g.idx c.val g.val))

/-- **The face of the cylinder generator at the end `1`.** For cylinder data `d`, a generator `g`
of degree `n` and a simplex `c` of dimension `n` of the triangulating complex of `τ.cell g.idx`,
the face of the cylinder generator of `g` at the stratum `c × {1}` of the cylinder, on the
coefficient of that face applied to the orientation `w × [0, 1]`, is `(-1) ^ n` times the
coefficient of `c` in `w`, times the image under the map of chains of `d.ψ₁` of the generator of
`G` along `φ` at `c` on the standard orientation of the standard simplex on the vertices of `c`
carried along `a.iso g.idx c`. -/
theorem intChainsLof_face_cylinderGenerator_atOne {n : ℕ} (g : F.Generator n)
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
    (hs : ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim ⊤ =
      ((triangulationCylinder a).cell (d.cylinderGenerator g).idx).dim
        (atOne c.val : (τ.cell g.idx).CylinderIdx) + 1)
    (w : (τ.cell g.idx).orientation ⊤) :
    H.intChainsLof ((d.cylinderGenerator g).face (atOne c.val) hs)
        ((triangulationCylinder a).faceCoeff (d.cylinderGenerator g).idx (atOne c.val) hs
          ((τ.cell g.idx).orientationCylinderInterval ⊤ w)) =
      ((-1 : ℤ) ^ n * TauCeti.OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell g.idx).dim ⊤)
          w.val c.val.val) •
        intChainsPushforward d.ψ₁ n (G.intChainsLof (φ.generator g.idx g.val c)
          ((a.iso g.idx c.val).orientationEquiv (OrderIso.map_top _)
            (PLCell.stdSimplexOrientation ⊤))) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := g.dim_top_triangulation τ
  refine (congrArg _ (Triangulation.faceCoeff_cyl_atOne a g.idx c.val hs w)).trans ?_
  refine (map_zsmul _ _ _).trans ?_
  rw [intChainsPushforward_intChainsLof,
    show ((-1 : ℤ) ^ (τ.cell g.idx).dim ⊤) = (-1) ^ n by rw [hn]]
  exact congrArg (_ • ·) ((intChainsLof_congr (d.face_cylinderGenerator_atOne g c hs) HEq.rfl).trans
    (congrArg _ (orientationEquiv_triangulationCylinderι₁_iso_apply a _ _ _ _).symm))

/-- **The faces of the cylinder generator at the end `1`.** For cylinder data `d`, a generator `g`
of degree `n` and an orientation `z` of its cell, the sum, over the strata `σ × {1}` of
codimension one of the cylinder on `τ.cell g.idx`, of the faces of the cylinder generator of `g`
at `σ × {1}`, on the coefficients of those faces applied to `w × [0, 1]` for `w` the transport of
`z` along `τ.cellIso g.idx`, is `(-1) ^ n` times the image under the map of chains of `d.ψ₁` of
the image of `g` on `z` under the map of chains along `φ`. -/
theorem finsum_intChainsLof_face_cylinderGenerator_atOne {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ∑ᶠ σ : {σ : TauCeti.SetLike.Face (τ.cell g.idx).triangulation.K //
        (τ.cell g.idx).cylinder.dim ⊤ =
          (τ.cell g.idx).cylinder.dim (atOne σ : (τ.cell g.idx).CylinderIdx) + 1},
      H.intChainsLof ((d.cylinderGenerator g).face (atOne σ.val) σ.prop)
        ((triangulationCylinder a).faceCoeff (d.cylinderGenerator g).idx (atOne σ.val) σ.prop
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • intChainsPushforward d.ψ₁ n (intChainsAlong φ n (F.intChainsLof g z)) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := g.dim_top_triangulation τ
  let e := (τ.cell g.idx).codimOneAtOneCylinderEquiv.trans
    (Equiv.subtypeEquivRight fun σ => by rw [hn] :
      AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K
          ((τ.cell g.idx).dim ⊤) ≃
        AbstractSimplicialComplex.RealizationCell (τ.cell g.idx).triangulation.K n)
  rw [intChainsAlong_intChainsLof, HomAlong.simplicialToIntChains_apply,
    map_finsum _ (Set.toFinite _), smul_finsum' _ (Set.toFinite _), ← finsum_comp_equiv e]
  refine finsum_congr fun σ => ?_
  refine (d.intChainsLof_face_cylinderGenerator_atOne g (e σ) σ.prop _).trans ?_
  rw [map_zsmul, smul_smul, ← TauCeti.OrderedSimplicialChain.toFinsetFinsupp_apply_val,
    TauCeti.OrderedSimplicialChain.toFinsetFinsupp_cast hn, PLCell.toFinsetFinsupp_fundamentalChain]

end Family.CylinderData

end MFSet

end SymplecticGeometry

end
