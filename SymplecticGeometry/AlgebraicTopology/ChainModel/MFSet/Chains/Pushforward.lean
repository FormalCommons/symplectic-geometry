/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face

/-!
# Chains of an MF-set: functoriality in morphisms of MF-sets

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic`, where
the chains of an MF-set `Y` on a topological space `X` are defined as the chains of the family of
continuous maps from its cells, and
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`, where their functoriality in
continuous maps of `X` is. Their differential is that of the chains of a family, defined in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family`.

The chains are functorial in morphisms of MF-sets [Pardon2016, §8.7.1]: a morphism `f : Y ⟶ Z` sends
a generator `(i, σ)` to `(f.map i, σ ∘ (f.iso i)⁻¹)`
(`SymplecticGeometry.MFSet.CellMapFamily.pushforward`), and its summand to the summand of the
image by the transport of orientations `PLCell.Iso.orientationEquiv` along `f.iso i`. Since `f` is
compatible with the face identifications (`MFSet.Hom.faceIso_comp_iso`), and the transport of
orientations commutes with the incidence maps (`PLCell.Iso.orientationEquiv_incidence`) and with
taking faces (`PLCell.Iso.faceOrientationEquiv_orientationEquiv_face`), the faces of the image of a
generator are the images of its faces, with the transported coefficients
(`SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff`), so this is a map of complexes. Over `R`
this gives the functor `SymplecticGeometry.MFSet.chainsPushforwardFunctor` from `MFSet` to complexes
of `R`-modules, and these maps commute with those induced by continuous maps.

## Main definitions

* `SymplecticGeometry.MFSet.CellMapFamily.pushforward`: the image of a generator under a morphism of
  MF-sets.
* `SymplecticGeometry.MFSet.intChainsPushforward`,
  `SymplecticGeometry.MFSet.intChainComplexPushforward`,
  `SymplecticGeometry.MFSet.chainsPushforward`: the maps of chains over `ℤ` and over `R` induced by
  a morphism of MF-sets.
* `SymplecticGeometry.MFSet.chainsPushforwardFunctor`: the chains over `R` as a functor of the
  MF-set.

## Main results

* `SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff`,
  `SymplecticGeometry.MFSet.intChainsLof_face_pushforward`: the faces of the image of a generator
  under a morphism of MF-sets are the images of its faces, with the transported coefficients.
* `SymplecticGeometry.MFSet.intDifferential_comp_intChainsPushforward`: the maps of chains induced
  by a morphism of MF-sets commute with the differential.
* `SymplecticGeometry.MFSet.chainsPushforward_f_chainsLof`,
  `SymplecticGeometry.MFSet.chainsPushforward_id`,
  `SymplecticGeometry.MFSet.chainsPushforward_comp`: the map of chains over `R` induced by a
  morphism of MF-sets on the summand of a generator, and its functoriality; on elements, see
  `SymplecticGeometry.MFSet.baseChange_intChainsPushforward_chainsLof`.
* `SymplecticGeometry.MFSet.chainsPushforward_f_apply`: the map of chains over `R`
  induced by a morphism of MF-sets is the base change of the map over `ℤ`.
* `SymplecticGeometry.MFSet.chainsMap_comp_chainsPushforward`: the maps of chains induced by
  morphisms of MF-sets are natural in continuous maps of the space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v

namespace MFSet

variable {Y : MFSet.{u}} {X : Type v} [TopologicalSpace X]

/-! ### Functoriality in morphisms of MF-sets -/

section Pushforward

variable {Z W : MFSet.{u}}

namespace CellMapFamily

/-- The **image of a generator** under a morphism of MF-sets `f : Y ⟶ Z`: the generator of the
same degree with index `f.map g.idx`, whose map is that of `g`, read on the cell of `f.map g.idx`
through the inverse of the isomorphism of cells `f.iso g.idx`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of `f.map g.idx`, is seen as the summand of the image wherever that summand is the type of an
argument, while `simp` does not unfold it. -/
@[expose, implicit_reducible]
def pushforward {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    (Z.cellMapFamily X).Generator n where
  idx := f.map g.idx
  dim_top := by rw [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso, g.dim_top]
  val := g.val.comp ⟨_, map_continuous (ConcreteCategory.hom (inv (f.iso g.idx)))⟩

/-- The index of the image of a generator under `f` is the image of its index. -/
@[simp]
theorem pushforward_idx {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    (pushforward f g).idx = f.map g.idx :=
  rfl

/-- The map of the image of a generator under `f` is the map of the generator after the inverse
of the isomorphism of cells of `f` at its index. -/
@[simp]
theorem pushforward_val_apply {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n)
    (x : Z.cell (f.map g.idx)) :
    DFunLike.coe (F := C(Z.cell (f.map g.idx), X)) (pushforward f g).val x =
      g.val (inv (f.iso g.idx) x) :=
  rfl

/-- The image of a generator under the identity of an MF-set is the generator. -/
@[simp]
theorem pushforward_id {n : ℕ} (g : (Y.cellMapFamily X).Generator n) : pushforward (𝟙 Y) g = g :=
  -- The isomorphism of cells of `𝟙 Y` at `g.idx` is the identity.
  CellMapFamily.generator_ext rfl fun x => congrArg g.val
    (ConcreteCategory.congr_hom (IsIso.inv_id.trans (eqToHom_refl _ _).symm) x)

/-- The image under `f'` of the image under `f` of a generator is its image under the composite
`f ≫ f'`. -/
@[simp]
theorem pushforward_pushforward {n : ℕ} (f : Y ⟶ Z) (f' : Z ⟶ W)
    (g : (Y.cellMapFamily X).Generator n) :
    pushforward f' (pushforward f g) = pushforward (f ≫ f') g :=
  -- The isomorphism of cells of `f ≫ f'` at `g.idx` is the composite of those of `f` and `f'`.
  Eq.symm <| CellMapFamily.generator_ext rfl fun x => congrArg g.val <|
    (ConcreteCategory.congr_hom ((IsIso.inv_comp (f := f.iso g.idx)
      (h := f'.iso (f.map g.idx))).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (eqToHom_refl _ _).symm))) x).trans
      ((ConcreteCategory.comp_apply _ _ x).trans (ConcreteCategory.comp_apply _ _ _))

/-- The image under a morphism of MF-sets of the image of a generator under a continuous map is
the image under the continuous map of its image. -/
@[simp]
theorem pushforward_postcomp {X' : Type*} [TopologicalSpace X'] {n : ℕ} (f : Y ⟶ Z)
    (h : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    pushforward f (postcomp h g) = postcomp h (pushforward f g) :=
  rfl

/-- The image under `f` of the face of a generator `g` at `s`, and the face of the image of `g`
at `(f.iso g.idx).idxIso s`, have the same map, through the isomorphism `eqToHom` of cells along
`MFSet.Hom.map_faceIdx`. -/
theorem pushforward_faceAt_val_apply {m n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator m)
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim s = n)
    (hs' : (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso s) = n)
    (x : Z.cell (f.map (Y.faceIdx g.idx s))) :
    (pushforward f (g.faceAt s hs)).val x =
      ((pushforward f g).faceAt ((f.iso g.idx).idxIso s) hs').val
        (ConcreteCategory.hom (eqToHom (congrArg Z.cell (f.map_faceIdx g.idx s))) x) := by
  have h : inv (f.iso (Y.faceIdx g.idx s)) ≫ inv (Y.faceIso g.idx s) =
      eqToHom (congrArg Z.cell (f.map_faceIdx g.idx s)) ≫
        inv (Z.faceIso (f.map g.idx) ((f.iso g.idx).idxIso s)) ≫ inv ((f.iso g.idx).face s) := by
    simpa using IsIso.inv_eq_inv.mpr (f.faceIso_comp_iso g.idx s)
  have hx := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply] at hx
  -- Both maps are that of `g`, after the inverses of the isomorphisms of cells.
  change g.val (inv (Y.faceIso g.idx s) (inv (f.iso (Y.faceIdx g.idx s)) x)).val =
    g.val (inv (f.iso g.idx) (inv (Z.faceIso _ _)
      (ConcreteCategory.hom (eqToHom (congrArg Z.cell (f.map_faceIdx g.idx s))) x)).val)
  rw [hx, PLCell.Iso.inv_face_apply_coe]

end CellMapFamily

namespace Hom

/-- The coefficients of the faces are compatible with a morphism of MF-sets `f`: the coefficient
of the face of `Y.cell i` at `s`, transported along the isomorphism of cells of `f` at the face
index and then along the isomorphism `eqToHom` of cells along `MFSet.Hom.map_faceIdx`, is the
transport along `f.iso i` followed by the coefficient of the face of `Z.cell (f.map i)` at the
image of `s`. -/
theorem orientationEquiv_faceCoeff (f : Y ⟶ Z) (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1)
    (hs' : (Z.cell (f.map i)).dim ⊤ = (Z.cell (f.map i)).dim ((f.iso i).idxIso s) + 1)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Z.cell (f.map_faceIdx i s)))
        (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.orientationEquiv (f.iso (Y.faceIdx i s)) (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff i s hs z)) =
      Z.faceCoeff (f.map i) ((f.iso i).idxIso s) hs'
        (PLCell.Iso.orientationEquiv (f.iso i) (PLCell.Iso.idxIso _).map_top z) := by
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hsl' : (f.iso i).idxIso s < ⊤ := lt_top_iff_ne_top.mpr (by rintro h; rw [h] at hs'; omega)
  rw [faceCoeff_apply _ _ _ hsl, faceCoeff_apply _ _ _ hsl',
    PLCell.Iso.orientationEquiv_comp_apply,
    PLCell.Iso.orientationEquiv_comp_apply,
    ← PLCell.Iso.orientationEquiv_incidence (f.iso i) rfl (PLCell.Iso.idxIso _).map_top hsl hs
      hsl' hs']
  -- The isomorphisms of cells along which both sides transport agree.
  have he : Y.faceIso i s ≫ f.iso (Y.faceIdx i s) ≫
      eqToHom (congrArg Z.cell (f.map_faceIdx i s)) =
      (f.iso i).face s ≫ Z.faceIso (f.map i) ((f.iso i).idxIso s) := by
    rw [reassoc_of% f.faceIso_comp_iso]
    simp
  rw [PLCell.Iso.orientationEquiv_congr he _
    (by rw [PLCell.comp_idxIso, OrderIso.trans_apply, OrderIso.map_top, OrderIso.map_top]),
    ← PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)]
  refine congrArg _ ((LinearEquiv.eq_symm_apply _).mpr ?_)
  exact (PLCell.Iso.faceOrientationEquiv_orientationEquiv_face (f.iso i) s (OrderIso.map_top _)
    rfl _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))

end Hom

/-- The face of the image under a morphism of MF-sets `f` of a generator `g`, at the image of a
stratum `s` of codimension one, with its coefficient, is the image under `f` of the face of `g` at
`s`, with its coefficient transported along the isomorphism of cells of `f` at the face index. -/
theorem intChainsLof_face_pushforward (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    {s' : (Z.cell (f.map g.idx)).Idx} (hss' : (f.iso g.idx).idxIso s = s')
    (hs' : (Z.cell (f.map g.idx)).dim ⊤ = (Z.cell (f.map g.idx)).dim s' + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    Family.intChainsLof ((CellMapFamily.pushforward f g).face s' hs')
        (Z.faceCoeff (f.map g.idx) s' hs'
          (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z)) =
      Family.intChainsLof (CellMapFamily.pushforward f (g.face s hs))
        (PLCell.Iso.orientationEquiv (f.iso (Y.faceIdx g.idx s)) (PLCell.Iso.idxIso _).map_top
          (Y.faceCoeff g.idx s hs z)) := by
  subst hss'
  rw [← Hom.orientationEquiv_faceCoeff f g.idx s hs hs' z]
  have hmap := CellMapFamily.pushforward_faceAt_val_apply (n := n) f g s
    (by have := g.dim_top; omega)
    (by rw [PLCell.Iso.dim_idxIso]; have := g.dim_top; omega)
  exact (Family.intChainsLof_eq_of_idx_eq (g := CellMapFamily.pushforward f (g.face s hs))
    (g' := (CellMapFamily.pushforward f g).face ((f.iso g.idx).idxIso s) hs')
    (f.map_faceIdx g.idx s)
    ((cast_continuousMap_eq_iff (f.map_faceIdx g.idx s) _ _).mpr hmap) _).symm

open scoped Classical in
/-- The map of chains over `ℤ` of degree `n` induced by a morphism of MF-sets `f : Y ⟶ Z`: it
sends the summand of a generator `g` to the summand of its image under `f`, through the transport
of orientations `PLCell.Iso.orientationEquiv` along the isomorphism of cells `f.iso g.idx`. -/
def intChainsPushforward (f : Y ⟶ Z) (n : ℕ) : (Y.cellMapFamily X).intChains n →ₗ[ℤ]
    (Z.cellMapFamily X).intChains n :=
  DirectSum.toModule ℤ ((Y.cellMapFamily X).Generator n) ((Z.cellMapFamily X).intChains n) fun g =>
    Family.intChainsLof (CellMapFamily.pushforward f g) ∘ₗ
      (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top).toLinearMap

/-- The map of chains induced by a morphism of MF-sets `f` sends the summand of a generator to
the summand of its image under `f`, through the transport of orientations along `f.iso g.idx`. -/
@[simp]
theorem intChainsPushforward_intChainsLof (f : Y ⟶ Z) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsPushforward f n (Family.intChainsLof g z) =
      Family.intChainsLof (CellMapFamily.pushforward f g)
        (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  classical
  rw [intChainsPushforward, Family.intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

variable (Y X) in
/-- The map of chains induced by the identity of an MF-set is the identity. -/
@[simp]
theorem intChainsPushforward_id (n : ℕ) :
    intChainsPushforward (X := X) (𝟙 Y) n = LinearMap.id :=
  Family.intChains_hom_ext (M := (Y.cellMapFamily X).intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsPushforward_intChainsLof, LinearMap.id_comp]
    -- The isomorphism of cells of `𝟙 Y` at `g.idx` is the identity.
    exact Family.intChainsLof_congr (CellMapFamily.pushforward_id g)
        (heq_of_eq (LinearEquiv.congr_fun
      (PLCell.Iso.orientationEquiv_of_eq_id (id_iso Y g.idx) _) z))

/-- The map of chains induced by a composite of morphisms of MF-sets is the composite of the
maps of chains. -/
theorem intChainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) (n : ℕ) :
    intChainsPushforward (X := X) (f ≫ f') n =
      intChainsPushforward f' n ∘ₗ intChainsPushforward f n :=
  Family.intChains_hom_ext (M := (W.cellMapFamily X).intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsPushforward_intChainsLof, intChainsPushforward_intChainsLof,
      intChainsPushforward_intChainsLof, PLCell.Iso.orientationEquiv_comp_apply]
    -- The isomorphism of cells of `f ≫ f'` at `g.idx` is the composite of those of `f` and `f'`.
    exact Family.intChainsLof_congr (CellMapFamily.pushforward_pushforward f f' g).symm
        (heq_of_eq
      (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr (comp_iso f f' g.idx) _ _) z))

/-- The maps of chains induced by a morphism of MF-sets commute with the differential, since the
faces of the image of a generator are the images of its faces, with compatible coefficients
(`SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff`). -/
theorem intDifferential_comp_intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Z.cellMapFamily X).intDifferential n ∘ₗ intChainsPushforward f (n + 1) =
      intChainsPushforward f n ∘ₗ (Y.cellMapFamily X).intDifferential n := by
  refine Family.intChains_hom_ext (M := (Z.cellMapFamily X).intChains n) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsPushforward_intChainsLof, Family.intDifferential_intChainsLof,
    Family.intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of the cell of `f.map g.idx` are the images of those of the
  -- cell of `g.idx`.
  have htop : (Z.cell (f.map g.idx)).dim ⊤ = (Y.cell g.idx).dim ⊤ := by
    rw [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso]
  have hdim (t : (Y.cell g.idx).Idx) :
      (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso t) = (Y.cell g.idx).dim t :=
    PLCell.Iso.dim_idxIso _ t
  let e : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {s : (Z.cell (f.map g.idx)).Idx //
        (Z.cell (f.map g.idx)).dim ⊤ = (Z.cell (f.map g.idx)).dim s + 1} :=
    (f.iso g.idx).idxIso.toEquiv.subtypeEquiv fun s => by rw [OrderIso.coe_toEquiv, htop, hdim]
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  have h1 := intChainsLof_face_pushforward f g s.val s.property (s' := (e s).val) rfl
    (e s).property z
  have h2 := intChainsPushforward_intChainsLof f (g.face s.val s.property)
    (Y.faceCoeff g.idx s.val s.property z)
  refine Eq.trans ?_ h2.symm
  -- The index of the face of `g` at `s` is `Y.faceIdx g.idx s` by definition.
  have hoe : PLCell.Iso.orientationEquiv (f.iso (Y.faceIdx g.idx s.val))
      (PLCell.Iso.idxIso _).map_top (Y.faceCoeff g.idx s.val s.property z) =
      PLCell.Iso.orientationEquiv (f.iso (g.face s.val s.property).idx)
        (PLCell.Iso.idxIso _).map_top (Y.faceCoeff g.idx s.val s.property z) := rfl
  -- Matching `h1` against the goal directly makes the elaborator unfold the transports of
  -- orientations; `convert` splits the equation into its two sides. The left sides agree since the
  -- index of `CellMapFamily.pushforward f g` is `f.map g.idx` by definition, and `hoe` matches the
  -- right ones.
  convert h1 using 1
  · rfl
  exact (congrArg
    (Family.intChainsLof (CellMapFamily.pushforward f (g.face s.val s.property))) hoe).symm

/-- The maps of chains induced by a morphism of MF-sets and by a continuous map commute. -/
theorem intChainsPushforward_comp_intChainsMap {X' : Type*} [TopologicalSpace X'] (f : Y ⟶ Z)
    (h : C(X, X')) (n : ℕ) :
    intChainsPushforward f n ∘ₗ Y.intChainsMap h n =
      Z.intChainsMap h n ∘ₗ intChainsPushforward f n :=
  Family.intChains_hom_ext (M := (Z.cellMapFamily X').intChains n) fun g =>
    LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsPushforward_intChainsLof,
      intChainsPushforward_intChainsLof, intChainsMap_intChainsLof]
    -- Both generators are `CellMapFamily.pushforward f g` with the map followed by `h`
    -- (`CellMapFamily.pushforward_postcomp`), by definition.
    rfl

section Complex

variable (X) in
/-- The map of complexes of chains over `ℤ` induced by a morphism of MF-sets `f : Y ⟶ Z`. -/
def intChainComplexPushforward (f : Y ⟶ Z) : (Y.cellMapFamily X).intChainComplex ⟶
    (Z.cellMapFamily X).intChainComplex :=
  Family.intChainComplexHom (intChainsPushforward f) (intDifferential_comp_intChainsPushforward f)

variable (X) in
/-- `SymplecticGeometry.MFSet.intChainComplexPushforward` unfolded. -/
theorem intChainComplexPushforward_def (f : Y ⟶ Z) :
    intChainComplexPushforward X f =
      Family.intChainComplexHom (intChainsPushforward f)
          (intDifferential_comp_intChainsPushforward f) :=
  (rfl)

/-- The map of complexes of chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.MFSet.intChainsPushforward`. -/
@[simp]
theorem intChainComplexPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (intChainComplexPushforward X f).f n = ModuleCat.ofHom (intChainsPushforward f n) :=
  Family.intChainComplexHom_f _ _ n

variable (Y X) in
/-- The map of complexes of chains over `ℤ` induced by the identity of an MF-set is the
identity. -/
@[simp]
theorem intChainComplexPushforward_id : intChainComplexPushforward X (𝟙 Y) = 𝟙 _ := by
  rw [intChainComplexPushforward_def, ← Family.intChainComplexHom_id]
  congr 1
  exact funext (intChainsPushforward_id Y X)

variable (X) in
/-- The map of complexes of chains over `ℤ` induced by a composite of morphisms of MF-sets is the
composite of the maps of complexes. -/
theorem intChainComplexPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    intChainComplexPushforward X (f ≫ f') =
      intChainComplexPushforward X f ≫ intChainComplexPushforward X f' := by
  rw [intChainComplexPushforward_def, intChainComplexPushforward_def,
    intChainComplexPushforward_def, Family.intChainComplexHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp f f')

/-- The maps of complexes of chains over `ℤ` induced by a morphism of MF-sets and by a continuous
map commute. -/
theorem intChainComplexMap_comp_intChainComplexPushforward {X' : Type v} [TopologicalSpace X']
    (f : Y ⟶ Z) (h : C(X, X')) :
    Y.intChainComplexMap h ≫ intChainComplexPushforward X' f =
      intChainComplexPushforward X f ≫ Z.intChainComplexMap h := by
  rw [intChainComplexMap_eq_intChainComplexHom, intChainComplexMap_eq_intChainComplexHom,
    intChainComplexPushforward_def, intChainComplexPushforward_def, Family.intChainComplexHom_comp,
    Family.intChainComplexHom_comp]
  congr 1
  exact funext (intChainsPushforward_comp_intChainsMap f h)

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (X R) in
/-- The map of chains over `R` induced by a morphism of MF-sets `f : Y ⟶ Z`: the extension of
change to `R` of `SymplecticGeometry.MFSet.intChainComplexPushforward`, its image under
`ModuleCat.baseChange`. -/
@[expose]
def chainsPushforward (f : Y ⟶ Z) : Y.chains X R ⟶ Z.chains X R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
    (intChainComplexPushforward X f)

variable (X R) in
/-- `SymplecticGeometry.MFSet.chainsPushforward` unfolded. -/
theorem chainsPushforward_def (f : Y ⟶ Z) :
    chainsPushforward X R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexPushforward X f) :=
  (rfl)

variable (X R) in
/-- The map of chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.intChainsPushforward`. -/
@[simp]
theorem chainsPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (chainsPushforward X R f).f n =
      ModuleCat.ofHom ((intChainsPushforward (X := X) f n).baseChange R) := by
  rw [chainsPushforward_def, Functor.mapHomologicalComplex_map_f, intChainComplexPushforward_f,
    ModuleCat.baseChange_map_ofHom]

/-- The map of chains over `R` induced by a morphism of MF-sets `f` on an element `x` is the base
change of the map of chains over `ℤ` at `x`. -/
theorem chainsPushforward_f_apply (f : Y ⟶ Z) (n : ℕ) (x : R ⊗[ℤ] (Y.cellMapFamily X).intChains n) :
    ((chainsPushforward X R f).f n).hom x = (intChainsPushforward f n).baseChange R x := by
  rw [chainsPushforward_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of chains over `R` induced by a morphism of MF-sets `f` sends the summand of a
generator `g` to the summand of its image under `f`, through the base change of the transport of
orientations along `f.iso g.idx`. -/
theorem chainsPushforward_f_chainsLof (f : Y ⟶ Z) {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    ((chainsPushforward X R f).f n).hom ∘ₗ Family.chainsLof R g =
      Family.chainsLof R (CellMapFamily.pushforward f g) ∘ₗ
        (PLCell.Iso.orientationEquiv (f.iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, Family.chainsLof_tmul,
    Family.chainsLof_tmul, chainsPushforward_f_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap, intChainsPushforward_intChainsLof]

variable (R) in
/-- The base change of the map of chains over `ℤ` induced by a morphism of MF-sets `f`, which is
the map of chains over `R` (`SymplecticGeometry.MFSet.chainsPushforward_f`), sends an element of
the summand of a generator `g` to its image under the base change of the transport of
orientations along `f.iso g.idx`, in the summand of the image of `g` under `f`. -/
@[simp]
theorem baseChange_intChainsPushforward_chainsLof (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    (intChainsPushforward f n).baseChange R (Family.chainsLof R g x) =
      Family.chainsLof R (CellMapFamily.pushforward f g)
        ((PLCell.Iso.orientationEquiv (f.iso g.idx)
          (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R x) := by
  rw [← chainsPushforward_f_apply, ← LinearMap.comp_apply, chainsPushforward_f_chainsLof,
    LinearMap.comp_apply]

variable (Y X R) in
/-- The map of chains over `R` induced by the identity of an MF-set is the identity. -/
@[simp]
theorem chainsPushforward_id : chainsPushforward X R (𝟙 Y) = 𝟙 _ := by
  rw [chainsPushforward_def, intChainComplexPushforward_id, CategoryTheory.Functor.map_id]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`Family.chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (X R) in
/-- The map of chains over `R` induced by a composite of morphisms of MF-sets is the composite of
the maps of chains. -/
theorem chainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    chainsPushforward X R (f ≫ f') = chainsPushforward X R f ≫ chainsPushforward X R f' := by
  rw [chainsPushforward_def, intChainComplexPushforward_comp, CategoryTheory.Functor.map_comp]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`Family.chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- **Naturality in the space**: the maps of chains over `R` induced by a morphism of MF-sets
commute with the maps of chains induced by a continuous map. -/
theorem chainsMap_comp_chainsPushforward {X' : Type v} [TopologicalSpace X'] (f : Y ⟶ Z)
    (h : C(X, X')) :
    chainsMap R h ≫ chainsPushforward X' R f = chainsPushforward X R f ≫ chainsMap R h := by
  rw [chainsMap_eq_map, chainsMap_eq_map, chainsPushforward_def, chainsPushforward_def]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans <|
    (congrArg _ (intChainComplexMap_comp_intChainComplexPushforward f h)).trans
      (CategoryTheory.Functor.map_comp _ _ _)

variable (X R) in
/-- The **chains over `R` on a space `X`, as a functor of the MF-set**: it sends an MF-set `Y` to
the chains `Y.chains X R`, and a morphism of MF-sets `f` to
`SymplecticGeometry.MFSet.chainsPushforward X R f`. -/
@[expose, simps]
def chainsPushforwardFunctor : MFSet.{u} ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj Y := Y.chains X R
  map f := chainsPushforward X R f
  map_id Y := chainsPushforward_id Y X R
  map_comp f f' := chainsPushforward_comp X R f f'

variable (R) in
/-- The maps of chains over `R` induced by a morphism of MF-sets `f : Y ⟶ Z`, as a natural
transformation between the chains as functors of the space
(`SymplecticGeometry.MFSet.chainsFunctor`): its component at `X` is
`SymplecticGeometry.MFSet.chainsPushforward X R f`. -/
@[expose, simps]
def chainsPushforwardNatTrans (f : Y ⟶ Z) :
    chainsFunctor.{u, v, w} Y R ⟶ chainsFunctor.{u, v, w} Z R where
  app X := chainsPushforward X R f
  naturality _ _ h := chainsMap_comp_chainsPushforward R f h.hom

end Chains

end Complex

end Pushforward

end MFSet

end SymplecticGeometry
