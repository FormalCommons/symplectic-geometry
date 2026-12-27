/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Cell
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import TauCeti.Topology.FiberBundle.Principal.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Monoidal
import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.OrbitBundle

/-!
# Circle MF-sets

A **circle MF-set** (`SymplecticGeometry.CircleMFSet`) is the index set of the equivariant chain
models of Pardon [Pardon2016, §8.7]. It consists of an MF-set of bases `Y.base`
(`SymplecticGeometry.MFSet`), a space `Y.space` with a jointly continuous action of `Circle` whose
orbit projection is a principal `Circle`-bundle, and for each index `i` a continuous map
`Y.map i` from the cell of `i` to `Y.space`, such that the face identifications of the bases
commute with these maps. The index `i` stands for the circle cell
`SymplecticGeometry.CircleMFSet.circleCell i` (`SymplecticGeometry.CircleCell`), the trivial
circle bundle over the cell of `i` with the equivariant map `(n, u) ↦ u • Y.map i n`; its faces
are the circle cells of the face indices (`SymplecticGeometry.CircleMFSet.faceHom`). The
principal bundle is stated in Tau Ceti's terms, as
`SymplecticGeometry.principalBundle_milnorOrbitAtlas` states it, and makes the action free
(`SymplecticGeometry.CircleMFSet.smul_left_injective`, from
`TauCeti.PrincipalBundle.smul_eq_smul_iff`).

A **morphism** of circle MF-sets is a continuous equivariant map of the spaces, a morphism of
the MF-sets of bases, and at each index a piecewise-linear shift from the cell to the circle,
such that the isomorphisms of cells, followed by the shifts, commute with the maps to the spaces;
at an index it is a morphism of circle cells (`SymplecticGeometry.CircleCell.Hom`) after the map
of spaces. By freeness the shifts are compatible with the face identifications
(`SymplecticGeometry.CircleMFSet.Hom.shift_faceIso`). Circle MF-sets and their morphisms form a
category.

The **forgetful functor** `SymplecticGeometry.CircleMFSet.forget` to MF-sets keeps the total
cells: it sends `Y` to the product `Y.base.prod MFSet.circle` of its MF-set of bases with the
one-cell MF-set of the model circle (`SymplecticGeometry.MFSet.circle`), whose cell at `(i, ())`
is the total cell `(Y.base.cell i) × S¹` of the circle cell of `i`. A morphism goes to the shear
of the cells by its shifts (`SymplecticGeometry.MFSet.prodCircleShear`, built from
`SymplecticGeometry.PLCell.circleShear`), followed by the product of its morphism of bases with
the identity of the circle, so that at each index its isomorphism of cells is
`(n, u) ↦ (φ n, h n + u)`, as for `SymplecticGeometry.CircleCell.Hom.totalIso`
(`SymplecticGeometry.CircleMFSet.Hom.toMFSet_iso_apply`).

As in `CircleMFSet/Cell.lean`, the circle cells are trivial circle bundles, where Pardon allows
any PL circle bundle (`ERRATA.md`, *Circle cells of $S^1$-MF-sets are trivial circle bundles*);
the face identifications of a circle MF-set have shift `0`.

## Main definitions

* `SymplecticGeometry.MFSet.circle`: the MF-set of the model circle.
* `SymplecticGeometry.MFSet.prodCircleShear`: the shear of the product of an MF-set with the
  MF-set of the circle by a family of piecewise-linear maps to the circle.
* `SymplecticGeometry.CircleMFSet`: circle MF-sets.
* `SymplecticGeometry.CircleMFSet.circleCell`: the circle cell of an index.
* `SymplecticGeometry.CircleMFSet.Hom`, `SymplecticGeometry.CircleMFSet.instCategory`: morphisms
  of circle MF-sets, and their category.
* `SymplecticGeometry.CircleMFSet.toMFSet`, `SymplecticGeometry.CircleMFSet.forget`: the MF-set
  of total cells, and the forgetful functor to MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.smul_left_injective`: the action on the space is free.
* `SymplecticGeometry.CircleMFSet.Hom.shift_faceIso`: the shifts of a morphism are compatible
  with the face identifications.
* `SymplecticGeometry.CircleMFSet.Hom.toMFSet_iso_apply`: the isomorphisms of total cells of the
  forgetful functor.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Set Bundle MulAction TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

universe v

namespace MFSet

/-- The **MF-set of the model circle**: one index, whose cell is `PLCell.circle`; its only face is
identified with it by `PLCell.faceTopIso`. -/
@[expose, implicit_reducible]
def circle : MFSet.{0} where
  ι := PUnit.{1}
  cell _ := PLCell.circle
  faceIdx _ _ := PUnit.unit
  faceIso _ s := eqToHom (congrArg PLCell.circle.face (Subsingleton.elim s ⊤)) ≫
    PLCell.circle.faceTopIso
  faceIdx_top _ := rfl
  faceIso_top _ := by simp
  faceIdx_faceIdx _ _ _ := rfl
  faceIso_faceIso _ s t := ConcreteCategory.hom_ext _ _ fun x => by
    simp only [ConcreteCategory.comp_apply]
    simp only [eqToHom_refl, CategoryTheory.id_apply, PLCell.coe_faceTopIso,
      PLCell.Iso.face_apply_coe, Category.id_comp, PLCell.faceFaceIso_apply_coe]
    exact congrFun (PLCell.coe_faceTopIso _) _

@[simp]
theorem circle_cell (i : MFSet.circle.ι) : MFSet.circle.cell i = PLCell.circle :=
  (rfl)

theorem circle_faceIso (i : MFSet.circle.ι) (s : PLCell.circle.Idx) :
    MFSet.circle.faceIso i s =
      eqToHom (congrArg PLCell.circle.face (Subsingleton.elim s ⊤)) ≫ PLCell.circle.faceTopIso :=
  (rfl)

/-- The identification of a face of the model circle in `MFSet.circle` maps a point to itself. -/
@[simp]
theorem circle_faceIso_apply (i : MFSet.circle.ι) (s : PLCell.circle.Idx)
    (x : PLCell.circle.face s) :
    MFSet.circle.faceIso i s x = x.val := by
  rw [circle_faceIso, ConcreteCategory.comp_apply]
  exact (congrFun (PLCell.coe_faceTopIso _) _).trans
    (PLCell.eqToHom_face_apply_coe (Subsingleton.elim s ⊤) x)

/-! ### Shears of products with the circle -/

variable (Y : MFSet.{0})

/-- The **shear** of the product of an MF-set `Y` with the MF-set of the circle by a family of
piecewise-linear maps `h i : Y.cell i → S¹` compatible with the face identifications: the
identity on indices, with the shears `(n, u) ↦ (n, h i n + u)` (`PLCell.circleShear`) of the
cells. -/
@[expose]
def prodCircleShear (h : ∀ i, Y.cell i → AddCircle (1 : ℝ))
    (hh : ∀ i, (Y.cell i).triangulation.IsPLMap addCircle (h i))
    (hface : ∀ i (s : (Y.cell i).Idx) (x : (Y.cell i).face s),
      h (Y.faceIdx i s) (Y.faceIso i s x) = h i x.val) :
    Y.prod circle ⟶ Y.prod circle where
  map p := p
  iso p := (PLCell.circleShear (Y.cell p.1) (hh p.1) :
    (Y.cell p.1).prod (circle.cell p.2) ⟶ (Y.cell p.1).prod (circle.cell p.2))
  map_faceIdx p s := by rw [PLCell.circleShear_idxIso]; rfl
  faceIso_comp_iso p s := by
    have hs : (PLCell.circleShear (Y.cell p.1) (hh p.1)).idxIso s = s := by
      rw [PLCell.circleShear_idxIso, OrderIso.refl_apply]
    refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
    simp only [ConcreteCategory.comp_apply]
    rw [eqToHom_faceIso_apply_of_eq (Y.prod circle) hs _
      (eqToHom (congrArg ((Y.cell p.1).prod PLCell.circle).face hs)
        (PLCell.Iso.face (PLCell.circleShear (Y.cell p.1) (hh p.1)) s x))
      (PLCell.eqToHom_face_apply_coe hs _).symm]
    simp only [prod_faceIso, ConcreteCategory.comp_apply]
    refine Prod.ext ?_ ?_
    · rw [PLCell.circleShear_apply, PLCell.Iso.fst_prod_apply, PLCell.Iso.fst_prod_apply]
      refine congrArg _ (Subtype.ext ?_)
      rw [PLCell.faceProdIso_apply_fst_coe, PLCell.faceProdIso_apply_fst_coe,
        PLCell.eqToHom_face_apply_coe hs, PLCell.Iso.face_apply_coe, PLCell.circleShear_apply]
    · rw [PLCell.circleShear_apply, PLCell.Iso.snd_prod_apply, PLCell.Iso.snd_prod_apply,
        PLCell.Iso.fst_prod_apply, circle_faceIso_apply, circle_faceIso_apply]
      erw [hface]
      rw [PLCell.faceProdIso_apply_fst_coe, PLCell.faceProdIso_apply_snd_coe,
        PLCell.faceProdIso_apply_snd_coe, PLCell.eqToHom_face_apply_coe hs,
        PLCell.Iso.face_apply_coe,
        PLCell.circleShear_apply]

variable {Y} {h : ∀ i, Y.cell i → AddCircle (1 : ℝ)}
  {hh : ∀ i, (Y.cell i).triangulation.IsPLMap addCircle (h i)}
  {hface : ∀ i (s : (Y.cell i).Idx) (x : (Y.cell i).face s),
    h (Y.faceIdx i s) (Y.faceIso i s x) = h i x.val}

@[simp]
theorem prodCircleShear_map (p : (Y.prod circle).ι) :
    (prodCircleShear Y h hh hface).map p = p :=
  (rfl)

@[simp]
theorem prodCircleShear_iso (p : (Y.prod circle).ι) :
    (prodCircleShear Y h hh hface).iso p =
      (PLCell.circleShear (Y.cell p.1) (hh p.1) :
        (Y.cell p.1).prod (circle.cell p.2) ⟶ (Y.cell p.1).prod (circle.cell p.2)) :=
  (rfl)

end MFSet

/-! ### Circle MF-sets -/

/-- A **circle MF-set**: an MF-set `base` of bases, a space `space` with a jointly continuous
action of `Circle` whose orbit projection `space → space ⧸ Circle` is a principal
`Circle`-bundle, and for each index `i` a continuous map `map i` from the cell of `i` to `space`,
such that the face identifications of `base` commute with these maps. The index `i` stands for
the circle cell `circleCell i` over the cell of `i`, with total cell `(base.cell i) × S¹` and
equivariant map `(n, u) ↦ u • map i n`; the action on `space` is free
(`CircleMFSet.smul_left_injective`).

The principal bundle is stated in Tau Ceti's terms, as for
`SymplecticGeometry.principalBundle_milnorOrbitAtlas`: an atlas of local trivializations of the
orbit projection, for which the fibres `SymplecticGeometry.OrbitFiber`, with `Circle` acting on
the right as it acts on the left, form a `TauCeti.PrincipalBundle`. -/
structure CircleMFSet where
  /-- The MF-set of bases. -/
  base : MFSet.{0}
  /-- The space `(ES¹)_Y` with its circle action. -/
  space : Type v
  [topologicalSpace : TopologicalSpace space]
  [mulAction : MulAction Circle space]
  [continuousSMul : ContinuousSMul Circle space]
  /-- The orbit projection of `space` is a principal `Circle`-bundle. -/
  exists_principalBundle : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle space)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle space)
  /-- The map from the cell of each index to `space`. -/
  map : (i : base.ι) → C(base.cell i, space)
  /-- The face identifications commute with the maps to `space`. -/
  map_faceIso : ∀ i (s : (base.cell i).Idx) (x : (base.cell i).face s),
    map (base.faceIdx i s) (base.faceIso i s x) = map i x.val

namespace CircleMFSet

attribute [instance] topologicalSpace mulAction continuousSMul

variable (Y : CircleMFSet.{v})

/-- The action of the circle on the space of a circle MF-set is free. -/
theorem smul_left_injective (x : Y.space) : Function.Injective fun g : Circle => g • x := by
  intro g g' hg
  obtain ⟨A, hA⟩ := Y.exists_principalBundle
  let := A.fiberBundle
  have := (PrincipalBundle.smul_eq_smul_iff (G := Circle) (P := OrbitFiber Circle Y.space)
    (p := (⟨x, rfl⟩ : OrbitFiber Circle Y.space (Quotient.mk _ x))) (g := g) (h := g')).1
    (Subtype.ext (by simpa only [OrbitFiber.coe_op_smul] using hg))
  exact this

/-- The **circle cell** of an index of a circle MF-set: the cell of the index, with its map to
the space of the circle MF-set. -/
@[expose, implicit_reducible]
def circleCell (i : Y.base.ι) : CircleCell Y.space where
  base := Y.base.cell i
  map := Y.map i

@[simp]
theorem circleCell_base (i : Y.base.ι) : (Y.circleCell i).base = Y.base.cell i :=
  (rfl)

@[simp]
theorem circleCell_map (i : Y.base.ι) : (Y.circleCell i).map = Y.map i :=
  (rfl)

/-- The face identification of a circle MF-set at a stratum `s` of the cell of `i`, as a morphism
of circle cells from the face at `s` of the circle cell of `i` to the circle cell of the face
index, with shift `0`. -/
def faceHom (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    (Y.circleCell i).face s ⟶ Y.circleCell (Y.base.faceIdx i s) where
  baseIso := Y.base.faceIso i s
  shift _ := 0
  isPLMap_shift := isPLMap_const _ _ 0
  smul_map_baseIso x := by
    rw [AddCircle.toCircle_zero, one_smul, circleCell_map, CircleCell.face_map_apply,
      circleCell_map, Y.map_faceIso]

@[simp]
theorem faceHom_baseIso (i : Y.base.ι) (s : (Y.base.cell i).Idx) :
    CircleCell.Hom.baseIso (Y.faceHom i s) = Y.base.faceIso i s :=
  (rfl)

@[simp]
theorem faceHom_shift_apply (i : Y.base.ι) (s : (Y.base.cell i).Idx)
    (x : ((Y.circleCell i).face s).base) : CircleCell.Hom.shift (Y.faceHom i s) x = 0 :=
  (rfl)

/-- The map of a circle MF-set on the cell of `j`, read through the cast along an equality of
indices `j' = j`, is its map on the cell of `j'`. -/
theorem map_eqToHom_apply {j j' : Y.base.ι} (h : j' = j) (x : Y.base.cell j') :
    Y.map j (eqToHom (congrArg Y.base.cell h) x) = Y.map j' x := by
  subst h
  rw [eqToHom_refl, CategoryTheory.id_apply]

/-! ### Morphisms -/

variable {Y} {Y' Y'' Y''' : CircleMFSet.{v}}

/-- A **morphism of circle MF-sets** from `Y` to `Y'`: a continuous equivariant map `spaceMap`
of the spaces, a morphism `base` of the MF-sets of bases, and for each index `i` a
piecewise-linear map `shift i` from the cell of `i` to the circle, such that
`toCircle (shift i n) • Y'.map (base.map i) (base.iso i n) = spaceMap (Y.map i n)`. At each index
it stands for the isomorphism `(n, u) ↦ (base.iso i n, shift i n + u)` of total cells, which
commutes with the equivariant maps after `spaceMap`. -/
@[ext]
structure Hom (Y Y' : CircleMFSet.{v}) where
  /-- The map of spaces. -/
  spaceMap : C(Y.space, Y'.space)
  /-- The map of spaces is equivariant. -/
  spaceMap_smul (g : Circle) (x : Y.space) : spaceMap (g • x) = g • spaceMap x
  /-- The morphism of the MF-sets of bases. -/
  base : Y.base ⟶ Y'.base
  /-- The shift of the circle coordinate at each index. -/
  shift : (i : Y.base.ι) → Y.base.cell i → AddCircle (1 : ℝ)
  /-- The shifts are piecewise linear. -/
  isPLMap_shift (i : Y.base.ι) : (Y.base.cell i).triangulation.IsPLMap addCircle (shift i)
  /-- The isomorphisms of bases, with the shifts, commute with the maps to the spaces. -/
  smul_map (i : Y.base.ι) (n : Y.base.cell i) :
    (shift i n).toCircle • Y'.map (base.map i) (base.iso i n) = spaceMap (Y.map i n)

namespace Hom

/-- The shifts of a morphism of circle MF-sets are compatible with the face identifications. This
follows from the freeness of the action on the space of the target. -/
theorem shift_faceIso (f : Hom Y Y') (i : Y.base.ι) (s : (Y.base.cell i).Idx)
    (x : (Y.base.cell i).face s) :
    f.shift (Y.base.faceIdx i s) (Y.base.faceIso i s x) = f.shift i x.val := by
  refine AddCircle.injective_toCircle one_ne_zero (Y'.smul_left_injective
    (Y'.map (f.base.map i) (f.base.iso i x.val)) ?_)
  have h₁ := f.smul_map (Y.base.faceIdx i s) (Y.base.faceIso i s x)
  have h₂ := f.smul_map i x.val
  rw [Y.map_faceIso] at h₁
  have h₃ := ConcreteCategory.congr_hom (f.base.faceIso_comp_iso i s) x
  simp only [ConcreteCategory.comp_apply] at h₃
  rw [h₃, map_eqToHom_apply _ (f.base.map_faceIdx i s).symm, Y'.map_faceIso,
    PLCell.Iso.face_apply_coe] at h₁
  exact h₁.trans h₂.symm

end Hom

/-- The identity morphism of a circle MF-set: the identities of the space and of the base, with
shift `0`. -/
@[expose]
protected def Hom.id (Y : CircleMFSet.{v}) : Hom Y Y where
  spaceMap := ContinuousMap.id _
  spaceMap_smul _ _ := rfl
  base := 𝟙 Y.base
  shift _ _ := 0
  isPLMap_shift _ := isPLMap_const _ _ 0
  smul_map i n := by
    rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.id_apply]
    -- The index `(𝟙 Y.base).map i` is `i` by `MFSet.id_map`, which `rw` cannot use here since the
    -- isomorphism of cells depends on it.
    exact congrArg (Y.map i) (CategoryTheory.id_apply n)

/-- The composite of morphisms of circle MF-sets: the composites of the maps of spaces and of the
morphisms of bases, with the shifts `n ↦ shift f i n + shift g (f i) (f n)`. -/
@[expose]
protected def Hom.comp (f : Hom Y Y') (g : Hom Y' Y'') : Hom Y Y'' where
  spaceMap := g.spaceMap.comp f.spaceMap
  spaceMap_smul a x := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, f.spaceMap_smul, g.spaceMap_smul]
  base := f.base ≫ g.base
  shift i n := f.shift i n + g.shift (f.base.map i) (f.base.iso i n)
  isPLMap_shift i := isPLMap_addCircle_add.comp
    ((f.isPLMap_shift i).prodMk ((g.isPLMap_shift _).comp (PLCell.Iso.isPLMap (f.base.iso i))))
  smul_map i n := by
    -- The index `(f.base ≫ g.base).map i` is `g.base.map (f.base.map i)` by `MFSet.comp_map`,
    -- which `rw` cannot use here since the isomorphism of cells depends on it.
    change (f.shift i n + g.shift (f.base.map i) (f.base.iso i n)).toCircle •
        Y''.map (g.base.map (f.base.map i)) ((f.base.iso i ≫ g.base.iso (f.base.map i)) n) =
      g.spaceMap (f.spaceMap (Y.map i n))
    rw [CategoryTheory.comp_apply, AddCircle.toCircle_add, mul_smul, g.smul_map,
      ← g.spaceMap_smul, f.smul_map]

/-- Circle MF-sets and their morphisms form a category. In each law the maps of spaces agree by
definition; the shifts agree after `CategoryTheory.id_apply` and `CategoryTheory.comp_apply`. -/
instance instCategory : Category CircleMFSet.{v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext rfl (Category.id_comp _) (funext₂ fun i n => by
    simp only [Hom.comp, Hom.id, zero_add]
    exact congrArg (f.shift i) (CategoryTheory.id_apply n))
  comp_id f := Hom.ext rfl (Category.comp_id _) (funext₂ fun _ _ => by simp [Hom.comp, Hom.id])
  assoc f g k := Hom.ext rfl (Category.assoc _ _ _) (funext₂ fun i n => by
    simp only [Hom.comp, add_assoc]
    exact congrArg (fun x => f.shift i n + (g.shift _ (f.base.iso i n) + k.shift _ x))
      (CategoryTheory.comp_apply (f.base.iso i) (g.base.iso _) n))

/-- Two morphisms of circle MF-sets are equal when their maps of spaces, their morphisms of bases
and their shifts are. -/
@[ext]
theorem hom_ext {f g : Y ⟶ Y'} (h₁ : Hom.spaceMap f = Hom.spaceMap g)
    (h₂ : Hom.base f = Hom.base g) (h₃ : Hom.shift f = Hom.shift g) : f = g :=
  Hom.ext h₁ h₂ h₃

@[simp]
theorem id_spaceMap (Y : CircleMFSet.{v}) : Hom.spaceMap (𝟙 Y) = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem id_base (Y : CircleMFSet.{v}) : Hom.base (𝟙 Y) = 𝟙 Y.base :=
  (rfl)

@[simp]
theorem id_shift_apply (Y : CircleMFSet.{v}) (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (𝟙 Y) i n = 0 :=
  (rfl)

@[simp]
theorem comp_spaceMap (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    Hom.spaceMap (f ≫ g) = (Hom.spaceMap g).comp (Hom.spaceMap f) :=
  (rfl)

@[simp]
theorem comp_base (f : Y ⟶ Y') (g : Y' ⟶ Y'') : Hom.base (f ≫ g) = Hom.base f ≫ Hom.base g :=
  (rfl)

@[simp]
theorem comp_shift_apply (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (f ≫ g) i n =
      Hom.shift f i n + Hom.shift g ((Hom.base f).map i) ((Hom.base f).iso i n) :=
  (rfl)

/-! ### The forgetful functor to MF-sets -/

/-- The **MF-set of total cells** of a circle MF-set: the product of its MF-set of bases with the
MF-set of the circle, whose cell at `(i, ())` is the total cell `(base.cell i) × S¹` of the circle
cell of `i` (`CircleMFSet.toMFSet_cell`). -/
@[expose, implicit_reducible]
def toMFSet (Y : CircleMFSet.{v}) : MFSet.{0} :=
  Y.base.prod MFSet.circle

theorem toMFSet_def (Y : CircleMFSet.{v}) : Y.toMFSet = Y.base.prod MFSet.circle :=
  (rfl)

/-- The cell of `(i, ())` in the MF-set of total cells is the total cell of the circle cell of
`i`. -/
theorem toMFSet_cell (Y : CircleMFSet.{v}) (p : Y.toMFSet.ι) :
    Y.toMFSet.cell p = (Y.circleCell p.1).total :=
  (rfl)

/-- The morphism of MF-sets of total cells induced by a morphism `f` of circle MF-sets: the shear
by the shifts of `f`, followed by the product of the morphism of bases with the identity of the
circle. At each index its isomorphism of cells is `(n, u) ↦ (base.iso i n, shift i n + u)`. -/
@[expose]
def Hom.toMFSet (f : Y ⟶ Y') : Y.toMFSet ⟶ Y'.toMFSet :=
  MFSet.prodCircleShear Y.base (Hom.shift f) (Hom.isPLMap_shift f) (Hom.shift_faceIso f) ≫
    MFSet.prodMap (Hom.base f) (𝟙 MFSet.circle)

theorem Hom.toMFSet_def (f : Y ⟶ Y') :
    Hom.toMFSet f =
      MFSet.prodCircleShear Y.base (Hom.shift f) (Hom.isPLMap_shift f) (Hom.shift_faceIso f) ≫
        MFSet.prodMap (Hom.base f) (𝟙 MFSet.circle) :=
  (rfl)

@[simp]
theorem Hom.toMFSet_map (f : Y ⟶ Y') (p : Y.toMFSet.ι) :
    (Hom.toMFSet f).map p = ((Hom.base f).map p.1, p.2) :=
  (rfl)

/-- The isomorphism of cells at `p` of the morphism of MF-sets of total cells maps `(n, u)` to
`(base.iso p.1 n, shift p.1 n + u)`. -/
theorem Hom.toMFSet_iso_apply (f : Y ⟶ Y') (p : Y.toMFSet.ι) (x : Y.toMFSet.cell p) :
    (Hom.toMFSet f).iso p x =
      (((Hom.base f).iso p.1 x.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
        (Hom.shift f p.1 x.1) x.2) : Y'.toMFSet.cell ((Hom.toMFSet f).map p)) := by
  -- `Hom.toMFSet f` is a composite by definition, but `rw` cannot unfold it here since the
  -- types of both sides depend on it.
  erw [MFSet.comp_iso, CategoryTheory.comp_apply, MFSet.prodCircleShear_iso,
    PLCell.circleShear_apply, MFSet.prodMap_iso, PLCell.Iso.hom_prod_apply]
  -- The first coordinates agree since the shear is the identity on indices
  -- (`MFSet.prodCircleShear_map`), which `rw` cannot use since the cells depend on the index.
  exact Prod.ext rfl (CategoryTheory.id_apply _)

/-- The **forgetful functor** from circle MF-sets to MF-sets, which sends a circle MF-set to its
MF-set of total cells (`CircleMFSet.toMFSet`). -/
@[expose]
def forget : CircleMFSet.{v} ⥤ MFSet.{0} where
  obj Y := Y.toMFSet
  map f := Hom.toMFSet f
  map_id Y := MFSet.hom_ext (fun _ => rfl) fun p => by
    -- The `eqToHom` is along an equality of indices that holds by definition.
    erw [eqToHom_refl, Category.comp_id]
    refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
    rw [Hom.toMFSet_iso_apply]
    refine (Prod.ext ?_ ?_).trans (CategoryTheory.id_apply x).symm
    · exact CategoryTheory.id_apply _
    · exact zero_add (M := AddCircle (1 : ℝ)) _
  map_comp f g := MFSet.hom_ext (fun _ => rfl) fun p => by
    -- The `eqToHom` is along an equality of indices that holds by definition.
    erw [eqToHom_refl, Category.comp_id]
    refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
    rw [MFSet.comp_iso]
    refine Eq.trans ?_
      (CategoryTheory.comp_apply ((Hom.toMFSet f).iso p) ((Hom.toMFSet g).iso _) x).symm
    rw [Hom.toMFSet_iso_apply, Hom.toMFSet_iso_apply, Hom.toMFSet_iso_apply]
    refine Prod.ext ?_ ?_
    · exact CategoryTheory.comp_apply _ _ _
    · dsimp only
      rw [comp_shift_apply, add_assoc, add_left_comm]
      -- The index `((Hom.toMFSet f).map p).1` is `f.base.map p.1` (`Hom.toMFSet_map`); `rw` cannot
      -- use that here, since the type of the point of the cell depends on the index.
      rfl

@[simp]
theorem forget_obj (Y : CircleMFSet.{v}) : forget.obj Y = Y.toMFSet :=
  (rfl)

@[simp]
theorem forget_map (f : Y ⟶ Y') : forget.map f = Hom.toMFSet f :=
  (rfl)

/-! ### An example -/

/-- A circle MF-set with one index: the MF-set of the point (`MFSet.point`) as base, Milnor's
total space of the circle as space, whose orbit projection is a principal bundle by
`SymplecticGeometry.principalBundle_milnorOrbitAtlas`, and the constant map to its base point. -/
example : CircleMFSet.{0} where
  base := MFSet.point
  space := MilnorTotalSpace Circle
  exists_principalBundle := ⟨_, principalBundle_milnorOrbitAtlas id continuous_id fun _ _ => rfl⟩
  map _ := ContinuousMap.const _ default
  map_faceIso _ _ _ := rfl

end CircleMFSet

end SymplecticGeometry

end
