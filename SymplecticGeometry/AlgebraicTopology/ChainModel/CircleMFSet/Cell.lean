/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Representative
import TauCeti.Topology.Algebra.Group.Shear

/-!
# Circle cells

For a space `Y` with an action of `Circle`, a **circle cell** into `Y`
(`SymplecticGeometry.CircleCell Y`) is a cell `N` (`SymplecticGeometry.PLCell`), its **base**,
with a continuous map `g : N → Y`. Its **total cell** is the product `N × S¹` of the base with
the model circle `SymplecticGeometry.PLCell.circle` (`AddCircle 1`), with the strata pulled back
from `N`, and its equivariant map `N × S¹ → Y` is `(n, u) ↦ u • g n`, where `u` acts through
`AddCircle.toCircle`. So circle cells are the trivial circle bundles over cells, with a section
`g`; Pardon allows any PL circle bundle here (`ERRATA.md`, *Circle cells of $S^1$-MF-sets are
trivial circle bundles*).

A **morphism** `X ⟶ X'` of circle cells (`SymplecticGeometry.CircleCell.Hom`) is an isomorphism
`φ` of the bases together with a piecewise-linear map `h : N → S¹`, the shift, such that
`toCircle (h n) • g' (φ n) = g n`; when `h` is `0`, this asks only that `φ` commute with the maps
to `Y` (`SymplecticGeometry.CircleCell.Hom.ofBaseIso`). It induces the isomorphism of total cells
`(n, u) ↦ (φ n, h n + u)` (`SymplecticGeometry.CircleCell.Hom.totalIso`), which commutes with the
equivariant maps (`SymplecticGeometry.CircleCell.Hom.totalMap_totalIso_apply`). Circle cells and
their morphisms form a groupoid, and taking total cells is a functor to the groupoid of cells
(`SymplecticGeometry.CircleCell.totalFunctor`). The isomorphism of total cells is the shear
`(n, u) ↦ (n, h n + u)` (`SymplecticGeometry.PLCell.circleShear`), piecewise linear since
addition on the circle is (`SymplecticGeometry.OrderedTriangulation.isPLMap_addCircle_add`),
followed by the product of `φ` with the identity of the circle
(`SymplecticGeometry.PLCell.circleShearProd`, defined for any isomorphism of cells and any
piecewise-linear map to the circle); the shear's homeomorphism is Tau Ceti's shear
`TauCeti.prodVAddHomeomorph`. The face of `N × S¹` at `(s, ⊤)` is the product of the face of
`N` at `s` with the circle (`SymplecticGeometry.PLCell.faceProdCircleIso`, by
`SymplecticGeometry.PLCell.faceProdIso`).

A circle cell into `Y` can be composed with a continuous map `e : Y → Z`
(`SymplecticGeometry.CircleCell.postcomp`), over the same base. When `e` is equivariant, a
morphism of circle cells gives a morphism of the composed circle cells, with the same isomorphism
of bases and the same shift (`SymplecticGeometry.CircleCell.Hom.postcomp`), functorially, and with
the same isomorphism of total cells (`SymplecticGeometry.CircleCell.Hom.totalIso_postcomp`).

The **face** of a circle cell at a stratum `s` of its base
(`SymplecticGeometry.CircleCell.face`) is the circle cell over the face of the base at `s`, with
the restriction of `g`. Its total cell is the face of the total cell at `(s, ⊤)`
(`SymplecticGeometry.PLCell.faceProdCircleIso`), and this isomorphism commutes with the
equivariant maps. A morphism of circle cells restricts to the
faces (`SymplecticGeometry.CircleCell.Hom.face`), functorially
(`SymplecticGeometry.CircleCell.Hom.face_id`, `SymplecticGeometry.CircleCell.Hom.face_comp`,
`SymplecticGeometry.CircleCell.Hom.face_inv`), and compatibly with `faceProdCircleIso`
(`SymplecticGeometry.CircleCell.Hom.face_totalIso_comp_faceProdCircleIso`).

The bases are cells in universe `0`, that of `SymplecticGeometry.PLCell.circle`, so that their
products with it are defined.

## Main definitions

* `SymplecticGeometry.PLCell.circleShear`: the shear `(n, u) ↦ (n, h n + u)` of `N × S¹` by a
  piecewise-linear map `h : N → S¹`, as an isomorphism of cells.
* `SymplecticGeometry.PLCell.circleShearProd`: the isomorphism `(n, u) ↦ (e n, h n + u)` from
  `N × S¹` to `N' × S¹`, the shear followed by the product of `e : N ⟶ N'` with the circle.
* `SymplecticGeometry.PLCell.faceProdCircleIso`: the face of `N × S¹` at `(s, ⊤)` is the product
  of the face of `N` at `s` with the circle.
* `SymplecticGeometry.CircleCell`: circle cells into a space.
* `SymplecticGeometry.CircleCell.total`, `SymplecticGeometry.CircleCell.totalMap`: the total cell
  of a circle cell and its equivariant map.
* `SymplecticGeometry.CircleCell.Hom`, `SymplecticGeometry.CircleCell.instGroupoid`: morphisms of
  circle cells, and the groupoid of circle cells.
* `SymplecticGeometry.CircleCell.Hom.totalIso`, `SymplecticGeometry.CircleCell.totalFunctor`: the
  isomorphism of total cells induced by a morphism, as a functor.
* `SymplecticGeometry.CircleCell.postcomp`, `SymplecticGeometry.CircleCell.Hom.postcomp`: circle
  cells and their morphisms composed with a map of spaces.
* `SymplecticGeometry.CircleCell.face`, `SymplecticGeometry.CircleCell.Hom.face`: faces of circle
  cells and of their morphisms.

## Main results

* `SymplecticGeometry.CircleCell.totalMap_add`: the map of a total cell is equivariant.
* `SymplecticGeometry.CircleCell.exists_nonempty_iso_representative`: every circle cell is
  isomorphic to one over a member of `SymplecticGeometry.PLCell.representative`.
* `SymplecticGeometry.CircleCell.Hom.totalMap_totalIso_apply`,
  `SymplecticGeometry.CircleCell.totalMap_faceProdCircleIso_apply`: the isomorphisms of total cells
  commute with the equivariant maps.
* `SymplecticGeometry.PLCell.circleShear_comp_prod`,
  `SymplecticGeometry.PLCell.circleShear_comp_prodRightComm`: shears are natural in their base,
  and the interchange `PLCell.prodRightComm` carries a shear by a map of one factor of the base to
  that factor.
* `SymplecticGeometry.PLCell.circleShear_face_comp_faceProdCircleIso`: the face of a shear at
  `(s, ⊤)`, read through `PLCell.faceProdCircleIso`, is the shear of the face by the restriction
  of the map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Set

namespace SymplecticGeometry

open OrderedTriangulation

universe v

namespace PLCell

/-! ### The shear of the product with the circle -/

/-- The **shear** of `N × S¹` by a piecewise-linear map `h : N → S¹`, the isomorphism of cells
`(n, u) ↦ (n, h n + u)`, with inverse `(n, u) ↦ (n, -h n + u)`. Its homeomorphism is Tau Ceti's
shear `TauCeti.prodVAddHomeomorph`. It is the identity on the indices of the strata. -/
def circleShear (N : PLCell.{0}) {h : N → AddCircle (1 : ℝ)}
    (hh : N.triangulation.IsPLMap addCircle h) : N.prod circle ⟶ N.prod circle where
  toPLHomeomorph :=
    { toHomeomorph := TauCeti.prodVAddHomeomorph (Y := AddCircle (1 : ℝ)) h hh.continuous
      isPLMap := by
        -- `TauCeti.prodVAddHomeomorph` is not exposed, so its map is given by its `_apply` lemma.
        rw [show ⇑(TauCeti.prodVAddHomeomorph (Y := AddCircle (1 : ℝ)) h hh.continuous) =
            fun p => (p.1, h p.1 + p.2) from funext (TauCeti.prodVAddHomeomorph_apply _ _)]
        exact (isPLMap_fst _ _).prodMk
          ((hh.comp (isPLMap_fst _ _)).addCircle_add (isPLMap_snd _ _)) }
  idxIso := OrderIso.refl _
  stratum_apply' p := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    rw [prod_stratum, prod_stratum]
    exact congrArg (fun q => N.stratum q.1)
      (TauCeti.prodVAddHomeomorph_apply (Y := AddCircle (1 : ℝ)) h hh.continuous p)

variable {N : PLCell.{0}} {h : N → AddCircle (1 : ℝ)} (hh : N.triangulation.IsPLMap addCircle h)

-- The sum is written with `HAdd.hAdd (α := AddCircle 1) (β := AddCircle 1)`, since the points
-- of `PLCell.circle` are not found to be those of `AddCircle 1` by the elaboration of `+`.
@[simp]
theorem circleShear_apply (p : N.prod circle) :
    circleShear N hh p =
      (p.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (h p.1) p.2) :=
  TauCeti.prodVAddHomeomorph_apply (Y := AddCircle (1 : ℝ)) _ _ p

@[simp]
theorem circleShear_idxIso : (circleShear N hh).idxIso = OrderIso.refl _ :=
  (rfl)

/-- The shears of `N × S¹` by equal maps are equal. This changes the map of a shear along an
equality that does not hold by definition. -/
theorem circleShear_congr {h' : N → AddCircle (1 : ℝ)} (hh' : N.triangulation.IsPLMap addCircle h')
    (e : h = h') : circleShear N hh = circleShear N hh' := by
  subst e
  rfl

/-- The inverse of the shear of `N × S¹` by `h` is the shear by `-h`. -/
@[simp]
theorem inv_circleShear : inv (circleShear N hh) = circleShear N hh.addCircle_neg :=
  IsIso.inv_eq_of_hom_inv_id (ConcreteCategory.hom_ext _ _ fun p => by simp)

variable (M : PLCell.{0}) in
/-- The interchange `prodRightComm N M circle` carries the shear of `(N × M) × S¹` by `h` on the
first factor of `N × M` to the shear of `N × S¹` by `h`, times the identity of `M`. -/
@[reassoc]
theorem circleShear_comp_prodRightComm :
    circleShear (N.prod M) (hh.comp isPLMap_prod_fst) ≫ prodRightComm N M circle =
      prodRightComm N M circle ≫ Iso.prod (circleShear N hh) (𝟙 M) :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

variable {N' : PLCell.{0}} in
/-- Shears are natural in the base: for an isomorphism of cells `e : N' ⟶ N`, the shear of
`N' × S¹` by `h ∘ e` followed by `e × id` is `e × id` followed by the shear of `N × S¹` by `h`. -/
@[reassoc]
theorem circleShear_comp_prod (e : N' ⟶ N) :
    circleShear N' (hh.comp (Iso.isPLMap e)) ≫ Iso.prod e (𝟙 circle) =
      Iso.prod e (𝟙 circle) ≫ circleShear N hh :=
  ConcreteCategory.hom_ext _ _ fun p => by simp

section CircleShearProd

variable {N' : PLCell.{0}} (e : N ⟶ N')

/-- The isomorphism `(n, u) ↦ (e n, h n + u)` from `N × S¹` to `N' × S¹`, for an isomorphism of
cells `e : N ⟶ N'` and a piecewise-linear map `h : N → S¹`: the shear by `h` followed by the
product of `e` with the identity of the circle. -/
def circleShearProd : N.prod circle ⟶ N'.prod circle :=
  circleShear N hh ≫ Iso.prod e (𝟙 circle)

theorem circleShearProd_def : circleShearProd hh e = circleShear N hh ≫ Iso.prod e (𝟙 circle) :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
/-- The isomorphism `PLCell.circleShearProd hh e` maps `(n, u)` to `(e n, h n + u)`. -/
theorem circleShearProd_apply (p : N.prod circle) :
    circleShearProd hh e p =
      ((e p.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) (h p.1) p.2) :
        N'.prod circle) := by
  rw [circleShearProd_def, CategoryTheory.comp_apply, circleShear_apply, Iso.hom_prod_apply,
    CategoryTheory.id_apply]

/-- The isomorphism `PLCell.circleShearProd hh e` maps a stratum `(s, t)` to `(e s, t)`. -/
theorem circleShearProd_idxIso :
    (circleShearProd hh e).idxIso = e.idxIso.prodCongr (OrderIso.refl _) := by
  rw [circleShearProd_def, comp_idxIso, circleShear_idxIso, Iso.prod_idxIso, id_idxIso]
  exact OrderIso.refl_trans _

/-- The first coordinate of the image of a stratum under `PLCell.circleShearProd hh e` is the
image of its first coordinate under `e`. -/
theorem circleShearProd_idxIso_apply_fst (s : (N.prod circle).Idx) :
    ((circleShearProd hh e).idxIso s : N'.Idx × circle.Idx).1 =
      e.idxIso (s : N.Idx × circle.Idx).1 := by
  rw [circleShearProd_idxIso, OrderIso.prodCongr_apply, Prod.map_fst]

end CircleShearProd

/-! ### Faces of the product with the circle -/

/-- A stratum `s` of `N × S¹` is `(s.1, ⊤)`, since the circle has a single stratum. -/
theorem prod_circle_idx_eq_mk (s : (N.prod circle).Idx) :
    s = (((s : N.Idx × circle.Idx).1, ⊤) : N.Idx × circle.Idx) :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable (N) in
/-- The face of `N × S¹` at `(s, ⊤)` is the product of the face of `N` at `s` with the circle:
the face of a product of cells is the product of the faces (`PLCell.faceProdIso`), and the face
of the circle at its only stratum is the circle (`PLCell.faceTopIso`). -/
def faceProdCircleIso (s : N.Idx) :
    (N.prod circle).face ((s, ⊤) : N.Idx × circle.Idx) ⟶ (N.face s).prod circle :=
  faceProdIso N circle s ⊤ ≫ Iso.prod (𝟙 (N.face s)) circle.faceTopIso

variable (N) in
theorem faceProdCircleIso_def (s : N.Idx) :
    faceProdCircleIso N s =
      faceProdIso N circle s ⊤ ≫ Iso.prod (𝟙 (N.face s)) circle.faceTopIso :=
  (rfl)

/-- `PLCell.faceProdCircleIso` maps a point `⟨(x, u), h⟩` of the face of `N × S¹` at `(s, ⊤)` to
the pair `(⟨x, _⟩, u)`. -/
theorem faceProdCircleIso_apply {s : N.Idx}
    (p : (N.prod circle).face ((s, ⊤) : N.Idx × circle.Idx)) :
    faceProdCircleIso N s p = (⟨p.val.1, (prod_stratum_le_iff.1 p.property).1⟩, p.val.2) := by
  rw [faceProdCircleIso_def, CategoryTheory.comp_apply, Iso.hom_prod_apply, faceProdIso_apply,
    CategoryTheory.id_apply, coe_faceTopIso]

@[simp]
theorem faceProdCircleIso_apply_fst_coe {s : N.Idx}
    (p : (N.prod circle).face ((s, ⊤) : N.Idx × circle.Idx)) :
    (faceProdCircleIso N s p).1.val = p.val.1 := by
  rw [faceProdCircleIso_apply]

@[simp]
theorem faceProdCircleIso_apply_snd {s : N.Idx}
    (p : (N.prod circle).face ((s, ⊤) : N.Idx × circle.Idx)) :
    (faceProdCircleIso N s p).2 = p.val.2 := by
  rw [faceProdCircleIso_apply]

/-- `PLCell.faceProdCircleIso` maps a stratum to a pair whose first coordinate is the first
coordinate of the stratum. -/
@[simp]
theorem faceProdCircleIso_idxIso_apply_fst_coe {s : N.Idx}
    (t : ((N.prod circle).face ((s, ⊤) : N.Idx × circle.Idx)).Idx) :
    ((faceProdCircleIso N s).idxIso t).1.val = (t.val : N.Idx × circle.Idx).1 := by
  rw [faceProdCircleIso_def, comp_idxIso, OrderIso.trans_apply, Iso.fst_prod_idxIso_apply,
    id_idxIso, OrderIso.refl_apply, faceProdIso_idxIso_apply_fst_coe]

/-- The face of the shear `PLCell.circleShear N hh` at `(s, ⊤)`, read through
`PLCell.faceProdCircleIso` on both sides (and the isomorphism `eqToHom` between the faces of
`N × S¹` at `(circleShear N hh).idxIso (s, ⊤)` and at `(s, ⊤)`), is the shear of
`N.face s × S¹` by the restriction of `h` to the face. -/
@[reassoc]
theorem circleShear_face_comp_faceProdCircleIso (s : N.Idx) :
    (circleShear N hh).face ((s, ⊤) : N.Idx × circle.Idx) ≫
        eqToHom (congrArg (N.prod circle).face
          (by rw [circleShear_idxIso, OrderIso.refl_apply])) ≫
        faceProdCircleIso N s =
      faceProdCircleIso N s ≫ circleShear (N.face s) (hh.comp isPLMap_face_val) := by
  have e : (circleShear N hh).idxIso ((s, ⊤) : N.Idx × circle.Idx) =
      ((s, ⊤) : N.Idx × circle.Idx) := by
    rw [circleShear_idxIso, OrderIso.refl_apply]
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp only [CategoryTheory.comp_apply, faceProdCircleIso_apply, circleShear_apply,
    eqToHom_face_apply_coe e, Iso.face_apply_coe]
  -- The shear of the face is by `h ∘ Subtype.val`, which `simp` does not apply to the point.
  exact congrArg (Prod.mk _) (congrArg (fun c =>
    HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c _) (Function.comp_apply (f := h)))

end PLCell

/-! ### Circle cells -/

/-- A **circle cell** into a space `Y`: a cell `base`, with a continuous map `map` from it to
`Y`. With an action of `Circle` on `Y`, it stands for the trivial circle bundle
`base × S¹` with the equivariant map `(n, u) ↦ u • map n` (`CircleCell.totalMap`). -/
structure CircleCell (Y : Type v) [TopologicalSpace Y] where
  /-- The base cell. -/
  base : PLCell.{0}
  /-- The map from the base. -/
  map : C(base, Y)

namespace CircleCell

variable {Y : Type v} [TopologicalSpace Y]

section Total

variable (X : CircleCell Y)

/-- The **total cell** of a circle cell, the product of its base with the model circle. The body
is exposed, and `implicit_reducible`, so that points of the total cell are pairs. -/
@[expose, implicit_reducible]
def total : PLCell.{0} :=
  X.base.prod PLCell.circle

theorem total_def : X.total = X.base.prod PLCell.circle :=
  (rfl)

/-- The greatest stratum of the total cell has dimension one more than that of the base. -/
@[simp]
theorem dim_top_total : X.total.dim ⊤ = X.base.dim ⊤ + 1 :=
  (rfl)

variable [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The equivariant map of a circle cell, `(n, u) ↦ u • g n` on its total cell, where `u` acts
through `AddCircle.toCircle`. -/
def totalMap : C(X.total, Y) where
  toFun p := AddCircle.toCircle p.2 • X.map p.1
  continuous_toFun :=
    (AddCircle.continuous_toCircle.comp continuous_snd).smul (X.map.continuous.comp continuous_fst)

theorem totalMap_apply (p : X.total) :
    X.totalMap p = AddCircle.toCircle p.2 • X.map p.1 :=
  (rfl)

/-- The map of a total cell is equivariant for the translations of the circle factor. -/
theorem totalMap_add (n : X.base) (u v : AddCircle (1 : ℝ)) :
    X.totalMap ((n, u + v) : X.total) = v.toCircle • X.totalMap ((n, u) : X.total) := by
  rw [totalMap_apply, totalMap_apply, AddCircle.toCircle_add, mul_comm, mul_smul]

end Total

/-! ### Morphisms of circle cells -/

section Hom

variable [MulAction Circle Y]

/-- A **morphism** of circle cells from `X` to `X'`: an isomorphism `baseIso` of the bases and a
piecewise-linear map `shift` from the base of `X` to the circle, such that
`toCircle (shift n) • X'.map (baseIso n) = X.map n`. It stands for the isomorphism
`(n, u) ↦ (baseIso n, shift n + u)` of total cells (`CircleCell.Hom.totalIso`). -/
@[ext]
structure Hom (X X' : CircleCell Y) where
  /-- The isomorphism of the bases. -/
  baseIso : X.base ⟶ X'.base
  /-- The shift of the circle coordinate. -/
  shift : X.base → AddCircle (1 : ℝ)
  /-- The shift is piecewise linear. -/
  isPLMap_shift : X.base.triangulation.IsPLMap addCircle shift
  /-- The isomorphism commutes with the maps to `Y`. -/
  smul_map_baseIso (n : X.base) : (shift n).toCircle • X'.map (baseIso n) = X.map n

/-- The morphism of circle cells with isomorphism of bases `φ` and shift `0`, for an isomorphism
`φ` of the bases that commutes with the maps to `Y`. -/
@[expose]
def Hom.ofBaseIso {X X' : CircleCell Y} (φ : X.base ⟶ X'.base)
    (h : ∀ n, X'.map (φ n) = X.map n) : Hom X X' where
  baseIso := φ
  shift _ := 0
  isPLMap_shift := isPLMap_const _ _ 0
  smul_map_baseIso n := by rw [AddCircle.toCircle_zero, one_smul, h]

@[simp]
theorem Hom.ofBaseIso_baseIso {X X' : CircleCell Y} (φ : X.base ⟶ X'.base)
    (h : ∀ n, X'.map (φ n) = X.map n) : (Hom.ofBaseIso φ h).baseIso = φ :=
  (rfl)

@[simp]
theorem Hom.ofBaseIso_shift_apply {X X' : CircleCell Y} (φ : X.base ⟶ X'.base)
    (h : ∀ n, X'.map (φ n) = X.map n) (n : X.base) : (Hom.ofBaseIso φ h).shift n = 0 :=
  (rfl)

/-- A morphism of circle cells whose shift vanishes at `n` commutes with the maps to `Y` at `n`:
`X'.map (baseIso n) = X.map n`. -/
theorem Hom.map_baseIso_of_shift_eq_zero {X X' : CircleCell Y} (f : Hom X X') {n : X.base}
    (h : f.shift n = 0) : X'.map (f.baseIso n) = X.map n := by
  rw [← f.smul_map_baseIso, h, AddCircle.toCircle_zero, one_smul]

/-- Circle cells form a groupoid. The identity is the identity of the base with shift `0`; the
composite of `(φ, h)` and `(φ', h')` is `(φ ≫ φ', n ↦ h n + h' (φ n))`, and the inverse of
`(φ, h)` is `(φ⁻¹, m ↦ -h (φ⁻¹ m))`. -/
instance instGroupoid : Groupoid (CircleCell Y) where
  Hom := Hom
  id X := Hom.ofBaseIso (𝟙 X.base) fun n => by rw [CategoryTheory.id_apply]
  comp f g :=
    { baseIso := f.baseIso ≫ g.baseIso
      shift := fun n => f.shift n + g.shift (f.baseIso n)
      isPLMap_shift :=
        f.isPLMap_shift.addCircle_add (g.isPLMap_shift.comp (PLCell.Iso.isPLMap f.baseIso))
      smul_map_baseIso n := by
        rw [AddCircle.toCircle_add, mul_smul, CategoryTheory.comp_apply, g.smul_map_baseIso,
          f.smul_map_baseIso] }
  inv f :=
    { baseIso := inv f.baseIso
      shift := fun m => -f.shift (inv f.baseIso m)
      isPLMap_shift := (f.isPLMap_shift.comp (PLCell.Iso.isPLMap (inv f.baseIso))).addCircle_neg
      smul_map_baseIso m := by
        rw [← f.smul_map_baseIso, IsIso.inv_hom_id_apply, smul_smul, AddCircle.toCircle_neg,
          inv_mul_cancel, one_smul] }
  id_comp f := Hom.ext (Category.id_comp _) (funext fun n => by simp)
  comp_id f := Hom.ext (Category.comp_id _) (funext fun n => by simp)
  assoc f g k := Hom.ext (Category.assoc _ _ _) (funext fun n => by simp [add_assoc])
  inv_comp f := Hom.ext (IsIso.inv_hom_id _) (funext fun m => by simp)
  comp_inv f := Hom.ext (IsIso.hom_inv_id _) (funext fun n => by simp)

variable {X X' X'' : CircleCell Y}

/-- Two morphisms of circle cells are equal when their isomorphisms of bases and their shifts
are. -/
@[ext]
theorem hom_ext {f g : X ⟶ X'} (h₁ : Hom.baseIso f = Hom.baseIso g)
    (h₂ : Hom.shift f = Hom.shift g) : f = g :=
  Hom.ext h₁ h₂

@[simp]
theorem id_baseIso (X : CircleCell Y) : Hom.baseIso (𝟙 X) = 𝟙 X.base :=
  (rfl)

@[simp]
theorem id_shift_apply (X : CircleCell Y) (n : X.base) : Hom.shift (𝟙 X) n = 0 :=
  (rfl)

@[simp]
theorem comp_baseIso (f : X ⟶ X') (g : X' ⟶ X'') :
    Hom.baseIso (f ≫ g) = Hom.baseIso f ≫ Hom.baseIso g :=
  (rfl)

@[simp]
theorem comp_shift_apply (f : X ⟶ X') (g : X' ⟶ X'') (n : X.base) :
    Hom.shift (f ≫ g) n = Hom.shift f n + Hom.shift g (Hom.baseIso f n) :=
  (rfl)

@[simp]
theorem inv_baseIso (f : X ⟶ X') : Hom.baseIso (inv f) = inv (Hom.baseIso f) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

@[simp]
theorem inv_shift_apply (f : X ⟶ X') (m : X'.base) :
    Hom.shift (inv f) m = -Hom.shift f (inv (Hom.baseIso f) m) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The base map of the morphism `eqToHom h` of circle cells is `eqToHom` of the equality of
the bases. -/
theorem eqToHom_baseIso (h : X = X') : Hom.baseIso (eqToHom h) = eqToHom (congrArg base h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, id_baseIso]

/-- The shift of the morphism `eqToHom h` of circle cells is zero. -/
@[simp]
theorem eqToHom_shift_apply (h : X = X') (n : X.base) : Hom.shift (eqToHom h) n = 0 := by
  subst h
  rw [eqToHom_refl, id_shift_apply]

/-- Every circle cell is isomorphic to a circle cell over a member of the family
`PLCell.representative`. -/
theorem exists_nonempty_iso_representative (X : CircleCell Y) :
    ∃ (s : PLCell.Representative.{0}) (m : C(PLCell.representative s, Y)),
      Nonempty (X ≅ ⟨PLCell.representative s, m⟩) := by
  obtain ⟨s, ⟨e⟩⟩ := PLCell.exists_nonempty_iso_representative X.base
  refine ⟨s, X.map.comp (ContinuousMap.ofClass (ConcreteCategory.hom (inv e.hom))),
    ⟨(Groupoid.isoEquivHom _ _).symm (Hom.ofBaseIso e.hom fun n => ?_)⟩⟩
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
  exact congrArg X.map (IsIso.hom_inv_id_apply e.hom n)

end Hom

/-! ### The isomorphism of total cells -/

section TotalIso

variable [MulAction Circle Y] {X X' X'' : CircleCell Y}

/-- The isomorphism of total cells induced by a morphism `(φ, h)` of circle cells,
`(n, u) ↦ (φ n, h n + u)`: the shear by `h` followed by the product of `φ` with the identity of
the circle (`PLCell.circleShearProd`). -/
@[expose]
def Hom.totalIso (f : X ⟶ X') : X.total ⟶ X'.total :=
  PLCell.circleShearProd (Hom.isPLMap_shift f) (Hom.baseIso f)

theorem Hom.totalIso_def (f : X ⟶ X') :
    Hom.totalIso f = PLCell.circleShearProd (Hom.isPLMap_shift f) (Hom.baseIso f) :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
theorem Hom.totalIso_apply (f : X ⟶ X') (p : X.total) :
    Hom.totalIso f p =
      ((Hom.baseIso f p.1, HAdd.hAdd (α := AddCircle (1 : ℝ))
        (β := AddCircle (1 : ℝ)) (Hom.shift f p.1) p.2) :
        X'.total) := by
  rw [Hom.totalIso_def, PLCell.circleShearProd_apply]

theorem Hom.totalIso_idxIso (f : X ⟶ X') :
    (Hom.totalIso f).idxIso = (Hom.baseIso f).idxIso.prodCongr (OrderIso.refl _) := by
  rw [Hom.totalIso_def, PLCell.circleShearProd_idxIso]

/-- The isomorphism of total cells induced by a morphism of circle cells commutes with their
equivariant maps. -/
@[simp]
theorem Hom.totalMap_totalIso_apply [ContinuousSMul Circle Y] (f : X ⟶ X') (p : X.total) :
    X'.totalMap (Hom.totalIso f p) = X.totalMap p := by
  rw [Hom.totalIso_apply, totalMap_apply, totalMap_apply, AddCircle.toCircle_add, mul_comm,
    mul_smul, Hom.smul_map_baseIso]

@[simp]
theorem Hom.totalIso_id (X : CircleCell Y) : Hom.totalIso (𝟙 X) = 𝟙 X.total :=
  ConcreteCategory.hom_ext _ _ fun p => by simp [Hom.totalIso_apply]

@[simp]
theorem Hom.totalIso_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    Hom.totalIso (f ≫ g) = Hom.totalIso f ≫ Hom.totalIso g :=
  ConcreteCategory.hom_ext _ _ fun p => by simp [Hom.totalIso_apply, add_assoc, add_left_comm]

/-- The isomorphism of total cells of the morphism `eqToHom h` of circle cells is `eqToHom` of the
equality of the total cells. -/
theorem Hom.totalIso_eqToHom (h : X = X') :
    Hom.totalIso (eqToHom h) = eqToHom (congrArg total h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Hom.totalIso_id]

variable (Y) in
/-- Taking total cells is a functor from the groupoid of circle cells to that of cells. -/
@[expose]
def totalFunctor : CircleCell Y ⥤ PLCell.{0} where
  obj X := X.total
  map f := Hom.totalIso f
  map_id := Hom.totalIso_id
  map_comp := Hom.totalIso_comp

@[simp]
theorem totalFunctor_obj (X : CircleCell Y) : (totalFunctor Y).obj X = X.total :=
  (rfl)

@[simp]
theorem totalFunctor_map (f : X ⟶ X') : (totalFunctor Y).map f = Hom.totalIso f :=
  (rfl)

/-- The inverse of the isomorphism of total cells of a morphism of circle cells is the isomorphism
of total cells of the inverse morphism. -/
@[simp]
theorem Hom.inv_totalIso (f : X ⟶ X') : inv (Hom.totalIso f) = Hom.totalIso (inv f) :=
  ((totalFunctor Y).map_inv f).symm

end TotalIso

/-! ### Composition with a map of spaces -/

section Postcomp

variable {Z : Type*} [TopologicalSpace Z]

/-- The circle cell into `Z` obtained from a circle cell into `Y` by composing its map with a
continuous map `e : Y → Z`, over the same base. The body is exposed, and `implicit_reducible`, so
that points of its base are those of the base of `X`. -/
@[expose, implicit_reducible]
def postcomp (X : CircleCell Y) (e : C(Y, Z)) : CircleCell Z where
  base := X.base
  map := e.comp X.map

@[simp]
theorem postcomp_base (X : CircleCell Y) (e : C(Y, Z)) : (X.postcomp e).base = X.base :=
  (rfl)

@[simp]
theorem postcomp_map_apply (X : CircleCell Y) (e : C(Y, Z)) (n : X.base) :
    (X.postcomp e).map n = e (X.map n) :=
  (rfl)

/-- The total cell of `X.postcomp e` is the total cell of `X`. -/
@[simp]
theorem postcomp_total (X : CircleCell Y) (e : C(Y, Z)) : (X.postcomp e).total = X.total :=
  (rfl)

/-- Composing a circle cell with `e` and then with `e'` is composing it with `e' ∘ e`. -/
@[simp]
theorem postcomp_postcomp {W : Type*} [TopologicalSpace W] (X : CircleCell Y) (e : C(Y, Z))
    (e' : C(Z, W)) : (X.postcomp e).postcomp e' = X.postcomp (e'.comp e) :=
  (rfl)

/-- For an equivariant map `e`, the equivariant map of `X.postcomp e` is the equivariant map of
the circle cell followed by `e`. -/
theorem totalMap_postcomp_apply [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (X : CircleCell Y) {e : C(Y, Z)}
    (he : ∀ (c : Circle) (y : Y), e (c • y) = c • e y) (p : X.total) :
    (X.postcomp e).totalMap p = e (X.totalMap p) := by
  rw [totalMap_apply, totalMap_apply, postcomp_map_apply, he]

variable [MulAction Circle Y] [MulAction Circle Z] {X X' X'' : CircleCell Y}

/-- A morphism `(φ, h)` of circle cells from `X` to `X'`, composed with an equivariant map `e`:
the morphism `(φ, h)` from `X.postcomp e` to `X'.postcomp e`. -/
def Hom.postcomp (f : X ⟶ X') {e : C(Y, Z)} (he : ∀ (c : Circle) (y : Y), e (c • y) = c • e y) :
    X.postcomp e ⟶ X'.postcomp e where
  baseIso := (Hom.baseIso f : X.base ⟶ X'.base)
  shift := (Hom.shift f : X.base → AddCircle (1 : ℝ))
  isPLMap_shift := Hom.isPLMap_shift f
  smul_map_baseIso n := by
    rw [postcomp_map_apply, postcomp_map_apply, ← he, Hom.smul_map_baseIso]

variable {e : C(Y, Z)} (he : ∀ (c : Circle) (y : Y), e (c • y) = c • e y)

@[simp]
theorem Hom.postcomp_baseIso (f : X ⟶ X') :
    Hom.baseIso (Hom.postcomp f he) = (Hom.baseIso f : X.base ⟶ X'.base) :=
  (rfl)

@[simp]
theorem Hom.postcomp_shift (f : X ⟶ X') :
    Hom.shift (Hom.postcomp f he) = (Hom.shift f : X.base → AddCircle (1 : ℝ)) :=
  (rfl)

@[simp]
theorem Hom.postcomp_id (X : CircleCell Y) : Hom.postcomp (𝟙 X) he = 𝟙 (X.postcomp e) :=
  -- The bases of `X.postcomp e` and `X` agree by definition (`postcomp_base`), which `rw`
  -- cannot use under `𝟙`, since the type of the identity depends on the base.
  hom_ext (by rw [Hom.postcomp_baseIso, id_baseIso, id_baseIso]; rfl)
    (funext fun n => by rw [Hom.postcomp_shift, id_shift_apply, id_shift_apply])

@[simp]
theorem Hom.postcomp_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    Hom.postcomp (f ≫ g) he = Hom.postcomp f he ≫ Hom.postcomp g he :=
  hom_ext (by rw [Hom.postcomp_baseIso, comp_baseIso, comp_baseIso, Hom.postcomp_baseIso,
      Hom.postcomp_baseIso])
    (funext fun n => by
      rw [Hom.postcomp_shift, comp_shift_apply, comp_shift_apply, Hom.postcomp_shift,
        Hom.postcomp_shift, Hom.postcomp_baseIso])

/-- The isomorphism of total cells of `Hom.postcomp f he` is that of `f`, since `X.postcomp e`
and `X` have the same total cell (`CircleCell.postcomp_total`). -/
@[simp]
theorem Hom.totalIso_postcomp (f : X ⟶ X') :
    Hom.totalIso (Hom.postcomp f he) = (Hom.totalIso f : X.total ⟶ X'.total) :=
  ConcreteCategory.hom_ext _ _ fun p => by
    rw [Hom.totalIso_apply, Hom.totalIso_apply, Hom.postcomp_baseIso, Hom.postcomp_shift]

end Postcomp

/-! ### Faces -/

section Face

variable (X : CircleCell Y)

/-- The **face** of a circle cell at a stratum `s` of its base: the circle cell over the face of
the base at `s`, with the restriction of the map. -/
@[expose, implicit_reducible]
def face (s : X.base.Idx) : CircleCell Y where
  base := X.base.face s
  map := X.map.comp ⟨Subtype.val, continuous_subtypeVal⟩

@[simp]
theorem face_base (s : X.base.Idx) : (X.face s).base = X.base.face s :=
  (rfl)

@[simp]
theorem face_map_apply (s : X.base.Idx) (x : (X.face s).base) : (X.face s).map x = X.map x.val :=
  (rfl)

variable {X}

/-- The isomorphism `PLCell.faceProdCircleIso` from the face of the total cell at `(s, ⊤)` to the
total cell of the face at `s` commutes with the equivariant maps. -/
@[simp]
theorem totalMap_faceProdCircleIso_apply [MulAction Circle Y] [ContinuousSMul Circle Y]
    {s : X.base.Idx} (p : X.total.face ((s, ⊤) : X.base.Idx × PLCell.circle.Idx)) :
    (X.face s).totalMap (PLCell.faceProdCircleIso X.base s p) = X.totalMap p.val := by
  rw [PLCell.faceProdCircleIso_apply, totalMap_apply, totalMap_apply, face_map_apply]

end Face

section HomFace

variable [MulAction Circle Y] {X X' X'' : CircleCell Y}

/-- The **face** of a morphism `(φ, h)` of circle cells at a stratum `s` of the base of its
source: the face of `φ` at `s` (`PLCell.Iso.face`), with the restriction of `h`. -/
def Hom.face (f : X ⟶ X') (s : X.base.Idx) :
    X.face s ⟶ X'.face ((Hom.baseIso f).idxIso s) where
  baseIso := PLCell.Iso.face (Hom.baseIso f) s
  shift x := Hom.shift f x.val
  isPLMap_shift := (Hom.isPLMap_shift f).comp PLCell.isPLMap_face_val
  smul_map_baseIso x := by
    rw [face_map_apply, face_map_apply, PLCell.Iso.face_apply_coe]
    exact Hom.smul_map_baseIso f x.val

theorem Hom.face_baseIso (f : X ⟶ X') (s : X.base.Idx) :
    Hom.baseIso (Hom.face f s) = PLCell.Iso.face (Hom.baseIso f) s :=
  (rfl)

@[simp]
theorem Hom.face_shift_apply (f : X ⟶ X') (s : X.base.Idx) (x : (X.face s).base) :
    Hom.shift (Hom.face f s) x = Hom.shift f x.val :=
  (rfl)

/-- The base map of the face of a morphism of circle cells is the restriction of its base map. -/
@[simp]
theorem Hom.face_baseIso_apply_coe (f : X ⟶ X') (s : X.base.Idx) (x : (X.face s).base) :
    (Hom.baseIso (Hom.face f s) x).val = Hom.baseIso f x.val :=
  PLCell.Iso.face_apply_coe _ _ _

/-- The inverse of the base map of the face of a morphism of circle cells is the restriction of
the inverse of its base map. -/
@[simp]
theorem Hom.inv_face_baseIso_apply_coe (f : X ⟶ X') (s : X.base.Idx)
    (y : (X'.face ((Hom.baseIso f).idxIso s)).base) :
    (inv (Hom.baseIso (Hom.face f s)) y).val = inv (Hom.baseIso f) y.val :=
  PLCell.Iso.inv_face_apply_coe _ _ _

/-- The morphism `eqToHom` between the faces of a circle cell at equal strata maps a point of the
base to itself. -/
@[simp]
theorem eqToHom_face_baseIso_apply_coe {X : CircleCell Y} {s t : X.base.Idx} (h : s = t)
    (x : (X.face s).base) : (Hom.baseIso (eqToHom (congrArg X.face h)) x).val = x.val := by
  subst h
  rw [eqToHom_refl, id_baseIso, CategoryTheory.id_apply]

/-- The face of the identity of `X` at `s` is the morphism `eqToHom` from the face of `X` at `s`
to that at `(𝟙 X.base).idxIso s`, which is `s`. -/
theorem Hom.face_id (X : CircleCell Y) (s : X.base.Idx) :
    Hom.face (𝟙 X) s =
      eqToHom (congrArg X.face (by rw [id_baseIso, PLCell.id_idxIso, OrderIso.refl_apply])) := by
  refine hom_ext ?_ (funext fun x => ?_)
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    simp
  · simp

/-- The face at `s` of a composite of morphisms of circle cells is the composite of the faces, at
`s` and at its image, followed by the morphism `eqToHom` between the faces of `X''` at the two
equal indices. -/
theorem Hom.face_comp (f : X ⟶ X') (g : X' ⟶ X'') (s : X.base.Idx) :
    Hom.face (f ≫ g) s = Hom.face f s ≫ Hom.face g ((Hom.baseIso f).idxIso s) ≫
      eqToHom (congrArg X''.face
        (by rw [comp_baseIso, PLCell.comp_idxIso, OrderIso.trans_apply])) := by
  refine hom_ext ?_ (funext fun x => ?_)
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    simp
  · simp

/-- The face of the inverse of `f` at the image of `s` is the inverse of the face of `f` at `s`,
followed by the morphism `eqToHom` between the faces of `X` at the two equal indices. -/
theorem Hom.face_inv (f : X ⟶ X') (s : X.base.Idx) :
    Hom.face (inv f) ((Hom.baseIso f).idxIso s) = inv (Hom.face f s) ≫
      eqToHom (congrArg X.face
        (by rw [inv_baseIso, PLCell.inv_idxIso, OrderIso.symm_apply_apply])) := by
  refine hom_ext ?_ (funext fun x => ?_)
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    simp
  · simp

/-- The first coordinate of the image of a stratum `s` under the isomorphism of total cells of a
morphism `(φ, h)` of circle cells is the image of the first coordinate of `s` under `φ`. -/
theorem Hom.totalIso_idxIso_apply_fst (f : X ⟶ X') (s : X.total.Idx) :
    ((Hom.totalIso f).idxIso s : X'.base.Idx × PLCell.circle.Idx).1 =
      (Hom.baseIso f).idxIso (s : X.base.Idx × PLCell.circle.Idx).1 := by
  rw [Hom.totalIso_def, PLCell.circleShearProd_idxIso_apply_fst]

/-- The index of the face at `(s, ⊤)` under the isomorphism of total cells of a morphism of
circle cells is `(φ s, ⊤)`. -/
theorem Hom.totalIso_idxIso_apply_mk (f : X ⟶ X') (s : X.base.Idx) :
    (Hom.totalIso f).idxIso ((s, ⊤) : X.base.Idx × PLCell.circle.Idx) =
      (((Hom.baseIso f).idxIso s, ⊤) : X'.base.Idx × PLCell.circle.Idx) := by
  rw [Hom.totalIso_idxIso, OrderIso.prodCongr_apply, Prod.map_apply, OrderIso.refl_apply]

/-- The faces of a morphism of circle cells are compatible with `PLCell.faceProdCircleIso`: the
face of the isomorphism of total cells at `(s, ⊤)`, read through `PLCell.faceProdCircleIso`, is
the isomorphism of total cells of the face of the morphism. -/
@[reassoc]
theorem Hom.face_totalIso_comp_faceProdCircleIso (f : X ⟶ X') (s : X.base.Idx) :
    PLCell.Iso.face (Hom.totalIso f) ((s, ⊤) : X.base.Idx × PLCell.circle.Idx) ≫
      eqToHom (congrArg X'.total.face (Hom.totalIso_idxIso_apply_mk f s)) ≫
      PLCell.faceProdCircleIso X'.base ((Hom.baseIso f).idxIso s) =
      PLCell.faceProdCircleIso X.base s ≫ Hom.totalIso (Hom.face f s) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp only [CategoryTheory.comp_apply]
  -- The target of `PLCell.faceProdCircleIso` is `(X.base.face s).prod PLCell.circle`, which
  -- `simp` does not match with `(X.face s).total`, so `Hom.totalIso_apply` is instantiated.
  rw [Hom.totalIso_apply (Hom.face f s) (PLCell.faceProdCircleIso X.base s p),
    PLCell.faceProdCircleIso_apply, PLCell.faceProdCircleIso_apply]
  simp only [PLCell.eqToHom_face_apply_coe (Hom.totalIso_idxIso_apply_mk f s),
    PLCell.Iso.face_apply_coe, Hom.totalIso_apply]
  -- The point of the base of the face is not matched with the point of the face of the base in
  -- the statements of `Hom.face_baseIso_apply_coe` and `Hom.face_shift_apply`, so it is given.
  let x : (X.face s).base := ⟨p.val.1, (PLCell.prod_stratum_le_iff.1 p.property).1⟩
  exact Prod.ext (Subtype.ext (Hom.face_baseIso_apply_coe f s x).symm)
    (congrArg (fun c => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) c _)
      (Hom.face_shift_apply f s x).symm)

end HomFace

end CircleCell

end SymplecticGeometry

end
