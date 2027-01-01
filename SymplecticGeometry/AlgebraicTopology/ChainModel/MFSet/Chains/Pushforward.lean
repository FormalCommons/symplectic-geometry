/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map

/-!
# Chains of an MF-set: functoriality in morphisms of MF-sets

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic`, where
the chains of an MF-set `Y` on a topological space `X` are defined as the chains of the family of
continuous maps from its cells, and
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`, where their functoriality in
continuous maps of `X` is.

The chains are functorial in morphisms of MF-sets [Pardon2016, §8.7.1]. A morphism `f : Y ⟶ Z`
gives a morphism of families over `f` (`SymplecticGeometry.MFSet.cellMapFamilyHomOver`), from the
family of continuous maps from the cells of `Y` to that of `Z`: at an index `i`, it precomposes a
map with the inverse of the isomorphism of cells `f.iso i`. It commutes with the restrictions to
the faces since `f` is compatible with the face identifications (`MFSet.Hom.faceIso_comp_iso`).
The maps of chains induced by `f` are those of this morphism of families
(`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward`): a generator
`(i, σ)` goes to `(f.map i, σ ∘ (f.iso i)⁻¹)`
(`SymplecticGeometry.MFSet.CellMapFamily.pushforward`), and its summand to the summand of the
image by the transport of orientations `PLCell.Iso.orientationEquiv` along `f.iso i`. Their
commutation with the differential, their functoriality and their naturality in continuous maps
of `X` are the generic statements of that file for this morphism of families. Over `R`
this gives the functor `SymplecticGeometry.MFSet.chainsPushforwardFunctor`
from `MFSet` to complexes of `R`-modules.

## Main definitions

* `SymplecticGeometry.MFSet.cellMapFamilyHomOver`: the morphism of families of continuous maps
  over a morphism of MF-sets.
* `SymplecticGeometry.MFSet.CellMapFamily.pushforward`: the image of a generator under a morphism of
  MF-sets.
* `SymplecticGeometry.MFSet.intChainsPushforward`,
  `SymplecticGeometry.MFSet.intChainComplexPushforward`,
  `SymplecticGeometry.MFSet.chainsPushforward`: the maps of chains over `ℤ` and over `R` induced by
  a morphism of MF-sets.
* `SymplecticGeometry.MFSet.chainsPushforwardFunctor`: the chains over `R` as a functor of the
  MF-set.

## Main results

* `SymplecticGeometry.MFSet.cellMapFamilyHomOver_id`,
  `SymplecticGeometry.MFSet.cellMapFamilyHomOver_comp`: the morphisms of families over the
  identity and over a composite.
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

variable (X) in
/-- The **morphism of families of continuous maps over a morphism of MF-sets** `f : Y ⟶ Z`: at an
index `i` of `Y`, it reads a continuous map on the cell of `i` as one on the cell of `f.map i`,
by precomposing it with the inverse of the isomorphism of cells `f.iso i`. It commutes with the
restrictions to the faces since `f` is compatible with the face identifications
(`MFSet.Hom.faceIso_comp_iso`). -/
@[expose]
def cellMapFamilyHomOver (f : Y ⟶ Z) : (Y.cellMapFamily X).HomOver f (Z.cellMapFamily X) where
  app i σ := σ.comp (ContinuousMap.ofClass (ConcreteCategory.hom (inv (f.iso i))))
  app_res i t σ := by
    refine (cast_continuousMap_eq_iff (f.map_faceIdx i t) _ _).mpr fun x => ?_
    have h : inv (f.iso (Y.faceIdx i t)) ≫ inv (Y.faceIso i t) =
        eqToHom (congrArg Z.cell (f.map_faceIdx i t)) ≫
          inv (Z.faceIso (f.map i) ((f.iso i).idxIso t)) ≫ inv ((f.iso i).face t) := by
      simpa using IsIso.inv_eq_inv.mpr (f.faceIso_comp_iso i t)
    have hx := ConcreteCategory.congr_hom h x
    simp only [ConcreteCategory.comp_apply] at hx
    -- Both maps are `σ`, after the inverses of the isomorphisms of cells; the `change` unfolds
    -- the restrictions of the family and the composites, whose points `rw` cannot reach.
    change σ (Y.cellFaceMap i t (inv (f.iso (Y.faceIdx i t)) x)) =
      σ (inv (f.iso i) (Z.cellFaceMap (f.map i) ((f.iso i).idxIso t)
        (ConcreteCategory.hom (eqToHom (congrArg Z.cell (f.map_faceIdx i t))) x)))
    rw [cellFaceMap_apply, cellFaceMap_apply, hx, PLCell.Iso.inv_face_apply_coe]

/-- The morphism of families over `f` precomposes a map on the cell of `i` with the inverse of
`f.iso i`.

Its left side states the coercion at the type `C(Z.cell (f.map i), X)`, the form in which `simp`
finds it (see `SymplecticGeometry.MFSet.cellMapFamily`). -/
@[simp]
theorem cellMapFamilyHomOver_app_apply (f : Y ⟶ Z) (i : Y.ι) (σ : (Y.cellMapFamily X).obj i)
    (x : Z.cell (f.map i)) :
    DFunLike.coe (F := C(Z.cell (f.map i), X)) ((cellMapFamilyHomOver X f).app i σ) x =
      σ (inv (f.iso i) x) :=
  (rfl)

example (f : Y ⟶ Z) (i : Y.ι) (σ : (Y.cellMapFamily X).obj i) (x : Z.cell (f.map i)) :
    (cellMapFamilyHomOver X f).app i σ x = σ (inv (f.iso i) x) := by
  simp only [cellMapFamilyHomOver_app_apply]

example (f : Y ⟶ Z) (i : Y.ι) (σ : (Y.cellMapFamily X).obj i) (x : Z.cell (f.map i)) :
    (cellMapFamilyHomOver X f).app i σ x = σ (inv (f.iso i) x) := by
  simp

variable (Y X) in
/-- The morphism of families of continuous maps over the identity of an MF-set is the identity
over `𝟙 Y`. -/
@[simp]
theorem cellMapFamilyHomOver_id :
    cellMapFamilyHomOver X (𝟙 Y) = Family.HomOver.id (Y.cellMapFamily X) :=
  Family.HomOver.ext fun i σ => ContinuousMap.ext fun x => by
    rw [cellMapFamilyHomOver_app_apply, Family.HomOver.id_app]
    exact congrArg σ (inv_id_iso_apply Y i x)

variable (X) in
/-- The morphism of families of continuous maps over a composite `f ≫ f'` is the composite of
those over `f` and over `f'`. -/
@[simp]
theorem cellMapFamilyHomOver_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    cellMapFamilyHomOver X (f ≫ f') =
      (cellMapFamilyHomOver X f).comp (cellMapFamilyHomOver X f') :=
  Family.HomOver.ext fun i σ => ContinuousMap.ext fun x => by
    -- The map of the composite has a type over `f'.map (f.map i)`, which `rw` does not match
    -- with `(f ≫ f').map i`, so its two steps are unfolded as a term.
    refine Eq.trans ?_ ((congrArg (fun τ : C(W.cell ((f ≫ f').map i), X) => τ x)
      (Family.HomOver.comp_app _ _ i σ)).trans
        ((cellMapFamilyHomOver_app_apply f' (f.map i) _ x).trans
          (cellMapFamilyHomOver_app_apply f i σ _))).symm
    rw [cellMapFamilyHomOver_app_apply]
    -- The isomorphism of cells of `f ≫ f'` at `i` is the composite of those of `f` and `f'`.
    exact congrArg σ <|
      (ConcreteCategory.congr_hom (IsIso.inv_comp (f := f.iso i) (h := f'.iso (f.map i))) x).trans
        (ConcreteCategory.comp_apply _ _ x)

/-- The morphisms of families of continuous maps over a morphism of MF-sets, which precompose,
commute with the morphisms of families induced by a continuous map of the space, which
postcompose. -/
theorem cellMapFamilyHomOver_app_cellMapFamilyMap_app {X' : Type*} [TopologicalSpace X']
    (f : Y ⟶ Z) (h : C(X, X')) (i : Y.ι) (σ : (Y.cellMapFamily X).obj i) :
    (cellMapFamilyHomOver X' f).app i ((Y.cellMapFamilyMap h).app i σ) =
      (Z.cellMapFamilyMap h).app (f.map i) ((cellMapFamilyHomOver X f).app i σ) :=
  ContinuousMap.ext fun x => by
    rw [cellMapFamilyHomOver_app_apply, cellMapFamilyMap_app, cellMapFamilyMap_app,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply, cellMapFamilyHomOver_app_apply]

namespace CellMapFamily

/-- The **image of a generator** under a morphism of MF-sets `f : Y ⟶ Z`: the generator of the
same degree with index `f.map g.idx`, whose map is that of `g`, read on the cell of `f.map g.idx`
through the inverse of the isomorphism of cells `f.iso g.idx`. It is the image of the generator
under the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyHomOver` over `f`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of `f.map g.idx`, is seen as the summand of the image wherever that summand is the type of an
argument, while `simp` does not unfold it. -/
@[expose, implicit_reducible]
def pushforward {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    (Z.cellMapFamily X).Generator n :=
  g.pushforward (cellMapFamilyHomOver X f)

/-- `SymplecticGeometry.MFSet.CellMapFamily.pushforward` unfolded: the image of a generator under
the morphism of families over `f`. -/
theorem pushforward_def {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    pushforward f g = g.pushforward (cellMapFamilyHomOver X f) :=
  (rfl)

/-- The image of a generator under the morphism of families over `f` is
`SymplecticGeometry.MFSet.CellMapFamily.pushforward f`, the form that `simp` keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.Generator.pushforward_cellMapFamilyHomOver {n : ℕ}
    (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    g.pushforward (cellMapFamilyHomOver X f) = pushforward f g :=
  (rfl)

/-! The next two lemmas are proved by `rfl`, so that `dsimp` can use them where the summand of a
generator, whose type depends on its index, is the type of an argument. -/

/-- The index of the image of a generator under `f` is the image of its index. -/
@[simp]
theorem pushforward_idx {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) :
    (pushforward f g).idx = f.map g.idx :=
  rfl

/-- The map of the image of a generator under `f` is the map of the generator after the inverse
of the isomorphism of cells of `f` at its index. -/
-- The coercion is stated at `C(Z.cell (f.map g.idx), X)`, the form to which `simp` puts the type
-- `(Z.cellMapFamily X).obj (pushforward f g).idx` before it applies post-lemmas (see
-- `SymplecticGeometry.MFSet.cellMapFamily`). So `simp only [pushforward_val_apply]` closes its own
-- statement, but on `(pushforward f g).val x` as written it fires only together with
-- `pushforward_idx`, which rewrites the index to `f.map g.idx`.
@[simp]
theorem pushforward_val_apply {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n)
    (x : Z.cell (f.map g.idx)) :
    DFunLike.coe (F := C(Z.cell (f.map g.idx), X)) (pushforward f g).val x =
      g.val (inv (f.iso g.idx) x) :=
  rfl

example {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) (x : Z.cell (f.map g.idx)) :
    (pushforward f g).val x = g.val (inv (f.iso g.idx) x) := by
  simp only [pushforward_idx, pushforward_val_apply]

example {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n) (x : Z.cell (f.map g.idx))
    (P : X → Prop) (h : P (g.val (inv (f.iso g.idx) x))) : P ((pushforward f g).val x) := by
  simpa using h

/-- The map of the image of a generator `g` under `f`, at the image of a point `x` under the
isomorphism of cells of `f` at the index of `g`, is the map of `g` at `x`. -/
theorem pushforward_val_iso_apply {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator n)
    (x : Y.cell g.idx) :
    (pushforward f g).val (f.iso g.idx x) = g.val x :=
  (pushforward_val_apply f g _).trans (congrArg g.val (IsIso.hom_inv_id_apply _ x))

/-- The image of a generator under the identity of an MF-set is the generator. -/
@[simp]
theorem pushforward_id {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    pushforward (𝟙 Y) g = g := by
  rw [pushforward_def, cellMapFamilyHomOver_id, Family.Generator.pushforward_id]

/-- The image under `f'` of the image under `f` of a generator is its image under the composite
`f ≫ f'`. -/
@[simp]
theorem pushforward_pushforward {n : ℕ} (f : Y ⟶ Z) (f' : Z ⟶ W)
    (g : (Y.cellMapFamily X).Generator n) :
    pushforward f' (pushforward f g) = pushforward (f ≫ f') g := by
  rw [pushforward_def, pushforward_def, pushforward_def, Family.Generator.pushforward_pushforward,
    cellMapFamilyHomOver_comp]

/-- The image under a morphism of MF-sets of the image of a generator under a continuous map is
the image under the continuous map of its image. -/
@[simp]
theorem pushforward_postcomp {X' : Type*} [TopologicalSpace X'] {n : ℕ} (f : Y ⟶ Z)
    (h : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    pushforward f (postcomp h g) = postcomp h (pushforward f g) := by
  rw [pushforward_def, pushforward_def, postcomp_def, postcomp_def,
    Family.Generator.pushforward_map _ _ _ _ (cellMapFamilyHomOver_app_cellMapFamilyMap_app f h)]

/-- The face of the image of a generator `g` under a morphism of MF-sets `f`, at the image
`(f.iso g.idx).idxIso t` of a stratum `t` of the cell of `g.idx`, is the image under `f` of the
face of `g` at `t`. -/
@[simp]
theorem faceAt_pushforward_idxIso {m n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator m)
    (t : (Y.cell g.idx).Idx) (ht' : (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso t) = n) :
    (pushforward f g).faceAt ((f.iso g.idx).idxIso t) ht' =
      pushforward f (g.faceAt t (by rwa [PLCell.Iso.dim_idxIso] at ht')) :=
  Family.Generator.faceAt_pushforward_idxIso _ g t ht'

/-- The face of the image of a generator `g` under a morphism of MF-sets `f`, at the image
`(f.iso g.idx).idxIso s` of a stratum `s` of codimension one of the cell of `g.idx`, is the image
under `f` of the face of `g` at `s`. -/
@[simp]
theorem face_pushforward_idxIso {n : ℕ} (f : Y ⟶ Z) (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx)
    (hs' : (Z.cell (f.map g.idx)).dim ⊤ =
      (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso s) + 1) :
    (pushforward f g).face ((f.iso g.idx).idxIso s) hs' =
      pushforward f (g.face s (by
        rwa [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso, PLCell.Iso.dim_idxIso]
          at hs')) :=
  Family.Generator.face_pushforward_idxIso _ g s hs'

end CellMapFamily

/-- The map of chains over `ℤ` of degree `n` induced by a morphism of MF-sets `f : Y ⟶ Z`: the map
of chains of the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyHomOver` over `f`.
It sends the summand of a generator `g` to the summand of its image under `f`, through the
transport of orientations `PLCell.Iso.orientationEquiv` along the isomorphism of cells
`f.iso g.idx`. -/
def intChainsPushforward (f : Y ⟶ Z) (n : ℕ) : (Y.cellMapFamily X).intChains n →ₗ[ℤ]
    (Z.cellMapFamily X).intChains n :=
  Family.intChainsPushforward (cellMapFamilyHomOver X f) n

/-- `SymplecticGeometry.MFSet.intChainsPushforward` unfolded. -/
theorem intChainsPushforward_def (f : Y ⟶ Z) (n : ℕ) :
    intChainsPushforward (X := X) f n = Family.intChainsPushforward (cellMapFamilyHomOver X f) n :=
  (rfl)

/-- The map of chains of the morphism of families over `f` is
`SymplecticGeometry.MFSet.intChainsPushforward f`, the form that `simp` keeps. -/
@[simp]
theorem Family.intChainsPushforward_cellMapFamilyHomOver (f : Y ⟶ Z) (n : ℕ) :
    Family.intChainsPushforward (cellMapFamilyHomOver X f) n = MFSet.intChainsPushforward f n :=
  (rfl)

/-- The map of chains induced by a morphism of MF-sets `f` sends the summand of a generator to
the summand of its image under `f`, through the transport of orientations along `f.iso g.idx`. -/
@[simp]
theorem intChainsPushforward_intChainsLof (f : Y ⟶ Z) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsPushforward f n (Family.intChainsLof g z) =
      Family.intChainsLof (CellMapFamily.pushforward f g)
        (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [intChainsPushforward_def]
  -- `CellMapFamily.pushforward f g` is `g.pushforward (cellMapFamilyHomOver X f)`
  -- (`CellMapFamily.pushforward_def`); the type of the summand depends on the generator, so the
  -- equation cannot be rewritten with.
  exact Family.intChainsPushforward_intChainsLof _ g z

variable (Y X) in
/-- The map of chains induced by the identity of an MF-set is the identity. -/
@[simp]
theorem intChainsPushforward_id (n : ℕ) :
    intChainsPushforward (X := X) (𝟙 Y) n = LinearMap.id := by
  rw [intChainsPushforward_def, cellMapFamilyHomOver_id, Family.intChainsPushforward_id]

/-- The map of chains induced by a composite of morphisms of MF-sets is the composite of the
maps of chains. -/
theorem intChainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) (n : ℕ) :
    intChainsPushforward (X := X) (f ≫ f') n =
      intChainsPushforward f' n ∘ₗ intChainsPushforward f n := by
  rw [intChainsPushforward_def, cellMapFamilyHomOver_comp, Family.intChainsPushforward_comp,
    intChainsPushforward_def, intChainsPushforward_def]

/-- The maps of chains induced by a morphism of MF-sets commute with the differential: the case
of `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsPushforward` for the morphism
of families over `f`. -/
theorem intDifferential_comp_intChainsPushforward (f : Y ⟶ Z) (n : ℕ) :
    (Z.cellMapFamily X).intDifferential n ∘ₗ intChainsPushforward f (n + 1) =
      intChainsPushforward f n ∘ₗ (Y.cellMapFamily X).intDifferential n := by
  rw [intChainsPushforward_def, intChainsPushforward_def,
    Family.intDifferential_comp_intChainsPushforward]

section Complex

variable (X) in
/-- The map of complexes of chains over `ℤ` induced by a morphism of MF-sets `f : Y ⟶ Z`: the map
of complexes of the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyHomOver` over
`f`. -/
def intChainComplexPushforward (f : Y ⟶ Z) : (Y.cellMapFamily X).intChainComplex ⟶
    (Z.cellMapFamily X).intChainComplex :=
  Family.intChainComplexPushforward (cellMapFamilyHomOver X f)

variable (X) in
/-- `SymplecticGeometry.MFSet.intChainComplexPushforward` unfolded. -/
theorem intChainComplexPushforward_def (f : Y ⟶ Z) :
    intChainComplexPushforward X f = Family.intChainComplexPushforward (cellMapFamilyHomOver X f) :=
  (rfl)

/-- The map of complexes of the morphism of families over `f` is
`SymplecticGeometry.MFSet.intChainComplexPushforward X f`, the form that `simp` keeps. -/
@[simp]
theorem Family.intChainComplexPushforward_cellMapFamilyHomOver (f : Y ⟶ Z) :
    Family.intChainComplexPushforward (cellMapFamilyHomOver X f) =
      MFSet.intChainComplexPushforward X f :=
  (rfl)

/-- The map of complexes of chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.MFSet.intChainsPushforward`. -/
@[simp]
theorem intChainComplexPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (intChainComplexPushforward X f).f n = ModuleCat.ofHom (intChainsPushforward f n) := by
  rw [intChainComplexPushforward_def, Family.intChainComplexPushforward_f,
    Family.intChainsPushforward_cellMapFamilyHomOver]

variable (Y X) in
/-- The map of complexes of chains over `ℤ` induced by the identity of an MF-set is the
identity. -/
@[simp]
theorem intChainComplexPushforward_id : intChainComplexPushforward X (𝟙 Y) = 𝟙 _ := by
  rw [intChainComplexPushforward_def, cellMapFamilyHomOver_id,
    Family.intChainComplexPushforward_id]

variable (X) in
/-- The map of complexes of chains over `ℤ` induced by a composite of morphisms of MF-sets is the
composite of the maps of complexes. -/
theorem intChainComplexPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    intChainComplexPushforward X (f ≫ f') =
      intChainComplexPushforward X f ≫ intChainComplexPushforward X f' := by
  rw [intChainComplexPushforward_def, cellMapFamilyHomOver_comp,
    Family.intChainComplexPushforward_comp, intChainComplexPushforward_def,
    intChainComplexPushforward_def]

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (X R) in
/-- The map of chains over `R` induced by a morphism of MF-sets `f : Y ⟶ Z`: the map of chains
over `R` of the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyHomOver` over `f`,
which is the base change to `R` of `SymplecticGeometry.MFSet.intChainComplexPushforward`
(`SymplecticGeometry.MFSet.chainsPushforward_eq_map`). -/
@[expose]
def chainsPushforward (f : Y ⟶ Z) : Y.chains X R ⟶ Z.chains X R :=
  Family.chainsPushforward R (cellMapFamilyHomOver X f)

variable (X R) in
/-- `SymplecticGeometry.MFSet.chainsPushforward` unfolded. -/
theorem chainsPushforward_def (f : Y ⟶ Z) :
    chainsPushforward X R f = Family.chainsPushforward R (cellMapFamilyHomOver X f) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` of the morphism of families over `f` is
`SymplecticGeometry.MFSet.chainsPushforward X R f`, the form that `simp` keeps. -/
@[simp]
theorem Family.chainsPushforward_cellMapFamilyHomOver (f : Y ⟶ Z) :
    Family.chainsPushforward R (cellMapFamilyHomOver X f) = MFSet.chainsPushforward X R f :=
  (rfl)

variable (X R) in
/-- The map of chains over `R` induced by a morphism of MF-sets `f` is the base change to `R` of
`SymplecticGeometry.MFSet.intChainComplexPushforward`, its image under `ModuleCat.baseChange`. -/
theorem chainsPushforward_eq_map (f : Y ⟶ Z) :
    chainsPushforward X R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
        (intChainComplexPushforward X f) := by
  rw [chainsPushforward_def, Family.chainsPushforward_eq_map, intChainComplexPushforward_def]

variable (X R) in
/-- The map of chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.intChainsPushforward`. -/
@[simp]
theorem chainsPushforward_f (f : Y ⟶ Z) (n : ℕ) :
    (chainsPushforward X R f).f n =
      ModuleCat.ofHom ((intChainsPushforward (X := X) f n).baseChange R) := by
  rw [chainsPushforward_def, Family.chainsPushforward_f,
    Family.intChainsPushforward_cellMapFamilyHomOver]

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
  rw [chainsPushforward_def]
  -- `CellMapFamily.pushforward f g` is `g.pushforward (cellMapFamilyHomOver X f)`
  -- (`CellMapFamily.pushforward_def`); the type of the summand depends on the generator, so the
  -- equation cannot be rewritten with.
  exact Family.chainsPushforward_f_chainsLof R _ g

variable (R) in
/-- The map of chains over `R` induced by a morphism of MF-sets `f` sends `r ⊗ z` in the summand
of a generator `g` to `r ⊗` the transport of `z` along `f.iso g.idx`, in the summand of the image
of `g` under `f`. -/
theorem chainsPushforward_f_chainsLof_tmul (f : Y ⟶ Z) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n) (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((chainsPushforward X R f).f n).hom (Family.chainsLof R g (r ⊗ₜ z)) =
      Family.chainsLof R (CellMapFamily.pushforward f g)
        (r ⊗ₜ PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [← LinearMap.comp_apply, chainsPushforward_f_chainsLof, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]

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
  rw [intChainsPushforward_def]
  -- `CellMapFamily.pushforward f g` is `g.pushforward (cellMapFamilyHomOver X f)`
  -- (`CellMapFamily.pushforward_def`); the type of the summand depends on the generator, so the
  -- equation cannot be rewritten with.
  exact Family.baseChange_intChainsPushforward_chainsLof R _ g x

variable (Y X R) in
/-- The map of chains over `R` induced by the identity of an MF-set is the identity. -/
@[simp]
theorem chainsPushforward_id : chainsPushforward X R (𝟙 Y) = 𝟙 _ := by
  rw [chainsPushforward_def, cellMapFamilyHomOver_id, Family.chainsPushforward_id]

variable (X R) in
/-- The map of chains over `R` induced by a composite of morphisms of MF-sets is the composite of
the maps of chains. -/
theorem chainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    chainsPushforward X R (f ≫ f') = chainsPushforward X R f ≫ chainsPushforward X R f' := by
  rw [chainsPushforward_def, cellMapFamilyHomOver_comp, Family.chainsPushforward_comp,
    chainsPushforward_def, chainsPushforward_def]

variable (R) in
/-- **Naturality in the space**: the maps of chains over `R` induced by a morphism of MF-sets
commute with the maps of chains induced by a continuous map, by
`SymplecticGeometry.MFSet.Family.chainsMap_comp_chainsPushforward` for the morphisms of families
over `f` and the morphisms of families induced by the continuous map. -/
theorem chainsMap_comp_chainsPushforward {X' : Type v} [TopologicalSpace X'] (f : Y ⟶ Z)
    (h : C(X, X')) :
    chainsMap R h ≫ chainsPushforward X' R f = chainsPushforward X R f ≫ chainsMap R h := by
  rw [chainsMap_def, chainsMap_def, chainsPushforward_def, chainsPushforward_def]
  exact Family.chainsMap_comp_chainsPushforward R _ _ _ _
    (cellMapFamilyHomOver_app_cellMapFamilyMap_app f h)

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
