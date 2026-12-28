/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic
public import SymplecticGeometry.Logic.Basic

/-!
# Morphisms of families over a morphism of MF-sets

For a morphism of MF-sets `f : Y ⟶ Z`, a family `F` over `Y` and a family `G` over `Z`, a
**morphism of families over `f`** (`SymplecticGeometry.MFSet.Family.HomOver f F G`) is a map
`app i : F.obj i → G.obj (f.map i)` at each index `i` of `Y` that commutes with the restriction
maps: restricting `F` at a stratum `t` of the cell of `i` and then applying `app` is applying
`app` and then restricting `G` at the image `(f.iso i).idxIso t` of `t`, up to the cast along
`MFSet.Hom.map_faceIdx`. The image of generators along which the chains of an MF-set on a space
are functorial in morphisms of MF-sets [Pardon2016, §8.7.1],
`SymplecticGeometry.MFSet.CellMapFamily.pushforward`, which reads the continuous map of a
generator on the cell of `Z` through the inverse of the isomorphism of cells of `f`, has this
shape.

Morphisms of families over `f` have identities over `𝟙 Y`
(`SymplecticGeometry.MFSet.Family.HomOver.id`) and composites over `f ≫ f'`
(`SymplecticGeometry.MFSet.Family.HomOver.comp`). Over `𝟙 Y`, or over any `f` equal to `𝟙 Y`,
they are the morphisms of families over `Y`, `SymplecticGeometry.MFSet.Family.Hom`, through the
casts along `MFSet.Hom.congr_map` (`SymplecticGeometry.MFSet.Family.HomOver.toHom`,
`SymplecticGeometry.MFSet.Family.Hom.toHomOver`).

A morphism `φ` over `f` sends a generator `g` of the chains of `F` to the generator of the chains
of `G` with index `f.map g.idx` and element `φ.app g.idx g.val`
(`SymplecticGeometry.MFSet.Family.Generator.pushforward`). Since `φ` commutes with the
restrictions, the face of the image at the image of a stratum is the image of the face, and,
together with the compatibility of the coefficients of the faces with `f`
(`SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff`), the summand of that face with its
coefficient is the summand of the image of the face with the coefficient transported along the
isomorphisms of cells of `f`. These are what a map of chains along `φ` needs to commute with the
differential. Their proofs follow those that the library first gave for the families of
continuous maps from the cells, whose image of generators,
`SymplecticGeometry.MFSet.CellMapFamily.pushforward`, is now defined from this one.

## Main definitions

* `SymplecticGeometry.MFSet.Family.HomOver`: a morphism of families over a morphism of MF-sets,
  with `SymplecticGeometry.MFSet.Family.HomOver.id` and
  `SymplecticGeometry.MFSet.Family.HomOver.comp`.
* `SymplecticGeometry.MFSet.Family.Hom.compHomOver`: a morphism of families over `Y` followed by a
  morphism over `f`, as a morphism over `f`.
* `SymplecticGeometry.MFSet.Family.HomOver.toHom`,
  `SymplecticGeometry.MFSet.Family.Hom.toHomOver`,
  `SymplecticGeometry.MFSet.Family.homOverIdEquiv`: morphisms of families over `𝟙 Y` are
  the morphisms of families over `Y`.
* `SymplecticGeometry.MFSet.Family.Generator.pushforward`: the image of a generator under a
  morphism of families over a morphism of MF-sets.

## Main results

* `SymplecticGeometry.MFSet.Family.HomOver.ext`: morphisms over `f` are equal when their maps
  agree.
* `SymplecticGeometry.MFSet.Family.HomOver.toHom_comp`: `toHom` sends composites to composites.
* `SymplecticGeometry.MFSet.Family.Generator.faceAt_pushforward`: the face of the image of a
  generator at the image of a stratum is the image of its face at that stratum.
* `SymplecticGeometry.MFSet.Family.Generator.pushforward_map`: images of generators under
  morphisms over `f` and under morphisms of families that commute with them agree.
* `SymplecticGeometry.MFSet.Family.intChainsLof_face_pushforward`: the summand of the face of the
  image of a generator, with its coefficient, is the summand of the image of the face, with the
  transported coefficient.

## Implementation notes

The face of the image of a generator `g` at `(f.iso g.idx).idxIso t` has index
`Z.faceIdx (f.map g.idx) ((f.iso g.idx).idxIso t)`, and the image of its face at `t` has index
`f.map (Y.faceIdx g.idx t)`: they are equal only through `MFSet.Hom.map_faceIdx`, so the elements
of the two generators live in two types. The generator-level lemmas of this file are therefore
stated as equalities of generators, and never on their elements: the index mismatch is resolved
once, by `SymplecticGeometry.MFSet.Family.Generator.ext` inside the proof of
`SymplecticGeometry.MFSet.Family.Generator.faceAt_pushforward`, and the summands of two equal
generators are compared through `SymplecticGeometry.MFSet.Family.intChainsLof_eq_of_eq`. In
particular no statement of this file has a term `(g.face s hs).val` of a type over
`(g.face s hs).idx`, which the `simp` lemmas `SymplecticGeometry.MFSet.Family.Generator.face_val`
and `SymplecticGeometry.MFSet.Family.Generator.faceAt_val` would produce and which a family's
restriction lemmas do not match. The strata of the cell of the image are given as a stratum `t'`
with a hypothesis `(f.iso g.idx).idxIso t = t'`, so that the lemmas apply to any form of `t'`.
Since `t` then does not occur on their left sides, `simp` cannot use them: their companions
`SymplecticGeometry.MFSet.Family.Generator.faceAt_pushforward_idxIso` and
`SymplecticGeometry.MFSet.Family.Generator.face_pushforward_idxIso`, stated at
`t' = (f.iso g.idx).idxIso t`, are `@[simp]`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' v'' v'''

namespace MFSet

namespace Family

variable {Y Z W : MFSet.{u}}

/-- A **morphism of families over a morphism of MF-sets** `f : Y ⟶ Z`, from a family `F` over `Y`
to a family `G` over `Z`: a map `app i : F.obj i → G.obj (f.map i)` for each index `i` of `Y`,
such that restricting at a stratum `t` of the cell of `i` and then applying `app` is applying
`app` and then restricting at the image `(f.iso i).idxIso t` of `t`, up to the cast along
`MFSet.Hom.map_faceIdx`. The types of `F` and `G` may live in different universes. -/
structure HomOver (f : Y ⟶ Z) (F : Family.{u, v} Y) (G : Family.{u, v'} Z) where
  /-- The map over an index. -/
  app : ∀ i : Y.ι, F.obj i → G.obj (f.map i)
  /-- The maps commute with the restrictions to the faces, up to the cast along
  `MFSet.Hom.map_faceIdx`. -/
  app_res : ∀ (i : Y.ι) (t : (Y.cell i).Idx) (x : F.obj i),
    cast (congrArg G.obj (f.map_faceIdx i t)) (app (Y.faceIdx i t) (F.res i t x)) =
      G.res (f.map i) ((f.iso i).idxIso t) (app i x)

namespace HomOver

variable {f : Y ⟶ Z} {f' : Z ⟶ W} {F : Family.{u, v} Y} {G : Family.{u, v'} Z}
  {H : Family.{u, v''} W}

/-- Two morphisms of families over `f` are equal when their maps agree at every element. -/
@[ext]
theorem ext {φ ψ : F.HomOver f G} (h : ∀ (i : Y.ι) (x : F.obj i), φ.app i x = ψ.app i x) :
    φ = ψ := by
  obtain ⟨φ, _⟩ := φ
  obtain ⟨ψ, _⟩ := ψ
  obtain rfl : φ = ψ := funext fun i => funext (h i)
  rfl

/-- `SymplecticGeometry.MFSet.Family.HomOver.app_res` as a heterogeneous equality, without the
cast. -/
theorem app_res_heq (φ : F.HomOver f G) (i : Y.ι) (t : (Y.cell i).Idx) (x : F.obj i) :
    φ.app (Y.faceIdx i t) (F.res i t x) ≍ G.res (f.map i) ((f.iso i).idxIso t) (φ.app i x) :=
  (cast_heq _ _).symm.trans (heq_of_eq (φ.app_res i t x))

variable (F) in
/-- The **identity morphism** of a family, over the identity of its MF-set: the identity at every
index. -/
protected def id : F.HomOver (𝟙 Y) F where
  app _ := _root_.id
  app_res i t _ :=
    cast_eq_iff_heq.mpr (F.res_hcongr rfl (heq_of_eq (id_iso_idxIso_apply Y i t).symm) .rfl)

variable (F) in
/-- The identity morphism of a family over `𝟙 Y` is the identity at every index. -/
@[simp]
theorem id_app (i : Y.ι) (x : F.obj i) : (HomOver.id F).app i x = x :=
  (rfl)

/-- The **composite** of a morphism `φ` of families over `f : Y ⟶ Z` and a morphism `ψ` over
`f' : Z ⟶ W`, over the composite `f ≫ f'`: at an index `i`, the map of `φ` at `i` followed by the
map of `ψ` at `f.map i`. -/
def comp (φ : F.HomOver f G) (ψ : G.HomOver f' H) : F.HomOver (f ≫ f') H where
  app i x := ψ.app (f.map i) (φ.app i x)
  app_res i t x :=
    cast_eq_iff_heq.mpr ((congr_arg₂_heq ψ.app (f.map_faceIdx i t) (φ.app_res_heq i t x)).trans
      ((ψ.app_res_heq _ _ _).trans
        (H.res_hcongr rfl (heq_of_eq (comp_iso_idxIso_apply f f' i t).symm) .rfl)))

/-- The composite of morphisms of families over `f` and `f'` is, at an index `i`, the map of the
first at `i` followed by the map of the second at `f.map i`. -/
@[simp]
theorem comp_app (φ : F.HomOver f G) (ψ : G.HomOver f' H) (i : Y.ι) (x : F.obj i) :
    (φ.comp ψ).app i x = ψ.app (f.map i) (φ.app i x) :=
  (rfl)

end HomOver

namespace Hom

variable {f : Y ⟶ Z} {F : Family.{u, v} Y} {F' : Family.{u, v''} Y} {G : Family.{u, v'} Z}

/-- The **composite of a morphism of families over `Y` with a morphism over `f : Y ⟶ Z`**, as a
morphism over `f`: at an index `i`, the map of `φ` at `i` followed by the map of `ψ` at `i`. It has
the maps of `φ.toHomOver.comp ψ`, but lies over `f` rather than over `𝟙 Y ≫ f`. -/
def compHomOver (φ : F.Hom F') (ψ : F'.HomOver f G) : F.HomOver f G where
  app i x := ψ.app i (φ.app i x)
  app_res i t x := by
    rw [φ.app_res]
    exact ψ.app_res i t (φ.app i x)

/-- The composite of a morphism of families over `Y` with a morphism over `f` is, at an index `i`,
the map of the first at `i` followed by the map of the second at `i`. -/
@[simp]
theorem compHomOver_app (φ : F.Hom F') (ψ : F'.HomOver f G) (i : Y.ι) (x : F.obj i) :
    (φ.compHomOver ψ).app i x = ψ.app i (φ.app i x) :=
  (rfl)

end Hom

/-! ### Morphisms over the identity -/

namespace Hom

variable {F : Family.{u, v} Y} {G : Family.{u, v'} Y}

/-- A morphism of families over `Y` as a morphism of families over the identity `𝟙 Y`: the same
maps. -/
def toHomOver (φ : F.Hom G) : F.HomOver (𝟙 Y) G where
  app := φ.app
  app_res i t x := cast_eq_iff_heq.mpr ((heq_of_eq (φ.app_res i t x)).trans
    (G.res_hcongr rfl (heq_of_eq (id_iso_idxIso_apply Y i t).symm) .rfl))

/-- The maps of a morphism of families over `Y`, read over `𝟙 Y`, are its maps. -/
@[simp]
theorem toHomOver_app (φ : F.Hom G) (i : Y.ι) (x : F.obj i) : φ.toHomOver.app i x = φ.app i x :=
  (rfl)

end Hom

namespace HomOver

variable {f : Y ⟶ Y} {f' : Y ⟶ Y} {F : Family.{u, v} Y} {G : Family.{u, v'} Y}
  {H : Family.{u, v''} Y}

/-- A morphism of families over a morphism `f` of MF-sets that is equal to the identity `𝟙 Y`,
as a morphism of families over `Y`: at each index `i`, its map followed by the cast along
`MFSet.Hom.congr_map hf i`. -/
def toHom (φ : F.HomOver f G) (hf : f = 𝟙 Y) : F.Hom G where
  app i x := cast (congrArg G.obj (Hom.congr_map hf i)) (φ.app i x)
  app_res i t x := by
    subst hf
    exact eq_of_heq ((cast_heq _ _).trans ((φ.app_res_heq i t x).trans
      (G.res_hcongr rfl (heq_of_eq (id_iso_idxIso_apply Y i t)) (cast_heq _ _).symm)))

/-- The map of `φ.toHom hf` at an index is that of `φ`, followed by the cast along
`MFSet.Hom.congr_map hf`. -/
theorem toHom_app (φ : F.HomOver f G) (hf : f = 𝟙 Y) (i : Y.ι) (x : F.obj i) :
    (φ.toHom hf).app i x = cast (congrArg G.obj (Hom.congr_map hf i)) (φ.app i x) :=
  (rfl)

/-- Over `𝟙 Y` itself, the map of `φ.toHom rfl` is that of `φ`. -/
@[simp]
theorem toHom_rfl_app (φ : F.HomOver (𝟙 Y) G) (i : Y.ι) (x : F.obj i) :
    (φ.toHom rfl).app i x = φ.app i x :=
  (rfl)

/-- The identity over `𝟙 Y`, read over `Y`, is the identity morphism of the family. -/
@[simp]
theorem toHom_id : (HomOver.id F).toHom rfl = Hom.id F :=
  Hom.ext fun i x => by rw [toHom_rfl_app, HomOver.id_app, Hom.id_app]

/-- Reading over `Y` a composite of morphisms over `f` and `f'` that are equal to `𝟙 Y` gives the
composite of the morphisms read over `Y`. -/
theorem toHom_comp (φ : F.HomOver f G) (ψ : G.HomOver f' H) (hf : f = 𝟙 Y) (hf' : f' = 𝟙 Y) :
    (φ.comp ψ).toHom (by subst hf hf'; simp) = (φ.toHom hf).comp (ψ.toHom hf') := by
  subst hf hf'
  exact Hom.ext fun i x => by
    rw [Hom.comp_app, toHom_rfl_app, toHom_rfl_app, toHom_app]
    -- Over `𝟙 Y ≫ 𝟙 Y`, the cast is along an equality of a type with itself.
    exact cast_eq _ _

/-- A morphism of families over `Y`, read over `𝟙 Y` and back, is itself. -/
@[simp]
theorem toHom_toHomOver (φ : F.Hom G) : φ.toHomOver.toHom rfl = φ :=
  (rfl)

/-- A morphism of families over `𝟙 Y`, read over `Y` and back, is itself. -/
@[simp]
theorem toHomOver_toHom (φ : F.HomOver (𝟙 Y) G) : (φ.toHom rfl).toHomOver = φ :=
  (rfl)

end HomOver

section Id

variable {F : Family.{u, v} Y} {G : Family.{u, v'} Y}

variable (F G) in
/-- The morphisms of families over `𝟙 Y` are the morphisms of families over `Y`. -/
def homOverIdEquiv : F.HomOver (𝟙 Y) G ≃ F.Hom G where
  toFun φ := φ.toHom rfl
  invFun φ := φ.toHomOver
  left_inv := HomOver.toHomOver_toHom
  right_inv := HomOver.toHom_toHomOver

/-- The equivalence `homOverIdEquiv` reads a morphism over `𝟙 Y` over `Y`. -/
@[simp]
theorem homOverIdEquiv_apply (φ : F.HomOver (𝟙 Y) G) :
    homOverIdEquiv F G φ = φ.toHom rfl :=
  (rfl)

/-- The inverse of `homOverIdEquiv` reads a morphism over `Y` over `𝟙 Y`. -/
@[simp]
theorem homOverIdEquiv_symm_apply (φ : F.Hom G) :
    (homOverIdEquiv F G).symm φ = φ.toHomOver :=
  (rfl)

variable (F) in
/-- The identity morphism of a family over `Y`, read over `𝟙 Y`, is the identity over `𝟙 Y`. -/
@[simp]
theorem Hom.toHomOver_id : (Hom.id F).toHomOver = HomOver.id F :=
  HomOver.ext fun i x => by rw [Hom.toHomOver_app, Hom.id_app, HomOver.id_app]

end Id

/-! ### The image of a generator -/

variable {f : Y ⟶ Z} {f' : Z ⟶ W} {F : Family.{u, v} Y} {G : Family.{u, v'} Z}
  {H : Family.{u, v''} W}

namespace Generator

/-- The **image of a generator** of the chains of `F` under a morphism of families `φ` over
`f : Y ⟶ Z`: the generator of the chains of `G` of the same degree with index `f.map g.idx`,
whose element is the image of the element of the generator under `φ`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of `f.map g.idx`, is seen as the summand of the image wherever that summand is the type of an
argument. -/
@[expose, implicit_reducible]
def pushforward {n : ℕ} (φ : F.HomOver f G) (g : F.Generator n) : G.Generator n where
  idx := f.map g.idx
  dim_top := by rw [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso, g.dim_top]
  val := φ.app g.idx g.val

/-- The index of the image of a generator under a morphism over `f` is the image of its index
under `f`. -/
@[simp]
theorem pushforward_idx {n : ℕ} (φ : F.HomOver f G) (g : F.Generator n) :
    (g.pushforward φ).idx = f.map g.idx :=
  (rfl)

/-- The element of the image of a generator under `φ` is the image of its element under `φ`. -/
@[simp]
theorem pushforward_val {n : ℕ} (φ : F.HomOver f G) (g : F.Generator n) :
    (g.pushforward φ).val = φ.app g.idx g.val :=
  (rfl)

/-- The image of a generator under the identity over `𝟙 Y` is the generator. -/
@[simp]
theorem pushforward_id {n : ℕ} (g : F.Generator n) : g.pushforward (HomOver.id F) = g :=
  (rfl)

/-- The image under `ψ` of the image under `φ` of a generator is its image under the composite
`φ.comp ψ`. -/
@[simp]
theorem pushforward_pushforward {n : ℕ} (φ : F.HomOver f G) (ψ : G.HomOver f' H)
    (g : F.Generator n) : (g.pushforward φ).pushforward ψ = g.pushforward (φ.comp ψ) :=
  (rfl)

/-- The image of a generator under a morphism of families over `Y`, read over `𝟙 Y`, is its image
`SymplecticGeometry.MFSet.Family.Generator.map` under that morphism. -/
@[simp]
theorem pushforward_toHomOver {G : Family.{u, v'} Y} {n : ℕ} (φ : F.Hom G) (g : F.Generator n) :
    g.pushforward φ.toHomOver = g.map φ :=
  (rfl)

/-- For morphisms `Φ` over `f` from `F` to `G` and `Φ'` over `f` from `F'` to `G'`, and morphisms
of families `φ : F.Hom F'` over `Y` and `ψ : G.Hom G'` over `Z` with `Φ' ∘ φ = ψ ∘ Φ` at every
index, the image under `Φ'` of the image of a generator under `φ` is the image under `ψ` of its
image under `Φ`. -/
theorem pushforward_map {F' : Family.{u, v''} Y} {G' : Family.{u, v'''} Z} (Φ : F.HomOver f G)
    (Φ' : F'.HomOver f G') (φ : F.Hom F') (ψ : G.Hom G')
    (h : ∀ (i : Y.ι) (x : F.obj i), Φ'.app i (φ.app i x) = ψ.app (f.map i) (Φ.app i x))
    {n : ℕ} (g : F.Generator n) : (g.map φ).pushforward Φ' = (g.pushforward Φ).map ψ :=
  Generator.ext rfl (h g.idx g.val)

/-- The face of the image of a generator `g` under a morphism `φ` over `f`, at the image `t'` of a
stratum `t` of the cell of `g.idx`, is the image under `φ` of the face of `g` at `t`. -/
theorem faceAt_pushforward {m n : ℕ} (φ : F.HomOver f G) (g : F.Generator m)
    (t : (Y.cell g.idx).Idx) (ht : (Y.cell g.idx).dim t = n)
    {t' : (Z.cell (f.map g.idx)).Idx} (htt' : (f.iso g.idx).idxIso t = t')
    (ht' : (Z.cell (f.map g.idx)).dim t' = n) :
    (g.pushforward φ).faceAt t' ht' = (g.faceAt t ht).pushforward φ := by
  subst htt'
  refine Generator.ext (f.map_faceIdx g.idx t).symm ?_
  -- Both elements are the image under `φ` of the restriction of the element of `g` at `t`.
  exact cast_eq_iff_heq.mpr (φ.app_res_heq g.idx t g.val).symm

/-- The face of the image of a generator `g` under a morphism `φ` over `f`, at the image `s'` of a
stratum `s` of codimension one of the cell of `g.idx`, is the image under `φ` of the face of `g`
at `s`. -/
theorem face_pushforward {n : ℕ} (φ : F.HomOver f G) (g : F.Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    {s' : (Z.cell (f.map g.idx)).Idx} (hss' : (f.iso g.idx).idxIso s = s')
    (hs' : (Z.cell (f.map g.idx)).dim ⊤ = (Z.cell (f.map g.idx)).dim s' + 1) :
    (g.pushforward φ).face s' hs' = (g.face s hs).pushforward φ :=
  faceAt_pushforward φ g s _ hss' _

/-- The face of the image of a generator `g` under a morphism `φ` over `f`, at the image
`(f.iso g.idx).idxIso t` of a stratum `t` of the cell of `g.idx`, is the image under `φ` of the
face of `g` at `t`. -/
@[simp]
theorem faceAt_pushforward_idxIso {m n : ℕ} (φ : F.HomOver f G) (g : F.Generator m)
    (t : (Y.cell g.idx).Idx) (ht' : (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso t) = n) :
    (g.pushforward φ).faceAt ((f.iso g.idx).idxIso t) ht' =
      (g.faceAt t (by rwa [PLCell.Iso.dim_idxIso] at ht')).pushforward φ :=
  faceAt_pushforward φ g t _ rfl ht'

/-- The face of the image of a generator `g` under a morphism `φ` over `f`, at the image
`(f.iso g.idx).idxIso s` of a stratum `s` of codimension one of the cell of `g.idx`, is the image
under `φ` of the face of `g` at `s`. -/
@[simp]
theorem face_pushforward_idxIso {n : ℕ} (φ : F.HomOver f G) (g : F.Generator (n + 1))
    (s : (Y.cell g.idx).Idx)
    (hs' : (Z.cell (f.map g.idx)).dim ⊤ =
      (Z.cell (f.map g.idx)).dim ((f.iso g.idx).idxIso s) + 1) :
    (g.pushforward φ).face ((f.iso g.idx).idxIso s) hs' =
      (g.face s (by
        rwa [← (f.iso g.idx).idxIso.map_top, PLCell.Iso.dim_idxIso, PLCell.Iso.dim_idxIso]
          at hs')).pushforward φ :=
  face_pushforward φ g s _ rfl hs'

end Generator

/-- The summand of the face of the image of a generator `g` under a morphism `φ` over `f`, at the
image `s'` of a stratum `s` of codimension one, with its coefficient, is the summand of the image
under `φ` of the face of `g` at `s`, with the coefficient of that face transported along the
isomorphism of cells of `f` at the face index. -/
theorem intChainsLof_face_pushforward (φ : F.HomOver f G) {n : ℕ} (g : F.Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    {s' : (Z.cell (f.map g.idx)).Idx} (hss' : (f.iso g.idx).idxIso s = s')
    (hs' : (Z.cell (f.map g.idx)).dim ⊤ = (Z.cell (f.map g.idx)).dim s' + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    G.intChainsLof ((g.pushforward φ).face s' hs')
        (Z.faceCoeff (f.map g.idx) s' hs'
          (PLCell.Iso.orientationEquiv (f.iso g.idx) (PLCell.Iso.idxIso _).map_top z)) =
      G.intChainsLof ((g.face s hs).pushforward φ)
        (PLCell.Iso.orientationEquiv (f.iso (Y.faceIdx g.idx s)) (PLCell.Iso.idxIso _).map_top
          (Y.faceCoeff g.idx s hs z)) := by
  subst hss'
  rw [← Hom.orientationEquiv_faceCoeff f g.idx s hs hs' z]
  exact (G.intChainsLof_eq_of_eq (Generator.face_pushforward φ g s hs rfl hs').symm _).symm

end Family

end MFSet

end SymplecticGeometry

end
