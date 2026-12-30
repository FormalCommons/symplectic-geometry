/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Map
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Chains of an MF-set: functoriality in the space

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic`, where the
chains `SymplecticGeometry.MFSet.chains` of an MF-set `Y` on a topological space `X` are defined as
the chains of the family of continuous maps `SymplecticGeometry.MFSet.cellMapFamily`.

The chains are functorial in continuous maps of the space [Pardon2016, §8.7.1]. Composition with
a continuous map `f : X → X'` commutes with the restrictions to the faces, so it is a morphism of
families `SymplecticGeometry.MFSet.cellMapFamilyMap` from the family of continuous maps to `X`
to that of continuous maps to `X'`. It sends a generator `(i, σ)` to `(i, f ∘ σ)`
(`SymplecticGeometry.MFSet.CellMapFamily.postcomp`), with the same summand. The maps of chains
induced by `f` are the maps of chains of this morphism of families,
`SymplecticGeometry.MFSet.Family.intChainsMap`,
`SymplecticGeometry.MFSet.Family.intChainComplexMap` and
`SymplecticGeometry.MFSet.Family.chainsMap`: their commutation with the differential and their
identity and composition laws are those of the family maps, together with those of
`SymplecticGeometry.MFSet.cellMapFamilyMap`. This follows the equivariant chains of a circle
MF-set and `SymplecticGeometry.CircleMFSet.equivariantFamilyMap`. Over `R` this gives the
functor `SymplecticGeometry.MFSet.chainsFunctor` from `TopCat` to complexes of `R`-modules.

## Main definitions

* `SymplecticGeometry.MFSet.cellMapFamilyMap`: the morphism of families of continuous maps
  induced by a continuous map of spaces.
* `SymplecticGeometry.MFSet.CellMapFamily.postcomp`: the image of a generator under a continuous
map.
* `SymplecticGeometry.MFSet.intChainsMap`, `SymplecticGeometry.MFSet.intChainComplexMap`,
  `SymplecticGeometry.MFSet.chainsMap`: the maps of chains over `ℤ` and over `R` induced by a
  continuous map.
* `SymplecticGeometry.MFSet.chainsFunctor`: the chains over `R` as a functor of the space.

## Main results

* `SymplecticGeometry.MFSet.cellMapFamilyMap_id`,
  `SymplecticGeometry.MFSet.cellMapFamilyMap_comp_cellMapFamilyMap`: the identity and
  composition laws of the induced morphisms of families.
* `SymplecticGeometry.MFSet.intDifferential_comp_intChainsMap`: the maps of chains induced by a
  continuous map commute with the differential.
* `SymplecticGeometry.MFSet.chainsMap_f_chainsLof`, `SymplecticGeometry.MFSet.chainsMap_id`,
  `SymplecticGeometry.MFSet.chainsMap_comp`: the map of chains over `R` sends the summand of a
  generator to that of its image, and is functorial; on elements, see
  `SymplecticGeometry.MFSet.baseChange_intChainsMap_chainsLof`.
* `SymplecticGeometry.MFSet.chainsMap_comp_chainsMap_eq_id`: the maps of chains over `R` induced
  by a continuous map and by a left inverse of it compose to the identity. Its cases for a
  homeomorphism, `SymplecticGeometry.MFSet.chainsMap_homeomorph_hom_inv_id` and
  `SymplecticGeometry.MFSet.chainsMap_homeomorph_inv_hom_id`, and for an isomorphism in `TopCat`,
  `SymplecticGeometry.MFSet.chainsMap_hom_inv_id` and
  `SymplecticGeometry.MFSet.chainsMap_inv_hom_id`, are simp lemmas, so that `simp`
  proves this of `chainsFunctor` as well as its functoriality.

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

/-! ### The morphism of families induced by a continuous map -/

section FamilyMap

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

variable (Y) in
/-- The **morphism of families of continuous maps** induced by a continuous map `f : X → X'`: over
each index, the composite with `f`. It commutes with the restrictions to the faces, which only
precompose a map. -/
@[expose]
def cellMapFamilyMap (f : C(X, X')) : (Y.cellMapFamily X).Hom (Y.cellMapFamily X') where
  app _ σ := f.comp σ
  app_res _ _ _ := rfl

/-- The morphism of families induced by `f` is, over an index, the composite with `f`. -/
@[simp]
theorem cellMapFamilyMap_app (f : C(X, X')) (i : Y.ι) (σ : (Y.cellMapFamily X).obj i) :
    (Y.cellMapFamilyMap f).app i σ = f.comp σ :=
  (rfl)

variable (Y X) in
/-- The morphism of families induced by the identity of `X` is the identity. -/
@[simp]
theorem cellMapFamilyMap_id :
    Y.cellMapFamilyMap (ContinuousMap.id X) = Family.Hom.id (Y.cellMapFamily X) :=
  Family.Hom.ext fun i σ => by
    rw [cellMapFamilyMap_app, Family.Hom.id_app, ContinuousMap.id_comp]

variable (Y) in
/-- The composite of the morphisms of families induced by `f` and by `f'` is the morphism induced
by `f'.comp f`. -/
@[simp]
theorem cellMapFamilyMap_comp_cellMapFamilyMap (f : C(X, X')) (f' : C(X', X'')) :
    (Y.cellMapFamilyMap f).comp (Y.cellMapFamilyMap f') = Y.cellMapFamilyMap (f'.comp f) :=
  Family.Hom.ext fun i σ => by
    rw [Family.Hom.comp_app, cellMapFamilyMap_app, cellMapFamilyMap_app, cellMapFamilyMap_app,
      ContinuousMap.comp_assoc]

end FamilyMap

/-! ### Images of generators under continuous maps -/

namespace CellMapFamily

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

/-- The **image of a generator** under a continuous map `f : X → X'`: the generator of the same
degree with the same index, whose map is that of the generator followed by `f`. It is the image
of the generator under the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyMap`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of its index, is seen as the summand of the generator wherever that summand is the type of an
argument, while `simp` does not unfold it. -/
@[expose, implicit_reducible]
def postcomp {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    (Y.cellMapFamily X').Generator n :=
  g.map (Y.cellMapFamilyMap f)

/-- `SymplecticGeometry.MFSet.CellMapFamily.postcomp` unfolded: the image of a generator under the
morphism of families induced by `f`. -/
theorem postcomp_def {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    postcomp f g = g.map (Y.cellMapFamilyMap f) :=
  (rfl)

/-- The image of a generator under the morphism of families induced by `f` is
`SymplecticGeometry.MFSet.CellMapFamily.postcomp f`, the form that `simp` keeps. -/
@[simp]
theorem _root_.SymplecticGeometry.MFSet.Family.Generator.map_cellMapFamilyMap {n : ℕ}
    (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    g.map (Y.cellMapFamilyMap f) = postcomp f g :=
  (rfl)

/-! The next two lemmas are proved by `rfl`, so that `dsimp` can use them where the summand of a
generator, whose type depends on its index, is the type of an argument. -/

/-- The image of a generator under a continuous map has the index of the generator. -/
@[simp]
theorem postcomp_idx {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    (postcomp f g).idx = g.idx :=
  rfl

/-- The map of the image of a generator under `f` is the map of the generator followed by `f`. -/
@[simp]
theorem postcomp_val {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    (postcomp f g).val = f.comp g.val :=
  rfl

/-- The image of a generator under the identity is the generator. -/
@[simp]
theorem postcomp_id {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    postcomp (ContinuousMap.id X) g = g := by
  rw [postcomp_def, cellMapFamilyMap_id, Family.Generator.map_id]

/-- The image under `f` of the generator whose map is the identity of the cell of its index is
the generator with the same index whose map is `f`. -/
@[simp]
theorem postcomp_mk_id {n : ℕ} {i : Y.ι} (hi : (Y.cell i).dim ⊤ = n) (f : C(Y.cell i, X')) :
    postcomp f (⟨i, hi, ContinuousMap.id _⟩ : (Y.cellMapFamily (Y.cell i)).Generator n) =
      ⟨i, hi, f⟩ :=
  (rfl)

/-- The image under `f'` of the image under `f` of a generator is its image under `f'.comp f`. -/
@[simp]
theorem postcomp_postcomp {n : ℕ} (f : C(X, X')) (f' : C(X', X''))
    (g : (Y.cellMapFamily X).Generator n) :
    postcomp f' (postcomp f g) = postcomp (f'.comp f) g := by
  rw [postcomp_def, postcomp_def, postcomp_def, Family.Generator.map_map,
    cellMapFamilyMap_comp_cellMapFamilyMap]

/-- The face at a stratum of the image of a generator under a continuous map is the image of its
face at that stratum. -/
@[simp]
theorem faceAt_postcomp {m n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator m)
    (t : (Y.cell g.idx).Idx) (ht : (Y.cell g.idx).dim t = n) :
    (postcomp f g).faceAt t ht = postcomp f (g.faceAt t ht) :=
  Family.Generator.faceAt_map _ g t ht

/-- The face at a stratum of codimension one of the image of a generator under a continuous map
is the image of its face at that stratum. -/
@[simp]
theorem face_postcomp {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (postcomp f g).face s hs = postcomp f (g.face s hs) :=
  Family.Generator.face_map _ g s hs

end CellMapFamily

/-! ### Functoriality in the space -/

section Functoriality

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

/-- The map of chains over `ℤ` of degree `n` induced by a continuous map `f : X → X'`: the map of
chains of the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyMap`. It sends the
summand of a generator identically to the summand of its image under `f`. -/
def intChainsMap (f : C(X, X')) (n : ℕ) : (Y.cellMapFamily X).intChains n →ₗ[ℤ]
    (Y.cellMapFamily X').intChains n :=
  Family.intChainsMap (Y.cellMapFamilyMap f) n

/-- `SymplecticGeometry.MFSet.intChainsMap` unfolded. -/
theorem intChainsMap_def (f : C(X, X')) (n : ℕ) :
    Y.intChainsMap f n = Family.intChainsMap (Y.cellMapFamilyMap f) n :=
  (rfl)

/-- The map of chains of the morphism of families induced by `f` is
`SymplecticGeometry.MFSet.intChainsMap f`, the form that `simp` keeps. -/
@[simp]
theorem Family.intChainsMap_cellMapFamilyMap (f : C(X, X')) (n : ℕ) :
    Family.intChainsMap (Y.cellMapFamilyMap f) n = Y.intChainsMap f n :=
  (rfl)

/-- The map of chains induced by a continuous map `f` sends the summand of a generator
identically to the summand of its image under `f`. -/
@[simp]
theorem intChainsMap_intChainsLof (f : C(X, X')) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsMap f n (Family.intChainsLof g z) =
      Family.intChainsLof (CellMapFamily.postcomp f g) z := by
  rw [intChainsMap_def, Family.intChainsMap_intChainsLof]
  exact Family.intChainsLof_congr (CellMapFamily.postcomp_def f g).symm HEq.rfl

/-- The map of chains induced by the identity is the identity. -/
@[simp]
theorem intChainsMap_id (n : ℕ) :
    Y.intChainsMap (ContinuousMap.id X) n = LinearMap.id := by
  rw [intChainsMap_def, cellMapFamilyMap_id, Family.intChainsMap_id]

/-- The map of chains induced by a composite is the composite of the maps of chains. -/
@[simp]
theorem intChainsMap_comp (f : C(X, X')) (f' : C(X', X'')) (n : ℕ) :
    Y.intChainsMap (f'.comp f) n = Y.intChainsMap f' n ∘ₗ Y.intChainsMap f n := by
  rw [intChainsMap_def, intChainsMap_def, intChainsMap_def,
    ← cellMapFamilyMap_comp_cellMapFamilyMap, Family.intChainsMap_comp]

/-- The maps of chains induced by a continuous map commute with the differential, since taking
the faces of a generator commutes with its image under the map. -/
theorem intDifferential_comp_intChainsMap (f : C(X, X')) (n : ℕ) :
    (Y.cellMapFamily X').intDifferential n ∘ₗ Y.intChainsMap f (n + 1) =
      Y.intChainsMap f n ∘ₗ (Y.cellMapFamily X).intDifferential n := by
  rw [intChainsMap_def, intChainsMap_def]
  exact Family.intDifferential_comp_intChainsMap _ n

section Complex

-- From here on the maps are morphisms in one category of modules, so the spaces share a universe.
variable {X' X'' : Type v} [TopologicalSpace X'] [TopologicalSpace X'']

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by a continuous map `f : X → X'`: the map of
complexes of the morphism of families `SymplecticGeometry.MFSet.cellMapFamilyMap`. -/
def intChainComplexMap (f : C(X, X')) : (Y.cellMapFamily X).intChainComplex ⟶
    (Y.cellMapFamily X').intChainComplex :=
  Family.intChainComplexMap (Y.cellMapFamilyMap f)

variable (Y) in
/-- `SymplecticGeometry.MFSet.intChainComplexMap` unfolded. -/
theorem intChainComplexMap_def (f : C(X, X')) :
    Y.intChainComplexMap f = Family.intChainComplexMap (Y.cellMapFamilyMap f) :=
  (rfl)

variable (Y) in
/-- The map of complexes of chains over `ℤ` of the morphism of families induced by `f` is
`SymplecticGeometry.MFSet.intChainComplexMap Y f`, the form that `simp` keeps. -/
@[simp]
theorem Family.intChainComplexMap_cellMapFamilyMap (f : C(X, X')) :
    Family.intChainComplexMap (Y.cellMapFamilyMap f) = Y.intChainComplexMap f :=
  (rfl)

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by `f` is the map of complexes given in each
degree by `SymplecticGeometry.MFSet.intChainsMap`. -/
theorem intChainComplexMap_eq_intChainComplexHom (f : C(X, X')) :
    Y.intChainComplexMap f =
      Family.intChainComplexHom (Y.intChainsMap f) (intDifferential_comp_intChainsMap f) := by
  rw [intChainComplexMap_def, Family.intChainComplexMap_def]
  -- `Y.intChainsMap f` is `Family.intChainsMap (Y.cellMapFamilyMap f)` (`intChainsMap_def`).
  congr 1

/-- The map of complexes of chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.MFSet.intChainsMap`. -/
@[simp]
theorem intChainComplexMap_f (f : C(X, X')) (n : ℕ) :
    (Y.intChainComplexMap f).f n = ModuleCat.ofHom (Y.intChainsMap f n) := by
  rw [intChainComplexMap_def, Family.intChainComplexMap_f, intChainsMap_def]

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by the identity is the identity. -/
@[simp]
theorem intChainComplexMap_id : Y.intChainComplexMap (ContinuousMap.id X) = 𝟙 _ := by
  rw [intChainComplexMap_def, cellMapFamilyMap_id, Family.intChainComplexMap_homId]

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by a composite is the composite of the maps of
complexes. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
theorem intChainComplexMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    Y.intChainComplexMap (f'.comp f) = Y.intChainComplexMap f ≫ Y.intChainComplexMap f' := by
  rw [intChainComplexMap_def, intChainComplexMap_def, intChainComplexMap_def,
    ← cellMapFamilyMap_comp_cellMapFamilyMap, Family.intChainComplexMap_homComp]

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f : X → X'`: the map of chains of the
morphism of families `SymplecticGeometry.MFSet.cellMapFamilyMap`, which is the base change to `R`
of `SymplecticGeometry.MFSet.intChainComplexMap`
(`SymplecticGeometry.MFSet.chainsMap_eq_map`). -/
@[expose]
def chainsMap (f : C(X, X')) : Y.chains X R ⟶ Y.chains X' R :=
  Family.chainsMap R (Y.cellMapFamilyMap f)

variable (R) in
/-- `SymplecticGeometry.MFSet.chainsMap` unfolded. -/
theorem chainsMap_def (f : C(X, X')) :
    chainsMap (Y := Y) R f = Family.chainsMap R (Y.cellMapFamilyMap f) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` of the morphism of families induced by `f` is
`SymplecticGeometry.MFSet.chainsMap R f`, the form that `simp` keeps. -/
@[simp]
theorem Family.chainsMap_cellMapFamilyMap (f : C(X, X')) :
    Family.chainsMap R (Y.cellMapFamilyMap f) = MFSet.chainsMap (Y := Y) R f :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` is the base change to `R` of
`SymplecticGeometry.MFSet.intChainComplexMap`, its image under `ModuleCat.baseChange`. -/
theorem chainsMap_eq_map (f : C(X, X')) :
    chainsMap (Y := Y) R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (Y.intChainComplexMap f) := by
  rw [chainsMap_def, Family.chainsMap_eq_map, intChainComplexMap_def]

variable (R) in
/-- The map of chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.intChainsMap`. -/
@[simp]
theorem chainsMap_f (f : C(X, X')) (n : ℕ) :
    (chainsMap (Y := Y) R f).f n = ModuleCat.ofHom ((Y.intChainsMap f n).baseChange R) := by
  rw [chainsMap_def, Family.chainsMap_f, intChainsMap_def]

/-- The map of chains over `R` induced by a continuous map `f` on an element `x` is the base
change of the map of chains over `ℤ` at `x`. -/
theorem chainsMap_f_apply (f : C(X, X')) (n : ℕ) (x : R ⊗[ℤ] (Y.cellMapFamily X).intChains n) :
    ((chainsMap R f).f n).hom x = (Y.intChainsMap f n).baseChange R x := by
  rw [chainsMap_def, Family.chainsMap_f_apply, intChainsMap_def]

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` sends the summand of a generator
`g` identically to the summand of its image under `f`. -/
theorem chainsMap_f_chainsLof (f : C(X, X')) {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    ((chainsMap R f).f n).hom ∘ₗ Family.chainsLof R g =
      Family.chainsLof R (CellMapFamily.postcomp f g) := by
  rw [chainsMap_def]
  -- `CellMapFamily.postcomp f g` is `g.map (Y.cellMapFamilyMap f)` (`postcomp_def`); the type of
  -- the summand depends on the generator, so the equation cannot be rewritten with.
  exact Family.chainsMap_f_chainsLof R _ g

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` sends an element of the summand of
a generator `g` to the same element of the summand of its image under `f`. -/
theorem chainsMap_f_chainsLof_apply (f : C(X, X')) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    ((chainsMap R f).f n).hom (Family.chainsLof R g x) =
      Family.chainsLof R (CellMapFamily.postcomp f g) x := by
  rw [← LinearMap.comp_apply, chainsMap_f_chainsLof]

variable (R) in
/-- The base change of the map of chains over `ℤ` induced by a continuous map `f`, which is the
map of chains over `R` (`SymplecticGeometry.MFSet.chainsMap_f`), sends an element of the summand
of a generator `g` to the same element of the summand of its image under `f`. -/
@[simp]
theorem baseChange_intChainsMap_chainsLof (f : C(X, X')) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    (Y.intChainsMap f n).baseChange R (Family.chainsLof R g x) =
      Family.chainsLof R (CellMapFamily.postcomp f g) x := by
  rw [intChainsMap_def]
  -- `CellMapFamily.postcomp f g` is `g.map (Y.cellMapFamilyMap f)` (`postcomp_def`); the type of
  -- `x` depends on the generator, so the equation cannot be rewritten with.
  exact Family.baseChange_intChainsMap_chainsLof R _ g x

variable (R) in
/-- The map of chains over `R` induced by the identity is the identity. -/
@[simp]
theorem chainsMap_id : chainsMap (Y := Y) R (ContinuousMap.id X) = 𝟙 _ := by
  rw [chainsMap_def, cellMapFamilyMap_id, Family.chainsMap_homId]

variable (R) in
/-- The map of chains over `R` induced by a composite is the composite of the maps of chains. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
theorem chainsMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    chainsMap (Y := Y) R (f'.comp f) = chainsMap R f ≫ chainsMap R f' := by
  rw [chainsMap_def, chainsMap_def, chainsMap_def, ← cellMapFamilyMap_comp_cellMapFamilyMap,
    Family.chainsMap_homComp]

variable (R) in
/-- If `g ∘ f` is the identity of `X`, then the map of chains over `R` induced by `f` followed by
the one induced by `g` is the identity. -/
@[reassoc]
theorem chainsMap_comp_chainsMap_eq_id {f : C(X, X')} {g : C(X', X)}
    (hfg : g.comp f = ContinuousMap.id X) :
    chainsMap (Y := Y) R f ≫ chainsMap R g = 𝟙 _ := by
  rw [← chainsMap_comp, hfg, chainsMap_id]

variable (R) in
/-- For a homeomorphism `h : X ≃ₜ X'`, the map of chains over `R` induced by `h` followed by the
one induced by its inverse is the identity. -/
@[reassoc (attr := simp)]
theorem chainsMap_homeomorph_hom_inv_id (h : X ≃ₜ X') :
    chainsMap (Y := Y) R h.toContinuousMap ≫ chainsMap R h.symm.toContinuousMap = 𝟙 _ :=
  chainsMap_comp_chainsMap_eq_id R h.symm_comp_toContinuousMap

variable (R) in
/-- For a homeomorphism `h : X ≃ₜ X'`, the map of chains over `R` induced by the inverse of `h`
followed by the one induced by `h` is the identity. -/
@[reassoc (attr := simp)]
theorem chainsMap_homeomorph_inv_hom_id (h : X ≃ₜ X') :
    chainsMap (Y := Y) R h.symm.toContinuousMap ≫ chainsMap R h.toContinuousMap = 𝟙 _ :=
  chainsMap_comp_chainsMap_eq_id R h.toContinuousMap_comp_symm

variable (R) in
/-- For an isomorphism `e : X₁ ≅ X₂` of topological spaces, the map of chains over `R` induced by
`e` followed by the one induced by its inverse is the identity. -/
@[reassoc (attr := simp)]
theorem chainsMap_hom_inv_id {X₁ X₂ : TopCat.{v}} (e : X₁ ≅ X₂) :
    chainsMap (Y := Y) R e.hom.hom ≫ chainsMap R e.inv.hom = 𝟙 _ :=
  chainsMap_comp_chainsMap_eq_id R (by rw [← TopCat.hom_comp, e.hom_inv_id, TopCat.hom_id])

variable (R) in
/-- For an isomorphism `e : X₁ ≅ X₂` of topological spaces, the map of chains over `R` induced by
the inverse of `e` followed by the one induced by `e` is the identity. -/
@[reassoc (attr := simp)]
theorem chainsMap_inv_hom_id {X₁ X₂ : TopCat.{v}} (e : X₁ ≅ X₂) :
    chainsMap (Y := Y) R e.inv.hom ≫ chainsMap R e.hom.hom = 𝟙 _ :=
  chainsMap_hom_inv_id R e.symm

variable (Y R) in
/-- The **chains over `R` of an MF-set `Y`, as a functor of the space**: it sends a space `X` to
the chains `Y.chains X R`, and a continuous map `f` to `SymplecticGeometry.MFSet.chainsMap R f`,
which sends the summand of each generator identically to the summand of its image under `f`.

It is reducible so that `(chainsFunctor Y R).obj X` is seen as `Y.chains X R` in the implicit
arguments left by `chainsFunctor_map`, where the lemmas about `SymplecticGeometry.MFSet.chainsMap`,
such as `SymplecticGeometry.MFSet.chainsMap_f`, then apply. -/
@[expose, reducible, simps]
def chainsFunctor : TopCat.{v} ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj X := Y.chains X R
  map f := chainsMap R f.hom
  map_id _ := chainsMap_id R
  map_comp f f' := chainsMap_comp R f.hom f'.hom

end Chains

end Complex

end Functoriality

end MFSet

end SymplecticGeometry
