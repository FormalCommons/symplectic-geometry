/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic

/-!
# Morphisms of families over an MF-set and their maps of chains

A **morphism of families** `φ : F.Hom G` over one MF-set (`SymplecticGeometry.MFSet.Family.Hom`)
is a map `F.obj i → G.obj i` at each index that commutes with the restrictions. The types of `F` and
`G` may live in different universes, as those of the families of continuous maps from the cells to
two spaces in different universes do; the identity and the composite of morphisms of families are
`SymplecticGeometry.MFSet.Family.Hom.id` and `SymplecticGeometry.MFSet.Family.Hom.comp`. The
families over an MF-set whose types live in one universe form a category, with these as identities
and composites. A morphism of families sends a generator `(i, x)` to
`(i, φ.app i x)`, with the same summand, and since it commutes with the restrictions, it sends the
faces of a generator to the faces of its image. So it induces maps of chains over `ℤ` and over a
commutative ring that commute with the differentials, functorially in `φ`. These definitions and
proofs follow those of the functoriality of the chains of an MF-set in continuous maps of the
space, in `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`
(`SymplecticGeometry.MFSet.CellMapFamily.postcomp`, `SymplecticGeometry.MFSet.intChainsMap`,
`SymplecticGeometry.MFSet.intDifferential_comp_intChainsMap`,
`SymplecticGeometry.MFSet.intChainComplexMap`, `SymplecticGeometry.MFSet.chainsMap`,
`SymplecticGeometry.MFSet.chainsFunctor` and their lemmas), with the morphism of families in place
of the continuous map; `SymplecticGeometry.MFSet.CellMapFamily.postcomp` becomes
`SymplecticGeometry.MFSet.Family.Generator.map`, and the other names are kept.

## Main definitions

* `SymplecticGeometry.MFSet.Family.Hom`: a morphism of families over an MF-set, with
  `SymplecticGeometry.MFSet.Family.Hom.id` and `SymplecticGeometry.MFSet.Family.Hom.comp`, and the
  category of families over an MF-set whose types live in one universe.
* `SymplecticGeometry.MFSet.Family.Generator.map`: the image of a generator under a morphism of
  families.
* `SymplecticGeometry.MFSet.Family.intChainsMap`,
  `SymplecticGeometry.MFSet.Family.intChainComplexMap`,
  `SymplecticGeometry.MFSet.Family.chainsMap`: the maps of chains over `ℤ` and over `R` induced by a
  morphism of families.
* `SymplecticGeometry.MFSet.Family.chainsFunctor`: the chains over `R` as a functor of the family.

## Main results

* `SymplecticGeometry.MFSet.Family.Generator.faceAt_map`: the faces of the image of a generator
  under a morphism of families are the images of its faces.
* `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsMap`: the maps of chains induced
  by a morphism of families commute with the differential.
* `SymplecticGeometry.MFSet.Family.chainsMap_id`, `SymplecticGeometry.MFSet.Family.chainsMap_comp`:
  the maps of chains over `R` are functorial in the morphism of families.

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

variable {Y : MFSet.{u}} {F : Family.{u, v} Y}

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

/-! ### Morphisms of families -/

/-- A **morphism of families** `F.Hom G` over an MF-set `Y`: a map `app i : F.obj i → G.obj i`
for each index `i` of `Y`, commuting with the restriction maps to the faces. The types of `F` and
`G` may live in different universes. -/
structure Hom (F : Family.{u, v} Y) (G : Family.{u, v'} Y) where
  /-- The map over an index. -/
  app : ∀ i : Y.ι, F.obj i → G.obj i
  /-- The maps commute with the restrictions to the faces. -/
  app_res : ∀ (i : Y.ι) (t : (Y.cell i).Idx) (x : F.obj i),
    app (Y.faceIdx i t) (F.res i t x) = G.res i t (app i x)

section Morphisms

variable {G : Family.{u, v'} Y} {H : Family.{u, v''} Y}

namespace Hom

/-- Two morphisms of families are equal when their maps agree at every element. -/
@[ext]
theorem ext {φ ψ : F.Hom G} (h : ∀ (i : Y.ι) (x : F.obj i), φ.app i x = ψ.app i x) :
    φ = ψ := by
  obtain ⟨φ, _⟩ := φ
  obtain ⟨ψ, _⟩ := ψ
  obtain rfl : φ = ψ := funext fun i => funext (h i)
  rfl

variable (F) in
/-- The **identity morphism** of a family: the identity at every index. -/
def id : F.Hom F :=
  ⟨fun _ => _root_.id, fun _ _ _ => rfl⟩

variable (F) in
/-- The identity morphism of a family is the identity at every index. -/
@[simp]
theorem id_app (i : Y.ι) (x : F.obj i) : (Hom.id F).app i x = x :=
  (rfl)

/-- The **composite** of two morphisms of families `φ : F.Hom G` and `ψ : G.Hom H`: at every
index, the composite of their maps. The three families may have types in three universes. -/
def comp (φ : F.Hom G) (ψ : G.Hom H) : F.Hom H :=
  ⟨fun i => ψ.app i ∘ φ.app i, fun i t x => by
    rw [Function.comp_apply, Function.comp_apply, φ.app_res, ψ.app_res]⟩

/-- The composite of two morphisms of families is, at every index, the composite of their
maps. -/
@[simp]
theorem comp_app (φ : F.Hom G) (ψ : G.Hom H) (i : Y.ι) (x : F.obj i) :
    (φ.comp ψ).app i x = ψ.app i (φ.app i x) :=
  (rfl)

/-- Composing a morphism of families with the identity morphism of its source gives the
morphism. -/
@[simp]
theorem id_comp (φ : F.Hom G) : (Hom.id F).comp φ = φ :=
  Hom.ext fun i x => by rw [comp_app, id_app]

/-- Composing a morphism of families with the identity morphism of its target gives the
morphism. -/
@[simp]
theorem comp_id (φ : F.Hom G) : φ.comp (Hom.id G) = φ :=
  Hom.ext fun i x => by rw [comp_app, id_app]

/-- The composite of morphisms of families is associative. The four families may have types in
four universes. -/
@[simp]
theorem comp_assoc {K : Family.{u, v'''} Y} (φ : F.Hom G) (ψ : G.Hom H) (χ : H.Hom K) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  Hom.ext fun i x => by rw [comp_app, comp_app, comp_app, comp_app]

/-- A morphism of families commutes with the casts of the elements of the families along an
equality of indices. -/
theorem app_cast (φ : F.Hom G) {i j : Y.ι} (h : i = j) (x : F.obj i) :
    φ.app j (cast (congrArg F.obj h) x) = cast (congrArg G.obj h) (φ.app i x) := by
  subst h
  rfl

end Hom

end Morphisms

/-- The families over an MF-set whose types live in one universe form a category, whose morphisms
are the morphisms of families `SymplecticGeometry.MFSet.Family.Hom`, with identities
`SymplecticGeometry.MFSet.Family.Hom.id` and composites `SymplecticGeometry.MFSet.Family.Hom.comp`.
-/
instance : Category (Family.{u, v} Y) where
  Hom F G := F.Hom G
  id F := Hom.id F
  comp φ ψ := φ.comp ψ
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

section Morphisms

variable {G H : Family.{u, v} Y}

/-- Two morphisms in the category of families are equal when their maps agree at every element:
`SymplecticGeometry.MFSet.Family.Hom.ext` for morphisms in the category. -/
@[ext]
theorem hom_ext {φ ψ : F ⟶ G} (h : ∀ (i : Y.ι) (x : F.obj i), φ.app i x = ψ.app i x) :
    φ = ψ :=
  Hom.ext h

/-- The identity morphism of the category of families is
`SymplecticGeometry.MFSet.Family.Hom.id`. -/
theorem id_eq_homId : 𝟙 F = Hom.id F :=
  (rfl)

/-- The composite in the category of families is `SymplecticGeometry.MFSet.Family.Hom.comp`. -/
theorem comp_eq_homComp (φ : F ⟶ G) (ψ : G ⟶ H) : φ ≫ ψ = Hom.comp φ ψ :=
  (rfl)

variable (F) in
/-- The identity morphism of a family is the identity at every index. -/
@[simp]
theorem id_app (i : Y.ι) (x : F.obj i) : (𝟙 F : F ⟶ F).app i x = x :=
  (rfl)

/-- The composite of two morphisms of families is, at every index, the composite of their
maps. -/
@[simp]
theorem comp_app (φ : F ⟶ G) (ψ : G ⟶ H) (i : Y.ι) (x : F.obj i) :
    (φ ≫ ψ).app i x = ψ.app i (φ.app i x) :=
  (rfl)

end Morphisms

section Morphisms

variable {G : Family.{u, v'} Y} {H : Family.{u, v''} Y}

namespace Generator

/-- The **image of a generator** of the chains of `F` under a morphism of families `φ : F.Hom G`:
the generator of the chains of `G` of the same degree with the same index, whose element is the
image of the element of the generator under `φ`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of its index, is seen as the summand of the generator wherever that summand is the type of an
argument. -/
@[expose, implicit_reducible]
def map {n : ℕ} (φ : F.Hom G) (g : F.Generator n) : G.Generator n where
  idx := g.idx
  dim_top := g.dim_top
  val := φ.app g.idx g.val

/-- The image of a generator under a morphism of families has the index of the generator. -/
@[simp]
theorem map_idx {n : ℕ} (φ : F.Hom G) (g : F.Generator n) : (g.map φ).idx = g.idx :=
  (rfl)

/-- The element of the image of a generator under `φ` is the image of its element under `φ`. -/
@[simp]
theorem map_val {n : ℕ} (φ : F.Hom G) (g : F.Generator n) : (g.map φ).val = φ.app g.idx g.val :=
  (rfl)

/-- The image of a generator under the identity morphism is the generator. -/
@[simp]
theorem map_id {n : ℕ} (g : F.Generator n) : g.map (Hom.id F) = g :=
  (rfl)

/-- The image under `ψ` of the image under `φ` of a generator is its image under `φ.comp ψ`. -/
@[simp]
theorem map_map {n : ℕ} (φ : F.Hom G) (ψ : G.Hom H) (g : F.Generator n) :
    (g.map φ).map ψ = g.map (φ.comp ψ) :=
  (rfl)

/-- The face at a stratum of the image of a generator under a morphism of families is the image
of its face at that stratum, since the morphism commutes with the restrictions. -/
@[simp]
theorem faceAt_map {m n : ℕ} (φ : F.Hom G) (g : F.Generator m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) : (g.map φ).faceAt t ht = (g.faceAt t ht).map φ :=
  Generator.ext rfl (φ.app_res g.idx t g.val).symm

/-- The face at a stratum of codimension one of the image of a generator under a morphism of
families is the image of its face at that stratum. -/
@[simp]
theorem face_map {n : ℕ} (φ : F.Hom G) (g : F.Generator (n + 1)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (g.map φ).face s hs = (g.face s hs).map φ :=
  faceAt_map φ g s _

end Generator

end Morphisms

section Morphisms

variable {G H : Family.{u, v} Y}

namespace Generator

/-- The image of a generator under the identity morphism of the category of families is the
generator: `SymplecticGeometry.MFSet.Family.Generator.map_id` for `𝟙 F`. -/
@[simp]
theorem map_categoryId {n : ℕ} (g : F.Generator n) : g.map (𝟙 F) = g := by
  rw [id_eq_homId, map_id]

/-- The image of a generator under a composite `φ ≫ ψ` in the category of families is its image
under `φ.comp ψ`, the form to which `SymplecticGeometry.MFSet.Family.Generator.map_map` rewrites
`(g.map φ).map ψ`. -/
@[simp]
theorem map_categoryComp {n : ℕ} (φ : F ⟶ G) (ψ : G ⟶ H) (g : F.Generator n) :
    g.map (φ ≫ ψ) = g.map (φ.comp ψ) := by
  rw [comp_eq_homComp]

end Generator

end Morphisms

section Morphisms

variable {G : Family.{u, v'} Y} {H : Family.{u, v''} Y}

/-- The map of chains over `ℤ` of degree `n` induced by a morphism of families `φ : F.Hom G`: it
sends the summand of a generator identically to the summand of its image under `φ`. -/
def intChainsMap (φ : F.Hom G) (n : ℕ) : F.intChains n →ₗ[ℤ] G.intChains n :=
  F.intChainsLift fun g => G.intChainsLof (g.map φ)

/-- The map of chains induced by a morphism of families `φ` sends the summand of a generator
identically to the summand of its image under `φ`. -/
@[simp]
theorem intChainsMap_intChainsLof (φ : F.Hom G) {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    intChainsMap φ n (F.intChainsLof g z) = G.intChainsLof (g.map φ) z := by
  rw [intChainsMap, intChainsLift_intChainsLof]

variable (F) in
/-- The map of chains induced by the identity morphism is the identity. -/
@[simp]
theorem intChainsMap_id (n : ℕ) : intChainsMap (Hom.id F) n = LinearMap.id :=
  intChains_hom_ext (M := F.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsMap_intChainsLof, LinearMap.id_comp]
    exact F.intChainsLof_congr (Generator.map_id g) HEq.rfl

/-- The map of chains induced by a composite of morphisms of families is the composite of the
maps of chains. -/
@[simp]
theorem intChainsMap_comp (φ : F.Hom G) (ψ : G.Hom H) (n : ℕ) :
    intChainsMap (φ.comp ψ) n = intChainsMap ψ n ∘ₗ intChainsMap φ n :=
  intChains_hom_ext (M := H.intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsMap_intChainsLof]
    exact H.intChainsLof_congr (Generator.map_map φ ψ g).symm HEq.rfl

/-- The maps of chains induced by a morphism of families commute with the differential, since
taking the faces of a generator commutes with its image under the morphism. -/
theorem intDifferential_comp_intChainsMap (φ : F.Hom G) (n : ℕ) :
    G.intDifferential n ∘ₗ intChainsMap φ (n + 1) = intChainsMap φ n ∘ₗ F.intDifferential n := by
  refine intChains_hom_ext (M := G.intChains n) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsMap_intChainsLof, intDifferential_intChainsLof, intDifferential_intChainsLof,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  -- The faces of the image of `g` are the images of the faces of `g` (`Generator.face_map`), with
  -- the same coefficients, since the image has the index of `g`.
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [intChainsMap_intChainsLof]
  exact G.intChainsLof_congr (Generator.face_map φ g s.val s.property) HEq.rfl

end Morphisms

section Morphisms

variable {G H : Family.{u, v} Y}

variable (F) in
/-- The map of chains induced by the identity morphism of the category of families is the
identity: `SymplecticGeometry.MFSet.Family.intChainsMap_id` for `𝟙 F`. -/
@[simp]
theorem intChainsMap_categoryId (n : ℕ) : intChainsMap (𝟙 F) n = LinearMap.id := by
  rw [id_eq_homId, intChainsMap_id]

/-- The map of chains induced by a composite in the category of families is the composite of the
maps of chains: `SymplecticGeometry.MFSet.Family.intChainsMap_comp` for `φ ≫ ψ`. -/
@[simp]
theorem intChainsMap_categoryComp (φ : F ⟶ G) (ψ : G ⟶ H) (n : ℕ) :
    intChainsMap (φ ≫ ψ) n = intChainsMap ψ n ∘ₗ intChainsMap φ n := by
  rw [comp_eq_homComp, intChainsMap_comp]

/-- The map of complexes of chains over `ℤ` induced by a morphism of families `φ : F ⟶ G`, given
in degree `n` by `SymplecticGeometry.MFSet.Family.intChainsMap`. -/
def intChainComplexMap (φ : F ⟶ G) : F.intChainComplex ⟶ G.intChainComplex :=
  intChainComplexHom (intChainsMap φ) (intDifferential_comp_intChainsMap φ)

/-- `SymplecticGeometry.MFSet.Family.intChainComplexMap` unfolded. -/
theorem intChainComplexMap_def (φ : F ⟶ G) :
    intChainComplexMap φ =
      intChainComplexHom (intChainsMap φ) (intDifferential_comp_intChainsMap φ) :=
  (rfl)

/-- The map of complexes of chains over `ℤ` induced by `φ` is, in degree `n`,
`SymplecticGeometry.MFSet.Family.intChainsMap`. -/
@[simp]
theorem intChainComplexMap_f (φ : F ⟶ G) (n : ℕ) :
    (intChainComplexMap φ).f n = ModuleCat.ofHom (intChainsMap φ n) :=
  intChainComplexHom_f _ _ n

variable (F) in
/-- The map of complexes of chains over `ℤ` induced by the identity morphism is the identity. -/
@[simp]
theorem intChainComplexMap_id : intChainComplexMap (𝟙 F) = 𝟙 F.intChainComplex := by
  rw [intChainComplexMap_def, ← intChainComplexHom_id]
  congr 1
  exact funext (intChainsMap_categoryId F)

/-- The map of complexes of chains over `ℤ` induced by a composite of morphisms of families is the
composite of the maps of complexes. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
theorem intChainComplexMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    intChainComplexMap (φ ≫ ψ) = intChainComplexMap φ ≫ intChainComplexMap ψ := by
  rw [intChainComplexMap_def, intChainComplexMap_def, intChainComplexMap_def,
    intChainComplexHom_comp]
  congr 1
  exact funext (intChainsMap_categoryComp φ ψ)

variable (F) in
/-- The map of complexes of chains over `ℤ` induced by the identity morphism
`SymplecticGeometry.MFSet.Family.Hom.id` is the identity:
`SymplecticGeometry.MFSet.Family.intChainComplexMap_id` for `Hom.id F`. -/
@[simp]
theorem intChainComplexMap_homId : intChainComplexMap (Hom.id F) = 𝟙 F.intChainComplex :=
  intChainComplexMap_id F

/-- The map of complexes of chains over `ℤ` induced by a composite `φ.comp ψ` of morphisms of
families is the composite of the maps of complexes:
`SymplecticGeometry.MFSet.Family.intChainComplexMap_comp` for `Hom.comp`. -/
@[simp]
theorem intChainComplexMap_homComp (φ : F.Hom G) (ψ : G.Hom H) :
    intChainComplexMap (φ.comp ψ) = intChainComplexMap φ ≫ intChainComplexMap ψ :=
  intChainComplexMap_comp φ ψ

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of chains over `R` induced by a morphism of families `φ : F ⟶ G`: the base change to
`R` of `SymplecticGeometry.MFSet.Family.intChainComplexMap`, that is,
`SymplecticGeometry.MFSet.Family.chainsHom` for the maps of chains
`SymplecticGeometry.MFSet.Family.intChainsMap`. -/
@[expose]
def chainsMap (φ : F ⟶ G) : F.chains R ⟶ G.chains R :=
  chainsHom R (intChainsMap φ) (intDifferential_comp_intChainsMap φ)

variable (R) in
/-- `SymplecticGeometry.MFSet.Family.chainsMap` unfolded. -/
theorem chainsMap_def (φ : F ⟶ G) :
    chainsMap R φ = chainsHom R (intChainsMap φ) (intDifferential_comp_intChainsMap φ) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by a morphism of families `φ` is the base change to `R` of
`SymplecticGeometry.MFSet.Family.intChainComplexMap φ`, its image under `ModuleCat.baseChange`. -/
theorem chainsMap_eq_map (φ : F ⟶ G) :
    chainsMap R φ =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexMap φ) := by
  rw [chainsMap_def, chainsHom_def, intChainComplexMap_def]

variable (R) in
/-- The map of chains over `R` induced by `φ`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.Family.intChainsMap`. -/
@[simp]
theorem chainsMap_f (φ : F ⟶ G) (n : ℕ) :
    (chainsMap R φ).f n = ModuleCat.ofHom ((intChainsMap φ n).baseChange R) := by
  rw [chainsMap_def, chainsHom_f]

/-- The map of chains over `R` induced by a morphism of families `φ` on an element `x` is the base
change of the map of chains over `ℤ` at `x`. -/
theorem chainsMap_f_apply (φ : F ⟶ G) (n : ℕ) (x : R ⊗[ℤ] F.intChains n) :
    ((chainsMap R φ).f n).hom x = (intChainsMap φ n).baseChange R x := by
  rw [chainsMap_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of chains over `R` induced by a morphism of families `φ` sends the summand of a
generator `g` identically to the summand of its image under `φ`. -/
theorem chainsMap_f_chainsLof (φ : F ⟶ G) {n : ℕ} (g : F.Generator n) :
    ((chainsMap R φ).f n).hom ∘ₗ chainsLof R g = chainsLof R (g.map φ) := by
  rw [chainsMap_f, ModuleCat.hom_ofHom, baseChange_comp_chainsLof (intChainsMap φ n) (g := g)
    (g' := g.map φ) (e := .id) (LinearMap.ext (intChainsMap_intChainsLof φ g)),
    LinearMap.baseChange_id, LinearMap.comp_id]

variable (R) in
/-- The map of chains over `R` induced by a morphism of families `φ` sends an element of the
summand of a generator `g` to the same element of the summand of its image under `φ`. -/
theorem chainsMap_f_chainsLof_apply (φ : F ⟶ G) {n : ℕ} (g : F.Generator n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    ((chainsMap R φ).f n).hom (chainsLof R g x) = chainsLof R (g.map φ) x := by
  rw [← LinearMap.comp_apply, chainsMap_f_chainsLof]

variable (R) in
/-- The base change of the map of chains over `ℤ` induced by a morphism of families `φ`, which is
the map of chains over `R` (`SymplecticGeometry.MFSet.Family.chainsMap_f`), sends an element of
the summand of a generator `g` to the same element of the summand of its image under `φ`. -/
@[simp]
theorem baseChange_intChainsMap_chainsLof (φ : F ⟶ G) {n : ℕ} (g : F.Generator n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    (intChainsMap φ n).baseChange R (chainsLof R g x) = chainsLof R (g.map φ) x := by
  rw [← chainsMap_f_apply, ← LinearMap.comp_apply, chainsMap_f_chainsLof]

variable (F R) in
/-- The map of chains over `R` induced by the identity morphism is the identity. -/
@[simp]
theorem chainsMap_id : chainsMap R (𝟙 F) = 𝟙 (F.chains R) := by
  rw [chainsMap_def, ← chainsHom_id F R]
  congr 1
  exact funext (intChainsMap_categoryId F)

variable (R) in
/-- The map of chains over `R` induced by a composite of morphisms of families is the composite of
the maps of chains. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
theorem chainsMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    chainsMap R (φ ≫ ψ) = chainsMap R φ ≫ chainsMap R ψ := by
  rw [chainsMap_def, chainsMap_def, chainsMap_def, chainsHom_comp]
  congr 1
  exact funext (intChainsMap_categoryComp φ ψ)

variable (F R) in
/-- The map of chains over `R` induced by the identity morphism
`SymplecticGeometry.MFSet.Family.Hom.id` is the identity:
`SymplecticGeometry.MFSet.Family.chainsMap_id` for `Hom.id F`. -/
@[simp]
theorem chainsMap_homId : chainsMap R (Hom.id F) = 𝟙 (F.chains R) :=
  chainsMap_id F R

variable (R) in
/-- The map of chains over `R` induced by a composite `φ.comp ψ` of morphisms of families is the
composite of the maps of chains: `SymplecticGeometry.MFSet.Family.chainsMap_comp` for
`Hom.comp`. -/
@[simp]
theorem chainsMap_homComp (φ : F.Hom G) (ψ : G.Hom H) :
    chainsMap R (φ.comp ψ) = chainsMap R φ ≫ chainsMap R ψ :=
  chainsMap_comp R φ ψ

variable (Y R) in
/-- The **chains over `R` of the families over an MF-set `Y`, as a functor**: it sends a family
`F` to its chains `F.chains R`, and a morphism of families `φ` to
`SymplecticGeometry.MFSet.Family.chainsMap R φ`.

It is reducible so that `(chainsFunctor Y R).obj F` is seen as `F.chains R` in the implicit
arguments left by `chainsFunctor_map`, where the lemmas about
`SymplecticGeometry.MFSet.Family.chainsMap` then apply. -/
@[expose, reducible, simps]
def chainsFunctor : Family.{u, v} Y ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj F := F.chains R
  map φ := chainsMap R φ
  map_id F := chainsMap_id F R
  map_comp φ ψ := chainsMap_comp R φ ψ

end Chains

end Morphisms

end Family

end MFSet

end SymplecticGeometry

end
