/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Chains of an MF-set: functoriality in the space

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Basic`, where the
chains `SymplecticGeometry.MFSet.chains` of an MF-set `Y` on a topological space `X` are defined as
the chains of the family of continuous maps `SymplecticGeometry.MFSet.cellMapFamily`.

The chains are functorial in continuous maps of the space [Pardon2016, §8.7.1]: a continuous map
`f : X → X'` sends a generator `(i, σ)` to `(i, f ∘ σ)`
(`SymplecticGeometry.MFSet.CellMapFamily.postcomp`), with the same summand, and this commutes
with taking faces, so it induces a map of complexes. Over `R` this gives the functor
`SymplecticGeometry.MFSet.chainsFunctor` from `TopCat` to complexes of `R`-modules.

## Main definitions

* `SymplecticGeometry.MFSet.CellMapFamily.postcomp`: the image of a generator under a continuous
map.
* `SymplecticGeometry.MFSet.intChainsMap`, `SymplecticGeometry.MFSet.intChainComplexMap`,
  `SymplecticGeometry.MFSet.chainsMap`: the maps of chains over `ℤ` and over `R` induced by a
  continuous map.
* `SymplecticGeometry.MFSet.chainsFunctor`: the chains over `R` as a functor of the space.

## Main results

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

/-! ### Images of generators under continuous maps -/

namespace CellMapFamily

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

/-- The **image of a generator** under a continuous map `f : X → X'`: the generator of the same
degree with the same index, whose map is that of the generator followed by `f`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the cell
of its index, is seen as the summand of the generator wherever that summand is the type of an
argument, while `simp` does not unfold it. -/
@[expose, implicit_reducible]
def postcomp {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator n) :
    (Y.cellMapFamily X').Generator n where
  idx := g.idx
  dim_top := g.dim_top
  val := f.comp g.val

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
    postcomp (ContinuousMap.id X) g = g :=
  rfl

/-- The image under `f'` of the image under `f` of a generator is its image under `f'.comp f`. -/
@[simp]
theorem postcomp_postcomp {n : ℕ} (f : C(X, X')) (f' : C(X', X''))
    (g : (Y.cellMapFamily X).Generator n) :
    postcomp f' (postcomp f g) = postcomp (f'.comp f) g :=
  rfl

/-- The face at a stratum of the image of a generator under a continuous map is the image of its
face at that stratum. -/
@[simp]
theorem faceAt_postcomp {m n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator m)
    (t : (Y.cell g.idx).Idx) (ht : (Y.cell g.idx).dim t = n) :
    (postcomp f g).faceAt t ht = postcomp f (g.faceAt t ht) :=
  (rfl)

/-- The face at a stratum of codimension one of the image of a generator under a continuous map
is the image of its face at that stratum. -/
@[simp]
theorem face_postcomp {n : ℕ} (f : C(X, X')) (g : (Y.cellMapFamily X).Generator (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (postcomp f g).face s hs = postcomp f (g.face s hs) :=
  (rfl)

end CellMapFamily

/-! ### Functoriality in the space -/

section Functoriality

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

open scoped Classical in
/-- The map of chains over `ℤ` of degree `n` induced by a continuous map `f : X → X'`: it sends
the summand of a generator identically to the summand of its image under `f`. -/
def intChainsMap (f : C(X, X')) (n : ℕ) : (Y.cellMapFamily X).intChains n →ₗ[ℤ]
    (Y.cellMapFamily X').intChains n :=
  DirectSum.toModule ℤ ((Y.cellMapFamily X).Generator n) ((Y.cellMapFamily X').intChains n) fun g =>
    Family.intChainsLof (CellMapFamily.postcomp f g)

/-- The map of chains induced by a continuous map `f` sends the summand of a generator
identically to the summand of its image under `f`. -/
@[simp]
theorem intChainsMap_intChainsLof (f : C(X, X')) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsMap f n (Family.intChainsLof g z) =
      Family.intChainsLof (CellMapFamily.postcomp f g) z := by
  classical
  rw [intChainsMap, Family.intChainsLof_def, DirectSum.toModule_lof]

/-- The map of chains induced by the identity is the identity. -/
@[simp]
theorem intChainsMap_id (n : ℕ) :
    Y.intChainsMap (ContinuousMap.id X) n = LinearMap.id :=
  Family.intChains_hom_ext (M := (Y.cellMapFamily X).intChains n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsMap_intChainsLof, LinearMap.id_comp]
    -- The image of `g` under the identity is `g` itself, by definition.
    rfl

/-- The map of chains induced by a composite is the composite of the maps of chains. -/
@[simp]
theorem intChainsMap_comp (f : C(X, X')) (f' : C(X', X'')) (n : ℕ) :
    Y.intChainsMap (f'.comp f) n = Y.intChainsMap f' n ∘ₗ Y.intChainsMap f n :=
  Family.intChains_hom_ext (M := (Y.cellMapFamily X'').intChains n) fun g =>
    LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsMap_intChainsLof]
    -- The image of `g` under `f'.comp f` is its image under `f` and then `f'`, by definition.
    rfl

-- The differential sums over the strata of codimension one of a cell; this makes them a `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne in
/-- The maps of chains induced by a continuous map commute with the differential, since taking
the faces of a generator commutes with its image under the map. -/
theorem intDifferential_comp_intChainsMap (f : C(X, X')) (n : ℕ) :
    (Y.cellMapFamily X').intDifferential n ∘ₗ Y.intChainsMap f (n + 1) =
      Y.intChainsMap f n ∘ₗ (Y.cellMapFamily X).intDifferential n := by
  refine Family.intChains_hom_ext (M := (Y.cellMapFamily X').intChains n) fun g =>
    LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsMap_intChainsLof]
  refine (Family.intDifferential_intChainsLof (CellMapFamily.postcomp f g) z).trans ?_
  rw [Family.intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      map_sum]
  -- The faces of the image of `g` are the images of the faces of `g` (`face_postcomp`), with the
  -- same coefficients, since the image has the index of `g`.
  exact Finset.sum_congr rfl fun s _ =>
    (intChainsMap_intChainsLof f (g.face s.val s.property)
      (Y.faceCoeff g.idx s.val s.property z)).symm

section Complex

-- From here on the maps are morphisms in one category of modules, so the spaces share a universe.
variable {X' X'' : Type v} [TopologicalSpace X'] [TopologicalSpace X'']

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by a continuous map `f : X → X'`. -/
def intChainComplexMap (f : C(X, X')) : (Y.cellMapFamily X).intChainComplex ⟶
    (Y.cellMapFamily X').intChainComplex :=
  Family.intChainComplexHom (Y.intChainsMap f) (intDifferential_comp_intChainsMap f)

variable (Y) in
/-- `SymplecticGeometry.MFSet.intChainComplexMap` unfolded. -/
theorem intChainComplexMap_def (f : C(X, X')) :
    Y.intChainComplexMap f =
      Family.intChainComplexHom (Y.intChainsMap f) (intDifferential_comp_intChainsMap f) :=
  (rfl)

/-- The map of complexes of chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.MFSet.intChainsMap`. -/
@[simp]
theorem intChainComplexMap_f (f : C(X, X')) (n : ℕ) :
    (Y.intChainComplexMap f).f n = ModuleCat.ofHom (Y.intChainsMap f n) :=
  Family.intChainComplexHom_f _ _ n

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by the identity is the identity. -/
@[simp]
theorem intChainComplexMap_id : Y.intChainComplexMap (ContinuousMap.id X) = 𝟙 _ := by
  rw [intChainComplexMap_def, ← Family.intChainComplexHom_id]
  congr 1
  exact funext (intChainsMap_id (Y := Y))

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by a composite is the composite of the maps of
complexes. -/
@[simp, reassoc]
theorem intChainComplexMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    Y.intChainComplexMap (f'.comp f) = Y.intChainComplexMap f ≫ Y.intChainComplexMap f' := by
  rw [intChainComplexMap_def, intChainComplexMap_def, intChainComplexMap_def,
    Family.intChainComplexHom_comp]
  congr 1
  exact funext (intChainsMap_comp f f')

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f : X → X'`: the base change to `R`
of `SymplecticGeometry.MFSet.intChainComplexMap`, its image under `ModuleCat.baseChange`. -/
@[expose]
def chainsMap (f : C(X, X')) : Y.chains X R ⟶ Y.chains X' R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
    (Y.intChainComplexMap f)

variable (R) in
/-- `SymplecticGeometry.MFSet.chainsMap` unfolded. -/
theorem chainsMap_def (f : C(X, X')) :
    chainsMap (Y := Y) R f =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (Y.intChainComplexMap f) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.MFSet.intChainsMap`. -/
@[simp]
theorem chainsMap_f (f : C(X, X')) (n : ℕ) :
    (chainsMap (Y := Y) R f).f n = ModuleCat.ofHom ((Y.intChainsMap f n).baseChange R) := by
  rw [chainsMap_def, Functor.mapHomologicalComplex_map_f, intChainComplexMap_f,
    ModuleCat.baseChange_map_ofHom]

/-- The map of chains over `R` induced by a continuous map `f` on an element `x` is the base
change of the map of chains over `ℤ` at `x`. -/
theorem chainsMap_f_apply (f : C(X, X')) (n : ℕ) (x : R ⊗[ℤ] (Y.cellMapFamily X).intChains n) :
    ((chainsMap R f).f n).hom x = (Y.intChainsMap f n).baseChange R x := by
  rw [chainsMap_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` sends the summand of a generator
`g` identically to the summand of its image under `f`. -/
theorem chainsMap_f_chainsLof (f : C(X, X')) {n : ℕ} (g : (Y.cellMapFamily X).Generator n) :
    ((chainsMap R f).f n).hom ∘ₗ Family.chainsLof R g =
      Family.chainsLof R (CellMapFamily.postcomp f g) := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, Family.chainsLof_tmul, Family.chainsLof_tmul, chainsMap_f_apply,
    LinearMap.baseChange_tmul, intChainsMap_intChainsLof]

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
  rw [← chainsMap_f_apply, ← LinearMap.comp_apply, chainsMap_f_chainsLof]

variable (R) in
/-- The map of chains over `R` induced by the identity is the identity. -/
@[simp]
theorem chainsMap_id : chainsMap (Y := Y) R (ContinuousMap.id X) = 𝟙 _ := by
  rw [chainsMap_def, intChainComplexMap_id, CategoryTheory.Functor.map_id]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`Family.chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- The map of chains over `R` induced by a composite is the composite of the maps of chains. -/
@[simp, reassoc]
theorem chainsMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    chainsMap (Y := Y) R (f'.comp f) = chainsMap R f ≫ chainsMap R f' := by
  rw [chainsMap_def, intChainComplexMap_comp, CategoryTheory.Functor.map_comp]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`Family.chains_eq_mapHomologicalComplex`), by definition.
  rfl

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
