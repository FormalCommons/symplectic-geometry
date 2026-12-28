/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic

/-!
# Equivariant chains of a circle MF-set: functoriality in the space

This file continues
`SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic`, where the equivariant
chains `SymplecticGeometry.CircleMFSet.intChains` and `SymplecticGeometry.CircleMFSet.chains` of a
circle MF-set `Y` on a space `X` with an action of `Circle` and their differential are defined.

The equivariant chains are functorial in continuous `Circle`-equivariant maps of the space
[Pardon2016, §8.7]: such a map `f : X → X'` sends a generator `(i, σ)` to `(i, (f × id) ∘ σ)`
(`SymplecticGeometry.CircleMFSet.Generator.postcomp`), which is again equivariant and has the
same second component, with the same summand. This commutes with taking faces, so it induces a
map of complexes over `ℤ` and over any commutative ring `R`.

An equivariant continuous map is given as a `ContinuousMap` `f` together with the hypothesis
`∀ (c : Circle) (x : X), f (c • x) = c • f x`: neither Mathlib nor Tau Ceti has a bundled
structure for these maps.

The definitions and proofs follow those for the chains of an MF-set in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`, with the same names:
`SymplecticGeometry.MFSet.Generator.postcomp`, `SymplecticGeometry.MFSet.intChainsMap`,
`SymplecticGeometry.MFSet.intDifferential_comp_intChainsMap`,
`SymplecticGeometry.MFSet.intChainComplexMap`, `SymplecticGeometry.MFSet.chainsMap` and their
identity and composition laws are adapted here to equivariant generators.

## Main definitions

* `SymplecticGeometry.CircleMFSet.Generator.postcomp`: the image of a generator under a continuous
  equivariant map.
* `SymplecticGeometry.CircleMFSet.intChainsMap`,
  `SymplecticGeometry.CircleMFSet.intChainComplexMap`, `SymplecticGeometry.CircleMFSet.chainsMap`:
  the maps of equivariant chains over `ℤ` and over `R` induced by a continuous equivariant map.

## Main results

* `SymplecticGeometry.CircleMFSet.Generator.faceAt_postcomp`,
  `SymplecticGeometry.CircleMFSet.Generator.face_postcomp`: taking faces commutes with the image
  under a continuous equivariant map.
* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intChainsMap`: the maps of chains induced
  by a continuous equivariant map commute with the differential.
* `SymplecticGeometry.CircleMFSet.chainsMap_f_chainsLof`,
  `SymplecticGeometry.CircleMFSet.chainsMap_id`, `SymplecticGeometry.CircleMFSet.chainsMap_comp`:
  the map of chains over `R` sends the summand of a generator to that of its image, and is
  functorial; on elements, see `SymplecticGeometry.CircleMFSet.baseChange_intChainsMap_chainsLof`.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsMap_eq_id`: the maps of chains over `R`
  induced by a continuous equivariant map and by a left inverse of it compose to the identity.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {X : Type w} [TopologicalSpace X] [MulAction Circle X]

/-! ### Images of generators under continuous equivariant maps -/

namespace Generator

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X''] [MulAction Circle X']
  [MulAction Circle X'']

/-- The **image of a generator** under a continuous equivariant map `f : X → X'`: the generator of
the same degree with the same index, whose map is that of the generator followed by `f` on the
first component of `X × Y.space`.

It is `implicit_reducible`, so that the summand of the image, the orientation module of the base
cell of its index, is seen as the summand of the generator wherever that summand is the type of
an argument, while `simp` does not unfold it. -/
@[expose, implicit_reducible]
def postcomp {n : ℕ} (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (g : Y.Generator X n) : Y.Generator X' n where
  idx := g.idx
  dim_top := g.dim_top
  map := (f.prodMap (ContinuousMap.id Y.space)).comp g.map
  map_add p a b := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, ContinuousMap.coe_id,
      g.map_add, Prod.map, Prod.smul_fst, Prod.smul_snd, hf, id, Prod.smul_mk]
  snd_map p := g.snd_map p

/-- The image of a generator under a continuous equivariant map has the index of the
generator. -/
@[simp]
theorem postcomp_idx {n : ℕ} (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (g : Y.Generator X n) : (g.postcomp f hf).idx = g.idx :=
  (rfl)

/-- The map of the image of a generator under `f` is the map of the generator followed by `f` on
the first component. -/
@[simp]
theorem postcomp_map_apply {n : ℕ} (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (g : Y.Generator X n)
    (p : (Y.circleCell g.idx).total) :
    (g.postcomp f hf).map p = (f (g.map p).1, (g.map p).2) :=
  (rfl)

/-- The image of a generator under the identity is the generator. -/
@[simp]
theorem postcomp_id {n : ℕ}
    (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • ContinuousMap.id X x)
    (g : Y.Generator X n) : g.postcomp (ContinuousMap.id X) hid = g :=
  (rfl)

/-- The image under `f'` of the image under `f` of a generator is its image under `f'.comp f`. -/
@[simp]
theorem postcomp_postcomp {n : ℕ} (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X''))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) (g : Y.Generator X n) :
    (g.postcomp f hf).postcomp f' hf' =
      g.postcomp (f'.comp f) (fun c x => by simp only [ContinuousMap.comp_apply, hf, hf']) :=
  (rfl)

/-- The face at a stratum of the base cell of the image of a generator under a continuous
equivariant map is the image of its face at that stratum. -/
@[simp]
theorem faceAt_postcomp {m n : ℕ} (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (g : Y.Generator X m)
    (t : (Y.base.cell g.idx).Idx) (ht : (Y.base.cell g.idx).dim t = n) :
    (g.postcomp f hf).faceAt t ht = (g.faceAt t ht).postcomp f hf :=
  (rfl)

/-- The face at a stratum of codimension one of the image of a generator under a continuous
equivariant map is the image of its face at that stratum. -/
@[simp]
theorem face_postcomp {n : ℕ} (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (g : Y.Generator X (n + 1)) (s : (Y.base.cell g.idx).Idx)
    (hs : (Y.base.cell g.idx).dim ⊤ = (Y.base.cell g.idx).dim s + 1) :
    (g.postcomp f hf).face s hs = (g.face s hs).postcomp f hf :=
  (rfl)

end Generator

/-! ### Functoriality in the space -/

section Functoriality

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X''] [MulAction Circle X']
  [MulAction Circle X'']

open scoped Classical in
/-- The map of equivariant chains over `ℤ` of degree `n` induced by a continuous equivariant map
`f : X → X'`: it sends the summand of a generator identically to the summand of its image under
`f`. -/
def intChainsMap (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    Y.intChains X n →ₗ[ℤ] Y.intChains X' n :=
  DirectSum.toModule ℤ (Y.Generator X n) (Y.intChains X' n) fun g =>
    Y.intChainsLof (g.postcomp f hf)

/-- The map of equivariant chains induced by a continuous equivariant map `f` sends the summand
of a generator identically to the summand of its image under `f`. -/
@[simp]
theorem intChainsMap_intChainsLof (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) {n : ℕ} (g : Y.Generator X n)
    (z : (Y.base.cell g.idx).orientation ⊤) :
    Y.intChainsMap f hf n (Y.intChainsLof g z) = Y.intChainsLof (g.postcomp f hf) z := by
  classical
  rw [intChainsMap, intChainsLof_def, DirectSum.toModule_lof]

/-- The map of equivariant chains induced by the identity is the identity. -/
@[simp]
theorem intChainsMap_id
    (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • ContinuousMap.id X x) (n : ℕ) :
    Y.intChainsMap (ContinuousMap.id X) hid n = LinearMap.id :=
  intChains_hom_ext (M := Y.intChains X n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsMap_intChainsLof, LinearMap.id_comp]
    -- The image of `g` under the identity is `g` (`Generator.postcomp_id`, which is `rfl`);
    -- `rw` cannot use it, since the type of `z` depends on the generator.
    rfl

/-- The map of equivariant chains induced by a composite is the composite of the maps of
chains. -/
@[simp]
theorem intChainsMap_comp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (f' : C(X', X'')) (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (hff' : ∀ (c : Circle) (x : X), f'.comp f (c • x) = c • f'.comp f x) (n : ℕ) :
    Y.intChainsMap (f'.comp f) hff' n =
      Y.intChainsMap f' hf' n ∘ₗ Y.intChainsMap f hf n :=
  intChains_hom_ext (M := Y.intChains X'' n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsMap_intChainsLof]
    -- The image of `g` under `f'.comp f` is its image under `f` and then `f'`
    -- (`Generator.postcomp_postcomp`, which is `rfl`); `rw` cannot use it, since the type of
    -- `z` depends on the generator.
    rfl

-- The differential sums over the strata of codimension one of a cell; this makes them a `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne in
/-- The maps of equivariant chains induced by a continuous equivariant map commute with the
differential, since taking the faces of a generator commutes with its image under the map. -/
theorem intDifferential_comp_intChainsMap (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    Y.intDifferential X' n ∘ₗ Y.intChainsMap f hf (n + 1) =
      Y.intChainsMap f hf n ∘ₗ Y.intDifferential X n := by
  refine intChains_hom_ext (M := Y.intChains X' n) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsMap_intChainsLof]
  refine (intDifferential_intChainsLof (g.postcomp f hf) z).trans ?_
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  -- The faces of the image of `g` are the images of the faces of `g` (`face_postcomp`), with the
  -- same coefficients, since the image has the index of `g`.
  exact Finset.sum_congr rfl fun s _ =>
    (intChainsMap_intChainsLof f hf (g.face s.val s.property)
      (Y.base.faceCoeff g.idx s.val s.property z)).symm

section Complex

-- From here on the maps are morphisms in one category of modules, so the spaces share a universe.
variable {X' X'' : Type w} [TopologicalSpace X'] [TopologicalSpace X''] [MulAction Circle X']
  [MulAction Circle X'']

variable (Y) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a continuous equivariant map
`f : X → X'`. -/
def intChainComplexMap (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    Y.intChainComplex X ⟶ Y.intChainComplex X' :=
  intChainComplexHom (Y.intChainsMap f hf) (intDifferential_comp_intChainsMap f hf)

variable (Y) in
/-- `SymplecticGeometry.CircleMFSet.intChainComplexMap` unfolded. -/
theorem intChainComplexMap_def (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    Y.intChainComplexMap f hf =
      intChainComplexHom (Y.intChainsMap f hf) (intDifferential_comp_intChainsMap f hf) :=
  (rfl)

/-- The map of complexes of equivariant chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.CircleMFSet.intChainsMap`. -/
@[simp]
theorem intChainComplexMap_f (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (n : ℕ) : (Y.intChainComplexMap f hf).f n = ModuleCat.ofHom (Y.intChainsMap f hf n) :=
  intChainComplexHom_f _ _ n

variable (Y) in
/-- The map of complexes of equivariant chains over `ℤ` induced by the identity is the
identity. -/
@[simp]
theorem intChainComplexMap_id
    (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • ContinuousMap.id X x) :
    Y.intChainComplexMap (ContinuousMap.id X) hid = 𝟙 _ := by
  rw [intChainComplexMap_def, ← intChainComplexHom_id]
  congr 1
  exact funext (intChainsMap_id (Y := Y) hid)

variable (Y) in
/-- The map of complexes of equivariant chains over `ℤ` induced by a composite is the composite of
the maps of complexes. -/
@[simp, reassoc]
theorem intChainComplexMap_comp (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X''))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (hff' : ∀ (c : Circle) (x : X), f'.comp f (c • x) = c • f'.comp f x) :
    Y.intChainComplexMap (f'.comp f) hff' =
      Y.intChainComplexMap f hf ≫ Y.intChainComplexMap f' hf' := by
  rw [intChainComplexMap_def, intChainComplexMap_def, intChainComplexMap_def,
    intChainComplexHom_comp]
  congr 1
  exact funext (intChainsMap_comp f hf f' hf' hff')

section Chains

open scoped TensorProduct

universe w'

variable {R : Type w'} [CommRing R]

variable (R) in
/-- The map of equivariant chains over `R` induced by a continuous equivariant map
`f : X → X'`: the base change to `R` of `SymplecticGeometry.CircleMFSet.intChainComplexMap`, its
image under `ModuleCat.baseChange`. -/
@[expose]
def chainsMap (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    Y.chains X R ⟶ Y.chains X' R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (Y.intChainComplexMap f hf)

variable (R) in
/-- `SymplecticGeometry.CircleMFSet.chainsMap` unfolded. -/
theorem chainsMap_def (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    chainsMap (Y := Y) R f hf =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (Y.intChainComplexMap f hf) :=
  (rfl)

variable (R) in
/-- The map of equivariant chains over `R` induced by `f`, in degree `n`, is the base change of
`SymplecticGeometry.CircleMFSet.intChainsMap`. -/
@[simp]
theorem chainsMap_f (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    (chainsMap (Y := Y) R f hf).f n =
      ModuleCat.ofHom ((Y.intChainsMap f hf n).baseChange R) := by
  rw [chainsMap_def, Functor.mapHomologicalComplex_map_f, intChainComplexMap_f,
    ModuleCat.baseChange_map_ofHom]

/-- The map of equivariant chains over `R` induced by a continuous equivariant map `f` on an
element `x` is the base change of the map of chains over `ℤ` at `x`. -/
theorem chainsMap_f_apply (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (n : ℕ) (x : R ⊗[ℤ] Y.intChains X n) :
    ((chainsMap R f hf).f n).hom x = (Y.intChainsMap f hf n).baseChange R x := by
  rw [chainsMap_f, ModuleCat.hom_ofHom]

variable (R) in
/-- The map of equivariant chains over `R` induced by a continuous equivariant map `f` sends the
summand of a generator `g` identically to the summand of its image under `f`. -/
theorem chainsMap_f_chainsLof (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    {n : ℕ} (g : Y.Generator X n) :
    ((chainsMap R f hf).f n).hom ∘ₗ chainsLof R g = chainsLof R (g.postcomp f hf) := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, chainsLof_tmul, chainsLof_tmul, chainsMap_f_apply,
    LinearMap.baseChange_tmul, intChainsMap_intChainsLof]

variable (R) in
/-- The base change of the map of equivariant chains over `ℤ` induced by a continuous equivariant
map `f`, which is the map of chains over `R` (`SymplecticGeometry.CircleMFSet.chainsMap_f`), sends
an element of the summand of a generator `g` to the same element of the summand of its image
under `f`. -/
@[simp]
theorem baseChange_intChainsMap_chainsLof (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) {n : ℕ} (g : Y.Generator X n)
    (x : R ⊗[ℤ] (Y.base.cell g.idx).orientation ⊤) :
    (Y.intChainsMap f hf n).baseChange R (chainsLof R g x) = chainsLof R (g.postcomp f hf) x := by
  rw [← chainsMap_f_apply, ← LinearMap.comp_apply, chainsMap_f_chainsLof]

variable (R) in
/-- The map of equivariant chains over `R` induced by the identity is the identity. -/
@[simp]
theorem chainsMap_id
    (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • ContinuousMap.id X x) :
    chainsMap (Y := Y) R (ContinuousMap.id X) hid = 𝟙 _ := by
  rw [chainsMap_def, intChainComplexMap_id Y hid, CategoryTheory.Functor.map_id]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- The map of equivariant chains over `R` induced by a composite is the composite of the maps of
chains. -/
@[simp, reassoc]
theorem chainsMap_comp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (f' : C(X', X'')) (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x)
    (hff' : ∀ (c : Circle) (x : X), f'.comp f (c • x) = c • f'.comp f x) :
    chainsMap (Y := Y) R (f'.comp f) hff' =
      chainsMap R f hf ≫ chainsMap R f' hf' := by
  rw [chainsMap_def, intChainComplexMap_comp Y f hf f' hf' hff', CategoryTheory.Functor.map_comp]
  -- The chains over `R` are the image of the chains over `ℤ`
  -- (`chains_eq_mapHomologicalComplex`), by definition.
  rfl

variable (R) in
/-- If `g ∘ f` is the identity of `X`, for continuous equivariant maps `f` and `g`, then the map
of equivariant chains over `R` induced by `f` followed by the one induced by `g` is the
identity. -/
@[reassoc]
theorem chainsMap_comp_chainsMap_eq_id {f : C(X, X')} {g : C(X', X)}
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (hg : ∀ (c : Circle) (x : X'), g (c • x) = c • g x) (hfg : g.comp f = ContinuousMap.id X) :
    chainsMap (Y := Y) R f hf ≫ chainsMap R g hg = 𝟙 _ := by
  rw [← chainsMap_comp R f hf g hg (fun c x => by simp only [ContinuousMap.comp_apply, hf, hg])]
  simp only [hfg]
  exact chainsMap_id R _

end Chains

end Complex

end Functoriality

end CircleMFSet

end SymplecticGeometry

end
