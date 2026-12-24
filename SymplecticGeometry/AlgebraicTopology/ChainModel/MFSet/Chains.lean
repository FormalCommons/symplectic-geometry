/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face

/-!
# Chains of an MF-set: generators, faces, the differential and functoriality

For an MF-set `Y` and a topological space `X`, the chains of `Y` on `X` in degree `n` are generated
by the pairs `(i, σ)` of an index `i` of `Y` whose cell has a greatest stratum of dimension `n` and
a continuous map `σ : Y.cell i → X` [Pardon2016, §8.7.1]. The summand of such a generator is the
orientation module of the greatest stratum of `Y.cell i`, a free `ℤ`-module of rank one, and there
is no quotient by isomorphisms of cells: an isomorphism that reverses the orientation and fixes a
generator would make it a torsion element.

The face of a generator `(i, σ)` of degree `n + 1` at a stratum `s` of codimension one of
`Y.cell i` is the generator of degree `n` with index `Y.faceIdx i s` and with the map `σ` read on
the face at `s`, through the inverse of the face identification `Y.faceIso i s`. Its coefficient
is the isomorphism of orientation modules `SymplecticGeometry.MFSet.faceCoeff`: the incidence map
`PLCell.incidence` from the greatest stratum to `s`, read on the face at `s` through
`PLCell.faceOrientationEquiv`, and transported along `Y.faceIso i s` by
`PLCell.Iso.orientationEquiv`. The differential sends the summand of a generator to the sum, over
the strata of codimension one of its cell, of the summands of its faces through their
coefficients.

A face of a face of a generator is a face: for strata `t < s < ⊤` of codimensions two and one of
the cell of a generator, the face at `t` of the face at `s` is the face of the generator at `t`
(`SymplecticGeometry.MFSet.Generator.faceAt`), by `MFSet.faceIdx_faceIdx` and
`MFSet.faceIso_faceIso`, and the composite of the coefficients is the composite of the incidence
maps from `⊤` to `s` and from `s` to `t`, followed by the transport of orientations
`SymplecticGeometry.MFSet.faceOrientationEquiv` [Pardon2016, §8.7.1]. The sum over `s` and `t`
of these composites vanishes by `PLCell.finsum_finsum_incidence_comp_incidence`, so the
differential squares to zero, and the chains form a complex of `ℤ`-modules.

The orientation modules and the incidence maps are `ℤ`-modules and `ℤ`-linear maps, so the
complex is first built over `ℤ`. For a commutative ring `R`, the complex of chains with
coefficients in `R`, `SymplecticGeometry.MFSet.chains`, is its image under Mathlib's extension
of scalars `ModuleCat.extendScalars (algebraMap ℤ R)`, applied degreewise through
`CategoryTheory.Functor.mapHomologicalComplex`; it is a complex because the complex over `ℤ` is
one. Its summand of a generator is `R ⊗[ℤ]` the orientation module
(`SymplecticGeometry.MFSet.chainsLof`), identified with the extension of scalars by Tau Ceti's
`ModuleCat.extendScalarsAlgebraMapIso`.

The chains are functorial in continuous maps of the space [Pardon2016, §8.7.1]: a continuous map
`f : X → X'` sends a generator `(i, σ)` to `(i, f ∘ σ)`
(`SymplecticGeometry.MFSet.Generator.postcomp`), with the same summand, and this commutes with
taking faces, so it induces a map of complexes. Over `R` this gives the functor
`SymplecticGeometry.MFSet.chainsFunctor` from `TopCat` to complexes of `R`-modules.

## Main definitions

* `SymplecticGeometry.MFSet.Generator`: a generator of the chains of degree `n`.
* `SymplecticGeometry.MFSet.Generator.face`: the face of a generator at a stratum of codimension
  one.
* `SymplecticGeometry.MFSet.faceCoeff`: the coefficient of a face, an isomorphism of orientation
  modules.
* `SymplecticGeometry.MFSet.intChains`: the `ℤ`-module of chains of degree `n`, the direct sum of
  the orientation modules of the generators.
* `SymplecticGeometry.MFSet.intChainsLof`: the inclusion of the summand of a generator.
* `SymplecticGeometry.MFSet.intDifferential`: the differential, from degree `n + 1` to degree `n`.
* `SymplecticGeometry.MFSet.Generator.faceAt`: the face of a generator at a stratum of any
  dimension.
* `SymplecticGeometry.MFSet.faceOrientationEquiv`: the transport of orientations from a stratum of
  a cell to the greatest stratum of the cell of its face.
* `SymplecticGeometry.MFSet.intChainComplex`: the complex of `ℤ`-modules of chains.
* `SymplecticGeometry.MFSet.chains`: the complex of chains with coefficients in a commutative
  ring `R`.
* `SymplecticGeometry.MFSet.chainsLof`: the inclusion over `R` of the summand of a generator.
* `SymplecticGeometry.MFSet.Generator.postcomp`: the image of a generator under a continuous map.
* `SymplecticGeometry.MFSet.intChainsMap`, `SymplecticGeometry.MFSet.intChainComplexMap`,
  `SymplecticGeometry.MFSet.chainsMap`: the maps of chains over `ℤ` and over `R` induced by a
  continuous map.
* `SymplecticGeometry.MFSet.chainsFunctor`: the chains over `R` as a functor of the space.

## Main results

* `SymplecticGeometry.MFSet.Generator.ext`: generators are equal when their indices agree and
  their maps agree through the isomorphism `eqToHom` of cells along that equality.
* `SymplecticGeometry.MFSet.intDifferential_intChainsLof`: the differential on the summand of a
  generator is the sum of the summands of its faces through their coefficients.
* `SymplecticGeometry.MFSet.intChainsLof_eq_of_idx_eq`: the inclusions of the summands of two
  equal generators differ by the transport of orientations along the isomorphism `eqToHom` of
  their cells.
* `SymplecticGeometry.MFSet.Generator.face_face_map_apply`,
  `SymplecticGeometry.MFSet.orientationEquiv_faceCoeff_faceCoeff`,
  `SymplecticGeometry.MFSet.intChainsLof_face_face`: a face of a face of a generator is a face of
  the generator, with the composite of the incidence maps as coefficient.
* `SymplecticGeometry.MFSet.intDifferential_comp_intDifferential`: the differential squares to
  zero.
* `SymplecticGeometry.MFSet.intChainComplex_d_intChainsLof`: the differential of the complex of
  chains on the summand of a generator.
* `SymplecticGeometry.MFSet.chains_hom_ext`: morphisms out of the chains over `R` agree when they
  agree on the summand of every generator.
* `SymplecticGeometry.MFSet.chains_d_chainsLof`,
  `SymplecticGeometry.MFSet.chains_d_chainsLof_tmul`: the differential of the chains over `R` on
  the summand of a generator.
* `SymplecticGeometry.MFSet.chainsLof_eq_of_idx_eq`: the inclusions over `R` of the summands of
  two equal generators differ by the base change of the transport of orientations.
* `SymplecticGeometry.MFSet.intDifferential_comp_intChainsMap`: the maps of chains induced by a
  continuous map commute with the differential.
* `SymplecticGeometry.MFSet.chainsMap_f_chainsLof`, `SymplecticGeometry.MFSet.chainsMap_id`,
  `SymplecticGeometry.MFSet.chainsMap_comp`: the map of chains over `R` sends the summand of a
  generator to that of its image, and is functorial; on elements, see
  `SymplecticGeometry.MFSet.chainsMap_f_chainsLof_apply`.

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

variable (Y : MFSet.{u}) (X : Type v) [TopologicalSpace X]

/-! ### Generators and their faces -/

/-- A **generator of degree `n`** of the chains of an MF-set `Y` on a space `X`: an index `idx` of
`Y` whose cell has a greatest stratum of dimension `n`, and a continuous map from that cell to
`X`. -/
structure Generator (n : ℕ) where
  /-- The index of the generator. -/
  idx : Y.ι
  /-- The greatest stratum of the cell of the index has dimension `n`. -/
  dim_top : (Y.cell idx).dim ⊤ = n
  /-- The map from the cell of the index to the space. -/
  map : C(Y.cell idx, X)

variable {Y X}

namespace Generator

/-- Two generators are equal when their indices agree and their maps agree through the
isomorphism `eqToHom` of cells along that equality. -/
@[ext (iff := false)]
theorem ext {n : ℕ} {g g' : Y.Generator X n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.map x = g'.map (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x)) :
    g = g' := by
  obtain ⟨i, hi, σ⟩ := g
  obtain ⟨i', hi', σ'⟩ := g'
  obtain rfl : i = i' := hidx
  obtain rfl : σ = σ' := ContinuousMap.ext fun x => by simpa using hmap x
  rfl

end Generator

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` sends the greatest stratum of
the face at `s` to the greatest stratum of `Y.cell (Y.faceIdx i s)`, so the latter has the
dimension of `s`. -/
@[simp]
theorem dim_top_faceIdx (i : Y.ι) (s : (Y.cell i).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ⊤ = (Y.cell i).dim s := by
  rw [← (Y.faceIso i s).idxIso.map_top, PLCell.Iso.dim_idxIso, PLCell.face_dim,
    PLCell.coe_top_face]

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` preserves the dimension of the
strata of the face at `s`. -/
theorem dim_idxIso_faceIso (i : Y.ι) (s : (Y.cell i).Idx) (u : ((Y.cell i).face s).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ((Y.faceIso i s).idxIso u) = (Y.cell i).dim u.val := by
  rw [PLCell.Iso.dim_idxIso, PLCell.face_dim]

/-- The transport of orientations from a stratum `t` of `Y.cell i` to the greatest stratum of
`Y.cell (Y.faceIdx i t)`: the inverse of `PLCell.faceOrientationEquiv` at the greatest stratum of
the face at `t`, followed by `PLCell.Iso.orientationEquiv` along `Y.faceIso i t`. -/
def faceOrientationEquiv (i : Y.ι) (t : (Y.cell i).Idx) :
    (Y.cell i).orientation t ≃ₗ[ℤ] (Y.cell (Y.faceIdx i t)).orientation ⊤ :=
  ((Y.cell i).faceOrientationEquiv t ⊤).symm.trans <|
    (Y.faceIso i t).orientationEquiv (Y.faceIso i t).idxIso.map_top

/-- `SymplecticGeometry.MFSet.faceOrientationEquiv` unfolded. -/
theorem faceOrientationEquiv_def (i : Y.ι) (t : (Y.cell i).Idx) :
    Y.faceOrientationEquiv i t =
      ((Y.cell i).faceOrientationEquiv t ⊤).symm.trans
        ((Y.faceIso i t).orientationEquiv (Y.faceIso i t).idxIso.map_top) :=
  (rfl)

/-- The **coefficient of the face** of `Y.cell i` at a stratum `s` of codimension one: the
isomorphism from the orientation module of the greatest stratum of `Y.cell i` to that of
`Y.cell (Y.faceIdx i s)` that is the incidence map `PLCell.incidence` from `⊤` to `s`, followed
by the transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` at `s`. -/
def faceCoeff (i : Y.ι) (s : (Y.cell i).Idx) (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) :
    (Y.cell i).orientation ⊤ ≃ₗ[ℤ] (Y.cell (Y.faceIdx i s)).orientation ⊤ :=
  -- `s < ⊤`, since the dimensions differ.
  ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs).trans
    (Y.faceOrientationEquiv i s)

/-- `SymplecticGeometry.MFSet.faceCoeff` unfolded: the incidence map followed by the transport of
orientations `SymplecticGeometry.MFSet.faceOrientationEquiv`. -/
theorem faceCoeff_def (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) :
    Y.faceCoeff i s hs =
      ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs).trans
        (Y.faceOrientationEquiv i s) :=
  (rfl)

namespace Generator

/-- The **face** of a generator `g` at a stratum `t` of dimension `n` of its cell: the generator
of degree `n` with index `Y.faceIdx g.idx t`, whose map is that of `g` on the face at `t`, read
through the inverse of the face identification `Y.faceIso g.idx t`. -/
@[expose]
def faceAt {m n : ℕ} (g : Y.Generator X m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) : Y.Generator X n where
  idx := Y.faceIdx g.idx t
  dim_top := by rw [dim_top_faceIdx, ht]
  map := ⟨fun x => g.map (inv (Y.faceIso g.idx t) x).val,
    g.map.continuous.comp (continuous_subtypeVal.comp
      (map_continuous (ConcreteCategory.hom (inv (Y.faceIso g.idx t)))))⟩

/-- The index of the face of a generator at `t` is the face index of its index at `t`. -/
@[simp]
theorem faceAt_idx {m n : ℕ} (g : Y.Generator X m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) : (g.faceAt t ht).idx = Y.faceIdx g.idx t :=
  (rfl)

/-- The map of the face of a generator at `t` is the map of the generator, read on the face at
`t` through the inverse of the face identification. -/
@[simp]
theorem faceAt_map_apply {m n : ℕ} (g : Y.Generator X m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) (x : Y.cell (Y.faceIdx g.idx t)) :
    (g.faceAt t ht).map x = g.map (inv (Y.faceIso g.idx t) x).val :=
  (rfl)

/-- The **face** of a generator `g` of degree `n + 1` at a stratum `s` of codimension one of its
cell: its face `SymplecticGeometry.MFSet.Generator.faceAt` at `s`, a generator of degree `n`. -/
@[expose]
def face {n : ℕ} (g : Y.Generator X (n + 1)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) : Y.Generator X n :=
  g.faceAt s (by have := g.dim_top; omega)

/-- The face of a generator at a stratum of codimension one is its face at that stratum, as a
stratum of dimension `n`. -/
theorem face_eq_faceAt {n : ℕ} (g : Y.Generator X (n + 1)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    g.face s hs = g.faceAt s (by have := g.dim_top; omega) :=
  (rfl)

/-- The index of the face of a generator at `s` is the face index of its index at `s`. -/
@[simp]
theorem face_idx {n : ℕ} (g : Y.Generator X (n + 1)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (g.face s hs).idx = Y.faceIdx g.idx s := by
  rw [face_eq_faceAt, faceAt_idx]

/-- The map of the face of a generator at `s` is the map of the generator, read on the face at
`s` through the inverse of the face identification. -/
@[simp]
theorem face_map_apply {n : ℕ} (g : Y.Generator X (n + 1)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) (x : Y.cell (Y.faceIdx g.idx s)) :
    (g.face s hs).map x = g.map (inv (Y.faceIso g.idx s) x).val :=
  faceAt_map_apply g s _ x

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

/-- The **image of a generator** under a continuous map `f : X → X'`: the generator of the same
degree with the same index, whose map is that of the generator followed by `f`.

It is reducible so that the summand of the image, the orientation module of the cell of its
index, is seen as the summand of the generator wherever that summand is the type of an
argument. -/
@[expose, reducible]
def postcomp {n : ℕ} (f : C(X, X')) (g : Y.Generator X n) : Y.Generator X' n where
  idx := g.idx
  dim_top := g.dim_top
  map := f.comp g.map

/-- The image of a generator under a continuous map has the index of the generator. -/
@[simp]
theorem postcomp_idx {n : ℕ} (f : C(X, X')) (g : Y.Generator X n) : (g.postcomp f).idx = g.idx :=
  (rfl)

/-- The map of the image of a generator under `f` is the map of the generator followed by `f`. -/
@[simp]
theorem postcomp_map {n : ℕ} (f : C(X, X')) (g : Y.Generator X n) :
    (g.postcomp f).map = f.comp g.map :=
  (rfl)

/-- The image of a generator under the identity is the generator. -/
@[simp]
theorem postcomp_id {n : ℕ} (g : Y.Generator X n) : g.postcomp (ContinuousMap.id X) = g :=
  (rfl)

/-- The image of a generator under a composite is the image of its image. -/
theorem postcomp_comp {n : ℕ} (f : C(X, X')) (f' : C(X', X'')) (g : Y.Generator X n) :
    g.postcomp (f'.comp f) = (g.postcomp f).postcomp f' :=
  (rfl)

/-- The face at a stratum of the image of a generator under a continuous map is the image of its
face at that stratum. -/
theorem faceAt_postcomp {m n : ℕ} (f : C(X, X')) (g : Y.Generator X m)
    (t : (Y.cell g.idx).Idx) (ht : (Y.cell g.idx).dim t = n) :
    (g.postcomp f).faceAt t ht = (g.faceAt t ht).postcomp f :=
  (rfl)

/-- The face at a stratum of codimension one of the image of a generator under a continuous map
is the image of its face at that stratum. -/
theorem face_postcomp {n : ℕ} (f : C(X, X')) (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (g.postcomp f).face s hs = (g.face s hs).postcomp f :=
  (rfl)

end Generator

/-! ### The chains and the differential -/

variable (Y X) in
/-- The `ℤ`-module of **chains of degree `n`** of an MF-set `Y` on a space `X`: the direct sum,
over the generators of degree `n`, of the orientation module of the greatest stratum of the cell
of the generator. There is no quotient by isomorphisms of cells. -/
abbrev intChains (n : ℕ) : Type (max u v) :=
  DirectSum (Y.Generator X n) fun g => (Y.cell g.idx).orientation ⊤

open scoped Classical in
/-- The inclusion of the summand of a generator into the chains of its degree. -/
def intChainsLof {n : ℕ} (g : Y.Generator X n) :
    (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] Y.intChains X n :=
  DirectSum.lof ℤ (Y.Generator X n) (fun g => (Y.cell g.idx).orientation ⊤) g

open scoped Classical in
/-- `SymplecticGeometry.MFSet.intChainsLof` is `DirectSum.lof`. -/
theorem intChainsLof_def {n : ℕ} (g : Y.Generator X n) :
    Y.intChainsLof g =
      DirectSum.lof ℤ (Y.Generator X n) (fun g => (Y.cell g.idx).orientation ⊤) g :=
  (rfl)

/-- Two linear maps out of the chains of degree `n` agree when they agree on the summand of every
generator. -/
@[ext]
theorem intChains_hom_ext {M : Type*} [AddCommGroup M] {n : ℕ}
    {f f' : Y.intChains X n →ₗ[ℤ] M}
    (h : ∀ g : Y.Generator X n, f ∘ₗ Y.intChainsLof g = f' ∘ₗ Y.intChainsLof g) : f = f' := by
  classical
  exact DirectSum.linearMap_ext ℤ fun g => by simpa [intChainsLof_def] using h g

section Differential

variable (Y X) in
/-- The **differential** of the chains of an MF-set over `ℤ`, from degree `n + 1` to degree `n`:
on the summand of a generator, the sum over the strata of codimension one of its cell of the
inclusions of the summands of its faces, through the coefficients of the faces. -/
def intDifferential (n : ℕ) : Y.intChains X (n + 1) →ₗ[ℤ] Y.intChains X n :=
  open scoped Classical in
  DirectSum.toModule ℤ (Y.Generator X (n + 1)) (Y.intChains X n) fun g =>
    ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
      Y.intChainsLof (g.face s.val s.property) ∘ₗ (Y.faceCoeff g.idx s.val s.property).toLinearMap

/-- The differential on the summand of a generator `g`: the sum, over the strata `s` of
codimension one of its cell, of the inclusions of the summands of the faces of `g` at `s` after
their coefficients. -/
@[simp]
theorem intDifferential_intChainsLof {n : ℕ} (g : Y.Generator X (n + 1))
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intDifferential X n (Y.intChainsLof g z) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        Y.intChainsLof (g.face s.val s.property) (Y.faceCoeff g.idx s.val s.property z) := by
  classical
  -- The strata of a cell are finitely many, so the strata of codimension one form a finite type.
  let := Fintype.ofFinite
    {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1}
  rw [intDifferential, intChainsLof_def, DirectSum.toModule_lof, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun s _ => LinearMap.comp_apply ..

/-- The inclusions of the summands of two generators `g` and `g'` with equal indices, whose maps
agree through the isomorphism `eqToHom` of cells along that equality, differ by the transport of
orientations `PLCell.Iso.orientationEquiv` along that isomorphism. -/
theorem intChainsLof_eq_of_idx_eq {n : ℕ} {g g' : Y.Generator X n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.map x = g'.map (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x))
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsLof g z =
      Y.intChainsLof g'
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hidx) : Y.cell g.idx ⟶ _)
          (PLCell.Iso.idxIso _).map_top z) := by
  obtain rfl := Generator.ext hidx hmap
  simp

/-! ### Faces of faces -/

/-- The **coefficient of a face of a face**: for a stratum `u` of codimension one of the face at
`s` of `Y.cell i`, where `s` has codimension one, the composite of the coefficients of the faces at
`s` and at the image of `u` under `Y.faceIso i s`, followed by the transport of orientations along
the isomorphism `eqToHom` of cells along `SymplecticGeometry.MFSet.faceIdx_faceIdx`, is the
composite of the incidence maps from `⊤` to `s` and from `s` to `u.val`, followed by
`SymplecticGeometry.MFSet.faceOrientationEquiv` at `u.val`. -/
theorem orientationEquiv_faceCoeff_faceCoeff (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (u : ((Y.cell i).face s).Idx)
    (hut : u.val < s) (hdim : (Y.cell i).dim s = (Y.cell i).dim u.val + 1)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s u)))
        (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff (Y.faceIdx i s) ((Y.faceIso i s).idxIso u)
          (by rw [dim_top_faceIdx, PLCell.Iso.dim_idxIso, PLCell.face_dim, hdim])
          (Y.faceCoeff i s hs z)) =
      Y.faceOrientationEquiv i u.val
        ((Y.cell i).incidence hut hdim
          ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs z)) := by
  -- The strata `u < ⊤` of the face at `s`, and their images in `Y.cell (Y.faceIdx i s)`.
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hlt : u < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; exact hut.ne rfl)
  have hd : ((Y.cell i).face s).dim ⊤ = ((Y.cell i).face s).dim u + 1 := by
    rw [PLCell.face_dim, PLCell.face_dim]; exact hdim
  have hlt' : (Y.faceIso i s).idxIso u < ⊤ :=
    ((Y.faceIso i s).idxIso.lt_iff_lt.mpr hlt).trans_eq (Y.faceIso i s).idxIso.map_top
  have hd' : (Y.cell (Y.faceIdx i s)).dim ⊤ =
      (Y.cell (Y.faceIdx i s)).dim ((Y.faceIso i s).idxIso u) + 1 := by
    rw [dim_top_faceIdx, PLCell.Iso.dim_idxIso, PLCell.face_dim, hdim]
  -- The incidence map of `Y.cell (Y.faceIdx i s)` is that of the face at `s`, transported.
  have hA := PLCell.Iso.orientationEquiv_incidence (Y.faceIso i s) rfl
    (Y.faceIso i s).idxIso.map_top hlt hd hlt' hd'
    (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z))
  -- The incidence map of the face at `s` is that of `Y.cell i`.
  have hB : ((Y.cell i).face s).incidence hlt hd
      (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z)) =
      ((Y.cell i).faceOrientationEquiv s u).symm
        ((Y.cell i).incidence hut hdim ((Y.cell i).incidence hsl hs z)) :=
    (LinearEquiv.eq_symm_apply _).mpr <|
      ((Y.cell i).faceOrientationEquiv_incidence hlt hd _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ _))
  -- Faces of `Y.faceIso i s` and of `Y.cell (Y.faceIdx i s)`.
  have hC := LinearEquiv.congr_fun
    (PLCell.Iso.orientationEquiv_face_trans_faceOrientationEquiv (Y.faceIso i s) u
      (u := ⊤) (t := ⊤) (OrderIso.map_top _) rfl)
  -- Faces of faces of `Y.cell i`.
  have hD := LinearEquiv.congr_fun
    (PLCell.orientationEquiv_faceFaceIso_trans_faceOrientationEquiv (Y.cell i) s u ⊤)
  -- The orientation of the greatest stratum of the face at `u` of the face at `s` that both
  -- sides transport.
  set r := (Y.cell i).incidence hut hdim ((Y.cell i).incidence hsl hs z)
  set x := (((Y.cell i).face s).faceOrientationEquiv u ⊤).symm
    (((Y.cell i).faceOrientationEquiv s u).symm r)
  have h₁ : PLCell.Iso.orientationEquiv (Y.faceIso (Y.faceIdx i s) ((Y.faceIso i s).idxIso u))
      (OrderIso.map_top _)
      (((Y.cell (Y.faceIdx i s)).faceOrientationEquiv ((Y.faceIso i s).idxIso u) ⊤).symm
        ((Y.cell (Y.faceIdx i s)).incidence hlt' hd'
          ((Y.faceIso i s).orientationEquiv (OrderIso.map_top _)
            (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z))))) =
      PLCell.Iso.orientationEquiv (Y.faceIso (Y.faceIdx i s) ((Y.faceIso i s).idxIso u))
        (OrderIso.map_top _)
        (PLCell.Iso.orientationEquiv ((Y.faceIso i s).face u) (OrderIso.map_top _) x) := by
    refine congrArg _ ((LinearEquiv.symm_apply_eq _).mpr ?_)
    refine hA.symm.trans ?_
    refine (congrArg _ hB).trans ?_
    refine Eq.trans ?_ (hC x).symm
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _).symm
  have h₂ : ((Y.cell i).faceOrientationEquiv u.val ⊤).symm r =
      PLCell.Iso.orientationEquiv ((Y.cell i).faceFaceIso s u) (t := ⊤)
        (Subtype.ext (PLCell.faceFaceIso_idxIso_apply_coe _ s u ⊤)) x := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (hD x).symm
    exact ((congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans
      (LinearEquiv.apply_symm_apply _ _)).symm
  refine (congrArg (PLCell.Iso.orientationEquiv
    (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s u))) (PLCell.Iso.idxIso _).map_top)
      h₁).trans ?_
  refine ((PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ _).trans
    (PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ x)).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr (Y.faceIso_faceIso i s u) _
    (OrderIso.map_top _)) x).trans ?_
  exact (PLCell.Iso.orientationEquiv_comp_apply _ _
    (Subtype.ext (PLCell.faceFaceIso_idxIso_apply_coe _ s u ⊤)) (OrderIso.map_top _) x).symm.trans
    (congrArg _ h₂.symm)

namespace Generator

/-- The map of a face of a face of a generator: for a stratum `u` of the face at `s` of the cell
of `g`, the map of the face of `g.face s hs` at the image of `u` under `Y.faceIso g.idx s` is
that of the face of `g` at `u.val`, through the isomorphism `eqToHom` of cells along
`SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
theorem face_face_map_apply {n : ℕ} (g : Y.Generator X (n + 2)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) (u : ((Y.cell g.idx).face s).Idx)
    (hu : (Y.cell (Y.faceIdx g.idx s)).dim ⊤ =
      (Y.cell (Y.faceIdx g.idx s)).dim ((Y.faceIso g.idx s).idxIso u) + 1)
    (ht : (Y.cell g.idx).dim u.val = n) (x : Y.cell (Y.faceIdx _ ((Y.faceIso g.idx s).idxIso u))) :
    ((g.face s hs).face ((Y.faceIso g.idx s).idxIso u) hu).map x =
      (g.faceAt u.val ht).map
        (ConcreteCategory.hom (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx g.idx s u))) x) := by
  dsimp only [face, faceAt, ContinuousMap.coe_mk]
  refine congrArg g.map ?_
  obtain ⟨y, rfl⟩ : ∃ y, Y.faceIso _ ((Y.faceIso g.idx s).idxIso u)
      (PLCell.Iso.face (Y.faceIso g.idx s) u y) = x :=
    ⟨inv (PLCell.Iso.face (Y.faceIso g.idx s) u) (inv (Y.faceIso _ _) x), by
      simp only [IsIso.inv_hom_id_apply]⟩
  have hy := ConcreteCategory.congr_hom (Y.faceIso_faceIso g.idx s u) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hy
  rw [IsIso.hom_inv_id_apply, PLCell.Iso.face_apply_coe, IsIso.hom_inv_id_apply, hy,
    IsIso.hom_inv_id_apply]
  exact (PLCell.faceFaceIso_apply_coe _ s u y).symm

end Generator

/-- The **face of a face** of a generator, with its coefficient: for a stratum `u` of
codimension one of the face at `s` of the cell of `g`, where `s` has codimension one, the summand
of the face of `g.face s hs` at the image of `u` under `Y.faceIso g.idx s`, through the composite
of the coefficients of both faces, is the summand of the face of `g` at `u.val`, through the
incidence maps from `⊤` to `s` and from `s` to `u.val` followed by
`SymplecticGeometry.MFSet.faceOrientationEquiv`. -/
theorem intChainsLof_face_face {n : ℕ} (g : Y.Generator X (n + 2)) (s : (Y.cell g.idx).Idx)
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) (u : ((Y.cell g.idx).face s).Idx)
    (hut : u.val < s) (hdim : (Y.cell g.idx).dim s = (Y.cell g.idx).dim u.val + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsLof ((g.face s hs).face ((Y.faceIso g.idx s).idxIso u)
        ((Y.dim_top_faceIdx g.idx s).trans
          (hdim.trans (congrArg (· + 1) (Y.dim_idxIso_faceIso g.idx s u).symm))))
      (Y.faceCoeff (Y.faceIdx g.idx s) ((Y.faceIso g.idx s).idxIso u)
        (by rw [dim_top_faceIdx, PLCell.Iso.dim_idxIso, PLCell.face_dim, hdim])
        (Y.faceCoeff g.idx s hs z)) =
      Y.intChainsLof (g.faceAt u.val (by have := g.dim_top; omega))
        (Y.faceOrientationEquiv g.idx u.val ((Y.cell g.idx).incidence hut hdim
          ((Y.cell g.idx).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs z))) :=
  (Y.intChainsLof_eq_of_idx_eq (Y.faceIdx_faceIdx g.idx s u)
    (Generator.face_face_map_apply g s hs u _ _) _).trans
    (congrArg _ (Y.orientationEquiv_faceCoeff_faceCoeff g.idx s hs u hut hdim z))

/-- The differential on the summand of the face of a generator `g` at a stratum `s` of
codimension one: the sum, over the strata `t < s` of codimension one in `s`, of the summands of
the faces of `g` at `t`, through the incidence maps from `⊤` to `s` and from `s` to `t` followed
by `SymplecticGeometry.MFSet.faceOrientationEquiv`. -/
theorem intDifferential_intChainsLof_face {n : ℕ} (g : Y.Generator X (n + 2))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intDifferential X n (Y.intChainsLof (g.face s hs) (Y.faceCoeff g.idx s hs z)) =
      ∑ᶠ t : {t : (Y.cell g.idx).Idx // t < s ∧ (Y.cell g.idx).dim s = (Y.cell g.idx).dim t + 1},
        Y.intChainsLof (g.faceAt t.val (by have := g.dim_top; have := t.property.2; omega))
          (Y.faceOrientationEquiv g.idx t.val ((Y.cell g.idx).incidence t.property.1
            t.property.2 ((Y.cell g.idx).incidence
              (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs z))) := by
  have hdim (t' : (Y.cell (Y.faceIdx g.idx s)).Idx) :
      (Y.cell (Y.faceIdx g.idx s)).dim t' =
        (Y.cell g.idx).dim ((Y.faceIso g.idx s).idxIso.symm t').val :=
    (congrArg _ (OrderIso.apply_symm_apply _ t').symm).trans (Y.dim_idxIso_faceIso _ _ _)
  have htop := Y.dim_top_faceIdx g.idx s
  -- The strata of codimension one of the cell of `g.face s` are those of the face at `s`.
  let e : {t : (Y.cell g.idx).Idx // t < s ∧
        (Y.cell g.idx).dim s = (Y.cell g.idx).dim t + 1} ≃
      {t' : (Y.cell (Y.faceIdx g.idx s)).Idx // (Y.cell (Y.faceIdx g.idx s)).dim ⊤ =
        (Y.cell (Y.faceIdx g.idx s)).dim t' + 1} :=
    { toFun t := ⟨(Y.faceIso g.idx s).idxIso ⟨t.val, t.property.1.le⟩,
        htop.trans (t.property.2.trans
          (congrArg (· + 1) (Y.dim_idxIso_faceIso _ _ ⟨t.val, t.property.1.le⟩).symm))⟩
      invFun t' := ⟨((Y.faceIso g.idx s).idxIso.symm t'.val).val,
        lt_of_le_of_ne ((Y.faceIso g.idx s).idxIso.symm t'.val).property fun h => by
          have h₁ := hdim t'.val; have := t'.property; rw [h] at h₁; omega,
        by have := hdim t'.val; have := t'.property; omega⟩
      left_inv t := Subtype.ext (congrArg (fun v : ((Y.cell g.idx).face s).Idx => v.val)
        ((Y.faceIso g.idx s).idxIso.symm_apply_apply ⟨t.val, t.property.1.le⟩))
      right_inv t' := Subtype.ext ((Y.faceIso g.idx s).idxIso.apply_symm_apply t'.val) }
  refine (intDifferential_intChainsLof _ _).trans <|
    (finsum_comp_equiv e).symm.trans (finsum_congr fun t => ?_)
  exact intChainsLof_face_face g s hs ⟨t.val, t.property.1.le⟩ t.property.1
    t.property.2 z

/-- The **differential squares to zero**: the composite of the differentials of the chains of an
MF-set over `ℤ`, from degree `n + 2` to degree `n`, vanishes. -/
theorem intDifferential_comp_intDifferential (n : ℕ) :
    Y.intDifferential X n ∘ₗ Y.intDifferential X (n + 1) = 0 := by
  refine intChains_hom_ext (M := Y.intChains X n) fun g => LinearMap.ext fun z => ?_
  rw [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of the cell of `g` lie below `⊤`.
  let e : {s : (Y.cell g.idx).Idx // s < ⊤ ∧ (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} :=
    Equiv.subtypeEquivRight fun s =>
      ⟨And.right, fun hs => ⟨lt_top_iff_ne_top.mpr (by rintro rfl; omega), hs⟩⟩
  refine (finsum_comp_equiv e).symm.trans <| (finsum_congr fun s =>
    Y.intDifferential_intChainsLof_face g (e s).val (e s).property z).trans ?_
  have hg := g.dim_top
  refine Eq.trans (finsum_congr fun s => finsum_congr fun t => ?_)
    ((Y.cell g.idx).finsum_finsum_incidence_comp_incidence (M := Y.intChains X n)
      (fun t ht => Y.intChainsLof (g.faceAt (n := n) t (by omega)) ∘ₗ
        (Y.faceOrientationEquiv g.idx t).toLinearMap) z)
  exact (LinearMap.comp_apply _ _ _).symm

end Differential

/-! ### The complex of chains -/

variable (Y X) in
/-- The **complex of chains** of an MF-set `Y` on a space `X` over `ℤ`: the `ℤ`-modules of
chains `SymplecticGeometry.MFSet.intChains`, with the differential
`SymplecticGeometry.MFSet.intDifferential` from degree `n + 1` to degree `n`. -/
@[expose]
def intChainComplex : ChainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (Y.intChains X n))
    (fun n => ModuleCat.ofHom (Y.intDifferential X n)) fun n => by
      rw [← ModuleCat.ofHom_comp, intDifferential_comp_intDifferential]
      rfl

/-- The module of the complex of chains in degree `n` is the module of chains of degree `n`. -/
theorem intChainComplex_X (n : ℕ) :
    (Y.intChainComplex X).X n = ModuleCat.of ℤ (Y.intChains X n) :=
  (rfl)

/-- The differential of the complex of chains from degree `n + 1` to degree `n` is
`SymplecticGeometry.MFSet.intDifferential`. -/
@[simp]
theorem intChainComplex_d (n : ℕ) :
    (Y.intChainComplex X).d (n + 1) n = ModuleCat.ofHom (Y.intDifferential X n) :=
  ChainComplex.of_d (fun n => ModuleCat.of ℤ (Y.intChains X n))
    (fun n => ModuleCat.ofHom (Y.intDifferential X n)) n

/-- The differential of the complex of chains on the summand of a generator `g`: the sum, over the
strata `s` of codimension one of its cell, of the inclusions of the summands of the faces of `g`
at `s` after their coefficients. -/
theorem intChainComplex_d_intChainsLof {n : ℕ} (g : Y.Generator X (n + 1))
    (z : (Y.cell g.idx).orientation ⊤) :
    ((Y.intChainComplex X).d (n + 1) n).hom (Y.intChainsLof g z) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        Y.intChainsLof (g.face s.val s.property) (Y.faceCoeff g.idx s.val s.property z) := by
  rw [intChainComplex_d]
  exact Y.intDifferential_intChainsLof g z
/-! ### The complex of chains over a commutative ring -/

section Chains

open scoped TensorProduct ChangeOfRings

universe w

variable {R : Type w} [CommRing R]

variable (Y X R) in
/-- The **complex of chains** of an MF-set `Y` on a space `X` with coefficients in a commutative
ring `R`: the complex of `ℤ`-modules `SymplecticGeometry.MFSet.intChainComplex` with its scalars
extended to `R`, so that in degree `n` it is `R ⊗[ℤ]` the direct sum, over the generators of
degree `n`, of the orientation modules of the greatest strata of their cells. -/
@[expose]
def chains : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  ((ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj (Y.intChainComplex X)

variable (Y X R) in
/-- `SymplecticGeometry.MFSet.chains` unfolded. -/
theorem chains_def : Y.chains X R =
    ((ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex _).obj
      (Y.intChainComplex X) :=
  (rfl)

variable (Y X R) in
/-- The module of chains over `R` in degree `n` is the module of chains over `ℤ` with its scalars
extended to `R`. -/
theorem chains_X (n : ℕ) :
    (Y.chains X R).X n =
      (ModuleCat.extendScalars (algebraMap ℤ R)).obj ((Y.intChainComplex X).X n) :=
  (rfl)

variable (Y X R) in
/-- The differential of the chains over `R` is that of the chains over `ℤ` with its scalars
extended to `R`. -/
theorem chains_d (i j : ℕ) :
    (Y.chains X R).d i j =
      (ModuleCat.extendScalars (algebraMap ℤ R)).map ((Y.intChainComplex X).d i j) :=
  (rfl)

variable (R) in
/-- The inclusion of the summand of a generator `g` into the chains over `R` of its degree: the
base change to `R` of `SymplecticGeometry.MFSet.intChainsLof`, an `R`-linear map from
`R ⊗[ℤ]` the orientation module of the greatest stratum of the cell of `g`. -/
def chainsLof {n : ℕ} (g : Y.Generator X n) :
    R ⊗[ℤ] (Y.cell g.idx).orientation ⊤ →ₗ[R] (Y.chains X R).X n :=
  (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of ℤ (Y.intChains X n))).inv.hom ∘ₗ
    (Y.intChainsLof g).baseChange R

variable (R) in
/-- `SymplecticGeometry.MFSet.chainsLof` unfolded: the base change of
`SymplecticGeometry.MFSet.intChainsLof`, followed by the identification of the tensor product
with the extension of scalars `ModuleCat.extendScalarsAlgebraMapIso`. -/
theorem chainsLof_def {n : ℕ} (g : Y.Generator X n) :
    chainsLof R g =
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of ℤ (Y.intChains X n))).inv.hom ∘ₗ
        (Y.intChainsLof g).baseChange R :=
  (rfl)

/-- The inclusion of the summand of a generator over `R` sends `r ⊗ z` to the element
`r ⊗ SymplecticGeometry.MFSet.intChainsLof g z` of the extension of scalars.

This is not a `simp` lemma: the `simp` normal form of an element of the summand of a generator is
`chainsLof R g x`. Mathlib's `simp` lemma `algebraMap_int_eq` would rewrite `algebraMap ℤ R` on
the right-hand side, in the instances of the tensor product too, after which no lemma stated with
`algebraMap ℤ R` applies to it; `SymplecticGeometry.MFSet.tmul_intChainsLof` sends that form back to
`chainsLof`. -/
theorem chainsLof_tmul {n : ℕ} (g : Y.Generator X n) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    chainsLof R g (r ⊗ₜ z) =
      (r ⊗ₜ[ℤ, algebraMap ℤ R] Y.intChainsLof g z : (Y.chains X R).X n) := by
  -- `chainsLof R g (r ⊗ z)` is, by its definition, the image of the base change of
  -- `intChainsLof g` under the inverse comparison, which Tau Ceti evaluates on `r ⊗ m`.
  exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (ModuleCat.of ℤ (Y.intChains X n)) r
    (Y.intChainsLof g z)

/-- The element `r ⊗ SymplecticGeometry.MFSet.intChainsLof g z` of the extension of scalars along
`Int.castRingHom R` is the image of `r ⊗ z` in the summand of `g`: this sends the `simp` normal
form of the right-hand side of `SymplecticGeometry.MFSet.chainsLof_tmul`, in which
`algebraMap_int_eq` has replaced `algebraMap ℤ R` by `Int.castRingHom R`, back to `chainsLof`. -/
@[simp]
theorem tmul_intChainsLof {n : ℕ} (g : Y.Generator X n) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    (r ⊗ₜ[ℤ, Int.castRingHom R] Y.intChainsLof g z :
        (ModuleCat.extendScalars (Int.castRingHom R)).obj ((Y.intChainComplex X).X n)) =
      chainsLof R g (r ⊗ₜ z) :=
  -- `algebraMap ℤ R` is `Int.castRingHom R` by definition (`algebraMap_int_eq` is `rfl`).
  (chainsLof_tmul g r z).symm

/-- Two morphisms out of the chains over `R` of degree `n` agree when they agree on the summand of
every generator. -/
@[ext]
theorem chains_hom_ext {M : ModuleCat.{max u v w} R} {n : ℕ} {φ ψ : (Y.chains X R).X n ⟶ M}
    (h : ∀ g : Y.Generator X n, φ.hom ∘ₗ chainsLof R g = ψ.hom ∘ₗ chainsLof R g) : φ = ψ := by
  refine (cancel_epi
    (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of ℤ (Y.intChains X n))).inv).mp
    (ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.curry_injective
      (LinearMap.ext fun r => ?_)))
  refine intChains_hom_ext (M := M) fun g => LinearMap.ext fun z => ?_
  exact LinearMap.congr_fun (h g) (r ⊗ₜ z)

/-- The differential of the chains over `R` on the summand of a generator `g`: it sends `x` to
the sum, over the strata `s` of codimension one of the cell of `g`, of the images of the base
change of `c` at `x` in the summands of the faces of `g` at `s`, where `c` is the coefficient
`SymplecticGeometry.MFSet.faceCoeff` of the face. -/
@[simp]
theorem chains_d_chainsLof {n : ℕ} (g : Y.Generator X (n + 1))
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    ((Y.chains X R).d (n + 1) n).hom (chainsLof R g x) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        chainsLof R (g.face s.val s.property)
          ((Y.faceCoeff g.idx s.val s.property).toLinearMap.baseChange R x) := by
  -- The strata of a cell are finitely many, so the strata of codimension one form a finite type.
  let := Fintype.ofFinite
    {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1}
  rw [finsum_eq_sum_of_fintype]
  -- Both sides are additive in `x`, so it suffices to compute them on `r ⊗ z`.
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    -- The sum of the two base changes is taken over the summand of `Y.faceIdx g.idx s`, which is
    -- that of the face only after unfolding `Generator.face`, so `rw` cannot find the second
    -- `map_add`; `exact` unifies up to that unfolding.
    exact Finset.sum_congr rfl fun s _ => by rw [map_add]; exact (map_add _ _ _).symm
  | tmul r z =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
    -- The extension of scalars of the differential over `ℤ` is its base change.
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := R)
        (ModuleCat.ofHom (Y.intDifferential X n) :
          ModuleCat.of ℤ (Y.intChains X (n + 1)) ⟶ ModuleCat.of ℤ (Y.intChains X n))))
      (r ⊗ₜ Y.intChainsLof g z)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.baseChange_tmul, ModuleCat.hom_ofHom,
      intDifferential_intChainsLof, finsum_eq_sum_of_fintype, TensorProduct.tmul_sum,
      map_sum] at h
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul] at h
    rw [chainsLof_tmul, chains_d, intChainComplex_d]
    refine h.symm.trans ?_
    -- The face `g.face s _` has index `Y.faceIdx g.idx s` by definition, which is what lets
    -- `chainsLof_tmul` at that face match the summand typed over `Y.faceIdx g.idx s`.
    exact Finset.sum_congr rfl fun s _ =>
      (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ r _).trans
        (chainsLof_tmul (R := R) _ r _).symm

/-- The differential of the chains over `R` on the summand of a generator `g`: it sends `r ⊗ z`
to the sum, over the strata `s` of codimension one of the cell of `g`, of the images of
`r ⊗ c z` in the summands of the faces of `g` at `s`, where `c` is the coefficient
`SymplecticGeometry.MFSet.faceCoeff` of the face.

This is `SymplecticGeometry.MFSet.chains_d_chainsLof` at a pure tensor, and a `simp` lemma of its
own: after that lemma and `LinearMap.baseChange_tmul`, the term `r ⊗ c z` is typed over the
orientation module of the cell of `Y.faceIdx g.idx s`, which is the summand of the face only after
unfolding `SymplecticGeometry.MFSet.Generator.face`, so `simp` does not reach this form.
Its priority is high so that `simp` tries it before the general lemma on a pure tensor. -/
@[simp high]
theorem chains_d_chainsLof_tmul {n : ℕ} (g : Y.Generator X (n + 1)) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((Y.chains X R).d (n + 1) n).hom (chainsLof R g (r ⊗ₜ z)) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        chainsLof R (g.face s.val s.property) (r ⊗ₜ Y.faceCoeff g.idx s.val s.property z) :=
  (chains_d_chainsLof g (r ⊗ₜ z)).trans
    (finsum_congr fun _ => congrArg (chainsLof R _) (LinearMap.baseChange_tmul _ r z))

/-- The inclusions over `R` of the summands of two generators `g` and `g'` with equal indices,
whose maps agree through the isomorphism `eqToHom` of cells along that equality, differ by the
base change of the transport of orientations `PLCell.Iso.orientationEquiv` along that
isomorphism. -/
theorem chainsLof_eq_of_idx_eq {n : ℕ} {g g' : Y.Generator X n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.map x = g'.map (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x)) :
    chainsLof R g = chainsLof R g' ∘ₗ
      (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hidx) : Y.cell g.idx ⟶ _)
        (PLCell.Iso.idxIso _).map_top).toLinearMap.baseChange R :=
  TensorProduct.AlgebraTensorModule.ext fun r z =>
    congrArg (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of ℤ (Y.intChains X n))).inv.hom
      (congrArg (r ⊗ₜ[ℤ] ·) (Y.intChainsLof_eq_of_idx_eq hidx hmap z))

end Chains

/-! ### Functoriality in the space -/

section Functoriality

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X'']

open scoped Classical in
/-- The map of chains over `ℤ` of degree `n` induced by a continuous map `f : X → X'`: it sends
the summand of a generator identically to the summand of its image under `f`. -/
def intChainsMap (f : C(X, X')) (n : ℕ) : Y.intChains X n →ₗ[ℤ] Y.intChains X' n :=
  DirectSum.toModule ℤ (Y.Generator X n) (Y.intChains X' n) fun g =>
    Y.intChainsLof (g.postcomp f)

/-- The map of chains induced by a continuous map `f` sends the summand of a generator
identically to the summand of its image under `f`. -/
@[simp]
theorem intChainsMap_intChainsLof (f : C(X, X')) {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsMap f n (Y.intChainsLof g z) = Y.intChainsLof (g.postcomp f) z := by
  classical
  rw [intChainsMap, intChainsLof_def, DirectSum.toModule_lof]

/-- The map of chains induced by the identity is the identity. -/
@[simp]
theorem intChainsMap_id (n : ℕ) :
    Y.intChainsMap (ContinuousMap.id X) n = LinearMap.id :=
  intChains_hom_ext (M := Y.intChains X n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, intChainsMap_intChainsLof, LinearMap.id_comp]
    -- The image of `g` under the identity is `g` itself, by definition.
    rfl

/-- The map of chains induced by a composite is the composite of the maps of chains. -/
theorem intChainsMap_comp (f : C(X, X')) (f' : C(X', X'')) (n : ℕ) :
    Y.intChainsMap (f'.comp f) n = Y.intChainsMap f' n ∘ₗ Y.intChainsMap f n :=
  intChains_hom_ext (M := Y.intChains X'' n) fun g => LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      intChainsMap_intChainsLof, intChainsMap_intChainsLof, intChainsMap_intChainsLof]
    -- The image of `g` under `f'.comp f` is its image under `f` and then `f'`, by definition.
    rfl

/-- The maps of chains induced by a continuous map commute with the differential, since taking
the faces of a generator commutes with its image under the map. -/
theorem intDifferential_comp_intChainsMap (f : C(X, X')) (n : ℕ) :
    Y.intDifferential X' n ∘ₗ Y.intChainsMap f (n + 1) =
      Y.intChainsMap f n ∘ₗ Y.intDifferential X n := by
  refine intChains_hom_ext (M := Y.intChains X' n) fun g => LinearMap.ext fun z => ?_
  -- The strata of a cell are finitely many, so the strata of codimension one form a finite type.
  let := Fintype.ofFinite
    {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1}
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsMap_intChainsLof]
  refine (intDifferential_intChainsLof (g.postcomp f) z).trans ?_
  rw [intDifferential_intChainsLof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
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
def intChainComplexMap (f : C(X, X')) : Y.intChainComplex X ⟶ Y.intChainComplex X' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (Y.intChainsMap f n)) fun n => by
    rw [intChainComplex_d, intChainComplex_d]
    exact (ModuleCat.ofHom_comp _ _).symm.trans <|
      (congrArg ModuleCat.ofHom (intDifferential_comp_intChainsMap f n)).trans
        (ModuleCat.ofHom_comp _ _)

/-- The map of complexes of chains over `ℤ` induced by `f` is, in degree `n`,
`SymplecticGeometry.MFSet.intChainsMap`. -/
@[simp]
theorem intChainComplexMap_f (f : C(X, X')) (n : ℕ) :
    (Y.intChainComplexMap f).f n = ModuleCat.ofHom (Y.intChainsMap f n) :=
  (rfl)

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by the identity is the identity. -/
@[simp]
theorem intChainComplexMap_id : Y.intChainComplexMap (ContinuousMap.id X) = 𝟙 _ := by
  ext n : 1
  rw [intChainComplexMap_f, HomologicalComplex.id_f, intChainsMap_id]
  -- This is `ModuleCat.ofHom_id`, which does not unify syntactically here: the objects of
  -- `intChainComplex` and the instances of `intChains` match its own only up to unfolding.
  rfl

variable (Y) in
/-- The map of complexes of chains over `ℤ` induced by a composite is the composite of the maps of
complexes. -/
theorem intChainComplexMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    Y.intChainComplexMap (f'.comp f) = Y.intChainComplexMap f ≫ Y.intChainComplexMap f' := by
  ext n : 1
  rw [intChainComplexMap_f, HomologicalComplex.comp_f, intChainComplexMap_f,
    intChainComplexMap_f, intChainsMap_comp]
  -- This is `ModuleCat.ofHom_comp`, which does not unify syntactically here: the objects of
  -- `intChainComplex` and the instances of `intChains` match its own only up to unfolding.
  rfl

section Chains

open scoped TensorProduct ChangeOfRings

universe w

variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f : X → X'`: the extension of scalars
to `R` of `SymplecticGeometry.MFSet.intChainComplexMap`. -/
@[expose]
def chainsMap (f : C(X, X')) : Y.chains X R ⟶ Y.chains X' R :=
  ((ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
    (Y.intChainComplexMap f)

variable (R) in
/-- `SymplecticGeometry.MFSet.chainsMap` unfolded. -/
theorem chainsMap_def (f : C(X, X')) :
    chainsMap (Y := Y) R f =
      ((ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex _).map
        (Y.intChainComplexMap f) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by `f`, in degree `n`, is the extension of scalars of
`SymplecticGeometry.MFSet.intChainsMap`. -/
theorem chainsMap_f (f : C(X, X')) (n : ℕ) :
    (chainsMap (Y := Y) R f).f n =
      (ModuleCat.extendScalars (algebraMap ℤ R)).map (ModuleCat.ofHom (Y.intChainsMap f n)) :=
  (rfl)

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` sends the summand of a generator
`g` identically to the summand of its image under `f`. -/
theorem chainsMap_f_chainsLof (f : C(X, X')) {n : ℕ} (g : Y.Generator X n) :
    ((chainsMap R f).f n).hom ∘ₗ chainsLof R g = chainsLof R (g.postcomp f) := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, chainsLof_tmul, chainsLof_tmul, chainsMap_f]
  exact (ModuleCat.ExtendScalars.map_tmul _ _ r _).trans
    (congrArg (r ⊗ₜ[ℤ, algebraMap ℤ R] ·) (intChainsMap_intChainsLof f g z))

variable (R) in
/-- The map of chains over `R` induced by a continuous map `f` sends an element of the summand of
a generator `g` to the same element of the summand of its image under `f`. -/
@[simp]
theorem chainsMap_f_chainsLof_apply (f : C(X, X')) {n : ℕ} (g : Y.Generator X n)
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    ((chainsMap R f).f n).hom (chainsLof R g x) = chainsLof R (g.postcomp f) x :=
  LinearMap.congr_fun (chainsMap_f_chainsLof R f g) x

variable (R) in
/-- The map of chains over `R` induced by the identity is the identity. -/
@[simp]
theorem chainsMap_id : chainsMap (Y := Y) R (ContinuousMap.id X) = 𝟙 _ := by
  rw [chainsMap_def, intChainComplexMap_id, CategoryTheory.Functor.map_id]
  -- The chains over `R` are by definition (`chains_def`) the image of the chains over `ℤ`.
  rfl

variable (R) in
/-- The map of chains over `R` induced by a composite is the composite of the maps of chains. -/
theorem chainsMap_comp (f : C(X, X')) (f' : C(X', X'')) :
    chainsMap (Y := Y) R (f'.comp f) = chainsMap R f ≫ chainsMap R f' := by
  rw [chainsMap_def, intChainComplexMap_comp, CategoryTheory.Functor.map_comp]
  -- The chains over `R` are by definition (`chains_def`) the image of the chains over `ℤ`.
  rfl

variable (Y R) in
/-- The **chains over `R` of an MF-set `Y`, as a functor of the space**: it sends a space `X` to
the chains `Y.chains X R`, and a continuous map `f` to `SymplecticGeometry.MFSet.chainsMap R f`,
which sends the summand of each generator identically to the summand of its image under `f`.

It is reducible so that `(chainsFunctor Y R).obj X` is seen as `Y.chains X R` in the implicit
arguments left by `chainsFunctor_map`, where the lemmas about `SymplecticGeometry.MFSet.chainsMap`,
such as `SymplecticGeometry.MFSet.chainsMap_f_chainsLof_apply`, then apply. -/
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
