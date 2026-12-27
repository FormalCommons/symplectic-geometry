/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Topology.ContinuousMap.Basic
public import SymplecticGeometry.Algebra.Category.ModuleCat.BaseChange
public import SymplecticGeometry.Algebra.DirectSum.Submodule
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face

/-!
# Chains of an MF-set: generators, faces and the differential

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
coefficients in `R`, `SymplecticGeometry.MFSet.chains`, is its base change: in degree `n` it is
`R ⊗[ℤ]` the chains over `ℤ`, and its differential is the base change of the differential over
`ℤ`, so that it is the image of the complex over `ℤ` under the functor `ModuleCat.baseChange`
(`SymplecticGeometry.MFSet.chains_eq_mapHomologicalComplex`). Its summand of a generator is
`R ⊗[ℤ]` the orientation module (`SymplecticGeometry.MFSet.chainsLof`).

The functoriality of the chains in continuous maps of the space is in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`, and their functoriality in
morphisms of MF-sets in `SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward`.

## Main definitions

* `SymplecticGeometry.MFSet.Generator`: a generator of the chains of degree `n`.
* `SymplecticGeometry.MFSet.Generator.face`: the face of a generator at a stratum of codimension
  one.
* `SymplecticGeometry.MFSet.Generator.cast`: a generator read in another degree along an equality
  of degrees.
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
* `SymplecticGeometry.MFSet.intChainComplexD`: the differential of the complex of chains over `ℤ`,
  between any two degrees.
* `SymplecticGeometry.MFSet.intChainComplex`: the complex of `ℤ`-modules of chains.
* `SymplecticGeometry.MFSet.intChainComplexHom`: the map of complexes of chains over `ℤ` given by
  linear maps of chains that commute with the differentials.
* `SymplecticGeometry.MFSet.chains`: the complex of chains with coefficients in a commutative
  ring `R`.
* `SymplecticGeometry.MFSet.chainsLof`: the inclusion over `R` of the summand of a generator.
* `SymplecticGeometry.MFSet.chainsD`: the differential of the complex of chains over `R`,
  between any two degrees.

## Main results

* `SymplecticGeometry.MFSet.Generator.ext`: generators are equal when their indices agree and
  their maps agree through the isomorphism `eqToHom` of cells along that equality.
* `SymplecticGeometry.MFSet.Generator.faceAt_top`: the face of a generator at the greatest stratum
  of its cell is the generator.
* `SymplecticGeometry.MFSet.intChainsLof_faceAt_top`: the same, for the chains, on the transport
  of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` at the greatest stratum.
* `SymplecticGeometry.MFSet.intDifferential_intChainsLof`: the differential on the summand of a
  generator is the sum of the summands of its faces through their coefficients.
* `SymplecticGeometry.MFSet.intChainsLof_eq_of_eq`: the inclusions of the summands of two
  equal generators differ by the transport of orientations along the isomorphism `eqToHom` of
  their cells.
* `SymplecticGeometry.MFSet.intChainsLof_eq_of_idx_eq`: the same, for generators shown equal by
  `SymplecticGeometry.MFSet.Generator.ext` from their indices and maps.
* `SymplecticGeometry.MFSet.Generator.face_face_map_apply`,
  `SymplecticGeometry.MFSet.orientationEquiv_faceCoeff_faceCoeff`,
  `SymplecticGeometry.MFSet.intChainsLof_face_face`: a face of a face of a generator is a face of
  the generator, with the composite of the incidence maps as coefficient.
* `SymplecticGeometry.MFSet.intDifferential_comp_intDifferential`: the differential squares to
  zero; `SymplecticGeometry.MFSet.intDifferential_intDifferential` and
  `SymplecticGeometry.MFSet.ofHom_intDifferential_comp_ofHom_intDifferential` state the same
  applied to a chain and as morphisms of `ℤ`-modules, for `simp`.
* `SymplecticGeometry.MFSet.intChainComplex_d_intChainsLof`: the differential of the complex of
  chains on the summand of a generator.
* `SymplecticGeometry.MFSet.chains_hom_ext`: morphisms out of the chains over `R` agree when they
  agree on the summand of every generator.
* `SymplecticGeometry.MFSet.chains_d_chainsLof`,
  `SymplecticGeometry.MFSet.chains_d_chainsLof_tmul`: the differential of the chains over `R` on
  the summand of a generator.
* `SymplecticGeometry.MFSet.chains_d_apply`: the differential of the chains over `R` is the base
  change of the differential over `ℤ`.
* `SymplecticGeometry.MFSet.chainsLof_eq_of_idx_eq`: the inclusions over `R` of the summands of
  two equal generators differ by the base change of the transport of orientations.

## Implementation notes

`SymplecticGeometry.MFSet.intChainComplex` is reducible, and its module in degree `n` is
`ModuleCat.of ℤ (Y.intChains X n)` itself, so that `simp` and `rw` see the elements and the
morphisms of its modules as chains, and apply lemmas such as `map_add` and `ModuleCat.hom_ofHom` to
them. Its differential is the separate definition `SymplecticGeometry.MFSet.intChainComplexD`, so
that unfolding the complex leaves a head symbol that carries the complex's own `simp` lemmas:
`SymplecticGeometry.MFSet.intChainComplexD_succ`;
`SymplecticGeometry.MFSet.intChainComplexD_comp_intChainComplexD`, which takes the place of
`HomologicalComplex.d_comp_d` once `simp` has unfolded the complex; and
`SymplecticGeometry.MFSet.intChainComplexD_eq_zero`, which takes the place of
`HomologicalComplex.shape` there, with the same hypothesis. The complex over `R` is
built in the same way, with modules `ModuleCat.of R (R ⊗[ℤ] Y.intChains X n)` and the separate
differential `SymplecticGeometry.MFSet.chainsD`, and not as the image of the complex over `ℤ`
under Mathlib's `ModuleCat.extendScalars (algebraMap ℤ R)`: the tensor product of that functor
is taken over another `ℤ`-module structure on `R`, so its modules are `R ⊗[ℤ]` the chains only up
to an isomorphism.

Before `simp` looks for a lemma on an application `φ.hom x` of a morphism `φ` of these modules,
it reduces the module `↑(ModuleCat.of R M)` in the type of `φ.hom` to `M`, so it does not find a
lemma stated on `φ.hom x` with that type unreduced. The lemmas on elements are therefore stated
on linear maps between the modules `R ⊗[ℤ] Y.intChains X n`: the codomain of
`SymplecticGeometry.MFSet.chainsLof` is that module, the maps of complexes are given by `simp`
lemmas as `ModuleCat.ofHom` of a base change (`SymplecticGeometry.MFSet.chainsMap_f`), and the
lemmas on their elements are stated on those base changes
(`SymplecticGeometry.MFSet.baseChange_intChainsMap_chainsLof`).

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

/-- A generator of degree `m`, read as a generator of degree `n` along an equality `m = n`: it has
the same index and the same map.

The body is exposed and `implicit_reducible`, so that the index of the cast generator is that of
the generator when implicit arguments are unified, as for the summand of its chains. -/
@[expose, implicit_reducible]
def cast {m n : ℕ} (h : m = n) (g : Y.Generator X m) : Y.Generator X n where
  idx := g.idx
  dim_top := g.dim_top.trans h
  map := g.map

/-- The index of a cast generator is the index of the generator. -/
@[simp]
theorem cast_idx {m n : ℕ} (h : m = n) (g : Y.Generator X m) : (g.cast h).idx = g.idx :=
  (rfl)

/-- The map of a cast generator is the map of the generator. -/
@[simp]
theorem cast_map_apply {m n : ℕ} (h : m = n) (g : Y.Generator X m) (x : Y.cell g.idx) :
    (g.cast h).map x = g.map x :=
  (rfl)

/-- Casting a generator along `rfl` does not change it. -/
@[simp]
theorem cast_rfl {n : ℕ} (g : Y.Generator X n) : g.cast rfl = g :=
  (rfl)

end Generator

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

/-- `SymplecticGeometry.MFSet.faceOrientationEquiv` evaluated: the inverse of the transport of
orientations from the face of `Y.cell i` at `t`, then the transport of orientations along the face
identification `Y.faceIso i t`. -/
theorem faceOrientationEquiv_apply (i : Y.ι) (t : (Y.cell i).Idx)
    (z : (Y.cell i).orientation t) :
    Y.faceOrientationEquiv i t z = (Y.faceIso i t).orientationEquiv
      (Y.faceIso i t).idxIso.map_top (((Y.cell i).faceOrientationEquiv t ⊤).symm z) := by
  rw [faceOrientationEquiv_def]
  exact LinearEquiv.trans_apply _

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

/-- `SymplecticGeometry.MFSet.faceCoeff` evaluated: the incidence map from `⊤` to `s`, then the
inverse of the transport of orientations from the face of `Y.cell i` at `s`, then the transport
of orientations along the face identification `Y.faceIso i s`. -/
theorem faceCoeff_apply (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (hsl : s < ⊤)
    (z : (Y.cell i).orientation ⊤) :
    Y.faceCoeff i s hs z = PLCell.Iso.orientationEquiv (Y.faceIso i s)
      (Y.faceIso i s).idxIso.map_top
      (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z)) := by
  rw [faceCoeff_def, faceOrientationEquiv_def]
  exact (LinearEquiv.trans_apply _).trans (LinearEquiv.trans_apply _)

/-- The inverse of the face identification of `Y` at the greatest stratum of `Y.cell i`, followed
by the inclusion of the face, is the isomorphism `eqToHom` of cells along
`SymplecticGeometry.MFSet.faceIdx_top`, by the first axiom of an MF-set. -/
theorem inv_faceIso_top_apply_coe (i : Y.ι) (y : Y.cell (Y.faceIdx i ⊤)) :
    (inv (Y.faceIso i ⊤) y).val =
      ConcreteCategory.hom (eqToHom (congrArg Y.cell (Y.faceIdx_top i))) y := by
  rw [Y.faceIso_top, IsIso.inv_comp, inv_eqToHom, ConcreteCategory.comp_apply,
    PLCell.inv_faceTopIso_apply_coe]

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

/-- The face of a generator at the greatest stratum of its cell is the generator itself, by the
first axiom of an MF-set (`SymplecticGeometry.MFSet.faceIso_top`). -/
@[simp]
theorem faceAt_top {n : ℕ} (g : Y.Generator X n) (ht : (Y.cell g.idx).dim ⊤ = n) :
    g.faceAt ⊤ ht = g :=
  -- `x` lies in the cell of `(g.faceAt ⊤ ht).idx`, which is `Y.faceIdx g.idx ⊤` by definition.
  Generator.ext ((faceAt_idx g ⊤ ht).trans (Y.faceIdx_top g.idx)) fun x =>
    (faceAt_map_apply g ⊤ ht x).trans (congrArg g.map (inv_faceIso_top_apply_coe g.idx x))

/-- The face of a cast generator is the face of the generator. -/
@[simp]
theorem faceAt_cast {m m' n : ℕ} (h : m = m') (g : Y.Generator X m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) : (g.cast h).faceAt t ht = g.faceAt t ht :=
  (rfl)

/-- A cast of the face of a generator at `t` is its face at `t` in the other degree. -/
@[simp]
theorem cast_faceAt {m n n' : ℕ} (g : Y.Generator X m) (t : (Y.cell g.idx).Idx)
    (ht : (Y.cell g.idx).dim t = n) (h : n = n') :
    (g.faceAt t ht).cast h = g.faceAt t (ht.trans h) :=
  (rfl)

/-- A stratum of codimension one of the cell of a generator of degree `p` has dimension
`p - 1`. -/
theorem dim_eq_sub_one_of_codimOne {p : ℕ} (g : Y.Generator X p) {s : (Y.cell g.idx).Idx}
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) : (Y.cell g.idx).dim s = p - 1 := by
  have := g.dim_top
  omega

/-- If the cell of a generator of degree `p` has a stratum of codimension one, and
`p + q = n + 1`, then `p - 1 + q = n`: the degree of the product of its face at that stratum with
a generator of degree `q`. -/
theorem sub_one_add_eq_of_codimOne {p q n : ℕ} (g : Y.Generator X p) {s : (Y.cell g.idx).Idx}
    (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) (h : p + q = n + 1) :
    p - 1 + q = n := by
  have := g.dim_top
  omega

/-- If the cell of a generator of degree `q` has a stratum of codimension one, and
`p + q = n + 1`, then `p + (q - 1) = n`: the degree of the product of a generator of degree `p`
with its face at that stratum. -/
theorem add_sub_one_eq_of_codimOne {p q n : ℕ} (g : Y.Generator X q) {t : (Y.cell g.idx).Idx}
    (ht : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim t + 1) (h : p + q = n + 1) :
    p + (q - 1) = n := by
  have := g.dim_top
  omega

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

-- The differential sums over the strata of codimension one of a cell, here and in the section on
-- chains with coefficients; this makes them a `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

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
  rw [intDifferential, intChainsLof_def, DirectSum.toModule_lof, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun s _ => LinearMap.comp_apply ..

/-- The inclusions of the summands of two equal generators differ by the transport of
orientations along the isomorphism `eqToHom` of their cells. -/
theorem intChainsLof_eq_of_eq {n : ℕ} {g g' : Y.Generator X n} (h : g = g')
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsLof g z =
      Y.intChainsLof g'
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg (fun g => Y.cell g.idx) h))
          (PLCell.Iso.idxIso _).map_top z) := by
  subst h
  simp

/-- The inclusions of the summands of two equal generators agree on heterogeneously equal
orientations. Where the indices of the two generators agree by definition, `hz` is `HEq.rfl`, and
this replaces `SymplecticGeometry.MFSet.intChainsLof_eq_of_eq` followed by the transport along an
`eqToHom` that is the identity. -/
theorem intChainsLof_congr {n : ℕ} {g g' : Y.Generator X n} (h : g = g')
    {z : (Y.cell g.idx).orientation ⊤} {z' : (Y.cell g'.idx).orientation ⊤} (hz : z ≍ z') :
    Y.intChainsLof g z = Y.intChainsLof g' z' := by
  subst h
  rw [eq_of_heq hz]

/-- The inclusions of the summands of two generators `g` and `g'` with equal indices, whose maps
agree through the isomorphism `eqToHom` of cells along that equality, differ by the transport of
orientations `PLCell.Iso.orientationEquiv` along that isomorphism. -/
theorem intChainsLof_eq_of_idx_eq {n : ℕ} {g g' : Y.Generator X n} (hidx : g.idx = g'.idx)
    (hmap : ∀ x, g.map x = g'.map (ConcreteCategory.hom (eqToHom (congrArg Y.cell hidx)) x))
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsLof g z =
      Y.intChainsLof g'
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hidx) : Y.cell g.idx ⟶ _)
          (PLCell.Iso.idxIso _).map_top z) :=
  intChainsLof_eq_of_eq (Generator.ext hidx hmap) z

/-- The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` at the greatest
stratum of `Y.cell i`, followed by the transport along the isomorphism `eqToHom` of cells along
`SymplecticGeometry.MFSet.faceIdx_top`, is the identity. -/
@[simp]
theorem orientationEquiv_eqToHom_faceOrientationEquiv_top (i : Y.ι)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell (Y.faceIdx_top i)))
        (PLCell.Iso.idxIso _).map_top (Y.faceOrientationEquiv i ⊤ z) = z := by
  have he : Y.faceIso i ⊤ ≫ eqToHom (congrArg Y.cell (Y.faceIdx_top i)) =
      (Y.cell i).faceTopIso := by
    simp
  rw [faceOrientationEquiv_apply, PLCell.Iso.orientationEquiv_comp_apply]
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr he _
    ((Y.cell i).faceTopIso_idxIso_apply ⊤)) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.orientationEquiv_faceTopIso (Y.cell i) ⊤) _).trans ?_
  exact LinearEquiv.apply_symm_apply _ z

/-- The face of a generator at the greatest stratum of its cell, on the transport of an
orientation `z` by `SymplecticGeometry.MFSet.faceOrientationEquiv`, gives the same chain as the
generator on `z`. -/
theorem intChainsLof_faceAt_top {n : ℕ} (g : Y.Generator X n) (ht : (Y.cell g.idx).dim ⊤ = n)
    (z : (Y.cell g.idx).orientation ⊤) :
    Y.intChainsLof (g.faceAt ⊤ ht) (Y.faceOrientationEquiv g.idx ⊤ z) = Y.intChainsLof g z :=
  (intChainsLof_eq_of_eq (Generator.faceAt_top g ht) _).trans
    (congrArg _ (orientationEquiv_eqToHom_faceOrientationEquiv_top g.idx z))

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
@[simp]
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

/-- The differential squares to zero, applied to a chain `x` of degree `n + 2`. -/
@[simp]
theorem intDifferential_intDifferential (n : ℕ) (x : Y.intChains X (n + 2)) :
    Y.intDifferential X n (Y.intDifferential X (n + 1) x) = 0 :=
  LinearMap.congr_fun (Y.intDifferential_comp_intDifferential n) x

/-- The differential squares to zero, as a composite of morphisms of `ℤ`-modules. -/
@[reassoc (attr := simp)]
theorem ofHom_intDifferential_comp_ofHom_intDifferential (n : ℕ) :
    ModuleCat.ofHom (Y.intDifferential X (n + 1)) ≫ ModuleCat.ofHom (Y.intDifferential X n) =
      0 := by
  rw [← ModuleCat.ofHom_comp, intDifferential_comp_intDifferential, ModuleCat.ofHom_zero]

end Differential

/-! ### The complex of chains -/

variable (Y X) in
/-- The differential of the complex of chains `SymplecticGeometry.MFSet.intChainComplex` from
degree `i` to degree `j`: `SymplecticGeometry.MFSet.intDifferential` when `i = j + 1`, and zero
otherwise. It is a definition of its own, and not a field of that complex, so that `simp` and `rw`
see it as one term after they unfold the complex. -/
def intChainComplexD (i j : ℕ) :
    ModuleCat.of ℤ (Y.intChains X i) ⟶ ModuleCat.of ℤ (Y.intChains X j) :=
  (ChainComplex.of (fun n => ModuleCat.of ℤ (Y.intChains X n))
    (fun n => ModuleCat.ofHom (Y.intDifferential X n))
    Y.ofHom_intDifferential_comp_ofHom_intDifferential).d i j

/-- `SymplecticGeometry.MFSet.intChainComplexD` from degree `n + 1` to degree `n` is
`SymplecticGeometry.MFSet.intDifferential`. -/
@[simp]
theorem intChainComplexD_succ (n : ℕ) :
    Y.intChainComplexD X (n + 1) n = ModuleCat.ofHom (Y.intDifferential X n) :=
  ChainComplex.of_d (fun n => ModuleCat.of ℤ (Y.intChains X n))
    (fun n => ModuleCat.ofHom (Y.intDifferential X n)) n

/-- `SymplecticGeometry.MFSet.intChainComplexD` is zero between degrees `i` and `j` that
`ComplexShape.down ℕ` does not relate, that is, unless `i = j + 1`. -/
theorem intChainComplexD_eq_zero {i j : ℕ} (h : ¬ (ComplexShape.down ℕ).Rel i j) :
    Y.intChainComplexD X i j = 0 := by
  unfold intChainComplexD
  exact HomologicalComplex.shape _ _ _ h

variable (Y X) in
/-- The **complex of chains** of an MF-set `Y` on a space `X` over `ℤ`: the `ℤ`-modules of
chains `SymplecticGeometry.MFSet.intChains`, with the differential
`SymplecticGeometry.MFSet.intDifferential` from degree `n + 1` to degree `n`.

It is reducible, and gives its modules as `ModuleCat.of ℤ (Y.intChains X n)`, so that `simp` and
`rw` with lemmas about the chains, such as `map_add` or `ModuleCat.hom_ofHom`, apply to the
elements and morphisms of its modules. -/
abbrev intChainComplex : ChainComplex (ModuleCat.{max u v} ℤ) ℕ where
  X n := ModuleCat.of ℤ (Y.intChains X n)
  d := Y.intChainComplexD X
  shape _ _ h := intChainComplexD_eq_zero h
  d_comp_d' := by
    rintro _ _ k rfl rfl
    rw [intChainComplexD_succ, intChainComplexD_succ,
      ofHom_intDifferential_comp_ofHom_intDifferential]

/-- Two consecutive differentials `SymplecticGeometry.MFSet.intChainComplexD` compose to zero. -/
@[reassoc (attr := simp)]
theorem intChainComplexD_comp_intChainComplexD (i j k : ℕ) :
    Y.intChainComplexD X i j ≫ Y.intChainComplexD X j k = 0 :=
  (Y.intChainComplex X).d_comp_d i j k

/-- The module of the complex of chains in degree `n` is the module of chains of degree `n`. -/
theorem intChainComplex_X (n : ℕ) :
    (Y.intChainComplex X).X n = ModuleCat.of ℤ (Y.intChains X n) :=
  (rfl)

/-- The differential of the complex of chains from degree `n + 1` to degree `n` is
`SymplecticGeometry.MFSet.intDifferential`. -/
theorem intChainComplex_d (n : ℕ) :
    (Y.intChainComplex X).d (n + 1) n = ModuleCat.ofHom (Y.intDifferential X n) :=
  intChainComplexD_succ n

section Hom

variable {Z : MFSet.{u}} {X' : Type v} [TopologicalSpace X']

/-- The map of complexes of chains over `ℤ` given in each degree `n` by a linear map
`φ n : Y.intChains X n →ₗ[ℤ] Z.intChains X' n` that commutes with the differentials
`SymplecticGeometry.MFSet.intDifferential`. -/
def intChainComplexHom (φ : ∀ n, Y.intChains X n →ₗ[ℤ] Z.intChains X' n)
    (hφ : ∀ n, Z.intDifferential X' n ∘ₗ φ (n + 1) = φ n ∘ₗ Y.intDifferential X n) :
    Y.intChainComplex X ⟶ Z.intChainComplex X' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (φ n)) fun n => by
    rw [intChainComplex_d, intChainComplex_d, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      hφ]

/-- The map of complexes `SymplecticGeometry.MFSet.intChainComplexHom` is, in degree `n`, the
linear map `φ n`. -/
@[simp]
theorem intChainComplexHom_f (φ : ∀ n, Y.intChains X n →ₗ[ℤ] Z.intChains X' n)
    (hφ : ∀ n, Z.intDifferential X' n ∘ₗ φ (n + 1) = φ n ∘ₗ Y.intDifferential X n) (n : ℕ) :
    (intChainComplexHom φ hφ).f n = ModuleCat.ofHom (φ n) :=
  (rfl)

variable (Y X) in
/-- The map of complexes `SymplecticGeometry.MFSet.intChainComplexHom` given in each degree by the
identity is the identity. -/
@[simp]
theorem intChainComplexHom_id :
    intChainComplexHom (fun n => LinearMap.id) (fun n => by
      rw [LinearMap.comp_id, LinearMap.id_comp]) = 𝟙 (Y.intChainComplex X) := by
  ext n : 1
  rw [intChainComplexHom_f, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- The composite of the maps of complexes `SymplecticGeometry.MFSet.intChainComplexHom` given by
`φ` and by `ψ` is the map of complexes given in each degree `n` by `ψ n ∘ₗ φ n`. -/
@[reassoc]
theorem intChainComplexHom_comp {W : MFSet.{u}} {X'' : Type v} [TopologicalSpace X'']
    (φ : ∀ n, Y.intChains X n →ₗ[ℤ] Z.intChains X' n)
    (hφ : ∀ n, Z.intDifferential X' n ∘ₗ φ (n + 1) = φ n ∘ₗ Y.intDifferential X n)
    (ψ : ∀ n, Z.intChains X' n →ₗ[ℤ] W.intChains X'' n)
    (hψ : ∀ n, W.intDifferential X'' n ∘ₗ ψ (n + 1) = ψ n ∘ₗ Z.intDifferential X' n) :
    intChainComplexHom φ hφ ≫ intChainComplexHom ψ hψ =
      intChainComplexHom (fun n => ψ n ∘ₗ φ n) (fun n => by
        rw [← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc, hφ, LinearMap.comp_assoc]) := by
  ext n : 1
  rw [HomologicalComplex.comp_f, intChainComplexHom_f, intChainComplexHom_f,
    intChainComplexHom_f]
  exact (ModuleCat.ofHom_comp _ _).symm

end Hom

/-- The differential of the complex of chains on the summand of a generator `g`: the sum, over the
strata `s` of codimension one of its cell, of the inclusions of the summands of the faces of `g`
at `s` after their coefficients. -/
theorem intChainComplex_d_intChainsLof {n : ℕ} (g : Y.Generator X (n + 1))
    (z : (Y.cell g.idx).orientation ⊤) :
    ((Y.intChainComplex X).d (n + 1) n).hom (Y.intChainsLof g z) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        Y.intChainsLof (g.face s.val s.property) (Y.faceCoeff g.idx s.val s.property z) := by
  rw [intChainComplex_d, ModuleCat.hom_ofHom]
  exact Y.intDifferential_intChainsLof g z
/-! ### The complex of chains over a commutative ring -/

section Chains

open scoped TensorProduct

universe w

variable {R : Type w} [CommRing R]

variable (Y X R) in
/-- The differential of the complex of chains over a commutative ring `R`,
`SymplecticGeometry.MFSet.chains`, from degree `i` to degree `j`: the base change to `R` of the
differential `SymplecticGeometry.MFSet.intChainComplexD` over `ℤ`. As for that differential, it
is a definition of its own so that `simp` and `rw` see it as one term after they unfold the
complex. -/
@[expose]
def chainsD (i j : ℕ) :
    ModuleCat.of R (R ⊗[ℤ] Y.intChains X i) ⟶ ModuleCat.of R (R ⊗[ℤ] Y.intChains X j) :=
  (ModuleCat.baseChange ℤ R).map (Y.intChainComplexD X i j)

/-- `SymplecticGeometry.MFSet.chainsD` from degree `n + 1` to degree `n` is the base change of
`SymplecticGeometry.MFSet.intDifferential`. -/
@[simp]
theorem chainsD_succ (n : ℕ) :
    Y.chainsD X R (n + 1) n = ModuleCat.ofHom ((Y.intDifferential X n).baseChange R) := by
  rw [chainsD, intChainComplexD_succ, ModuleCat.baseChange_map_ofHom]

/-- `SymplecticGeometry.MFSet.chainsD` is zero between degrees `i` and `j` that
`ComplexShape.down ℕ` does not relate, that is, unless `i = j + 1`. -/
theorem chainsD_eq_zero {i j : ℕ} (h : ¬ (ComplexShape.down ℕ).Rel i j) :
    Y.chainsD X R i j = 0 := by
  rw [chainsD, intChainComplexD_eq_zero h, Functor.map_zero]

/-- Two consecutive differentials `SymplecticGeometry.MFSet.chainsD` compose to zero. -/
@[reassoc (attr := simp)]
theorem chainsD_comp_chainsD (i j k : ℕ) :
    Y.chainsD X R i j ≫ Y.chainsD X R j k = 0 := by
  rw [chainsD, chainsD, ← Functor.map_comp, intChainComplexD_comp_intChainComplexD,
    Functor.map_zero]

variable (Y X R) in
/-- The **complex of chains** of an MF-set `Y` on a space `X` with coefficients in a commutative
ring `R`: in degree `n`, the `R`-module `R ⊗[ℤ]` the chains over `ℤ`, that is, `R ⊗[ℤ]` the direct
sum, over the generators of degree `n`, of the orientation modules of the greatest strata of their
cells; its differential is the base change of the differential over `ℤ`. It is the image of
`SymplecticGeometry.MFSet.intChainComplex` under the base change functor `ModuleCat.baseChange`.

It is reducible, and gives its modules as `ModuleCat.of R (R ⊗[ℤ] Y.intChains X n)`, so that
`simp` and `rw` with lemmas about tensor products and base changes apply to the elements and
morphisms of its modules. -/
abbrev chains : ChainComplex (ModuleCat.{max u v w} R) ℕ where
  X n := ModuleCat.of R (R ⊗[ℤ] Y.intChains X n)
  d := Y.chainsD X R
  shape _ _ h := chainsD_eq_zero h
  d_comp_d' i j k _ _ := chainsD_comp_chainsD i j k

variable (Y X R) in
/-- The complex of chains over `R` is the image of the complex of chains over `ℤ` under the base
change functor `ModuleCat.baseChange`. -/
theorem chains_eq_mapHomologicalComplex :
    Y.chains X R =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).obj (Y.intChainComplex X) :=
  (rfl)

variable (Y X R) in
/-- The module of chains over `R` in degree `n` is `R ⊗[ℤ]` the module of chains over `ℤ`. -/
theorem chains_X (n : ℕ) : (Y.chains X R).X n = ModuleCat.of R (R ⊗[ℤ] Y.intChains X n) :=
  (rfl)

variable (Y X R) in
/-- The differential of the chains over `R` from degree `n + 1` to degree `n` is the base change
of the differential over `ℤ`. -/
theorem chains_d (n : ℕ) :
    (Y.chains X R).d (n + 1) n = ModuleCat.ofHom ((Y.intDifferential X n).baseChange R) :=
  chainsD_succ n

/-- The differential of the chains over `R` from degree `n + 1` to degree `n` on an element `x`
is the base change of the differential over `ℤ` at `x`. -/
theorem chains_d_apply (n : ℕ) (x : R ⊗[ℤ] Y.intChains X (n + 1)) :
    ((Y.chains X R).d (n + 1) n).hom x = (Y.intDifferential X n).baseChange R x := by
  rw [chains_d, ModuleCat.hom_ofHom]

variable (R) in
/-- The inclusion of the summand of a generator `g` into the chains over `R` of its degree: the
base change to `R` of `SymplecticGeometry.MFSet.intChainsLof`, an `R`-linear map from
`R ⊗[ℤ]` the orientation module of the greatest stratum of the cell of `g`. -/
def chainsLof {n : ℕ} (g : Y.Generator X n) :
    R ⊗[ℤ] (Y.cell g.idx).orientation ⊤ →ₗ[R] R ⊗[ℤ] Y.intChains X n :=
  (Y.intChainsLof g).baseChange R

variable (R) in
/-- `SymplecticGeometry.MFSet.chainsLof` unfolded: the base change of
`SymplecticGeometry.MFSet.intChainsLof`. -/
theorem chainsLof_def {n : ℕ} (g : Y.Generator X n) :
    chainsLof R g = (Y.intChainsLof g).baseChange R :=
  (rfl)

/-- The inclusion of the summand of a generator over `R` is the base change of
`SymplecticGeometry.MFSet.intChainsLof`. -/
theorem chainsLof_apply {n : ℕ} (g : Y.Generator X n) (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    chainsLof R g x = (Y.intChainsLof g).baseChange R x := by
  rw [chainsLof_def]

/-- The inclusion of the summand of a generator over `R` sends `r ⊗ z` to
`r ⊗ SymplecticGeometry.MFSet.intChainsLof g z`. -/
theorem chainsLof_tmul {n : ℕ} (g : Y.Generator X n) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    chainsLof R g (r ⊗ₜ z) = r ⊗ₜ Y.intChainsLof g z := by
  rw [chainsLof_apply, LinearMap.baseChange_tmul]

/-- Two morphisms out of the chains over `R` of degree `n` agree when they agree on the summand of
every generator. -/
@[ext]
theorem chains_hom_ext {M : ModuleCat.{max u v w} R} {n : ℕ} {φ ψ : (Y.chains X R).X n ⟶ M}
    (h : ∀ g : Y.Generator X n, φ.hom ∘ₗ chainsLof R g = ψ.hom ∘ₗ chainsLof R g) : φ = ψ := by
  refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext fun r => ?_))
  refine intChains_hom_ext (M := M) fun g => LinearMap.ext fun z => ?_
  have hgz := LinearMap.congr_fun (h g) (r ⊗ₜ z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainsLof_tmul] at hgz
  simpa using hgz

/-- The differential of the chains over `R` on the summand of a generator `g`: it sends `x` to
the sum, over the strata `s` of codimension one of the cell of `g`, of the images of the base
change of `c` at `x` in the summands of the faces of `g` at `s`, where `c` is the coefficient
`SymplecticGeometry.MFSet.faceCoeff` of the face. -/
theorem chains_d_chainsLof {n : ℕ} (g : Y.Generator X (n + 1))
    (x : R ⊗[ℤ] (Y.cell g.idx).orientation ⊤) :
    ((Y.chains X R).d (n + 1) n).hom (chainsLof R g x) =
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        chainsLof R (g.face s.val s.property)
          ((Y.faceCoeff g.idx s.val s.property).toLinearMap.baseChange R x) := by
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
    rw [chainsLof_tmul, chains_d_apply, LinearMap.baseChange_tmul,
      intDifferential_intChainsLof, finsum_eq_sum_of_fintype, TensorProduct.tmul_sum]
    -- The face `g.face s _` has index `Y.faceIdx g.idx s` by definition, which is what lets
    -- `chainsLof_tmul` at that face match the summand typed over `Y.faceIdx g.idx s`.
    exact Finset.sum_congr rfl fun s _ =>
      ((congrArg _ (LinearMap.baseChange_tmul _ _ _)).trans
        (chainsLof_tmul (R := R) (g.face s.val s.property) _ _)).symm

/-- The differential of the chains over `R` on the summand of a generator `g`: it sends `r ⊗ z`
to the sum, over the strata `s` of codimension one of the cell of `g`, of the images of
`r ⊗ c z` in the summands of the faces of `g` at `s`, where `c` is the coefficient
`SymplecticGeometry.MFSet.faceCoeff` of the face.

This is `SymplecticGeometry.MFSet.chains_d_chainsLof` at a pure tensor, stated on its own: after
that lemma and `LinearMap.baseChange_tmul`, the term `r ⊗ c z` is typed over the orientation module
of the cell of `Y.faceIdx g.idx s`, which is the summand of the face only after unfolding
`SymplecticGeometry.MFSet.Generator.face`, so rewriting with those two does not give this form. -/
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
  TensorProduct.AlgebraTensorModule.ext fun r z => by
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, chainsLof_tmul, chainsLof_tmul,
      LinearEquiv.coe_toLinearMap, Y.intChainsLof_eq_of_idx_eq hidx hmap z]

end Chains

end MFSet

end SymplecticGeometry
