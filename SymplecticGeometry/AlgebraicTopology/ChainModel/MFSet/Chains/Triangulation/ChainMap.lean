/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.FaceIdentification

/-!
# The chain map along a map of families over an assignment of simplices

Let `τ` be an ordered triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S` an assignment of
its simplices to an MF-set `S`, and `φ : F.HomAlong a G` a map of families along `a`. This file
shows that the maps of chains over `ℤ` along `φ`
(`SymplecticGeometry.MFSet.Family.intChainsAlong`) commute with the differentials of `F` and `G`
(`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsAlong`), and builds from them the
map of complexes over `ℤ` and the chain map `F.chains R ⟶ G.chains R`, its base change.

The proof is combinatorial. On the summand of a generator `(i, x)` of `F`, the map along `φ` is
the map on simplicial chains `φ.simplicialToIntChains i x` applied to the fundamental chain of the
top stratum of `τ.cell i`. That map commutes with the boundaries
(`SymplecticGeometry.MFSet.Family.HomAlong.intDifferential_comp_simplicialToIntChains`), the
boundary of a fundamental chain is the sum of the fundamental chains of the strata of codimension
one (`SymplecticGeometry.PLCell.boundary_fundamentalChain`), the map at `(i, x)` on the fundamental
chain of such a stratum `s` is the map at the face of the generator at `s` on the fundamental
chain of the top stratum of its cell
(`SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains_fundamentalChain`), and the
orientations match by
`SymplecticGeometry.MFSet.Triangulation.orientationEquiv_faceIso_incidence`. The steps are those
of the boundary of a fundamental simplicial chain
(`SymplecticGeometry.MFSet.intDifferential_fundamentalSimplicialChain`) and of its transport along
a face identification (`SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_iso`), with
simplicial chains in place of singular ones.

## Main definitions

* `SymplecticGeometry.MFSet.Family.intChainComplexAlong`: the map of complexes of chains over `ℤ`
  along `φ`.
* `SymplecticGeometry.MFSet.Family.chainsAlong`: the chain map along `φ` with coefficients in a
  commutative ring `R`.

## Main results

* `SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsAlong`: for `τ` ordered, the maps
  of chains over `ℤ` along `φ` commute with the differentials.
* `SymplecticGeometry.MFSet.Family.chainsAlong_f_chainsLof_tmul`: the chain map along `φ` on
  `r ⊗ z` in the summand of a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' w

namespace MFSet

open PLCell
open TauCeti (OrderedSimplicialChain)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation} {a : τ.SimplexAssignment S}

namespace Family

section Int

variable {F : Family.{u, v} Y} {G : Family.{u, v'} S}

-- The differential sums over the strata of codimension one of a cell.
attribute [local instance] PLCell.fintypeCodimOne

/-- **The maps of chains along a map of families commute with the differentials**, for an
ordered triangulation `τ`: the differential of `G` after the map along `φ` in degree `n + 1` is
the map along `φ` in degree `n` after the differential of `F`. -/
theorem intDifferential_comp_intChainsAlong (hτ : τ.IsOrdered) (φ : F.HomAlong a G) (n : ℕ) :
    G.intDifferential n ∘ₗ intChainsAlong φ (n + 1) =
      intChainsAlong φ n ∘ₗ F.intDifferential n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  have hdim : (τ.cell g.idx).dim ⊤ = n + 1 := by
    rw [← (Iso.idxIso (τ.cellIso g.idx)).map_top, Iso.dim_idxIso, g.dim_top]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsAlong_intChainsLof, ← LinearMap.comp_apply (G.intDifferential n),
    HomAlong.intDifferential_comp_simplicialToIntChains, LinearMap.comp_apply,
    boundary_fundamentalChain hdim, map_finsum _ (Set.toFinite _),
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  -- The strata of codimension one of `Y.cell g.idx` are those of dimension `n` below `⊤` of the
  -- triangulated cell.
  let e : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {t : (τ.cell g.idx).Idx // t < ⊤ ∧ (τ.cell g.idx).dim t = n} :=
    { toFun := fun s => ⟨s.val,
        lt_top_iff_ne_top.mpr (by rintro h; have := s.prop; rw [h] at this; omega),
        by rw [PLCell.PLTriangulation.toPLCell_dim]; have := s.prop; have := g.dim_top; omega⟩
      invFun := fun t => ⟨t.val, by
        have h := t.prop.2; rw [PLCell.PLTriangulation.toPLCell_dim] at h; have := g.dim_top
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  have hs' : (τ.cell g.idx).dim ⊤ = (τ.cell g.idx).dim (e s).val + 1 :=
    hdim.trans (by rw [(e s).prop.2])
  rw [HomAlong.simplicialToIntChains_fundamentalChain hτ φ g.idx (e s).val g.val (e s).prop.2,
    τ.orientationEquiv_faceIso_incidence g.idx (e s).val s.prop (e s).prop.1 hs' z,
    intChainsAlong_intChainsLof]
  -- The face of `g` at `s` has index `Y.faceIdx g.idx s` and element `F.res g.idx s g.val`, by
  -- definition (`Generator.face_val`).
  rfl

end Int

section Complex

variable {F : Family.{u, v} Y} {G : Family.{u, v} S}

/-- The **map of complexes of chains over `ℤ` along a map of families** `φ : F.HomAlong a G`, for
an ordered triangulation `τ`: in degree `n`, the map of chains along `φ`. -/
def intChainComplexAlong (hτ : τ.IsOrdered) (φ : F.HomAlong a G) :
    F.intChainComplex ⟶ G.intChainComplex :=
  intChainComplexHom (intChainsAlong φ) (intDifferential_comp_intChainsAlong hτ φ)

/-- `SymplecticGeometry.MFSet.Family.intChainComplexAlong` unfolded. -/
theorem intChainComplexAlong_def (hτ : τ.IsOrdered) (φ : F.HomAlong a G) :
    intChainComplexAlong hτ φ =
      intChainComplexHom (intChainsAlong φ) (intDifferential_comp_intChainsAlong hτ φ) :=
  (rfl)

/-- The map of complexes over `ℤ` along `φ` is, in degree `n`, the map of chains along `φ`. -/
@[simp]
theorem intChainComplexAlong_f (hτ : τ.IsOrdered) (φ : F.HomAlong a G) (n : ℕ) :
    (intChainComplexAlong hτ φ).f n = ModuleCat.ofHom (intChainsAlong φ n) := by
  rw [intChainComplexAlong_def, intChainComplexHom_f]

end Complex

/-! ### The chain map over a commutative ring -/

section Chains

open scoped TensorProduct

variable {F : Family.{u, v} Y} {G : Family.{u, v} S} {R : Type w} [CommRing R]

variable (R) in
/-- The **chain map along a map of families** `φ : F.HomAlong a G` with coefficients in a
commutative ring `R`, for an ordered triangulation `τ`: the base change to `R` of the map of
complexes over `ℤ` along `φ`, that is, `SymplecticGeometry.MFSet.Family.chainsHom` for the maps of
chains along `φ`. -/
def chainsAlong (hτ : τ.IsOrdered) (φ : F.HomAlong a G) : F.chains R ⟶ G.chains R :=
  chainsHom R (intChainsAlong φ) (intDifferential_comp_intChainsAlong hτ φ)

variable (R) in
/-- `SymplecticGeometry.MFSet.Family.chainsAlong` unfolded. -/
theorem chainsAlong_def (hτ : τ.IsOrdered) (φ : F.HomAlong a G) :
    chainsAlong R hτ φ =
      chainsHom R (intChainsAlong φ) (intDifferential_comp_intChainsAlong hτ φ) :=
  (rfl)

variable (R) in
/-- The chain map along `φ` over `R` is the base change to `R` of
`SymplecticGeometry.MFSet.Family.intChainComplexAlong hτ φ`, its image under
`ModuleCat.baseChange`. -/
theorem chainsAlong_eq_map (hτ : τ.IsOrdered) (φ : F.HomAlong a G) :
    chainsAlong R hτ φ =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (intChainComplexAlong hτ φ) := by
  rw [chainsAlong_def, chainsHom_def, intChainComplexAlong_def]

variable (R) in
/-- The chain map along `φ` over `R` is, in degree `n`, the base change of the map of chains over
`ℤ` along `φ`. -/
@[simp]
theorem chainsAlong_f (hτ : τ.IsOrdered) (φ : F.HomAlong a G) (n : ℕ) :
    (chainsAlong R hτ φ).f n = ModuleCat.ofHom ((intChainsAlong φ n).baseChange R) := by
  rw [chainsAlong_def, chainsHom_f]

/-- **The chain map along `φ` on the summand of a generator**: it sends `r ⊗ z` in the summand of
a generator `g` of `F` to `r` tensor the image under the map on simplicial chains along `φ` at
`g.idx` and `g.val` of the fundamental chain of the transport of `z` along `τ.cellIso g.idx`,
moved to the degree `n` of `g`. -/
theorem chainsAlong_f_chainsLof_tmul (hτ : τ.IsOrdered) (φ : F.HomAlong a G) {n : ℕ}
    (g : F.Generator n) (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((chainsAlong R hτ φ).f n).hom (chainsLof R g (r ⊗ₜ z)) =
      r ⊗ₜ φ.simplicialToIntChains g.idx g.val n
        (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ)
          (by rw [← (Iso.idxIso (τ.cellIso g.idx)).map_top, Iso.dim_idxIso, g.dim_top])
          ((τ.cell g.idx).fundamentalChain ⊤
            ((τ.cellIso g.idx).orientationEquiv (Iso.idxIso _).map_top z))) := by
  rw [chainsAlong_def, chainsHom_f_chainsLof_tmul, intChainsAlong_intChainsLof]

end Chains

end Family

end MFSet

end SymplecticGeometry

end
