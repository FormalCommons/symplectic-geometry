/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ChainMap
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Naturality

/-!
# The chain map from the chains of a triangulated MF-set to simplicial chains

Let `τ` be an ordered triangulation of an MF-set `Y` and `X` a space. The chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` from the chains of `Y` on `X` to the
chains of the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial` on `X`, the map `T`
of Pardon's proof of [Pardon2016, Lemma 8.7.7], is the chain map along a map of families
(`SymplecticGeometry.MFSet.Family.chainsAlong`) in the case of the families of continuous maps
from the cells, the assignment of simplices by dimension `τ.simplicialAssignment hτ`, and the map
along it given by restricting a map on a cell to each of its simplices
(`SymplecticGeometry.MFSet.cellMapFamilyHomAlong`). Unlike Pardon's map, it asks the
triangulation to be ordered, so that the face identifications keep the order of the vertices in
which the simplices of fundamental chains are read; a subdivision makes any triangulation ordered
(`SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`).

On the summand of a generator `g`, the map of chains over `ℤ` along these data is the fundamental
simplicial chain of the top stratum of the triangulated cell `τ.cell g.idx` along the map of `g`
(`SymplecticGeometry.MFSet.Triangulation.intChainsAlong_cellMapFamilyHomAlong_intChainsLof`):
both are sums over the top simplices `c` of that cell, with the coefficient of `c` in the
fundamental chain, and the generator of `c` along the restriction to `c` is the generator
`SymplecticGeometry.MFSet.cellGenerator` of `c`, read on the standard simplex through
`PLCell.stdSimplexIsoSimplex`, which carries standard orientations to standard orientations. So
the chain map sends `r ⊗ z` in the summand of a generator `g` to `r` tensor the pushforward along
the map of `g` of the fundamental singular chain of the top stratum of `τ.cell g.idx`
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`). When the space and
the ring are in the universe of `Y`, followed by the isomorphism
`SymplecticGeometry.MFSet.simplicialChainsIso` with the singular chains, this is `r` times that
pushforward with its coefficients cast from `ULift ℤ` to `R` by `TopCat.uliftIntCastChainsHom`
(`MFSet.Triangulation.chainsToSimplicial_comp_simplicialChainsIso_hom_f_chainsLof_tmul`),
since `r ⊗ c` for an integral singular chain `c` is read through that cast
(`SymplecticGeometry.MFSet.tmul_singularToSimplicialIntChains`). It is natural in
the space, and so is its composite with `SymplecticGeometry.MFSet.simplicialChainsIso`
(`MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom`). For the
standard triangulation of the standard simplicial MF-set it is the identity
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`).

## Main definitions

* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`: the chain map with coefficients in
  a commutative ring.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicialNatTrans`: the chain map as a natural
  transformation between the chains as functors of the space.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.intChainsAlong_cellMapFamilyHomAlong_intChainsLof`: the
  map over `ℤ` on the summand of a generator is the fundamental simplicial chain of its cell.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`: the chain map on
  the summand of a generator.
* `MFSet.Triangulation.chainsToSimplicial_comp_simplicialChainsIso_hom_f_chainsLof_tmul`:
  the same, as a singular chain.
* `SymplecticGeometry.MFSet.Triangulation.chainsMap_comp_chainsToSimplicial`: the chain map is
  natural in the space.
* `MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom`: so is
  the chain map followed by the isomorphism with the singular chains.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_simplicialTriangulation`: for the
  standard triangulation of the standard simplicial MF-set, the chain map is the identity.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

namespace Triangulation

variable {Y : MFSet.{u}} (τ : Y.Triangulation) {X : Type v} [TopologicalSpace X]

/-- **The map along the restrictions on one simplex.** For an ordered triangulation `τ`, the map
on simplicial chains along `cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`, at an index `i`
and a continuous map `x` on `Y.cell i`, sends `r` times a simplex `c` of dimension `n` of
`τ.cell i` to `r` times the summand of the generator `cellGenerator` of `c` along `x`, read on
`τ.cell i`, on the standard orientation. -/
theorem simplicialToIntChains_cellMapFamilyHomAlong_single (hτ : τ.IsOrdered) (i : Y.ι)
    (x : C(Y.cell i, X)) {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell (τ.cell i).triangulation.K n) (r : ℤ) :
    (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)).simplicialToIntChains i x n
        (Finsupp.single c r) =
      r • Family.intChainsLof (cellGenerator (τ.cell i) (τ.cellMap i x) c)
        (PLCell.stdSimplexOrientation ⊤) := by
  have hk : c.val.val.card - 1 = n := by have := c.prop; omega
  rw [Family.HomAlong.simplicialToIntChains_single]
  refine congrArg (r • ·) (Family.intChainsLof_congr ?_ ?_)
  · -- The indices are `c.card - 1` and `n`; the maps agree on points through the increasing
    -- identifications of the standard simplex on the vertices of `c` with the standard simplices
    -- of these dimensions.
    refine CellMapFamily.generator_ext (congrArg ULift.up hk) fun y => ?_
    refine (cellMapFamilyHomAlong_app_apply X (τ.simplicialAssignment hτ) i c.val x y).trans ?_
    rw [cellGenerator_val_apply_eqToHom _ _ c
      (AbstractSimplicialComplex.fintypeCard_face_eq_card_sub_one_add_one c.val) hk,
      τ.cellMap_apply, Triangulation.simplicialAssignment_iso]
  · -- The increasing identification carries the standard orientation to the standard
    -- orientation, and those of the standard simplices of dimensions `c.card - 1` and `n` agree.
    refine HEq.trans (heq_of_eq ?_) (congr_arg_heq (fun k => (PLCell.stdSimplexOrientation ⊤ :
      (PLCell.simplex.{u} k).orientation ⊤)) hk)
    exact Triangulation.simplicialAssignment_iso_orientationEquiv_stdSimplexOrientation hτ i c.val

/-- **The map over `ℤ` on the summand of a generator.** For an ordered triangulation `τ`, the map
of chains over `ℤ` along `cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)` sends the summand
of a generator `g` on `z` to the fundamental simplicial chain of the top stratum of the
triangulated cell `τ.cell g.idx` along the map of `g`, of the transport of `z` along
`τ.cellIso g.idx`. -/
theorem intChainsAlong_cellMapFamilyHomAlong_intChainsLof (hτ : τ.IsOrdered) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n) (z : (Y.cell g.idx).orientation ⊤) :
    Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) n
        (Family.intChainsLof g z) =
      fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        (g.dim_top_triangulation τ)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  have hn : (τ.cell g.idx).dim ⊤ = n := g.dim_top_triangulation τ
  rw [Family.intChainsAlong_intChainsLof, fundamentalSimplicialChain_eq_finsum, generatorMap_def]
  simp_rw [← OrderedSimplicialChain.toFinsetFinsupp_cast hn,
    OrderedSimplicialChain.toFinsetFinsupp_apply_val]
  generalize LinearEquiv.cast (R := ℤ)
    (M := OrderedSimplicialChain (τ.cell g.idx).triangulation.K ℤ) hn
    ((τ.cell g.idx).fundamentalChain ⊤
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) = l
  rw [Family.HomAlong.simplicialToIntChains_apply]
  exact finsum_congr fun c =>
    (Family.HomAlong.simplicialToIntChains_single _ _ _ c (l c)).symm.trans
      (τ.simplicialToIntChains_cellMapFamilyHomAlong_single hτ g.idx g.val c (l c))

variable (R : Type w) [CommRing R]

variable (X) in
/-- **The chain map from the chains of a triangulated MF-set to the chains of the standard
simplicial MF-set**, for an ordered triangulation `τ` of `Y`, with coefficients in `R`: the chain
map along the map of the families of continuous maps from the cells,
`cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`, that restricts a map on a cell to each of
its simplices. It sends the summand of a generator `(i, σ)` to the pushforward along `σ` of the
fundamental singular chain of the top stratum of the triangulated cell `τ.cell i`, with the
orientation transported along `τ.cellIso i`, each of whose singular simplices is read as a
generator of the standard simplicial MF-set
(`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`). -/
def chainsToSimplicial (hτ : τ.IsOrdered) : Y.chains X R ⟶ simplicial.{u}.chains X R :=
  Family.chainsAlong R hτ (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ))

variable (X) in
/-- `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` unfolded. -/
theorem chainsToSimplicial_def (hτ : τ.IsOrdered) :
    τ.chainsToSimplicial X R hτ =
      Family.chainsAlong R hτ (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) :=
  (rfl)

variable (X) in
/-- The chain map `chainsToSimplicial`, in degree `n`, is the base change of the map of chains
over `ℤ` along `cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`. -/
@[simp]
theorem chainsToSimplicial_f (hτ : τ.IsOrdered) (n : ℕ) :
    (τ.chainsToSimplicial X R hτ).f n = ModuleCat.ofHom ((Family.intChainsAlong
      (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) n).baseChange R) := by
  rw [chainsToSimplicial_def, Family.chainsAlong_f]

/-- **`chainsToSimplicial` on the summand of a generator**: it sends `r ⊗ z` in the summand of a
generator `g` to `r` tensor the fundamental simplicial chain of the top stratum of
`τ.cell g.idx` along the map of `g`, of the transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSimplicial_f_chainsLof_tmul (hτ : τ.IsOrdered) {n : ℕ}
    (g : (Y.cellMapFamily X).Generator n)
    (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsToSimplicial X R hτ).f n).hom (Family.chainsLof R g (r ⊗ₜ z)) =
      r ⊗ₜ fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        (g.dim_top_triangulation τ)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [chainsToSimplicial_def, Family.chainsAlong_def, Family.chainsHom_f_chainsLof_tmul,
    intChainsAlong_cellMapFamilyHomAlong_intChainsLof]

/-- **`chainsToSimplicial` on the summand of a generator, as a singular chain.** For a space `X`
and a commutative ring `R` in the universe of `Y`, the chain map `chainsToSimplicial` followed by
the isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` with the singular chains sends
`r ⊗ z` in the summand of a generator `g` to `r` times the pushforward along the map of `g` of the
fundamental singular chain of the top stratum of `τ.cell g.idx`, of the transport of `z` along
`τ.cellIso g.idx`, moved to degree `n` and with its coefficients cast from `ULift ℤ` to `R` by
`TopCat.uliftIntCastChainsHom`, which lands in the chains of the universe lift of the cell. -/
theorem chainsToSimplicial_comp_simplicialChainsIso_hom_f_chainsLof_tmul {X : TopCat.{u}}
    (R : Type u) [CommRing R] (hτ : τ.IsOrdered) {n : ℕ} (g : (Y.cellMapFamily X).Generator n)
    (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsToSimplicial X R hτ ≫ (simplicialChainsIso X R).hom).f n).hom
        (Family.chainsLof R g (r ⊗ₜ z)) =
      r • ((singularChains R).map ((TopCat.isoOfHomeo
          (TopCat.of (τ.cell g.idx)).uliftFunctorObjHomeo.{u}).inv ≫
            TopCat.ofHom (τ.generatorMap g))).f n
        (TopCat.uliftIntCastChainsHom.{u, u} R (TopCat.of (τ.cell g.idx)) n
          ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of (τ.cell g.idx))).XIsoOfEq
            (g.dim_top_triangulation τ)).hom.hom
            ((τ.cell g.idx).fundamentalSingularChain ⊤
              (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top
                z)))) := by
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, chainsToSimplicial_f_chainsLof_tmul,
    fundamentalSimplicialChain_apply, ← TopCat.hom_ofHom (τ.generatorMap g),
    ← singularToSimplicialIntChains_map, tmul_singularToSimplicialIntChains,
    simplicialChainsIso_hom_f, ← simplicialChainsXIso_hom, ← simplicialChainsXIso_inv,
    ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply,
    TopCat.singularChains_map_isoOfHomeo_inv_f_uliftIntCastChainsHom_map, Functor.map_comp,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]

section Naturality

variable {X' : Type*} [TopologicalSpace X']

/-- **The map over `ℤ` is natural in the space**: the map of chains over `ℤ` along
`cellMapFamilyHomAlong (τ.simplicialAssignment hτ)` commutes with the maps of chains over `ℤ`
induced by a continuous map `f : X → X'`. -/
theorem intChainsMap_comp_intChainsAlong_cellMapFamilyHomAlong (hτ : τ.IsOrdered) (f : C(X, X'))
    (n : ℕ) :
    simplicial.intChainsMap f n ∘ₗ
        Family.intChainsAlong (cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)) n =
      Family.intChainsAlong (cellMapFamilyHomAlong X' (τ.simplicialAssignment hτ)) n ∘ₗ
        Y.intChainsMap f n := by
  rw [intChainsMap_def, intChainsMap_def]
  exact (Family.intChainsAlong_comp_intChainsMap _ _ _ _
    (fun _ _ _ => cellMapFamilyMap_app_cellMapFamilyHomAlong_app _ f _ _ _) n).symm

-- `MFSet.chainsMap` takes `X'` in the universe of `X`.
variable {X' : Type v} [TopologicalSpace X'] in
/-- **`chainsToSimplicial` is natural in the space**: for a continuous map `f : X → X'`, the map
of chains of `Y` induced by `f` followed by `chainsToSimplicial` on `X'` is `chainsToSimplicial`
on `X` followed by the map of chains of the standard simplicial MF-set induced by `f`. -/
@[reassoc]
theorem chainsMap_comp_chainsToSimplicial (hτ : τ.IsOrdered) (f : C(X, X')) :
    chainsMap R f ≫ τ.chainsToSimplicial X' R hτ =
      τ.chainsToSimplicial X R hτ ≫ chainsMap R f := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, chainsMap_f, chainsMap_f,
    chainsToSimplicial_f, chainsToSimplicial_f, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    intChainsMap_comp_intChainsAlong_cellMapFamilyHomAlong]

/-- The chain map `chainsToSimplicial` of an ordered triangulation `τ`, as a natural
transformation between the chains of `Y` and of the standard simplicial MF-set as functors of the
space (`SymplecticGeometry.MFSet.chainsFunctor`): its component at `X` is
`τ.chainsToSimplicial X R hτ`. -/
@[expose, simps]
def chainsToSimplicialNatTrans (hτ : τ.IsOrdered) :
    chainsFunctor.{u, v, w} Y R ⟶ chainsFunctor.{u, v, w} simplicial.{u} R where
  app X := τ.chainsToSimplicial X R hτ
  naturality _ _ f := τ.chainsMap_comp_chainsToSimplicial R hτ f.hom

/-- **`chainsToSimplicial` followed by `simplicialChainsIso` is natural in the space**: for spaces
`X`, `X'` and a commutative ring `R` in the universe of `Y`, and a continuous map `f : X → X'`,
the map of chains of `Y` induced by `f` followed by `chainsToSimplicial` and the isomorphism
`SymplecticGeometry.MFSet.simplicialChainsIso` with the singular chains on `X'` is the same
composite on `X` followed by the map of singular chains induced by `f`. -/
@[reassoc]
theorem chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom {X X' : Type u}
    [TopologicalSpace X] [TopologicalSpace X'] (R : Type u) [CommRing R] (hτ : τ.IsOrdered)
    (f : C(X, X')) :
    chainsMap R f ≫ τ.chainsToSimplicial X' R hτ ≫ (simplicialChainsIso (TopCat.of X') R).hom =
      (τ.chainsToSimplicial X R hτ ≫ (simplicialChainsIso (TopCat.of X) R).hom) ≫
        (singularChains R).map (TopCat.ofHom f) := by
  rw [chainsMap_comp_chainsToSimplicial_assoc, Category.assoc,
    ← chainsMap_comp_simplicialChainsIso_hom R (TopCat.ofHom f), TopCat.hom_ofHom]

end Naturality

/-- **The map over `ℤ` of the standard triangulation on the summand of a generator.** For the
standard triangulation of the standard simplicial MF-set, the map of chains over `ℤ` along the
restrictions to simplices sends the summand of a generator `g` on `z` to itself. -/
theorem intChainsAlong_cellMapFamilyHomAlong_simplicialTriangulation_intChainsLof {n : ℕ}
    (g : (simplicial.{u}.cellMapFamily X).Generator n)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    Family.intChainsAlong (cellMapFamilyHomAlong X
        (simplicialTriangulation.simplicialAssignment isOrdered_simplicialTriangulation)) n
        (Family.intChainsLof g z) =
      Family.intChainsLof g z := by
  obtain ⟨⟨k⟩, hk, σ⟩ := g
  obtain rfl : k = n := PLCell.simplex_dim_top.symm.trans hk
  rw [intChainsAlong_cellMapFamilyHomAlong_intChainsLof,
    orientationEquiv_simplicialTriangulation_cellIso_apply]
  refine (LinearMap.congr_fun (fundamentalSimplicialChain_simplex_top _ _) z).trans ?_
  -- The map of the generator, read on the triangulated cell, is `σ`.
  have hσ : simplicialTriangulation.generatorMap ⟨⟨k⟩, hk, σ⟩ = σ :=
    ContinuousMap.ext fun x => simplicialTriangulation.generatorMap_apply _ x
  rw [hσ]

variable (X) in
/-- **The map over `ℤ` of the standard triangulation is the identity**, in each degree. -/
@[simp]
theorem intChainsAlong_cellMapFamilyHomAlong_simplicialTriangulation (n : ℕ) :
    Family.intChainsAlong (cellMapFamilyHomAlong X
        (simplicialTriangulation.{u}.simplicialAssignment isOrdered_simplicialTriangulation)) n =
      LinearMap.id :=
  Family.intChains_hom_ext fun g => LinearMap.ext fun z =>
    intChainsAlong_cellMapFamilyHomAlong_simplicialTriangulation_intChainsLof g z

variable (X) in
/-- **The map of complexes over `ℤ` of the standard triangulation is the identity.** -/
@[simp]
theorem intChainComplexAlong_cellMapFamilyHomAlong_simplicialTriangulation :
    Family.intChainComplexAlong isOrdered_simplicialTriangulation (cellMapFamilyHomAlong X
        (simplicialTriangulation.{u}.simplicialAssignment isOrdered_simplicialTriangulation)) =
      𝟙 _ := by
  ext n : 1
  rw [Family.intChainComplexAlong_f, intChainsAlong_cellMapFamilyHomAlong_simplicialTriangulation,
    HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

variable (X) in
/-- **The chain map of the standard triangulation is the identity**: for the standard
triangulation of the standard simplicial MF-set, `chainsToSimplicial` is the identity of its
chains with coefficients in `R`. -/
@[simp]
theorem chainsToSimplicial_simplicialTriangulation :
    simplicialTriangulation.{u}.chainsToSimplicial X R isOrdered_simplicialTriangulation =
      𝟙 _ := by
  ext n : 1
  rw [chainsToSimplicial_f, intChainsAlong_cellMapFamilyHomAlong_simplicialTriangulation,
    LinearMap.baseChange_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

end Triangulation

end MFSet

end SymplecticGeometry

end
