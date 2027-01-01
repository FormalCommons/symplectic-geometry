/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.TruncateCocycle
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProjectedFundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Transfer
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TotalFundamentalChainCircle

/-!
# The transfer through a triangulation, into the chains of the Borel total space

Let `Y` be a circle MF-set, `X` a space with an action of the circle, and $F = ES^1$. For a
circle pair `P` with ambient space `X`, such as the pair $(X, \emptyset)$, the product
$E(X) = X \times F$ is its Borel total space (`SymplecticGeometry.circleBorel.totalSpace`).
Fix a section `e` of the family of equivariant maps of `Y` to `F`
(`CircleMFSet/Chains/Section.lean`), an ordered triangulation `τ` of the MF-set of total cells
`Y.toMFSet`, and an orientation `w` of the model circle. Since `Y.toMFSet` is an MF-set in
universe `0`, and `SymplecticGeometry.MFSet.simplicialChainsIso` compares its chains with
singular chains in one universe, the circle MF-set, the space, the pair and the ring are in
universe `0`, as for
`SymplecticGeometry.CircleMFSet.simplexFundamentalChain`.

An equivariant chain of `Y` on `X` of degree `n` is sent to a singular chain of $E(X)$ of degree
`n + 1` by the composite (`SymplecticGeometry.CircleMFSet.transferTriangulation`) of

* the pairing with `e` (`SymplecticGeometry.CircleMFSet.pairSection`), to the equivariant chains
  on $X \times F$;
* the transfer `SymplecticGeometry.CircleMFSet.transfer` for the orientation `w`, to the chains of
  `Y.toMFSet` on $X \times F$;
* the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of `τ`, and the
  isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` of the chains of the standard
  simplicial MF-set with singular chains.

It is a morphism of complexes into the truncation of the singular chains of $X \times F$, and its
component in degree `0` is killed by the differential from degree `1` to degree `0`
(`SymplecticGeometry.CircleMFSet.transferTriangulation_f_zero_comp_d`), since the transfer is
(`SymplecticGeometry.CircleMFSet.transfer_f_zero_comp_d`). Followed by the quotient map to the
relative chains of the Borel total pair of `P`, and with the equivariant chains read as
`SymplecticGeometry.circleChains.baseChains` places chains (degree `n` in cochain degree
$-(n+1)$) and the chains of the total pair as `SymplecticGeometry.circleChains.chainsFunctor … 1`
places them in the cone `SymplecticGeometry.circleChains R` (degree `m` in cochain degree
$1 - m$), it is therefore a cocycle of degree `1`, with the sign $(-1)^{n+1}$ on the component
from degree `n` (`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle`, built from
`ChainComplex.extendTruncateCochain`). This is the component in the chains of the total space of
the chain map into the cone in the proof of [Pardon2016, Lemma 8.7.10].

Followed by the map of chains of the first projection $X \times F \to X$, the composite is the
transfer for `X` followed by the triangulation map of `τ` for `X`
(`SymplecticGeometry.CircleMFSet.transferTriangulation_comp_truncate_map_fst`). So, followed by
the map of chains of the projection $E(X) \to X$ (`SymplecticGeometry.circleBorel.proj`), the
cocycle is the cochain of the transfer for `X` followed by the triangulation map of `τ` for `X`
(`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_proj`): the projection
undoes the pairing (`SymplecticGeometry.CircleMFSet.pairSection_comp_equivariantFamilyMap_fst`),
and the transfer, the triangulation map, the isomorphism with singular chains and the quotient
map are natural in the space.

Followed instead by the map of chains of the orbit projection $X \times F \to (X \times F)/S^1$,
the composite sends an equivariant map `σ` over an index to the chain of the total cell read
through the map $k_\sigma : p \mapsto [\sigma(p, 0), e(p, 0)]$ of the base cell
(`SymplecticGeometry.CircleMFSet.pairSectionOrbitFamilyHom`), precomposed with the projection of
the total cell to its base
(`SymplecticGeometry.CircleMFSet.transferTriangulation_f_map_orbitRelQuotientMk_apply`), since
the orbit of the first component of $\sigma(p, a) = a \cdot \sigma(p, 0)$ does not depend on `a`
(`SymplecticGeometry.CircleMFSet.equivariantFamilyFst_comp_circleShearBase_orbitRelQuotientMk`).
For the standard simplicial circle MF-set `simplicial hE`, this is the pushforward along $k_\sigma$
of the projected fundamental chain
(`SymplecticGeometry.CircleMFSet.projectedFundamentalChain`) of the singular simplex of the
index; so, followed by the map of relative chains of the Borel projection $E(X) \to B(X)$, the
cocycle sends a generator of degree `n` to $(-1)^{n+1}$ times that pushforward
(`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_borelChainMap_v_chainsLof`).

For `simplicial hE`, the composite is explicit on a generator already in the chains of
$X \times F$: it sends `r` times the generator with index a singular simplex `f` of `E/S¹` and an
equivariant map `σ` over it to `r` times the pushforward of the fundamental chain of the total cell
(`SymplecticGeometry.CircleMFSet.totalFundamentalChain`) along the first component of the pair of
`σ` with the element `e_f` of the section
(`SymplecticGeometry.CircleMFSet.transferTriangulation_f_chainsLof`). In degree `0` the total cell
is `Δ⁰ × S¹`, and by equivariance that map is the orbit map of the point
$v = (\sigma(\ast, 0), e_f(\ast, 0))$ after the second projection; since the fundamental chain of
the total cell, pushed to the model circle, is the chain of `SymplecticGeometry.orbitCycle` up to
a boundary
(`SymplecticGeometry.CircleMFSet.exists_singularChains_map_totalFundamentalChain_eq_add_d`),
the image of a generator of degree `0` is the orbit cycle of `v` plus the boundary of the
pushforward of a `2`-chain of the circle along the orbit map, as stated by
`SymplecticGeometry.CircleMFSet.exists_transferTriangulation_f_zero_chainsLof_eq_orbitCycle_add_d`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.transferTriangulation`: the composite above, a morphism of
  complexes into the truncation of the singular chains of $X \times F$.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle`: the cocycle of degree `1` from
  the equivariant chains to the relative chains of the Borel total pair.
* `SymplecticGeometry.CircleMFSet.pairSectionOrbitFamilyHom`: the morphism of families sending an
  equivariant map `σ` to the map $k_\sigma$ from the base cell to $(X \times F)/S^1$.
* `SymplecticGeometry.CircleMFSet.pairSectionBorelFamilyHom`: for a circle pair, the same
  morphism with its target read as the maps into the ambient space $B(X)$ of the Borel base pair.

## Main results

* `SymplecticGeometry.CircleMFSet.transferTriangulation_comp_truncate_map_fst`: the composite
  with the chains of the first projection $X \times F \to X$.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_v`: the components of the cocycle.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_proj`: the composite of the
  cocycle with the chains of the projection $E(X) \to X$.
* `SymplecticGeometry.CircleMFSet.transferTriangulation_f_map_orbitRelQuotientMk_apply`: the
  composite with the chains of the orbit projection $X \times F \to (X \times F)/S^1$.
* `SymplecticGeometry.CircleMFSet.transferTriangulation_f_chainsLof`: for `simplicial hE`, the
  composite on a generator, a pushforward of the fundamental chain of its total cell.
* `SymplecticGeometry.CircleMFSet.exists_transferTriangulation_f_zero_chainsLof_eq_orbitCycle_add_d`
  (for `simplicial hE`): the composite on a generator of degree `0`, the orbit cycle of its point
  up to the boundary of the pushforward of a `2`-chain of the circle along the orbit map.
* `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_comp_borelChainMap_v_chainsLof`:
  for `simplicial hE`, the composite of the cocycle with the chains of the Borel projection on a
  generator, a pushforward of a projected fundamental chain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory CochainComplex.HomComplex ComplexShape MulAction TauCeti
open scoped CategoryTheory.Prod

namespace SymplecticGeometry

open circleBorel

namespace CircleMFSet

variable {Y : CircleMFSet.{0}}

section Space

variable (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : Y.toMFSet.Triangulation) (hτ : τ.IsOrdered) (w : PLCell.circle.orientation ⊤)

/-- **The transfer through a triangulation, into the chains of `X × F`.** For a space `X` with
an action of the circle, a section `e` of the family of equivariant maps of `Y` to $F = ES^1$, an
ordered triangulation `τ` of `Y.toMFSet` and an orientation `w` of the model circle: the pairing
with `e`, the transfer for `w` on $X \times F$, the triangulation map of `τ` and the isomorphism
with singular chains. In degree `n` it maps the equivariant chains of degree `n` to the singular
chains of degree `n + 1` of $X \times F$. -/
def transferTriangulation :
    Y.chains X R ⟶ ChainComplex.truncate.obj
      ((singularChains R).obj (TopCat.of (X × ULift.{0} circleUniversalSpace))) :=
  MFSet.Family.chainsMap R (pairSection X e) ≫
    transfer (X × ULift.{0} circleUniversalSpace) R w ≫
      ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
        (MFSet.simplicialChainsIso (TopCat.of (X × ULift.{0} circleUniversalSpace)) R).hom)

lemma transferTriangulation_def :
    transferTriangulation X R e τ hτ w =
      MFSet.Family.chainsMap R (pairSection X e) ≫
        transfer (X × ULift.{0} circleUniversalSpace) R w ≫
          ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
            (MFSet.simplicialChainsIso (TopCat.of (X × ULift.{0} circleUniversalSpace)) R).hom) :=
  (rfl)

/-- `transferTriangulation` in degree `0` is killed by the differential of the singular chains
from degree `1` to degree `0`, since the transfer is (`transfer_f_zero_comp_d`). -/
@[reassoc (attr := simp)]
theorem transferTriangulation_f_zero_comp_d :
    (transferTriangulation X R e τ hτ w).f 0 ≫
      ((singularChains R).obj (TopCat.of (X × ULift.{0} circleUniversalSpace))).d 1 0 = 0 := by
  rw [transferTriangulation_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ChainComplex.truncate_map_f, Category.assoc, Category.assoc, HomologicalComplex.Hom.comm,
    transfer_f_zero_comp_d_assoc, Limits.zero_comp, Limits.comp_zero]

/-- `transferTriangulation` followed by the map of singular chains of the first projection
$X \times F \to X$ is the transfer for `X` followed by the triangulation map of `τ` and the
isomorphism with singular chains: the projection undoes the pairing with the section, and the
other maps are natural in the space. -/
theorem transferTriangulation_comp_truncate_map_fst :
    transferTriangulation X R e τ hτ w ≫ ChainComplex.truncate.map ((singularChains R).map
        (TopCat.ofHom (X := TopCat.of (X × ULift.{0} circleUniversalSpace)) (Y := TopCat.of X)
          ContinuousMap.fst)) =
      transfer X R w ≫ ChainComplex.truncate.map
        (τ.chainsToSimplicial _ R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of X) R).hom) := by
  have hfst : ∀ (c : Circle) (x : X × ULift.{0} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x := fun _ _ => rfl
  rw [transferTriangulation_def, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← τ.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom, Functor.map_comp,
    reassoc_of% (transfer_comp_truncate_map_chainsMap w _ hfst),
    ← MFSet.Family.chainsMap_comp_assoc, pairSection_comp_equivariantFamilyMap_fst,
    MFSet.Family.chainsMap_id, Category.id_comp]

variable (Y) in
/-- **The orbit of the first component of an equivariant map.** For a space `Z` with an action of
the circle, the first component of an equivariant map `σ` from the total cell of an index to
`Z × Y.space`, followed by the orbit projection `Z → Z/S¹`, is the orbit map of `σ`, followed by
the map `(Z × Y.space)/S¹ → Z/S¹` induced by the first projection, precomposed with the first
projection of the total cell onto the base cell: the orbit of the first component of
`σ (n, a) = a • σ (n, 0)` does not depend on `a`. -/
theorem equivariantFamilyFst_comp_circleShearBase_orbitRelQuotientMk (Z : Type)
    [TopologicalSpace Z] [MulAction Circle Z] :
    Y.equivariantFamilyFst Z ≫
        (Y.toMFSet.cellMapFamilyMap (TopCat.orbitRelQuotientMk Circle Z).hom).circleShearBase =
      Y.orbitFamilyHom Z ≫ Y.base.cellMapFamilyMap
        ((MulActionHom.fst Circle Z Y.space).orbitRelQuotientContinuousMap continuous_fst) ≫
        MFSet.cellMapFamilyHomCircleShearBase _ :=
  MFSet.Family.Hom.ext fun i σ => ContinuousMap.ext fun p => by
    simp only [MFSet.Family.comp_app, MFSet.Family.Hom.circleShearBase_app,
      MFSet.cellMapFamilyMap_app, ContinuousMap.comp_apply, orbitFamilyHom_app,
      MFSet.cellMapFamilyHomCircleShearBase_app]
    -- The orbit of `σ p` in `(Z × Y.space)/S¹` is the value of the orbit map at the base point
    -- of `p`; its image in `Z/S¹` is the orbit of the first component of `σ p`.
    have h := congrArg ((MulActionHom.fst Circle Z Y.space).orbitRelQuotientContinuousMap
      continuous_fst) (EquivariantCellMap.mk_map_eq_orbitMap σ p)
    rw [TopCat.orbitRelQuotientMk_apply, equivariantFamilyFst_app_apply]
    exact (h.symm.trans (MulActionHom.orbitRelQuotientContinuousMap_mk _ _ _)).symm

/-- **The orbit-space maps of the pairing with a section.** The morphism of families over
`Y.base` that sends an equivariant map `σ` to `X` over an index to the map
$k_\sigma : p \mapsto [\sigma(p, 0), e(p, 0)]$ from the base cell to $(X \times F)/S^1$: the
pairing with `e` (`pairSection`), the orbit maps (`orbitFamilyHom`) and the map of orbit spaces
induced by the first projection $(X \times F) \times$ `Y.space` $\to X \times F$. -/
def pairSectionOrbitFamilyHom :
    Y.equivariantFamily X ⟶
      Y.base.cellMapFamily (orbitRel.Quotient Circle (X × ULift.{0} circleUniversalSpace)) :=
  pairSection X e ≫ Y.orbitFamilyHom (X × ULift.{0} circleUniversalSpace) ≫
    Y.base.cellMapFamilyMap
      ((MulActionHom.fst Circle (X × ULift.{0} circleUniversalSpace)
        Y.space).orbitRelQuotientContinuousMap continuous_fst)

lemma pairSectionOrbitFamilyHom_def :
    pairSectionOrbitFamilyHom X e =
      pairSection X e ≫ Y.orbitFamilyHom (X × ULift.{0} circleUniversalSpace) ≫
        Y.base.cellMapFamilyMap
          ((MulActionHom.fst Circle (X × ULift.{0} circleUniversalSpace)
            Y.space).orbitRelQuotientContinuousMap continuous_fst) :=
  (rfl)

/-- `pairSectionOrbitFamilyHom` sends an equivariant map `σ` over an index `i` to the orbit map
of the pair of `σ` with the element of `e` over `i`, followed by the map of orbit spaces induced
by the first projection. -/
@[simp]
theorem pairSectionOrbitFamilyHom_app (i : Y.base.ι) (σ : (Y.equivariantFamily X).obj i) :
    (pairSectionOrbitFamilyHom X e).app i σ =
      ((MulActionHom.fst Circle (X × ULift.{0} circleUniversalSpace)
        Y.space).orbitRelQuotientContinuousMap continuous_fst).comp
        (EquivariantCellMap.orbitMap (EquivariantCellMap.pair σ (e.val i))) := by
  rw [pairSectionOrbitFamilyHom_def, MFSet.Family.comp_app, MFSet.Family.comp_app,
    pairSection_app, orbitFamilyHom_app, MFSet.cellMapFamilyMap_app]

/-- `pairSectionOrbitFamilyHom` sends an equivariant map `σ` over an index `i` to the map
$k_\sigma : p \mapsto [\sigma(p, 0), e_i(p, 0)]$. -/
theorem pairSectionOrbitFamilyHom_app_apply (i : Y.base.ι) (σ : (Y.equivariantFamily X).obj i)
    (p : Y.base.cell i) :
    (pairSectionOrbitFamilyHom X e).app i σ p =
      Quotient.mk _
        ((EquivariantCellMap.map (X := X) σ
            ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1,
          (EquivariantCellMap.map (e.val i)
            ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1) := by
  rw [pairSectionOrbitFamilyHom_app, ContinuousMap.comp_apply,
    ← orbitFamilyHom_app (X := X × ULift.{0} circleUniversalSpace), orbitFamilyHom_app_apply]
  -- `orbitRelQuotientContinuousMap_mk` cannot be rewritten here, as `continuous_fst` is stated for
  -- `Prod.fst` and not for the coercion of `MulActionHom.fst`.
  exact (MulActionHom.orbitRelQuotientContinuousMap_mk
    (MulActionHom.fst Circle (X × ULift.{0} circleUniversalSpace) Y.space) continuous_fst _).trans
      (congrArg (fun x => Quotient.mk _ (MulActionHom.fst Circle _ Y.space x))
        (EquivariantCellMap.pair_map_apply σ (e.val i) _))

/-- **`transferTriangulation` followed by the orbit projection.** Followed by the map of singular
chains of the orbit projection $X \times F \to (X \times F)/S^1$, the component of
`transferTriangulation X R e τ hτ w` in degree `n` is the map of chains of the morphism of
families that sends an equivariant map `σ` over an index to the map
$k_\sigma : p \mapsto [\sigma(p, 0), e(p, 0)]$ from the base cell to $(X \times F)/S^1$
(`pairSectionOrbitFamilyHom`), followed by the precomposition with the first projection of the
total cell (`MFSet.cellMapFamilyHomCircleShearBase`), the map of degree one
`MFSet.Family.chainsCircleShear` of `w`, the triangulation map of `τ` and the isomorphism with
singular chains, for the space $(X \times F)/S^1$. This holds because
$\pi(u \cdot x, u \cdot e) = [x, e]$
(`equivariantFamilyFst_comp_circleShearBase_orbitRelQuotientMk`), and the other maps are natural
in the space. -/
theorem transferTriangulation_f_map_orbitRelQuotientMk_apply (n : ℕ) (x : (Y.chains X R).X n) :
    (((singularChains R).map
        (TopCat.orbitRelQuotientMk Circle (X × ULift.{0} circleUniversalSpace))).f (n + 1)).hom
      (((transferTriangulation X R e τ hτ w).f n).hom x) =
    ((τ.chainsToSimplicial (orbitRel.Quotient Circle (X × ULift.{0} circleUniversalSpace)) R hτ ≫
        (MFSet.simplicialChainsIso
          (TopCat.of (orbitRel.Quotient Circle (X × ULift.{0} circleUniversalSpace))) R).hom).f
          (n + 1)).hom
      ((Y.toMFSet.cellMapFamily
          (orbitRel.Quotient Circle (X × ULift.{0} circleUniversalSpace))).chainsCircleShear R w n
        (((MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase _)).f n).hom
          (((MFSet.Family.chainsMap R (pairSectionOrbitFamilyHom X e)).f n).hom x))) := by
  -- The triangulation map and `simplicialChainsIso` are natural in the space.
  have h3 := τ.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom R hτ
    (TopCat.orbitRelQuotientMk Circle (X × ULift.{0} circleUniversalSpace)).hom
  rw [TopCat.ofHom_hom] at h3
  rw [transferTriangulation_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ChainComplex.truncate_map_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply _ (((singularChains R).map _).f (n + 1)), ← HomologicalComplex.comp_f,
    ← h3, HomologicalComplex.comp_f, ModuleCat.comp_apply, transfer_f_hom_apply,
    MFSet.chainsMap_def, ← LinearMap.comp_apply (((MFSet.Family.chainsMap R _).f (n + 1)).hom),
    MFSet.Family.chainsMap_f_comp_chainsCircleShear, LinearMap.comp_apply]
  -- The first component followed by the orbit projection is the orbit map followed by the
  -- projection of orbit spaces, precomposed with the first projection of the total cell.
  have hfam := congrArg (fun φ => ((MFSet.Family.chainsMap R (pairSection X e ≫ φ)).f n).hom x)
    (equivariantFamilyFst_comp_circleShearBase_orbitRelQuotientMk Y
      (X × ULift.{0} circleUniversalSpace))
  simp only [MFSet.Family.chainsMap_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hfam
  simp only [MFSet.Family.chainsMap_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, pairSectionOrbitFamilyHom_def, hfam]

end Space

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : Y.toMFSet.Triangulation) (hτ : τ.IsOrdered) (w : PLCell.circle.orientation ⊤)

/-- **The maps $k_\sigma$ into the Borel base.** For a circle pair `P` with ambient space `X`, the
morphism of families `pairSectionOrbitFamilyHom` for `X`, which sends an equivariant map `σ` to
`X` over an index to $k_\sigma : p \mapsto [\sigma(p, 0), e(p, 0)]$, with its target read as the
family of maps from the base cells to the ambient space $B(X)$ of the Borel base pair
`circleBorel.base.obj P`. The orbit space $(X \times F)/S^1$ is that ambient space by definition
(`circleBorel.base_obj_fst`); with this target, the maps of singular chains along $k_\sigma$ and
their composites have $B(X)$ as their codomain without a cast. -/
def pairSectionBorelFamilyHom :
    Y.equivariantFamily (CirclePair.forget.obj P).fst ⟶
      Y.base.cellMapFamily (circleBorel.base.obj P).fst :=
  pairSectionOrbitFamilyHom (CirclePair.forget.obj P).fst e

lemma pairSectionBorelFamilyHom_def :
    pairSectionBorelFamilyHom P e = pairSectionOrbitFamilyHom (CirclePair.forget.obj P).fst e :=
  (rfl)

/-- `pairSectionBorelFamilyHom` sends an equivariant map `σ` over an index `i` to the map
$k_\sigma : p \mapsto [\sigma(p, 0), e_i(p, 0)]$ into $B(X)$. -/
theorem pairSectionBorelFamilyHom_app_apply (i : Y.base.ι)
    (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i) (p : Y.base.cell i) :
    (pairSectionBorelFamilyHom P e).app i σ p =
      Quotient.mk _
        ((EquivariantCellMap.map (X := (CirclePair.forget.obj P).fst) σ
            ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1,
          (EquivariantCellMap.map (e.val i)
            ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1) :=
  pairSectionOrbitFamilyHom_app_apply _ e i σ p

/-- **The cocycle of the transfer through a triangulation.** For a circle pair `P` with ambient
space `X`: the morphism `transferTriangulation X R e τ hτ w` to the singular chains of
$X \times F$, which is the Borel total space $E(X)$, followed by the quotient map to the relative
chains of the Borel total pair of `P`, as a cocycle of degree `1` from the equivariant chains of
`Y` on `X`, with degree `n` in cochain degree $-(n+1)$, to the relative chains of the total pair
placed as `circleChains.chainsFunctor … 1` places them, degree `m` in cochain degree $1 - m$: the
cochain `ChainComplex.extendTruncateCochain` of `transferTriangulation`, followed by the
identification of $X \times F$ with the ambient space of the total pair
(`circleBorel.forget_obj_total_fst`) and `circleChains.chainsFunctorπ`. Its component from
cochain degree $-(n+1)$ is $(-1)^{n+1}$ times the component of `transferTriangulation` in degree
`n` (`transferTriangulationCocycle_v`). -/
def transferTriangulationCocycle :
    Cocycle ((Y.chains (CirclePair.forget.obj P).fst R).extend (embeddingUpIntLE (-1)))
      ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R, CirclePair.forget.obj (total.obj P))) 1 :=
  Cocycle.mk ((ChainComplex.extendTruncateCochain
      (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w)).comp
      (Cochain.ofHom (HomologicalComplex.extendMap
        ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)) (embeddingUpIntLE 1) ≫
          circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))))
      (add_zero 1)) 2 rfl (by
    rw [δ_comp_ofHom, ChainComplex.δ_extendTruncateCochain _
      (transferTriangulation_f_zero_comp_d _ R e τ hτ w), Cochain.zero_comp])

/-- The cocycle of the transfer through a triangulation is the cochain
`ChainComplex.extendTruncateCochain` of `transferTriangulation`, followed by the identification
of $X \times F$ with the ambient space of the total pair and the quotient map
`circleChains.chainsFunctorπ` to the relative chains of the Borel total pair. -/
theorem transferTriangulationCocycle_coe :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1) =
      (ChainComplex.extendTruncateCochain
          (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w)).comp
        (Cochain.ofHom (HomologicalComplex.extendMap
          ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)) (embeddingUpIntLE 1) ≫
            circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))))
        (add_zero 1) :=
  (rfl)

/-- **The components of the cocycle of the transfer through a triangulation**: from the cochain
degree $-(n+1)$ of the equivariant chains of degree `n` to the cochain degree $-n$ of the
relative chains of degree `n + 1`, it is $(-1)^{n+1}$ times the component of
`transferTriangulation` in degree `n`, read through the identifications of the terms of the
extensions, followed by the identification of $X \times F$ with the ambient space of the total
pair and the quotient map to the relative chains. -/
theorem transferTriangulationCocycle_v (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 1) = q) (hpq : p + 1 = q) :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).v p q hpq =
      ((n : ℤ) + 1).negOnePow •
        (((Y.chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).hom ≫
          (transferTriangulation (CirclePair.forget.obj P).fst R e τ hτ w).f n ≫
            (((singularChains R).obj (TopCat.of
              ((CirclePair.forget.obj P).fst × ULift.{0} circleUniversalSpace))).extendXIso _
                hq).inv ≫
              (HomologicalComplex.extendMap
                ((singularChains R).map (eqToHom (forget_obj_total_fst P).symm))
                (embeddingUpIntLE 1)).f q ≫
              (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj (total.obj P))).f q) := by
  rw [transferTriangulationCocycle_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ChainComplex.extendTruncateCochain_v _ n hp hq hpq, Units.smul_def, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, HomologicalComplex.comp_f]

/-- **The cocycle of the transfer through a triangulation, followed by the projection to `X`.**
Followed by the map of relative chains of the projection $E(X) \to X$ of Borel pairs, the cocycle
`transferTriangulationCocycle P R e τ hτ w` is the cochain `ChainComplex.extendTruncateCochain` of
the transfer for `X` followed by the triangulation map of `τ` and the isomorphism with singular
chains, followed by the quotient map to the relative chains of `P`. So its component from the
cochain degree of degree `n` is $(-1)^{n+1}$ times the transfer for `X` followed by the
triangulation map of `τ` for `X`, in degree `n` (`ChainComplex.extendTruncateCochain_v`). -/
theorem transferTriangulationCocycle_comp_proj :
    (transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).comp
        (Cochain.ofHom ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).map
          (𝟙 (ModuleCat.of R R) ×ₘ CirclePair.forget.map (proj.app P)))) (add_zero 1) =
      (ChainComplex.extendTruncateCochain (transfer (CirclePair.forget.obj P).fst R w ≫
          ChainComplex.truncate.map (τ.chainsToSimplicial _ R hτ ≫
            (MFSet.simplicialChainsIso (CirclePair.forget.obj P).fst R).hom))).comp
        (Cochain.ofHom (circleChains.chainsFunctorπ R 1 (CirclePair.forget.obj P)))
        (add_zero 1) := by
  rw [transferTriangulationCocycle_coe, Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.ofHom_comp, Category.assoc, circleChains.chainsFunctorπ_naturality,
    ← Category.assoc, ← HomologicalComplex.extendMap_comp, ← Functor.map_comp,
    eqToHom_comp_proj_app_fst, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain,
    ChainComplex.extendTruncateCochain_comp_ofHom_extendMap,
    transferTriangulation_comp_truncate_map_fst]
  -- `circleChains.chainsFunctorπ_naturality` writes its target pair as the image of `P` under
  -- the identity functor, the target of `proj.app P`.
  rfl

section Simplicial

/-! ### The projection to the orbit space, for the simplicial circle MF-set -/

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E}

/-- **`transferTriangulation` on a generator**, for the standard simplicial circle MF-set
`simplicial hE`. Let `g` be the generator of degree `n` of the equivariant chains with index a
singular simplex `f` of `E/S¹` and an equivariant map `σ` over it. The image of `r` times `g`,
with the standard orientation, under `transferTriangulation` is `r` times the pushforward of the
fundamental chain `totalFundamentalChain τ hτ R w f` of the total cell along the first component
of the pair of `σ` with the element `e_f` of the section, a map from the total cell to
$X \times F$. -/
theorem transferTriangulation_f_chainsLof (X : Type) [TopologicalSpace X] [MulAction Circle X]
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily X).obj ⟨⟨n⟩, f⟩) (r : R) :
    ((transferTriangulation X R e τ hτ w).f n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily X).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      r • (((singularChains R).map (TopCat.ofHom (ContinuousMap.fst.comp
          (EquivariantCellMap.map (EquivariantCellMap.pair σ (e.val ⟨⟨n⟩, f⟩)))))).f
          (n + 1)).hom (totalFundamentalChain τ hτ R w f) := by
  rw [singularChains_map_totalFundamentalChain, transferTriangulation_def,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply, MFSet.Family.chainsMap_f_chainsLof_apply,
    transfer_f_hom_apply, MFSet.Family.chainsMap_f_chainsLof_apply,
    MFSet.Family.chainsCircleShear_chainsLof, LinearMap.baseChange_tmul,
    TensorProduct.tmul_eq_smul_one_tmul r, map_smul, map_smul]
  -- The summands on the two sides are those of the shifts of two generators with the same index
  -- and the same orientation, whose maps are both the first component of the pair of `σ` with
  -- `e_f`.
  refine congrArg (r • ·) (congrArg _ ?_)
  congr 2
  refine MFSet.Family.Generator.ext rfl ((cast_eq _ _).trans (ContinuousMap.ext fun x => ?_))
  rw [MFSet.Family.Generator.circleShearShift_val, MFSet.Family.Generator.map_val,
    MFSet.Family.Generator.map_val, equivariantFamilyFst_app_apply, pairSection_app,
    MFSet.Family.Generator.circleShearShift_val, ContinuousMap.comp_apply, ContinuousMap.fst_apply]

/-- **`transferTriangulation` followed by the orbit projection, on a generator**, for the standard
simplicial circle MF-set `simplicial hE`. Let `g` be the generator of degree `n` of the
equivariant chains with index a singular simplex `f` of `E/S¹` and an equivariant map `σ` over it.
Followed by the map of singular chains of the orbit projection of $X \times F$, the
image of `r` times `g`, with the standard orientation, under `transferTriangulation` is `r` times
the pushforward of the projected fundamental chain `projectedFundamentalChain τ hτ R w f` along
the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^n$ to $(X \times F)/S^1$, which is
the image of `σ` under `pairSectionOrbitFamilyHom`. -/
theorem transferTriangulation_f_map_orbitRelQuotientMk_chainsLof (X : Type) [TopologicalSpace X]
    [MulAction Circle X]
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily X).obj ⟨⟨n⟩, f⟩) (r : R) :
    (((singularChains R).map
        (TopCat.orbitRelQuotientMk Circle (X × ULift.{0} circleUniversalSpace))).f (n + 1)).hom
      (((transferTriangulation X R e τ hτ w).f n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily X).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (TopCat.ofHom
          ((pairSectionOrbitFamilyHom X e).app _ σ))).f (n + 1)).hom
        (projectedFundamentalChain τ hτ R w f) := by
  rw [transferTriangulation_f_map_orbitRelQuotientMk_apply,
    MFSet.Family.chainsMap_f_chainsLof_apply,
    singularChains_map_projectedFundamentalChain τ hτ R w (n := n) f,
    TensorProduct.tmul_eq_smul_one_tmul r, map_smul, map_smul, map_smul, map_smul]
  -- The image of the generator under the morphism of families has the same index and the image
  -- of `σ` by definition (`MFSet.Family.Generator.map`); the type of the summand depends on the
  -- generator, so the two generators cannot be rewritten into each other.
  rfl

open scoped CategoryTheory.Prod in
/-- **The cocycle of the transfer through a triangulation, followed by the Borel projection, on a
generator** [Pardon2016, §8.7, proof of Lemma 8.7.10], for the standard simplicial circle MF-set
`simplicial hE`. Let `g` be the generator of degree `n` of the equivariant chains of
`simplicial hE` on the ambient space `X` of `P`, with index a singular simplex `f` of `E/S¹` and
an equivariant map `σ` over it. Followed by the map of relative chains of the Borel projection
$\pi : E(X) \to B(X)$ (the component `circleChains.borelChainMap_app` of the map whose cone is
`circleChains`), the cocycle `transferTriangulationCocycle P R e τ hτ w` sends `r` times `g`,
with the standard orientation, in cochain degree $-(n+1)$, to $(-1)^{n+1} r$ times the relative
chain of the pushforward of the projected fundamental chain `projectedFundamentalChain τ hτ R w f`
along the map $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ from $\Delta^n$ to $B(X)$, the
image of `σ` under `pairSectionBorelFamilyHom`
(`transferTriangulation_f_map_orbitRelQuotientMk_chainsLof`). -/
theorem transferTriangulationCocycle_comp_borelChainMap_v_chainsLof
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) (n : ℕ) {p q : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 1) = q) (hpq : p + 1 = q)
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    (((transferTriangulationCocycle P R e τ hτ w : Cochain _ _ 1).comp
        (Cochain.ofHom ((circleChains.chainsFunctor (ModuleCat.{0} R) 1).map
          (X := (ModuleCat.of R R, CirclePair.forget.obj (total.obj P)))
          (𝟙 (ModuleCat.of R R) ×ₘ circleBorel.app P))) (add_zero 1)).v p q hpq).hom
      ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv.hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      ((n : ℤ) + 1).negOnePow • r •
        ((circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f q).hom
          ((((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso _ hq).inv.hom
            ((((singularChains R).map (TopCat.ofHom
              ((pairSectionBorelFamilyHom P e).app _ σ))).f (n + 1)).hom
              (projectedFundamentalChain τ hτ R w f))) := by
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    transferTriangulationCocycle_v P R e τ hτ w n hp hq hpq, Units.smul_def,
    Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply, Units.smul_def]
  congr 1
  simp only [Category.assoc, Iso.inv_hom_id_apply, Iso.inv_hom_id_assoc,
    HomologicalComplex.extendMap_f _ _ hq, ConcreteCategory.comp_apply]
  rw [circleChains.chainsFunctor_map_chainsFunctorπ_f_extendXIso_inv,
    ← ConcreteCategory.comp_apply (((singularChains R).map (eqToHom _)).f (n + 1)),
    ← HomologicalComplex.comp_f, ← Functor.map_comp, eqToHom_comp_app_fst]
  -- The goal applies the maps of modules by `ConcreteCategory.hom`, the lemma by
  -- `ModuleCat.Hom.hom`, and the chains of `B(X)` as those of `(X × F)/S¹`; the map of chains of
  -- the cast `eqToHom (base_obj_fst P).symm` after the orbit map is the identity by definition.
  refine (congrArg (fun y => ((circleChains.chainsFunctorπ R 1 (circleBorel.base.obj P)).f q).hom
    ((((singularChains R).obj (circleBorel.base.obj P).fst).extendXIso _ hq).inv.hom y))
    (transferTriangulation_f_map_orbitRelQuotientMk_chainsLof R _ e τ hτ w f σ r)).trans ?_
  exact (congrArg _ (LinearMap.map_smul _ r _)).trans (LinearMap.map_smul _ r _)

/-- **`transferTriangulation` on a generator of degree `0`, up to a boundary**
[Pardon2016, §8.7, proof of Lemma 8.7.10], for the standard simplicial circle MF-set
`simplicial hE`. Let `g` be the generator of degree `0` of the equivariant chains with index a
singular `0`-simplex `f` of `E/S¹` and an equivariant map `σ` over it, and let
$v = (\sigma(\ast, 0), e_f(\ast, 0))$ be its point of $X \times F$. The image of `g`, with the
standard orientation, under `transferTriangulation` is the orbit cycle `orbitCycle _ R v w` plus
the singular boundary of the pushforward along the orbit map `circleOrbitMap v` of a singular
`2`-chain of the lifted model circle. -/
theorem exists_transferTriangulation_f_zero_chainsLof_eq_orbitCycle_add_d (X : Type)
    [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily X).obj ⟨⟨0⟩, f⟩) :
    ∃ b : ((singularChains R).obj (TopCat.uliftFunctor.{0}.obj (TopCat.of PLCell.circle))).X 2,
      ((transferTriangulation X R e τ hτ w).f 0).hom
          (MFSet.Family.chainsLof R
            (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily X).Generator 0)
            (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
        orbitCycle (TopCat.of (X × ULift.{0} circleUniversalSpace)) R
            ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
              ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1 w +
          (((singularChains R).obj (TopCat.of (X × ULift.{0} circleUniversalSpace))).d 2 1).hom
            ((((singularChains R).map (circleOrbitMap
              (Y := TopCat.of (X × ULift.{0} circleUniversalSpace))
              ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
                ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1)).f 2).hom b) := by
  set v : TopCat.of (X × ULift.{0} circleUniversalSpace) :=
    ((EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map
      ((default : PLCell.simplex.{0} 0), (0 : AddCircle (1 : ℝ)))).1
  -- The map of the pair from `Δ⁰ × S¹` is the orbit map of `v` after the second projection, by
  -- equivariance.
  have hk : TopCat.ofHom (ContinuousMap.fst.comp
      (EquivariantCellMap.map (EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)))) =
      TopCat.ofHom (ContinuousMap.ofClass
          (ConcreteCategory.hom (PLCell.simplexZeroProd PLCell.circle))) ≫
        (TopCat.isoOfHomeo (TopCat.of PLCell.circle).uliftFunctorObjHomeo).hom ≫
          circleOrbitMap v := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨p, a⟩ => ?_
    obtain rfl : p = (default : PLCell.simplex.{0} 0) :=
      Subsingleton.elim (α := PLCell.simplex.{0} 0) _ _
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, circleOrbitMap_apply]
    have := (EquivariantCellMap.pair σ (e.val ⟨⟨0⟩, f⟩)).map_add
      (default : PLCell.simplex.{0} 0) 0 a
    rw [zero_add] at this
    have ha : ConcreteCategory.hom (PLCell.simplexZeroProd PLCell.circle)
        ((default : PLCell.simplex.{0} 0), a) = a :=
      congrFun (PLCell.coe_simplexZeroProd _) _
    simpa [ha, v] using congrArg Prod.fst this
  obtain ⟨b, hb⟩ := exists_singularChains_map_totalFundamentalChain_eq_add_d τ hτ R w f
  refine ⟨b, ?_⟩
  rw [transferTriangulation_f_chainsLof, one_smul, hk,
    ← Category.assoc, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply, hb,
    map_add, orbitCycle_apply]
  -- The first summands agree: the degree `0 + 1` of the truncation is `1` by definition. The
  -- second is the naturality of the differential.
  congr 1
  exact (ConcreteCategory.congr_hom (((singularChains R).map (circleOrbitMap v)).comm 2 1) b).symm

end Simplicial

end CircleMFSet

end SymplecticGeometry
