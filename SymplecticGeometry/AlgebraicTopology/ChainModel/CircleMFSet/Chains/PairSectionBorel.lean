/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Universal

/-!
# The pairing with a section, read in the chains of the Borel construction

Let `E : Type` carry a continuous action of `Circle` whose orbit projection is a principal
bundle (`hE`), let $F = ES^1$ be `ULift circleUniversalSpace`, and let `X : Type` carry a
continuous action of `Circle`. Fix a section `e` of the family of equivariant maps of the
standard simplicial circle MF-set `S = SymplecticGeometry.CircleMFSet.simplicial hE` to `F`
(`CircleMFSet/Chains/Section.lean`).

The chain map `SymplecticGeometry.CircleMFSet.pairSectionBorel` goes from the equivariant chains
`S.chains X R` to the singular chains of the Borel construction $B(X) = (X \times F)/S^1$ of the
circle pair $(X, \emptyset)$ (`SymplecticGeometry.circleBorel.baseSpace`). It is the composite of

* the map of chains of the pairing with `e` (`SymplecticGeometry.CircleMFSet.pairSection`), to
  the equivariant chains of `S` on $X \times F$;
* the isomorphism `SymplecticGeometry.CircleMFSet.simplicialChainsIso` of these with the singular
  chains of $((X \times F) \times E)/S^1$;
* the map of singular chains of the projection $((X \times F) \times E)/S^1 \to B(X)$ that
  forgets `E` (`SymplecticGeometry.circleBorel.prodFstBase`).

On a generator `g = (f, σ)` of degree `n`, with its standard orientation, it takes the value of
the singular simplex $k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$
(`SymplecticGeometry.CircleMFSet.pairSectionBorel_f_chainsLof`,
`SymplecticGeometry.CircleMFSet.postcomp_prodFstBase_pairSection_val_apply`). This is the map
$\Psi$ in the proof of [Pardon2016, Lemma 8.7.10]. Up to the homeomorphism `ofSpaceHomeomorph` of
the ambient space of `CirclePair.ofSpace X` with `X`, $k_g$ is the image of `σ` under
`CircleMFSet.pairSectionOrbitFamilyHom`, whose values `pairSectionOrbitFamilyHom_app_apply` gives
in $(X \times F)/S^1$; `prodFstBase` is what lands it in $B(X)$ itself.

Followed instead by the projection $((X \times F) \times E)/S^1 \to (X \times E)/S^1$ that
forgets `F`, the first two maps give `simplicialChainsIso` for `X`, on the nose
(`SymplecticGeometry.CircleMFSet.chainsMap_pairSection_comp_simplicialChainsIso_hom_comp`): the
projection undoes the pairing (`CircleMFSet.pairSection_comp_equivariantFamilyMap_fst`), and
`simplicialChainsIso` is natural in the space
(`CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`). No triangulation enters here, so the
statement is exact, not up to homotopy.

When `E` is contractible, the two projections of $((X \times F) \times E)/S^1$ correspond on
homology through `SymplecticGeometry.circleBorel.universalChainsHomologyIso`
(`SymplecticGeometry.circleBorel.homologyMap_prodFstBase`): they are the maps
`circleBorel.universalSnd` and `circleBorel.universalFst` of $W = (X \times E) \times F$, after
the homeomorphism of orbit spaces that reorders the factors (`circleBorel.prodSwap`). Hence, on
homology in every degree, $\Psi$ is `simplicialChainsIso` for `X` followed by
`universalChainsHomologyIso` (`SymplecticGeometry.CircleMFSet.homologyMap_pairSectionBorel`),
the identifications through which
`SymplecticGeometry.CircleMFSet.IsSaturated.homologyIsoBorel_inv` is stated.

As `simplicialChainsIso`, everything in this file is in `Type`.

## Main definition

* `SymplecticGeometry.CircleMFSet.pairSectionBorel`: the chain map $\Psi$ from `S.chains X R` to
  the singular chains of $B(X)$.

## Main results

* `SymplecticGeometry.CircleMFSet.pairSectionBorel_f_chainsLof`: the value of $\Psi$ on a
  generator, a singular simplex, whose values
  `SymplecticGeometry.CircleMFSet.postcomp_prodFstBase_pairSection_val_apply` gives.
* `SymplecticGeometry.CircleMFSet.chainsMap_pairSection_comp_simplicialChainsIso_hom_comp`:
  followed by the projection that forgets `F` instead, the pairing and `simplicialChainsIso` give
  `simplicialChainsIso` for `X`.
* `SymplecticGeometry.CircleMFSet.homologyMap_pairSectionBorel`: on homology, $\Psi$ is
  `simplicialChainsIso` for `X` followed by `universalChainsHomologyIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry

open CirclePair

namespace CircleMFSet

open circleBorel

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)

/-- **The pairing with a section, in the chains of the Borel construction.** For a section `e`
of the family of equivariant maps of the standard simplicial circle MF-set `simplicial hE` to
$F = ES^1$, the chain map from the equivariant chains of `simplicial hE` on `X` to the singular
chains of $B(X) = (X \times F)/S^1$: the map of chains of the pairing with `e`, the isomorphism
`simplicialChainsIso` for $X \times F$, and the map of chains of the projection
$((X \times F) \times E)/S^1 \to B(X)$ that forgets `E`. -/
def pairSectionBorel :
    (simplicial hE).chains X R ⟶ (singularChains R).obj (baseSpace (ofSpace (TopCat.of X))) :=
  MFSet.Family.chainsMap R (pairSection X e) ≫
    (simplicialChainsIso hE (X × ULift.{0} circleUniversalSpace) R).hom ≫
      (singularChains R).map (prodFstBase X E)

lemma pairSectionBorel_def :
    pairSectionBorel hE X R e =
      MFSet.Family.chainsMap R (pairSection X e) ≫
        (simplicialChainsIso hE (X × ULift.{0} circleUniversalSpace) R).hom ≫
          (singularChains R).map (prodFstBase X E) :=
  (rfl)

open scoped Simplicial TensorProduct in
/-- **`pairSectionBorel` on a generator.** A generator `g` of degree `n` of the equivariant chains
of `simplicial hE` on `X`, on the standard generator of its orientation module, goes to the
singular simplex of $B(X)$, with coefficient `1`, whose map of the standard simplex is the orbit
map of the pair of `g` with the element of `e` over its index, followed by `prodFstBase`: the map
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$ for `g = (f, σ)`. -/
theorem pairSectionBorel_f_chainsLof {n : ℕ}
    (g : ((simplicial hE).equivariantFamily X).Generator n) :
    ((pairSectionBorel hE X R e).f n).hom
        (MFSet.Family.chainsLof R g (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      simplexChain (MFSet.simplicialGeneratorEquiv _ n
        (MFSet.CellMapFamily.postcomp (prodFstBase X E).hom
          ((g.map (pairSection X e)).pushforward
            (simplicialOrbitFamilyHom hE (X × ULift.{0} circleUniversalSpace))))) 1 := by
  set g' := (g.map (pairSection X e)).pushforward
    (simplicialOrbitFamilyHom hE (X × ULift.{0} circleUniversalSpace))
  rw [pairSectionBorel_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    MFSet.Family.chainsMap_f_chainsLof_apply,
    simplicialChainsIso_hom_f_chainsLof_of_pushforward_eq hE _ R _ _
      (MFSet.simplicialGenerator_simplicialGeneratorEquiv
        (X := TopCat.of (orbitRel.Quotient Circle ((X × ULift.{0} circleUniversalSpace) × E)))
        g').symm]
  refine (singularChains_map_f_simplexChain (prodFstBase X E) _ _).trans ?_
  -- The generator of the image of a singular simplex under `prodFstBase` is the image of its
  -- generator (`MFSet.simplicialGenerator_postcomp`).
  have h := MFSet.simplicialGenerator_postcomp (prodFstBase X E)
    (MFSet.simplicialGeneratorEquiv (TopCat.of _) n g')
  rw [MFSet.simplicialGenerator_simplicialGeneratorEquiv] at h
  rw [h, MFSet.simplicialGeneratorEquiv_simplicialGenerator]

/-- **The singular simplex of a generator under `pairSectionBorel`.** For a generator `g` over
the index `i`, the map of the standard simplex in `pairSectionBorel_f_chainsLof` sends a point
`p` of the base cell to the orbit of $(\sigma(p, 0)_1, (e_i(p, 0))_1)$ in $B(X)$, where `σ` is the
equivariant map of `g`: it is the map $k_g : p \mapsto [\sigma(p, 0), e_i(p, 0)]$. -/
theorem postcomp_prodFstBase_pairSection_val_apply {n : ℕ}
    (g : ((simplicial hE).equivariantFamily X).Generator n)
    (p : (simplicial hE).base.cell g.idx) :
    (MFSet.CellMapFamily.postcomp (prodFstBase X E).hom
          ((g.map (pairSection X e)).pushforward
            (simplicialOrbitFamilyHom hE (X × ULift.{0} circleUniversalSpace)))).val p =
      quotientMap _ ((ofSpaceHomeomorph (TopCat.of X)).symm
          (EquivariantCellMap.map (X := X) g.val
            ((p, (0 : AddCircle (1 : ℝ))) : ((simplicial hE).circleCell g.idx).total)).1,
        (EquivariantCellMap.map (e.val g.idx)
            ((p, (0 : AddCircle (1 : ℝ))) : ((simplicial hE).circleCell g.idx).total)).1) := by
  -- The orbit map of the pair of `g` with the element of `e`, at `p`.
  have h := (congrArg (fun f => f p) (simplicialOrbitFamilyHom_app hE
    (X × ULift.{0} circleUniversalSpace) g.idx ((pairSection X e).app g.idx g.val))).trans
    (EquivariantCellMap.orbitMap_apply (Y := simplicial hE) _ p)
  -- The left side is `prodFstBase` applied to the value of the map of the generator at `p`, by
  -- `MFSet.CellMapFamily.postcomp_val`, `MFSet.Family.Generator.pushforward_val` and
  -- `MFSet.Family.Generator.map_val`; `rw` cannot use these, since the cell of `p` is written
  -- through the index of `g` and not through that of the image generator.
  refine (congrArg (prodFstBase X E) h).trans ?_
  rw [pairSection_app, EquivariantCellMap.pair_map_apply]
  exact prodFstBase_mk X E _

/-- **The pairing with a section, followed by the projection that forgets $ES^1$.** The map of
chains of the pairing with `e`, followed by the isomorphism `simplicialChainsIso` for
$X \times F$ and the map of chains of the projection
$((X \times F) \times E)/S^1 \to (X \times E)/S^1$ of the first projection $X \times F \to X$,
is `simplicialChainsIso` for `X`. This holds as an equation of chain maps, with no
triangulation: the projection undoes the pairing, and `simplicialChainsIso` is natural in the
space. -/
theorem chainsMap_pairSection_comp_simplicialChainsIso_hom_comp
    (hfst : ∀ (c : Circle) (x : X × ULift.{0} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    MFSet.Family.chainsMap R (pairSection X e) ≫
        (simplicialChainsIso hE (X × ULift.{0} circleUniversalSpace) R).hom ≫
          (singularChains R).map (TopCat.ofHom (orbitProdMap E ContinuousMap.fst hfst)) =
      (simplicialChainsIso hE X R).hom := by
  rw [← chainsMap_comp_simplicialChainsIso_hom, ← MFSet.Family.chainsMap_comp_assoc,
    pairSection_comp_equivariantFamilyMap_fst, MFSet.Family.chainsMap_id, Category.id_comp]

/-- **`pairSectionBorel` on homology.** If `E` is contractible, then in every degree `n` the map
on homology of `pairSectionBorel` is that of the isomorphism `simplicialChainsIso` of the
equivariant chains of `simplicial hE` on `X` with the singular chains of $(X \times E)/S^1$,
followed by `circleBorel.universalChainsHomologyIso`, the identification of the homology of
$(X \times E)/S^1$ with that of $B(X)$. -/
theorem homologyMap_pairSectionBorel [ContractibleSpace E] (n : ℕ) :
    HomologicalComplex.homologyMap (pairSectionBorel hE X R e) n =
      HomologicalComplex.homologyMap (simplicialChainsIso hE X R).hom n ≫
        (universalChainsHomologyIso X E n hE R).hom := by
  have hfst : ∀ (c : Circle) (x : X × ULift.{0} circleUniversalSpace),
      ContinuousMap.fst (c • x) = c • ContinuousMap.fst x := fun _ _ => rfl
  rw [pairSectionBorel_def, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, homologyMap_prodFstBase X E n hE R hfst,
    ← chainsMap_pairSection_comp_simplicialChainsIso_hom_comp hE X R e hfst,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc,
    Category.assoc]

end CircleMFSet

end SymplecticGeometry

end
