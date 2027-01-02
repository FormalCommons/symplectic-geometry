/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TriangulatedTransfer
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
(`SymplecticGeometry.CircleMFSet.pairSectionBorel_f_chainsLof`). This is the map
$\Psi$ in the proof of [Pardon2016, Lemma 8.7.10]. The map $k_g$ is the image of `σ` under
`CircleMFSet.pairSectionOrbitFamilyHom`, whose values `pairSectionOrbitFamilyHom_app_apply` gives
in $(X \times F)/S^1$, followed by the homeomorphism
`SymplecticGeometry.circleBorel.baseSpaceOfSpaceHomeomorph` of $B(X)$ with that orbit space,
inverted. The two spaces are not equal as written: $B(X)$ is the orbit space of the action of
`Circle` that `CirclePair.mulAction` reads off the circle pair `CirclePair.ofSpace X`, and that
action is the given one on `X` only through the lemmas of `CirclePair`.
For the same reason, `CircleMFSet.pairSectionBorelFamilyHom` for the pair `CirclePair.ofSpace X`
does not take the generators of `S.equivariantFamily X`: its source is the family of equivariant
maps for the action `CirclePair.mulAction`.

Because of this, for the ambient space `X` of a circle pair `P`, read through
`baseSpaceOfSpaceHomeomorph` in the chains of the Borel base `(circleBorel.base.obj P).fst`, the
value on a generator `g = (f, σ)` is the pushforward along $k_g$, the image of `σ` under
`CircleMFSet.pairSectionBorelFamilyHom`, of the identity simplex `MFSet.identitySimplex` of
$\Delta^n$ (`SymplecticGeometry.CircleMFSet.singularChains_map_pairSectionBorel_f_chainsLof`).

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
the map of orbit spaces that reorders the factors (`circleBorel.prodSwap`). Hence, on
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
  generator, the singular simplex of the image of the generator under
  `CircleMFSet.pairSectionOrbitFamilyHom`.
* `SymplecticGeometry.CircleMFSet.singularChains_map_pairSectionBorel_f_chainsLof`: for the ambient
  space of a circle pair, the same value in the chains of the Borel base, as the pushforward of
  the identity simplex along $k_g$.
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
/-- **`pairSectionBorel` on a generator.** A generator `g = (f, σ)` of degree `n` of the
equivariant chains of `simplicial hE` on `X`, on the standard generator of its orientation module,
goes to the singular simplex of $B(X)$, with coefficient `1`, of the map
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$: the image of `g` under `pairSectionOrbitFamilyHom`, a
map to $(X \times F)/S^1$, read on the simplex of `f` and followed by the homeomorphism of
$(X \times F)/S^1$ with $B(X)$ (`baseSpaceOfSpaceHomeomorph`). -/
theorem pairSectionBorel_f_chainsLof {n : ℕ}
    (g : ((simplicial hE).equivariantFamily X).Generator n) :
    ((pairSectionBorel hE X R e).f n).hom
        (MFSet.Family.chainsLof R g (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      simplexChain (MFSet.simplicialGeneratorEquiv _ n
        (MFSet.CellMapFamily.postcomp (baseSpaceOfSpaceHomeomorph X).symm.toContinuousMap
          (MFSet.CellMapFamily.pushforward (MFSet.singularToSimplicial (orbitRel.Quotient Circle E))
            (g.map (pairSectionOrbitFamilyHom X e))))) 1 := by
  set g' := (g.map (pairSection X e)).pushforward
    (simplicialOrbitFamilyHom hE (X × ULift.{0} circleUniversalSpace))
  -- The generator that the two chain maps and `prodFstBase` give is that of the statement: at a
  -- point `p` of the base cell, both maps of the standard simplex take the value $k_g(p)$.
  have hg : MFSet.CellMapFamily.postcomp (prodFstBase X E).hom g' =
      MFSet.CellMapFamily.postcomp (baseSpaceOfSpaceHomeomorph X).symm.toContinuousMap
        (MFSet.CellMapFamily.pushforward (MFSet.singularToSimplicial (orbitRel.Quotient Circle E))
          (g.map (pairSectionOrbitFamilyHom X e))) := by
    refine MFSet.Family.Generator.ext rfl (ContinuousMap.ext fun p => ?_)
    rw [cast_eq]
    -- The left side is `prodFstBase` applied to the orbit map of the pair of `g` with `e` at `p`,
    -- and the right side the inverse homeomorphism applied to the image of `g` under
    -- `pairSectionOrbitFamilyHom` at `p`, by `MFSet.CellMapFamily.postcomp_val` and
    -- `MFSet.Family.Generator.pushforward_val`; `rw` cannot use these, since `p` is typed as a
    -- point of the cell of the index of the right side, not of that of `g`.
    refine (congrArg (prodFstBase X E) (congrArg (fun f => f p) (simplicialOrbitFamilyHom_app hE
      (X × ULift.{0} circleUniversalSpace) g.idx ((pairSection X e).app g.idx g.val)))).trans ?_
    refine (prodFstBase_apply X E _).trans (congrArg (baseSpaceOfSpaceHomeomorph X).symm ?_)
    refine Eq.trans ?_ ((MFSet.CellMapFamily.pushforward_val_apply
      (MFSet.singularToSimplicial (orbitRel.Quotient Circle E))
      (g.map (pairSectionOrbitFamilyHom X e)) p).trans
        (congrArg ((pairSectionOrbitFamilyHom X e).app g.idx g.val)
          (MFSet.inv_singularToSimplicial_iso_apply g.idx p))).symm
    rw [pairSectionOrbitFamilyHom_app, pairSection_app]
    exact (ContinuousMap.comp_apply _ _ p).symm
  rw [← hg, pairSectionBorel_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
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

section Pair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

open scoped TensorProduct in
/-- **`pairSectionBorel` on a generator, as a pushforward of the identity simplex.** Let `P` be a
circle pair with ambient space `X`, and `g = (f, σ)` a generator of degree `n` of the
equivariant chains of `simplicial hE` on `X`. The image of `r` times `g`, with the standard
orientation, under `pairSectionBorel`, read in the singular chains of the ambient space $B(X)$
of the Borel base pair `circleBorel.base.obj P` through `baseSpaceOfSpaceHomeomorph`, is `r`
times the pushforward of the identity singular simplex of $\Delta^n$ along
$k_g : p \mapsto [\sigma(p, 0), e_f(p, 0)]$, the image of `σ` under
`pairSectionBorelFamilyHom`. -/
theorem singularChains_map_pairSectionBorel_f_chainsLof (P : CirclePair.{0}) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    (((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        (baseSpaceOfSpaceHomeomorph (CirclePair.forget.obj P).fst).toContinuousMap)).f n).hom
      (((pairSectionBorel hE (CirclePair.forget.obj P).fst R e).f n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
            ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
          (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
          (simplexChain (MFSet.identitySimplex n) 1) := by
  conv_lhs => rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
  rw [map_smul, map_smul, map_smul,
    pairSectionBorel_f_chainsLof, singularChains_map_f_simplexChain,
    singularChains_map_f_simplexChain]
  congr 2
  refine (MFSet.simplicialGeneratorEquiv _ n).symm.injective ?_
  rw [MFSet.simplicialGeneratorEquiv_symm_apply, MFSet.simplicialGeneratorEquiv_symm_apply,
    ← MFSet.simplicialGenerator_postcomp, ← MFSet.simplicialGenerator_postcomp,
    MFSet.simplicialGenerator_simplicialGeneratorEquiv, MFSet.CellMapFamily.postcomp_postcomp]
  refine MFSet.CellMapFamily.generator_ext rfl fun x => ?_
  rw [MFSet.CellMapFamily.postcomp_val, ContinuousMap.comp_apply, TopCat.hom_ofHom,
    ContinuousMap.comp_apply]
  -- The left side is `baseSpaceOfSpaceHomeomorph` applied to its inverse; its target is read as
  -- `(circleBorel.base.obj P).fst`, so `TopCat.hom_ofHom` does not rewrite it.
  refine (Homeomorph.apply_symm_apply _ _).trans ?_
  refine (MFSet.CellMapFamily.pushforward_val_apply
    (MFSet.singularToSimplicial (orbitRel.Quotient Circle E))
    (MFSet.Family.Generator.map (pairSectionOrbitFamilyHom (CirclePair.forget.obj P).fst e)
      ⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩) x).trans
    ((congrArg ((pairSectionOrbitFamilyHom (CirclePair.forget.obj P).fst e).app _ σ)
      (MFSet.inv_singularToSimplicial_iso_apply _ x)).trans ?_)
  rw [MFSet.CellMapFamily.postcomp_val, ContinuousMap.comp_apply,
    MFSet.simplicialGenerator_val_identitySimplex, pairSectionBorelFamilyHom_def]
  congr 1
  exact ((ContinuousMap.id_apply _).trans ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans
    (ConcreteCategory.id_apply x))).symm

end Pair

end CircleMFSet

end SymplecticGeometry

end
