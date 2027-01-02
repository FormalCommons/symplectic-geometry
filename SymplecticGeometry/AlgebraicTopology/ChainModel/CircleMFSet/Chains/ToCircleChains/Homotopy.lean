/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.PairSectionBorel
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
public import TauCeti.Algebra.Homology.Embedding.Extend

/-!
# The comparison of `toCircleChains` with the pairing with a section

For the standard simplicial circle MF-set `simplicial hE`, a circle pair `P` with ambient space
$X$ and a section `e` of the family of equivariant maps of `simplicial hE` to $ES^1$, the chain
map `SymplecticGeometry.CircleMFSet.toCircleChains` followed by the comparison map
`SymplecticGeometry.circleChains.thomComparison` is to be compared with the map $\Psi$ of the
proof of [Pardon2016, Lemma 8.7.10], which sends a generator `g = (f, σ)` of degree `n` to the
pushforward along $k_g : \Delta^n \to B(X)$ of the identity simplex of $\Delta^n$.

This file places $\Psi$ where the two can be compared. The map `CircleMFSet.pairSectionBorel`
is a chain map of `ℕ`-graded complexes into the singular chains of $B(X)$. Followed by the
homeomorphism `circleBorel.baseSpaceOfSpaceHomeomorph` onto the ambient space of the Borel base
pair, the quotient map to the chains relative to its subspace and the identification
`TopPair.singularChainComplexFunctor_obj_obj`, it lands in the relative chains of the Borel base
pair. Extending both sides to `ℤ`, with degree `n` in cochain degree $-(n+1)$, and identifying
the extension of the relative chains along `embeddingUpIntLE (-1)` with their extension along
`embeddingDownAdd 2` and then `embeddingUpIntLE 1` (Tau Ceti's
`HomologicalComplex.extendExtendIso`), gives a chain map
`SymplecticGeometry.CircleMFSet.pairSectionBaseChains` with the source of `toCircleChains` and
the target `(circleChains.baseChains R).obj P` of `(circleChains.thomComparison R).app P`.

Its component out of cochain degree $-(n+1)$ is the composite above in degree `n`, between the
identifications of the terms of the extensions
(`SymplecticGeometry.CircleMFSet.pairSectionBaseChains_f`), and it sends `r` times a generator
`(f, σ)` of degree `n` to `r` times the relative chain of the pushforward of the identity simplex
of $\Delta^n$ along $k_g$ (`SymplecticGeometry.CircleMFSet.pairSectionBaseChains_f_chainsLof`),
in the form in which `CircleMFSet.thomComparison_app_f_toCircleChains_f_chainsLof` gives the
image of the generator under `toCircleChains` followed by `thomComparison`, with the identity
simplex in place of the carrier chain.

## Main definitions

* `SymplecticGeometry.CircleMFSet.pairSectionBaseChains`: the chain map $\Psi$, from the
  equivariant chains read in the cochain degrees $-1 - \bullet$ to the base chains of `P`.

## Main results

* `SymplecticGeometry.CircleMFSet.pairSectionBaseChains_f`: its components.
* `SymplecticGeometry.CircleMFSet.pairSectionBaseChains_f_chainsLof`: its value on a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex ComplexShape TauCeti MulAction
open scoped TensorProduct

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)

/-- **The pairing with a section, in the base chains of a circle pair** [Pardon2016, §8.7, proof
of Lemma 8.7.10]. For a circle pair `P` with ambient space `X`: the chain map from the equivariant
chains of `simplicial hE` on `X`, with degree `n` in cochain degree $-(n+1)$, to the base chains
`(circleChains.baseChains R).obj P`, the relative chains of the Borel base pair with degree `n` in
the same cochain degree. It is `pairSectionBorel hE X R e`, followed by the pushforward along
the homeomorphism `baseSpaceOfSpaceHomeomorph` onto the ambient space of the Borel base pair and
the quotient map to its relative chains, extended to `ℤ` and read in the base chains through
`HomologicalComplex.extendExtendIso`. -/
def pairSectionBaseChains :
    ((simplicial hE).chains (CirclePair.forget.obj P).fst R).extend (embeddingUpIntLE (-1)) ⟶
      (circleChains.baseChains R).obj P :=
  extendMap (pairSectionBorel hE (CirclePair.forget.obj P).fst R e ≫
      (singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        (baseSpaceOfSpaceHomeomorph (CirclePair.forget.obj P).fst).toContinuousMap) ≫
      (circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
        (circleBorel.base.obj P) (ModuleCat.of R R)).symm) (embeddingUpIntLE (-1)) ≫
    (extendExtendIso (fun _ => by simp; lia) _).inv

lemma pairSectionBaseChains_def :
    pairSectionBaseChains P R e =
      extendMap (pairSectionBorel hE (CirclePair.forget.obj P).fst R e ≫
          (singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
            (baseSpaceOfSpaceHomeomorph (CirclePair.forget.obj P).fst).toContinuousMap) ≫
          (circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R) ≫
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
            (circleBorel.base.obj P) (ModuleCat.of R R)).symm) (embeddingUpIntLE (-1)) ≫
        (extendExtendIso (fun _ => by simp; lia) _).inv :=
  (rfl)

/-- **The components of `pairSectionBaseChains`.** Out of the cochain degree $-(n+1)$ of the
equivariant chains of degree `n`, the chain map `pairSectionBaseChains P R e` is
`pairSectionBorel` in degree `n`, followed by the pushforward along `baseSpaceOfSpaceHomeomorph`,
the quotient map to the relative chains of the Borel base pair and the identification
`TopPair.singularChainComplexFunctor_obj_obj`, read through the identifications of the terms of
the extensions: the relative chains of degree `n` are the term of degree `n + 2` of their
extension along `embeddingDownAdd 2`, which sits in cochain degree $-(n+1)$. -/
theorem pairSectionBaseChains_f (n : ℕ) {p : ℤ} (hp : (embeddingUpIntLE (-1)).f n = p)
    (hq : (embeddingUpIntLE 1).f (n + 2) = p) :
    (pairSectionBaseChains P R e).f p =
      (((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).hom ≫
        (pairSectionBorel hE (CirclePair.forget.obj P).fst R e).f n ≫
        ((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
          (baseSpaceOfSpaceHomeomorph (CirclePair.forget.obj P).fst).toContinuousMap)).f n ≫
        ((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n ≫
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
          (circleBorel.base.obj P) (ModuleCat.of R R)).symm).f n ≫
        ((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extendXIso
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) (by simp)).inv ≫
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extend
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ)))).extendXIso
              (embeddingUpIntLE 1) hq).inv := by
  -- The term of degree `(embeddingDownAdd 2).f n` of the extension, which
  -- `extendExtendXIso_inv` uses, is that of degree `n + 2` only up to a propositional equality.
  have key : ∀ {i : ℕ} (h : (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))).f n = i)
      (h' : (embeddingUpIntLE 1).f i = p),
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extendXIso _ h).inv ≫
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extend
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ)))).extendXIso _ h').inv =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extendXIso _ rfl).inv ≫
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extend
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ)))).extendXIso _
              (by simp at hp ⊢; lia)).inv := by
    rintro _ rfl _
    rfl
  rw [pairSectionBaseChains_def, comp_f, extendMap_f _ _ hp, extendExtendIso_inv_f,
    extendExtendXIso_inv _ _ hp, key (by simp) hq]
  simp only [comp_f, Category.assoc, Iso.inv_hom_id_assoc]
  -- The composite of the quotient map and `eqToHom` is read between complexes that are only
  -- definitionally the relative chains, so `simp` and `rw` do not split it, and the two sides
  -- agree only up to these complexes after `erw` has.
  erw [comp_f, Category.assoc]
  rfl

/-- **The value of `pairSectionBaseChains` on a generator** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g` be the generator of degree `n` of the equivariant chains of
`simplicial hE` on the ambient space `X` of `P`, with index a singular simplex `f` of `E/S¹` and
an equivariant map `σ` over it, and `r : R`. The chain map `pairSectionBaseChains P R e` sends `r`
times `g`, with the standard orientation, in cochain degree $-(n+1)$, to `r` times the relative
chain of the Borel base pair of the pushforward of the identity simplex of $\Delta^n$ along
$k_g$ (the image of `σ` under `pairSectionBorelFamilyHom`), in the same cochain degree of
`(circleChains.baseChains R).obj P`. -/
theorem pairSectionBaseChains_f_chainsLof (n : ℕ) {p : ℤ}
    (hp : (embeddingUpIntLE (-1)).f n = p) (hq : (embeddingUpIntLE 1).f (n + 2) = p)
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    ((pairSectionBaseChains P R e).f p).hom
        ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv.hom
          (MFSet.Family.chainsLof R
            (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
            (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))) =
      r • (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extend
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ)))).extendXIso
              (embeddingUpIntLE 1) hq).inv.hom
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extendXIso
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) (by simp)).inv.hom
          (((eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
              (circleBorel.base.obj P) (ModuleCat.of R R)).symm).f n).hom
            ((((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n).hom
              ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
                ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
                (simplexChain (MFSet.identitySimplex n) 1))))) := by
  rw [pairSectionBaseChains_f P R e n hp hq]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [singularChains_map_pairSectionBorel_f_chainsLof]
  rw [map_smul]
  -- The left side applies the composite of the last four maps, the right side each in turn; the
  -- two sides read the terms of the relative chains through different but definitionally equal
  -- complexes, so `ModuleCat.hom_comp` splits the composite only up to these, and `rfl` closes.
  rfl

end CircleMFSet

end SymplecticGeometry

end
