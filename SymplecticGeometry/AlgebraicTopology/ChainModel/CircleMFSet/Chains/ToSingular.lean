/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic

/-!
# From the equivariant chains of a circle MF-set to the singular chains of the orbit space

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. For an ordered triangulation
`τ` of the base MF-set `Y.base` (`SymplecticGeometry.MFSet.Triangulation.IsOrdered`), this file
defines the chain map `SymplecticGeometry.CircleMFSet.chainsToSingular` from the equivariant chains
of `Y` on `X` to the singular chains of the orbit space `(X × Y.space)/S¹`, used in the proof of
[Pardon2016, Lemma 8.7.10]. It is the composite of three maps:

* the map of chains of the orbit maps `SymplecticGeometry.CircleMFSet.orbitFamilyHom`, which sends
  an equivariant map over a base cell to its continuous map from the base cell to the orbit
  space, so to a chain of the MF-set `Y.base` on the orbit space;
* the chain map `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of `τ` to the chains of
  the standard simplicial MF-set on the orbit space, which sends a generator to the pushforward of
  the fundamental chain of its triangulated cell;
* the isomorphism `SymplecticGeometry.MFSet.simplicialChainsIso` of those chains with the singular
  chains.

On the summand of a generator it is the singular chain read from the fundamental simplicial chain
of its triangulated cell along its orbit map
(`SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`). It is natural in continuous
equivariant maps `f : X → X'` (`SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingular`),
since each of the three maps is: the orbit maps by
`SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_orbitFamilyHom`, `chainsToSimplicial`
by `SymplecticGeometry.MFSet.Triangulation.chainsMap_comp_chainsToSimplicial` and the isomorphism
with singular chains by `SymplecticGeometry.MFSet.chainsMap_comp_simplicialChainsIso_hom`. The
composite and its naturality follow those of `SymplecticGeometry.CircleMFSet.simplicialChainsIso`
and `SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`, with
`chainsToSimplicial` in place of the map of chains of a morphism of families over
`MFSet.singularToSimplicial`.

Let `E = Y.space` and let `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` be a morphism from the
standard simplicial circle MF-set whose map of spaces is the identity. Composed with the map of
equivariant chains of `F`,
`chainsToSingular` is computed on the singular side
(`SymplecticGeometry.CircleMFSet.chainsPushforward_comp_chainsToSingular`): the orbit map of the
image under `F` of an equivariant map is its orbit map read through the isomorphism of base cells
of `F` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_pushforward_apply`). For a
singular simplex `f` of `E/S¹` of dimension `n`, the singular chain
`SymplecticGeometry.CircleMFSet.simplexFundamentalChain` of the standard `n`-simplex is the
fundamental chain of the triangulated cell of the image of `f` under `F`, read on the standard
simplex. Through the isomorphism `SymplecticGeometry.CircleMFSet.simplicialChainsIso`, the
composite sends a singular simplex `φ` of `(X × E)/S¹` to the pushforward along `φ` of this chain
for `f = q ∘ φ`, where `q` is the map of orbit spaces of the second projection: `φ` is the orbit
map of exactly one generator, and the steps above are natural in the space
(`MFSet.chainsMap_comp_chainsPushforward`,
`SymplecticGeometry.MFSet.Triangulation.chainsMap_comp_chainsToSimplicial`,
`SymplecticGeometry.MFSet.chainsMap_comp_simplicialChainsIso_hom`).

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe, and the base MF-set of a circle MF-set is in `Type`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.chainsToSingular`: the chain map from the equivariant chains of
  `Y` on `X` to the singular chains of `(X × Y.space)/S¹`, for an ordered triangulation of
  `Y.base`.
* `SymplecticGeometry.CircleMFSet.simplexFundamentalChain`: the chain of the standard simplex of a
  singular simplex of `Y.space/S¹`, for a morphism from the simplicial circle MF-set and an ordered
  triangulation of `Y.base`.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsToSingular_f_chainsLof_tmul`: the chain map on the summand
  of a generator.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingular`: the chain map is natural in
  continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_comp_chainsToSingular_f_simplexChain`:
  after the pushforward from the simplicial circle MF-set, `chainsToSingular` sends a singular
  simplex `φ` to the pushforward along `φ` of `simplexFundamentalChain`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proofs of
  Lemmas 8.7.7 and 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti
open scoped Simplicial TensorProduct

namespace SymplecticGeometry.CircleMFSet

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

/-- **The chain map from the equivariant chains of a circle MF-set to the singular chains of the
orbit space**, for an ordered triangulation `τ` of the base MF-set `Y.base`: the map of chains of
the orbit maps (`CircleMFSet.orbitFamilyHom`), which reads the equivariant chains of `Y` on `X` as
chains of `Y.base` on `(X × Y.space)/S¹`, followed by the chain map
`MFSet.Triangulation.chainsToSimplicial` of `τ` and the isomorphism `MFSet.simplicialChainsIso` of
the chains of the standard simplicial MF-set with the singular chains. -/
def chainsToSingular :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
    τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
      (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom

/-- `SymplecticGeometry.CircleMFSet.chainsToSingular` unfolded. -/
theorem chainsToSingular_def :
    chainsToSingular τ hτ X R =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom :=
  (rfl)

variable {X R} in
/-- **`chainsToSingular` on the summand of a generator**: it sends `r ⊗ z` in the summand of a
generator `g` to the singular chain that corresponds to `r` tensor the fundamental simplicial chain
of the top stratum of the triangulated cell `τ.cell g.idx` along the orbit map of `g`, of the
transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSingular_f_chainsLof_tmul {n : ℕ} (g : (Y.equivariantFamily X).Generator n)
    (r : R) (z : (Y.base.cell g.idx).orientation ⊤) :
    ((chainsToSingular τ hτ X R).f n).hom (MFSet.Family.chainsLof R g (r ⊗ₜ z)) =
      (MFSet.simplicialChainsToSingular (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R
        n).hom (r ⊗ₜ MFSet.fundamentalSimplicialChain (τ.cell g.idx)
          (τ.generatorMap (g.map (Y.orbitFamilyHom X))) ⊤
          ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
          (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z)) := by
  rw [chainsToSingular_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.Family.chainsMap R (Y.orbitFamilyHom X)).f n).hom,
    MFSet.Family.chainsMap_f_chainsLof, MFSet.simplicialChainsIso_hom_f]
  -- The image of `g` under the orbit maps has the index of `g` (`MFSet.Family.Generator.map_idx`,
  -- true by definition), on which the type of `z` depends, so the equation is used by `exact`.
  exact congrArg _ (τ.chainsToSimplicial_f_chainsLof_tmul R hτ (g.map (Y.orbitFamilyHom X)) r z)

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

/-- **`chainsToSingular` is natural in the space**: for a continuous equivariant map
`f : X → X'`, the map of equivariant chains induced by `f` followed by `chainsToSingular` on `X'`
is `chainsToSingular` on `X` followed by the map of singular chains induced by the map of orbit
spaces `(X × Y.space)/S¹ → (X' × Y.space)/S¹` of `f × id` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_chainsToSingular (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ chainsToSingular τ hτ X' R =
      chainsToSingular τ hτ X R ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap Y.space f hf)) := by
  rw [chainsToSingular_def, chainsToSingular_def, ← MFSet.Family.chainsMap_comp_assoc,
    equivariantFamilyMap_comp_orbitFamilyHom, MFSet.Family.chainsMap_comp, Category.assoc,
    MFSet.Family.chainsMap_cellMapFamilyMap,
    MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc]
  exact congrArg (fun φ => _ ≫ _ ≫ φ) (MFSet.chainsMap_comp_simplicialChainsIso_hom R
    (TopCat.ofHom (orbitProdMap Y.space f hf)))


/-! ### After the pushforward from the simplicial circle MF-set -/

namespace EquivariantCellMap

variable {Z : CircleMFSet.{0}}

/-- **The orbit map of the image of an equivariant map** `σ` under a morphism of circle MF-sets
`f : Y ⟶ Z`, at a point `n` of the base cell of `(Hom.base f).map i`: the orbit of the value of
`σ` at `(m, 0)`, where `m` is the image of `n` under the inverse of the isomorphism of base cells
`(Hom.base f).iso i`, with the map of spaces of `f` applied to the second component. -/
theorem orbitMap_pushforward_apply (f : Y ⟶ Z) {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (n : Z.base.cell ((Hom.base f).map i)) :
    (σ.pushforward f).orbitMap n =
      Quotient.mk _ (Prod.map id (Hom.spaceMap f)
        (σ.map ((inv ((Hom.base f).iso i) n, (0 : AddCircle (1 : ℝ))) :
          (Y.circleCell i).total))) := by
  set q := inv (CircleCell.Hom.totalIso (Hom.cellHom f i))
    ((n, (0 : AddCircle (1 : ℝ))) : (Z.circleCell ((Hom.base f).map i)).total) with hq
  -- The isomorphism of total cells acts on the first component by the isomorphism of base cells.
  have h1 : q.1 = inv ((Hom.base f).iso i) n := by
    have h := congrArg Prod.fst (IsIso.inv_hom_id_apply
      (CircleCell.Hom.totalIso (Hom.cellHom f i))
      ((n, (0 : AddCircle (1 : ℝ))) : (Z.circleCell ((Hom.base f).map i)).total))
    rw [CircleCell.Hom.totalIso_apply, Hom.cellHom_baseIso, ← hq] at h
    replace h : (Hom.base f).iso i q.1 = n := h
    rw [← h, IsIso.hom_inv_id_apply]
  have h2 := σ.map_add q.1 0 q.2
  rw [zero_add] at h2
  rw [orbitMap_apply, pushforward_map_apply, ← hq,
    show q = ((q.1, q.2) : (Y.circleCell i).total) from rfl, h2, h1]
  exact Quotient.sound (orbitRel_apply.mpr
    ⟨q.2.toCircle, Prod.ext rfl (Hom.spaceMap_smul f _ _).symm⟩)

end EquivariantCellMap

/-- **The chain `c f` of the standard simplex** of a singular simplex `f` of `E/S¹`, where
`E = Y.space`, for a morphism `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` and an ordered
triangulation `τ` of `Y.base`: the singular `n`-chain of the standard `n`-simplex obtained from
the generator of the chains of `MFSet.singular (E/S¹)` on the standard simplex at the index
`(n, f)`, with the identity map and the standard orientation, by the pushforward along
`Hom.base F`, the chain map `MFSet.Triangulation.chainsToSimplicial` of `τ` and the isomorphism
`MFSet.simplicialChainsIso` with singular chains. It is the fundamental chain of the triangulated
cell of `(Hom.base F).map (n, f)`, read on the standard simplex through the isomorphism of cells
`(Hom.base F).iso (n, f)`. -/
def simplexFundamentalChain (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle Y.space)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X n :=
  ((MFSet.chainsPushforward (PLCell.simplex.{0} n) R (Hom.base F) ≫
      τ.chainsToSimplicial (PLCell.simplex.{0} n) R hτ ≫
        (MFSet.simplicialChainsIso (TopCat.of (PLCell.simplex.{0} n)) R).hom).f n).hom
    (MFSet.Family.chainsLof R
      (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
        ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
          (PLCell.simplex.{0} n)).Generator n)
      (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤))

/-- `SymplecticGeometry.CircleMFSet.simplexFundamentalChain` unfolded. -/
theorem simplexFundamentalChain_def (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle Y.space)) :
    simplexFundamentalChain τ hτ R F f =
      ((MFSet.chainsPushforward (PLCell.simplex.{0} n) R (Hom.base F) ≫
          τ.chainsToSimplicial (PLCell.simplex.{0} n) R hτ ≫
            (MFSet.simplicialChainsIso (TopCat.of (PLCell.simplex.{0} n)) R).hom).f n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
            ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
              (PLCell.simplex.{0} n)).Generator n)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) :=
  (rfl)

/-- **`chainsToSingular` after the pushforward from the simplicial circle MF-set**: for
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` whose map of spaces is the identity of `Y.space`,
the map of equivariant chains of `F` followed by `chainsToSingular τ hτ` is the map of chains of
the orbit maps of `simplicial Y.hasPrincipalOrbitBundle`, followed by the pushforward along
`Hom.base F` of the chains on `(X × Y.space)/S¹`, the chain map
`MFSet.Triangulation.chainsToSimplicial` of `τ` and `MFSet.simplicialChainsIso`: the orbit map of
the image of an equivariant map under `F` is its orbit map read through the isomorphism of base
cells of `F`. -/
theorem chainsPushforward_comp_chainsToSingular (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    chainsPushforward X R F ≫ chainsToSingular τ hτ X R =
      MFSet.Family.chainsMap R ((simplicial Y.hasPrincipalOrbitBundle).orbitFamilyHom X) ≫
        MFSet.chainsPushforward (orbitRel.Quotient Circle (X × Y.space)) R (Hom.base F) ≫
          τ.chainsToSimplicial (orbitRel.Quotient Circle (X × Y.space)) R hτ ≫
            (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
              R).hom := by
  rw [chainsToSingular_def, chainsPushforward_def, MFSet.chainsPushforward_def]
  refine (MFSet.Family.chainsMap_comp_chainsPushforward_assoc R _ _ _ _
    (fun i σ => ContinuousMap.ext fun p => ?_) _).symm
  rw [MFSet.cellMapFamilyHomOver_app_apply, orbitFamilyHom_app, orbitFamilyHom_app,
    equivariantFamilyHomOver_app, EquivariantCellMap.orbitMap_pushforward_apply, hF,
    EquivariantCellMap.orbitMap_apply]
  -- `Prod.map id (ContinuousMap.id _)` is the identity; the space of
  -- `simplicial Y.hasPrincipalOrbitBundle` is `Y.space` only by definition, so `rw` does not see
  -- the coercion of the identity of `Y.space` here.
  rfl

variable [ContinuousSMul Circle X]

/-- **`chainsToSingular` after the pushforward from the simplicial circle MF-set, on singular
simplices** [Pardon2016, §8.7, proof of Lemma 8.7.10]. Let
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` have the identity of `E = Y.space` as map of spaces.
Read through the isomorphism `CircleMFSet.simplicialChainsIso` of the equivariant chains of
`simplicial Y.hasPrincipalOrbitBundle` with the singular chains of `(X × E)/S¹`, the map of
equivariant chains of `F`
followed by `chainsToSingular τ hτ` sends a singular `n`-simplex `φ` of `(X × E)/S¹` to the
pushforward along `φ` of the chain `simplexFundamentalChain τ hτ R F (q ∘ φ)` of the standard
simplex, where `q : (X × E)/S¹ → E/S¹` is the map of orbit spaces of the second projection. The
simplex `φ` is written here as `σ`, read on the standard simplex of the chain model through
`MFSet.simplicialGenerator`. -/
theorem chainsPushforward_comp_chainsToSingular_f_simplexChain
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space)))) _⦋n⦌) :
    (((simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F ≫
        chainsToSingular τ hτ X R).f n).hom (simplexChain σ 1) =
      (((singularChains R).map (TopCat.ofHom (MFSet.simplicialGenerator σ).val)).f n).hom
        (simplexFundamentalChain τ hτ R F (n := n)
          (((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
            continuous_snd).comp (MFSet.simplicialGenerator σ).val)) := by
  -- The generator `g` whose orbit map is `σ`.
  obtain ⟨g, hg⟩ := (bijective_pushforward_simplicialOrbitFamilyHom
    Y.hasPrincipalOrbitBundle X n).2 (MFSet.simplicialGenerator σ)
  rw [← simplicialChainsIso_hom_f_chainsLof_of_pushforward_eq _ X R g σ hg,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id_assoc, chainsPushforward_comp_chainsToSingular τ hτ R F hF,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.Family.chainsMap R _).f n).hom,
    MFSet.Family.chainsMap_f_chainsLof]
  obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
  simp only [MFSet.Family.Generator.pushforward, MFSet.singularToSimplicial_map,
    MFSet.simplicialGenerator, MFSet.Family.Generator.mk.injEq] at hg
  obtain ⟨hm, hx⟩ := hg
  obtain rfl : m = n := congrArg ULift.down hm
  replace hx := eq_of_heq hx
  rw [simplicialOrbitFamilyHom_app] at hx
  -- The singular simplex `f` of `E/S¹` is `q ∘ σ`.
  obtain rfl : f = ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
      continuous_snd).comp (MFSet.simplicialGenerator σ).val := ContinuousMap.ext fun p =>
    (mk_simplicial_map_apply _ ⟨⟨m⟩, f⟩ p).symm.trans <|
      (EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap (Y := simplicial _) x p).symm.trans <|
        (congrArg _ (DFunLike.congr_fun hx p)).trans
          (MulActionHom.orbitRelQuotientContinuousMap_apply _ continuous_snd _).symm
  -- The orbit map of `x` is the map of the generator of `σ` after the identity of the simplex.
  have key (v : C(PLCell.simplex.{0} m, orbitRel.Quotient Circle (X × Y.space)))
      (hv : v = (MFSet.simplicialGenerator σ).val) :
      MFSet.Family.chainsLof R
        (⟨⟨⟨m⟩, ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
          continuous_snd).comp (MFSet.simplicialGenerator σ).val⟩, hd, v⟩ :
          ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily _).Generator m)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) =
        ((MFSet.chainsMap R (X := PLCell.simplex.{0} m) (MFSet.simplicialGenerator σ).val).f
          m).hom (MFSet.Family.chainsLof R
            (⟨⟨⟨m⟩, ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
              continuous_snd).comp (MFSet.simplicialGenerator σ).val⟩, PLCell.simplex_dim_top,
              ContinuousMap.id _⟩ :
              ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
                (PLCell.simplex.{0} m)).Generator m)
            (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) := by
    subst hv
    rw [← LinearMap.comp_apply, MFSet.chainsMap_f_chainsLof]
    -- The map of the image of the generator is `σ` after the identity, by definition of
    -- `MFSet.CellMapFamily.postcomp`.
    rfl
  have hgen : MFSet.Family.chainsLof R (MFSet.Family.Generator.map
      ((simplicial Y.hasPrincipalOrbitBundle).orbitFamilyHom X)
        ⟨⟨⟨m⟩, ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
          continuous_snd).comp (MFSet.simplicialGenerator σ).val⟩, hd, x⟩)
        (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) =
      ((MFSet.chainsMap R (X := PLCell.simplex.{0} m) (MFSet.simplicialGenerator σ).val).f
        m).hom (MFSet.Family.chainsLof R
          (⟨⟨⟨m⟩, ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap
            continuous_snd).comp (MFSet.simplicialGenerator σ).val⟩, PLCell.simplex_dim_top,
            ContinuousMap.id _⟩ :
            ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
              (PLCell.simplex.{0} m)).Generator m)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) :=
    key _ ((orbitFamilyHom_app _ _).trans hx)
  -- The naturality of `MFSet.simplicialChainsIso`, for the map `σ` from the standard simplex.
  have hnat := MFSet.chainsMap_comp_simplicialChainsIso_hom
    (X := TopCat.of (PLCell.simplex.{0} m)) R
    (TopCat.ofHom (X := TopCat.of (PLCell.simplex.{0} m)) (MFSet.simplicialGenerator σ).val)
  rw [TopCat.hom_ofHom] at hnat
  rw [hgen, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← Category.assoc,
    MFSet.chainsMap_comp_chainsPushforward, Category.assoc,
    MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc, hnat,
    simplexFundamentalChain_def, ← Category.assoc, ← Category.assoc, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]

end SymplecticGeometry.CircleMFSet

end
