/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
import SymplecticGeometry.Topology.FiberBundle.Principal.Lift
import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitComap
import SymplecticGeometry.Topology.FiberBundle.SerreFibration

/-!
# The equivariant chains of the simplicial circle MF-set are singular chains of the orbit space

Let `E : Type` carry a continuous action of `Circle` whose orbit projection is a principal bundle
(`hE : SymplecticGeometry.HasPrincipalOrbitBundle Circle E`), and let `X : Type` carry a continuous
action of `Circle`. This file shows that the equivariant chains of the standard simplicial circle
MF-set `SymplecticGeometry.CircleMFSet.simplicial hE` on `X` are the singular chains of the orbit
space `(X × E)/S¹` [Pardon2016, §8.7, proof of Lemma 8.7.10].

The orbit maps `SymplecticGeometry.CircleMFSet.orbitFamilyHom` of `simplicial hE` send an
equivariant map over a singular simplex `(n, f)` of `E/S¹` to a map from the standard `n`-simplex
to `(X × E)/S¹`. Read on the cells of the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial` through the morphism
`SymplecticGeometry.MFSet.singularToSimplicial (E/S¹)`, whose isomorphisms of cells are identities,
they form a morphism of families over that morphism,
`SymplecticGeometry.CircleMFSet.simplicialOrbitFamilyHom`, to the family of continuous maps from
the cells of `MFSet.simplicial` to the orbit space.

This morphism is bijective on the generators of every degree
(`SymplecticGeometry.CircleMFSet.bijective_pushforward_simplicialOrbitFamilyHom`). A singular
simplex `φ` of `(X × E)/S¹` lies over the singular simplex `f` of `E/S¹` obtained by the second
projection. It lifts to a map `(a, b)` to `X × E`, since `X × E → (X × E)/S¹` is a principal bundle
(`SymplecticGeometry.HasPrincipalOrbitBundle.comap`,
`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`), and `b = θ • simplicialLift hE n f` for a
continuous `θ` to the circle (`SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`).
So `φ` is the orbit map of the equivariant map over `f` with first component `θ⁻¹ • a`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofMap`); and of no other generator, since `f`
is determined by `φ`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap`)
and an equivariant map by its orbit map
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_injective`).

Hence the map of chains along this morphism is an isomorphism
(`SymplecticGeometry.MFSet.Family.isIso_chainsPushforward`), and followed by the isomorphism of
the chains of `MFSet.simplicial` with the singular chains,
`SymplecticGeometry.MFSet.simplicialChainsIso`, it gives
`SymplecticGeometry.CircleMFSet.simplicialChainsIso`. The construction adapts that of
`SymplecticGeometry.MFSet.simplicialChainsIso`, whose orientations and face coefficients it uses
unchanged, since the isomorphisms of cells of `MFSet.singularToSimplicial` are identities.

For any circle MF-set `Y` and morphism `g` from its base to `MFSet.simplicial`, the map of chains
of the orbit maps, then that of `g`, then `MFSet.simplicialChainsIso` is a chain map
`SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom Y g` to the singular chains of
`(X × Y.space)/S¹`, natural in continuous equivariant maps of `X`
(`SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfBaseHom`). The map of
`simplicialChainsIso` is its case at `MFSet.singularToSimplicial (E/S¹)`
(`SymplecticGeometry.CircleMFSet.simplicialChainsIso_hom_eq_chainsToSingularOfBaseHom`), so it is
natural too (`SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`).

Its case on the circle MF-set of lifted simplices up to piecewise-linear shifts
`SymplecticGeometry.CircleMFSet.simplicialPL hE`, at the morphism
`SymplecticGeometry.CircleMFSet.simplicialPLBaseToSimplicial hE` that forgets the class, is the
chain map `SymplecticGeometry.CircleMFSet.simplicialPLToSingular` to the singular chains of
`(X × E)/S¹`; its orbit maps need not be injective on generators, so it need not be an
isomorphism. The morphism `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL hE` keeps the
orbit maps
(`SymplecticGeometry.CircleMFSet.orbitMap_pushforward_simplicialToSimplicialPL`), so its map of
chains followed by this chain map is `simplicialChainsIso`
(`SymplecticGeometry.CircleMFSet.chainsPushforward_comp_simplicialPLToSingular`). Pardon's proof
of [Pardon2016, Lemma 8.7.10] uses piecewise-linear simplices at this point; here the lifted
simplices are continuous, as in `SymplecticGeometry.CircleMFSet.simplicialPL`.

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe.

## Main definitions

* `SymplecticGeometry.CircleMFSet.chainsToSingularOfBaseHom`: the chain map from the equivariant
  chains of a circle MF-set to the singular chains of its orbit space, along a morphism of its base
  to `MFSet.simplicial`.
* `SymplecticGeometry.CircleMFSet.simplicialOrbitFamilyHom`: the orbit maps of `simplicial hE`, as
  a morphism of families over `MFSet.singularToSimplicial (E/S¹)`.
* `SymplecticGeometry.CircleMFSet.simplicialChainsIso`: the equivariant chains of `simplicial hE` on
  `X` are the singular chains of `(X × E)/S¹`.
* `SymplecticGeometry.CircleMFSet.simplicialPLToSingular`: the chain map from the equivariant
  chains of `simplicialPL hE` on `X` to the singular chains of `(X × E)/S¹`.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsToSingularOfBaseHom`: that chain map is
  natural in continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq`: a
  generator whose orbit map is a singular simplex `φ` lies over the singular simplex `q ∘ φ` of
  `E/S¹`, where `q` is the map of orbit spaces of the second projection.
* `SymplecticGeometry.CircleMFSet.bijective_pushforward_simplicialOrbitFamilyHom`: the morphism is
  bijective on generators.
* `SymplecticGeometry.CircleMFSet.simplicialChainsIso_hom_f_chainsLof_of_pushforward_eq`: the
  isomorphism sends the generator whose orbit map is `φ`, on the standard orientation, to `φ`.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`: the isomorphism is
  natural in continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_comp_simplicialPLToSingular`: the map of
  chains of `simplicialToSimplicialPL hE` followed by `simplicialPLToSingular` is
  `simplicialChainsIso`.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialPLToSingular`: `simplicialPLToSingular`
  is natural in continuous equivariant maps of `X`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

/-! ### Orbit maps followed by a morphism to the standard simplicial MF-set -/

section OfBaseHom

variable (Y : CircleMFSet.{0}) (g : Y.base ⟶ MFSet.simplicial.{0})
  (X : Type) [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

/-- The **chain map to singular chains along a morphism to the standard simplicial MF-set**: for a
circle MF-set `Y` and a morphism of MF-sets `g` from its base to `MFSet.simplicial`, the chain map
of complexes of `R`-modules from the equivariant chains of `Y` on `X` to the singular chains of
`(X × Y.space)/S¹` given by the map of chains of the orbit maps (`CircleMFSet.orbitFamilyHom`),
then the map of chains of `g` (`MFSet.chainsPushforward`), then the isomorphism
`MFSet.simplicialChainsIso` of the chains of `MFSet.simplicial` with the singular chains. -/
def chainsToSingularOfBaseHom :
    Y.chains X R ⟶ (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) :=
  MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
    MFSet.chainsPushforward (orbitRel.Quotient Circle (X × Y.space)) R g ≫
      (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom

/-- `CircleMFSet.chainsToSingularOfBaseHom` unfolded. -/
theorem chainsToSingularOfBaseHom_def :
    chainsToSingularOfBaseHom Y g X R =
      MFSet.Family.chainsMap R (Y.orbitFamilyHom X) ≫
        MFSet.chainsPushforward (orbitRel.Quotient Circle (X × Y.space)) R g ≫
          (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × Y.space))) R).hom :=
  (rfl)

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

/-- **`CircleMFSet.chainsToSingularOfBaseHom` is natural in the space**: for a continuous
equivariant map `f : X → X'`, the map of equivariant chains induced by `f` followed by the chain
map on `X'` is the chain map on `X` followed by the map of singular chains induced by the map of
orbit spaces `(X × Y.space)/S¹ → (X' × Y.space)/S¹` of `f × id` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_chainsToSingularOfBaseHom (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ chainsToSingularOfBaseHom Y g X' R =
      chainsToSingularOfBaseHom Y g X R ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap Y.space f hf)) := by
  rw [chainsToSingularOfBaseHom_def, chainsToSingularOfBaseHom_def,
    ← MFSet.Family.chainsMap_comp_assoc, equivariantFamilyMap_comp_orbitFamilyHom,
    MFSet.Family.chainsMap_comp, Category.assoc, MFSet.Family.chainsMap_cellMapFamilyMap,
    ← Category.assoc (MFSet.chainsMap R _), MFSet.chainsMap_comp_chainsPushforward]
  simp only [Category.assoc]
  exact congrArg (fun φ => _ ≫ _ ≫ φ) (MFSet.chainsMap_comp_simplicialChainsIso_hom R
    (TopCat.ofHom (orbitProdMap Y.space f hf)))

end OfBaseHom

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)
  (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- The **orbit maps of the standard simplicial circle MF-set**, as a morphism of families over
the morphism `MFSet.singularToSimplicial (E/S¹)` to the standard simplicial MF-set: an equivariant
map `σ` over a singular simplex `(n, f)` of `E/S¹` goes to its orbit map
`n ↦ [σ (n, 0)]` from the standard `n`-simplex to `(X × E)/S¹`
(`CircleMFSet.EquivariantCellMap.orbitMap`), read through the identity isomorphism of cells of
`MFSet.singularToSimplicial`. -/
def simplicialOrbitFamilyHom :
    ((simplicial hE).equivariantFamily X).HomOver
      (MFSet.singularToSimplicial (orbitRel.Quotient Circle E))
      (MFSet.simplicial.cellMapFamily (orbitRel.Quotient Circle (X × E))) :=
  MFSet.Family.Hom.compHomOver ((simplicial hE).orbitFamilyHom X)
    (MFSet.cellMapFamilyHomOver _ (MFSet.singularToSimplicial (orbitRel.Quotient Circle E)))

omit [ContinuousSMul Circle X] in
/-- The orbit maps of the standard simplicial circle MF-set send an equivariant map `σ` to its
orbit map. -/
@[simp]
theorem simplicialOrbitFamilyHom_app (i : (simplicial hE).base.ι)
    (σ : ((simplicial hE).equivariantFamily X).obj i) :
    (simplicialOrbitFamilyHom hE X).app i σ = EquivariantCellMap.orbitMap (Y := simplicial hE) σ :=
  ContinuousMap.ext fun n => by
    rw [simplicialOrbitFamilyHom, MFSet.Family.Hom.compHomOver_app,
      MFSet.cellMapFamilyHomOver_app_apply, MFSet.singularToSimplicial_iso, orbitFamilyHom_app]
    -- The isomorphism of cells of `MFSet.singularToSimplicial` is the identity.
    exact congrArg _ ((ConcreteCategory.congr_hom
      (IsIso.inv_id (X := PLCell.simplex.{0} i.1.down)) n).trans (ConcreteCategory.id_apply n))

omit [ContinuousSMul Circle X] in
/-- The orbit map of an equivariant map of the standard simplicial circle MF-set over a singular
simplex `f` of `E/S¹` lies over `f`: followed by the map of orbit spaces
`(X × E)/S¹ → E/S¹` of the second projection, it is `f`. -/
@[simp]
theorem orbitRelQuotientContinuousMap_snd_comp_orbitMap {i : (simplicial hE).base.ι}
    (σ : (simplicial hE).EquivariantCellMap X i) :
    ((MulActionHom.snd Circle X E).orbitRelQuotientContinuousMap continuous_snd).comp
        (EquivariantCellMap.orbitMap (Y := simplicial hE) σ) = i.2 :=
  ContinuousMap.ext fun p =>
    (MulActionHom.orbitRelQuotientContinuousMap_apply _ continuous_snd _).trans <|
      (EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap (Y := simplicial hE) σ p).trans
        (mk_simplicial_map_apply hE i p)

omit [ContinuousSMul Circle X] in
open scoped Simplicial in
/-- **The generators whose orbit map is a given singular simplex**: a generator of degree `n` of
the equivariant chains of `simplicial hE` whose image under
`CircleMFSet.simplicialOrbitFamilyHom` is the generator of a singular simplex `σ` of
`(X × E)/S¹` lies over the singular simplex `q ∘ σ` of `E/S¹`, where `q` is the map of orbit
spaces of the second projection, and its equivariant map has orbit map `σ`. -/
theorem exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq {n : ℕ}
    {g : ((simplicial hE).equivariantFamily X).Generator n}
    {σ : (TopCat.toSSet.obj (TopCat.of (orbitRel.Quotient Circle (X × E)))) _⦋n⦌}
    (hg : g.pushforward (simplicialOrbitFamilyHom hE X) = MFSet.simplicialGenerator σ) :
    ∃ x : (simplicial hE).EquivariantCellMap X
        ⟨⟨n⟩, ((MulActionHom.snd Circle X E).orbitRelQuotientContinuousMap continuous_snd).comp
          (MFSet.simplicialGenerator σ).val⟩,
      EquivariantCellMap.orbitMap (Y := simplicial hE) x = (MFSet.simplicialGenerator σ).val ∧
        g = ⟨⟨⟨n⟩, ((MulActionHom.snd Circle X E).orbitRelQuotientContinuousMap
          continuous_snd).comp (MFSet.simplicialGenerator σ).val⟩, PLCell.simplex_dim_top, x⟩ := by
  obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
  simp only [MFSet.Family.Generator.pushforward, MFSet.singularToSimplicial_map,
    MFSet.simplicialGenerator, MFSet.Family.Generator.mk.injEq] at hg
  obtain ⟨hm, hx⟩ := hg
  obtain rfl : m = n := congrArg ULift.down hm
  replace hx := eq_of_heq hx
  rw [simplicialOrbitFamilyHom_app] at hx
  obtain rfl : f = ((MulActionHom.snd Circle X E).orbitRelQuotientContinuousMap
      continuous_snd).comp (MFSet.simplicialGenerator σ).val :=
    (orbitRelQuotientContinuousMap_snd_comp_orbitMap hE X x).symm.trans (congrArg _ hx)
  exact ⟨x, hx, rfl⟩

open scoped Simplicial in
/-- **The orbit maps of the standard simplicial circle MF-set are bijective on generators**: every
singular simplex of `(X × E)/S¹` is the orbit map of exactly one generator of the equivariant
chains of `simplicial hE` on `X`. -/
theorem bijective_pushforward_simplicialOrbitFamilyHom (n : ℕ) :
    Function.Bijective
      (MFSet.Family.Generator.pushforward (n := n) (simplicialOrbitFamilyHom hE X)) := by
  constructor
  · intro g g' h
    -- The common image of the two generators is the generator of a singular simplex `σ`.
    obtain ⟨σ, h'⟩ : ∃ σ : (TopCat.toSSet.obj (TopCat.of (orbitRel.Quotient Circle (X × E)))) _⦋n⦌,
        g'.pushforward (simplicialOrbitFamilyHom hE X) = MFSet.simplicialGenerator σ :=
      ⟨MFSet.simplicialGeneratorEquiv _ n (g'.pushforward _), by
        rw [← MFSet.simplicialGeneratorEquiv_symm_apply, Equiv.symm_apply_apply]⟩
    obtain ⟨x, hx, rfl⟩ := exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq hE X (h.trans h')
    obtain ⟨x', hx', rfl⟩ := exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq hE X h'
    rw [EquivariantCellMap.orbitMap_injective (hx.trans hx'.symm)]
  · rintro ⟨⟨m⟩, hd, φ⟩
    obtain ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 hE
    obtain ⟨AX, -⟩ := hasPrincipalOrbitBundle_def.1
      (hE.comap (MulActionHom.snd Circle X E) continuous_snd)
    -- A lift `s` of `φ` to `X × E`.
    obtain ⟨s, hs⟩ := AX.exists_lift_stdSimplex Quotient.mk_surjective
      (φ : C(PLCell.simplex.{0} m, orbitRel.Quotient Circle (X × E)))
    -- The singular simplex `f` of `E/S¹` under `φ`.
    let f : C(PLCell.simplex.{0} m, orbitRel.Quotient Circle E) :=
      ⟨fun p => (MulActionHom.snd Circle X E).orbitRelQuotientMap (φ p),
        (MulActionHom.continuous_orbitRelQuotientMap _ continuous_snd).comp φ.continuous⟩
    obtain ⟨θ, hθ, -⟩ := OrbitFiber.existsUnique_continuousMap_smul_eq A hA
      (simplicialLift hE m f).continuous (continuous_snd.comp s.continuous) fun p => by
        rw [mk_simplicialLift_apply]
        -- `f p` is, by its definition, the image of `φ p` under the second projection.
        change (MulActionHom.snd Circle X E).orbitRelQuotientMap (φ p) = _
        rw [← congrFun hs p, Function.comp_apply, MulActionHom.orbitRelQuotientMap_mk,
          MulActionHom.snd_apply, Function.comp_apply]
    let x : C(PLCell.simplex.{0} m, X) :=
      ⟨fun p => (θ p)⁻¹ • (s p).1,
        (θ.continuous.inv).smul (continuous_fst.comp s.continuous)⟩
    have hval : (simplicialOrbitFamilyHom hE X).app ⟨⟨m⟩, f⟩
        (EquivariantCellMap.ofMap (Y := simplicial hE) (i := ⟨⟨m⟩, f⟩) x) = φ := by
      rw [simplicialOrbitFamilyHom_app]
      refine ContinuousMap.ext fun p => ?_
      rw [EquivariantCellMap.orbitMap_ofMap_apply, simplicial_map_apply]
      -- `x p` is, by its definition, `(θ p)⁻¹ • (s p).1`.
      change Quotient.mk _ ((θ p)⁻¹ • (s p).1, simplicialLift hE m f p) = φ p
      rw [← congrFun hs p, Function.comp_apply]
      exact Quotient.sound (orbitRel_apply.mpr
        ⟨(θ p)⁻¹, Prod.ext rfl (inv_smul_eq_iff.mpr (hθ p).symm)⟩)
    exact ⟨⟨⟨⟨m⟩, f⟩, hd, EquivariantCellMap.ofMap (Y := simplicial hE) (i := ⟨⟨m⟩, f⟩) x⟩,
      MFSet.Family.Generator.ext rfl hval⟩

variable (R : Type) [CommRing R]

/-- The map of chains along the orbit maps of the standard simplicial circle MF-set is an
isomorphism. -/
theorem isIso_chainsPushforward_simplicialOrbitFamilyHom :
    IsIso (MFSet.Family.chainsPushforward R (simplicialOrbitFamilyHom hE X)) :=
  MFSet.Family.isIso_chainsPushforward R _ (bijective_pushforward_simplicialOrbitFamilyHom hE X)

/-- **The equivariant chains of the standard simplicial circle MF-set are the singular chains of
the orbit space** [Pardon2016, §8.7, proof of Lemma 8.7.10]: the isomorphism of complexes of
`R`-modules from the equivariant chains of `simplicial hE` on `X` to the singular chains of
`(X × E)/S¹`, given by the map of chains along the orbit maps
(`CircleMFSet.simplicialOrbitFamilyHom`) followed by the isomorphism
`MFSet.simplicialChainsIso` of the chains of the standard simplicial MF-set with the singular
chains, whose construction it extends. -/
def simplicialChainsIso :
    (simplicial hE).chains X R ≅
      (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × E))) :=
  haveI := isIso_chainsPushforward_simplicialOrbitFamilyHom hE X R
  asIso (MFSet.Family.chainsPushforward R (simplicialOrbitFamilyHom hE X)) ≪≫
    MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × E))) R

/-- The isomorphism of the equivariant chains of the standard simplicial circle MF-set with the
singular chains of the orbit space is the map of chains along the orbit maps followed by
`MFSet.simplicialChainsIso`. -/
theorem simplicialChainsIso_hom :
    (simplicialChainsIso hE X R).hom =
      MFSet.Family.chainsPushforward R (simplicialOrbitFamilyHom hE X) ≫
        (MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × E))) R).hom :=
  (rfl)

open scoped Simplicial TensorProduct in
/-- **The isomorphism with singular chains on a generator**: a generator `g` of degree `n` of the
equivariant chains of `simplicial hE` whose orbit map is the singular simplex `σ` of
`(X × E)/S¹` (its image under `CircleMFSet.simplicialOrbitFamilyHom` is the generator
`MFSet.simplicialGenerator σ`) goes, on the standard generator of its orientation module, to `σ`
with coefficient `1`. -/
theorem simplicialChainsIso_hom_f_chainsLof_of_pushforward_eq {n : ℕ}
    (g : ((simplicial hE).equivariantFamily X).Generator n)
    (σ : (TopCat.toSSet.obj (TopCat.of (orbitRel.Quotient Circle (X × E)))) _⦋n⦌)
    (hg : g.pushforward (simplicialOrbitFamilyHom hE X) = MFSet.simplicialGenerator σ) :
    ((simplicialChainsIso hE X R).hom.f n).hom
        (MFSet.Family.chainsLof R g (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) =
      simplexChain σ 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq hE X hg
  -- The generator of `σ`, with its map written as a variable `v`, goes to `σ`.
  have key (v : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle (X × E)))
      (hv : v = (MFSet.simplicialGenerator σ).val) :
      ((MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × E))) R).hom.f
        n).hom (MFSet.Family.chainsLof R
          (⟨⟨n⟩, PLCell.simplex_dim_top, v⟩ : (MFSet.simplicial.cellMapFamily _).Generator n)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) = simplexChain σ 1 := by
    subst hv
    rw [MFSet.simplicialChainsIso_hom_f, MFSet.simplicialChainsToSingular_chainsLof_tmul,
      -- The generator of `σ` is the generator with its index and its map, by eta.
      show (⟨⟨n⟩, PLCell.simplex_dim_top, (MFSet.simplicialGenerator σ).val⟩ :
        (MFSet.simplicial.cellMapFamily _).Generator n) = MFSet.simplicialGenerator σ from rfl,
      MFSet.simplicialGeneratorEquiv_simplicialGenerator,
      PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul]
  rw [simplicialChainsIso_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.Family.chainsPushforward R _).f n).hom,
    MFSet.Family.chainsPushforward_f_chainsLof, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap]
  -- The isomorphism of cells of `MFSet.singularToSimplicial` is the identity
  -- (`MFSet.singularToSimplicial_iso`), but its orientation map is stated with the cell of the
  -- singular simplex, which `rw` does not identify with the standard simplex.
  erw [PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply (R := ℤ)
    (M := ((MFSet.singular (orbitRel.Quotient Circle E)).cell _).orientation ⊤)]
  exact key _ ((simplicialOrbitFamilyHom_app hE X _ x).trans hx)

/-- The isomorphism of the equivariant chains of the standard simplicial circle MF-set with the
singular chains of the orbit space is `CircleMFSet.chainsToSingularOfBaseHom` along
`MFSet.singularToSimplicial (E/S¹)`. -/
theorem simplicialChainsIso_hom_eq_chainsToSingularOfBaseHom :
    (simplicialChainsIso hE X R).hom =
      chainsToSingularOfBaseHom (simplicial hE)
        (MFSet.singularToSimplicial (orbitRel.Quotient Circle E)) X R := by
  rw [simplicialChainsIso_hom, simplicialOrbitFamilyHom,
    MFSet.Family.chainsPushforward_compHomOver, Category.assoc, chainsToSingularOfBaseHom_def,
    MFSet.chainsPushforward_def]
  -- The two sides differ only in writing the space of `simplicial hE` as `E` or as
  -- `(simplicial hE).space`, equal by definition (`simplicial_space`); `rw` cannot use that
  -- equation of types inside the type of `MFSet.simplicialChainsIso`.
  rfl

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X'] [ContinuousSMul Circle X']

/-- **The isomorphism of the equivariant chains of the standard simplicial circle MF-set with the
singular chains of the orbit space is natural** in continuous equivariant maps `f : X → X'`: the
map of equivariant chains induced by `f` corresponds to the map of singular chains induced by the
map of orbit spaces `(X × E)/S¹ → (X' × E)/S¹` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_simplicialChainsIso_hom (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R ((simplicial hE).equivariantFamilyMap f hf) ≫
        (simplicialChainsIso hE X' R).hom =
      (simplicialChainsIso hE X R).hom ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap E f hf)) := by
  rw [simplicialChainsIso_hom_eq_chainsToSingularOfBaseHom,
    simplicialChainsIso_hom_eq_chainsToSingularOfBaseHom]
  exact chainsMap_comp_chainsToSingularOfBaseHom _ _ R f hf

/-! ### The orbit maps on the chains of lifted simplices up to piecewise-linear shifts -/

variable (X)

omit [ContinuousSMul Circle X] in
/-- The orbit map of the image of an equivariant map `σ` of `simplicial hE` under
`CircleMFSet.simplicialToSimplicialPL hE` is the orbit map of `σ`: the morphism keeps the cell,
the space and the orbit of every point. -/
theorem orbitMap_pushforward_simplicialToSimplicialPL (i : (simplicial hE).base.ι)
    (σ : (simplicial hE).EquivariantCellMap X i) :
    EquivariantCellMap.orbitMap (Y := simplicialPL hE)
        (σ.pushforward (simplicialToSimplicialPL hE)) =
      EquivariantCellMap.orbitMap (Y := simplicial hE) σ :=
  ContinuousMap.ext fun n => by
    set q := inv (CircleCell.Hom.totalIso (Hom.cellHom (simplicialToSimplicialPL hE) i))
      ((n, (0 : AddCircle (1 : ℝ))) : ((simplicialPL hE).circleCell _).total) with hq
    -- The point `q` of the total cell of `i` lies over `n`, since the isomorphism of cells is the
    -- identity.
    have hq1 : q.1 = n := by
      have h := congrArg Prod.fst (IsIso.inv_hom_id_apply
        (CircleCell.Hom.totalIso (Hom.cellHom (simplicialToSimplicialPL hE) i))
        ((n, (0 : AddCircle (1 : ℝ))) : ((simplicialPL hE).circleCell _).total))
      rw [← hq, Hom.totalIso_cellHom_apply] at h
      exact (CategoryTheory.id_apply q.1).symm.trans h
    rw [EquivariantCellMap.orbitMap_apply, EquivariantCellMap.pushforward_map_apply, ← hq]
    -- The map of spaces of `simplicialToSimplicialPL hE` is the identity of `E`
    -- (`simplicialToSimplicialPL_spaceMap`), so `Prod.map id _` is the identity on points; `rw`
    -- cannot use that lemma, since the cell of the orbit map depends on the morphism.
    exact (EquivariantCellMap.mk_map_eq_orbitMap σ q).trans (congrArg σ.orbitMap hq1)

variable (R : Type) [CommRing R]

/-- The **orbit map on the chains of lifted simplices up to piecewise-linear shifts**: the chain
map of complexes of `R`-modules from the equivariant chains of `simplicialPL hE` on `X` to the
singular chains of `(X × E)/S¹`, which is `CircleMFSet.chainsToSingularOfBaseHom` along the
morphism `CircleMFSet.simplicialPLBaseToSimplicial hE` that forgets the class. Unlike the orbit
maps of `simplicial hE`, those of `simplicialPL hE` need not be injective on generators:
equivariant maps over different classes can have the same orbit map. -/
def simplicialPLToSingular :
    (simplicialPL hE).chains X R ⟶
      (singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × E))) :=
  chainsToSingularOfBaseHom (simplicialPL hE) (simplicialPLBaseToSimplicial hE) X R

omit [ContinuousSMul Circle X] in
/-- `CircleMFSet.simplicialPLToSingular` unfolded. -/
theorem simplicialPLToSingular_def :
    simplicialPLToSingular hE X R =
      chainsToSingularOfBaseHom (simplicialPL hE) (simplicialPLBaseToSimplicial hE) X R :=
  (rfl)

/-- **The orbit map on the chains of lifted simplices up to piecewise-linear shifts extends the
isomorphism of `CircleMFSet.simplicialChainsIso`**: the map of equivariant chains along
`CircleMFSet.simplicialToSimplicialPL hE`, followed by `CircleMFSet.simplicialPLToSingular`, is
the isomorphism of the equivariant chains of `simplicial hE` with the singular chains of
`(X × E)/S¹`. -/
@[reassoc]
theorem chainsPushforward_comp_simplicialPLToSingular :
    chainsPushforward X R (simplicialToSimplicialPL hE) ≫ simplicialPLToSingular hE X R =
      (simplicialChainsIso hE X R).hom := by
  rw [simplicialPLToSingular_def, chainsToSingularOfBaseHom_def, chainsPushforward_def,
    ← MFSet.Family.chainsMap_comp_chainsPushforward_assoc R _
      (MFSet.cellMapFamilyHomOver (orbitRel.Quotient Circle (X × (simplicialPL hE).space))
        (Hom.base (simplicialToSimplicialPL hE)))
      ((simplicial hE).orbitFamilyHom X) ((simplicialPL hE).orbitFamilyHom X) fun i σ => ?_,
    ← MFSet.chainsPushforward_def, ← Category.assoc (MFSet.chainsPushforward _ R _),
    ← MFSet.chainsPushforward_comp, simplicialToSimplicialPL_base,
    simplicialToSimplicialPLBase_comp_simplicialPLBaseToSimplicial,
    simplicialChainsIso_hom_eq_chainsToSingularOfBaseHom, chainsToSingularOfBaseHom_def]
  · -- The two sides differ only in writing the space of the orbit space as
    -- `(simplicialPL hE).space` or as `(simplicial hE).space`, both `E` by definition
    -- (`simplicialPL_space`, `simplicial_space`), which `rw` cannot use inside the types.
    rfl
  refine ContinuousMap.ext fun n => ?_
  rw [MFSet.cellMapFamilyHomOver_app_apply, orbitFamilyHom_app, orbitFamilyHom_app,
    equivariantFamilyHomOver_app, orbitMap_pushforward_simplicialToSimplicialPL]
  -- The isomorphism of cells of `Hom.base (simplicialToSimplicialPL hE)` is the identity
  -- (`simplicialToSimplicialPL_base`, `simplicialToSimplicialPLBase_iso`); `rw` cannot use
  -- those equations, since the type of `n` depends on the morphism.
  exact congrArg _ ((ConcreteCategory.congr_hom
    (IsIso.inv_id (X := PLCell.simplex.{0} i.1.down)) n).trans (ConcreteCategory.id_apply n))

variable {X} {X' : Type} [TopologicalSpace X'] [MulAction Circle X']

omit [ContinuousSMul Circle X] in
/-- **The orbit map on the chains of lifted simplices up to piecewise-linear shifts is natural**
in continuous equivariant maps `f : X → X'`: the map of equivariant chains induced by `f`
corresponds to the map of singular chains induced by the map of orbit spaces
`(X × E)/S¹ → (X' × E)/S¹` (`orbitProdMap`). -/
@[reassoc]
theorem chainsMap_comp_simplicialPLToSingular (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    MFSet.Family.chainsMap R ((simplicialPL hE).equivariantFamilyMap f hf) ≫
        simplicialPLToSingular hE X' R =
      simplicialPLToSingular hE X R ≫
        (singularChains R).map (TopCat.ofHom (orbitProdMap E f hf)) :=
  chainsMap_comp_chainsToSingularOfBaseHom _ _ R f hf

end SymplecticGeometry.CircleMFSet

end
