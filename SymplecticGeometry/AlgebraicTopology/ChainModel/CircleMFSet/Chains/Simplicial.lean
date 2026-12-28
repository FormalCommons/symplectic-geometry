/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.Basic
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
unchanged, since the isomorphisms of cells of `MFSet.singularToSimplicial` are identities. It is
natural in continuous equivariant maps of `X`
(`SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`).

Everything is in `Type`, since `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
in one universe.

## Main definitions

* `SymplecticGeometry.CircleMFSet.simplicialOrbitFamilyHom`: the orbit maps of `simplicial hE`, as
  a morphism of families over `MFSet.singularToSimplicial (E/S¹)`.
* `SymplecticGeometry.CircleMFSet.simplicialChainsIso`: the equivariant chains of `simplicial hE` on
  `X` are the singular chains of `(X × E)/S¹`.

## Main results

* `SymplecticGeometry.CircleMFSet.bijective_pushforward_simplicialOrbitFamilyHom`: the morphism is
  bijective on generators.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_simplicialChainsIso_hom`: the isomorphism is
  natural in continuous equivariant maps of `X`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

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

/-- **The orbit maps of the standard simplicial circle MF-set are bijective on generators**: every
singular simplex of `(X × E)/S¹` is the orbit map of exactly one generator of the equivariant
chains of `simplicial hE` on `X`. -/
theorem bijective_pushforward_simplicialOrbitFamilyHom (n : ℕ) :
    Function.Bijective
      (MFSet.Family.Generator.pushforward (n := n) (simplicialOrbitFamilyHom hE X)) := by
  constructor
  · rintro ⟨⟨⟨m⟩, f⟩, hd, σ⟩ ⟨⟨⟨m'⟩, f'⟩, hd', σ'⟩ h
    simp only [MFSet.Family.Generator.pushforward, MFSet.singularToSimplicial_map,
      MFSet.Family.Generator.mk.injEq] at h
    obtain ⟨hm, h⟩ := h
    obtain rfl : m = m' := congrArg ULift.down hm
    have hσ := eq_of_heq h
    rw [simplicialOrbitFamilyHom_app, simplicialOrbitFamilyHom_app] at hσ
    -- The singular simplex `f` is the image of the orbit map under the second projection.
    obtain rfl : f = f' := ContinuousMap.ext fun p =>
      (mk_simplicial_map_apply hE ⟨⟨m⟩, f⟩ p).symm.trans <|
        (EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap (Y := simplicial hE) σ p).symm.trans <|
          (congrArg _ (DFunLike.congr_fun hσ p)).trans <|
            (EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap (Y := simplicial hE) σ' p).trans
              (mk_simplicial_map_apply hE ⟨⟨m⟩, f'⟩ p)
    obtain rfl : σ = σ' := EquivariantCellMap.orbitMap_injective hσ
    rfl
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
  obtain ⟨⟨⟨m⟩, f⟩, hd, x⟩ := g
  have hg' := hg
  simp only [MFSet.Family.Generator.pushforward, MFSet.singularToSimplicial_map,
    MFSet.simplicialGenerator, MFSet.Family.Generator.mk.injEq] at hg'
  obtain ⟨hm, hx⟩ := hg'
  obtain rfl : m = n := congrArg ULift.down hm
  -- The generator of `σ`, with its map written as a variable `v`, goes to `σ`.
  have key (v : C(PLCell.simplex.{0} m, orbitRel.Quotient Circle (X × E)))
      (hv : v = (MFSet.simplicialGenerator σ).val) :
      ((MFSet.simplicialChainsIso (TopCat.of (orbitRel.Quotient Circle (X × E))) R).hom.f
        m).hom (MFSet.Family.chainsLof R
          (⟨⟨m⟩, PLCell.simplex_dim_top, v⟩ : (MFSet.simplicial.cellMapFamily _).Generator m)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) = simplexChain σ 1 := by
    subst hv
    rw [MFSet.simplicialChainsIso_hom_f, MFSet.simplicialChainsToSingular_chainsLof_tmul,
      -- The generator of `σ` is the generator with its index and its map, by eta.
      show (⟨⟨m⟩, PLCell.simplex_dim_top, (MFSet.simplicialGenerator σ).val⟩ :
        (MFSet.simplicial.cellMapFamily _).Generator m) = MFSet.simplicialGenerator σ from rfl,
      MFSet.simplicialGeneratorEquiv_simplicialGenerator,
      PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul]
  rw [simplicialChainsIso_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.Family.chainsPushforward R _).f m).hom,
    MFSet.Family.chainsPushforward_f_chainsLof, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap]
  -- The isomorphism of cells of `MFSet.singularToSimplicial` is the identity
  -- (`MFSet.singularToSimplicial_iso`), but its orientation map is stated with the cell of the
  -- singular simplex, which `rw` does not identify with the standard simplex.
  erw [PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply (R := ℤ)
    (M := ((MFSet.singular (orbitRel.Quotient Circle E)).cell ⟨⟨m⟩, f⟩).orientation ⊤)]
  exact key _ (eq_of_heq hx)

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
  rw [simplicialChainsIso_hom, simplicialChainsIso_hom,
    MFSet.Family.chainsMap_comp_chainsPushforward_assoc R (simplicialOrbitFamilyHom hE X)
      (simplicialOrbitFamilyHom hE X') _
      (MFSet.simplicial.cellMapFamilyMap (orbitProdMap E f hf))
      fun i σ => by
        rw [simplicialOrbitFamilyHom_app, MFSet.cellMapFamilyMap_app,
          simplicialOrbitFamilyHom_app, equivariantFamilyMap_app,
          EquivariantCellMap.orbitMap_postcomp]
        -- The two composites agree up to how the cell of the index is written: through
        -- `MFSet.singularToSimplicial` on one side and through `simplicial hE` on the other.
        rfl,
    MFSet.Family.chainsMap_cellMapFamilyMap]
  exact congrArg (_ ≫ ·) (MFSet.chainsMap_comp_simplicialChainsIso_hom R
    (TopCat.ofHom (orbitProdMap E f hf)))

end SymplecticGeometry.CircleMFSet

end
