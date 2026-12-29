/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToSingular.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplexFamily
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular

/-!
# The chain map to singular chains after the pushforward from the simplicial circle MF-set

Let `Y` be a circle MF-set, `X` a space with an action of `Circle` and `τ` an ordered
triangulation of `Y.base`. This file computes the chain map
`SymplecticGeometry.CircleMFSet.chainsToSingular` of `τ` on singular simplices after the map of
equivariant chains of a morphism from the standard simplicial circle MF-set, used in the proof of
[Pardon2016, Lemma 8.7.10].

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

The chains `c f = simplexFundamentalChain τ hτ R F f` satisfy the boundary relation of singular
simplices (`SymplecticGeometry.CircleMFSet.singularChains_d_simplexFundamentalChain`): the
composite of chain maps that defines `c f` commutes with the differentials, the faces of the
generator of `f` are, with the signs `(-1) ^ i`, the images of the generators of the faces
`f ∘ dⁱ` under the face inclusions `dⁱ = PLCell.simplexFacetIncl i`
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular`), and the composite is natural
in the space.

Since `c f` is moreover the point in dimension zero, the composite is the chain map
`SymplecticGeometry.MFSet.simplexFamilyChainMap` of the family `c` over `E/S¹` through `q`, and
the homotopy `SymplecticGeometry.MFSet.simplexFamilyHomotopy`, built by acyclic models, connects
it to the identity of the singular chains of `(X × E)/S¹`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.simplexFundamentalChain`: the chain of the standard simplex of a
  singular simplex of `Y.space/S¹`, for a morphism from the simplicial circle MF-set and an ordered
  triangulation of `Y.base`.
* `SymplecticGeometry.CircleMFSet.chainsPushforwardChainsToSingularHomotopy`: the homotopy from
  the composite, read through `simplicialChainsIso`, to the identity.

## Main results

* `SymplecticGeometry.CircleMFSet.chainsPushforward_comp_chainsToSingular`: the map of equivariant
  chains of the morphism followed by `chainsToSingular`, computed through the orbit maps of the
  simplicial circle MF-set.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_comp_chainsToSingular_f_simplexChain`:
  after the pushforward from the simplicial circle MF-set, `chainsToSingular` sends a singular
  simplex `φ` to the pushforward along `φ` of `simplexFundamentalChain`.
* `SymplecticGeometry.CircleMFSet.simplexFundamentalChain_zero`: in dimension zero,
  `simplexFundamentalChain` is the singular `0`-simplex of the point with coefficient `1`.
* `SymplecticGeometry.CircleMFSet.singularChains_d_simplexFundamentalChain`: the singular
  boundary of `simplexFundamentalChain` is the alternating sum of the pushforwards along the face
  inclusions of the chains of the faces.
* `CircleMFSet.simplicialChainsIso_inv_comp_chainsPushforward_comp_chainsToSingular`:
  read through `simplicialChainsIso`, the composite is
  `SymplecticGeometry.MFSet.simplexFamilyChainMap` of the chains `c f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti
open scoped Simplicial TensorProduct

namespace SymplecticGeometry.CircleMFSet

variable {Y : CircleMFSet.{0}} (τ : Y.base.Triangulation) (hτ : τ.IsOrdered)
  {X : Type} [TopologicalSpace X] [MulAction Circle X] (R : Type) [CommRing R]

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
  obtain ⟨x, hx, rfl⟩ := exists_eq_of_pushforward_simplicialOrbitFamilyHom_eq _ X hg
  -- The image of the generator of an equivariant map `y` whose orbit map is `v` is `v` after the
  -- generator with the identity of the standard simplex.
  have key (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle Y.space))
      (y : (simplicial Y.hasPrincipalOrbitBundle).EquivariantCellMap X ⟨⟨n⟩, f⟩)
      (v : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle (X × Y.space)))
      (hy : EquivariantCellMap.orbitMap (Y := simplicial _) y = v) :
      MFSet.Family.chainsLof R (MFSet.Family.Generator.map
        ((simplicial Y.hasPrincipalOrbitBundle).orbitFamilyHom X)
          ⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, y⟩) (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) =
        ((MFSet.chainsMap R (X := PLCell.simplex.{0} n) v).f n).hom (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
            ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
              (PLCell.simplex.{0} n)).Generator n)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) := by
    rw [← LinearMap.comp_apply, MFSet.chainsMap_f_chainsLof]
    congr 2
    -- The generator with the identity map is read on `PLCell.simplex n`, the cell of its index
    -- by definition, so `rw` does not match it with `MFSet.CellMapFamily.postcomp_mk_id`.
    refine Eq.trans ?_ (MFSet.CellMapFamily.postcomp_mk_id
      (Y := (simplicial Y.hasPrincipalOrbitBundle).base) (i := ⟨⟨n⟩, f⟩) _ v).symm
    exact MFSet.Family.Generator.ext rfl ((orbitFamilyHom_app _ _).trans hy)
  -- The naturality of `MFSet.simplicialChainsIso`, for the map `σ` from the standard simplex.
  have hnat := MFSet.chainsMap_comp_simplicialChainsIso_hom
    (X := TopCat.of (PLCell.simplex.{0} n)) R
    (TopCat.ofHom (X := TopCat.of (PLCell.simplex.{0} n)) (MFSet.simplicialGenerator σ).val)
  rw [TopCat.hom_ofHom] at hnat
  rw [key _ x _ hx, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, ← Category.assoc,
    MFSet.chainsMap_comp_chainsPushforward, Category.assoc,
    MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc, hnat,
    simplexFundamentalChain_def, ← Category.assoc, ← Category.assoc, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]

open PreAbstractSimplicialComplex in
/-- **The chain `c f` in dimension zero** [Pardon2016, §8.7, proof of Lemma 8.7.10]: for every
singular `0`-simplex `f` of `Y.space/S¹`, `simplexFundamentalChain τ hτ R F f` is `σ` with
coefficient `1`, where `σ` is a singular `0`-simplex of the point `PLCell.simplex 0`, its only
one. The triangulated cell of `(Hom.base F).map (0, f)` is a single vertex, whose coefficient in
the orientation carried from the standard one is `1`. -/
theorem simplexFundamentalChain_zero (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle Y.space))
    (σ : (TopCat.toSSet.obj (TopCat.of (PLCell.simplex.{0} 0))) _⦋0⦌) :
    simplexFundamentalChain τ hτ R F f = simplexChain σ 1 := by
  rw [simplexFundamentalChain_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply ((MFSet.chainsPushforward _ R _).f 0).hom,
    MFSet.chainsPushforward_f_chainsLof, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul]
  set g := MFSet.CellMapFamily.pushforward (Hom.base F)
    (⟨⟨⟨0⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
      ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
        (PLCell.simplex.{0} 0)).Generator 0)
  -- The top strata of the standard `0`-simplex and of the triangulated cell of `g` have
  -- dimension `0`: each is a single vertex.
  have hd : (τ.cell g.idx).dim ⊤ = 0 := g.dim_top_triangulation τ
  obtain ⟨v, hv⟩ := PLCell.exists_subcomplex_eq_simplex_of_dim_eq_zero _ hd
  obtain ⟨w, hw⟩ := PLCell.exists_subcomplex_eq_simplex_of_dim_eq_zero _
    (PLCell.simplex_dim_top (n := 0))
  -- The vertex of the standard `0`-simplex is its top face.
  have htop : (⊤ : (PLCell.simplex.{0} 0).Idx).val = {w} :=
    (PLCell.coe_top_stdSimplex (ι := ULift.{0} (Fin 1))).trans
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ => Subsingleton.elim x w⟩)
  rw [MFSet.fundamentalSimplicialChain_of_subcomplex_eq_simplex _ _ hd hv,
    LinearEquiv.coe_toLinearMap, PLCell.Iso.orientationEquiv_comp_apply,
    PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex _ _ hw hv,
    Finsupp.single_eq_same, PLCell.toFinsetFinsupp_stdSimplexOrientation_simplex, htop,
    Finsupp.single_eq_same, one_smul, ← MFSet.Family.chainsLof_tmul,
    MFSet.simplicialChainsIso_hom_f, MFSet.simplicialChainsToSingular_chainsLof_tmul,
    PLCell.stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul]
  -- A point has a single singular `0`-simplex.
  exact congrArg (simplexChain · 1) ((TopCat.toSSetObjEquiv _ _).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

/-- **The boundary of the chains `c f` of the standard simplex** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a singular `(n + 1)`-simplex `f` of `E/S¹`, where `E = Y.space`, the singular
differential of `simplexFundamentalChain τ hτ R F f` is the alternating sum over the vertices `i`
of the pushforwards, along the inclusions `dⁱ = PLCell.simplexFacetIncl i` of the faces opposite
to them, of the chains `simplexFundamentalChain τ hτ R F (f ∘ dⁱ)` of the faces. Under
`PLCell.simplexHomeomorphToTop`, `dⁱ` is Mathlib's face map `toTop.map (δ i)`
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop_simplexFacetIncl_apply`). -/
theorem singularChains_d_simplexFundamentalChain (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    {n : ℕ} (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle Y.space)) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).d (n + 1) n).hom
        (simplexFundamentalChain τ hτ R F f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f n).hom
          (simplexFundamentalChain τ hτ R F (f.comp (PLCell.simplexFacetIncl i))) := by
  have hs := PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one.{0} (n := n)
  rw [simplexFundamentalChain_def, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.Hom.comm, ModuleCat.hom_comp, LinearMap.comp_apply,
    MFSet.Family.chains_d_chainsLof_tmul, map_finsum _ (Set.toFinite _)]
  refine (PLCell.finsum_codimOne_simplex.{0} _).trans (Finset.sum_congr rfl fun i _ => ?_)
  -- The MF-set of bases of `simplicial Y.hasPrincipalOrbitBundle` is `MFSet.singular` only by
  -- definition (`simplicial_base`), and the generator's type depends on it, so `rw` does not
  -- match the face lemma of `MFSet.singular` here.
  erw [MFSet.chainsLof_face_simplexFacet_singular R f (ContinuousMap.id _) i (hs i)]
  rw [LinearMap.map_smul_of_tower]
  congr 1
  -- The generator with the map `dⁱ` is the image under `dⁱ` of the generator with the identity.
  have key : MFSet.Family.chainsLof R
      (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
        (ContinuousMap.id _).comp (PLCell.simplexFacetIncl i)⟩ :
          ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
            (PLCell.simplex.{0} (n + 1))).Generator n)
      (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) =
      ((MFSet.chainsMap R (PLCell.simplexFacetIncl.{0} i)).f n).hom (MFSet.Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          ContinuousMap.id _⟩ :
          ((simplicial Y.hasPrincipalOrbitBundle).base.cellMapFamily
            (PLCell.simplex.{0} n)).Generator n)
        (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) := by
    rw [← LinearMap.comp_apply, MFSet.chainsMap_f_chainsLof, ContinuousMap.id_comp]
    -- This is `MFSet.CellMapFamily.postcomp_mk_id`, which `rw` does not match: the generator is
    -- read on `PLCell.simplex n`, the cell of its index only by definition.
    rfl
  -- The naturality of `MFSet.simplicialChainsIso`, for the map `dⁱ`.
  have hnat := MFSet.chainsMap_comp_simplicialChainsIso_hom
    (X := TopCat.of (PLCell.simplex.{0} n)) R
    (TopCat.ofHom (Y := TopCat.of (PLCell.simplex.{0} (n + 1))) (PLCell.simplexFacetIncl.{0} i))
  rw [TopCat.hom_ofHom] at hnat
  rw [key, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    ← Category.assoc, MFSet.chainsMap_comp_chainsPushforward, Category.assoc,
    MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc, hnat,
    simplexFundamentalChain_def, ← Category.assoc, ← Category.assoc, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]

/-- **`chainsToSingular` after the pushforward from the simplicial circle MF-set is the chain map
of the chains `c f`.** For `F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of
`E = Y.space` as map of spaces, the inverse of `CircleMFSet.simplicialChainsIso`, followed by the
map of equivariant chains of `F` and by `chainsToSingular τ hτ`, is the chain map
`MFSet.simplexFamilyChainMap` of the family `c f = simplexFundamentalChain τ hτ R F f` over `E/S¹`,
through the map `q : (X × E)/S¹ → E/S¹` of orbit spaces of the second projection. -/
theorem simplicialChainsIso_inv_comp_chainsPushforward_comp_chainsToSingular
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    (simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F ≫
        chainsToSingular τ hτ X R =
      MFSet.simplexFamilyChainMap (simplexFundamentalChain τ hτ R F)
        (Z := TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
        ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap continuous_snd)
        (singularChains_d_simplexFundamentalChain τ hτ R F) := by
  refine HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
  rw [chainsPushforward_comp_chainsToSingular_f_simplexChain τ hτ R F hF,
    MFSet.simplexFamilyChainMap_f_simplexChain, one_smul, MFSet.simplexFamilyChain_def]

/-- **The homotopy from `chainsToSingular` after the pushforward from the simplicial circle MF-set
to the identity** [Pardon2016, §8.7, proof of Lemma 8.7.10]. For
`F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y` with the identity of `E = Y.space` as map of
spaces, a homotopy from the inverse of `CircleMFSet.simplicialChainsIso`, followed by the map of
equivariant chains of `F` and by `chainsToSingular τ hτ`, to the identity of the singular chains
of `(X × E)/S¹`. It is the homotopy `MFSet.simplexFamilyHomotopy` of the chains
`c f = simplexFundamentalChain τ hτ R F f` over `E/S¹`, through the map `q : (X × E)/S¹ → E/S¹` of
orbit spaces of the second projection, transported along
`CircleMFSet.simplicialChainsIso_inv_comp_chainsPushforward_comp_chainsToSingular`.
-/
def chainsPushforwardChainsToSingularHomotopy (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) :
    Homotopy ((simplicialChainsIso Y.hasPrincipalOrbitBundle X R).inv ≫ chainsPushforward X R F ≫
        chainsToSingular τ hτ X R)
      (𝟙 ((singularChains R).obj (TopCat.of (orbitRel.Quotient Circle (X × Y.space))))) :=
  (Homotopy.ofEq
    (simplicialChainsIso_inv_comp_chainsPushforward_comp_chainsToSingular τ hτ R F hF)).trans
      (MFSet.simplexFamilyHomotopy _ _ _ (simplexFundamentalChain_zero τ hτ R F))

/-- The components of `SymplecticGeometry.CircleMFSet.chainsPushforwardChainsToSingularHomotopy`
are those of `MFSet.simplexFamilyHomotopy` of the chains `c f = simplexFundamentalChain τ hτ R F f`
through `q : (X × E)/S¹ → E/S¹`; on a singular simplex `φ` they are the pushforward along `φ` of
the chain `h (q ∘ φ)` of `MFSet.simplexHomotopyGen`
(`SymplecticGeometry.MFSet.simplexFamilyHomotopy_hom_simplexChain`). -/
@[simp]
theorem chainsPushforwardChainsToSingularHomotopy_hom
    (F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y)
    (hF : Hom.spaceMap F = ContinuousMap.id Y.space) (i j : ℕ) :
    (chainsPushforwardChainsToSingularHomotopy τ hτ R F hF).hom i j =
      (MFSet.simplexFamilyHomotopy (simplexFundamentalChain τ hτ R F)
        (Z := TopCat.of (orbitRel.Quotient Circle (X × Y.space)))
        ((MulActionHom.snd Circle X Y.space).orbitRelQuotientContinuousMap continuous_snd)
        (singularChains_d_simplexFundamentalChain τ hτ R F)
        (simplexFundamentalChain_zero τ hτ R F)).hom i j := by
  simp only [chainsPushforwardChainsToSingularHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, zero_add]

end SymplecticGeometry.CircleMFSet

end
