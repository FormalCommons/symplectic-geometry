/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.CircleShearBase
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ToSimplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular

/-!
# The projected fundamental chains of the total cells of the simplicial circle MF-set

Let `E` be a space with a jointly continuous action of `Circle` whose orbit projection is a
principal bundle, `S = simplicial hE` the standard simplicial circle MF-set of `E`, `τ` an ordered
triangulation of its MF-set of total cells `S.toMFSet` and `w` an orientation of the model circle.
For a singular `n`-simplex `f` of `E/S¹`, the total cell of the index `(n, f)` is
`Δⁿ × S¹`. This file defines the singular `(n + 1)`-chain
`SymplecticGeometry.CircleMFSet.projectedFundamentalChain τ hτ R w f` of the standard simplex
`Δⁿ`: the `τ`-fundamental chain of `Δⁿ × S¹`, oriented by the product of the standard orientation
of `Δⁿ` with `w` (`SymplecticGeometry.PLCell.orientationProdCircle`), pushed forward to `Δⁿ` by the
first projection and read as a singular chain through
`SymplecticGeometry.MFSet.simplicialChainsIso`. These are the chains of the proof of
[Pardon2016, Lemma 8.7.10] that compare the transfer with the singular chains of the orbit space.

The chain is the image of the generator of the chains of `S.base` at `(n, f)`, with the identity of
`Δⁿ` and the standard orientation, under the map of chains of the morphism of families given by
the first projection (`SymplecticGeometry.MFSet.cellMapFamilyHomCircleShearBase`), the map of
degree one `SymplecticGeometry.MFSet.Family.chainsCircleShear R w`, the chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of `τ` and
`SymplecticGeometry.MFSet.simplicialChainsIso`.

The chains satisfy the boundary relation of singular simplices
(`SymplecticGeometry.CircleMFSet.singularChains_d_projectedFundamentalChain`): each map above
commutes with the differentials (`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear`
for the map of degree one, with no sign), the faces of the generator are, with the signs
`(-1) ^ i`, the images of the generators of the faces `f ∘ dⁱ` under the face inclusions `dⁱ`
(`SymplecticGeometry.MFSet.chainsLof_face_simplexFacet_singular`), and each map is natural in the
space. The proof adapts that of
`SymplecticGeometry.CircleMFSet.singularChains_d_simplexFundamentalChain` for the chains of the
base.

## Main definitions

* `SymplecticGeometry.CircleMFSet.projectedFundamentalChain`: the fundamental chain of the total
  cell of a singular simplex of `E/S¹`, pushed forward to the standard simplex.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChains_d_projectedFundamentalChain`: its singular
  boundary is the alternating sum of the pushforwards along the face inclusions of the chains of
  the faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti
open scoped TensorProduct

namespace SymplecticGeometry.CircleMFSet

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (τ : (simplicial hE).toMFSet.Triangulation)
  (hτ : τ.IsOrdered) (R : Type) [CommRing R] (w : PLCell.circle.orientation ⊤)

/-- **The projected fundamental chain** of a singular `n`-simplex `f` of `E/S¹`, for an ordered
triangulation `τ` of the MF-set of total cells of `simplicial hE` and an orientation `w` of the
model circle: the singular `(n + 1)`-chain of the standard `n`-simplex obtained from the generator
of the chains of `(simplicial hE).base` at `(n, f)`, with the identity map and the standard
orientation, by precomposition with the first projection
(`MFSet.cellMapFamilyHomCircleShearBase`), the map of degree one `MFSet.Family.chainsCircleShear`
of `w`, the chain map `MFSet.Triangulation.chainsToSimplicial` of `τ` and
`MFSet.simplicialChainsIso`. It is the `τ`-fundamental chain of the total cell `Δⁿ × S¹` of
`(n, f)`, with the product orientation of the standard one and `w`, pushed forward to `Δⁿ` by the
first projection. -/
def projectedFundamentalChain {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X (n + 1) :=
  ((τ.chainsToSimplicial (PLCell.simplex.{0} n) R hτ ≫
      (MFSet.simplicialChainsIso (TopCat.of (PLCell.simplex.{0} n)) R).hom).f (n + 1)).hom
    (((simplicial hE).toMFSet.cellMapFamily (PLCell.simplex.{0} n)).chainsCircleShear R w n
      (((MFSet.Family.chainsMap R
          (MFSet.cellMapFamilyHomCircleShearBase (PLCell.simplex.{0} n))).f n).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
            ((simplicial hE).base.cellMapFamily (PLCell.simplex.{0} n)).Generator n)
          (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤))))

/-- `SymplecticGeometry.CircleMFSet.projectedFundamentalChain` unfolded. -/
theorem projectedFundamentalChain_def {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    projectedFundamentalChain τ hτ R w f =
      ((τ.chainsToSimplicial (PLCell.simplex.{0} n) R hτ ≫
          (MFSet.simplicialChainsIso (TopCat.of (PLCell.simplex.{0} n)) R).hom).f (n + 1)).hom
        (((simplicial hE).toMFSet.cellMapFamily (PLCell.simplex.{0} n)).chainsCircleShear R w n
          (((MFSet.Family.chainsMap R
              (MFSet.cellMapFamilyHomCircleShearBase (PLCell.simplex.{0} n))).f n).hom
            (MFSet.Family.chainsLof R
              (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
                ((simplicial hE).base.cellMapFamily (PLCell.simplex.{0} n)).Generator n)
              (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) :=
  (rfl)

/-- The composite that defines `SymplecticGeometry.CircleMFSet.projectedFundamentalChain`, on all
chains of `(simplicial hE).base` on a space `Z`, is natural in `Z`. -/
private theorem projectedChains_chainsMap {Z Z' : Type} [TopologicalSpace Z]
    [TopologicalSpace Z'] (h : C(Z, Z')) (m : ℕ) (x : ((simplicial hE).base.chains Z R).X m) :
    ((τ.chainsToSimplicial Z' R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of Z') R).hom).f
        (m + 1)).hom
      (((simplicial hE).toMFSet.cellMapFamily Z').chainsCircleShear R w m
        (((MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z')).f m).hom
          (((MFSet.chainsMap R h).f m).hom x))) =
      (((singularChains R).map (TopCat.ofHom h)).f (m + 1)).hom
        (((τ.chainsToSimplicial Z R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of Z) R).hom).f
            (m + 1)).hom
          (((simplicial hE).toMFSet.cellMapFamily Z).chainsCircleShear R w m
            (((MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z)).f m).hom
              x))) := by
  -- The first projection is natural in the space.
  have h1 : MFSet.chainsMap R h ≫
        MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z') =
      MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z) ≫
        MFSet.Family.chainsMap R ((simplicial hE).toMFSet.cellMapFamilyMap h).circleShearBase := by
    rw [MFSet.chainsMap_def, ← MFSet.Family.chainsMap_comp, ← MFSet.Family.chainsMap_comp]
    exact congrArg _ (MFSet.cellMapFamilyMap_comp_cellMapFamilyHomCircleShearBase h)
  -- The triangulation map and `simplicialChainsIso` are natural in the space.
  have h3 : MFSet.chainsMap R h ≫ τ.chainsToSimplicial Z' R hτ ≫
        (MFSet.simplicialChainsIso (TopCat.of Z') R).hom =
      (τ.chainsToSimplicial Z R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of Z) R).hom) ≫
        (singularChains R).map (TopCat.ofHom h) := by
    rw [MFSet.Triangulation.chainsMap_comp_chainsToSimplicial_assoc, Category.assoc,
      ← MFSet.chainsMap_comp_simplicialChainsIso_hom R (TopCat.ofHom h), TopCat.hom_ofHom]
  have h1x := congrArg (fun φ => (φ.f m).hom x) h1
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h1x
  rw [h1x, ← LinearMap.comp_apply (MFSet.Family.chainsCircleShear _ _ _ _),
    ← MFSet.Family.chainsMap_f_comp_chainsCircleShear, LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f]
  -- `h3` is stated with `MFSet.chainsMap`, the goal has the map of chains of the morphism of
  -- families that it unfolds to.
  rw [MFSet.chainsMap_def] at h3
  rw [h3, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

-- The differential sums over the strata of codimension one of a cell; this makes them a
-- `Fintype`.
attribute [local instance] PLCell.fintypeCodimOne

/-- **The boundary of the projected fundamental chains** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a singular `(n + 1)`-simplex `f` of `E/S¹`, the singular differential of
`projectedFundamentalChain τ hτ R w f` is the alternating sum over the vertices `i` of the
pushforwards, along the inclusions `dⁱ = PLCell.simplexFacetIncl i` of the faces opposite to
them, of the chains `projectedFundamentalChain τ hτ R w (f ∘ dⁱ)` of the faces. -/
theorem singularChains_d_projectedFundamentalChain {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E)) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).d (n + 1 + 1)
        (n + 1)).hom (projectedFundamentalChain τ hτ R w f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f
            (n + 1)).hom
          (projectedFundamentalChain τ hτ R w (f.comp (PLCell.simplexFacetIncl i))) := by
  have hs := PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one.{0} (n := n)
  rw [projectedFundamentalChain_def, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.Hom.comm, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (((MFSet.Family.chains _ R).d (n + 1 + 1) (n + 1)).hom),
    MFSet.Family.chains_d_comp_chainsCircleShear, LinearMap.comp_apply,
    ← LinearMap.comp_apply (((MFSet.Family.chains _ R).d (n + 1) n).hom), ← ModuleCat.hom_comp]
  -- The target of the morphism given by the first projection is the family over the base of
  -- `(simplicial hE).toMFSet` read as a sheared product, which `rw` does not see as the family
  -- over the base of `(simplicial hE).toMFSet`.
  erw [HomologicalComplex.Hom.comm]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply,
    MFSet.Family.chains_d_chainsLof_tmul, map_finsum _ (Set.toFinite _),
    map_finsum _ (Set.toFinite _), map_finsum _ (Set.toFinite _)]
  refine (PLCell.finsum_codimOne_simplex.{0} _).trans (Finset.sum_congr rfl fun i _ => ?_)
  -- The MF-set of bases of `simplicial hE` is `MFSet.singular` only by definition
  -- (`simplicial_base`), and the generator's type depends on it, so `rw` does not match the face
  -- lemma of `MFSet.singular` here.
  erw [MFSet.chainsLof_face_simplexFacet_singular R f (ContinuousMap.id _) i (hs i)]
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  congr 1
  -- The generator with the map `dⁱ` is the image under `dⁱ` of the generator with the identity.
  have key : MFSet.Family.chainsLof R
      (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
        (ContinuousMap.id _).comp (PLCell.simplexFacetIncl i)⟩ :
          ((simplicial hE).base.cellMapFamily (PLCell.simplex.{0} (n + 1))).Generator n)
      (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) =
      ((MFSet.chainsMap R (PLCell.simplexFacetIncl.{0} i)).f n).hom (MFSet.Family.chainsLof R
        (⟨⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩, PLCell.simplex_dim_top,
          ContinuousMap.id _⟩ :
          ((simplicial hE).base.cellMapFamily (PLCell.simplex.{0} n)).Generator n)
        (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)) := by
    rw [MFSet.chainsMap_f_chainsLof_apply, ContinuousMap.id_comp]
    -- This is `MFSet.CellMapFamily.postcomp_mk_id`, which `rw` does not match: the generator is
    -- read on `PLCell.simplex n`, the cell of its index only by definition.
    rfl
  rw [key, projectedChains_chainsMap, projectedFundamentalChain_def]

end SymplecticGeometry.CircleMFSet

end
