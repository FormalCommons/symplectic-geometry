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
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular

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
for the map of degree one, with no sign), the differential of the generator is the sum, with the
signs `(-1) ^ i`, of the images of the generators of the faces `f ∘ dⁱ` under the face inclusions
`dⁱ` (`SymplecticGeometry.MFSet.chains_d_chainsLof_singular`), and each map is natural in the
space (`SymplecticGeometry.MFSet.chainsMap_comp_chainsMap_cellMapFamilyHomCircleShearBase` for
the first projection). The proof adapts that of
`SymplecticGeometry.CircleMFSet.singularChains_d_simplexFundamentalChain` for the chains of the
base.

The file also defines the `τ`-fundamental chain of the total cell itself, before the projection,
`SymplecticGeometry.CircleMFSet.totalFundamentalChain τ hτ R w f`, a singular `(n + 1)`-chain of
`Δⁿ × S¹`: the image of the generator of the chains of `S.toMFSet` at `(n, f)`, with the identity
of the total cell and the orientation `orientationProdCircle w` of the standard one, under the
chain map of `τ` and `SymplecticGeometry.MFSet.simplicialChainsIso`. Its pushforward along the
first projection is the projected fundamental chain
(`SymplecticGeometry.CircleMFSet.singularChains_map_fst_totalFundamentalChain`), and its
pushforward along any continuous map `k` from the total cell is the image of the generator with
the map `k` (`SymplecticGeometry.CircleMFSet.singularChains_map_totalFundamentalChain`), since the
chain map of `τ` and the isomorphism with singular chains are natural in the space.

Its singular boundary is the alternating sum over the vertices `i` of the pushforwards of the
fundamental chains of the faces `f ∘ dⁱ` along the face maps of total cells
`SymplecticGeometry.MFSet.cellFaceMap` of `(simplicial hE).toMFSet` at the strata
`(PLCell.simplexFacet i, ⊤)`
(`SymplecticGeometry.CircleMFSet.singularChains_d_totalFundamentalChain`). The generator is the
image of a generator over the bases under the map of degree one, which commutes with the
differentials with no sign; the boundary of the generator over the bases is that of a singular
simplex (`SymplecticGeometry.MFSet.chains_d_chainsLof_singular_cast`), and each face is read
through the pushforward lemma above.

## Main definitions

* `SymplecticGeometry.CircleMFSet.projectedFundamentalChain`: the fundamental chain of the total
  cell of a singular simplex of `E/S¹`, pushed forward to the standard simplex.
* `SymplecticGeometry.CircleMFSet.totalFundamentalChain`: the fundamental chain of the total cell
  of a singular simplex of `E/S¹`, as a singular chain of the total cell.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChains_map_projectedFundamentalChain`: its pushforward
  along a map `k : Δⁿ → Z` is the image of the generator at `(n, f)` with the map `k`.
* `SymplecticGeometry.CircleMFSet.singularChains_d_projectedFundamentalChain`: its singular
  boundary is the alternating sum of the pushforwards along the face inclusions of the chains of
  the faces.
* `SymplecticGeometry.CircleMFSet.singularChains_map_totalFundamentalChain`: the pushforward of
  the fundamental chain of the total cell along a map `k` from the total cell is the image of the
  generator at `(n, f)` with the map `k`.
* `SymplecticGeometry.CircleMFSet.singularChains_map_fst_totalFundamentalChain`: its pushforward
  along the first projection is the projected fundamental chain.
* `SymplecticGeometry.CircleMFSet.singularChains_d_totalFundamentalChain`: its singular boundary
  is the alternating sum of the pushforwards along the face maps of total cells of the chains of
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

/-- **The fundamental chain of a total cell** of the index `(n, f)` of `simplicial hE`, for a
singular `n`-simplex `f` of `E/S¹`, an ordered triangulation `τ` of `(simplicial hE).toMFSet` and
an orientation `w` of the model circle: the singular `(n + 1)`-chain of the total cell `Δⁿ × S¹`
obtained from the generator of the chains of `(simplicial hE).toMFSet` on that cell at `(n, f)`,
with the identity map and the product orientation `orientationProdCircle w` of the standard
orientation of `Δⁿ`, by the chain map `MFSet.Triangulation.chainsToSimplicial` of `τ` and
`MFSet.simplicialChainsIso`. The generator is written as the shift
(`MFSet.Family.Generator.circleShearShift`) of the generator of degree `n` over the bases with
the identity map. Its pushforward to `Δⁿ` by the first projection is
`projectedFundamentalChain τ hτ R w f`
(`singularChains_map_fst_totalFundamentalChain`). -/
def totalFundamentalChain {n : ℕ} (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    ((singularChains R).obj (TopCat.of ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩))).X (n + 1) :=
  ((τ.chainsToSimplicial ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩) R hτ ≫
      (MFSet.simplicialChainsIso (TopCat.of ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩)) R).hom).f
        (n + 1)).hom
    (MFSet.Family.chainsLof R
      (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
        ((simplicial hE).toMFSet.cellMapFamily
          ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩)).circleShearBase.Generator n).circleShearShift
      (1 ⊗ₜ ((simplicial hE).base.cell ⟨⟨n⟩, f⟩).orientationProdCircle w
        (PLCell.stdSimplexOrientation ⊤)))

/-- `SymplecticGeometry.CircleMFSet.totalFundamentalChain` unfolded. -/
theorem totalFundamentalChain_def {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    totalFundamentalChain τ hτ R w f =
      ((τ.chainsToSimplicial ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩) R hτ ≫
          (MFSet.simplicialChainsIso (TopCat.of ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩)) R).hom).f
            (n + 1)).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, ContinuousMap.id _⟩ :
            ((simplicial hE).toMFSet.cellMapFamily
              ((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩)).circleShearBase.Generator n).circleShearShift
          (1 ⊗ₜ ((simplicial hE).base.cell ⟨⟨n⟩, f⟩).orientationProdCircle w
            (PLCell.stdSimplexOrientation ⊤))) :=
  (rfl)

/-- **The pushforward of the fundamental chain of a total cell.** The pushforward of
`totalFundamentalChain τ hτ R w f` along a continuous map `k` from the total cell of `(n, f)` to
`Z` is the image, under the triangulation map of `τ` and `MFSet.simplicialChainsIso` for `Z`, of
the generator of the chains of `(simplicial hE).toMFSet` on `Z` at `(n, f)` with the map `k` and
the product orientation of the standard orientation of `Δⁿ` with `w`. -/
theorem singularChains_map_totalFundamentalChain {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (k : C((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩, Z)) :
    (((singularChains R).map (TopCat.ofHom k)).f (n + 1)).hom
        (totalFundamentalChain τ hτ R w f) =
      ((τ.chainsToSimplicial Z R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of Z) R).hom).f
          (n + 1)).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, k⟩ :
            ((simplicial hE).toMFSet.cellMapFamily Z).circleShearBase.Generator n).circleShearShift
          (1 ⊗ₜ ((simplicial hE).base.cell ⟨⟨n⟩, f⟩).orientationProdCircle w
            (PLCell.stdSimplexOrientation ⊤))) := by
  -- The triangulation map and `simplicialChainsIso` are natural in the space.
  rw [totalFundamentalChain_def, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← τ.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, MFSet.chainsMap_f_chainsLof_apply]
  -- The generator `CellMapFamily.postcomp k _` has the map `k.comp (ContinuousMap.id _)`, which
  -- is `k` by definition; the type of the summand depends on the generator, so the two
  -- generators cannot be rewritten into each other.
  rfl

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
  -- The triangulation map and `simplicialChainsIso` are natural in the space.
  have h3 := τ.chainsMap_comp_chainsToSimplicial_comp_simplicialChainsIso_hom R hτ h
  -- The first projection is natural in the space. The statement is read on
  -- `(simplicial hE).toMFSet`, the sheared product of the lemma by definition.
  have h1 : MFSet.chainsMap R h ≫
        MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z') =
      MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z) ≫
        MFSet.Family.chainsMap R ((simplicial hE).toMFSet.cellMapFamilyMap h).circleShearBase :=
    MFSet.chainsMap_comp_chainsMap_cellMapFamilyHomCircleShearBase R h
  have h1x := congrArg (fun φ => (φ.f m).hom x) h1
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h1x
  rw [h1x, ← LinearMap.comp_apply (MFSet.Family.chainsCircleShear _ _ _ _),
    ← MFSet.Family.chainsMap_f_comp_chainsCircleShear, LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f]
  -- `h3` is stated with `MFSet.chainsMap`, the goal has the map of chains of the morphism of
  -- families that it unfolds to.
  rw [MFSet.chainsMap_def] at h3
  rw [h3, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **The pushforward of a projected fundamental chain.** The pushforward of
`projectedFundamentalChain τ hτ R w f` along a continuous map `k : Δⁿ → Z` is the image of the
generator of the chains of `(simplicial hE).base` on `Z` at `(n, f)`, with the map `k` and the
standard orientation, under the composite that defines the projected fundamental chain, read on
`Z`: the first projection, `MFSet.Family.chainsCircleShear` of `w`, the triangulation map of `τ`
and `MFSet.simplicialChainsIso`. -/
theorem singularChains_map_projectedFundamentalChain {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) (k : C(PLCell.simplex.{0} n, Z)) :
    (((singularChains R).map (TopCat.ofHom k)).f (n + 1)).hom
        (projectedFundamentalChain τ hτ R w f) =
      ((τ.chainsToSimplicial Z R hτ ≫ (MFSet.simplicialChainsIso (TopCat.of Z) R).hom).f
          (n + 1)).hom
        (((simplicial hE).toMFSet.cellMapFamily Z).chainsCircleShear R w n
          (((MFSet.Family.chainsMap R (MFSet.cellMapFamilyHomCircleShearBase Z)).f n).hom
            (MFSet.Family.chainsLof R
              (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, k⟩ :
                ((simplicial hE).base.cellMapFamily Z).Generator n)
              (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) := by
  rw [projectedFundamentalChain_def, ← projectedChains_chainsMap,
    MFSet.chainsMap_f_chainsLof_apply]
  -- The generator `CellMapFamily.postcomp k _` has the map `k.comp (ContinuousMap.id _)`, which
  -- is `k` by definition; the type of the summand depends on the generator, so the two
  -- generators cannot be rewritten into each other.
  rfl

/-- **The projected fundamental chain is a pushforward of the fundamental chain of the total
cell.** The pushforward of `totalFundamentalChain τ hτ R w f` along the first projection of the
total cell `Δⁿ × S¹` of `(n, f)` to `Δⁿ` is `projectedFundamentalChain τ hτ R w f`. -/
theorem singularChains_map_fst_totalFundamentalChain {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    (((singularChains R).map (TopCat.ofHom
        (ContinuousMap.fst : C((simplicial hE).toMFSet.cell ⟨⟨n⟩, f⟩, PLCell.simplex.{0} n)))).f
        (n + 1)).hom (totalFundamentalChain τ hτ R w f) =
      projectedFundamentalChain τ hτ R w f := by
  rw [singularChains_map_totalFundamentalChain, projectedFundamentalChain_def,
    MFSet.Family.chainsMap_f_chainsLof_apply, MFSet.Family.chainsCircleShear_chainsLof,
    LinearMap.baseChange_tmul]
  -- The summands on the two sides are those of the shifts of two generators with the same index
  -- and the same orientation: the generator with the map `ContinuousMap.fst`, and the image under
  -- the first projection of the generator with the identity map.
  congr 3
  exact MFSet.Family.Generator.ext rfl ((cast_eq _ _).trans
    ((MFSet.cellMapFamilyHomCircleShearBase_app _ _ _).trans (ContinuousMap.id_comp _)).symm)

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
  rw [projectedFundamentalChain_def, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.Hom.comm, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (((MFSet.Family.chains _ R).d (n + 1 + 1) (n + 1)).hom),
    MFSet.Family.chains_d_comp_chainsCircleShear, LinearMap.comp_apply,
    ← LinearMap.comp_apply (((MFSet.Family.chains _ R).d (n + 1) n).hom), ← ModuleCat.hom_comp]
  -- The target of the morphism given by the first projection is the family over the base of
  -- `(simplicial hE).toMFSet` read as a sheared product, which `rw` does not see as the family
  -- over the base of `(simplicial hE).toMFSet`.
  erw [HomologicalComplex.Hom.comm]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The MF-set of bases of `simplicial hE` is `MFSet.singular` only by definition
  -- (`simplicial_base`), and the generator's type depends on it, so `rw` does not match the
  -- boundary lemma of `MFSet.singular` here.
  erw [MFSet.chains_d_chainsLof_singular R f]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    projectedChains_chainsMap, projectedFundamentalChain_def]
  -- The two sides differ only in reading the cell of the generator of the face on
  -- `MFSet.singular` or on `(simplicial hE).base`, which are equal by definition.
  rfl

/-- **The boundary of the fundamental chain of a total cell** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. For a singular `(n + 1)`-simplex `f` of `E/S¹`, the singular differential of
`totalFundamentalChain τ hτ R w f` is the alternating sum over the vertices `i` of the
pushforwards of the chains `totalFundamentalChain τ hτ R w (f ∘ dⁱ)` of the faces along the face
maps of total cells `MFSet.cellFaceMap` of `(simplicial hE).toMFSet` at
`(PLCell.simplexFacet i, ⊤)`, read on the total cell of `f ∘ dⁱ` through
`MFSet.singular_faceIdx_simplexFacet`. The signs `(-1) ^ i` are those of the faces of the
simplex: the circle comes second in the orientation `orientationProdCircle w` and has no
boundary. -/
theorem singularChains_d_totalFundamentalChain {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E)) :
    (((singularChains R).obj (TopCat.of ((simplicial hE).toMFSet.cell ⟨⟨n + 1⟩, f⟩))).d
        (n + 1 + 1) (n + 1)).hom (totalFundamentalChain τ hτ R w f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom
          (X := TopCat.of
            ((simplicial hE).circleCell ⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩).total)
          (((simplicial hE).toMFSet.cellFaceMap ⟨⟨n + 1⟩, f⟩
            ((PLCell.simplexFacet i, ⊤) :
              ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).Idx × PLCell.circle.Idx)).comp
            ((ContinuousMap.ofClass (ConcreteCategory.hom (eqToHom
              (congrArg (simplicial hE).base.cell
                (MFSet.singular_faceIdx_simplexFacet f i).symm)))).prodMap
                  (ContinuousMap.id (AddCircle (1 : ℝ))))))).f (n + 1)).hom
          (totalFundamentalChain τ hτ R w (f.comp (PLCell.simplexFacetIncl i))) := by
  rw [totalFundamentalChain_def, show (1 : R) ⊗ₜ[ℤ]
      ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).orientationProdCircle w
        (PLCell.stdSimplexOrientation ⊤) =
      (((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).orientationProdCircle w).baseChange R
        (1 ⊗ₜ PLCell.stdSimplexOrientation ⊤) from (LinearMap.baseChange_tmul _ _ _).symm]
  -- The generator of the total cell is the image of the generator over the bases under the map
  -- of degree one. `chainsCircleShear_chainsLof` is stated at the types that `simp` reaches, not
  -- at the `ModuleCat.of` objects of the goal, so `rw` does not match it.
  erw [← MFSet.Family.chainsCircleShear_chainsLof]
  -- The triangulation map and the map of degree one commute with the differentials.
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.Hom.comm,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (((MFSet.Family.chains _ R).d (n + 1 + 1) (n + 1)).hom),
    MFSet.Family.chains_d_comp_chainsCircleShear, LinearMap.comp_apply]
  -- The MF-set of bases of `simplicial hE` is `MFSet.singular` only by definition
  -- (`simplicial_base`), and the generator's type depends on it, so `rw` does not match the
  -- boundary lemma of the families over `MFSet.singular` here.
  erw [MFSet.chains_d_chainsLof_singular_cast]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    singularChains_map_totalFundamentalChain, MFSet.Family.chainsCircleShear_chainsLof,
    LinearMap.baseChange_tmul]
  -- The two generators have the same index; their maps agree through the identification of
  -- the total cells of the two readings of the index of the face.
  have hcell {j j' : (simplicial hE).base.ι} (h : j = j')
      (y : (simplicial hE).toMFSet.cell j) :
      (ContinuousMap.ofClass (ConcreteCategory.hom (eqToHom
          (congrArg (simplicial hE).base.cell h.symm)))).prodMap
        (ContinuousMap.id (AddCircle (1 : ℝ)))
        (ConcreteCategory.hom (eqToHom (congrArg (simplicial hE).toMFSet.cell h)) y) = y := by
    subst h
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.id_apply]
    exact Prod.ext (CategoryTheory.id_apply y.1) rfl
  congr 4
  refine MFSet.Family.Generator.ext rfl ((cast_eq _ _).trans ?_)
  refine (MFSet.cast_continuousMap_eq_iff (Y := (simplicial hE).toMFSet)
    (X := (simplicial hE).toMFSet.cell ⟨⟨n + 1⟩, f⟩) (MFSet.singular_faceIdx_simplexFacet f i)
    _ _).mpr
    fun x => ?_
  -- The map of the face of the generator with the identity is the face map of total cells.
  exact (MFSet.cellFaceMap_apply (simplicial hE).toMFSet ⟨⟨n + 1⟩, f⟩
    ((PLCell.simplexFacet i, ⊤) :
      ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).Idx × PLCell.circle.Idx) x).symm.trans
    (congrArg ((simplicial hE).toMFSet.cellFaceMap ⟨⟨n + 1⟩, f⟩
      ((PLCell.simplexFacet i, ⊤) :
        ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).Idx × PLCell.circle.Idx))
      (hcell (MFSet.singular_faceIdx_simplexFacet f i) x)).symm

end SymplecticGeometry.CircleMFSet

end
