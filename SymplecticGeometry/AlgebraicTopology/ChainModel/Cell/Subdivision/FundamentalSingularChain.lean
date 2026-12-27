/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.SingularSimplex
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.FundamentalChain

/-!
# The fundamental singular chain of a subdivided cell

For a stratum `s` of a cell `X` and an orientation `z` of `s`, the fundamental singular chain
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) of `s` in the barycentric subdivision
`X.subdivision`, at `z` carried along `PLCell.subdivisionIso`, pushed to `X` by the inverse of
`subdivisionIso` and moved from the degree `X.subdivision.dim s` to `X.dim s`, is Tau Ceti's
barycentric subdivision of singular chains, `TauCeti.singularSubdivisionX`, applied to the
fundamental singular chain of `z` in `X`
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision`).

Both sides are sums over the cells `c` of the fundamental chain of `z` and the permutations `π`.
The fundamental chain of `s` in the subdivision gives the cell of the flag `(c, π)`
(`PLCell.flagCell`) the coefficient `sign π` times that of `c`
(`PLCell.toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv`); the affine singular
simplex of that cell, read in `X`, is the singular simplex of `c` composed with the affine simplex
of `TauCeti.BarycentricSubdivision.vertex π` (`PLCell.toSSet_map_affineSingularSimplex_flagCell`);
and Tau Ceti's subdivision gives exactly that simplex the coefficient `sign π`
(`TauCeti.ιChainComplex_singularSubdivisionX`).

For the top stratum of the standard `n`-simplex, read further in Mathlib's topological simplex
through `PLCell.simplexHomeomorphToTop` (the homeomorphism
`PLCell.subdivisionSimplexHomeomorphToTop`) and moved to the degree `n`, the right side is
`TauCeti.singularSubdivisionX` applied to the identity simplex `TauCeti.idSimplex n`
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_simplex`). It is computed
directly in the same way, with the flags `PLCell.simplexFlagCell π` of the top simplex
(`PLCell.toFinsetFinsupp_subdivision_fundamentalChain`,
`PLCell.toSSet_map_affineSingularSimplex_simplexFlagCell`). In particular no sign from the
orientation conventions appears.

Both sides live in the same chain complex: Tau Ceti's `singularChains (ULift ℤ)` of a space `X`
is, by definition, the chain complex `(TopCat.toSSet.obj X).chainComplex` with coefficients in
`ULift ℤ` on which `TauCeti.singularSubdivisionX` acts.

## Main results

* `SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision`: the fundamental singular chain
  of a subdivided cell, read in the cell, is `TauCeti.singularSubdivisionX` of the cell's.
* `SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_simplex`: the fundamental
  singular chain of the subdivided standard simplex, read in the topological simplex, is
  `TauCeti.singularSubdivisionX` of the identity simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the barycentric subdivision in the proof
  of Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Simplicial AbstractSimplicialComplex TauCeti OrderedSimplicialChain

universe u

namespace SymplecticGeometry

namespace PLCell

/-! ### The subdivided standard simplex -/

variable {n : ℕ}

/-- The computation behind `fundamentalSingularChain_subdivision_simplex`, for an ordered
`n`-chain whose function on finite sets is the signed sum of the flags. -/
private theorem chainComplexMap_affineSingularChainLinearMap
    (x : OrderedSimplicialChain (simplex.{u} n).subdivision.triangulation.K ℤ n)
    (hx : toFinsetFinsupp ℤ n x =
      ∑ π : Equiv.Perm (Fin (n + 1)), Finsupp.single (simplexFlag.{u} π) (Equiv.Perm.sign π : ℤ)) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f n).hom
      (((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (simplex.{u} n).subdivision.triangulation.e.toContinuousMap))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f n).hom
        (affineSingularChainLinearMap (simplex.{u} n).subdivision.triangulation.K
          (ULift.{u} ℤ) n
          (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
            (map_zero _) x))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1) := by
  have hx' : x = ∑ π : Equiv.Perm (Fin (n + 1)),
      Finsupp.single (simplexFlagCell.{u} π) (Equiv.Perm.sign π : ℤ) := by
    refine toFinsetFinsupp_injective ?_
    rw [hx, map_sum]
    simp only [toFinsetFinsupp_single, simplexFlagCell_val]
  have hmap : Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom
      (map_zero _) x = ∑ π : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (simplexFlagCell.{u} π) (ULift.up (Equiv.Perm.sign π : ℤ)) := by
    rw [hx', Finsupp.mapRange_finsetSum]
    simp only [Finsupp.mapRange_single]
    -- `ULift.ringEquiv.symm` is `ULift.up` by definition; Mathlib states no lemma for it.
    rfl
  rw [hmap,
    ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp,
    ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
    ιChainComplex_singularSubdivisionX, map_sum, map_sum, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [affineSingularChainLinearMap_single, ← LinearMap.comp_apply (ModuleCat.Hom.hom _)
    (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp, SSet.ι_chainComplexMap_f]
  have hz : (ULift.up (Equiv.Perm.sign π : ℤ) : ULift.{u} ℤ) = (Equiv.Perm.sign π : ℤ) • 1 :=
    ULift.ext (by simp)
  rw [toSSet_map_affineSingularSimplex_simplexFlagCell π, hz, map_zsmul, Units.smul_def,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- **The fundamental singular chain of the subdivided standard simplex is Tau Ceti's
barycentric subdivision of the identity simplex.** The fundamental singular chain of the top
stratum of `(simplex n).subdivision`, at the standard orientation carried along `subdivisionIso`,
pushed to Mathlib's topological simplex by the inverse of `subdivisionIso` followed by
`simplexHomeomorphToTop`, and moved from the degree `(simplex n).subdivision.dim ⊤` to the equal
degree `n`, is `TauCeti.singularSubdivisionX` applied to the identity simplex
`TauCeti.idSimplex n` with coefficient `1`. -/
theorem fundamentalSingularChain_subdivision_simplex (n : ℕ) :
    (((singularChains (ULift.{u} ℤ)).obj (simplexModel.{u} n)).XIsoOfEq
        ((subdivision_dim _ ⊤).trans simplex_dim_top)).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom (subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap)).f _).hom
        ((simplex.{u} n).subdivision.fundamentalSingularChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
          (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1) := by
  have h : (simplex.{u} n).subdivision.dim ⊤ = n := (subdivision_dim _ ⊤).trans simplex_dim_top
  -- Moving to the degree `n` after both homeomorphisms is moving the ordered chain.
  have hg := XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap (R := ULift.{u} ℤ)
    (TopCat.ofHom (simplex.{u} n).subdivision.triangulation.e.toContinuousMap ≫
      TopCat.ofHom (subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap) h
  simp only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.coe_comp] at hg
  rw [fundamentalSingularChain_apply]
  refine (hg _).trans ?_
  rw [← mapRange_cast]
  exact chainComplexMap_affineSingularChainLinearMap _
    ((toFinsetFinsupp_cast h _).trans (toFinsetFinsupp_subdivision_fundamentalChain n))


/-! ### Every cell -/

/-- The computation behind `fundamentalSingularChain_subdivision`, for any ordered chain `y` of
the triangulating complex of `X`: Tau Ceti's subdivision of the singular chain of `y` in `X` is
the singular chain in `X` of the chain of `X.subdivision` that gives the cell of each flag
`(c, π)` the coefficient `sign π` times that of `c` in `y`. -/
private theorem singularSubdivisionX_chainComplexMap_affineSingularChainLinearMap (X : PLCell.{u})
    {d : ℕ} (y : OrderedSimplicialChain X.triangulation.K ℤ d) :
    ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom X.subdivision.triangulation.e.toContinuousMap ≫ TopCat.ofHom
          (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f d).hom
      (affineSingularChainLinearMap X.subdivision.triangulation.K (ULift.{u} ℤ) d
        (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
          (y.sum fun c a => ∑ π : Equiv.Perm (Fin (d + 1)),
            Finsupp.single (flagCell c.val.property c.property π) (Equiv.Perm.sign π * a)))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (TopCat.of X) d).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom X.triangulation.e.toContinuousMap))
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).f d).hom
          (affineSingularChainLinearMap X.triangulation.K (ULift.{u} ℤ) d
            (Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom (map_zero _)
              y))) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        simp [mul_add, Finsupp.single_add, Finset.sum_add_distrib]),
      Finsupp.mapRange_add (map_add _), Finsupp.mapRange_add (map_add _), map_add, map_add,
      map_add, map_add, map_add, h₁, h₂]
  | single c a =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.mapRange_finsetSum, map_sum, map_sum,
      Finsupp.mapRange_single, affineSingularChainLinearMap_single,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      SSet.ι_chainComplexMap_f_assoc, ιChainComplex_singularSubdivisionX, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finsupp.mapRange_single, affineSingularChainLinearMap_single,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom _) (ModuleCat.Hom.hom _), ← ModuleCat.hom_comp,
      SSet.ι_chainComplexMap_f, toSSet_map_affineSingularSimplex_flagCell,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      RealizationCell.toSSetObjEquiv_affineSingularSimplex, ConcreteCategory.hom_ofHom,
      Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ← map_zsmul, ← map_zsmul,
      smul_eq_mul]

/-- The fundamental chain of a stratum `s` of `X.subdivision`, at an orientation `z` of `s` carried
along `subdivisionIso` and moved to the degree `X.dim s`, gives the cell of each flag `(c, π)` of a
cell `c` of the fundamental chain of `z` the coefficient `sign π` times that of `c`. -/
private theorem cast_subdivision_fundamentalChain_orientationEquiv (X : PLCell.{u}) (s : X.Idx)
    (z : X.orientation s) :
    LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain X.subdivision.triangulation.K ℤ)
      (subdivision_dim X s) (X.subdivision.fundamentalChain s
        (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z)) =
      (X.fundamentalChain s z).sum fun c a => ∑ π : Equiv.Perm (Fin (X.dim s + 1)),
        Finsupp.single (flagCell c.val.property c.property π) (Equiv.Perm.sign π * a) := by
  classical
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_cast, toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv,
    map_finsuppSum, Finsupp.sum]
  simp only [map_sum, toFinsetFinsupp_single, flagCell_val]
  -- The faces in the support of `z` are the vertex sets of the cells in the support of its
  -- fundamental chain.
  refine Finset.sum_bij' (fun σ _ => ⟨⟨σ.val, X.subcomplex_le s
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).1⟩,
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).2⟩)
    (fun c hc => ⟨c.val.val, ?_⟩) (fun σ _ => ?_) (fun c _ => Finset.mem_attach _ _)
    (fun σ _ => rfl) (fun c _ => rfl) (fun σ _ => ?_)
  · rwa [Finsupp.mem_support_iff, ← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain,
      ← Finsupp.mem_support_iff] at hc
  · rw [Finsupp.mem_support_iff, ← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain,
      ← Finsupp.mem_support_iff]
    exact σ.property
  · rw [← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain]

/-- **The fundamental singular chain of a subdivided cell is Tau Ceti's barycentric subdivision
of the cell's.** For a stratum `s` of a cell `X` and an orientation `z` of `s`, the fundamental
singular chain of `s` in `X.subdivision`, at `z` carried along `subdivisionIso`, pushed to `X` by
the inverse of `subdivisionIso` and moved from the degree `X.subdivision.dim s` to the equal
degree `X.dim s`, is `TauCeti.singularSubdivisionX` applied to the fundamental singular chain of
`z` in `X`. -/
theorem fundamentalSingularChain_subdivision (X : PLCell.{u}) (s : X.Idx) (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).obj (TopCat.of X)).XIsoOfEq (subdivision_dim X s)).hom.hom
      ((((singularChains (ULift.{u} ℤ)).map (TopCat.ofHom
          (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap)).f _).hom
        (X.subdivision.fundamentalSingularChain s
          (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z))) =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (TopCat.of X)
        (X.dim s)).hom (X.fundamentalSingularChain s z) := by
  -- Moving to the degree `X.dim s` after both maps is moving the ordered chain.
  have hg := XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap (R := ULift.{u} ℤ)
    (TopCat.ofHom X.subdivision.triangulation.e.toContinuousMap ≫ TopCat.ofHom
      (Iso.toPLHomeomorph (inv X.subdivisionIso)).toHomeomorph.toContinuousMap)
    (subdivision_dim X s)
  rw [Functor.map_comp, HomologicalComplex.comp_f _ _ (X.subdivision.dim s),
    ModuleCat.hom_comp] at hg
  rw [fundamentalSingularChain_apply]
  refine (hg _).trans ?_
  rw [← Functor.map_comp, ← mapRange_cast, cast_subdivision_fundamentalChain_orientationEquiv,
    fundamentalSingularChain_apply]
  exact singularSubdivisionX_chainComplexMap_affineSingularChainLinearMap X _

end PLCell

end SymplecticGeometry

end
