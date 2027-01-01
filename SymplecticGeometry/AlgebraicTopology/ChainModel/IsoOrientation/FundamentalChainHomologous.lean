/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import TauCeti.AlgebraicTopology.Singular.Empty
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# Isomorphisms of cells carry fundamental singular chains up to a boundary

Let `e : X ⟶ Y` be an isomorphism of cells (`SymplecticGeometry.PLCell.Iso`) with
`e.idxIso s = t`, and suppose that no stratum of `Y` lies below `t`, so that the pair
`Y.closedStratumPair t` has an empty second space. This file shows that the map of singular
chains of `e` sends the fundamental singular chain of `z` in `X.orientation s`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) to the fundamental singular chain of its
transport `e.orientationEquiv h z`, moved to the degree `X.dim s`, plus the singular boundary of a
chain of `Y`.

No map of vertices need realize `e`, so the two chains need not agree
(compare `SymplecticGeometry.PLCell.Iso.singularChains_map_fundamentalSingularChain`, where one
does). Their classes in the relative singular homology of `Y.closedStratumPair t` agree, by the
naturality of the orientation classes under isomorphisms of cells
(`SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`) and since the
fundamental singular chain in the closed stratum represents the orientation class
(`SymplecticGeometry.PLCell.homologyπ_fundamentalSingularChainOn`). As the second space of the
pair is empty, the quotient map from the singular chains of the closed stratum to the relative
ones is an isomorphism of complexes (Mathlib's `SSetPair.isIso_chainComplexπ`, whose hypothesis
Tau Ceti's `TopPair.hasDimensionLT_toSSetPair_left_of_isEmpty` supplies), so a relative boundary
between the two chains is a boundary in the closed stratum, and then in `Y`.

A cell whose strata form a subsingleton, such as the model circle
`SymplecticGeometry.PLCell.circle`, has no stratum below any other
(`SymplecticGeometry.PLCell.isEmpty_closedStratumPair_snd`).

## Main results

* `SymplecticGeometry.PLCell.Iso.exists_singularChains_map_fundamentalSingularChain_eq_add_d`:
  the pushforward of a fundamental singular chain along an isomorphism of cells is the
  fundamental singular chain of the transported orientation plus a boundary, when the target
  stratum has no stratum below it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TauCeti Set

namespace SymplecticGeometry.PLCell

universe u

variable {X Y : PLCell.{u}}

/-- In a cell whose strata form a subsingleton no stratum lies below another, so the union of the
closed strata below a stratum is empty. -/
instance isEmpty_closedStratumPair_snd [Subsingleton X.Idx] (s : X.Idx) :
    IsEmpty (X.closedStratumPair s).snd :=
  ⟨fun ⟨x, hx⟩ ↦ (lt_irrefl s) (Subsingleton.elim (X.stratum x) s ▸ hx)⟩

/-- A class in the relative singular homology of a pair, with coefficients `ULift ℤ`, moved along
an equality of degrees `m = n`, is the class of the relative cycle moved along the same
equality. -/
private theorem singularHomologyCongrDegreeIso_hom_homologyπ (P : TopPair.{u}) {m n : ℕ}
    (hmn : m = n)
    (x : (P.singularChainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).X m)
    (hx : ∀ j, (P.singularChainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).d m j x = 0) :
    (P.singularHomologyCongrDegreeIso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hmn).hom.hom
        (((P.singularChainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ m).hom
          (HomologicalComplex.moduleCatCyclesMk _ x _ rfl (hx _))) =
      ((P.singularChainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).homologyπ n).hom
        (HomologicalComplex.moduleCatCyclesMk _
          (((P.singularChainComplex (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).XIsoOfEq
            hmn).hom.hom x) _ rfl (by subst hmn; simpa using hx _)) := by
  subst hmn
  simp

/-- **Isomorphisms of cells carry fundamental singular chains up to a boundary.** Let
`e : X ⟶ Y` be an isomorphism of cells with `e.idxIso s = t`, where no stratum of `Y` lies below
`t`. The map of singular chains of `e` sends the fundamental singular chain of `z` in
`X.orientation s` to the fundamental singular chain of the transport `e.orientationEquiv h z`,
moved from degree `Y.dim t` to the equal degree `X.dim s`, plus the singular boundary of a chain
of `Y`. -/
theorem Iso.exists_singularChains_map_fundamentalSingularChain_eq_add_d (e : X ⟶ Y)
    {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) [IsEmpty (Y.closedStratumPair t).snd]
    (z : X.orientation s) :
    ∃ b : ((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).X (X.dim s + 1),
      (((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom (ContinuousMap.ofClass (ConcreteCategory.hom e)))).f (X.dim s)).hom
          (X.fundamentalSingularChain s z) =
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).XIsoOfEq
            (by rw [← h, dim_idxIso])).hom.hom
            (Y.fundamentalSingularChain t (e.orientationEquiv h z)) +
          (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).d (X.dim s + 1) (X.dim s)).hom b := by
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  set M := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  set Q := Y.closedStratumPair t
  set F := e.closedStratumPairHom h
  set K := (TopPair.toSSetPair.obj Q).right.chainComplex M
  -- The two chains of the closed stratum of `t`, in degree `X.dim s`.
  set a : K.X (X.dim s) :=
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst F)) M).f (X.dim s)).hom
      (X.fundamentalSingularChainOn s z)
  set c : K.X (X.dim s) := (K.XIsoOfEq ht).hom.hom
    (Y.fundamentalSingularChainOn t (e.orientationEquiv h z))
  -- Their classes in the relative homology of `Q` agree.
  have hcl := Iso.orientationEquivSingularHomology_orientationEquiv e h rfl ht z
  rw [← homologyπ_fundamentalSingularChainOn, ← homologyπ_fundamentalSingularChainOn] at hcl
  simp only [TopPair.singularHomologyCongrDegreeIso_refl, Iso.refl_hom, ModuleCat.hom_id,
    LinearMap.id_apply] at hcl
  -- `erw`: `TopPair.singularHomologyMap` is the homology map of the chain map of the pair only
  -- after unfolding the reducible `SSetPair.homologyMap`.
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk] at hcl
  have hcl' := congrArg (Q.singularHomologyCongrDegreeIso M ht).hom.hom hcl
  rw [← ModuleCat.comp_apply (Q.singularHomologyCongrDegreeIso M ht).inv, Iso.inv_hom_id,
    ModuleCat.id_apply, singularHomologyCongrDegreeIso_hom_homologyπ] at hcl'
  -- So their images in the relative chains differ by a relative boundary.
  obtain ⟨y, hy⟩ := ((Q.singularChainComplex M).moduleCat_homologyπ_eq_iff
    (by simp : (ComplexShape.down ℕ).prev (X.dim s) = X.dim s + 1) _ _).mp hcl'.symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hy
  have h1 : ((TopPair.singularChainComplexMap F M).f (X.dim s)).hom
      (((X.closedStratumPair s).singularChainComplexπ M).f (X.dim s) |>.hom
        (X.fundamentalSingularChainOn s z)) = ((Q.singularChainComplexπ M).f (X.dim s)).hom a := by
    have := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality F M) (X.dim s))
      (X.fundamentalSingularChainOn s z)
    simp only [HomologicalComplex.comp_f] at this
    exact this.symm
  have h2 : ((Q.singularChainComplex M).XIsoOfEq ht).hom.hom
      (((Q.singularChainComplexπ M).f (Y.dim t)).hom
        (Y.fundamentalSingularChainOn t (e.orientationEquiv h z))) =
      ((Q.singularChainComplexπ M).f (X.dim s)).hom c :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.XIsoOfEq_hom_naturality (Q.singularChainComplexπ M) ht)
      (Y.fundamentalSingularChainOn t (e.orientationEquiv h z))
  rw [h1, h2] at hy
  replace hy : ((Q.singularChainComplex M).d (X.dim s + 1) (X.dim s)).hom y =
      ((Q.singularChainComplexπ M).f (X.dim s)).hom (a - c) := by
    rw [hy, map_sub]
  -- The second space of `Q` is empty, so the quotient map to the relative chains is invertible
  -- and `a - c` is a boundary in the closed stratum.
  have : IsIso (Q.singularChainComplexπ M) := SSetPair.isIso_chainComplexπ _ M
  set b₀ := ((inv (Q.singularChainComplexπ M)).f (X.dim s + 1)).hom y
  have hb₀ : (K.d (X.dim s + 1) (X.dim s)).hom b₀ = a - c := by
    rw [HomologicalComplex.Hom.comm_apply, hy, ← ModuleCat.comp_apply,
      ← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f,
      ModuleCat.id_apply]
  -- Push everything forward to `Y` along the inclusion of the closed stratum.
  have hinc : TopPair.Hom.fst F ≫ TopCat.ofHom (ContinuousMap.subtypeVal (Y.stratum ⁻¹' Iic t)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (X.stratum ⁻¹' Iic s)) ≫
        TopCat.ofHom (ContinuousMap.ofClass (ConcreteCategory.hom e)) := by
    ext x
    exact Iso.closedStratumPairHom_fst_apply e h x
  set ι := TopCat.ofHom (ContinuousMap.subtypeVal (Y.stratum ⁻¹' Iic t))
  have ha : (((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s)).hom a =
      (((singularChains (ULift.{u} ℤ)).map
        (TopCat.ofHom (ContinuousMap.ofClass (ConcreteCategory.hom e)))).f (X.dim s)).hom
        (X.fundamentalSingularChain s z) := by
    rw [← map_fundamentalSingularChainOn]
    have := congrArg (fun φ ↦ (((singularChains (ULift.{u} ℤ)).map φ).f (X.dim s)).hom
      (X.fundamentalSingularChainOn s z)) hinc
    simp only [Functor.map_comp, HomologicalComplex.comp_f] at this
    exact this
  have hc : (((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s)).hom c =
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).XIsoOfEq ht).hom.hom
        (Y.fundamentalSingularChain t (e.orientationEquiv h z)) := by
    rw [← map_fundamentalSingularChainOn]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.XIsoOfEq_hom_naturality
      ((singularChains (ULift.{u} ℤ)).map ι) ht)
      (Y.fundamentalSingularChainOn t (e.orientationEquiv h z))).symm
  refine ⟨(((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s + 1)).hom b₀, ?_⟩
  -- `K` is the complex of singular chains of the closed stratum only up to unfolding
  -- `TopPair.toSSetPair`, so `hb₀` is restated there.
  have hb₀' : (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (Y.stratum ⁻¹' Iic t))).d
      (X.dim s + 1) (X.dim s)).hom b₀ = a - c := hb₀
  have hd : (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).d (X.dim s + 1) (X.dim s)).hom
      ((((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s + 1)).hom b₀) =
      (((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s)).hom (a - c) :=
    (HomologicalComplex.Hom.comm_apply ((singularChains (ULift.{u} ℤ)).map ι) _ _ b₀).trans
      (congrArg (((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s)).hom hb₀')
  -- `erw`: the subtraction in `hs` is that of `K`, which is the subtraction of the singular
  -- chains of the closed stratum only up to unfolding.
  have hs := map_sub (((singularChains (ULift.{u} ℤ)).map ι).f (X.dim s)).hom a c
  rw [hd]
  erw [hs, ha, hc]
  exact (add_sub_cancel _ _).symm

end SymplecticGeometry.PLCell

end
