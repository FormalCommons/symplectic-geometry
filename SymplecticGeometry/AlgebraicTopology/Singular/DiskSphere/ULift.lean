/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.DiskGenerator
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube

/-!
# The fixed generator of the disc pair across universes

This file compares the fixed generator `TauCeti.diskFundamentalClass.{max v u} m` of
`Hₘ(Dᵐ, ∂Dᵐ; ULift.{max v u} ℤ)` with the one of the smaller universe `v`.

The universe lift of the disc pair `TauCeti.diskBoundaryPair.{v} m` has both spaces lifted twice;
`TauCeti.diskBoundaryPairULiftHom m` is the map of pairs onto `TauCeti.diskBoundaryPair.{max v u} m`
that unwraps the two layers of `ULift`. The main result,
`TauCeti.diskFundamentalClass_eq_uliftSingularHomologyMap`, says that the generator in the
larger universe is the universe lift of the generator in universe `v`, carried by the map
`TopPair.uliftSingularHomologyMap` of `TauCeti.diskBoundaryPairULiftHom m`: the comparison
`TopPair.uliftSingularHomologyIso`, the map of pairs, and the change of coefficients
`ModuleCat.uliftFunctorObjULiftIso` from `ULift.{u} (ULift.{v} ℤ)` to `ULift.{max v u} ℤ`. The
sign is `+1` in every dimension.

Its consequence on the boundary sphere,
`TauCeti.singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom`, compares the
images of the two generators under the connecting maps of the disc pairs, through
`TopCat.uliftSingularHomologyIso` and the unwrapping map of the boundary spheres.

The proof in dimension `m = 0` follows the class of the centre of the disc, which
`TopPair.uliftSingularHomologyMap_up_singularHomology₀Section_singularHomologyπ_apply` carries
across universes. In dimension `m = n + 1` it maps both sides into `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` by
Tau Ceti's inclusion `TauCeti.diskBoundaryPairToComplZero`, which induces an isomorphism there
(`TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplZero`).
There the generator of the disc pair becomes Tau Ceti's standard local generator
(`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`), and the
standard local generators correspond across universes
(`TauCeti.uliftSingularHomologyMap_up_stdULiftLocalHomologyIso_inv`).
This follows the proof of
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`.

## Main declarations

* `TauCeti.diskBoundaryPairULiftHom`: the map of pairs from the universe lift of the disc pair to
  the disc pair of the larger universe.
* `TauCeti.diskFundamentalClass_eq_uliftSingularHomologyMap`: the fixed generator of the disc
  pair is the universe lift of the one of a smaller universe.
* `TauCeti.singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom`: the same for
  their images in the homology of the boundary sphere.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (Example 2.23) and
  Section 2.2.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti

/-- The map of pairs from the universe lift of the disc pair `(Dᵐ, ∂Dᵐ)` of universe `v` to the disc
pair of universe `max v u`, which unwraps the two layers of `ULift` on both spaces. -/
def diskBoundaryPairULiftHom (m : ℕ) :
    TopPair.uliftFunctor.{v, u}.obj (diskBoundaryPair.{v} m) ⟶ diskBoundaryPair.{max v u} m :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ULift.up x.down.down, by fun_prop⟩)
    (TopCat.ofHom ⟨fun s ↦ ULift.up s.down.down, by fun_prop⟩)
    (by ext; rfl)

/-- On the discs, `TauCeti.diskBoundaryPairULiftHom` unwraps the two layers of `ULift`. -/
lemma diskBoundaryPairULiftHom_fst_apply (m : ℕ)
    (x : (TopPair.uliftFunctor.{v, u}.obj (diskBoundaryPair.{v} m)).fst) :
    TopPair.Hom.fst (diskBoundaryPairULiftHom m) x = ULift.up x.down.down :=
  (rfl)

/-- On the boundary spheres, `TauCeti.diskBoundaryPairULiftHom` unwraps the two layers of
`ULift`. -/
lemma diskBoundaryPairULiftHom_snd_apply (m : ℕ)
    (s : (TopPair.uliftFunctor.{v, u}.obj (diskBoundaryPair.{v} m)).snd) :
    TopPair.Hom.snd (diskBoundaryPairULiftHom m) s = ULift.up s.down.down :=
  (rfl)

/-- From universe `0`, `TauCeti.diskBoundaryPairULiftHom` on the boundary spheres is the universe
lift of the homeomorphism `Homeomorph.ulift` from `ULift S` onto the sphere `S`. -/
lemma diskBoundaryPairULiftHom_snd (m : ℕ) :
    TopPair.Hom.snd (diskBoundaryPairULiftHom.{0, u} m) =
      TopCat.uliftFunctor.{u}.map (TopCat.ofHom (Homeomorph.ulift.{0, 0}
        (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)).toContinuousMap) := by
  ext x
  rw [diskBoundaryPairULiftHom_snd_apply]
  -- Both sides unwrap the two layers of `ULift`, by the definitions of `TopCat.uliftFunctor` and
  -- `Homeomorph.ulift`.
  rfl

/-- The inclusion of the disc pair into `(ℝᵐ, ℝᵐ ∖ {0})` after the unwrapping map of pairs is the
universe lift of the inclusion of universe `v`, followed by the map of pairs of the relabelling of
coordinates. -/
private lemma diskBoundaryPairULiftHom_comp_diskBoundaryPairToComplZero (m : ℕ) :
    diskBoundaryPairULiftHom.{v, u} m ≫ diskBoundaryPairToComplZero.{max v u} m =
      TopPair.uliftFunctor.{v, u}.map (diskBoundaryPairToComplZero.{v} m) ≫
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.trans Equiv.ulift.symm :
          ULift.{v} (Fin m) ≃ ULift.{max v u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  refine PiLp.ext fun i ↦ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, LinearIsometry.uliftComplZeroPairHom_fst_apply,
    TopPair.uliftFunctor_map_fst, TopCat.uliftFunctorObjHomeo_symm_naturality_apply,
    diskBoundaryPairToComplZero_fst_apply_ofLp]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply,
    Equiv.ulift_apply, Equiv.ulift_symm_apply]
  exact (diskBoundaryPairToComplZero_fst_apply_ofLp.{v} m
    ((TopCat.disk m).uliftFunctorObjHomeo.symm x) ⟨i.down⟩).symm

private theorem diskFundamentalClass_eq_uliftSingularHomologyMap_succ (n : ℕ) :
    diskFundamentalClass.{max v u} (n + 1) =
      TopPair.uliftSingularHomologyMap (diskBoundaryPairULiftHom.{v, u} (n + 1)) (n + 1)
        (ULift.up.{u} (diskFundamentalClass.{v} (n + 1))) := by
  have key :
      TopPair.uliftSingularHomologyMap (diskBoundaryPairULiftHom.{v, u} (n + 1)) (n + 1) ≫
        TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{max v u} (n + 1)) _ (n + 1) =
      (ModuleCat.uliftFunctor.{u} ℤ).map (TopPair.singularHomologyMap
          (diskBoundaryPairToComplZero.{v} (n + 1)) (ModuleCat.of ℤ (ULift.{v} ℤ)) (n + 1)) ≫
        TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.trans Equiv.ulift.symm :
            ULift.{v} (Fin (n + 1)) ≃ ULift.{max v u} (Fin (n + 1)))
          ).toLinearIsometry.uliftComplZeroPairHom (n + 1) := by
    rw [TopPair.uliftSingularHomologyMap_comp_singularHomologyMap,
      diskBoundaryPairULiftHom_comp_diskBoundaryPairToComplZero,
      TopPair.map_singularHomologyMap_comp_uliftSingularHomologyMap]
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap
    (diskBoundaryPairToComplZero.{max v u} (n + 1)) _ (n + 1))).1 inferInstance
  rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom key.symm _)
  refine (uliftSingularHomologyMap_up_stdULiftLocalHomologyIso_inv.{v, u} n).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
  exact congrArg _ (congrArg ULift.up
    (singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ.{v} n)).symm

private theorem diskFundamentalClass_eq_uliftSingularHomologyMap_zero :
    diskFundamentalClass.{max v u} 0 =
      TopPair.uliftSingularHomologyMap (diskBoundaryPairULiftHom.{v, u} 0) 0
        (ULift.up.{u} (diskFundamentalClass.{v} 0)) := by
  rw [diskFundamentalClass_def, diskFundamentalClass_def,
    singularHomologyDiskBoundaryPairIso_zero_inv,
    singularHomologyDiskBoundaryPairIso_zero_inv]
  refine Eq.trans ?_
    (TopPair.uliftSingularHomologyMap_up_singularHomology₀Section_singularHomologyπ_apply
      (diskBoundaryPairULiftHom.{v, u} 0) (diskCenter.{v} 0) 1).symm
  exact ConcreteCategory.congr_hom (congrArg (fun x ↦
    singularHomology₀Section (ModuleCat.of ℤ (ULift.{max v u} ℤ)) x ≫
      (diskBoundaryPair.{max v u} 0).singularHomologyπ _ 0)
    (ULift.ext (Subtype.ext (PiLp.ext fun i ↦ i.elim0)))) _

/-- **The fixed generator of the disc pair across universes.** For every `m`, the generator
`TauCeti.diskFundamentalClass.{max v u} m` of `Hₘ(Dᵐ, ∂Dᵐ; ULift.{max v u} ℤ)` is the universe
lift of the generator `TauCeti.diskFundamentalClass.{v} m`, carried by the map
`TopPair.uliftSingularHomologyMap` of the map of pairs `TauCeti.diskBoundaryPairULiftHom m` that
unwraps the two layers of `ULift`: the comparison `TopPair.uliftSingularHomologyIso`, the map of
pairs, and the change of coefficients from `ULift.{u} (ULift.{v} ℤ)` to `ULift.{max v u} ℤ`. -/
theorem diskFundamentalClass_eq_uliftSingularHomologyMap (m : ℕ) :
    diskFundamentalClass.{max v u} m =
      TopPair.uliftSingularHomologyMap (diskBoundaryPairULiftHom.{v, u} m) m
        (ULift.up.{u} (diskFundamentalClass.{v} m)) := by
  cases m with
  | zero => exact diskFundamentalClass_eq_uliftSingularHomologyMap_zero
  | succ n => exact diskFundamentalClass_eq_uliftSingularHomologyMap_succ n

/-- **The boundary of the fixed generator across universes.** For every `m`, the image of
`TauCeti.diskFundamentalClass.{max v u} (m + 1)` under the connecting map of the disc pair, in the
homology of the boundary sphere `Sᵐ`, is the universe lift of the image of
`TauCeti.diskFundamentalClass.{v} (m + 1)`, carried by the comparison
`TopCat.uliftSingularHomologyIso`, the map of the boundary spheres that unwraps the two layers of
`ULift`, and the change of coefficients from `ULift.{u} (ULift.{v} ℤ)` to `ULift.{max v u} ℤ`. -/
theorem singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom (m : ℕ) :
    ((diskBoundaryPair.{max v u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{max v u} ℤ))
        (m + 1) m) (diskFundamentalClass.{max v u} (m + 1)) =
      ((TopCat.uliftSingularHomologyIso.{0, v, u} (diskBoundaryPair.{v} (m + 1)).snd
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (diskBoundaryPairULiftHom.{v, u} (m + 1))))
          ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ))) m ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} ℤ) m).map
          (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} ℤ).hom).app
          (diskBoundaryPair.{max v u} (m + 1)).snd)
        (ULift.up.{u} (((diskBoundaryPair.{v} (m + 1)).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1) m) (diskFundamentalClass.{v} (m + 1)))) := by
  have key :
      TopPair.uliftSingularHomologyMap (diskBoundaryPairULiftHom.{v, u} (m + 1)) (m + 1) ≫
        (diskBoundaryPair.{max v u} (m + 1)).singularHomologyδ _ (m + 1) m =
      (ModuleCat.uliftFunctor.{u} ℤ).map ((diskBoundaryPair.{v} (m + 1)).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1) m) ≫
        (TopCat.uliftSingularHomologyIso.{0, v, u} (diskBoundaryPair.{v} (m + 1)).snd
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (diskBoundaryPairULiftHom.{v, u} (m + 1)))) _ m ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} ℤ) m).map
          (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} ℤ).hom).app
          (diskBoundaryPair.{max v u} (m + 1)).snd := by
    rw [TopPair.uliftSingularHomologyMap_def, Category.assoc, Category.assoc,
      ← TopPair.singularHomologyδ_coefficient_naturality]
    -- The connecting maps land in the singular homology of the boundary spheres, which is the
    -- homology of their singular simplicial sets only up to unfolding, so the naturality squares
    -- are composed as terms.
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (TopPair.singularHomologyδ_naturality _ (diskBoundaryPairULiftHom.{v, u} (m + 1))
        (m + 1) m rfl).symm).trans (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom.{0, v, u}
        (diskBoundaryPair.{v} (m + 1)) (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1) m rfl).symm).trans
      (Category.assoc _ _ _))
  rw [diskFundamentalClass_eq_uliftSingularHomologyMap.{v, u} (m + 1)]
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  refine (ConcreteCategory.congr_hom key _).trans ?_
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
  exact ConcreteCategory.comp_apply _ _ _

end TauCeti

end
