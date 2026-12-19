/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube

/-!
# The fixed generator of the disc pair across universes

This file compares the fixed generator `TauCeti.diskFundamentalClass.{max v u} m` of
`Hₘ(Dᵐ, ∂Dᵐ; ULift.{max v u} ℤ)` with the one of the smaller universe `v`.

The universe lift of the disc pair `TauCeti.diskBoundaryPair.{v} m` has both spaces lifted twice;
`TauCeti.diskBoundaryPairULiftHom m` is the map of pairs onto `TauCeti.diskBoundaryPair.{max v u} m`
that unwraps the two layers of `ULift`. The main result,
`TauCeti.diskFundamentalClass_eq_uliftSingularHomologyIso_hom`, says that the generator in the
larger universe is the universe lift of the generator in universe `v`, carried by the comparison
`TopPair.uliftSingularHomologyIso`, the map of pairs `TauCeti.diskBoundaryPairULiftHom m`, and the
change of coefficients from `ULift.{u} (ULift.{v} ℤ)` to `ULift.{max v u} ℤ`. The sign is `+1` in
every dimension.

Its consequence on the boundary sphere,
`TauCeti.singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom`, compares the
images of the two generators under the connecting maps of the disc pairs, through
`TopCat.uliftSingularHomologyIso` and the unwrapping map of the boundary spheres.

The proof in dimension `m = 0` follows the class of the centre of the disc, which
`TopPair.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom` carries
across universes. In dimension `m = n + 1` it maps both sides into `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` by
Tau Ceti's inclusion `TauCeti.diskBoundaryPairToComplZero`, which induces an isomorphism there
(`TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplZero`), since it sends the generator of
the disc pair to Tau Ceti's standard local generator
(`singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero`);
the standard local generators correspond across universes
(`TauCeti.uliftSingularHomologyIso_hom_singularHomologyMap_singularHomologyCoefficientMap_apply`).
This follows the proof of
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`.

## Main declarations

* `TauCeti.diskBoundaryPairULiftHom`: the map of pairs from the universe lift of the disc pair to
  the disc pair of the larger universe.
* `TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplZero`: in positive dimension `n + 1`,
  the inclusion `(Dⁿ⁺¹, ∂Dⁿ⁺¹) ⟶ (ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` induces an isomorphism on `Hₙ₊₁`.
* `TauCeti.diskFundamentalClass_eq_uliftSingularHomologyIso_hom`: the fixed generator of the disc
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

open CategoryTheory Limits

universe w v u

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


/-- In positive dimension, the inclusion of the disc pair `(Dⁿ⁺¹, ∂Dⁿ⁺¹)` into
`(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` induces an isomorphism on `Hₙ₊₁`: it sends the generator of the disc pair to
the standard local generator. -/
instance isIso_singularHomologyMap_diskBoundaryPairToComplZero {C : Type*} [Category C]
    [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{w} (n + 1)) R (n + 1)) := by
  rw [← Iso.hom_inv_id_assoc (singularHomologyDiskBoundaryPairIso R (n + 1))
      (TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{w} (n + 1)) R (n + 1)),
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero]
  infer_instance

private theorem diskFundamentalClass_eq_uliftSingularHomologyIso_hom_succ (n : ℕ) :
    diskFundamentalClass.{max v u} (n + 1) =
      (((diskBoundaryPair.{v} (n + 1)).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (n + 1)).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} (n + 1))
          ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ))) (n + 1) ≫
        (diskBoundaryPair.{max v u} (n + 1)).singularHomologyCoefficientMap
          (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
            ULift.moduleEquiv.symm).toLinearMap :
            (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
              ModuleCat.of ℤ (ULift.{max v u} ℤ)) (n + 1))
        (ULift.up.{u} (diskFundamentalClass.{v} (n + 1))) := by
  -- The steps below are stated for any change of coefficients `c`: the one of the statement is
  -- typed through an ascription, which `rw` does not see through.
  have key : ∀ {Z : ModuleCat.{max v u} ℤ}
      (c : (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶ Z),
      ((diskBoundaryPair.{v} (n + 1)).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (n + 1)).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} (n + 1)) _ (n + 1) ≫
        (diskBoundaryPair.{max v u} (n + 1)).singularHomologyCoefficientMap c (n + 1) ≫
        TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{max v u} (n + 1)) Z (n + 1) =
      (ModuleCat.uliftFunctor.{u} ℤ).map (TopPair.singularHomologyMap
          (diskBoundaryPairToComplZero.{v} (n + 1)) (ModuleCat.of ℤ (ULift.{v} ℤ)) (n + 1)) ≫
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{v} (Fin (n + 1))))))
          ).uliftSingularHomologyIso (ModuleCat.of ℤ (ULift.{v} ℤ)) (n + 1)).hom ≫
        TopPair.singularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.trans Equiv.ulift.symm :
            ULift.{v} (Fin (n + 1)) ≃ ULift.{max v u} (Fin (n + 1)))
          ).toLinearIsometry.uliftComplZeroPairHom _ (n + 1) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of
          (EuclideanSpace ℝ (ULift.{max v u} (Fin (n + 1))))))).singularHomologyCoefficientMap
          c (n + 1) := by
    intro Z c
    rw [← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      ← TopPair.singularHomologyMap_comp_assoc,
      diskBoundaryPairULiftHom_comp_diskBoundaryPairToComplZero,
      TopPair.singularHomologyMap_comp_assoc,
      TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom_assoc]
  apply (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap
    (diskBoundaryPairToComplZero.{max v u} (n + 1)) _ (n + 1))).1 inferInstance
  rw [diskFundamentalClass_def, diskFundamentalClass_def]
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero
      (ModuleCat.of ℤ (ULift.{max v u} ℤ)) n) (ULift.up 1))).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (key _).symm _)
  refine
    (uliftSingularHomologyIso_hom_singularHomologyMap_singularHomologyCoefficientMap_apply.{v, u}
      n).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
  exact congrArg _ (congrArg ULift.up ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom
      (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero
        (ModuleCat.of ℤ (ULift.{v} ℤ)) n) (ULift.up 1)))).symm

private theorem diskFundamentalClass_eq_uliftSingularHomologyIso_hom_zero :
    diskFundamentalClass.{max v u} 0 =
      (((diskBoundaryPair.{v} 0).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) 0).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} 0)
          ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ))) 0 ≫
        (diskBoundaryPair.{max v u} 0).singularHomologyCoefficientMap
          (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
            ULift.moduleEquiv.symm).toLinearMap :
            (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
              ModuleCat.of ℤ (ULift.{max v u} ℤ)) 0)
        (ULift.up.{u} (diskFundamentalClass.{v} 0)) := by
  -- As in positive dimension, the steps are stated for any change of coefficients `c`.
  have key : ∀ {Z : ModuleCat.{max v u} ℤ}
      (c : (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶ Z),
      (ModuleCat.uliftFunctor.{u} ℤ).map (singularHomology₀Section (ModuleCat.of ℤ (ULift.{v} ℤ))
          (diskCenter.{v} 0) ≫ (diskBoundaryPair.{v} 0).singularHomologyπ _ 0) ≫
        ((diskBoundaryPair.{v} 0).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) 0).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} 0) _ 0 ≫
        (diskBoundaryPair.{max v u} 0).singularHomologyCoefficientMap c 0 =
      (singularHomology₀Section _ (diskCenter.{max v u} 0) ≫
        (diskBoundaryPair.{max v u} 0).singularHomologyπ _ 0) ≫
        (diskBoundaryPair.{max v u} 0).singularHomologyCoefficientMap c 0 := by
    intro Z c
    -- The section and the quotient maps are typed on objects that agree only up to unfolding, so
    -- the composites are reassociated by unification rather than by `rw`.
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (TopPair.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom
        (diskBoundaryPair.{v} 0) (ModuleCat.of ℤ (ULift.{v} ℤ)) (diskCenter.{v} 0))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ (diskBoundaryPair.{max v u} 0).singularHomologyCoefficientMap c 0)
      (TopPair.singularHomology₀Section_singularHomologyMap _
        ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)))
        (diskBoundaryPairULiftHom.{v, u} 0) ((diskBoundaryPair.{v} 0).fst.uliftFunctorObjHomeo.{u}
          (diskCenter.{v} 0)) (diskCenter.{max v u} 0)
        (ULift.ext (Subtype.ext (PiLp.ext fun i ↦ i.elim0)))))
  rw [diskFundamentalClass_def, diskFundamentalClass_def,
    singularHomologyDiskBoundaryPairIso_zero_inv,
    singularHomologyDiskBoundaryPairIso_zero_inv]
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (key
    (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
      ULift.moduleEquiv.symm).toLinearMap :
      (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
        ModuleCat.of ℤ (ULift.{max v u} ℤ))) (ULift.up (ULift.up 1))).symm
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  -- The change of coefficients sends `ULift.up (ULift.up 1)` to `ULift.up 1` by definition.
  exact (TopPair.singularHomology₀Section_singularHomologyπ_coefficient_naturality_apply
    (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
      ULift.moduleEquiv.symm).toLinearMap :
      (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
        ModuleCat.of ℤ (ULift.{max v u} ℤ)) _ _ (ULift.up (ULift.up 1))).symm


/-- **The fixed generator of the disc pair across universes.** For every `m`, the generator
`TauCeti.diskFundamentalClass.{max v u} m` of `Hₘ(Dᵐ, ∂Dᵐ; ULift.{max v u} ℤ)` is the universe
lift of the generator `TauCeti.diskFundamentalClass.{v} m`, carried by the comparison
`TopPair.uliftSingularHomologyIso`, the map of pairs `TauCeti.diskBoundaryPairULiftHom m` that
unwraps the two layers of `ULift`, and the change of coefficients from `ULift.{u} (ULift.{v} ℤ)`
to `ULift.{max v u} ℤ`. -/
theorem diskFundamentalClass_eq_uliftSingularHomologyIso_hom (m : ℕ) :
    diskFundamentalClass.{max v u} m =
      (((diskBoundaryPair.{v} m).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} m)
          ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ))) m ≫
        (diskBoundaryPair.{max v u} m).singularHomologyCoefficientMap
          (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
            ULift.moduleEquiv.symm).toLinearMap :
            (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
              ModuleCat.of ℤ (ULift.{max v u} ℤ)) m)
        (ULift.up.{u} (diskFundamentalClass.{v} m)) := by
  cases m with
  | zero => exact diskFundamentalClass_eq_uliftSingularHomologyIso_hom_zero
  | succ n => exact diskFundamentalClass_eq_uliftSingularHomologyIso_hom_succ n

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
          (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
            ULift.moduleEquiv.symm).toLinearMap :
            (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
              ModuleCat.of ℤ (ULift.{max v u} ℤ))).app (diskBoundaryPair.{max v u} (m + 1)).snd)
        (ULift.up.{u} (((diskBoundaryPair.{v} (m + 1)).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1) m) (diskFundamentalClass.{v} (m + 1)))) := by
  -- The steps are stated for any change of coefficients `c`, as in the proofs above.
  have key : ∀ {Z : ModuleCat.{max v u} ℤ}
      (c : (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶ Z),
      ((diskBoundaryPair.{v} (m + 1)).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1)).hom ≫
        TopPair.singularHomologyMap (diskBoundaryPairULiftHom.{v, u} (m + 1)) _ (m + 1) ≫
        (diskBoundaryPair.{max v u} (m + 1)).singularHomologyCoefficientMap c (m + 1) ≫
        (diskBoundaryPair.{max v u} (m + 1)).singularHomologyδ Z (m + 1) m =
      (ModuleCat.uliftFunctor.{u} ℤ).map ((diskBoundaryPair.{v} (m + 1)).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{v} ℤ)) (m + 1) m) ≫
        (TopCat.uliftSingularHomologyIso.{0, v, u} (diskBoundaryPair.{v} (m + 1)).snd
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (diskBoundaryPairULiftHom.{v, u} (m + 1)))) _ m ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v u} ℤ) m).map c).app
          (diskBoundaryPair.{max v u} (m + 1)).snd := by
    intro Z c
    rw [← TopPair.singularHomologyδ_coefficient_naturality]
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
  rw [diskFundamentalClass_eq_uliftSingularHomologyIso_hom.{v, u} (m + 1)]
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  refine (ConcreteCategory.congr_hom (key _) _).trans ?_
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
  exact ConcreteCategory.comp_apply _ _ _

end TauCeti

end
