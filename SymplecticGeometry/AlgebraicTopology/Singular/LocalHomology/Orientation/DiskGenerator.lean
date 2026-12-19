/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.StandardGenerator

/-!
# The disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0})` against the standard local orientation

For a universe `u`, the disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)` is the image of the
fundamental class `TauCeti.diskFundamentalClass.{u} m` of the disk pair `(Dᵐ, Sᵐ⁻¹)` under its
inclusion `TauCeti.diskBoundaryPairToComplZero.{u} m` into `(ℝᵐ, ℝᵐ ∖ {0})`, with `ℝᵐ` written
`EuclideanSpace ℝ (ULift.{u} (Fin m))`. The standard homological orientation
`TauCeti.HomologicalOrientation.euclideanSpace m` has at `0` a local orientation in
`Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{0} ℤ)`, with `ℝᵐ` written `EuclideanSpace ℝ (Fin m)` in universe `0`.

This file shows that the two agree, with sign `+1` in every dimension `m`, including `m = 0`
(`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`): the disk
generator is the local orientation at `0`, carried to universe `u` by
`LinearIsometry.uliftComplZeroHomologyMap`, the comparison of relative singular homology across
universes `TopPair.uliftSingularHomologyIso` followed by the map of pairs of the linear isometry
`EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (ULift.{u} (Fin m))` that relabels the coordinates
and by the change of coefficients from `ULift.{u} (ULift.{0} ℤ)` to `ULift.{u} ℤ`.

The proof puts together three comparisons, each with sign `+1`:

* in dimension `n + 1`, the disk generator is Tau Ceti's standard generator
  `TauCeti.stdULiftLocalHomologyIso`
  (`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`, from Tau
  Ceti's
  `singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero`);
  in dimension `0`, it is the class of the point `0`
  (`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero`);
* `TauCeti.HomologicalOrientation.coe_euclideanSpace_succ_apply_zero` and
  `TauCeti.HomologicalOrientation.coe_euclideanSpace_zero_apply_zero` identify the local
  orientation at `0` with the standard generator, relabelled, and with the class of the point `0`;
* `TauCeti.uliftComplZeroHomologyMap_up_stdULiftLocalHomologyIso_inv`
  and `TauCeti.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom`
  carry the standard generator and the class of the point `0` across universes.

## Main results

* `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`: the disk
  generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)` is the local orientation of
  `TauCeti.HomologicalOrientation.euclideanSpace m` at `0`, carried across universes, for every
  `m`.
* `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero` and
  `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`: the disk
  generator is the class of the point `0` in dimension `0`, and the generator of
  `TauCeti.stdULiftLocalHomologyIso` at `1` in dimension `n + 1`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local homology
  and the homology of spheres and disks) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

open HomologicalOrientation


/-- **The disk generator of `H₀(ℝ⁰, ℝ⁰ ∖ {0})`.** The image of the fundamental class of the disk
pair `(D⁰, S⁻¹)` in `H₀(ℝ⁰, ℝ⁰ ∖ {0}; ULift.{u} ℤ)` is the class of the point `0`. -/
theorem singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero :
    TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} 0)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) 0 (diskFundamentalClass.{u} 0) =
      (singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ))
          (0 : TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
          ).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) 0) (ULift.up 1) := by
  rw [diskFundamentalClass_def, singularHomologyDiskBoundaryPairIso_zero_inv,
    ← ConcreteCategory.comp_apply]
  -- The homology of `TopPair.ofSubset` and of the target of `diskBoundaryPairToComplZero` agree
  -- only up to unfolding, so the point-class lemma is applied with `exact` rather than rewritten
  -- with.
  exact ConcreteCategory.congr_hom (TopPair.singularHomology₀Section_singularHomologyMap _ _ _ _ _
    (PiLp.ext fun j ↦ j.down.elim0)) _

/-- **The disk generator of `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})`.** The image of the fundamental class of the
disk pair `(Dⁿ⁺¹, Sⁿ)` in `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ULift.{u} ℤ)`, for
`ℝⁿ⁺¹ = EuclideanSpace ℝ (ULift.{u} (Fin (n + 1)))`, is the generator of Tau Ceti's standard local
orientation `stdULiftLocalHomologyIso` at `1`. -/
theorem singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ (n : ℕ) :
    TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} (n + 1))
        (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1) (diskFundamentalClass.{u} (n + 1)) =
      (stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv (ULift.up 1) := by
  rw [diskFundamentalClass_def, ← ConcreteCategory.comp_apply,
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero]

/-- In dimension `0`, the local orientation at `0` of `euclideanSpace 0`, carried to universe `u`
by `LinearIsometry.uliftComplZeroHomologyMap`, is the class of the point `0`. -/
private theorem uliftComplZeroHomologyMap_euclideanSpace_zero :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin 0 ≃ ULift.{u} (Fin 0))).toLinearIsometry.uliftComplZeroHomologyMap 0
        (ULift.up.{u} (euclideanSpace 0 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin 0))) 0)) =
      (singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ))
          (0 : TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
          ).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) 0) (ULift.up 1) := by
  rw [LinearIsometry.uliftComplZeroHomologyMap_def]
  have hx : ULift.up.{u} (euclideanSpace 0 0 : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin 0))) 0) =
      (ModuleCat.uliftFunctor.{u} ℤ).map (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (0 : TopCat.of (EuclideanSpace ℝ (Fin 0))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 0))))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 0) (ULift.up (ULift.up 1)) :=
    -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
    congrArg ULift.up coe_euclideanSpace_zero_apply_zero
  -- The steps below are stated for any change of coefficients `c`: the one of the statement is
  -- typed through an ascription, which `rw` does not see through.
  have key : ∀ {Z : ModuleCat.{u} ℤ} (c : (ModuleCat.uliftFunctor.{u} ℤ).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶ Z),
      (ModuleCat.uliftFunctor.{u} ℤ).map (singularHomology₀Section
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (0 : TopCat.of (EuclideanSpace ℝ (Fin 0))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 0))))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 0) ≫
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 0)))))
          |>.uliftSingularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) 0).hom ≫
        TopPair.singularHomologyMap (LinearIsometry.uliftComplZeroPairHom
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin 0 ≃ ULift.{u} (Fin 0))).toLinearIsometry) _ 0 ≫
        TopPair.singularHomologyCoefficientMap c (TopPair.ofSubset
          ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))) 0 =
      c ≫ singularHomology₀Section Z (0 : TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
          ).singularHomologyπ Z 0 := by
    intro Z c
    rw [map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc]
    rw [← localHomologyPointClass_def, ← localHomologyPointClass_def]
    exact localHomologyPointClass_coefficient_naturality c _ _
  rw [hx]
  refine (ConcreteCategory.congr_hom (key _) _).trans ?_
  have hc : ∀ (c : (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶
      ModuleCat.of ℤ (ULift.{u} ℤ)), c (ULift.up (ULift.up 1)) = ULift.up 1 →
      (c ≫ singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ))
        (0 : TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
          ).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) 0) (ULift.up (ULift.up 1)) =
      (singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ))
        (0 : TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin 0)))))
          ).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) 0) (ULift.up 1) := by
    intro c h
    exact (ConcreteCategory.comp_apply c _ _).trans (congrArg _ h)
  -- The change of coefficients sends `ULift.up (ULift.up 1)` to `ULift.up 1` by definition: it is
  -- built from `ULift.moduleEquiv`, which only wraps and unwraps.
  exact hc _ rfl

/-- In dimension `n + 1`, the local orientation at `0` of `euclideanSpace (n + 1)`, carried to
universe `u` by `LinearIsometry.uliftComplZeroHomologyMap`, is the generator of Tau Ceti's
standard local orientation `stdULiftLocalHomologyIso` at `1`. -/
private theorem uliftComplZeroHomologyMap_euclideanSpace_succ (n : ℕ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))
        ).toLinearIsometry.uliftComplZeroHomologyMap (n + 1)
        (ULift.up.{u} (euclideanSpace (n + 1) 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (n + 1))) =
      (stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv (ULift.up 1) := by
  have hx : ULift.up.{u} (euclideanSpace (n + 1) 0 : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1)) =
      (ModuleCat.uliftFunctor.{u} ℤ).map (TopPair.singularHomologyMap
        (ContinuousLinearEquiv.complZeroPairIso (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv).hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1))
        (ULift.up ((stdULiftLocalHomologyIso.{0} (ModuleCat.of ℤ (ULift.{0} ℤ)) n).inv 1)) :=
    -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition.
    congrArg ULift.up (coe_euclideanSpace_succ_apply_zero n)
  refine Eq.trans ?_ (uliftComplZeroHomologyMap_up_stdULiftLocalHomologyIso_inv.{0, u} n)
  rw [LinearIsometry.uliftComplZeroHomologyMap_def, LinearIsometry.uliftComplZeroHomologyMap_def]
  have h2 : TopPair.uliftFunctor.{0, u}.map (ContinuousLinearEquiv.complZeroPairIso
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv).hom ≫
      LinearIsometry.uliftComplZeroPairHom (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry =
      LinearIsometry.uliftComplZeroPairHom (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.trans Equiv.ulift.symm :
          ULift.{0} (Fin (n + 1)) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry :=
    LinearIsometry.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom _ _ _
      fun x ↦ PiLp.ext fun i ↦ by simp
  have h3 : TopPair.singularHomologyMap (TopPair.uliftFunctor.{0, u}.map
      (ContinuousLinearEquiv.complZeroPairIso (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv).hom)
      ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ))) (n + 1) ≫
      TopPair.singularHomologyMap (LinearIsometry.uliftComplZeroPairHom
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry)
        ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ))) (n + 1) =
      TopPair.singularHomologyMap (LinearIsometry.uliftComplZeroPairHom
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.trans Equiv.ulift.symm :
          ULift.{0} (Fin (n + 1)) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry)
        ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ))) (n + 1) := by
    rw [← h2, TopPair.singularHomologyMap_comp]
  -- As in the case `m = 0`, the steps are stated for any change of coefficients `c`.
  have key : ∀ {Z : ModuleCat.{u} ℤ} (c : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of
      (EuclideanSpace ℝ (ULift.{u} (Fin (n + 1))))))).singularHomology
        ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ))) (n + 1) ⟶ Z),
      (ModuleCat.uliftFunctor.{u} ℤ).map (TopPair.singularHomologyMap
        (ContinuousLinearEquiv.complZeroPairIso (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv).hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)) ≫
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))))
          |>.uliftSingularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom ≫
        TopPair.singularHomologyMap (LinearIsometry.uliftComplZeroPairHom
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry) _
          (n + 1) ≫ c =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of
        (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))))))
          |>.uliftSingularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom ≫
        TopPair.singularHomologyMap (LinearIsometry.uliftComplZeroPairHom
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.trans Equiv.ulift.symm :
            ULift.{0} (Fin (n + 1)) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry) _
            (n + 1) ≫ c := by
    intro Z c
    rw [TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom_assoc, ← h3,
      Category.assoc]
  rw [hx]
  exact ConcreteCategory.congr_hom (key _) _

/-- **The disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0})` is the standard local orientation at `0`.** For
every `m` and every universe `u`, the image of the fundamental class of the disk pair
`(Dᵐ, Sᵐ⁻¹)` in `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)`, for `ℝᵐ = EuclideanSpace ℝ (ULift.{u} (Fin m))`,
is the local orientation at `0` of the standard homological orientation
`HomologicalOrientation.euclideanSpace m` of `EuclideanSpace ℝ (Fin m)`, carried to universe `u`
by the map `LinearIsometry.uliftComplZeroHomologyMap` of the linear isometry that relabels the
coordinates by `Equiv.ulift.symm`. The sign is `+1`. -/
theorem singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass (m : ℕ) :
    TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
          ).toLinearIsometry.uliftComplZeroHomologyMap m
        (ULift.up.{u} (euclideanSpace m 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
  cases m with
  | zero =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero,
      uliftComplZeroHomologyMap_euclideanSpace_zero]
  | succ n =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ,
      uliftComplZeroHomologyMap_euclideanSpace_succ]

end TauCeti

end
