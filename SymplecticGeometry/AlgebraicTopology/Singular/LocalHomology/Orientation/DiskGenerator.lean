/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.StandardGenerator
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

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
`TopPair.uliftSingularHomologyMap` of the map of pairs of the linear isometry
`EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (ULift.{u} (Fin m))` that relabels the coordinates:
the comparison of relative singular homology across universes `TopPair.uliftSingularHomologyIso`,
followed by the map of pairs and by the change of coefficients from `ULift.{u} (ULift.{0} ℤ)` to
`ULift.{u} ℤ`.

The proof puts together three comparisons, each with sign `+1`:

* in dimension `n + 1`, the disk generator is Tau Ceti's standard generator
  `TauCeti.stdULiftLocalHomologyIso`
  (`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`, from Tau
  Ceti's
  `singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero`);
  in dimension `0`, it is the class `TauCeti.localHomologyPointClass` of the point `0`
  (`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero`);
* `TauCeti.HomologicalOrientation.coe_euclideanSpace_succ_apply_zero` and
  `TauCeti.HomologicalOrientation.coe_euclideanSpace_zero_apply_zero` identify the local
  orientation at `0` with the standard generator, relabelled, and with the class of the point `0`;
* `TauCeti.uliftSingularHomologyMap_up_stdULiftLocalHomologyIso_inv`
  and `LinearIsometry.uliftSingularHomologyMap_up_localHomologyPointClass_apply` carry the
  standard generator and the class of the point `0` across universes; in dimension `n + 1`,
  `TopPair.map_singularHomologyMap_comp_uliftSingularHomologyMap` and
  `LinearIsometry.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom` absorb the
  relabelling of the coordinates into the isometry.

## Main results

* `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`: the disk
  generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)` is the local orientation of
  `TauCeti.HomologicalOrientation.euclideanSpace m` at `0`, carried across universes, for every
  `m`.
* `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero` and
  `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`: the disk
  generator is the class of the point `0` in dimension `0`, and the generator of
  `TauCeti.stdULiftLocalHomologyIso` at `1` in dimension `n + 1`.
* `TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplZero`: in dimension `n + 1`, the
  inclusion `(Dⁿ⁺¹, Sⁿ) ⟶ (ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` induces an isomorphism on `Hₙ₊₁`, for coefficients
  in any abelian category.
* `TauCeti.zsmul_singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_injective`:
  the disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)` has infinite order, for every `m`.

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
pair `(D⁰, S⁻¹)` in `H₀(ℝ⁰, ℝ⁰ ∖ {0}; ULift.{u} ℤ)` is the class `localHomologyPointClass` of
the point `0`. -/
theorem singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero :
    TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} 0)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) 0 (diskFundamentalClass.{u} 0) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ))
        ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) 0 (ULift.up 1) := by
  rw [localHomologyPointClass_def, diskFundamentalClass_def,
    singularHomologyDiskBoundaryPairIso_zero_inv, ← ConcreteCategory.comp_apply]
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

/-- In positive dimension, the inclusion of the disk pair `(Dⁿ⁺¹, Sⁿ)` into
`(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0})` induces an isomorphism on `Hₙ₊₁`, with coefficients in any abelian
category. -/
instance isIso_singularHomologyMap_diskBoundaryPairToComplZero {C : Type*} [Category C]
    [Limits.HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} (n + 1)) R (n + 1)) := by
  rw [← Iso.hom_inv_id_assoc (singularHomologyDiskBoundaryPairIso R (n + 1))
      (TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} (n + 1)) R (n + 1)),
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero]
  infer_instance

/-- In dimension `0`, the local orientation at `0` of `euclideanSpace 0`, carried to universe `u`
by `TopPair.uliftSingularHomologyMap`, is the class of the point `0`. -/
private theorem uliftSingularHomologyMap_euclideanSpace_zero :
    TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin 0 ≃ ULift.{u} (Fin 0))).toLinearIsometry.uliftComplZeroPairHom 0
        (ULift.up.{u} (euclideanSpace 0 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin 0))) 0)) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ))
        ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) 0 (ULift.up 1) := by
  rw [coe_euclideanSpace_zero_apply_zero]
  exact LinearIsometry.uliftSingularHomologyMap_up_localHomologyPointClass_apply _

/-- In dimension `n + 1`, the local orientation at `0` of `euclideanSpace (n + 1)`, carried to
universe `u` by `TopPair.uliftSingularHomologyMap`, is the generator of Tau Ceti's
standard local orientation `stdULiftLocalHomologyIso` at `1`. -/
private theorem uliftSingularHomologyMap_euclideanSpace_succ (n : ℕ) :
    TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))
        ).toLinearIsometry.uliftComplZeroPairHom (n + 1)
        (ULift.up.{u} (euclideanSpace (n + 1) 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (n + 1))) =
      (stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv (ULift.up 1) := by
  rw [coe_euclideanSpace_succ_apply_zero n]
  have h := TopPair.map_singularHomologyMap_comp_uliftSingularHomologyMap (k := ℤ)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))
      ).toContinuousLinearEquiv.complZeroPairIso.hom
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.ulift.symm : Fin (n + 1) ≃ ULift.{u} (Fin (n + 1)))
      ).toLinearIsometry.uliftComplZeroPairHom (n + 1)
  rw [LinearIsometry.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom _ _
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.trans Equiv.ulift.symm :
      ULift.{0} (Fin (n + 1)) ≃ ULift.{u} (Fin (n + 1)))).toLinearIsometry
    (fun x ↦ PiLp.ext fun i ↦ by simp)] at h
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, by definition, so
  -- the steps are composed as terms.
  exact (ConcreteCategory.congr_hom h _).trans
    (uliftSingularHomologyMap_up_stdULiftLocalHomologyIso_inv.{0, u} n)
/-- **The disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0})` is the standard local orientation at `0`.** For
every `m` and every universe `u`, the image of the fundamental class of the disk pair
`(Dᵐ, Sᵐ⁻¹)` in `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)`, for `ℝᵐ = EuclideanSpace ℝ (ULift.{u} (Fin m))`,
is the local orientation at `0` of the standard homological orientation
`HomologicalOrientation.euclideanSpace m` of `EuclideanSpace ℝ (Fin m)`, carried to universe `u`
by the map `TopPair.uliftSingularHomologyMap` of the map of pairs of the linear isometry that
relabels the coordinates by `Equiv.ulift.symm`. The sign is `+1`. -/
theorem singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass (m : ℕ) :
    TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) =
      TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
          ).toLinearIsometry.uliftComplZeroPairHom m
        (ULift.up.{u} (euclideanSpace m 0 : localHomology (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
  cases m with
  | zero =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero,
      uliftSingularHomologyMap_euclideanSpace_zero]
  | succ n =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ,
      uliftSingularHomologyMap_euclideanSpace_succ]

/-- **The disk generator of `Hₘ(ℝᵐ, ℝᵐ ∖ {0})` has infinite order.** For every `m`, an integer
multiple of the image of the fundamental class of the disk pair `(Dᵐ, Sᵐ⁻¹)` in
`Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)` determines the integer. -/
theorem zsmul_singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_injective
    (m : ℕ) :
    Function.Injective fun k : ℤ ↦ k • TopPair.singularHomologyMap
      (diskBoundaryPairToComplZero.{u} m) (ModuleCat.of ℤ (ULift.{u} ℤ)) m
      (diskFundamentalClass.{u} m) := by
  intro k l h
  replace h : k • TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) =
    l • TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) := h
  cases m with
  | zero =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero,
      ← map_zsmul, ← map_zsmul] at h
    have hclopen : IsClopen ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) := by
      rw [show ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) = Set.univ from
        Set.eq_univ_of_forall fun x ↦ PiLp.ext fun j ↦ j.down.elim0]
      exact isClopen_univ
    have := isIso_localHomologyPointClass_of_isClopen (ModuleCat.of ℤ (ULift.{u} ℤ)) hclopen
    have h' := congrArg ULift.down
      ((ModuleCat.mono_iff_injective (localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ))
        ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) 0)).1 inferInstance h)
    simpa using h'
  | succ n =>
    rw [singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ,
      ← map_zsmul, ← map_zsmul] at h
    have h' := congrArg ULift.down
      ((ModuleCat.mono_iff_injective (stdULiftLocalHomologyIso.{u}
        (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv).1 inferInstance h)
    simpa using h'

end TauCeti

end
