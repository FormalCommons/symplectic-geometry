/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.PointClass
import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere

/-!
# The orientation of the boundary sphere of a disc from the disc pair

Let `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` be the boundary sphere of the closed unit
disc `Dᵐ⁺¹`, with its manifold structure modelled on `EuclideanSpace ℝ (Fin m)`. The connecting
map `Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ) ⟶ Hₘ(∂Dᵐ⁺¹; ℤ)` of Tau Ceti's disc pair `TauCeti.diskBoundaryPair`
sends the fixed generator `TauCeti.diskFundamentalClass (m + 1)` to a class of the boundary, which
is a copy `ULift S` of `S`. This file shows that this class is a fundamental class, for every `m`,
and orients `S` by it.

* For `m ≥ 1` the class is the image of Tau Ceti's standard generator of the reduced homology of
  the sphere (`TauCeti.singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ`), and its
  image in the local homology at a point `x` is Tau Ceti's sphere class
  `TauCeti.diskBoundaryFundamentalClass` for `S ∖ {x}`, an isomorphism
  (`TauCeti.isIso_diskBoundaryFundamentalClass_compl_singleton`). This adapts Tau Ceti's proofs of
  `TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator` and of its local step
  `TauCeti.singularHomologyToLocalHomology_singularHomologyTopCatSphereGenerator` to the
  coefficients `ULift ℤ` of `TauCeti.diskFundamentalClass`.
* For `m = 0` the sphere is the two poles and the class is `[-e₀] - [e₀]`
  (`TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`); its local image at either pole is
  the class of that pole up to sign
  (`TauCeti.span_singularHomologyToLocalHomology_sub_singularHomology₀Section_eq_top`).

The orientation is then Tau Ceti's `TauCeti.HomologicalOrientation.ofIsFundamentalClass`, whose
fundamental class is the class itself
(`TauCeti.HomologicalOrientation.fundamentalClass_ofIsFundamentalClass`). Since
`TauCeti.diskFundamentalClass` is not in general the class oriented by the coordinates of the disc,
neither is this orientation compared here with the outward-normal orientation of `S`.

## Main declarations

* `TauCeti.isFundamentalClass_singularHomologyδ_diskFundamentalClass`: the boundary of the disc
  generator is a fundamental class of `∂Dᵐ⁺¹`.
* `TauCeti.diskBoundarySphereClass`: that class carried to `S`, with
  `TauCeti.isFundamentalClass_diskBoundarySphereClass`.
* `TauCeti.diskBoundarySphereOrientation`: the homological orientation of `S` that it gives, with
  `TauCeti.fundamentalClass_diskBoundarySphereOrientation`: its fundamental class is
  `TauCeti.diskBoundarySphereClass`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory Metric AlgebraicTopology

universe u

namespace TauCeti

/-- **The boundary of the disc generator is a fundamental class.** The connecting map
`Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ) ⟶ Hₘ(∂Dᵐ⁺¹; ℤ)` of the disc pair sends the fixed generator
`TauCeti.diskFundamentalClass (m + 1)` to a fundamental class of the sphere `∂Dᵐ⁺¹`, for every `m`,
including `m = 0`, where the sphere is two points. -/
theorem isFundamentalClass_singularHomologyδ_diskFundamentalClass (m : ℕ) :
    IsFundamentalClass (M := TopCat.diskBoundary.{u} (m + 1))
      (N := ModuleCat.of ℤ (ULift.{u} ℤ)) (n := m)
      (((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
        (m + 1) m).hom (diskFundamentalClass.{u} (m + 1))) := by
  -- The boundary of the generator is the standard generator of the reduced homology of the
  -- sphere, read in its unreduced homology.
  have hδ := congrArg (fun φ ↦ φ.hom (ULift.up (1 : ℤ)))
    (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m)
  rw [diskFundamentalClass_def]
  refine (isFundamentalClass_iff _).2 fun x ↦
    (congrArg (ℤ ∙ singularHomologyToLocalHomology _ x m · = ⊤) hδ).mpr ?_
  cases m with
  | zero =>
    have h0 := congrArg (fun φ ↦ φ.hom (ULift.up (1 : ℤ)))
      (reducedSingularHomologyTopCatSphereIso_zero_inv_ι.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)))
    -- `h0` is stated over `TopCat.sphere 0`, which unfolds to the boundary of the `1`-disc.
    erw [h0]
    exact span_singularHomologyToLocalHomology_sub_singularHomology₀Section_eq_top
      sphereMinus_ne_spherePlus (eq_sphereMinus_or_eq_spherePlus x)
  | succ k =>
    have hx : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) x (k + 1)
        (((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (k + 1)).inv ≫
          (reducedSingularHomologyι (ModuleCat.of ℤ (ULift.{u} ℤ)) (k + 1)).app
            (TopCat.diskBoundary.{u} (k + 1 + 1))).hom (ULift.up 1)) =
        (diskBoundaryFundamentalClass (ModuleCat.of ℤ (ULift.{u} ℤ))
          ({x}ᶜ : Set (TopCat.diskBoundary.{u} (k + 1 + 1)))).hom (ULift.up 1) := by
      refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ x _).trans ?_
      rw [diskBoundaryFundamentalClass_def]
      -- Both sides are the same composite, with the homology of the sphere presented as the
      -- homology of its singular simplicial set on the left.
      rfl
    have h := isIso_diskBoundaryFundamentalClass_compl_singleton
      (ModuleCat.of ℤ (ULift.{u} ℤ)) k x
    -- As in `TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator`, the goal carries
    -- the topology of the lifted metric sphere, so it is transported along `hx` by `congrArg`.
    refine (congrArg (ℤ ∙ · = ⊤) hx).mpr ?_
    exact (isLocalOrientation_iff_span_eq_top _ _ _).1
      (isLocalOrientation_inv_one (@asIso _ _ _ _ _ h).symm)

/-- **The fundamental class of the boundary sphere of a disc**, from the disc pair: the image of
the fixed generator `TauCeti.diskFundamentalClass (m + 1)` of `Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ)` under the
connecting map to `Hₘ(∂Dᵐ⁺¹; ℤ)`, carried to the sphere `S` of `EuclideanSpace ℝ (Fin (m + 1))`
along the homeomorphism `ULift S ≃ₜ S` (`∂Dᵐ⁺¹` is `ULift S`). -/
def diskBoundarySphereClass (m : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m : ModuleCat.{0} ℤ) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom (Homeomorph.ulift.{0, 0}
      (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)).hom
    (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (m + 1) m).hom (diskFundamentalClass.{0} (m + 1)))

theorem diskBoundarySphereClass_def (m : ℕ) :
    diskBoundarySphereClass m =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (Homeomorph.ulift.{0, 0}
          (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)).hom
        (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (m + 1) m).hom (diskFundamentalClass.{0} (m + 1))) :=
  (rfl)

/-- The class `TauCeti.diskBoundarySphereClass m` is a fundamental class of the sphere
`S ⊆ EuclideanSpace ℝ (Fin (m + 1))`, for every `m`. -/
theorem isFundamentalClass_diskBoundarySphereClass (m : ℕ) :
    IsFundamentalClass (diskBoundarySphereClass m) := by
  rw [diskBoundarySphereClass_def]
  exact (isFundamentalClass_singularHomologyδ_diskFundamentalClass m).map_homeomorph
    Homeomorph.ulift

/-- **The orientation of the boundary sphere of a disc from the disc pair**: the homological
orientation of `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, as a manifold modelled on
`EuclideanSpace ℝ (Fin m)`, whose local orientation at each point is the local image of
`TauCeti.diskBoundarySphereClass m`, the boundary of the disc generator
`TauCeti.diskFundamentalClass (m + 1)`. -/
def diskBoundarySphereOrientation (m : ℕ) :
    HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (EuclideanSpace ℝ (Fin m)) m :=
  HomologicalOrientation.ofIsFundamentalClass (isFundamentalClass_diskBoundarySphereClass m)

/-- The local orientation of `TauCeti.diskBoundarySphereOrientation m` at `x` is the image of
`TauCeti.diskBoundarySphereClass m` in the local homology of the sphere at `x`. -/
@[simp]
theorem coe_diskBoundarySphereOrientation_apply (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (diskBoundarySphereOrientation m x).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x m
        (diskBoundarySphereClass m) :=
  HomologicalOrientation.coe_ofIsFundamentalClass_apply _ x

/-- **The fundamental class of the disc-pair orientation of the sphere** is the boundary of the
disc generator: the fundamental class of `TauCeti.diskBoundarySphereOrientation m` is the image of
`TauCeti.diskFundamentalClass (m + 1)` under the connecting map of the disc pair, carried to the
sphere, that is `TauCeti.diskBoundarySphereClass m`. -/
theorem fundamentalClass_diskBoundarySphereOrientation (m : ℕ) :
    (diskBoundarySphereOrientation m).fundamentalClass finrank_euclideanSpace_fin =
      diskBoundarySphereClass m :=
  HomologicalOrientation.fundamentalClass_ofIsFundamentalClass _ _

end TauCeti

end
