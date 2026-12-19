/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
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
  (`TauCeti.isIso_diskBoundaryFundamentalClass_compl_singleton`). This adapts Tau Ceti's proof of
  `TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator` to the coefficients
  `ULift ℤ` of `TauCeti.diskFundamentalClass`.
* For `m = 0` the sphere is the two poles and the class is `[-e₀] - [e₀]`
  (`TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`); its local image at either pole is
  the class of that pole up to sign, as in Tau Ceti's computation of the local images of
  `TauCeti.coordinateSphereZeroClass`.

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

/-- **Local images of a difference of two points.** In a space `M` where the point `x` is open and
closed, and `x` is one of two distinct points `y` and `z`, the image of `[y] - [z]` in the local
homology `H₀(M, M ∖ {x}; ℤ)` generates it: it is the class of `x`, up to sign. -/
theorem span_singularHomologyToLocalHomology_sub_singularHomology₀Section {M : Type u}
    [TopologicalSpace M] {x y z : M} (hx : IsClopen ({x} : Set M)) (hyz : y ≠ z)
    (hxyz : x = y ∨ x = z) :
    ℤ ∙ singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) x 0
      ((singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ)) (X := TopCat.of M) y -
        singularHomology₀Section (ModuleCat.of ℤ (ULift.{u} ℤ)) (X := TopCat.of M) z).hom
          (ULift.up 1)) = ⊤ := by
  have : IsIso (localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ)) {x} x) :=
    isIso_localHomologyPointClass_of_isClopen _ hx
  have hP : ℤ ∙ ConcreteCategory.hom
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ)) {x} x) (ULift.up 1) = ⊤ :=
    (isLocalOrientation_iff_span_eq_top _ _ _).1 (isLocalOrientation_inv_one (asIso _).symm)
  rw [ModuleCat.hom_sub, LinearMap.sub_apply]
  -- `map_sub` does not see the argument as an element of the domain, as the two presentations of
  -- the homology of `M` agree only up to unfolding, so it is applied explicitly.
  refine (congrArg (ℤ ∙ · = ⊤) ((singularHomologyToLocalHomology _ x 0).map_sub _ _)).mpr ?_
  rw [singularHomologyToLocalHomology_singularHomology₀Section,
    singularHomologyToLocalHomology_singularHomology₀Section]
  rcases hxyz with rfl | rfl
  · rw [localHomologyPointClass_eq_zero_of_notMem _ (y := z) hyz.symm]
    simpa using hP
  · rw [localHomologyPointClass_eq_zero_of_notMem _ (y := y) hyz]
    simpa [← Set.neg_singleton, Submodule.span_neg] using hP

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
    exact span_singularHomologyToLocalHomology_sub_singularHomology₀Section
      (@isClopen_discrete _ _ TopCat.discreteTopology_diskBoundary_one _)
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

open EuclideanSpace in
/-- **The orientation of the boundary sphere of a disc from the disc pair**: the homological
orientation of `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, as a manifold modelled on
`EuclideanSpace ℝ (Fin m)`, whose local orientation at each point is the local image of
`TauCeti.diskBoundarySphereClass m`, the boundary of the disc generator
`TauCeti.diskFundamentalClass (m + 1)`. -/
def diskBoundarySphereOrientation (m : ℕ) :
    HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (EuclideanSpace ℝ (Fin m)) m :=
  HomologicalOrientation.ofIsFundamentalClass (isFundamentalClass_diskBoundarySphereClass m)

open EuclideanSpace in
/-- The local orientation of `TauCeti.diskBoundarySphereOrientation m` at `x` is the image of
`TauCeti.diskBoundarySphereClass m` in the local homology of the sphere at `x`. -/
@[simp]
theorem coe_diskBoundarySphereOrientation_apply (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (diskBoundarySphereOrientation m x).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x m
        (diskBoundarySphereClass m) :=
  HomologicalOrientation.coe_ofIsFundamentalClass_apply _ x

open EuclideanSpace in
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
