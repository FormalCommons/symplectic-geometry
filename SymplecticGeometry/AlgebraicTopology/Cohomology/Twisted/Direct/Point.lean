/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant
import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.HomotopyInvariance
import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible

/-!
# Twisted cohomology of the empty space and of a point

This file computes Tau Ceti's singular cohomology with values in a local system,
`TauCeti.LocalCoefficientSystem.cohomology`, on the two smallest spaces, and draws the
consequence for null-homotopic maps.

* `TauCeti.LocalCoefficientSystem.isZero_cohomology_of_isEmpty`: on the empty space the
  cohomology vanishes in every degree, since there are no singular simplices, so every cochain
  module is zero. This extends Tau Ceti's
  `TauCeti.LocalCoefficientSystem.isZero_cohomology_zero_of_isEmpty` to all degrees.
* `TauCeti.LocalCoefficientSystem.isZero_cohomology_of_unique`: on a one-point space the
  cohomology vanishes in every positive degree. A local system on a point is constant
  (Tau Ceti's `TauCeti.LocalCoefficientSystem.isoConstantOfHomotopy`), cohomology with values in
  a constant system is ordinary singular cohomology
  (`TauCeti.LocalCoefficientSystem.cohomologyConstantIso`), and that of a point vanishes in
  positive degree (`TauCeti.isZero_singularCohomology_point`).
* `TauCeti.LocalCoefficientSystem.cohomologyPullback_eq_zero_of_nullhomotopic`: a null-homotopic
  map induces zero on cohomology in positive degree. By homotopy invariance
  (`TopCat.Homotopy.cohomologyPullback_eq_comp`) the map factors through the cohomology of a
  point. The proof follows Tau Ceti's `TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic`,
  the same statement for ordinary singular cohomology.

The last two results take a commutative ring and one universe for the ring, the space and the
fibres, as Tau Ceti's comparison `cohomologyConstantIso` with ordinary singular cohomology does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 3.H (cohomology with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace TauCeti.LocalCoefficientSystem

section Empty

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R X)

/-- On the empty space every module of singular cochains with values in a local system is
zero: there are no singular simplices. -/
lemma isZero_cochainComplex_X_of_isEmpty [IsEmpty X] (n : ℕ) :
    IsZero ((cochainComplex L).X n) :=
  @ModuleCat.isZero_of_subsingleton _ _ _
    ⟨fun _ _ ↦ cochainComplex_ext L fun σ ↦ isEmptyElim (initialVertex σ).as⟩

/-- The singular cohomology of the empty space with values in a local system vanishes in every
degree. -/
lemma isZero_cohomology_of_isEmpty [IsEmpty X] (n : ℕ) : IsZero (cohomology L n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_cochainComplex_X_of_isEmpty L n)

end Empty

section Point

variable {R : Type u} [CommRing R]

/-- The singular cohomology of a one-point space with values in a local system vanishes in every
positive degree. -/
theorem isZero_cohomology_of_unique {X : TopCat.{u}} [Unique X]
    (L : LocalCoefficientSystem.{u, u, u} R X) {n : ℕ} (hn : n ≠ 0) :
    IsZero (cohomology L n) := by
  have H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X default) :=
    (ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun x ↦ Unique.eq_default x)
  exact (isZero_singularCohomology_point (ModuleCat.of R R) R _ X hn).of_iso
    (asIso (cohomologyCoefficientMap (isoConstantOfHomotopy H L).hom n) ≪≫
      cohomologyConstantIso X _ n)

/-- A null-homotopic map induces zero on singular cohomology with values in a local system, in
every positive degree. -/
theorem cohomologyPullback_eq_zero_of_nullhomotopic {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : f.hom.Nullhomotopic) (L : LocalCoefficientSystem.{u, u, u} R Y) {n : ℕ}
    (hn : n ≠ 0) : cohomologyPullback f L n = 0 := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let a : X ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let b : TopCat.of PUnit.{u + 1} ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  -- The underlying continuous map of `a ≫ b` is `ContinuousMap.const X y` by definition, so `H`
  -- is a homotopy from `f` to `a ≫ b`.
  have H' : TopCat.Homotopy f (a ≫ b) := H
  have hb : cohomologyPullback b L n = 0 :=
    (isZero_cohomology_of_unique ((pullback b.hom).obj L) hn).eq_of_tgt _ _
  have hab : cohomologyPullback (a ≫ b) L n = 0 := by
    rw [← cancel_mono (cohomologyCoefficientMap ((pullbackCompIso a.hom b.hom).hom.app L) n),
      cohomologyPullback_comp, hb, zero_comp, zero_comp]
  rw [H'.cohomologyPullback_eq_comp, hab, zero_comp]

end Point

end TauCeti.LocalCoefficientSystem

end
