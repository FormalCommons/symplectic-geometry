/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# A fixed generator of the homology of the disc pair

Tau Ceti's `TauCeti.singularHomologyDiskBoundaryPairIso` identifies `Hₘ(Dᵐ, ∂Dᵐ; R)` with `R`.
This file names the integral class that it sends to `1`, `TauCeti.diskFundamentalClass`, with
the coefficients `ULift.{u} ℤ` in the universe `u` of the disc, and records its image
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass`).

This generator is not the class oriented by the coordinates of `ℝᵐ`. With the coefficients `ℤ`,
Tau Ceti's `TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one` shows that the preimage of
`1` is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc class `TauCeti.coordinateDiskClass`, so
the two agree for `m ≡ 0, 3 (mod 4)` and are opposite for `m ≡ 1, 2 (mod 4)`. This file does not
transfer that comparison to the coefficients `ULift.{u} ℤ`.

## Main declarations

* `TauCeti.diskFundamentalClass`: the generator of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` that
  `TauCeti.singularHomologyDiskBoundaryPairIso` sends to `1`, with
  `TauCeti.diskFundamentalClass_def` and
  `TauCeti.singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass`.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-- The **fixed generator of the homology of the disc pair** `(Dᵐ, ∂Dᵐ)` with integer coefficients:
the class that Tau Ceti's identification `TauCeti.singularHomologyDiskBoundaryPairIso` of
`Hₘ(Dᵐ, ∂Dᵐ; ℤ)` with `ℤ` sends to `1`. For `m = 0` it is the class of the point; for `m = k + 1`
its image under the connecting map is Tau Ceti's standard generator of the reduced homology of the
sphere `Sᵏ` (`TauCeti.reducedSingularHomologyTopCatSphereIso`).

It is not the coordinate orientation of the disc: with the coefficients `ℤ`, the preimage of `1`
is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc class `TauCeti.coordinateDiskClass`
(`TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one`), which is the opposite class for
`m ≡ 1, 2 (mod 4)`. -/
def diskFundamentalClass (m : ℕ) :
    (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).inv (ULift.up 1)

theorem diskFundamentalClass_def (m : ℕ) :
    diskFundamentalClass.{u} m =
      (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).inv (ULift.up 1) :=
  (rfl)

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends the fixed generator to `1`. -/
@[simp]
theorem singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom
      (diskFundamentalClass.{u} m) = ULift.up 1 := by
  rw [diskFundamentalClass_def, Iso.inv_hom_id_apply]

end TauCeti

end
