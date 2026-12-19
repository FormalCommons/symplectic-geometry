/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.Algebra.Ring.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.DiskMapCoefficients

/-!
# A fixed generator of the homology of the disc pair

Tau Ceti's `TauCeti.singularHomologyDiskBoundaryPairIso` identifies `Hₘ(Dᵐ, ∂Dᵐ; R)` with `R`.
This file names the integral class that it sends to `1`, `TauCeti.diskFundamentalClass`, with
the coefficients `ULift.{u} ℤ` in the universe `u` of the disc, and records its image
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass`).

This generator is not the class oriented by the coordinates of `ℝᵐ`. Tau Ceti's coordinate disc
class `TauCeti.coordinateDiskClass k m` is defined for a ring `k` taken as coefficients over itself,
and `TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one` shows that the preimage of `1` is
`(-1) ^ (m (m + 1) / 2)` times it. The coefficients `ULift.{u} ℤ` of this file are a module over
`ℤ`, not over themselves, so the coordinate class is carried over along the change of rings
`ℤ →+* ULift.{u} ℤ`: `TauCeti.uliftIntCoordinateDiskClass m` is the class that the change of
coefficients `SSetPair.restrictScalarsHomologyMap`, an isomorphism here, sends to
`TauCeti.coordinateDiskClass (ULift.{u} ℤ) m`. Since the identification of the disc pair commutes
with the change of rings
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality`), the coordinate of
that class is `(-1) ^ (m (m + 1) / 2)` as in Tau Ceti
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_uliftIntCoordinateDiskClass`), and so
`TauCeti.diskFundamentalClass m` is `(-1) ^ (m (m + 1) / 2)` times it
(`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`). The two classes agree for
`m ≡ 0, 3 (mod 4)` and are opposite for `m ≡ 1, 2 (mod 4)`.

The last two proofs follow those of Tau Ceti's
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coordinateDiskClass` and
`TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one`.

## Main declarations

* `TauCeti.diskFundamentalClass`: the generator of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` that
  `TauCeti.singularHomologyDiskBoundaryPairIso` sends to `1`, with
  `TauCeti.diskFundamentalClass_def` and
  `TauCeti.singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass`.
* `TauCeti.uliftIntCoordinateDiskClass`: the coordinate disc class with the coefficients
  `ULift.{u} ℤ` over `ℤ`, with `TauCeti.restrictScalarsHomologyMap_uliftIntCoordinateDiskClass`.
* `TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`: the comparison of the two
  classes.
* `TauCeti.singularHomologyDiskBoundaryPairIso_hom_add` and its neighbours: the linearity of
  `TauCeti.singularHomologyDiskBoundaryPairIso`, as `simp↓` lemmas, so that `simp` also evaluates
  it on sums and multiples of the two classes in every dimension; with
  `TauCeti.singularHomologyDiskBoundaryPairIso_hom_hom_add` and its neighbours, also where the
  identification is applied as its underlying linear map.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (Example 2.23) and
  Section 2.2 (homology with coefficients).
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti

section Linear

variable {S : Type v} [Ring S] (R : ModuleCat.{u} S) (m : ℕ)
  (x y : (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} S) R m)

/-! ### Linearity of the identification, for `simp` before it unfolds

In dimension `m + 1`, `simp` visits subterms first and rewrites
`(singularHomologyDiskBoundaryPairIso R (m + 1)).hom` with Tau Ceti's `@[simp]` lemma
`TauCeti.singularHomologyDiskBoundaryPairIso_succ_hom` before it reaches a sum or a multiple that
the map is applied to; the evaluations on the classes of the disc below then never match. These
forms of `map_add`, `map_neg`, `map_sub`, `map_nsmul`, `map_zsmul` and `map_smul` are
tagged `simp↓`, so that `simp` splits the argument while the map is still the named
identification. They are not tagged `simp`: in post-order, `map_add` and the others already prove
them. The ring of coefficients has its own universe, since the classes of the disc below live over
`ℤ : Type` in every universe of the disc. -/

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends a sum to the sum of the images. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_add :
    (singularHomologyDiskBoundaryPairIso R m).hom (x + y) =
      (singularHomologyDiskBoundaryPairIso R m).hom x +
        (singularHomologyDiskBoundaryPairIso R m).hom y :=
  map_add _ x y

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends a negative to the negative of the
image. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_neg :
    (singularHomologyDiskBoundaryPairIso R m).hom (-x) =
      -(singularHomologyDiskBoundaryPairIso R m).hom x :=
  map_neg _ x

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends a difference to the difference of the
images. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_sub :
    (singularHomologyDiskBoundaryPairIso R m).hom (x - y) =
      (singularHomologyDiskBoundaryPairIso R m).hom x -
        (singularHomologyDiskBoundaryPairIso R m).hom y :=
  map_sub _ x y

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with multiplication by a natural
number. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_nsmul (k : ℕ) :
    (singularHomologyDiskBoundaryPairIso R m).hom (k • x) =
      k • (singularHomologyDiskBoundaryPairIso R m).hom x :=
  map_nsmul _ k x

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with multiplication by an integer. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_zsmul (k : ℤ) :
    (singularHomologyDiskBoundaryPairIso R m).hom (k • x) =
      k • (singularHomologyDiskBoundaryPairIso R m).hom x :=
  map_zsmul _ k x

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with multiplication by a scalar. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_smul (k : S) :
    (singularHomologyDiskBoundaryPairIso R m).hom (k • x) =
      k • (singularHomologyDiskBoundaryPairIso R m).hom x :=
  map_smul _ k x

end Linear

section LinearMap

variable {S : Type v} [Ring S] (M : Type u) [AddCommGroup M] [Module S M] (m : ℕ)
  (x y : (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} S) (ModuleCat.of S M) m)

/-! ### Linearity of the identification as a linear map, for `simp` before it unfolds

Goals may also apply the identification as its underlying linear map, `(…).hom.hom`, into the
coefficient module `M`, as the evaluations on the classes of the disc below are stated. The lemmas
above do not match such a goal: in the index of `simp`, the codomain `M` differs from the carrier
of `ModuleCat.of S M` that a statement for a general `R : ModuleCat S` would have there. So these
forms are stated for the coefficients `ModuleCat.of S M`, with the map into `M`, and tagged
`simp↓` for the same reason as those above. -/

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` sends a sum to the sum
of the images. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_add :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (x + y) =
      DFunLike.coe (F := _ →ₗ[S] M)
          (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x +
        DFunLike.coe (F := _ →ₗ[S] M)
          (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom y :=
  map_add _ x y

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` sends a negative to the
negative of the image. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_neg :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (-x) =
      -DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x :=
  map_neg _ x

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` sends a difference to
the difference of the images. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_sub :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (x - y) =
      DFunLike.coe (F := _ →ₗ[S] M)
          (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x -
        DFunLike.coe (F := _ →ₗ[S] M)
          (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom y :=
  map_sub _ x y

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with
multiplication by a natural number. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_nsmul (k : ℕ) :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (k • x) =
      k • DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x :=
  map_nsmul _ k x

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with
multiplication by an integer. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_zsmul (k : ℤ) :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (k • x) =
      k • DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x :=
  map_zsmul _ k x

/-- The linear map underlying `TauCeti.singularHomologyDiskBoundaryPairIso` commutes with
multiplication by a scalar. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_hom_smul (k : S) :
    DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom (k • x) =
      k • DFunLike.coe (F := _ →ₗ[S] M)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of S M) m).hom.hom x :=
  map_smul _ k x

end LinearMap

/-- The **fixed generator of the homology of the disc pair** `(Dᵐ, ∂Dᵐ)` with integer coefficients:
the class that Tau Ceti's identification `TauCeti.singularHomologyDiskBoundaryPairIso` of
`Hₘ(Dᵐ, ∂Dᵐ; ℤ)` with `ℤ` sends to `1`. For `m = 0` it is the class of the point; for `m = k + 1`
its image under the connecting map is Tau Ceti's standard generator of the reduced homology of the
sphere `Sᵏ` (`TauCeti.reducedSingularHomologyTopCatSphereIso`).

It is not the coordinate orientation of the disc: it is `(-1) ^ (m (m + 1) / 2)` times the
coordinate disc class (`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`), which
is the opposite class for `m ≡ 1, 2 (mod 4)`. -/
def diskFundamentalClass (m : ℕ) :
    (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).inv (ULift.up 1)

theorem diskFundamentalClass_def (m : ℕ) :
    diskFundamentalClass.{u} m =
      (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).inv (ULift.up 1) :=
  (rfl)

-- The map is applied as a linear map into `ULift.{u} ℤ`, not into the carrier of
-- `ModuleCat.of ℤ (ULift.{u} ℤ)`. Stated with that carrier, the lemma's key in the `simp` index
-- keeps it as a projection of `ModuleCat.of`, while goals have `ULift.{u} ℤ` there, and `simp`
-- never tries the lemma.
/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends the fixed generator to `1`. -/
@[simp, simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass (m : ℕ) :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
      (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom.hom
      (diskFundamentalClass.{u} m) = ULift.up 1 := by
  simp only [diskFundamentalClass_def, Iso.inv_hom_id_apply]

-- In dimension `m + 1`, `simp` visits the subterms first, so it rewrites the inner
-- `(singularHomologyDiskBoundaryPairIso _ (m + 1)).hom` with Tau Ceti's `@[simp]` lemma
-- `TauCeti.singularHomologyDiskBoundaryPairIso_succ_hom`, and for a numeral it goes on to unfold
-- the identification of the sphere; the lemma above then no longer matches. A `simp↓` lemma is
-- tried on a term before its subterms. A goal written with `.hom x` still has the map applied as a
-- morphism of `ModuleCat`, into the carrier of `ModuleCat.of ℤ (ULift.{u} ℤ)`, when `simp` first
-- meets it, so this form is stated that way; the lemma above is also tagged `simp↓` for goals
-- written with the linear map into `ULift.{u} ℤ`.
/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends the fixed generator to `1`, with the map
applied as a morphism of modules. -/
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_apply_diskFundamentalClass (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom
      (diskFundamentalClass.{u} m) = ULift.up 1 := by
  simp only [diskFundamentalClass_def, Iso.inv_hom_id_apply]

/-- The **coordinate disc class** `[Dᵐ, ∂Dᵐ]` with the coefficients `ULift.{u} ℤ` taken as a
`ℤ`-module: the class that the change of coefficients along `ℤ →+* ULift.{u} ℤ`, an isomorphism,
sends to Tau Ceti's coordinate disc class `TauCeti.coordinateDiskClass (ULift.{u} ℤ) m` over the
ring `ULift.{u} ℤ`. -/
def uliftIntCoordinateDiskClass (m : ℕ) :
    (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  inv (SSetPair.restrictScalarsHomologyMap
    ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm : ℤ →+* ULift.{u} ℤ)
    (ModuleCat.restrictScalarsUliftIso.{u} (R := ℤ) (ULift.{u} ℤ)).inv
    (TopPair.toSSetPair.obj (diskBoundaryPair.{u} m)) m)
    (coordinateDiskClass (ULift.{u} ℤ) m)

theorem uliftIntCoordinateDiskClass_def (m : ℕ) :
    uliftIntCoordinateDiskClass.{u} m =
      inv (SSetPair.restrictScalarsHomologyMap
        ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm : ℤ →+* ULift.{u} ℤ)
        (ModuleCat.restrictScalarsUliftIso.{u} (R := ℤ) (ULift.{u} ℤ)).inv
        (TopPair.toSSetPair.obj (diskBoundaryPair.{u} m)) m)
        (coordinateDiskClass (ULift.{u} ℤ) m) :=
  (rfl)

/-- The change of coefficients along `ℤ →+* ULift.{u} ℤ` sends
`TauCeti.uliftIntCoordinateDiskClass m` to the coordinate disc class over the ring `ULift.{u} ℤ`. -/
@[simp]
theorem restrictScalarsHomologyMap_uliftIntCoordinateDiskClass (m : ℕ) :
    SSetPair.restrictScalarsHomologyMap
        ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm : ℤ →+* ULift.{u} ℤ)
        (ModuleCat.restrictScalarsUliftIso.{u} (R := ℤ) (ULift.{u} ℤ)).inv
        (TopPair.toSSetPair.obj (diskBoundaryPair.{u} m)) m (uliftIntCoordinateDiskClass m) =
      coordinateDiskClass (ULift.{u} ℤ) m := by
  rw [uliftIntCoordinateDiskClass_def]
  -- The target of the change of coefficients is the restriction of scalars of the relative
  -- homology of the disc pair, whose carrier is that homology only up to unfolding.
  exact IsIso.inv_hom_id_apply _ _

/-- **The coordinate of the coordinate disc class with the coefficients `ULift.{u} ℤ`**: under
`TauCeti.singularHomologyDiskBoundaryPairIso`, `TauCeti.uliftIntCoordinateDiskClass m` is
`(-1) ^ (m (m + 1) / 2)`, as over a ring
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coordinateDiskClass`). -/
-- Stated with a map into `ULift.{u} ℤ` so that `simp` uses it, as
-- `TauCeti.singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass` is.
@[simp, simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_uliftIntCoordinateDiskClass (m : ℕ) :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
      (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom.hom
      (uliftIntCoordinateDiskClass.{u} m) = ULift.up ((-1) ^ (m * (m + 1) / 2)) := by
  rw [← ModuleCat.restrictScalarsUliftIso_inv_apply.{u} (R := ℤ) (ULift.{u} ℤ)
      ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom _),
    ← ModuleCat.comp_apply, ← singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality,
    ModuleCat.comp_apply, restrictScalarsHomologyMap_uliftIntCoordinateDiskClass]
  -- The coordinate disc class lies in the relative homology over `ULift.{u} ℤ`, which is the
  -- carrier of its restriction of scalars only up to unfolding, so the two steps are composed as
  -- terms.
  refine (ModuleCat.restrictScalars.map_apply _ _ _).trans
    ((singularHomologyDiskBoundaryPairIso_hom_coordinateDiskClass _ m).trans ?_)
  simp

/-- Under `TauCeti.singularHomologyDiskBoundaryPairIso`, applied as a morphism of modules,
`TauCeti.uliftIntCoordinateDiskClass m` is `(-1) ^ (m (m + 1) / 2)`. -/
-- A `simp↓` form for the dimensions `m + 1` and numerals, as
-- `TauCeti.singularHomologyDiskBoundaryPairIso_hom_apply_diskFundamentalClass` is.
@[simp↓]
theorem singularHomologyDiskBoundaryPairIso_hom_apply_uliftIntCoordinateDiskClass (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom
      (uliftIntCoordinateDiskClass.{u} m) = ULift.up ((-1) ^ (m * (m + 1) / 2)) := by
  simp

/-- **The fixed generator against the coordinate orientation**: `TauCeti.diskFundamentalClass m`
is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc class with the coefficients `ULift.{u} ℤ`.
This is Tau Ceti's `TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one` for these
coefficients, which are a `ℤ`-module rather than a ring over itself. -/
theorem diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass (m : ℕ) :
    diskFundamentalClass.{u} m =
      (-1 : ℤ) ^ (m * (m + 1) / 2) • uliftIntCoordinateDiskClass.{u} m := by
  apply (ModuleCat.mono_iff_injective
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom).1 inferInstance
  rw [singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass, map_zsmul,
    singularHomologyDiskBoundaryPairIso_hom_uliftIntCoordinateDiskClass]
  ext
  simp [← mul_pow]

/-! ### Examples

`simp` evaluates the identification on sums and integer multiples of the two classes, in every
dimension, whether it is applied as a morphism of modules or as its linear map. Where the right
side is a lift `ULift.up b`, `ULift.eq_up_iff` and its neighbours carry the equality down to `ℤ`,
where `simp` finishes. One case ends in an identity of `ℤ` that `simp` does not normalize: the sum
of `uliftIntCoordinateDiskClass (n + 1)` with itself, set against `ULift.up (2 * s)` with `s` the
sign, comes down to `s + s = 2 * s`, which `simp [two_mul]` closes. -/

section Examples

variable (n : ℕ) (k : ℤ) (j : ℕ)

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom
      (k • diskFundamentalClass.{u} n + uliftIntCoordinateDiskClass.{u} n) =
        ULift.up (k + (-1) ^ (n * (n + 1) / 2)) := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom
      (diskFundamentalClass.{u} (n + 1) + diskFundamentalClass.{u} (n + 1)) = ULift.up 2 := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom
      (k • diskFundamentalClass.{u} (n + 1)) = ULift.up k := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom
      (diskFundamentalClass.{u} 3 + diskFundamentalClass.{u} 3) = ULift.up 2 := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom
      (k • diskFundamentalClass.{u} 3) = ULift.up k := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom
      (k • uliftIntCoordinateDiskClass.{u} (n + 1)) =
        ULift.up (k * (-1) ^ ((n + 1) * (n + 1 + 1) / 2)) := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom
      (uliftIntCoordinateDiskClass.{u} (n + 1) + uliftIntCoordinateDiskClass.{u} (n + 1)) =
        ULift.up (2 * (-1) ^ ((n + 1) * (n + 1 + 1) / 2)) := by
  simp [two_mul]

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom
      (uliftIntCoordinateDiskClass.{u} 3 + uliftIntCoordinateDiskClass.{u} 3) = ULift.up 2 := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom
      (k • uliftIntCoordinateDiskClass.{u} 3) = ULift.up k := by
  simp

example :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom
        (k • diskFundamentalClass.{u} (n + 1) + uliftIntCoordinateDiskClass.{u} (n + 1)) =
      k • ULift.up 1 + ULift.up ((-1) ^ ((n + 1) * (n + 1 + 1) / 2)) := by
  simp

example :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom.hom
        (diskFundamentalClass.{u} (n + 1) + uliftIntCoordinateDiskClass.{u} (n + 1)) =
      ULift.up 1 + ULift.up ((-1) ^ ((n + 1) * (n + 1 + 1) / 2)) := by
  simp

example :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)).hom.hom
        (k • diskFundamentalClass.{u} (n + 1) - j • uliftIntCoordinateDiskClass.{u} (n + 1)) =
      k • ULift.up 1 - j • ULift.up ((-1) ^ ((n + 1) * (n + 1 + 1) / 2)) := by
  simp

example :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom.hom
        (diskFundamentalClass.{u} 3 + -uliftIntCoordinateDiskClass.{u} 3) =
      ULift.up 1 + -ULift.up ((-1) ^ (3 * (3 + 1) / 2)) := by
  simp

example :
    DFunLike.coe (F := _ →ₗ[ℤ] ULift.{u} ℤ)
        (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) 3).hom.hom
        (k • uliftIntCoordinateDiskClass.{u} 3 + j • diskFundamentalClass.{u} 3) =
      k • ULift.up ((-1) ^ (3 * (3 + 1) / 2)) + j • ULift.up 1 := by
  simp

end Examples

end TauCeti

end
