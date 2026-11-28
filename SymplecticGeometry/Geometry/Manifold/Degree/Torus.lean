/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Instances.Torus
import all TauCeti.Geometry.Manifold.Instances.Torus
import SymplecticGeometry.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# The torus and maps to it

This file makes the torus `Circle × Circle` a closed connected oriented surface,
`SymplecticGeometry.ClosedConnectedOrientedSurface.torus`. Its charts are Tau Ceti's
`TauCeti.torusChartedSpace`, the products of the charts of the two circles followed by the
identification of `ℝ¹ × ℝ¹` with `EuclideanSpace ℝ (Fin 2)`; they make it a smooth surface by
`TauCeti.isManifold_prodEuclideanChartedSpace`. It is oriented by the area form
`SymplecticGeometry.torusAreaForm`, the wedge `pr₁^* dθ ∧ pr₂^* dθ` of the pull-backs of Tau Ceti's
angular form `TauCeti.circleAngularForm` of the circle along the two projections, through
`TauCeti.Manifold.Orientation.ofTopForm`.

The area form vanishes nowhere (`SymplecticGeometry.torusAreaForm_ne_zero`): the identity of
`Circle × Circle`, from these charts to Mathlib's product charts, is a diffeomorphism (Tau Ceti's
`TauCeti.prodEuclideanDiffeomorph`), so its differential is onto. A tangent vector `u` that it
sends to `(a, 0)` and a vector `w` that it sends to `(0, b)` give
`(pr₁^* dθ ∧ pr₂^* dθ)(u, w) = dθ(a) dθ(b)`, which is not zero when `dθ(a)` and `dθ(b)` are not.

The two projections `torus → Circle` are smooth, and so is the pair `x ↦ (f x, g x)` of smooth
maps `f g : M → Circle`, as a map into the torus
(`SymplecticGeometry.ClosedConnectedOrientedSurface.contMDiff_prodMk_torus`).

## Other models of the torus

The library's `SymplecticGeometry.EuclideanTorus` (`Instances/Surface/Genus.lean`) is the torus
`Fin 2 → AddCircle 1`, re-modelled on the Euclidean plane, the summand of the closed surfaces of
higher genus; Tau Ceti's `TauCeti.torusOrientation` orients `Fin 2 → AddCircle 1` with its product
model. Neither is used here: the torus of this file is the target of maps `x ↦ (u x, v x)` built
from circle-valued maps `u v : S → Circle`, whose periods Tau Ceti describes by
`TauCeti.circlePeriodHom`, and it carries the angular form of `Circle` on each factor. It is
diffeomorphic to `EuclideanTorus` through `AddCircle.toCircle` on each factor, but nothing here
needs that.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercise 6.2.9, which works out a flat bundle over this torus.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

attribute [local instance] torusChartedSpace

/-- Tau Ceti's charts `TauCeti.torusChartedSpace` are `TauCeti.prodEuclideanChartedSpace` for two
circles, so they make `Circle × Circle` a `C^r` surface. This is a local instance, since these
charts are; it is not private, because the public statements below need it. -/
local instance instIsManifoldTorusChartedSpace (r : WithTop ℕ∞) :
    IsManifold (𝓡 2) r (Circle × Circle) :=
  isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) r

/-- The identity of `Circle × Circle`, from the charts `TauCeti.torusChartedSpace` to Mathlib's
product charts, as a diffeomorphism. -/
private abbrev torusProdDiffeomorph :
    (Circle × Circle) ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
  prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) ∞

/-- The **area form** `pr₁^* dθ ∧ pr₂^* dθ` of the torus `Circle × Circle`, charted by
`TauCeti.torusChartedSpace`: the wedge of the pull-backs of the angular form
`TauCeti.circleAngularForm` of the circle along the two projections. -/
def torusAreaForm : RoughForm (𝓡 2) (Circle × Circle) ℝ 2 :=
  (mpullback (𝓡 2) (𝓡 1) Prod.fst circleAngularForm).wedge
    (mpullback (𝓡 2) (𝓡 1) Prod.snd circleAngularForm)

/-- The area form of the torus is `pr₁^* dθ ∧ pr₂^* dθ`. -/
theorem torusAreaForm_def :
    torusAreaForm =
      (mpullback (𝓡 2) (𝓡 1) Prod.fst circleAngularForm).wedge
        (mpullback (𝓡 2) (𝓡 1) Prod.snd circleAngularForm) :=
  (rfl)

/- `TauCeti.contMDiff_fst_prodEuclideanChartedSpace` and its sibling for two circles, with the
model `EuclideanSpace ℝ (Fin (1 + 1))` of their statements written as `𝓡 2`. -/
private theorem contMDiff_fst_torusChartedSpace {n : WithTop ℕ∞} :
    ContMDiff (𝓡 2) (𝓡 1) n (Prod.fst : Circle × Circle → Circle) :=
  contMDiff_fst_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)

private theorem contMDiff_snd_torusChartedSpace {n : WithTop ℕ∞} :
    ContMDiff (𝓡 2) (𝓡 1) n (Prod.snd : Circle × Circle → Circle) :=
  contMDiff_snd_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)

/-- The area form of the torus is smooth. -/
theorem isSmoothForm_torusAreaForm : IsSmoothForm (𝓡 2) ∞ torusAreaForm :=
  (isSmoothForm_circleAngularForm.mpullback contMDiff_fst_torusChartedSpace).wedge
    (isSmoothForm_circleAngularForm.mpullback contMDiff_snd_torusChartedSpace)

/-- The area form of the torus vanishes nowhere. -/
theorem torusAreaForm_ne_zero (x : Circle × Circle) : torusAreaForm x ≠ 0 := by
  have hθ (z : Circle) : ∃ a : TangentSpace (𝓡 1) z, circleAngularForm z ![a] ≠ 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (circleAngularForm_ne_zero z)
    refine ⟨v 0, ?_⟩
    convert hv
    ext i
    fin_cases i
    rfl
  obtain ⟨a, ha⟩ := hθ x.1
  obtain ⟨b, hb⟩ := hθ x.2
  set D := mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusProdDiffeomorph x
  have hsurj : Function.Surjective D := by
    have h := (torusProdDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rwa [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
  obtain ⟨u, hu⟩ := hsurj (a, 0)
  obtain ⟨w, hw⟩ := hsurj (0, b)
  have hfst := mfderiv_fst_prodEuclideanChartedSpace_apply
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)
    (r := ∞) (by simp) x
  have hsnd := mfderiv_snd_prodEuclideanChartedSpace_apply
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)
    (r := ∞) (by simp) x
  intro h
  have h2 := congrArg (fun φ ↦ φ ![u, w]) h
  simp only [torusAreaForm_def, RoughForm.wedge_apply_one_one, mpullback_apply,
    hfst, hsnd] at h2
  have e1 : (fun i ↦ (D (![u] i)).1) = ![a] := by
    ext i; fin_cases i; simp [hu]
  have e2 : (fun i ↦ (D (![w] i)).2) = ![b] := by
    ext i; fin_cases i; simp [hw]
  have e3 : circleAngularForm x.1 (fun i ↦ (D (![w] i)).1) = 0 :=
    (circleAngularForm x.1).map_coord_zero 0 (by
      -- the zeros of `TangentSpace (𝓡 1) x.1` and `EuclideanSpace ℝ (Fin 1)` agree by unfolding
      simp [hw]; rfl)
  rw [e1, e2, e3, zero_mul, sub_zero] at h2
  exact mul_ne_zero ha hb h2

/-- The **torus** `Circle × Circle` as a closed connected oriented surface: charted by
`TauCeti.torusChartedSpace`, and oriented by its area form `pr₁^* dθ ∧ pr₂^* dθ`. -/
@[expose]
def ClosedConnectedOrientedSurface.torus : ClosedConnectedOrientedSurface where
  carrier := Circle × Circle
  o := Manifold.Orientation.ofTopForm finrank_euclideanSpace_fin torusAreaForm
    (isSmoothForm_torusAreaForm.of_le zero_le) torusAreaForm_ne_zero

namespace ClosedConnectedOrientedSurface

/-- The orientation of the torus is the one on which its area form `pr₁^* dθ ∧ pr₂^* dθ` is
positive. -/
@[simp]
theorem torus_o :
    torus.o = Manifold.Orientation.ofTopForm finrank_euclideanSpace_fin torusAreaForm
      (isSmoothForm_torusAreaForm.of_le zero_le) torusAreaForm_ne_zero :=
  (rfl)

/-- The first projection of the torus onto the circle is `C^n`. -/
theorem contMDiff_fst_torus {n : WithTop ℕ∞} : ContMDiff (M := torus) (𝓡 2) (𝓡 1) n Prod.fst :=
  contMDiff_fst_torusChartedSpace

/-- The second projection of the torus onto the circle is `C^n`. -/
theorem contMDiff_snd_torus {n : WithTop ℕ∞} : ContMDiff (M := torus) (𝓡 2) (𝓡 1) n Prod.snd :=
  contMDiff_snd_torusChartedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- A pair of `C^n` maps `f g : M → Circle` is a `C^n` map `x ↦ (f x, g x)` into the torus. -/
theorem contMDiff_prodMk_torus {f g : M → Circle} (hf : ContMDiff I (𝓡 1) n f)
    (hg : ContMDiff I (𝓡 1) n g) :
    ContMDiff (M' := torus) I (𝓡 2) n (fun x ↦ (f x, g x)) :=
  contMDiff_prodMk_prodEuclideanChartedSpace
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) hf hg

end ClosedConnectedOrientedSurface

end SymplecticGeometry
