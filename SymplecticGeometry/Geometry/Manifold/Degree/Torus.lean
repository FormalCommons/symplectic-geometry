/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Instances.Torus
import all TauCeti.Geometry.Manifold.Instances.Torus
import SymplecticGeometry.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.TensorUnit
import SymplecticGeometry.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import TauCeti.Geometry.Manifold.DeRham.AddCircle
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Instances.EuclideanProd

/-!
# The torus and maps to it

This file has three parts. The first reads the class pulled back from the integral angular class of
the circle as the period homomorphism of a circle-valued map; the second makes `Circle × Circle` a
closed connected oriented surface; the third maps every closed connected oriented surface of
positive genus onto that torus with degree `±1`.

## The integral angular class of the circle

The integral angular class `θ ∈ H¹(S¹; ℤ)` of the unit circle `Circle` (`Circle.angularClass`) is
Tau Ceti's angular class `AddCircle.angularClass 1` of `ℝ / ℤ`, carried to `Circle` along the
diffeomorphism `[t] ↦ exp (2π i t)`. For a smooth map `u : M → Circle`, the pulled-back class
`u^* θ ∈ H¹(M; ℤ)` evaluates each class of `H₁(M; ℤ)` to the period of `u` on it, the integer
`(2πi)⁻¹ ∫_c dlog u` of `TauCeti.circlePeriodHom`
(`ContMDiffMap.singularKronecker_singularCohomologyMap_angularClass`). With Tau Ceti's
`TauCeti.circlePeriodHom_surjective`, every integral class of degree one on a path-connected
σ-compact manifold is `u^* θ` for a smooth `u : M → Circle`
(`ContMDiffMap.exists_singularCohomologyMap_angularClass_eq`).

The proof reads both sides as periods of forms. The pull-back of the angular form `dθ` of
`Circle` along `u` is the real logarithmic derivative of `u`
(`ContMDiffMap.mpullback_circleAngularForm`), whose periods are `2π` times those of `u`
(`ContMDiffMap.homologyPeriodHom_circleLogDeriv`); the time form `dt` of `ℝ / ℤ` corresponds to
`dθ / 2π` (`AddCircle.mpullback_homeomorphCircle_symm_timeForm`), and its periods are the values
of the angular class (`AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul`).
The pairing is natural (`TopCat.singularKronecker_naturality`), and the periods of forms are
natural for pull-backs (`TauCeti.homologyPeriodHom_singularHomologyMap`). The argument follows
Tau Ceti's `TauCeti.SmoothMappingTorus.singularCohomologyMap_proj_angularClass`, which identifies
a pulled-back angular class with the integral class of a form in the same way.

The homology `((singularChains ℤ).obj (.of M)).homology 1` on which `TauCeti.circlePeriodHom` is
defined is the singular homology `H₁(M; 𝟙_ (ModuleCat ℤ))` that the Kronecker pairing uses
(`TauCeti.singularHomologyFunctor_obj_tensorUnit_obj`), and the maps induced by continuous maps
agree (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map`); so classes
of the one are paired directly with classes of the other.

### Main definitions and results

* `Circle.angularClass`: the integral angular class `θ ∈ H¹(S¹; ℤ)`.
* `ContMDiffMap.mpullback_circleAngularForm`: `u^* dθ` is the real logarithmic derivative of `u`.
* `ContMDiffMap.singularKronecker_singularCohomologyMap_angularClass`: `⟨u^* θ, c⟩` is the period
  of `u` on `c`.
* `ContMDiffMap.exists_singularCohomologyMap_angularClass_eq`: every class of `H¹(M; ℤ)` is `u^* θ`
  for a smooth `u : M → Circle`.

## The torus as a closed connected oriented surface

The second part makes the torus `Circle × Circle` a closed connected oriented surface,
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

### Other models of the torus

The library's `SymplecticGeometry.EuclideanTorus` (`Instances/Surface/Genus.lean`) is the torus
`Fin 2 → AddCircle 1`, re-modelled on the Euclidean plane, the summand of the closed surfaces of
higher genus; Tau Ceti's `TauCeti.torusOrientation` orients `Fin 2 → AddCircle 1` with its product
model. Neither is used here: the torus of this file is the target of maps `x ↦ (u x, v x)` built
from circle-valued maps `u v : S → Circle`, whose periods Tau Ceti describes by
`TauCeti.circlePeriodHom`, and it carries the angular form of `Circle` on each factor. It is
diffeomorphic to `EuclideanTorus` through `AddCircle.toCircle` on each factor, but nothing here
needs that.

## A map of degree ±1 onto the torus

For a closed connected oriented surface `S` of positive genus there is a smooth map
`f : S → torus` with `|deg f| = 1`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.exists_contMDiff_torus_natAbs_degree_eq_one`).
Integral Poincaré duality gives `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1`
(`TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`). By the first
part, `α = u^* θ` and `β = v^* θ` for smooth `u v : S → Circle`; put `f x = (u x, v x)`. Then
`α = f^* (pr₁^* θ)` and `β = f^* (pr₂^* θ)`, and Tau Ceti's
`singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`, in the namespace
`TauCeti.HomologicalOrientation`, applied over `ℤ`, gives
`1 = deg f • ⟨pr₁^* θ ⌣ pr₂^* θ, [T²]_ℤ⟩`, so `deg f` is a unit of `ℤ`. The degree there is the
homological one, which is the mapping degree of the smooth map `f` by
`TauCeti.Manifold.Orientation.degree_toHomologicalOrientation_eq_degree`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercise 6.2.9, which works out a flat bundle over this torus.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Manifold ContDiff Real

-- Integral singular cohomology is stated with the linear structure of `ModuleCat ℤ` as a category
-- of modules over a commutative ring; instance search would otherwise find the `ℤ`-linear
-- structure `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

namespace Circle

/-- **The integral angular class of the unit circle**, `θ ∈ H¹(S¹; ℤ)`: the angular class
`AddCircle.angularClass 1` of `ℝ / ℤ`, pulled back to `Circle` along the inverse of the
diffeomorphism `[t] ↦ exp (2π i t)`. It is the integral class of `dθ / 2π`. -/
def angularClass : (TopCat.of Circle).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  TopCat.singularCohomologyMap
    (TopCat.ofHom ⟨(AddCircle.diffeomorphCircle 1 ∞).symm,
      (AddCircle.diffeomorphCircle 1 ∞).symm.continuous⟩) 1 (AddCircle.angularClass 1)

theorem angularClass_def :
    angularClass = TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨(AddCircle.diffeomorphCircle 1 ∞).symm,
        (AddCircle.diffeomorphCircle 1 ∞).symm.continuous⟩) 1 (AddCircle.angularClass 1) :=
  (rfl)

end Circle

namespace ContMDiffMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- **The pulled-back angular form is the real logarithmic derivative.** For a smooth map
`u : M → Circle`, the pull-back `u^* dθ` of the angular form of the circle is
`circleLogDeriv u = Im (dlog u)`. -/
theorem mpullback_circleAngularForm [IsManifold I 2 M] (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    mpullback I (𝓡 1) u circleAngularForm = (u.circleLogDeriv : RoughForm I M ℝ 1) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_circleAngularForm_apply_eq_im_mlogDeriv
    ((u.contMDiff x).mdifferentiableAt (by simp)), u.circleLogDeriv_apply]

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **The pulled-back angular class is the period homomorphism.** For a smooth map
`u : M → Circle`, the class `u^* θ ∈ H¹(M; ℤ)` pulled back from the integral angular class of the
circle evaluates each class `c ∈ H₁(M; ℤ)` to the period `(2πi)⁻¹ ∫_c dlog u` of `u` on `c`. -/
theorem singularKronecker_singularCohomologyMap_angularClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    (TopCat.of M).singularKronecker ℤ 1
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
          Circle.angularClass) c =
      Multiplicative.toAdd (circlePeriodHom I M u) c := by
  set e := (AddCircle.diffeomorphCircle 1 ∞).symm with he_def
  have he : MDifferentiable (𝓡 1) 𝓘(ℝ) e := e.contMDiff.mdifferentiable (by simp)
  have hw : ContMDiff I 𝓘(ℝ) 2 (e ∘ u) := (e.contMDiff.comp u.contMDiff).of_le (by simp)
  have hθ : IsSmoothForm 𝓘(ℝ) 1 (AddCircle.timeForm 1).val :=
    (AddCircle.timeForm 1).isSmoothForm.of_le (by simp)
  have hdθ := (SmoothForm.isClosed_def _).1 (AddCircle.isClosed_timeForm 1)
  have hc : (⟨e ∘ u, hw.continuous⟩ : C(M, AddCircle (1 : ℝ))) =
      (⟨e, e.continuous⟩ : C(Circle, AddCircle (1 : ℝ))).comp ⟨u, u.contMDiff.continuous⟩ := rfl
  have hform : mpullback I 𝓘(ℝ) (e ∘ u) (AddCircle.timeForm 1).val =
      ((1 : ℝ) / (2 * π)) • (u.circleLogDeriv : RoughForm I M ℝ 1) := by
    rw [mpullback_comp (u.contMDiff.mdifferentiable (by simp)) he, he_def,
      AddCircle.coe_diffeomorphCircle_symm, AddCircle.mpullback_homeomorphCircle_symm_timeForm,
      mpullback_smul, mpullback_circleAngularForm]
  have h := AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul
    (ContinuousMap.singularHomologyMap ℤ 1 ⟨e ∘ u, hw.continuous⟩ c)
  rw [mul_one, homologyPeriodHom_singularHomologyMap hw hθ hdθ, hform, homologyPeriodHom_smul,
    AddMonoidHom.smul_apply, homologyPeriodHom_circleLogDeriv, hc,
    ContinuousMap.singularHomologyMap_comp] at h
  refine Int.cast_injective (α := ℝ) ?_
  rw [Circle.angularClass_def, TopCat.singularKronecker_naturality,
    TopCat.singularKronecker_naturality]
  simp only [ModuleCat.hom_comp]
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map] at h
  refine h.symm.trans ?_
  rw [smul_eq_mul]
  field_simp

/-- **Every integral class of degree one is a pulled-back angular class.** On a path-connected
σ-compact manifold `M`, every class `a ∈ H¹(M; ℤ)` is the pull-back `u^* θ` of the integral
angular class of the circle along a smooth map `u : M → Circle`. -/
theorem exists_singularCohomologyMap_angularClass_eq [SigmaCompactSpace M] [PathConnectedSpace M]
    (a : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯,
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
        Circle.angularClass = a := by
  -- The pairing with `a`, read on the homology `((singularChains ℤ).obj (.of M)).homology 1` of
  -- `circlePeriodHom`, which is `H₁(M; 𝟙_ (ModuleCat ℤ))`
  -- (`TauCeti.singularHomologyFunctor_obj_tensorUnit_obj`).
  let g : ((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ :=
    ((TopCat.of M).singularKronecker ℤ 1 a).hom.toAddMonoidHom
  obtain ⟨u, hu⟩ := circlePeriodHom_surjective (I := I) (M := M) (Multiplicative.ofAdd g)
  refine ⟨u, TopCat.singularCohomology_one_ext _ fun c ↦ ?_⟩
  refine (singularKronecker_singularCohomologyMap_angularClass u c).trans ?_
  rw [hu, toAdd_ofAdd]
  exact congrFun (LinearMap.toAddMonoidHom_coe _) c

end ContMDiffMap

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

/-- **A map of degree ±1 onto the torus.** A closed connected oriented surface `S` of positive
genus has a smooth map `f : S → torus` of mapping degree `±1`, for the orientation of `S` and the
orientation of the torus by its area form. -/
theorem exists_contMDiff_torus_natAbs_degree_eq_one (S : ClosedConnectedOrientedSurface)
    (hg : 0 < surfaceGenus S) :
    ∃ f : S → torus, ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧ (degree S.o torus.o f).natAbs = 1 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- Classes `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1`, read as `u^* θ` and `v^* θ`.
  obtain ⟨α, β, hαβ⟩ := S.o.exists_singularCupPairing_intFundamentalClass_eq_one hn hg
  obtain ⟨u, rfl⟩ := ContMDiffMap.exists_singularCohomologyMap_angularClass_eq (I := 𝓡 2) α
  obtain ⟨v, rfl⟩ := ContMDiffMap.exists_singularCohomologyMap_angularClass_eq (I := 𝓡 2) β
  have hf := contMDiff_prodMk_torus (n := ∞) u.contMDiff v.contMDiff
  refine ⟨_, hf, ?_⟩
  let F : C(S, torus) := ⟨_, hf.continuous⟩
  -- `F^* (pr₁^* θ) = u^* θ` and `F^* (pr₂^* θ) = v^* θ`.
  have hcomp (g : C(torus, Circle)) (w : C(S, Circle)) (hw : ∀ x, g (u x, v x) = w x) :
      TopCat.singularCohomologyMap (TopCat.ofHom F) 1
          (TopCat.singularCohomologyMap (TopCat.ofHom g) 1 Circle.angularClass) =
        TopCat.singularCohomologyMap (TopCat.ofHom w) 1 Circle.angularClass := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      show g.comp F = w from ContinuousMap.ext hw]
  -- Stated here rather than rewritten in Tau Ceti's lemma, whose ring structure on `ℤ` is
  -- `CommRing.toRing`, which `rw` does not match with `Int.instRing`.
  have key : (TopCat.of S).singularCupPairing ℤ rfl
        ((S.o.toHomologicalOrientation hn).intFundamentalClass hn)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
          Circle.angularClass)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨v, v.contMDiff.continuous⟩) 1
          Circle.angularClass) =
      degree S.o torus.o F * (TopCat.of torus).singularCupPairing ℤ rfl
        ((torus.o.toHomologicalOrientation hn).intFundamentalClass hn)
        (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 1 Circle.angularClass)
        (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 1 Circle.angularClass) := by
    rw [← hcomp ContinuousMap.fst _ fun _ ↦ rfl, ← hcomp ContinuousMap.snd _ fun _ ↦ rfl,
      ← HomologicalOrientation.fundamentalClassOver_int,
      ← HomologicalOrientation.fundamentalClassOver_int, ← smul_eq_mul,
      ← Manifold.Orientation.degree_toHomologicalOrientation_eq_degree hn S.o torus.o
        (hf.of_le (by simp)) F.continuous.isProperMap]
    exact (S.o.toHomologicalOrientation hn)
      |>.singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul
        (torus.o.toHomologicalOrientation hn) hn ℤ hn rfl F _ _
  rw [hαβ] at key
  exact Int.isUnit_iff_natAbs_eq.mp (.of_mul_eq_one _ key.symm)

end ClosedConnectedOrientedSurface

end SymplecticGeometry
