/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Geometry.Manifold.DeRham.AddCircle
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.TensorUnit

/-!
# Maps to the torus and the integral angular class of the circle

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

## Main definitions and results

* `Circle.angularClass`: the integral angular class `θ ∈ H¹(S¹; ℤ)`.
* `ContMDiffMap.mpullback_circleAngularForm`: `u^* dθ` is the real logarithmic derivative of `u`.
* `ContMDiffMap.singularKronecker_singularCohomologyMap_angularClass`: `⟨u^* θ, c⟩` is the period
  of `u` on `c`.
* `ContMDiffMap.exists_singularCohomologyMap_angularClass_eq`: every class of `H¹(M; ℤ)` is `u^* θ`
  for a smooth `u : M → Circle`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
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
