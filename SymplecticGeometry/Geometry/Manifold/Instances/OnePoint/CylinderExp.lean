/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness of the cylinder coordinates on the Riemann sphere

The map `(s, t) ↦ e^{2π(s + i t)}` from the plane `ℝ × ℝ` to the punctured plane, read in the
Riemann sphere `OnePoint ℂ` regarded as a real surface, is smooth, even real-analytic, and its
derivative at `(s, t)` is `(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)`. This makes the differential of
the coordinates `(s, t)` on the cylinders of the domains of Floer trajectories the honest one.

## Main definitions

* `OnePoint.cylinderExpDeriv`: this derivative at `(s, t)`, as a continuous linear map from the
  model space `ℝ × ℝ` to the tangent space of the sphere at `e^{2π(s + i t)}`. Unlike the
  `mfderiv`, whose domain is the tangent space of `ℝ × ℝ` at `(s, t)`, its composites with maps on
  that tangent space of the sphere are maps on `ℝ × ℝ`, which the lemmas about such maps rewrite.
* `OnePoint.neckCoordDeriv`: in the same way, the derivative at `(s, t)` of the coordinates
  `(s, t) ↦ ρ₀ e^{-s - 2π i t}` of a punctured disc of radius `ρ₀`, in which the necks of the
  nodes of glued curves are read.

## Main results

* `OnePoint.hasMFDerivAt_coe_cylinderExp_mk`, `OnePoint.contMDiff_coe_cylinderExp_mk`,
  `OnePoint.mfderiv_coe_cylinderExp_mk`, `OnePoint.mfderiv_coe_cylinderExp_mk_apply`: the map into
  the Riemann sphere is `C^n` for every `n`, with derivative `OnePoint.cylinderExpDeriv`. They
  follow from the plane statements
  `Complex.hasFDerivAt_cylinderExp_mk` and `Complex.contDiff_cylinderExp_mk` of
  `SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord`, through Tau Ceti's
  `OnePoint.contMDiff_coe_real` and `OnePoint.hasMFDerivAt_coe`, which say that the inclusion
  `ℂ → OnePoint ℂ` is smooth with the identity as derivative.
* `OnePoint.contMDiff_cylinderExpDeriv_tangentBundle`: for a fixed `w`, the tangent vectors
  `OnePoint.cylinderExpDeriv q w` form a `C^n` map into the tangent bundle of the sphere, by
  Tau Ceti's `ContMDiffAt.mfderiv_apply_modelSpace`.
* `OnePoint.almostComplexStructure_cylinderExpDeriv_one_zero`: the almost complex structure of the
  sphere sends the image of `(1, 0)` under this derivative to that of `(0, 1)`; and
  `OnePoint.apply_cylinderExpDeriv_zero_one_of_isZeroOneForm`: hence a `(0,1)`-form at
  `e^{2π(s + i t)}` takes the image of `(0, 1)` to `-i` times its value on that of `(1, 0)`.
* `OnePoint.hasMFDerivAt_coe_neckCoord`, `OnePoint.neckCoordDeriv_zero_one`,
  `OnePoint.apply_neckCoordDeriv_zero_one_of_isZeroOneForm`: the same for the coordinates
  `ρ₀ e^{-s - 2π i t}`, where a `(0,1)`-form takes the image of `(0, 1)` to `-2π i` times its
  value on that of `(1, 0)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer trajectory domains carry cylindrical
  coordinates on their cylinders.
-/

public section

open Real
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace OnePoint

open Complex

/-- The differential at `q = (s, t)` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the
Riemann sphere, regarded as a real surface: the real linear map
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)` from `ℝ × ℝ` to the tangent space of the sphere at
`e^{2π(s + i t)}` (`OnePoint.hasMFDerivAt_coe_cylinderExp_mk`). Unlike the `mfderiv` of the map,
it is typed on the model space `ℝ × ℝ` rather than on the tangent space of `ℝ × ℝ` at `q`, so that
its composites with maps on the tangent space of the sphere are maps on `ℝ × ℝ`. -/
noncomputable def cylinderExpDeriv (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ)
      ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) :=
  ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ)

theorem cylinderExpDeriv_def (q : ℝ × ℝ) :
    cylinderExpDeriv q = ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
      (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) :=
  (rfl)

/-- The differential of the cylinder coordinates at `(s, t)` sends `(a, b)` to
`2π e^{2π(s + i t)} (a + i b)`. -/
@[simp]
theorem cylinderExpDeriv_apply (q v : ℝ × ℝ) :
    cylinderExpDeriv q v =
      (2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) * (v.1 + v.2 * I) : ℂ) := by
  -- `rw [cylinderExpDeriv_def]` would leave the map into `ℂ` typed as a map into the tangent
  -- space, on which `smul_apply` does not fire; restate it as a map into `ℂ` first
  have h (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : cylinderExpDeriv q = L) : cylinderExpDeriv q v = L v :=
    DFunLike.congr_fun hL v
  rw [h _ (cylinderExpDeriv_def q), smul_apply, ContinuousLinearEquiv.coe_coe,
    equivRealProdCLM_symm_apply, smul_eq_mul]

/-- The differential of the cylinder coordinates at `q` depends on `q` only through the point
`(q.1, q.2 mod 1)` of the cylinder. -/
theorem cylinderExpDeriv_congr {q q' : ℝ × ℝ} (h1 : q.1 = q'.1)
    (h2 : (q.2 : AddCircle (1 : ℝ)) = q'.2) :
    cylinderExpDeriv q = cylinderExpDeriv q' := by
  rw [cylinderExpDeriv_def, cylinderExpDeriv_def, h1, h2]

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, has derivative `OnePoint.cylinderExpDeriv q`, that is
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)`, at `q = (s, t)`. -/
theorem hasMFDerivAt_coe_cylinderExp_mk (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q
      (cylinderExpDeriv q) :=
  (hasMFDerivAt_coe _).comp q (hasFDerivAt_cylinderExp_mk q).hasMFDerivAt

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, is `C^n` for every `n`, including real-analytic. -/
theorem contMDiff_coe_cylinderExp_mk {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) :=
  contMDiff_coe_real.comp contDiff_cylinderExp_mk.contMDiff

/-- The derivative at `q` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann
sphere, regarded as a real surface, is `OnePoint.cylinderExpDeriv q`. -/
theorem mfderiv_coe_cylinderExp_mk (q : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q =
      cylinderExpDeriv q :=
  (hasMFDerivAt_coe_cylinderExp_mk q).mfderiv

/-- The derivative at `(s, t)` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann
sphere, regarded as a real surface, sends `(a, b)` to `2π e^{2π(s + i t)} (a + i b)`. -/
theorem mfderiv_coe_cylinderExp_mk_apply (q v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q v =
      (2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) * (v.1 + v.2 * I) : ℂ) :=
  -- `rw` with `mfderiv_coe_cylinderExp_mk` does not apply: the two sides are typed on the
  -- tangent space of `ℝ × ℝ` at `q` and on `ℝ × ℝ`
  (DFunLike.congr_fun (mfderiv_coe_cylinderExp_mk q) v).trans (cylinderExpDeriv_apply q v)


/-- **The differential of the cylinder coordinates on a fixed vector is smooth.** For a fixed
`w ∈ ℝ × ℝ`, the map sending `q` to the tangent vector `OnePoint.cylinderExpDeriv q w` of the
Riemann sphere at `e^{2π(s + i t)}`, `q = (s, t)`, is `C^n` from `ℝ × ℝ` to the tangent bundle of
the sphere, for every `n`, by Tau Ceti's `ContMDiffAt.mfderiv_apply_modelSpace` applied to the
cylinder coordinates and the constant vector `w`. -/
theorem contMDiff_cylinderExpDeriv_tangentBundle {n : WithTop ℕ∞} (w : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ).tangent n fun q : ℝ × ℝ ↦
      (⟨((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ),
        cylinderExpDeriv q w⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)) :=
  fun q ↦ ((contMDiff_coe_cylinderExp_mk (n := n + 1) _).mfderiv_apply_modelSpace (b := id)
      (s := fun _ ↦ w) contDiffAt_id contDiffAt_const le_rfl).congr_of_eventuallyEq
    -- after `simp` the two sides print alike and differ only in how the fibre type is written
    (.of_forall fun q ↦ by simp only [mfderiv_coe_cylinderExp_mk, id]; rfl)

/-- **The cylinder coordinates are holomorphic**: the almost complex structure of the sphere,
multiplication by `i`, sends the image of `(1, 0)` under the differential of the cylinder
coordinates at `(s, t)` to the image of `(0, 1)`, that is `j ∂_s = ∂_t`. -/
theorem almostComplexStructure_cylinderExpDeriv_one_zero (q : ℝ × ℝ) :
    almostComplexStructure ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      (cylinderExpDeriv q (1, 0)) = cylinderExpDeriv q (0, 1) := by
  refine (almostComplexStructure_apply _ _).trans ?_
  rw [cylinderExpDeriv_apply, cylinderExpDeriv_apply, smul_eq_mul]
  push_cast
  ring_nf
  -- The two sides differ only in their multiplication: one is that of `ℂ`, the other that of
  -- the tangent space `TangentSpace 𝓘(ℝ, ℂ) _`, which is `ℂ` by definition.
  rfl

/-- **A `(0,1)`-form in the cylinder coordinates**: a `(0,1)`-form `η` of the sphere at
`e^{2π(s + i t)}`, for its almost complex structure and a complex structure of the fibre, takes the
image of `(0, 1)` under the differential of the cylinder coordinates to `-i` times its value on
the image of `(1, 0)`, that is `η (∂_t) = -i η (∂_s)`. -/
theorem apply_cylinderExpDeriv_zero_one_of_isZeroOneForm {V : OnePoint ℂ → Type*}
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
    [∀ z, Module ℂ (V z)] {q : ℝ × ℝ}
    {η : TangentSpace 𝓘(ℝ, ℂ) ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
      →L[ℝ] V ((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)}
    (hη : almostComplexStructure.IsZeroOneForm η) :
    η (cylinderExpDeriv q (0, 1)) = -(I • η (cylinderExpDeriv q (1, 0))) := by
  rw [← almostComplexStructure_cylinderExpDeriv_one_zero]
  exact TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff.mp hη _

/-! ### The coordinates `w = ρ₀ e^{-s - 2π i t}` -/

/-- The differential at `q = (s, t)` of the map `(s, t) ↦ ρ₀ e^{-s - 2π i t}` from `ℝ × ℝ` to the
Riemann sphere, regarded as a real surface: the real linear map
`(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)` from `ℝ × ℝ` to the tangent space of the sphere at
`ρ₀ e^{-s - 2π i t}` (`OnePoint.hasMFDerivAt_coe_neckCoord`). As `OnePoint.cylinderExpDeriv`, it
is typed on the model space `ℝ × ℝ`. For `ρ₀ > 0` and `s ≥ 0` these are the coordinates of the
punctured disc `0 < |w| ≤ ρ₀` in which `s = -log (|w| / ρ₀)`. -/
noncomputable def neckCoordDeriv (ρ₀ : ℝ) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ)
      ((ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)) : ℂ) : OnePoint ℂ) :=
  ((-(ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)))) •
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ)

theorem neckCoordDeriv_def (ρ₀ : ℝ) (q : ℝ × ℝ) :
    neckCoordDeriv ρ₀ q = ((-(ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)))) •
      (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ) :=
  (rfl)

/-- The differential of the coordinates `w = ρ₀ e^{-s - 2π i t}` at `(s, t)` sends `(a, b)` to
`-ρ₀ e^{-s - 2π i t} (a + 2π i b)`. -/
@[simp]
theorem neckCoordDeriv_apply (ρ₀ : ℝ) (q v : ℝ × ℝ) :
    neckCoordDeriv ρ₀ q v =
      (-(ρ₀ * exp (-(q.1 + 2 * π * q.2 * I))) * (v.1 + 2 * π * I * v.2) : ℂ) := by
  -- As in `cylinderExpDeriv_apply`, restate the map as a map into `ℂ` before evaluating it.
  have h (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : neckCoordDeriv ρ₀ q = L) : neckCoordDeriv ρ₀ q v = L v :=
    DFunLike.congr_fun hL v
  rw [h _ (neckCoordDeriv_def ρ₀ q)]
  rw [smul_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, ofRealCLM_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul]

/-- The map `(s, t) ↦ ρ₀ e^{-s - 2π i t}` from `ℝ × ℝ` to `ℂ` has derivative
`OnePoint.neckCoordDeriv ρ₀ q` at `q = (s, t)`. -/
theorem _root_.Complex.hasFDerivAt_neckCoord (ρ₀ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (ρ₀ * exp (-(p.1 + 2 * π * p.2 * I)) : ℂ))
      (neckCoordDeriv ρ₀ q : (ℝ × ℝ) →L[ℝ] ℂ) q := by
  set G : (ℝ × ℝ) →L[ℝ] ℂ := -(ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) with hG
  have hGq (p : ℝ × ℝ) : G p = -((p.1 : ℂ) + 2 * π * p.2 * I) := by
    simp [hG]
    ring
  have h := (HasFDerivAt.cexp (G.hasFDerivAt (x := q))).const_mul (ρ₀ : ℂ)
  simp only [hGq] at h
  refine h.congr_fderiv ?_
  -- The derivative given by the chain rule against the explicit formula.
  rw [neckCoordDeriv_def, hG]
  ext
  · simp
  · simp
    ring

/-- The map `(s, t) ↦ ρ₀ e^{-s - 2π i t}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, has derivative `OnePoint.neckCoordDeriv ρ₀ q`, that is
`(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)`, at `q = (s, t)`. -/
theorem hasMFDerivAt_coe_neckCoord (ρ₀ : ℝ) (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℝ ↦ ((ρ₀ * exp (-(p.1 + 2 * π * p.2 * I)) : ℂ) : OnePoint ℂ)) q
      (neckCoordDeriv ρ₀ q) :=
  (hasMFDerivAt_coe _).comp q (Complex.hasFDerivAt_neckCoord ρ₀ q).hasMFDerivAt

/-- **The coordinates `(s, 2π t)` are holomorphic**: the image of `(0, 1)` under the differential
of `(s, t) ↦ ρ₀ e^{-s - 2π i t}` is `2π` times the image of `(1, 0)` under the almost complex
structure of the sphere, that is `∂_t = 2π j ∂_s`. -/
theorem neckCoordDeriv_zero_one (ρ₀ : ℝ) (q : ℝ × ℝ) :
    neckCoordDeriv ρ₀ q (0, 1) = (2 * π : ℝ) •
      almostComplexStructure ((ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)) : ℂ) : OnePoint ℂ)
        (neckCoordDeriv ρ₀ q (1, 0)) := by
  rw [almostComplexStructure_apply _ (neckCoordDeriv ρ₀ q (1, 0)), neckCoordDeriv_apply,
    neckCoordDeriv_apply]
  -- The tangent space `TangentSpace 𝓘(ℝ, ℂ) _` is `ℂ` by definition, with its scalar actions.
  change _ = ((2 * π : ℝ) : ℂ) * (I * _)
  push_cast
  ring

/-- **A `(0,1)`-form in the coordinates `w = ρ₀ e^{-s - 2π i t}`**: a `(0,1)`-form `η` of the
sphere at `ρ₀ e^{-s - 2π i t}`, for its almost complex structure and a complex structure of the
fibre, takes the image of `(0, 1)` under the differential of these coordinates to `-2π i` times
its value on the image of `(1, 0)`, that is `η (∂_t) = -2π (i η (∂_s))`. -/
theorem apply_neckCoordDeriv_zero_one_of_isZeroOneForm {V : OnePoint ℂ → Type*}
    [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
    [∀ z, Module ℂ (V z)] {ρ₀ : ℝ} {q : ℝ × ℝ}
    {η : TangentSpace 𝓘(ℝ, ℂ) ((ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)) : ℂ) : OnePoint ℂ)
      →L[ℝ] V ((ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)) : ℂ) : OnePoint ℂ)}
    (hη : almostComplexStructure.IsZeroOneForm η) :
    η (neckCoordDeriv ρ₀ q (0, 1)) = -((2 * π : ℝ) • (I • η (neckCoordDeriv ρ₀ q (1, 0)))) := by
  rw [neckCoordDeriv_zero_one, map_smul, ← smul_neg,
    TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff.mp hη]

end OnePoint

end
