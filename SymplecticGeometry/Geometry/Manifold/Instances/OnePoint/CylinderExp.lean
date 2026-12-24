/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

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
  Mathlib's `ContMDiff.contMDiff_tangentMap`.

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
the sphere, for every `n`. It is the tangent map of the cylinder coordinates
(`ContMDiff.contMDiff_tangentMap`) on the constant vector field `w` of `ℝ × ℝ`. -/
theorem contMDiff_cylinderExpDeriv_tangentBundle {n : WithTop ℕ∞} (w : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ).tangent n fun q : ℝ × ℝ ↦
      (⟨((cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ),
        cylinderExpDeriv q w⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)) := by
  have hT := (contMDiff_coe_cylinderExp_mk (n := n + 1)).contMDiff_tangentMap (m := n) le_rfl
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent n fun q : ℝ × ℝ ↦
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (q, w) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp
      (contMDiff_id.prodMk_space contMDiff_const)
  refine (hT.comp hw).congr fun q ↦ ?_
  -- the tangent map unfolds to the point and the `mfderiv` at `q` on the vector `w`
  exact Bundle.TotalSpace.ext rfl (heq_of_eq ((mfderiv_coe_cylinderExp_mk_apply q w).trans
    (cylinderExpDeriv_apply q w).symm).symm)

end OnePoint

end
