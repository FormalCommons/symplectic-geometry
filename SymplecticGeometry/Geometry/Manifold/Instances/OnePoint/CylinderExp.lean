/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness of the cylinder coordinates on the Riemann sphere

The map `(s, t) ↦ e^{2π(s + i t)}` from the plane `ℝ × ℝ` to the punctured plane, read in the
Riemann sphere `OnePoint ℂ` regarded as a real surface, is smooth, even real-analytic, and its
derivative at `(s, t)` is `(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)`. This makes the differential of
the coordinates `(s, t)` on the cylinders of the domains of Floer trajectories the honest one.

## Main results

* `Complex.hasFDerivAt_cylinderExp_mk`, `Complex.contDiff_cylinderExp_mk`: the map
  `(s, t) ↦ Complex.cylinderExp (s, [t])` from `ℝ × ℝ` to `ℂ` is `C^n` for every `n`, with
  derivative `2π e^{2π(s + i t)}` times the identification `ℝ × ℝ ≃ ℂ`.
* `OnePoint.hasMFDerivAt_coe_cylinderExp_mk`, `OnePoint.contMDiff_coe_cylinderExp_mk`,
  `OnePoint.mfderiv_coe_cylinderExp_mk_apply`: the same for the map into the Riemann sphere,
  through Tau Ceti's `OnePoint.contMDiff_coe_real` and `OnePoint.hasMFDerivAt_coe`, which say
  that the inclusion `ℂ → OnePoint ℂ` is smooth with the identity as derivative.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer trajectory domains carry cylindrical
  coordinates on their cylinders.
-/

public section

open Real
open scoped Manifold ContDiff

namespace Complex

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to `ℂ` has derivative
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)` at `(s, t)`. -/
theorem hasFDerivAt_cylinderExp_mk (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))))
      ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
        (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)) q := by
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * π * (equivRealProdCLM.symm p : ℂ))
      ((2 * π : ℂ) • (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)) q :=
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasFDerivAt.const_mul _
  convert h.cexp using 1
  · ext p
    rw [cylinderExp_mk, equivRealProdCLM_symm_apply]
  · rw [smul_smul, cylinderExp_mk, equivRealProdCLM_symm_apply, mul_comm]

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to `ℂ` is `C^n` for every `n`, including
real-analytic. -/
theorem contDiff_cylinderExp_mk {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
  have h : (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ)))) =
      fun p ↦ exp (2 * π * (equivRealProdCLM.symm p : ℂ)) := by
    ext p
    rw [cylinderExp_mk, equivRealProdCLM_symm_apply]
  rw [h]
  exact (contDiff_const.mul (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contDiff).cexp

end Complex

namespace OnePoint

open Complex

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, has derivative `(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)` at `(s, t)`. -/
theorem hasMFDerivAt_coe_cylinderExp_mk (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q
      ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
        (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)) :=
  (hasMFDerivAt_coe _).comp q (hasFDerivAt_cylinderExp_mk q).hasMFDerivAt

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann sphere, regarded as a real
surface, is `C^n` for every `n`, including real-analytic. -/
theorem contMDiff_coe_cylinderExp_mk {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) :=
  contMDiff_coe_real.comp contDiff_cylinderExp_mk.contMDiff

/-- The derivative at `(s, t)` of the map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to the Riemann
sphere, regarded as a real surface, sends `(a, b)` to `2π e^{2π(s + i t)} (a + i b)`. -/
theorem mfderiv_coe_cylinderExp_mk_apply (q v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q v =
      (2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) * (v.1 + v.2 * I) : ℂ) := by
  -- `rw` with `HasMFDerivAt.mfderiv` would leave a map between tangent spaces applied to `v`,
  -- on which the lemmas about `ℝ × ℝ →L[ℝ] ℂ` do not fire; evaluate in `ℂ` first.
  have h (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q = L) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun p : ℝ × ℝ ↦ ((cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) q v =
        L v := by
    exact DFunLike.congr_fun hL v
  rw [h _ (hasMFDerivAt_coe_cylinderExp_mk q).mfderiv, smul_apply, ContinuousLinearEquiv.coe_coe,
    equivRealProdCLM_symm_apply, smul_eq_mul]

end OnePoint

end
