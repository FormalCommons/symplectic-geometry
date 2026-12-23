/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives of bilinear maps along paths

If `ω s` is a skew-symmetric continuous bilinear map for every `s` near `t`, then so is
`deriv ω t`. This is the skew analogue of Tau Ceti's `TauCeti.fderiv_apply_apply_comm`, and it
follows from Tau Ceti's `TauCeti.clm_apply_fderiv_eq_zero`, applied to the continuous linear map
`β ↦ β v w + β w v`.

No differentiability is assumed: where the path is not differentiable its `deriv` is zero, and
the identity is trivial.

For a constant bilinear form `B` and a curve `u` with derivative `u'` at `t`, where
`B u' (u t) = B (u t) u'`, the derivative of `s ↦ B (u s) (u s)` at `t` is `2 * B (u t) u'`.
This is Tau Ceti's `HasDerivAt.clm_apply_self` for a constant path of forms.

## Main results

* `SymplecticGeometry.deriv_apply_apply_eq_neg`: the derivative of a path of skew forms is skew.
* `ContinuousLinearMap.hasDerivAt_apply_self`: the derivative of `B (u s) (u s)` for a constant
  form `B` that is symmetric on `u t` and `u'`.
* `ContinuousLinearEquiv.deriv_clm_comp`: composing a path of continuous linear maps on the right
  with a fixed continuous linear equivalence commutes with the derivative, by Mathlib's
  `ContinuousLinearEquiv.comp_fderiv` for the equivalence `ContinuousLinearEquiv.arrowCongr`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  proof of Corollary 2.5.14, where the identity of `SymplecticGeometry.deriv_apply_apply_eq_neg`
  is used.
-/

public section

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace SymplecticGeometry

/-- If `ω s` is skew-symmetric for every `s` near `t`, then so is `deriv ω t`. -/
theorem deriv_apply_apply_eq_neg {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {ω : 𝕜 → F →L[𝕜] F →L[𝕜] G} {t : 𝕜}
    (hskew : ∀ᶠ s in 𝓝 t, ∀ v w, ω s v w = -ω s w v) (v w : F) :
    deriv ω t v w = -deriv ω t w v := by
  open ContinuousLinearMap in
  have h := TauCeti.clm_apply_fderiv_eq_zero (𝕜 := 𝕜) (E := 𝕜) (F := F →L[𝕜] F →L[𝕜] G) (G := G)
    (L := (apply 𝕜 G w).comp (apply 𝕜 _ v) + (apply 𝕜 G v).comp (apply 𝕜 _ w)) (g := ω)
    (hskew.mono fun s hs => by simp [hs v w]) 1
  have h' : fderiv 𝕜 ω t 1 v w + fderiv 𝕜 ω t 1 w v = 0 := by simpa using h
  exact eq_neg_iff_add_eq_zero.2 h'

end SymplecticGeometry

namespace ContinuousLinearMap

/-- The derivative of `s ↦ B (u s) (u s)` at `t`, along a curve `u` with derivative `u'` at `t`,
is `2 * B (u t) u'`, for a continuous bilinear form `B` with `B u' (u t) = B (u t) u'`. -/
theorem hasDerivAt_apply_self {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {B : F →L[𝕜] F →L[𝕜] 𝕜} {u : 𝕜 → F} {u' : F} {t : 𝕜} (hu : HasDerivAt u u' t)
    (hB : B u' (u t) = B (u t) u') :
    HasDerivAt (fun s ↦ B (u s) (u s)) (2 * B (u t) u') t := by
  simpa [two_mul] using (hasDerivAt_const t B).clm_apply_self hu hB

end ContinuousLinearMap
namespace ContinuousLinearEquiv

/-- **Composing on the right with a fixed equivalence commutes with the derivative.** For a path
`R` of continuous linear maps and a continuous linear equivalence `e`, the derivative of
`s ↦ R s ∘ e` is that of `R` composed with `e`. No differentiability is assumed: composing with
`e` is itself a continuous linear equivalence of the spaces of maps. -/
theorem deriv_clm_comp {F G H : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (e : H ≃L[𝕜] G) (R : 𝕜 → G →L[𝕜] F) (t : 𝕜) :
    deriv (fun s ↦ (R s).comp (e : H →L[𝕜] G)) t = (deriv R t).comp (e : H →L[𝕜] G) := by
  have hL : (fun s ↦ (R s).comp (e : H →L[𝕜] G)) =
      e.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F) ∘ R :=
    funext fun s ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [hL, ← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv,
    ContinuousLinearEquiv.comp_fderiv]
  ext v
  simp

end ContinuousLinearEquiv

end
