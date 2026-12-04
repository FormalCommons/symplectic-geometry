/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Analysis.InnerProductSpace.NormalHessian
public import TauCeti.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.LeviForm

/-!
# Adding a function with a normal Hessian to `φ₁`

Let `M` be a complex manifold with complex structure `J`, and for a smooth real function `f` write
`ω_f = d(-df ∘ J)`. Fix a point `x`, a real linear map `n` from the tangent space at `x` to a real
inner product space `G`, and a tangent vector `v` with `n v = 0` and `n (J v) ≠ 0`. Let `q` be a
smooth function whose Hessian at `x` is `N(n a, n b)`, with `N = normalHessian (n (J v)) γ R`.

The first result computes `ω_q(v, J w) = γ (n (J w))` at `x`, for every `w`. So adding `q` to a
function `φ₁` shifts `w ↦ ω(v, J w)` at `x` by `γ (n (J w))`. The second result uses this when
`dq = 0` at `x` and `γ (n (J w))` is the defect `dφ₁(w) - ω_φ₁(v, J w)`: then
`ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` for all `w`, the hypothesis of
`dCLiouvilleField_eq_of_forall` for `φ₁ + q` that makes `v` its Liouville field at `x`.

The computation: `ω_f(v, J w) = 4 Re L_f(v, w)`
(`mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`), the Levi form is additive
(`TauCeti.manifoldLeviForm_add`), and `4 Re L_q(v, w) = Hess q(v, w) + Hess q(i v, i w)` at any
point (`TauCeti.re_manifoldLeviForm_apply`). The first term vanishes since `n v = 0`, and the
second is `N(n (i v), n (i w)) = γ (n (i w))` by `normalHessian_apply_left`.

This is a step of the proof of Cieliebak–Eliashberg, Lemma 8.7.

## Main results

* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian`:
  `ω_q(v, J w) = γ (n (J w))` at `x`.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv`:
  `ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` at `x`, under the conditions above.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **`ω_q(v, J ·)` for a function with a normal Hessian.** Let `n` be a real linear map from the
tangent space at `x` to a real inner product space, and `v` a tangent vector at `x` with `n v = 0`
and `n (J v) ≠ 0`. If the smooth function `q` has Hessian `normalHessian (n (J v)) γ R (n a) (n b)`
at `x`, then `ω_q(v, J w) = γ (n (J w))` at `x` for every `w`, where `ω_q = d(-dq ∘ J)`. -/
theorem mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian
    {q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {n : TangentSpace 𝓘(ℝ, E) x →L[ℝ] G}
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : n v = 0)
    (hJv : n ((ofComplexManifold E M).toEndomorphism x v) ≠ 0) {γ : G →L[ℝ] ℝ} {R : ℝ}
    (hq : ∀ a b, criticalHessian 𝓘(ℝ, E) q x a b =
      normalHessian (n ((ofComplexManifold E M).toEndomorphism x v)) γ R (n a) (n b))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction q)))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] =
      γ (n ((ofComplexManifold E M).toEndomorphism x w)) := by
  -- `4 Re L_q(v, w) = Hess q(v, w) + Hess q(i v, i w)`; the first term vanishes since `n v = 0`.
  have h₁ := hq v w
  rw [hv, map_zero, zero_apply] at h₁
  have h₂ := hq ((ofComplexManifold E M).toEndomorphism x v)
    ((ofComplexManifold E M).toEndomorphism x w)
  rw [normalHessian_apply_left hJv, toEndomorphism_ofComplexManifold_apply,
    toEndomorphism_ofComplexManifold_apply] at h₂
  have h₃ (a b : E) : 4 * (manifoldLeviForm E q x a b).re = criticalHessian 𝓘(ℝ, E) q x a b +
      criticalHessian 𝓘(ℝ, E) q x (Complex.I • a) (Complex.I • b) := by
    rw [re_manifoldLeviForm_apply]
    ring
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, h₃ v w,
    toEndomorphism_ofComplexManifold_apply]
  linarith

/-- **Correcting `ω(v, J ·)` by a function with a normal Hessian.** Let `n` be a real linear map
from the tangent space at `x` to a real inner product space, and `v` a tangent vector at `x` with
`n v = 0` and `n (J v) ≠ 0`. Let the smooth function `q` have zero differential and Hessian
`normalHessian (n (J v)) γ R (n a) (n b)` at `x`, where `γ (n (J w)) = dφ₁(w) - ω_φ₁(v, J w)` for
every `w`. Then `ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` at `x` for every `w`, where
`ω_f = d(-df ∘ J)`. -/
theorem mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv
    {φ₁ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {n : TangentSpace 𝓘(ℝ, E) x →L[ℝ] G}
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : n v = 0)
    (hJv : n ((ofComplexManifold E M).toEndomorphism x v) ≠ 0) {γ : G →L[ℝ] ℝ} {R : ℝ}
    (hγ : ∀ w, γ (n ((ofComplexManifold E M).toEndomorphism x w)) =
      mvfderiv 𝓘(ℝ, E) φ₁ x w -
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val x
          ![v, (ofComplexManifold E M).toEndomorphism x w])
    (hdq : mvfderiv 𝓘(ℝ, E) q x = 0)
    (hq : ∀ a b, criticalHessian 𝓘(ℝ, E) q x a b =
      normalHessian (n ((ofComplexManifold E M).toEndomorphism x v)) γ R (n a) (n b))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (φ₁ + q))))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] =
      mvfderiv 𝓘(ℝ, E) (φ₁ + q) x w := by
  have hC (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
    f.contMDiff.contMDiffAt.of_le (by simp)
  have hD (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x :=
    f.contMDiff.mdifferentiableAt (by simp)
  have hqω := mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian hv hJv hq w
  have hγw := hγ w
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism] at hqω hγw ⊢
  -- The Levi form and the differential are additive, and `dq = 0` at `x`.
  have hadd (a b : E) : (manifoldLeviForm E (φ₁ + q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) x a b).re =
      (manifoldLeviForm E φ₁ x a b).re + (manifoldLeviForm E q x a b).re := by
    rw [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), LinearMap.add_apply,
      LinearMap.add_apply, Complex.add_re]
  rw [hadd v w, ContMDiffMap.coe_add, mvfderiv_add (hD _) (hD _), hdq, add_zero]
  linarith

end SymplecticGeometry

end
