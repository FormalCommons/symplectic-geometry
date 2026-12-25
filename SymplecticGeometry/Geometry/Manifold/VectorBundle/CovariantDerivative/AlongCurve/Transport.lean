/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.GlobalSolution
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearEquation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Transport along a curve for the linear equation of parallel transport

Let `γ : ℝ → M` be a smooth curve, `cov` a smooth covariant derivative on `TM`, and
`A s : T_(γ s) M →L[ℝ] T_(γ s) M` a smooth family of endomorphisms along `γ`. The equation

`cov.alongCurve γ V s + A s (V s) = 0`

has, for each `s₀` and each `v : T_(γ s₀) M`, a unique solution on all of `ℝ`, differentiable into
the tangent bundle, with value `v` at `s₀`
(`CovariantDerivative.exists_contMDiff_alongCurve_add_eq_zero` and
`CovariantDerivative.eq_of_alongCurve_add_eq_zero`). This file defines the transport from `s₀` to
`s`, the map sending `v` to the value at `s` of that solution, as a continuous linear equivalence
`T_(γ s₀) M ≃L[ℝ] T_(γ s) M`. Linearity comes from uniqueness, since sums and scalar multiples of
solutions are solutions; continuity is automatic in finite dimension. For `A = 0` this is the
parallel transport of `cov` along `γ`. Neither a metric nor a torsion condition is assumed.

## Main definitions

* `CovariantDerivative.transportAlongCurve`: the transport from `s₀` to `s`.

## Main results

* `CovariantDerivative.contMDiff_transportAlongCurve`,
  `CovariantDerivative.alongCurve_transportAlongCurve_add_eq_zero`: `s ↦ transport s₀ s v` is
  smooth into the tangent bundle and solves the equation.
* `CovariantDerivative.transportAlongCurve_apply_of_alongCurve_add_eq_zero`: every differentiable
  solution is the transport of its value at any parameter.
* `CovariantDerivative.transportAlongCurve_self`, `CovariantDerivative.transportAlongCurve_trans`,
  `CovariantDerivative.transportAlongCurve_symm`: the transport from `s₀` to `s₀` is the identity,
  transports compose, and the inverse of a transport is the transport backwards.
* `CovariantDerivative.transportAlongCurve_congr`: equal curves and equal zero-order terms give
  equal transports.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176
  (2018), Ch. 4.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]
  {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
  {A : ∀ s, TangentSpace I (γ s) →L[ℝ] TangentSpace I (γ s)}
  (hA : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ s) (A s)))

/-- The global solution with value `v` at `s₀`, chosen once and for all. -/
private noncomputable def solutionAlongCurve (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    ∀ s, TangentSpace I (γ s) :=
  (exists_contMDiff_alongCurve_add_eq_zero cov hγ hA s₀ v).choose

private lemma solutionAlongCurve_spec (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    solutionAlongCurve cov hγ hA s₀ v s₀ = v ∧
      ContMDiff 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (γ s) (solutionAlongCurve cov hγ hA s₀ v s)) ∧
      ∀ s, cov.alongCurve γ (solutionAlongCurve cov hγ hA s₀ v) s +
        A s (solutionAlongCurve cov hγ hA s₀ v s) = 0 :=
  (exists_contMDiff_alongCurve_add_eq_zero cov hγ hA s₀ v).choose_spec

/-- A solution, differentiable as a map into the tangent bundle, agrees with the chosen solution
with its value at `s₀`. -/
private lemma eq_solutionAlongCurve {W : ∀ s, TangentSpace I (γ s)}
    (hW : ∀ s, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s)
    (hW₀ : ∀ s, cov.alongCurve γ W s + A s (W s) = 0) (s₀ s : ℝ) :
    W s = solutionAlongCurve cov hγ hA s₀ (W s₀) s := by
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    .of_le (n := ∞) (by simp)
  have : ContMDiffCovariantDerivative cov 0 :=
    ContMDiffCovariantDerivative.of_le (n := ∞) inferInstance (by simp)
  obtain ⟨h₀, hV, hV₀⟩ := solutionAlongCurve_spec cov hγ hA s₀ (W s₀)
  exact eq_of_alongCurve_add_eq_zero cov isPreconnected_univ (fun t _ ↦ (hγ t).of_le (by simp))
    (fun t _ ↦ (hA t).continuousAt) (fun t _ ↦ hW t)
    (fun t _ ↦ (hV t).mdifferentiableAt (by simp)) (fun t _ ↦ hW₀ t) (fun t _ ↦ hV₀ t)
    (mem_univ s₀) (mem_univ s) h₀.symm

private lemma mdifferentiableAt_solutionAlongCurve (s₀ : ℝ) (v : TangentSpace I (γ s₀))
    (t : ℝ) : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun s ↦ TotalSpace.mk' E (γ s) (solutionAlongCurve cov hγ hA s₀ v s)) t :=
  ((solutionAlongCurve_spec cov hγ hA s₀ v).2.1 t).mdifferentiableAt (by simp)

/-- The solution with value at `s₁` that of the solution from `s₀` is the solution from `s₀`. -/
private lemma solutionAlongCurve_solutionAlongCurve (s₀ s₁ s₂ : ℝ) (v : TangentSpace I (γ s₀)) :
    solutionAlongCurve cov hγ hA s₁ (solutionAlongCurve cov hγ hA s₀ v s₁) s₂ =
      solutionAlongCurve cov hγ hA s₀ v s₂ :=
  (eq_solutionAlongCurve cov hγ hA (mdifferentiableAt_solutionAlongCurve cov hγ hA s₀ v)
    (solutionAlongCurve_spec cov hγ hA s₀ v).2.2 s₁ s₂).symm

private lemma solutionAlongCurve_add (s₀ s : ℝ) (v w : TangentSpace I (γ s₀)) :
    solutionAlongCurve cov hγ hA s₀ (v + w) s =
      solutionAlongCurve cov hγ hA s₀ v s + solutionAlongCurve cov hγ hA s₀ w s := by
  have hv := solutionAlongCurve_spec cov hγ hA s₀ v
  have hw := solutionAlongCurve_spec cov hγ hA s₀ w
  have h := eq_solutionAlongCurve cov hγ hA
    (fun t ↦ (hv.2.1.add_sectionAlong hw.2.1 t).mdifferentiableAt (by simp))
    (fun t ↦ alongCurve_add_add_eq_zero cov (mdifferentiableAt_solutionAlongCurve cov hγ hA s₀ v t)
      (mdifferentiableAt_solutionAlongCurve cov hγ hA s₀ w t) (hv.2.2 t) (hw.2.2 t)) s₀ s
  rw [hv.1, hw.1] at h
  exact h.symm

private lemma solutionAlongCurve_smul (s₀ s : ℝ) (c : ℝ) (v : TangentSpace I (γ s₀)) :
    solutionAlongCurve cov hγ hA s₀ (c • v) s = c • solutionAlongCurve cov hγ hA s₀ v s := by
  have hv := solutionAlongCurve_spec cov hγ hA s₀ v
  have h := eq_solutionAlongCurve cov hγ hA (W := fun r ↦ c • solutionAlongCurve cov hγ hA s₀ v r)
    (fun t ↦ (((contMDiff_const (c := c)).smul_totalSpace hv.2.1) t).mdifferentiableAt
      (by simp))
    (fun t ↦ by rw [alongCurve_const_smul, map_smul, ← smul_add, hv.2.2 t, smul_zero]) s₀ s
  rw [hv.1] at h
  exact h.symm

/-- The transport from `s₀` to `s` along `γ` for the equation
`cov.alongCurve γ V + A V = 0`: the continuous linear equivalence `T_(γ s₀) M ≃L[ℝ] T_(γ s) M`
that sends `v` to the value at `s` of the unique solution on `ℝ`, differentiable into the tangent
bundle, with value `v` at `s₀`. For `A = 0` it is the parallel transport of `cov` along `γ`. -/
noncomputable def transportAlongCurve (s₀ s : ℝ) :
    TangentSpace I (γ s₀) ≃L[ℝ] TangentSpace I (γ s) :=
  have : FiniteDimensional ℝ (TangentSpace I (γ s₀)) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ solutionAlongCurve cov hγ hA s₀ v s
      map_add' := solutionAlongCurve_add cov hγ hA s₀ s
      map_smul' := solutionAlongCurve_smul cov hγ hA s₀ s
      invFun := fun w ↦ solutionAlongCurve cov hγ hA s w s₀
      left_inv := fun v ↦ (solutionAlongCurve_solutionAlongCurve cov hγ hA s₀ s s₀ v).trans
        (solutionAlongCurve_spec cov hγ hA s₀ v).1
      right_inv := fun w ↦ (solutionAlongCurve_solutionAlongCurve cov hγ hA s s₀ s w).trans
        (solutionAlongCurve_spec cov hγ hA s w).1 }

private lemma transportAlongCurve_apply_eq (s₀ s : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₀ s v = solutionAlongCurve cov hγ hA s₀ v s :=
  (rfl)

/-- The transport from `s₀` to `s₀` fixes every vector. -/
theorem transportAlongCurve_apply_self (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₀ s₀ v = v := by
  rw [transportAlongCurve_apply_eq]
  exact (solutionAlongCurve_spec cov hγ hA s₀ v).1

/-- The transport of `v` from `s₀`, as a field along `γ`, is smooth into the tangent bundle. -/
theorem contMDiff_transportAlongCurve (s₀ : ℝ) (v : TangentSpace I (γ s₀)) :
    ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (γ s) (cov.transportAlongCurve hγ hA s₀ s v)) := by
  simpa only [transportAlongCurve_apply_eq] using (solutionAlongCurve_spec cov hγ hA s₀ v).2.1

/-- The transport of `v` from `s₀`, as a field along `γ`, solves
`cov.alongCurve γ V + A V = 0`. -/
theorem alongCurve_transportAlongCurve_add_eq_zero (s₀ : ℝ) (v : TangentSpace I (γ s₀))
    (s : ℝ) :
    cov.alongCurve γ (fun r ↦ cov.transportAlongCurve hγ hA s₀ r v) s +
      A s (cov.transportAlongCurve hγ hA s₀ s v) = 0 := by
  simpa only [transportAlongCurve_apply_eq] using (solutionAlongCurve_spec cov hγ hA s₀ v).2.2 s

/-- A field along `γ` that is differentiable into the tangent bundle and solves
`cov.alongCurve γ W + A W = 0` on `ℝ` is the transport of its value at any parameter `s₀`. -/
theorem transportAlongCurve_apply_of_alongCurve_add_eq_zero {W : ∀ s, TangentSpace I (γ s)}
    (hW : ∀ s, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s)
    (hW₀ : ∀ s, cov.alongCurve γ W s + A s (W s) = 0) (s₀ s : ℝ) :
    cov.transportAlongCurve hγ hA s₀ s (W s₀) = W s := by
  rw [transportAlongCurve_apply_eq]
  exact (eq_solutionAlongCurve cov hγ hA hW hW₀ s₀ s).symm

/-- The transport from `s₀` to `s₀` is the identity. -/
@[simp]
theorem transportAlongCurve_self (s₀ : ℝ) :
    cov.transportAlongCurve hγ hA s₀ s₀ = ContinuousLinearEquiv.refl ℝ _ :=
  ContinuousLinearEquiv.ext (funext (transportAlongCurve_apply_self cov hγ hA s₀))

/-- The transport from `s₁` to `s₂` after the transport from `s₀` to `s₁` is the transport from
`s₀` to `s₂`, applied to a vector. -/
@[simp]
theorem transportAlongCurve_transportAlongCurve (s₀ s₁ s₂ : ℝ) (v : TangentSpace I (γ s₀)) :
    cov.transportAlongCurve hγ hA s₁ s₂ (cov.transportAlongCurve hγ hA s₀ s₁ v) =
      cov.transportAlongCurve hγ hA s₀ s₂ v := by
  simp only [transportAlongCurve_apply_eq]
  exact solutionAlongCurve_solutionAlongCurve cov hγ hA s₀ s₁ s₂ v

/-- The transport from `s₁` to `s₂` after the transport from `s₀` to `s₁` is the transport from
`s₀` to `s₂`. -/
@[simp]
theorem transportAlongCurve_trans (s₀ s₁ s₂ : ℝ) :
    (cov.transportAlongCurve hγ hA s₀ s₁).trans (cov.transportAlongCurve hγ hA s₁ s₂) =
      cov.transportAlongCurve hγ hA s₀ s₂ :=
  ContinuousLinearEquiv.ext (funext (transportAlongCurve_transportAlongCurve cov hγ hA s₀ s₁ s₂))

/-- The inverse of the transport from `s₀` to `s` is the transport from `s` to `s₀`. -/
@[simp]
theorem transportAlongCurve_symm (s₀ s : ℝ) :
    (cov.transportAlongCurve hγ hA s₀ s).symm = cov.transportAlongCurve hγ hA s s₀ :=
  ContinuousLinearEquiv.ext (funext fun w ↦ (ContinuousLinearEquiv.symm_apply_eq _).2 (by
    rw [transportAlongCurve_transportAlongCurve, transportAlongCurve_apply_self]))

/-- **Congruence for transport.** The transports along equal curves `γ₁ = γ₂` for equal
zero-order terms `A₁ = A₂` agree. The terms are families of endomorphisms of the model space `E`,
so that the statement needs no `HEq` when the curves are only propositionally equal. -/
theorem transportAlongCurve_congr {γ₁ γ₂ : ℝ → M} (hγ₁ : ContMDiff 𝓘(ℝ) I ∞ γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ) I ∞ γ₂) {A₁ A₂ : ℝ → E →L[ℝ] E}
    (hA₁ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ₁ s) (A₁ s)))
    (hA₂ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun s ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (γ₂ s) (A₂ s)))
    (hγ₁₂ : γ₁ = γ₂) (hA₁₂ : A₁ = A₂) (s₀ s : ℝ) (v : E) :
    cov.transportAlongCurve hγ₁ hA₁ s₀ s v = cov.transportAlongCurve hγ₂ hA₂ s₀ s v := by
  subst hγ₁₂ hA₁₂
  rfl

end CovariantDerivative

end
