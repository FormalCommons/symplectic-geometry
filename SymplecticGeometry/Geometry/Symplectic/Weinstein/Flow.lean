/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Geometry.Symplectic.Liouville.TimeChange

/-!
# The flow of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff boundaryless manifold `M`. Its Liouville
field `X` is smooth and complete, so it generates a flow `φ` of `ℝ` on `M`. This file names that
flow and gives it the API that later files use, so that none of them unfolds it: the orbits are
integral curves of `X`, every integral curve is an orbit, each time map is smooth and a
diffeomorphism, its differential carries `X` to itself, and a time change along the flow scales
the Liouville form `ι_X ω`. Since `X` is gradient-like for `f`, the critical points of `f` are
rest points and `f` increases along every orbit.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.flow`: the flow of the Liouville field, Tau Ceti's
  `TauCeti.globalFlow`, with `SymplecticGeometry.IsWeinsteinStructure.flow_def` and
  `SymplecticGeometry.IsWeinsteinStructure.flow_apply`.
* `SymplecticGeometry.IsWeinsteinStructure.isMIntegralCurve_flow` and
  `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_of_isMIntegralCurve`: the orbits are
  integral curves of `X`, and every integral curve of `X` is an orbit.
* `SymplecticGeometry.IsWeinsteinStructure.contMDiff_flow_uncurry`,
  `SymplecticGeometry.IsWeinsteinStructure.contMDiff_flow_apply` and
  `SymplecticGeometry.IsWeinsteinStructure.flowDiffeomorph`: the flow is smooth in time and space,
  and each time map is a diffeomorphism, with inverse the map at the opposite time.
* `SymplecticGeometry.IsWeinsteinStructure.coe_flowDiffeomorph`: as a function, that
  diffeomorphism is the time map of the flow.
* `SymplecticGeometry.IsWeinsteinStructure.mfderiv_flow_apply_self`: the differential of each time
  map carries `X` to `X`; by `SymplecticGeometry.IsWeinsteinStructure.injective_mfderiv_flow` it
  is injective.
* `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_timeChange_apply`: a time change
  `z ↦ φ_{τ z} z` along the flow pulls `ι_X ω` back to `e^{τ x} ι_X ω` at each point `x` where
  `τ` is differentiable.
* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_of_mem_criticalPoints`: the critical points of
  `f` are rest points of the flow.
* `SymplecticGeometry.IsWeinsteinStructure.mem_stableSet_self`: a critical point of `f` lies in
  its own stable set.
* `SymplecticGeometry.IsWeinsteinStructure.hasDerivAt_comp_flow`: along an orbit, a function `g`
  has derivative `dg(X)` wherever it is differentiable.
* `SymplecticGeometry.IsWeinsteinStructure.monotone_comp_flow`: `f` is monotone along each orbit,
  since `df(X)` is nonnegative.
* `SymplecticGeometry.IsWeinsteinStructure.strictMono_comp_flow`: `f` is strictly increasing along
  each orbit that is not a rest point, since such an orbit meets no critical point.
* `SymplecticGeometry.IsWeinsteinStructure.notMem_criticalPoints_of_mem_stableSet`: a point of
  the stable set of `p` other than `p` is not a critical point of `f`, since critical points
  are rest points and a rest point lies on no stable set but its own.

## Implementation notes

The definitions and lemmas follow those of Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.flow`,
which names the flow of an adapted pseudo-gradient in the same way. The scaling of `ι_X ω` under
a time change is `TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`
(`Liouville/TimeChange.lean`), applied with `ι_X ω` smooth
(`SymplecticGeometry.IsWeinsteinStructure.isSmoothForm_interior`) and `d(ι_X ω) = ω`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Function TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- The **flow of a Weinstein structure** `(ω, X, f)`: the flow of its complete smooth Liouville
field `X`, whose value at time `t` and point `y` is the value at `t` of the integral curve of `X`
through `y`. -/
noncomputable def flow (hW : IsWeinsteinStructure ω X f) : Flow ℝ M :=
  globalFlow X (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField

variable (hW : IsWeinsteinStructure ω X f)

/-- The flow of a Weinstein structure is Tau Ceti's global flow of its Liouville field. -/
theorem flow_def :
    hW.flow = globalFlow X (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField :=
  (rfl)

/-- The flow of a Weinstein structure is the maximal flow `flowOf X` of its Liouville field. -/
theorem flowOf_eq_flow : flowOf X = ⇑hW.flow :=
  (flowOf_eq_globalFlow _ _).trans (congrArg _ hW.flow_def.symm)

/-- The flow at time `t` is the maximal integral curve of the Liouville field at time `t`. -/
theorem flow_apply (t : ℝ) (y : M) : hW.flow t y = maximalIntegralCurve X y t := by
  rw [flow_def, globalFlow_apply]

/-- The orbits of the flow are integral curves of the Liouville field. -/
theorem isMIntegralCurve_flow (y : M) : IsMIntegralCurve (fun t ↦ hW.flow t y) X :=
  isMIntegralCurve_globalFlow _ hW.isCompleteVectorField y

/-- **Integral curves are orbits.** Every integral curve of the Liouville field is the orbit of
its value at time `0`. -/
theorem flow_apply_eq_of_isMIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    hW.flow t (γ 0) = γ t :=
  globalFlow_eq_of_isMIntegralCurve _ hW.isCompleteVectorField hγ t

/-- The flow of a Weinstein structure is smooth in time and space. -/
theorem contMDiff_flow_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (⊤ : ℕ∞) fun p : ℝ × M ↦ hW.flow p.1 p.2 :=
  contMDiff_globalFlow_uncurry hW.isCompleteVectorField (n := ⊤) le_top hW.contMDiff_field

/-- For a fixed time `t`, the time-`t` map of the flow is smooth. -/
theorem contMDiff_flow_apply (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (hW.flow t) :=
  contMDiff_globalFlow_apply hW.isCompleteVectorField (n := ⊤) le_top hW.contMDiff_field t

/-- The time-`t` map of the flow of a Weinstein structure, as a diffeomorphism. Its inverse is
the time-`(-t)` map. -/
noncomputable def flowDiffeomorph (t : ℝ) : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  globalFlowDiffeomorph hW.isCompleteVectorField (n := ⊤) le_top hW.contMDiff_field t

/-- The diffeomorphism `flowDiffeomorph t` is Tau Ceti's global flow diffeomorphism at time `t`. -/
theorem flowDiffeomorph_def (t : ℝ) :
    hW.flowDiffeomorph t =
      globalFlowDiffeomorph hW.isCompleteVectorField (n := ⊤) le_top hW.contMDiff_field t :=
  (rfl)

/-- The diffeomorphism `flowDiffeomorph t` is the time-`t` map of the flow. -/
@[simp]
theorem flowDiffeomorph_apply (t : ℝ) (y : M) : hW.flowDiffeomorph t y = hW.flow t y := by
  rw [flowDiffeomorph_def, globalFlowDiffeomorph_apply, hW.flow_apply, globalFlow_apply]

/-- As a function, the diffeomorphism `flowDiffeomorph t` is the time-`t` map of the flow. -/
theorem coe_flowDiffeomorph (t : ℝ) : ⇑(hW.flowDiffeomorph t) = hW.flow t :=
  funext (hW.flowDiffeomorph_apply t)

/-- The inverse of `flowDiffeomorph t` is the time-`(-t)` map of the flow. -/
@[simp]
theorem flowDiffeomorph_symm_apply (t : ℝ) (y : M) :
    (hW.flowDiffeomorph t).symm y = hW.flow (-t) y := by
  rw [flowDiffeomorph_def, globalFlowDiffeomorph_symm_apply, hW.flow_apply, globalFlow_apply]

/-- **A time change along the flow scales `ι_X ω` by `e^τ`.** For `τ : M → ℝ` differentiable
at `x`, the map `z ↦ φ_{τ z} z`, for `φ` the flow of a Weinstein structure `(ω, X, f)`, pulls the
one-form `ι_X ω` back to `e^{τ x} (ι_X ω)ₓ` at `x`. -/
theorem mpullback_flow_timeChange_apply {τ : M → ℝ} {x : M}
    (hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) τ x) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ hW.flow (τ z) z) (RoughForm.interior X ω.val) x =
      Real.exp (τ x) • RoughForm.interior X ω.val x := by
  rw [flow_def]
  exact mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq _
    (hW.isSmoothForm_interior.contMDiff.mdifferentiable (by simp)) hW.mextDeriv_interior rfl _ hτ

/-- **The flow preserves the Liouville field.** The differential of the time-`t` map of the flow
carries `X y` to `X` at the image of `y`. -/
theorem mfderiv_flow_apply_self (t : ℝ) (y : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hW.flow t) y (X y) = X (hW.flow t y) :=
  mfderiv_globalFlow_apply_self _ hW.isCompleteVectorField t y

/-- The differential of each time-`t` map of the flow is injective. -/
theorem injective_mfderiv_flow (t : ℝ) (x : M) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hW.flow t) x) := by
  rw [← hW.flowOf_eq_flow]
  exact (bijective_mfderiv_flowOf (hW.contMDiff_field.of_le (by simp))
    (hW.isCompleteVectorField.mem_flowDomain t x)).1

/-- The critical points of `f` are rest points of the flow, since the gradient-like field `X`
vanishes there. -/
theorem flow_apply_of_mem_criticalPoints {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (t : ℝ) :
    hW.flow t x = x :=
  (forall_globalFlow_eq_self_iff _ hW.isCompleteVectorField x).2
    (hW.isGradientLike.eq_zero_iff.2 hx) t

/-- A critical point of `f` lies in the stable set of itself under the flow of a Weinstein
structure, since it is a rest point. -/
theorem mem_stableSet_self {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) :
    p ∈ hW.flow.stableSet p :=
  Flow.self_mem_stableSet_iff.2 (hW.flow_apply_of_mem_criticalPoints hp)

/-- The derivative along an orbit of the flow of a function `g`, differentiable at the point
`hW.flow t y` of the orbit, is `dg(X)` at that point. -/
theorem hasDerivAt_comp_flow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    {y : M} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (hW.flow t y)) :
    HasDerivAt (fun s ↦ g (hW.flow s y)) (mvfderiv 𝓘(ℝ, E) g (hW.flow t y) (X (hW.flow t y))) t :=
  Manifold.hasDerivAt_comp_curve (γ := fun s ↦ hW.flow s y) hg (hW.isMIntegralCurve_flow y t)

/-- The function of a Weinstein structure is monotone along every orbit of its flow. -/
theorem monotone_comp_flow (y : M) : Monotone fun t ↦ f (hW.flow t y) :=
  hW.isGradientLike.monotone_comp (hW.isMIntegralCurve_flow y)
    fun _ ↦ hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp) _

/-- The function of a Weinstein structure is strictly increasing along every orbit of its flow
that is not a rest point. -/
theorem strictMono_comp_flow {y : M} (hy : ∃ t, hW.flow t y ≠ y) :
    StrictMono fun t ↦ f (hW.flow t y) := by
  obtain ⟨s, hs⟩ := hy
  -- A critical point on the orbit would be a rest point, and then the whole orbit would be it.
  refine hW.isGradientLike.strictMono_comp (hW.isMIntegralCurve_flow y) fun t ht ↦ hs ?_
  have hfix := hW.flow_apply_of_mem_criticalPoints ht
  rw [Flow.eq_of_fixed_of_mem_orbit hfix ((Flow.mem_orbit_iff _).2 ⟨t, rfl⟩), hfix]

/-- **No other critical point on a stable set.** A point `x ≠ p` of the stable set
of `p` under the flow of a Weinstein structure `(ω, X, f)` is not a critical point of `f`. -/
theorem notMem_criticalPoints_of_mem_stableSet {p x : M} (hx : x ∈ hW.flow.stableSet p)
    (hxp : x ≠ p) : x ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
  hxp (Flow.eq_of_mem_stableSet (hW.flow_apply_of_mem_criticalPoints h) hx)


end IsWeinsteinStructure

end SymplecticGeometry

end
