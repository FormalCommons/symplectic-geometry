/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.OrderedFlow
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Velocity
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Truncations of diffeotopies

For a diffeotopy `φ_t`, `t ∈ [0, 1]`, and a time `T ∈ [0, 1]`, Tau Ceti's initial part
`Φ.initialPart T` (`TauCeti.Diffeotopy.initialPart`) is the truncation `t ↦ φ_{T t}`: it runs
through the motion of `Φ` up to time `T`, at speed `T`, and ends at `φ_T`. Tau Ceti shows that
it commutes with the pointwise operations `trans` and `symm`. This file adds that the truncation
of an ordered flow `ψ^(v 0)_(A 0 t) ∘ ⋯ ∘ ψ^(v (k-1))_(A (k-1) t)` is the ordered flow of the time
functions `t ↦ A i (T t)`, and, by `TauCeti.Diffeotopy.velocity_reparam`, that the velocity of
the truncation at time `t` is `T X_{T t}`, where `X` is the velocity of `Φ`.

The truncations are the initial pieces of a diffeotopy, whose fluxes McDuff–Salamon differentiate
in time in the proofs of Theorem 10.2.5 and Proposition 10.2.12.

## Main results

* `TauCeti.Diffeotopy.initialPart_orderedGlobalFlowDiffeotopy`: truncations of ordered flows.
* `TauCeti.Diffeotopy.velocity_initialPart`, `smoothVelocity_initialPart`: the velocity of the
  truncation is `T X_{T t}`.
* `TauCeti.SmoothForm.timeSlice_initialPart_mem_diffeomorphStabilizer`: the truncations of a
  diffeotopy preserving a form `τ` preserve `τ`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §10.2.
-/

public noncomputable section

open unitInterval
open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

section OrderedFlow

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold J M] [IsManifold J 1 M]
  {n : ℕ∞} [IsManifold J n M]

/-- The truncation at time `T` of the ordered flow of complete fields `v i` along time functions
`A i` is the ordered flow of the same fields along the time functions `t ↦ A i (T t)`. -/
theorem initialPart_orderedGlobalFlowDiffeotopy (hn : 1 ≤ n) {k : ℕ}
    (v : Fin k → (x : M) → TangentSpace J x)
    (hv : ∀ i, CMDiff n (fun y ↦ (⟨y, v i y⟩ : TangentBundle J M)))
    (hc : ∀ i, IsCompleteVectorField (v i)) (A : Fin k → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ n (A i))
    (hA₀ : ∀ i, A i 0 = 0) (T : I) :
    (orderedGlobalFlowDiffeotopy hn v hv hc A hA hA₀).initialPart T =
      orderedGlobalFlowDiffeotopy hn v hv hc (fun i t ↦ A i (T * t))
        (fun i ↦ (hA i).comp (contDiff_const.mul contDiff_id)) (fun i ↦ by simp [hA₀]) :=
  ext fun p ↦ by simp

end OrderedFlow

section Velocity

/-- The velocity of the truncation at time `T` is `T X_{T t}` at time `t`, where `X` is the
velocity of `φ`. -/
theorem velocity_initialPart (Φ : Diffeotopy J n M) (hn : 1 ≤ n) (T t : I) :
    (Φ.initialPart T).velocity t = (T : ℝ) • Φ.velocity (T * t) := by
  rw [initialPart_def, Φ.velocity_reparam hn t (ρ := ⟨(T * ·), contMDiff_mul_left⟩) (r := T)
    (by
      have h := mfderiv_mul_const_one t T
      rw [show (fun s : I ↦ s * T) = (T * ·) from funext fun s ↦ mul_comm s T, mul_comm t T] at h
      rw [ContMDiffMap.coeFn_mk]
      exact h), ContMDiffMap.coeFn_mk]

variable [IsManifold J ∞ M]

/-- `velocity_initialPart` for the smooth vector fields `smoothVelocity`. -/
theorem smoothVelocity_initialPart (Φ : Diffeotopy J ∞ M) (T t : I) :
    (Φ.initialPart T).smoothVelocity t = (T : ℝ) • Φ.smoothVelocity (T * t) := by
  ext y
  rw [coe_smoothVelocity, velocity_initialPart _ (by simp), ContMDiffSection.coe_smul,
    coe_smoothVelocity]

end Velocity

end TauCeti.Diffeotopy

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {τ : SmoothForm J M F k}

/-- If a diffeotopy preserves `τ` at every time, so does each of its truncations. -/
theorem timeSlice_initialPart_mem_diffeomorphStabilizer {Φ : Diffeotopy J ∞ M}
    (hΦ : ∀ t, Φ.timeSlice t ∈ diffeomorphStabilizer τ) (T t : I) :
    (Φ.initialPart T).timeSlice t ∈ diffeomorphStabilizer τ := by
  rw [Diffeotopy.timeSlice_initialPart]
  exact hΦ _

end TauCeti.SmoothForm

end
