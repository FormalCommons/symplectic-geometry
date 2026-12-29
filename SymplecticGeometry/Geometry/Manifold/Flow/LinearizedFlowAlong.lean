/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv

/-!
# Frames along a solution, read through the linearized flow

Let `X` be a jointly `C^n` time-dependent vector field on a boundaryless manifold `M` modelled on a
complete real space `E`, and `γ` a solution defined for all time, with linearized flow
`Φ(t) = dφ_{0,t}(γ 0) : T_(γ 0) M ≃ T_(γ t) M` (Tau Ceti's `TauCeti.linearizedFlowAlong`). For
`m + 1 ≤ n`, the vector `Φ(t) v` is `C^m` in the tangent bundle jointly in the time `t` and the
vector `v` (`TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong_prod`), the smooth counterpart of
Tau Ceti's `TauCeti.continuous_linearizedFlowAlong`, and so in particular in `t` for each fixed
`v` (`TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong`). The proof of
`TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong_prod` adapts that of Tau Ceti's
`TauCeti.continuous_linearizedFlowAlong`: it applies Tau Ceti's
`TauCeti.contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod` and moves the base point from
`φ_{0,t}(γ 0)` to `γ t`.

A frame along `γ` is a family `ψ t : F → T_(γ t) M`, and it is written relative to the linearized
flow as `ψ t = Φ(t) ∘ Ψ t` with `Ψ t = Φ(t)⁻¹ ∘ ψ t : F → T_(γ 0) M = E`. When `E` and `F` are
finite-dimensional, `Ψ` is a `C^m` family of linear maps into the fixed space `E` as soon as each
vector `ψ t v` moves `C^m` in the tangent bundle
(`TauCeti.contDiff_linearizedFlowAlong_symm_comp`). This is the form in which Tau Ceti's
`SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp` takes a frame along a periodic orbit. The
proof applies `Bundle.contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt` to the tangent
bundle, with the isomorphisms `Φ(t)`.

## Main results

* `TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong_prod`: the linearized flow applied to a
  vector is `C^m` into the tangent bundle, jointly in the time and the vector.
* `TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong`: the linearized flow applied to a fixed
  vector is `C^m` into the tangent bundle.
* `TauCeti.contDiff_linearizedFlowAlong_symm_comp`: a frame along a solution, smooth into the
  tangent bundle, is smooth into the fibre at the start of the solution once composed with the
  inverse of the linearized flow.
* `TauCeti.linearizedFlowAlong_add_period_apply`: along a periodic solution of a periodic field,
  the linearized flow over one more period is the linearized flow composed with the derivative of
  the return map. It is Tau Ceti's
  `TauCeti.mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt` read along the solution.
* `TauCeti.linearizedFlowAlong_periodicSolutionLoop_coe_apply`: the linearized flow along the loop
  `TauCeti.periodicSolutionLoop γ` of a periodic solution, read on the real line, is the
  linearized flow along `γ`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (frames along a periodic
  orbit, written relative to its linearized flow).
-/

public section

open scoped Manifold ContDiff
open Bundle Filter Function

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {γ : ℝ → M} (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))

/-- **The linearized flow is `C^m` jointly in time and vector.** Let `X` be jointly `C^n`, with
`m + 1 ≤ n`. The tangent vector `Φ(t) v` at `γ t` is a `C^m` function into the tangent bundle of
the pair `(t, v)` of a time and a tangent vector at `γ 0`. -/
theorem contMDiff_totalSpaceMk_linearizedFlowAlong_prod {m n : ℕ∞} (hmn : m + 1 ≤ n)
    [IsManifold I n M]
    (hXn : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) m
      (fun q : ℝ × E ↦
        TotalSpace.mk' E (γ q.1) (linearizedFlowAlong hX hγ q.1 q.2)) := by
  intro q₀
  have h := contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod hmn hXn q₀.2
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 q₀.1)
  -- The vector `p.2` is read in the tangent space at `γ 0`, which is `E` by definition, so that
  -- `linearizedFlowAlong_apply` sees the linearized flow applied to it.
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun (p : ℝ × TangentSpace I (γ 0)) ↦ ?_)
  dsimp only
  -- The flow carries `γ 0` to `γ t`, so the two tangent vectors have the same base point.
  rw [linearizedFlowAlong_apply,
    timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 p.1]

/-- **The linearized flow is `C^m` along the solution.** Let `X` be jointly `C^n`, with
`m + 1 ≤ n`. For each tangent vector `v` at `γ 0`, the tangent vector `Φ(t) v` at `γ t` is a `C^m`
function of the time `t` into the tangent bundle. -/
theorem contMDiff_totalSpaceMk_linearizedFlowAlong {m n : ℕ∞} (hmn : m + 1 ≤ n)
    [IsManifold I n M]
    (hXn : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (v : TangentSpace I (γ 0)) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) m
      (fun t ↦ TotalSpace.mk' E (γ t) (linearizedFlowAlong hX hγ t v)) :=
  (contMDiff_totalSpaceMk_linearizedFlowAlong_prod hX hγ hmn hXn).comp
    (contMDiff_id.prodMk contMDiff_const)

/-- **A frame along a solution, read through the linearized flow.** Let `X` be a jointly `C^n`
time-dependent vector field on a boundaryless manifold modelled on a finite-dimensional space `E`,
`γ` a solution defined for all time, and `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` its linearized flow. Let
`ψ t : F →L[ℝ] E` be linear maps from a finite-dimensional space, such that for each `v` the
tangent vector `ψ t v` at `γ t` moves `C^m` in the tangent bundle, where `m + 1 ≤ n`. Then
`t ↦ Φ(t)⁻¹ ∘ ψ t`, a family of maps `F →L[ℝ] E` into the tangent space at `γ 0`, is `C^m`. -/
theorem contDiff_linearizedFlowAlong_symm_comp [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m n : ℕ∞}
    (hmn : m + 1 ≤ n) [IsManifold I n M]
    (hXn : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent m fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)) :
    ContDiff (F := F →L[ℝ] E) ℝ m fun t ↦
      (linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap.comp (ψ t) :=
  -- The tangent spaces of `M` are `E` by definition, so `Φ(t)` is an isomorphism from `E`.
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_continuousLinearEquiv_symm_comp_of_contMDiffAt (G := E) (F := E) (IB := I)
      (V := TangentSpace I) (f := γ) (A := fun t ↦ linearizedFlowAlong hX hγ t)
      (fun v ↦ (contMDiff_totalSpaceMk_linearizedFlowAlong hX hγ hmn hXn v).contMDiffAt)
      fun w ↦ (hψ w).contMDiffAt

/-- **The linearized flow along a periodic solution.** If the field `X` and the solution `γ`
have period `T`, then the linearized flow over the time `t + T` is the linearized flow over the
time `t` composed with the derivative `dφ_{0,T}(γ 0)` of the return map:
`Φ(t + T) = Φ(t) ∘ dφ_{0,T}(γ 0)`. -/
theorem linearizedFlowAlong_add_period_apply {T : ℝ} (hper : Periodic X T) (hγT : γ T = γ 0)
    (t : ℝ) (v : TangentSpace I (γ 0)) :
    linearizedFlowAlong hX hγ (t + T) v =
      linearizedFlowAlong hX hγ t (mfderiv I I (timeDependentFlowOf X 0 T) (γ 0) v) := by
  have hfix : IsFixedPt (timeDependentFlowOf X 0 (0 + T)) (γ 0) := by
    rw [zero_add]
    exact (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 T).trans hγT
  have h := mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt hX hper
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 (0 + T)) hfix v t
  have e : timeDependentFlowOf X 0 (0 + T) = timeDependentFlowOf X 0 T := by rw [zero_add]
  rw [e] at h
  exact (linearizedFlowAlong_apply hX hγ (t + T) v).trans
    (h.trans (linearizedFlowAlong_apply hX hγ t _).symm)

/-- **The linearized flow along the loop of a periodic solution.** The loop
`periodicSolutionLoop γ` of a `T`-periodic solution `γ`, read on the real line, is `γ`, so the
linearized flows along the two curves send a vector `v` at their common starting point to the same
vector. -/
theorem linearizedFlowAlong_periodicSolutionLoop_coe_apply {T : ℝ} (γ : periodicSolutions X T)
    (t : ℝ) (v : TangentSpace I (periodicSolutionLoop γ (0 : ℝ))) :
    (linearizedFlowAlong hX (hasMFDerivAt_periodicSolutionLoop_coe γ) t v : E) =
      linearizedFlowAlong hX (mem_periodicSolutions.1 γ.property).1 t v :=
  (linearizedFlowAlong_apply hX _ t v).trans
    ((congrArg (fun y : M ↦ (mfderiv I I (timeDependentFlowOf X 0 t) y v : E))
      (periodicSolutionLoop_coe γ 0)).trans (linearizedFlowAlong_apply hX _ t v).symm)

end TauCeti

end
