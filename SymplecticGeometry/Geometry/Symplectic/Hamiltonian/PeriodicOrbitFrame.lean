/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame

/-!
# Periodic symplectic frames along periodic Hamiltonian orbits

Let `ω` be a closed nondegenerate two-form on a boundaryless manifold `M`, and `γ` a one-periodic
solution of a one-periodic family `X` of Hamiltonian vector fields of `ω`, with linearized flow
`Φ t = dφ_{0,t}(γ 0)`. This file gives a smooth family `Ψ t` of linear maps from a complex inner
product space `F` to `T_(γ 0) M` such that the frames `Φ t ∘ Ψ t` along `γ` carry `Im ⟪·, ·⟫` to
`ω` and have period one.

The derivative `P` of the time-one map at `γ 0` preserves `ω` at `γ 0`, since `Φ` does
(`TauCeti.SmoothTwoForm.eval₂_linearizedFlowAlong`). Tau Ceti's
`TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one` then gives smooth symplectic frames
`Ψ t` with `P ∘ Ψ (t + 1) = Ψ t`, and `Φ (t + 1) = Φ t ∘ P`
(`TauCeti.linearizedFlowAlong_add_period_apply`) makes `Φ t ∘ Ψ t` one-periodic.

## Main results

* `TauCeti.SmoothTwoForm.exists_contDiff_symplecticFrame_linearizedFlowAlong_add_one`: a smooth
  family `Ψ` of invertible maps such that `Φ t ∘ Ψ t` is a one-periodic symplectic frame along
  `γ`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (trivializations along
  periodic orbits).
-/

public section

open Function
open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}

/-- Along a one-periodic solution `γ` of a one-periodic family `X` of Hamiltonian vector fields
of a closed nondegenerate two-form `ω`, with linearized flow `Φ t = dφ_{0,t}(γ 0)`, there is a
smooth family `Ψ t : F →L[ℝ] T_(γ 0) M` of invertible maps, from a complex inner product space `F`
of the real dimension of `M`, such that the frames `Φ t ∘ Ψ t` along `γ` carry `Im ⟪·, ·⟫` to `ω`
and satisfy `Φ (t + 1) ∘ Ψ (t + 1) = Φ t ∘ Ψ t`. -/
theorem exists_contDiff_symplecticFrame_linearizedFlowAlong_add_one (hω : ω.IsClosed)
    (hωn : ω.IsNondegenerate) {G : ℝ → M → ℝ} (hXG : ∀ t, ω.IsHamiltonianVectorField (G t) (X t))
    (hG : ∀ t, ContMDiff I 𝓘(ℝ) 2 (G t)) (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hγ1 : γ 1 = γ 0) (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ Ψ : ℝ → F →L[ℝ] E, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ (∀ t, (Ψ t).IsInvertible) ∧
      (∀ t v w, ω.eval₂ (γ t) (linearizedFlowAlong hX hγ t (Ψ t v))
        (linearizedFlowAlong hX hγ t (Ψ t w)) = (inner ℂ v w).im) ∧
      ∀ t v, linearizedFlowAlong hX hγ (t + 1) (Ψ (t + 1) v) =
        linearizedFlowAlong hX hγ t (Ψ t v) := by
  let σ : SymplecticForm E := hωn.symplecticFormAt (γ 0)
  have hΦω (t : ℝ) (a b : E) :
      ω.eval₂ (γ t) (linearizedFlowAlong hX hγ t a) (linearizedFlowAlong hX hγ t b) = σ a b :=
    (SmoothTwoForm.eval₂_linearizedFlowAlong hω hXG hG hXs hγ t a b).trans
      (hωn.symplecticFormAt_apply (γ 0) a b).symm
  let P : E →L[ℝ] E := mfderiv I I (timeDependentFlowOf X 0 1) (γ 0)
  have hΦP (t : ℝ) (v : E) :
      linearizedFlowAlong hX hγ (t + 1) v = linearizedFlowAlong hX hγ t (P v) :=
    linearizedFlowAlong_add_period_apply hX hγ hper hγ1 t v
  have hP (u v : E) : σ (P u) (P v) = σ u v := by
    have hΦ1 (w : E) : linearizedFlowAlong hX hγ 1 w = P w := linearizedFlowAlong_apply hX hγ 1 w
    have h := hΦω 1 u v
    rw [hΦ1, hΦ1, hγ1] at h
    exact (hωn.symplecticFormAt_apply (γ 0) (P u) (P v)).trans h
  obtain ⟨Ψ, hΨ, hΨi, hΨσ, hΨP⟩ := σ.exists_contDiff_frame_comp_add_one hF P hP
  refine ⟨Ψ, hΨ, hΨi, fun t v w ↦ by rw [hΦω, hΨσ], fun t v ↦ ?_⟩
  rw [hΦP, ← ContinuousLinearMap.comp_apply P, hΨP]

end SmoothTwoForm

end TauCeti

end
