/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow
import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Time-dependent Hamiltonian flows

For a symplectic form `σ` and `C²` Hamiltonians `H t` whose Hamiltonian vector fields
`X_{H t}` (Tau Ceti's sign `ι(X_{H t}) σ = d(H t)`) are jointly `C¹` with a complete suspension,
every time map `φ_{s, t}` of their time-dependent flow pulls `σ` back to itself
(`TauCeti.SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField`). This
is Tau Ceti's `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_of_isHamiltonianVectorField`,
whose hypotheses that each field is Hamiltonian and that `σ` is closed are discharged here by
symplecticity.

On a closed manifold, for a nondegenerate `σ` and a jointly `C²` Hamiltonian `H` of period `T`,
the Hamiltonian field of `(t, x) ↦ -H (-t) x` is the reversed field `(t, x) ↦ -X_{H (-t)}(x)`
(Tau Ceti's `TauCeti.SmoothTwoForm.hamiltonianVectorField_neg`). So the return maps over one
period of the two flows are inverse to each other, and have the same nondegenerate fixed points:
`isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_neg_comp_neg_iff`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. This is the library's
`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_neg_comp_neg_iff` for the Hamiltonian field.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

/-- **Hamiltonian flows are symplectic.** For a symplectic `σ` and `C²` Hamiltonians `H t` whose
Hamiltonian vector fields are jointly `C¹` with a complete suspension, every time map `φ_{s, t}` of
the time-dependent flow pulls `σ` back to itself. -/
theorem SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (s t : ℝ) :
    mpullback I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t) σ.val =
      σ.val :=
  SmoothTwoForm.mpullback_timeDependentFlowOf_of_isHamiltonianVectorField
    (fun t ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H t))
    hσ.isClosed hH hc hX s t

namespace SmoothTwoForm.IsNondegenerate

/-- **Reversing a periodic Hamiltonian preserves nondegenerate fixed points of the return map.**
On a closed manifold with a nondegenerate two-form `σ`, let `H` be a jointly `C²` Hamiltonian of
period `T`. Then `x` is a nondegenerate fixed point of the time-`T` map, from time `0`, of the
flow of `t ↦ X_{-H (-t)}` exactly when it is one of the time-`T` map of the flow of
`t ↦ X_{H t}`. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_neg_comp_neg_iff
    [CompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry H)) {T : ℝ}
    (hT : Function.Periodic H T) (x : M) :
    IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField fun y ↦ -H (-t) y) 0 T) x ↔
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 T) x := by
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hH
  have hneg : (fun t ↦ σ.hamiltonianVectorField fun y ↦ -H (-t) y) =
      fun t y ↦ -σ.hamiltonianVectorField (H (-t)) y :=
    funext fun t ↦ funext fun y ↦ hamiltonianVectorField_neg (f := H (-t)) y
  rw [hneg]
  exact isNondegenerateFixedPt_timeDependentFlowOf_neg_comp_neg_iff
    (X := fun t ↦ σ.hamiltonianVectorField (H t)) hX
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX)
    (fun t ↦ by simp only [hT t]) x

end SmoothTwoForm.IsNondegenerate

end TauCeti
