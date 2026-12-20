/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow

/-!
# Time-dependent Hamiltonian flows are symplectic

For a symplectic form `σ` and `C²` Hamiltonians `H t` whose Hamiltonian vector fields
`X_{H t}` (Tau Ceti's sign `ι(X_{H t}) σ = d(H t)`) are jointly `C¹` with a complete suspension,
every time map `φ_{s, t}` of their time-dependent flow pulls `σ` back to itself
(`TauCeti.SmoothTwoForm.IsSymplectic.mpullback_timeDependentFlowOf_hamiltonianVectorField`). This
is Tau Ceti's `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_of_isHamiltonianVectorField`,
whose hypotheses that each field is Hamiltonian and that `σ` is closed are discharged here by
symplecticity.

## References

* [D. McDuff and D. Salamon, *Introduction to symplectic topology*][McDuffSalamon2017],
  §3.1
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

end TauCeti
