/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Endpoint

/-!
# Invariance of the flux group under symplectic diffeomorphisms

Let `σ` be a closed two-form on a manifold `M` and `Γ_σ = TauCeti.fluxGroup σ` its flux group.
Tau Ceti shows that for a diffeomorphism `f` preserving `σ`, the pull-back along `f⁻¹` maps
`Γ_σ` into itself (`TauCeti.map_symm_mem_fluxGroup`). Since `f⁻¹` preserves `σ` too, and the
pull-backs along `f` and `f⁻¹` are inverse on de Rham cohomology
(`TauCeti.deRhamCohomology.equivOfDiffeomorph`), membership in `Γ_σ` is unchanged by the
pull-back along `f⁻¹`.

## Main results

* `TauCeti.map_symm_mem_fluxGroup_iff`: for `f` preserving `σ`, `(f⁻¹)^* c ∈ Γ_σ ↔ c ∈ Γ_σ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §10.2.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {σ : closedForms J M 2}

/-- **The flux group is invariant under symplectic diffeomorphisms.** For a diffeomorphism `f`
preserving `σ`, a class `c ∈ H¹_dR(M)` lies in the flux group of `σ` exactly when its pull-back
along `f⁻¹` does. -/
theorem map_symm_mem_fluxGroup_iff {f : M ≃ₘ⟮J, J⟯ M}
    (hf : f ∈ SmoothForm.diffeomorphStabilizer σ.val) {c : deRhamCohomology J M 1} :
    deRhamCohomology.map f.symm f.symm.contMDiff 1 c ∈ fluxGroup σ ↔ c ∈ fluxGroup σ := by
  refine ⟨fun h ↦ ?_, map_symm_mem_fluxGroup hf⟩
  have e := (deRhamCohomology.equivOfDiffeomorph f.symm 1).symm_apply_apply c
  rw [deRhamCohomology.equivOfDiffeomorph_symm_apply,
    deRhamCohomology.equivOfDiffeomorph_apply] at e
  rw [← e]
  exact map_symm_mem_fluxGroup (inv_mem hf) h

end TauCeti

end
