/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
import SymplecticGeometry.Geometry.Manifold.DeRham.PeriodicLoop

/-!
# Symplectic vector fields with vanishing periods are Hamiltonian

Let `σ` be a smooth two-form on a finite-dimensional Hausdorff manifold `M` without boundary,
connected or not, and `X` a symplectic vector field of `σ`, so that the one-form `ι_X σ` is
closed. If the integral of `ι_X σ` over `[0, 1]` along every smooth `1`-periodic curve vanishes,
then `X` is the Hamiltonian vector field of a smooth function
(`TauCeti.SmoothTwoForm.exists_isHamiltonianVectorField_of_forall_periodic_pathIntegral_eq_zero`).

By `TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless` the
closed form `ι_X σ` is exact; Tau Ceti's `TauCeti.exists_contMDiff_mextDeriv_eq_of_mem_exactForms`
gives it a smooth primitive `f`, and `ι_X σ = df` says that `X` is a Hamiltonian vector field of
`f` (`TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq`).

The results extend Tau Ceti's file of the same path, in its namespace.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §3.1 (symplectic and Hamiltonian vector fields)
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On a finite-dimensional Hausdorff manifold without boundary, connected or not, a symplectic
vector field `X` of `σ` such that `ι_X σ` has integral zero over `[0, 1]` along every smooth
`1`-periodic curve is the Hamiltonian vector field of a smooth function. -/
theorem exists_isHamiltonianVectorField_of_forall_periodic_pathIntegral_eq_zero
    [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : X ∈ σ.symplecticVectorFields)
    (hper : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → Function.Periodic c 1 →
      pathIntegral (RoughForm.interior X σ.val) c 0 1 = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ σ.IsHamiltonianVectorField f X := by
  have hc : σ.interiorₗ X ∈ closedForms I M 1 :=
    (mem_closedForms I _).2 <| by rw [coe_interiorₗ]; exact mem_symplecticVectorFields_iff.1 hX
  have he : σ.interiorₗ X ∈ exactForms I M 1 :=
    (mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless hc).2
      fun c hc hcp ↦ by
        rw [coe_interiorₗ]
        exact hper c hc hcp
  obtain ⟨f, hf, hdf⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I he
  exact ⟨f, hf, isHamiltonianVectorField_iff_interior_eq.2 (by rw [hdf, coe_interiorₗ])⟩

end TauCeti.SmoothTwoForm

end
