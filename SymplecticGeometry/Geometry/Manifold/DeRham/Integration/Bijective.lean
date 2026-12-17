/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective

/-!
# Integration on the top de Rham cohomology of a closed connected manifold

On a compact, preconnected, boundaryless, Hausdorff oriented manifold of dimension `k`, Tau Ceti
shows that two smooth `k`-forms differ by an exact form exactly when their oriented integrals
agree (`TauCeti.sub_mem_exactForms_iff_integralTopForm_eq`).

In this setting, integration `TauCeti.deRhamCohomology.integral o` on top-degree de Rham
cohomology is injective (`TauCeti.deRhamCohomology.injective_integral`): on a compact manifold
de Rham cohomology is compactly supported de Rham cohomology, where Tau Ceti's
`TauCeti.compactlySupportedDeRhamCohomology.injective_integral` applies. Hence a top-degree class
with nonzero integral spans the top de Rham cohomology
(`TauCeti.deRhamCohomology.span_singleton_eq_top_of_integral_ne_zero`).
On a connected such manifold the top de Rham cohomology is a line, by Tau Ceti's
`TauCeti.finrank_deRhamCohomology_top`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §5.
-/

public section

open scoped ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] {k : ℕ}

/-- On a compact, preconnected, boundaryless, Hausdorff manifold of dimension `k` with an
orientation `o`, integration `H^k_dR(M) → ℝ` is injective: a top-degree de Rham class is
determined by its integral. -/
theorem deRhamCohomology.injective_integral (o : Manifold.Orientation I M (Fin k)) :
    Function.Injective (deRhamCohomology.integral o) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I k).2 a
  obtain ⟨b, rfl⟩ := (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I k).2 b
  rw [deRhamCohomology.integral_toDeRhamCohomology,
    deRhamCohomology.integral_toDeRhamCohomology] at hab
  rw [compactlySupportedDeRhamCohomology.injective_integral o hab]

/-- On a compact, preconnected, boundaryless, Hausdorff manifold of dimension `k` with an
orientation `o`, a top-degree de Rham class with nonzero integral spans `H^k_dR(M)`. -/
theorem deRhamCohomology.span_singleton_eq_top_of_integral_ne_zero
    (o : Manifold.Orientation I M (Fin k)) {c : deRhamCohomology I M k}
    (hc : deRhamCohomology.integral o c ≠ 0) : Submodule.span ℝ {c} = ⊤ := by
  refine eq_top_iff.mpr fun d _ ↦ Submodule.mem_span_singleton.mpr
    ⟨deRhamCohomology.integral o d / deRhamCohomology.integral o c,
      deRhamCohomology.injective_integral o ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]

end TauCeti

end
