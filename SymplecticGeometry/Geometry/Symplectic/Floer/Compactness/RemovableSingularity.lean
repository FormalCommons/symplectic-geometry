/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Limit

/-!
# Removable singularities of the Floer equation

This file collects removal-of-singularity statements for the Floer equation
`∂ₛu - X_{K_s} + J(z, u) (∂ₜu - X_{K_t}) = 0` for maps `u` from an open set of `ℝ × ℝ` into a
manifold `M`, with domain-dependent almost complex structures `J(z, x)` and a Hamiltonian
perturbation `K_s ds + K_t dt`.

* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_forall_ne`: a map `w` that is
  `C¹` on an open set `Ω` and solves the Floer equation at every point of `Ω` except possibly
  `y₀` solves it at `y₀` too, provided the structures and the Hamiltonian vector fields, read in
  the chart at `w y₀`, are continuous.

The proof applies Tau Ceti's
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_tendsto`
(`TauCeti.Geometry.Symplectic.Floer.Manifold.Limit`), by which a limit of solutions of the Floer
equation is a solution, to the constant family `w` along the punctured neighbourhoods of `y₀`.
The continuity of the structures and of the Hamiltonian vector fields in tangent coordinates
comes from `TauCeti.Floer.continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt`
and `TauCeti.SmoothTwoForm.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt`, and
that of the derivative of `w` from `ContMDiffAt.continuousAt_tangentMap`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 8.1 (inhomogeneous equations).
-/

public section

open Filter Manifold Set Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The Floer equation extends across a point.** Let `J(z, x)` be a family, indexed by
`z ∈ ℝ × ℝ`, of almost complex structures on `M`, and `Ks`, `Kt` a Hamiltonian perturbation.
Let `Ω ⊆ ℝ × ℝ` be open, `y₀ ∈ Ω`, and `w` a map that is `C¹` on `Ω`, such that `J` and the
Hamiltonian vector fields of `Ks` and `Kt`, read in the chart of `M` at `w y₀`, are continuous on
`Ω ×ˢ (extChartAt I (w y₀)).target`. If `w` solves the Floer equation at every point of `Ω` other
than `y₀`, then it solves the Floer equation at `y₀` as well. -/
theorem isComplexLinearMap_perturbedMFDeriv_of_forall_ne (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ω : Set (ℝ × ℝ)} {w : ℝ × ℝ → M} {y₀ : ℝ × ℝ} (hΩ : IsOpen Ω) (hy₀ : y₀ ∈ Ω)
    (hJ : ContinuousOn (almostComplexInChartAt I (w y₀) J) (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (w y₀) Ks)
      (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hXt : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (w y₀) Kt)
      (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w Ω)
    (h : ∀ y ∈ Ω, y ≠ y₀ → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
      (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y₀ (w y₀))
      (ω.perturbedMFDeriv Ks Kt w y₀).toLinearMap := by
  have hΩ₀ : Ω ∈ 𝓝 y₀ := hΩ.mem_nhds hy₀
  refine ω.isComplexLinearMap_perturbedMFDeriv_of_tendsto (l := 𝓝[≠] y₀) (u := fun _ ↦ w)
    (z := id) nhdsWithin_le_nhds (fun e ↦ ?_)
    (continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt
      (c := Prod.fst) (γ := Prod.snd) (x₀ := (y₀, w y₀))
      (hJ _ ⟨hy₀, mem_extChartAt_target _⟩) continuousAt_fst continuousAt_snd
      (continuousAt_fst.eventually_mem hΩ₀))
    (ω.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt hΩ₀ hXs)
    (ω.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt hΩ₀ hXt)
    (eventually_nhdsWithin_iff.2 (eventually_of_mem hΩ₀ fun y hy hne ↦ h y hy hne))
  -- The derivative of `w` in the direction `e` is continuous at `y₀`.
  have hc : ContinuousAt (fun y : ℝ × ℝ ↦ (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) y₀ :=
    (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨continuousAt_id, by simpa using continuousAt_const⟩
  exact (ContinuousAt.comp (x := y₀)
    (f := fun y : ℝ × ℝ ↦ (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    ((hw.contMDiffAt hΩ₀).continuousAt_tangentMap (x₀ := ⟨y₀, e⟩) le_rfl) hc).tendsto.mono_left
    nhdsWithin_le_nhds

end TauCeti.SmoothTwoForm

end
