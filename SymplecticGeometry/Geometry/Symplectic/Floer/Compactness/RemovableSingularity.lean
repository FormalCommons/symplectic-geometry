/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Removable singularities of the Floer equation

This file collects removal-of-singularity statements for the Floer equation
`∂ₛu - X_{K_s} + J(z, u) (∂ₜu - X_{K_t}) = 0` for maps `u` from an open set of `ℝ × ℝ` into a
manifold `M`, with domain-dependent almost complex structures `J(z, x)` and a Hamiltonian
perturbation `K_s ds + K_t dt`.

* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_forall_ne`: a map that is `C¹`
  on an open set `Ω` and solves the Floer equation at every point of `Ω` except possibly `y₀`
  solves it at `y₀` too, provided the structures and the Hamiltonian vector fields, read in the
  charts of `M`, are continuous. In the chart at the value of the map at `y₀` the equation
  compares two functions of the domain point that are continuous at `y₀` and agree on a
  punctured neighbourhood of it.

The proof adapts Tau Ceti's proof of the case of zero perturbation and a fixed structure,
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`). It reads the Floer equation in the
chart by Tau Ceti's
`isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub`, in the
namespace `TauCeti.SmoothTwoForm`, and gets the continuity of the structures and of the
Hamiltonian vector fields in the chart from the hypotheses.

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
`z ∈ ℝ × ℝ`, of almost complex structures on `M`, and `Ks`, `Kt` a Hamiltonian perturbation,
such that `J` and the Hamiltonian vector fields of `Ks` and `Kt`, read in each chart of `M`, are
continuous on `Ω ×ˢ (extChartAt I α).target` for an open set `Ω ⊆ ℝ × ℝ`. If `w` is `C¹` on `Ω`
and solves the Floer equation at every point of `Ω` other than `y₀ ∈ Ω`, then it solves the Floer
equation at `y₀` as well. -/
theorem isComplexLinearMap_perturbedMFDeriv_of_forall_ne (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ω : Set (ℝ × ℝ)} {w : ℝ × ℝ → M} (hΩ : IsOpen Ω)
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α J) (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w Ω) {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ Ω)
    (h : ∀ y ∈ Ω, y ≠ y₀ → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
      (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y₀ (w y₀))
      (ω.perturbedMFDeriv Ks Kt w y₀).toLinearMap := by
  set α := w y₀
  set φ := extChartAt I α
  set U : Set (ℝ × ℝ) := Ω ∩ w ⁻¹' φ.source
  have hU : IsOpen U := hw.continuousOn.isOpen_inter_preimage hΩ (isOpen_extChartAt_source α)
  have hy₀U : y₀ ∈ U := ⟨hy₀, mem_extChartAt_source α⟩
  have hv : ContDiffOn ℝ 1 (φ ∘ w) U :=
    (hw.mono inter_subset_left).contDiffOn_extChartAt_comp fun _ hy ↦ hy.2
  have hdv : ContinuousOn (fderiv ℝ (φ ∘ w)) U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  -- The point `(y, φ (w y))` at which the data are read stays in `Ω ×ˢ φ.target`.
  have hp : ContinuousOn (fun y ↦ (y, φ (w y))) U := continuousOn_id.prodMk hv.continuousOn
  have hpU : MapsTo (fun y ↦ (y, φ (w y))) U (Ω ×ˢ φ.target) :=
    fun y hy ↦ ⟨hy.1, φ.map_source hy.2⟩
  -- The equation at `y ∈ U` in the chart: `∂ₜv - X_{K_t} = J (∂ₛv - X_{K_s})`.
  have hiff (y : ℝ × ℝ) (hy : y ∈ U) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
          (ω.perturbedMFDeriv Ks Kt w y).toLinearMap ↔
        fderiv ℝ (φ ∘ w) y stdComplexLineImag -
            ω.hamiltonianVectorFieldInChartAt α Kt (y, φ (w y)) =
          almostComplexInChartAt I α J (y, φ (w y))
            (fderiv ℝ (φ ∘ w) y stdComplexLineReal -
              ω.hamiltonianVectorFieldInChartAt α Ks (y, φ (w y))) :=
    ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
      (((hw.mono inter_subset_left).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (hU.mem_nhds hy)) hy.2
  -- Both sides are continuous on `U` and agree off `y₀`, hence at `y₀`.
  have hcont₁ : ContinuousAt (fun y ↦ fderiv ℝ (φ ∘ w) y stdComplexLineImag -
      ω.hamiltonianVectorFieldInChartAt α Kt (y, φ (w y))) y₀ :=
    (((hdv.clm_apply continuousOn_const).sub ((hXt α).comp hp hpU))).continuousAt
      (hU.mem_nhds hy₀U)
  have hcont₂ : ContinuousAt (fun y ↦ almostComplexInChartAt I α J (y, φ (w y))
      (fderiv ℝ (φ ∘ w) y stdComplexLineReal -
        ω.hamiltonianVectorFieldInChartAt α Ks (y, φ (w y)))) y₀ :=
    (((hJ α).comp hp hpU).clm_apply ((hdv.clm_apply continuousOn_const).sub
      ((hXs α).comp hp hpU))).continuousAt (hU.mem_nhds hy₀U)
  have hev : (fun y ↦ fderiv ℝ (φ ∘ w) y stdComplexLineImag -
        ω.hamiltonianVectorFieldInChartAt α Kt (y, φ (w y))) =ᶠ[𝓝[≠] y₀]
      fun y ↦ almostComplexInChartAt I α J (y, φ (w y))
        (fderiv ℝ (φ ∘ w) y stdComplexLineReal -
          ω.hamiltonianVectorFieldInChartAt α Ks (y, φ (w y))) := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hy₀U), self_mem_nhdsWithin] with y hy hne
    exact (hiff y hy).1 (h y hy.1 hne)
  exact (hiff y₀ hy₀U).2 (tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm))

end TauCeti.SmoothTwoForm

end
