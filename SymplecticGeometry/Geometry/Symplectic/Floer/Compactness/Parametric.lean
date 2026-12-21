/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer compactness off bubbling points over converging parameters

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the Floer data `J_p`,
`K_{s,p}`, `K_{t,p}` depend on a parameter `p` of a finite-dimensional normed space `P`, jointly
`C²` in the parameter, the domain point and the chart coordinate near `C × D`, for a compact
window `C` of parameters and a compact window `D` of the domain. This file proves the unrescaled
form of Gromov–Floer compactness off finitely many bubbling points for solutions `uₙ` of the Floer
equation for the data `J_{pₙ}`, `K_{pₙ}` along parameters `pₙ ∈ C` converging to `p₀`, with the
accounting of the energy at the bubbling points. The theorem is
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` of the other declarations named below. It
gives a threshold `δ > 0` chosen before the sequence, a subsequence, a finite set `Z` of bubbling
points with `#Z δ ≤ A`, `C¹` convergence off `Z` to a solution `v` of the equation for the limit
data `J_{p₀}`, `K_{p₀}`, with locally uniform convergence of the energy densities there, and
masses `m z ≥ δ` at the points of `Z`, such that the energies over small discs about `z` converge
to `m z` plus the energy of `v` over the punctured disc.

The bubbling analysis of a sequence of Floer trajectories needs this form on each cylinder, where
the data move with a converging parameter. Tau Ceti proves it for data fixed along the sequence
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`)
and for rescaled discs whose scales tend to zero
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Soft`), whose proof runs over a parameter window.
The proof adapts the proof of the latter, without the rescaling: it applies, over the same family
of data and along the same sequence,

* compactness off finitely many points over a compact parameter window
  (`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`), whose
  threshold serves every parameter of `C`;
* the upgrade of the convergence to `C¹`, with the equation of the limit for the limit data
  (`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`);
* the accounting of the energy at the bubbling points over converging parameters
  (`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`);
* the locally uniform convergence of the energy densities over converging parameters
  (`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points) and Section 8.1 (inhomogeneous equations).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

namespace IsNondegenerate

/-- **Gromov–Floer compactness off bubbling points over converging parameters, with the energy
at the bubbling points.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold
`M`. Let the structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}`,
read in the chart at every point, be jointly `C²` on `W × (extChartAt I α).target` for an open set
`W ⊆ P × (ℝ × ℝ)` containing `C × D`, for a compact window `C` of parameters in a
finite-dimensional normed space `P` and a compact window `D` of the domain, with `J_p(z, x)` tamed
by `ω` for `p ∈ C` and `z ∈ D`. Let `e : M → F` be an injective differentiable map into a normed
space, such as the Whitney embedding, with `c ‖d e v‖² ≤ ω(v, J_p v)` for some `c > 0` and the
pushforwards `d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B`. There is a threshold `δ > 0`
with the following property.

Let `uₙ` be smooth solutions on an open set `Ω ⊆ D` of the Floer equation for `J_{pₙ}` and
`K_{pₙ}`, for parameters `pₙ ∈ C` converging to `p₀`, with integrable energy densities and
energies at most `A`. Then there are a subsequence `φ`, a finite set `Z ⊆ Ω` with `#Z δ ≤ A`, a
map `v` and masses `m` such that, along `φ`,

* energy at least `δ` concentrates at every point of `Z`;
* on `Ω \ Z` the `uₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise in `M`, and
  with the derivatives of their coordinate expressions in every chart;
* `v` is `C¹` on `Ω \ Z` and solves there the Floer equation for the limit data `J_{p₀}`,
  `K_{p₀}`, and its energy density for `K_{p₀}` is integrable over `Ω \ Z`;
* on `Ω \ Z` the energy densities of the `uₙ` for `K_{pₙ}` converge locally uniformly to that of
  `v` for `K_{p₀}`;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies over `B_ε(z)` converge to
  `m z` plus the energy of `v` over the punctured disc `B_ε(z) \ {z}`;
* the energy of `v` over `Ω \ Z` and the masses together are at most `A`.

The threshold depends on the data and the windows, not on the parameters or the solutions. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ n, p n ∈ C) → Tendsto p atTop (𝓝 p₀) →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ n, ∫ y in Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω,
          ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
          (ω.perturbedMFDeriv (Ks p₀) (Kt p₀) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)))
          (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z ≤ A := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset he he_inj hW hC
      hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun Ω p p₀ u A hΩ hΩD hpC hp hu hfl hint hA ↦ ?_⟩
  -- Compactness over the parameter window; the limit of the parameters is `p₀`.
  obtain ⟨φ₁, hφ₁, p₁, hp₁C, hp₁, Z, hZ, hcard, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h1 hΩ hΩD hpC (fun n ↦ (hu n).of_le (by norm_cast)) hfl hint hA
  obtain rfl : p₁ = p₀ := tendsto_nhds_unique hp₁ (hp.comp hφ₁.tendsto_atTop)
  -- The convergence holds in `C¹`, and the limit solves the equation of the limit data.
  have hS : IsOpen (Ω \ ↑Z) := hΩ.sdiff Z.finite_toSet.isClosed
  have he' : ContinuousOn e univ :=
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt).continuousOn
  obtain ⟨hvC1, hdconv, hveq, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      hS isCompact_univ hW (fun q hq ↦ hCDW ⟨hq.1, hΩD hq.2.1⟩) (fun α _ ↦ hJ α) hXs hXt he'
      he_inj.injOn (fun q hq z hz x ↦ hJt q hq z (hΩD hz.1) x) (fun n ↦ hpC (φ₁ n)) hp₁C
      hp₁ (fun n ↦ (hu (φ₁ n)).mono sdiff_subset) (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (φ₁ n) z hz.1)
      (fun y hy ↦ by
        obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS y hy
        obtain ⟨A', hA'⟩ := hbd (closedBall y (r / 2)) (isCompact_closedBall _ _)
          ((closedBall_subset_ball (half_lt_self hr)).trans hrS)
        exact ⟨closedBall y (r / 2), closedBall_mem_nhds y (half_pos hr), A',
          .of_forall fun n z hz ↦ hA' n z hz⟩)
      hv (mapsTo_univ _ _) hconv hpt
  -- The energy is accounted for at the bubbling points.
  obtain ⟨ψ, m, hψ, hintv, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (W := W) isCompact_univ (fun α _ ↦ (hXs α).continuousOn) (fun α _ ↦ (hXt α).continuousOn)
      he' he_inj.injOn hΩ hZ hp₁ (fun z hz ↦ hW.mem_nhds (hCDW ⟨hp₁C, hΩD hz.1⟩))
      (fun n z hz x ↦ hJt _ (hpC _) z (hΩD hz) x)
      (fun n ↦ (hu (φ₁ n)).mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ hfl (φ₁ n)) (fun n ↦ hint (φ₁ n)) (fun n ↦ hA (φ₁ n)) hconc hvC1
      (mapsTo_univ _ _) hconv hdconv
  -- The energy densities converge locally uniformly off the bubbling points.
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric isCompact_univ
    (fun α _ ↦ (hXs α).continuousOn) (fun α _ ↦ (hXt α).continuousOn) he' he_inj.injOn hS
    (hp.comp hφ₁.tendsto_atTop) (fun z hz ↦ hW.mem_nhds (hCDW ⟨hp₁C, hΩD hz.1⟩))
    (fun n ↦ ((hu (φ₁ n)).mono sdiff_subset).mdifferentiableOn (by simp))
    (fun _ ↦ mapsTo_univ _ _) hvC1 (mapsTo_univ _ _) hconv hdconv
  exact ⟨φ₁ ∘ ψ, Z, v, m, hφ₁.comp hψ, hZ, hcard, hconcψ, hvC1,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α (mem_univ α)).comp_tendsto hψ.tendsto_atTop, hveq, hintv,
    hdens.comp_tendsto hψ.tendsto_atTop, hδm, hm, hmE⟩

end IsNondegenerate

end TauCeti.SmoothTwoForm

end
