/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SeamedEndEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Untwist

/-!
# Finite energy at the ends of a Floer half-cylinder

Let `σ` be a symplectic form on a finite-dimensional boundaryless manifold `M`, `H : ℝ → M → ℝ` a
`1`-periodic Hamiltonian whose Hamiltonian vector fields `X_{H t}` (Tau Ceti's sign
`ι(X_{H t}) σ = d(H t)`) are jointly `C²` with a complete suspension, and `J_t` almost complex
structures tamed by `σ`, continuous in the time and the point in every chart. Let `u : ℝ × ℝ → M`
be a `C²` map, `1`-periodic in `t`, that solves Floer's equation
`∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` for `s ≥ s₀`, and whose loops `u (s, ·)` converge uniformly
as `s → ∞` to the loop of a contractible `1`-periodic orbit `x` of `X_H`. Then the Floer energy
density of `u` is integrable on the half-strip `[s₀, ∞) × [0, 1]`
(`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc`).

**The proof.** The untwisted map `v (s, t) = φ_{t, 0} (u (s, t))` of `Limit/Untwist.lean` is `C²`,
pseudoholomorphic for the structures `(dφ_{0, t})⁻¹ J_t dφ_{0, t}`, which `σ` tames and which are
continuous in every chart, satisfies the seam `v (s, 1) = ψ (v (s, 0))` for the return map
`ψ = φ_{1, 0}`, a diffeomorphism that preserves `σ` and fixes `x 0`, and converges to `x 0`
uniformly in `t ∈ [0, 1]`. Its area density is integrable on the half-strip by
`TauCeti.SmoothTwoForm.IsSymplectic.integrableOn_eval₂_mfderiv_Ici_prod_Icc`
(`Limit/SeamedEndEnergy.lean`), and it is the Floer energy density of `u`
(`SymplecticGeometry.Floer.floerEnergyDensity_eq_eval₂_untwist`).

**The negative end.** The same holds on `(-∞, s₀] × [0, 1]` for a map that solves Floer's equation
for `s ≤ s₀` and whose loops converge as `s → -∞`
(`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Iic_prod_Icc`). The proof is the one
above, with the seam read from the top edge, `v (s, 0) = φ_{0, 1} (v (s, 1))`, and
`TauCeti.SmoothTwoForm.IsSymplectic.integrableOn_eval₂_mfderiv_Iic_prod_Icc` in place of the
lemma for the positive end; that lemma reflects the strip by `(s, t) ↦ (-s, 1 - t)`. The reflection
is done after untwisting, where the map is pseudoholomorphic, so that no Hamiltonian has to be
reflected.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.2 (the energy identity for tame almost complex structures)
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1
-/

public section

open Bundle Filter Function MeasureTheory Set Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

open TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I ∞ M] [T2Space M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}

/-- **The Floer energy at the positive end of a Floer half-cylinder converging to an orbit is
finite.** Let `σ` be a symplectic form on a finite-dimensional boundaryless manifold `M`, and
`H : ℝ → M → ℝ` a `1`-periodic Hamiltonian with each `H t` of class `C²`, whose Hamiltonian
vector fields are jointly `C²` with a complete suspension. Let `J_t`, `t ∈ [0, 1]`, be almost
complex structures tamed by `σ` and continuous on `[0, 1] ×` the chart target in the chart at
every point. Let `u : ℝ × ℝ → M` be `C²` with `u (s, t + 1) = u (s, t)`, solving Floer's equation
`∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` at `(s, t)` for `s ≥ s₀` and `t ∈ [0, 1]`, and let its
loops converge as `s → ∞`, uniformly, to the loop of a contractible `1`-periodic orbit `x` of
`X_H`. Then the Floer energy density of `u` for the perturbation `H_t dt` is integrable on
`[s₀, ∞) × [0, 1]`. -/
theorem integrableOn_floerEnergyDensity_Ici_prod_Icc (hσ : σ.IsSymplectic) (hP : Periodic H 1)
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ q : M,
      ContinuousOn (Floer.almostComplexInChartAt I q J) (Icc 0 1 ×ˢ (extChartAt I q).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : M, (hσ.isNondegenerate.symplecticFormAt y).Tames (J t y))
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {s₀ : ℝ}
    (huJ : ∀ s ∈ Ici s₀, ∀ t ∈ Icc (0 : ℝ) 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J t (u (s, t)))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
    (hlim : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 (orbitLoop x).toContinuousMap)) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (Ici s₀ ×ˢ Icc 0 1) := by
  have hX₁ := hX.of_le (m := 1) one_le_two
  set v := untwist σ H u
  set ψ := timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 1 0
  set p := x.val 0
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v := (contMDiff_untwist_iff hc one_le_two hX).2 hu
  -- the return map `ψ = φ_{1, 0}` is a `C²` diffeomorphism, preserves `σ` and fixes `p`
  have hψ : ContMDiff I I 2 ψ :=
    (timeDependentFlowDiffeomorph hc one_le_two hX 1 0).contMDiff.congr
      fun y ↦ (timeDependentFlowDiffeomorph_apply hc one_le_two hX 1 0 y).symm
  have hψp : ψ p = p := timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions hX₁
    (contractiblePeriodicSolutions_subset x.property)
  have hψσ : ∀ᶠ y in 𝓝 p, mpullback I I ψ σ.val y = σ.val y :=
    Eventually.of_forall fun y ↦ by
      rw [hσ.mpullback_timeDependentFlowOf_hamiltonianVectorField hH hc hX₁ 1 0]
  have hint := hσ.integrableOn_eval₂_mfderiv_Ici_prod_Icc hψ hψp hψσ
    (extChartAt_target_mem_nhds p)
    (continuousOn_almostComplexInChartAt_untwistStructure hc hX₁ hJ p)
    (fun t ht y _ ↦ tames_untwistStructure hc hX₁ hσ hH (hJt t ht _)) hv
    (fun s _ ↦ by simpa only [zero_add] using untwist_add_one hc hX₁ hP hu1 (s, 0))
    (fun s hs t ht ↦ (isComplexLinearMap_mfderiv_untwist_iff hc hX₁ J
      (hv.mdifferentiableAt two_ne_zero)).1 (huJ s hs t ht))
    (eventually_forall_untwist_mem hc hX₁ hu.continuous x hlim)
  refine hint.congr_fun (fun z _ ↦ ?_) (measurableSet_Ici.prod measurableSet_Icc)
  exact (floerEnergyDensity_eq_eval₂_untwist hc hX₁ hσ hH (hv.mdifferentiableAt two_ne_zero)).symm


/-- **The Floer energy at the negative end of a Floer half-cylinder converging to an orbit is
finite.** Let `σ` be a symplectic form on a finite-dimensional boundaryless manifold `M`, and
`H : ℝ → M → ℝ` a `1`-periodic Hamiltonian with each `H t` of class `C²`, whose Hamiltonian
vector fields are jointly `C²` with a complete suspension. Let `J_t`, `t ∈ [0, 1]`, be almost
complex structures tamed by `σ` and continuous on `[0, 1] ×` the chart target in the chart at
every point. Let `u : ℝ × ℝ → M` be `C²` with `u (s, t + 1) = u (s, t)`, solving Floer's equation
`∂ₛ u + J_t(u) (∂ₜ u - X_{H t}(u)) = 0` at `(s, t)` for `s ≤ s₀` and `t ∈ [0, 1]`, and let its
loops converge as `s → -∞`, uniformly, to the loop of a contractible `1`-periodic orbit `x` of
`X_H`. Then the Floer energy density of `u` for the perturbation `H_t dt` is integrable on
`(-∞, s₀] × [0, 1]`. -/
theorem integrableOn_floerEnergyDensity_Iic_prod_Icc (hσ : σ.IsSymplectic) (hP : Periodic H 1)
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ q : M,
      ContinuousOn (Floer.almostComplexInChartAt I q J) (Icc 0 1 ×ˢ (extChartAt I q).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : M, (hσ.isNondegenerate.symplecticFormAt y).Tames (J t y))
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hu1 : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {s₀ : ℝ}
    (huJ : ∀ s ∈ Iic s₀, ∀ t ∈ Icc (0 : ℝ) 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J t (u (s, t)))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)).toLinearMap)
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
    (hlim : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 (orbitLoop x).toContinuousMap)) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (Iic s₀ ×ˢ Icc 0 1) := by
  have hX₁ := hX.of_le (m := 1) one_le_two
  set v := untwist σ H u
  set φ := timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t))
  set p := x.val 0
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v := (contMDiff_untwist_iff hc one_le_two hX).2 hu
  -- the time-one map `φ_{0, 1}` is a `C²` diffeomorphism, preserves `σ` and fixes `p`, since it
  -- undoes the return map `φ_{1, 0}`, which fixes `p`
  have hψ : ContMDiff I I 2 (φ 0 1) :=
    (timeDependentFlowDiffeomorph hc one_le_two hX 0 1).contMDiff.congr
      fun y ↦ (timeDependentFlowDiffeomorph_apply hc one_le_two hX 0 1 y).symm
  have hψp : φ 0 1 p = p :=
    (congrArg (φ 0 1) (timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions hX₁
      (contractiblePeriodicSolutions_subset x.property))).symm.trans
      (timeDependentFlowOf_symm hc hX₁ 1 0 p)
  have hψσ : ∀ᶠ y in 𝓝 p, mpullback I I (φ 0 1) σ.val y = σ.val y :=
    Eventually.of_forall fun y ↦ by
      rw [hσ.mpullback_timeDependentFlowOf_hamiltonianVectorField hH hc hX₁ 0 1]
  -- the seam, read from the top edge: `v (s, 0) = φ_{0, 1} (v (s, 1))`
  have hseam : ∀ s ∈ Iic s₀, v (s, 0) = φ 0 1 (v (s, 1)) := fun s _ ↦ by
    have h : v (s, 1) = φ 1 0 (v (s, 0)) := by
      simpa only [zero_add] using untwist_add_one hc hX₁ hP hu1 (s, 0)
    rw [h]
    exact (timeDependentFlowOf_symm hc hX₁ 1 0 _).symm
  have hint := hσ.integrableOn_eval₂_mfderiv_Iic_prod_Icc hψ hψp hψσ
    (extChartAt_target_mem_nhds p)
    (continuousOn_almostComplexInChartAt_untwistStructure hc hX₁ hJ p)
    (fun t ht y _ ↦ tames_untwistStructure hc hX₁ hσ hH (hJt t ht _)) hv hseam
    (fun s hs t ht ↦ (isComplexLinearMap_mfderiv_untwist_iff hc hX₁ J
      (hv.mdifferentiableAt two_ne_zero)).1 (huJ s hs t ht))
    (eventually_forall_untwist_mem hc hX₁ hu.continuous x hlim)
  refine hint.congr_fun (fun z _ ↦ ?_) (measurableSet_Iic.prod measurableSet_Icc)
  exact (floerEnergyDensity_eq_eval₂_untwist hc hX₁ hσ hH (hv.mdifferentiableAt two_ne_zero)).symm

end SymplecticGeometry.Floer
