/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit

/-!
# Points that do not bubble in the limit of a sphere component

For the limit `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of the readings `u k` of sphere
components in one chart, and the limit `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`
of a sphere component in both charts of the Riemann sphere, this file gives two facts used to
show that a component does not bubble at its node and that its values there converge.

## Main results

* `SymplecticGeometry.Floer.ChartBubbleTreeLimit.notMem_Z_of_setIntegral_le`: a point of the disc
  of radius `ρ` near which the energies of the `u k` stay at most `c < δ` is not a bubbling
  point, since every bubbling point there carries a mass at least `δ`.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_infty`: when the
  centre of the chart at `∞` is not a bubbling point, the values at `∞` of the reparametrized
  spheres converge to the value at `∞` of the limit sphere.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]

namespace ChartBubbleTreeLimit

variable {J : SmoothAlmostComplexStructure I M} {e : M → F} {δ η : ℝ} {u : ℕ → ℝ × ℝ → M}
  {w : ℂ → M} {ρ : ℝ} (L : ChartBubbleTreeLimit ω J e δ η u w ρ)

omit [FiniteDimensional ℝ E] in
/-- **A point with little energy near it does not bubble.** Let `z` lie in the disc of radius `ρ`
and `s > 0`. If, for all large `k`, the energy density of `u k` (for the zero Hamiltonians) is
nonnegative and integrable on `ball z s` with integral at most `c`, where `c < δ`, and the energy
density of the limit `L.v₀` is nonnegative on the punctured ball `ball z s \ {z}`, then `z` is not
a bubbling point of `L`. -/
theorem notMem_Z_of_setIntegral_le {z : ℝ × ℝ}
    (hz : z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ) {s c : ℝ} (hs : 0 < s) (hc : c < δ)
    (hu : ∀ᶠ k in atTop,
      (∀ y ∈ ball z s, 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k)) (ball z s) ∧
      ∫ y in ball z s, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y ≤ c)
    (hv : ∀ y ∈ ball z s \ {z}, 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) L.v₀ y) :
    z ∉ L.Z := by
  intro hZ
  obtain ⟨ε, hε, hεs⟩ :=
    ((L.tendsto_setIntegral_ball z hZ hz).and (Ioo_mem_nhdsGT hs)).exists
  have hsub : ball z ε ⊆ ball z s := ball_subset_ball hεs.2.le
  have hle : ∀ᶠ k in atTop,
      ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y ≤ c :=
    hu.mono fun k ⟨hnn, hint, hlec⟩ ↦
      (setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_ball).2 (.of_forall hnn))
        (.of_forall hsub)).trans hlec
  have hlim := le_of_tendsto hε hle
  have hnn : 0 ≤ ∫ y in ball z ε \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) L.v₀ y :=
    setIntegral_nonneg (measurableSet_ball.diff (measurableSet_singleton z))
      fun y hy ↦ hv y ⟨hsub hy.1, hy.2⟩
  linarith [L.le_mass z hZ hz]

end ChartBubbleTreeLimit

namespace Trajectory.SphereBubbleTreeLimit

variable {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  (L : SphereBubbleTreeLimit e δ η x v g)

/-- **The values at `∞` converge when `∞` does not bubble.** If the centre `0` of the chart
`invChart.symm` at `∞` is not a bubbling point of `L.atInfty`, then the values at `∞` of the
spheres `(x k).sphereMap (v k).property ∘ g k` converge to the value `L.w₀ ∞` of the limit
sphere. -/
theorem tendsto_sphereMap_infty (h0 : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k ∞)) atTop (𝓝 (L.w₀ ∞)) := by
  have hmem : (0 : ℝ × ℝ) ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑L.atInfty.Z :=
    ⟨by simp, h0⟩
  have hlim := L.atInfty.tendstoLocallyC1On.tendsto_apply 0 hmem
  rw [← L.atInfty.apply_eq 0 hmem] at hlim
  simpa [invChart_symm_zero] using hlim

end Trajectory.SphereBubbleTreeLimit

end SymplecticGeometry.Floer

end
