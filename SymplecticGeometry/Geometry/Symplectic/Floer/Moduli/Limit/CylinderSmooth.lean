/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.RemovableSingularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Topology.Algebra.Order.Floor
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit cylinder of a level, filled at its bubbling points, is smooth

Let `σ` be a family of Floer data over the `n`-simplex and `ℓ` a flow line of the simplex. Let
`Z ⊆ ℝ × ℝ` be finite and let `v : ℝ × ℝ → M` have period one in `t`, be `C¹` and solve the Floer
equation along `ℓ` (structures `σ.J (ℓ.curve s)`, Hamiltonian `σ.flowLineHamiltonian ℓ`) off the
points `y` with `(y.1, Int.fract y.2) ∈ Z`, and have an energy density that is integrable over the
strip `ℝ × [0, 1)`. Such a `v` is the limit of the shifted cylinders of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
(`Limit/CylinderBubbling.lean`). If `v` has a limit at every point of `Z`, as the attachment
theorem of `Limit/CylinderBubbleTree/Attachment.lean` provides, then `v`, changed at the translates
`z + (0, k)` of the points `z ∈ Z` to its limit at `z`, is a smooth map of period one in `t` that
solves the Floer equation everywhere: the properties that the fields `cylinderMap_add_one`,
`contMDiff_cylinderMap` and `floerOperator_cylinderMap` of `SymplecticGeometry.Floer.BubblingLimit`
ask of the map of a level.

## Main results

* `exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto`, in the namespace
  `SymplecticGeometry.Floer.Trajectory`: the statement above.
* `exists_pos_contMDiffOn_ball_and_isComplexLinearMap_of_tendsto`: its local step. A map that
  agrees with `v` off the points over `Z`, and is the limit of `v` at a point `y₀`, is smooth and
  solves the equation on a disc about `y₀`.

## Proof

Near any point `y₀`, the points other than `y₀` do not lie over `Z`
(`SymplecticGeometry.eventually_nhdsNE_fract_snd_notMem`), and `v` tends at `y₀` to the value of the
filled map there: by continuity off the translates of `Z`, and at a translate from the limit at
`(y₀.1, Int.fract y₀.2)` and the periodicity of `v`
(`SymplecticGeometry.tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd`). The energy density is periodic
(Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`), so it is integrable on
every strip of height two (`TauCeti.integrableOn_prod_Ico_iff_of_periodic`,
`TauCeti.integrableOn_prod_Ico_sub_add_of_periodic`). The structures and the Hamiltonian vector
fields along `ℓ`, read in charts, are smooth
(`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`,
`Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp`). So the removal of a
puncture with a given limit,
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_update_and_isComplexLinearMap_of_tendsto`,
applies on a small disc about `y₀`, and gives smoothness and the equation there, also at the points
where `v` was already smooth. The equation is passed to the form `floerOperator … = 0` by
`TauCeti.SmoothTwoForm.floerOperator_toEndomorphism_eq_zero_iff`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 8.1 (inhomogeneous equations).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {n : ℕ}

/-- **The filled limit cylinder is smooth near each point.** Let `σ`, `ℓ`, `Z` and `v` be as in
`exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto`, and let `v'` agree with `v` at every
point `y` with `(y.1, Int.fract y.2) ∉ Z`. If `v` tends to `v' y₀` in the punctured neighbourhoods
of a point `y₀`, then on some disc about `y₀` the map `v'` is smooth and solves the Floer equation
for the structures `σ.J (ℓ.curve s)` and the Hamiltonian `σ.flowLineHamiltonian ℓ`. -/
theorem exists_pos_contMDiffOn_ball_and_isComplexLinearMap_of_tendsto (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) {Z : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hv'v : EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}) {y₀ : ℝ × ℝ}
    (hlim : Tendsto v (𝓝[≠] y₀) (𝓝 (v' y₀))) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v' (ball y₀ r) ∧
      ∀ z ∈ ball y₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J (ℓ.curve z.1)).almostComplexStructureAt (v' z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v' z).toLinearMap := by
  set G := {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  -- The structures and the Hamiltonian vector fields along `ℓ`, read in charts, are smooth.
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ (ℓ.curve z.1 : Fin n → ℝ)) := by
    simp only [SimplexFlowLine.coe_curve_apply]
    exact ℓ.contDiff.comp contDiff_fst
  have hJ (α : M) := σ.contDiffOn_almostComplexInChartAt_J_comp
    (g := fun z : ℝ × ℝ ↦ ℓ.curve z.1) (hg.contDiffOn (s := univ)) α
  have hXt (α : M) : ContDiffOn ℝ (⊤ : ℕ∞)
      (ω.hamiltonianVectorFieldInChartAt α (σ.flowLineHamiltonian ℓ))
      (univ ×ˢ (extChartAt I α).target) := by
    rw [JHSimplex.flowLineHamiltonian_def]
    exact σ.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp hg.contDiffOn
      contDiff_snd.contDiffOn α
  -- The energy density of `v` is integrable on the strip of height two about `y₀`.
  have hfper := ω.floerEnergyDensity_add_one_of_periodic (Ks := fun _ _ ↦ 0) (fun _ _ ↦ rfl)
    (σ.flowLineHamiltonian_add_one ℓ) hvper
  have hint : IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico (y₀.2 - 1) (y₀.2 + 1)) :=
    integrableOn_prod_Ico_sub_add_of_periodic (μ := volume) hfper
      ((integrableOn_prod_Ico_iff_of_periodic one_pos hfper y₀.2).2 hvint)
  have hball {r : ℝ} (hr : r ≤ 1) : ball y₀ r ⊆ univ ×ˢ Ico (y₀.2 - 1) (y₀.2 + 1) := by
    intro y hy
    have h := (mem_ball.1 hy).trans_le hr
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at h
    exact ⟨mem_univ _, by linarith, by linarith⟩
  -- A disc of radius at most `1` about `y₀` whose other points do not lie over `Z`.
  obtain ⟨r₀, hr₀, hr₀G⟩ : ∃ r > 0, ball y₀ r \ {y₀} ⊆ G := by
    have h := eventually_nhdsNE_fract_snd_notMem Z y₀
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, fun y hy ↦ h y hy.1 hy.2⟩
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hrG : ball y₀ r \ {y₀} ⊆ G :=
    (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))).trans hr₀G
  have heq : EqOn (update v y₀ (v' y₀)) v' (ball y₀ r) := by
    intro y hy
    by_cases h : y = y₀
    · rw [h, update_self]
    · rw [update_of_ne h, hv'v (hrG ⟨hy, h⟩)]
  have hsub (α : M) : ball y₀ r ×ˢ (extChartAt I α).target ⊆ univ ×ˢ (extChartAt I α).target :=
    prod_mono (subset_univ _) subset_rfl
  -- The removal of the puncture `y₀` with the given limit.
  obtain ⟨hsm, hfl⟩ :=
    σ.isNondegenerate.contMDiffOn_update_and_isComplexLinearMap_of_tendsto
      (Ks := fun _ _ ↦ 0) (ℓ := ⊤) le_top (fun α ↦ (hJ α).mono (hsub α))
      (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α ↦ (hXt α).mono (hsub α)) (hv.mono hrG) (fun z hz ↦ hvfl z (hrG hz))
      (hint.mono_set (hball (min_le_right _ _))) hlim
      (σ.tames_symplecticFormAt_J _ _)
  refine ⟨r, hr, hsm.congr fun y hy ↦ (heq hy).symm, fun z hz ↦ ?_⟩
  have hev : v' =ᶠ[𝓝 z] update v y₀ (v' y₀) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ (heq hy).symm
  exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ hev (hfl z hz)

/-- **The limit cylinder, filled at its bubbling points, is a smooth Floer cylinder.** Let `σ` be
a family of Floer data over the `n`-simplex, `ℓ` a flow line of the simplex and `Z ⊆ ℝ × ℝ` a
finite set. Let `v : ℝ × ℝ → M` have period one in `t`, be `C¹` and solve the Floer equation for
the structures `σ.J (ℓ.curve s)` and the Hamiltonian `σ.flowLineHamiltonian ℓ` at every point
`y` with `(y.1, Int.fract y.2) ∉ Z`, and let its energy density be integrable over the strip
`ℝ × [0, 1)`. If `v` has a limit at every point of `Z`, then there is a map `v'` that agrees with
`v` off the points over `Z`, has period one in `t`, is smooth, and solves the Floer equation, in the
form `floerOperator … = 0`, at every point of `ℝ × ℝ`. -/
theorem exists_eqOn_contMDiff_floerOperator_eq_zero_of_tendsto (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hlim : ∀ z ∈ Z, ∃ q, Tendsto v (𝓝[≠] z) (𝓝 q)) :
    ∃ v' : ℝ × ℝ → M,
      EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v' ∧
      ∀ z, ω.floerOperator (fun z x ↦ (σ.J (ℓ.curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian ℓ) v' z = 0 := by
  classical
  have : Nonempty M := ⟨v 0⟩
  choose! q hq using hlim
  -- The filled map: the limit at `(y.1, fract y.2)` over `Z`, and `v` elsewhere.
  set v' : ℝ × ℝ → M := fun y ↦
    if (y.1, Int.fract y.2) ∈ Z then q (y.1, Int.fract y.2) else v y with hv'
  have hv'v : EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦ by
    have hy' : (y.1, Int.fract y.2) ∉ Z := hy
    simp only [hv', hy', ite_false]
  -- `v` tends at every point to the filled map's value there.
  have hlimv (y₀ : ℝ × ℝ) : Tendsto v (𝓝[≠] y₀) (𝓝 (v' y₀)) := by
    by_cases hz : (y₀.1, Int.fract y₀.2) ∈ Z
    · have hv'y₀ : v' y₀ = q (y₀.1, Int.fract y₀.2) := by
        simp only [hv', hz, ite_true]
      rw [hv'y₀]
      exact tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd hvper (hq _ hz)
    · rw [hv'v hz]
      exact (hv.continuousOn.continuousAt
        ((isOpen_setOf_fract_snd_notMem Z).mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have hloc (y₀ : ℝ × ℝ) := exists_pos_contMDiffOn_ball_and_isComplexLinearMap_of_tendsto σ ℓ hv
    hvper hvfl hvint hv'v (hlimv y₀)
  refine ⟨v', hv'v, fun s t ↦ ?_, fun y ↦ ?_, fun z ↦ ?_⟩
  · simp only [hv', Int.fract_add_one, hvper]
  · obtain ⟨r, hr, hsm, -⟩ := hloc y
    exact hsm.contMDiffAt (ball_mem_nhds y hr)
  · obtain ⟨r, hr, hsm, hfl⟩ := hloc z
    rw [SmoothTwoForm.floerOperator_toEndomorphism_eq_zero_iff ω (fun w ↦ σ.J (ℓ.curve w.1)) _ _
      ((hsm.contMDiffAt (ball_mem_nhds z hr)).mdifferentiableAt (by simp))]
    exact hfl z (mem_ball_self hr)

end SymplecticGeometry.Floer.Trajectory

end
