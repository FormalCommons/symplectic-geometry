/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Puncture
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.RemovableSingularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import Mathlib.Topology.DiscreteSubset
import SymplecticGeometry.Topology.Algebra.Order.Floor
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit cylinder of a level, filled at its bubbling points, is smooth

Let `σ` be a family of Floer data over the `n`-simplex and `ℓ` a flow line of the simplex. Let
`Z ⊆ ℝ × ℝ` be finite and let `v : ℝ × ℝ → M` have period one in `t`, be `C¹` and solve the Floer
equation along `ℓ` (structures `σ.J (ℓ.curve s)`, Hamiltonian `σ.flowLineHamiltonian ℓ`) off the
points `y` with `(y.1, Int.fract y.2) ∈ Z`, and have an energy density that is integrable over the
strip `ℝ × [0, 1)`. Such a `v` is the limit of the shifted cylinders of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
(`Limit/CylinderBubbling.lean`). On a compact manifold `M`, this file shows that `v` has a limit
at every point, by the removal of singularities for Floer solutions of finite energy, and that
`v`, changed at the translates `z + (0, k)` of the points `z ∈ Z` to its limit at `z`, is a smooth
map of period one in `t` that solves the Floer equation everywhere: the properties that the fields
`cylinderMap_add_one`, `contMDiff_cylinderMap` and `floerOperator_cylinderMap` of
`SymplecticGeometry.Floer.BubblingLimit` ask of the map of a level.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_tendsto_nhdsNE`: `v` has a limit in the punctured neighbourhoods of every point.
* `exists_eqOn_contMDiff_floerOperator_eq_zero`: the filled map is a smooth solution, as above.
* `exists_pos_contMDiffOn_ball_and_isComplexLinearMap_of_tendsto`: the local step of the latter.
  A map that agrees with `v` off the points over `Z`, and is the limit of `v` at a point `y₀`, is
  smooth and solves the equation on a disc about `y₀`.
* `exists_pos_ball_sdiff_subset_and_integrableOn_floerEnergyDensity`: the setup that both proofs
  share, a disc about a point whose other points do not lie over `Z` and on which the energy
  density is integrable.

## Proof

Near any point `y₀`, the points other than `y₀` do not lie over `Z`
(Tau Ceti's `TauCeti.setOf_fract_snd_notMem_mem_codiscrete`). The energy density is periodic
(Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`), so it is integrable on
the strip of height two about `y₀`
(`TauCeti.SmoothTwoForm.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic`), which
contains the unit disc about `y₀` (`Metric.ball_subset_univ_prod_Ioo_sub_add`).
The structures and the Hamiltonian vector fields along `ℓ`, read in charts, are smooth
(`Floer.JHSimplex.contDiffOn_almostComplexInChartAt_flowLine`,
`Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_flowLineHamiltonian`).

* **The limit.** On a small punctured disc about `y₀`, `v` is `C³` by elliptic regularity
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). The data along
  `ℓ` are uniformly tame and bounded (`Floer.JHSimplex.exists_isUniformFloerData_flowLine`), so
  the existence of a limit at a puncture,
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData`
  (`Compactness/Neck/Puncture.lean`), gives the limit at `y₀`.
* **The filling.** `v` tends at `y₀` to the value of the filled map there: by continuity off the
  translates of `Z`, and at a translate from the limit at `(y₀.1, Int.fract y₀.2)` and the
  periodicity of `v` (`SymplecticGeometry.tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd`). So the
  removal of a puncture with a given limit,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_update_and_isComplexLinearMap_of_tendsto`,
  applies on a small disc about `y₀`, and gives smoothness and the equation there, also at the
  points where `v` was already smooth. The equation is passed to the form `floerOperator … = 0`
  by `TauCeti.SmoothTwoForm.floerOperator_toEndomorphism_eq_zero_iff`.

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

omit [I.Boundaryless] in
/-- **A small disc about a point of the limit cylinder.** Let `σ`, `ℓ`, `Z` and `v` be as in
`exists_eqOn_contMDiff_floerOperator_eq_zero`, with `v` of period one in `t` and its energy
density integrable over the strip `ℝ × [0, 1)`. Then every point `y₀` has a disc `B_r(y₀)` about
it on which the energy density of `v` is integrable, and whose points other than `y₀` do not lie
over `Z`. -/
theorem exists_pos_ball_sdiff_subset_and_integrableOn_floerEnergyDensity (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) (Z : Finset (ℝ × ℝ)) {v : ℝ × ℝ → M}
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1)) (y₀ : ℝ × ℝ) :
    ∃ r > 0, ball y₀ r \ {y₀} ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
        (ball y₀ r) := by
  -- The energy density of `v` is integrable on the strip of height two about `y₀`.
  have hint := ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic y₀.2 (fun _ _ ↦ rfl)
    (σ.flowLineHamiltonian_add_one ℓ) hvper hvint
  -- A disc about `y₀` whose other points do not lie over `Z`.
  obtain ⟨r₀, hr₀, hr₀G⟩ :
      ∃ r > 0, ball y₀ r \ {y₀} ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
    have h : ∀ᶠ y in 𝓝[≠] y₀, (y.1, Int.fract y.2) ∉ Z :=
      nhdsNE_le_codiscrete y₀ (TauCeti.setOf_fract_snd_notMem_mem_codiscrete Z)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, fun y hy ↦ h y hy.1 hy.2⟩
  -- Of radius at most `1`, it lies in the strip.
  exact ⟨min r₀ 1, lt_min hr₀ one_pos,
    (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))).trans hr₀G,
    hint.mono_set ((ball_subset_ball (min_le_right _ _)).trans
      (ball_subset_univ_prod_Ioo_sub_add y₀ 1))⟩

/-- **The limit cylinder has a limit at every point.** Let `M` be compact, `e : M → F` an
injective `C¹` map into a normed space, and let `σ`, `ℓ`, `Z` and `v` be as in
`exists_eqOn_contMDiff_floerOperator_eq_zero`. Then `v` has a limit in the punctured
neighbourhoods of every point of the plane. -/
theorem exists_tendsto_nhdsNE [CompactSpace M] (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (y₀ : ℝ × ℝ) :
    ∃ q, Tendsto v (𝓝[≠] y₀) (𝓝 q) := by
  obtain ⟨r, hr, hrG, hint⟩ :=
    exists_pos_ball_sdiff_subset_and_integrableOn_floerEnergyDensity σ ℓ Z hvper hvint y₀
  have hsub (α : M) : (ball y₀ r \ {y₀}) ×ˢ (extChartAt I α).target ⊆
      univ ×ˢ (extChartAt I α).target := prod_mono (subset_univ _) subset_rfl
  have hfl : ∀ y ∈ ball y₀ r \ {y₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap :=
    fun y hy ↦ hvfl y (hrG hy)
  -- On the punctured disc, `v` is `C³` by elliptic regularity.
  have hv3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v (ball y₀ r \ {y₀}) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (ℓ := 3)
      (isOpen_ball.sdiff isClosed_singleton)
      (fun α ↦ (σ.contDiffOn_almostComplexInChartAt_flowLine ℓ 3 α).mono (hsub α))
      (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α ↦ (σ.contDiffOn_hamiltonianVectorFieldInChartAt_flowLineHamiltonian ℓ 3 α).mono
        (hsub α))
      (hv.mono hrG) hfl
  -- The data along `ℓ` are uniformly tame and bounded, so the puncture has a limit.
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_flowLine (P := ℝ) ℓ he
  exact σ.isNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData
    (fun y ↦ he.mdifferentiable one_ne_zero y) he_inj ((hF univ).mono subset_rfl (subset_univ _))
    (mem_univ 0) hr hv3 hfl hint

/-- **The filled limit cylinder is smooth near each point.** Let `σ`, `ℓ`, `Z` and `v` be as in
`exists_eqOn_contMDiff_floerOperator_eq_zero`, and let `v'` agree with `v` at every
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
  obtain ⟨r, hr, hrG, hint⟩ :=
    exists_pos_ball_sdiff_subset_and_integrableOn_floerEnergyDensity σ ℓ Z hvper hvint y₀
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
      (Ks := fun _ _ ↦ 0) (ℓ := ⊤) le_top
      (fun α ↦ (σ.contDiffOn_almostComplexInChartAt_flowLine ℓ ⊤ α).mono (hsub α))
      (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α ↦ (σ.contDiffOn_hamiltonianVectorFieldInChartAt_flowLineHamiltonian ℓ ⊤ α).mono
        (hsub α))
      (hv.mono hrG) (fun z hz ↦ hvfl z (hrG hz)) hint hlim (σ.tames_symplecticFormAt_J _ _)
  refine ⟨r, hr, hsm.congr fun y hy ↦ (heq hy).symm, fun z hz ↦ ?_⟩
  have hev : v' =ᶠ[𝓝 z] update v y₀ (v' y₀) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ (heq hy).symm
  exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ hev (hfl z hz)

/-- **The limit cylinder, filled at its bubbling points, is a smooth Floer cylinder.** Let `M` be
compact, `e : M → F` an injective `C¹` map into a normed space, `σ` a family of Floer data over the
`n`-simplex, `ℓ` a flow line of the simplex and `Z ⊆ ℝ × ℝ` a finite set. Let `v : ℝ × ℝ → M`
have period one in `t`, be `C¹` and solve the Floer equation for the structures `σ.J (ℓ.curve s)`
and the Hamiltonian `σ.flowLineHamiltonian ℓ` at every point `y` with
`(y.1, Int.fract y.2) ∉ Z`, and let its energy density be integrable over the strip
`ℝ × [0, 1)`. Then there is a map `v'` that agrees with `v` off the points over `Z`, has period
one in `t`, is smooth, and solves the Floer equation, in the form `floerOperator … = 0`, at every
point of `ℝ × ℝ`. -/
theorem exists_eqOn_contMDiff_floerOperator_eq_zero [CompactSpace M] (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ v' : ℝ × ℝ → M,
      EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v' ∧
      ∀ z, ω.floerOperator (fun z x ↦ (σ.J (ℓ.curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian ℓ) v' z = 0 := by
  classical
  choose q hq using exists_tendsto_nhdsNE σ ℓ hv hvper hvfl hvint he he_inj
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
      exact tendsto_nhdsNE_of_tendsto_nhdsNE_fract_snd hvper (hq _)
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
