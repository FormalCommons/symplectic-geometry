/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderIntegrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EnergyOn
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationLimit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

/-!
# The cylinder energies of a sequence of trajectories with a chain of levels

Let `x ν` be Floer trajectories with levels `j : Fin N`: the level `j` sits on the cylinder
`c ν j` of `x ν` at the shift `τ ν j`. Suppose that, in the limit, no energy is left outside the
windows `[τ ν j - R, τ ν j + R]` of the levels, and that on the level `j` the energy densities of
the shifted cylinders converge to that of a limit cylinder `v j`, locally uniformly off the
translates of a finite set `Z j` of bubbling points, each `z ∈ Z j` carrying a mass `m j z`. If two
levels on one cylinder drift apart, then the sum of the energies of the cylinders of `x ν` tends to
the sum over the levels of the energy of `v j` over the strip `ℝ × [0, 1)` and of the masses of its
bubbling points.

The separation of the levels cannot be dropped: two levels on the same cylinder at the same shift,
with the same limit, would count the energy of that cylinder twice.

## Main results

* `SymplecticGeometry.Floer.Trajectory.sum_setIntegral_floerEnergyDensity_le_energyOn`: the
  cylinder part of the energy over a region is at most the energy over that region.
* `SymplecticGeometry.Floer.Trajectory.sum_cylinderEnergy_eq_sum_add_sum`: if the windows of the
  levels on each cylinder are disjoint, the energies of the cylinders split into those of the
  windows and that of the rest.
* `SymplecticGeometry.Floer.Trajectory.tendsto_sum_cylinderEnergy_of_chain`: the convergence
  above.

## Proof

Fix `R` beyond the bubbling points. Once the windows of the levels on each cylinder are disjoint,
the energy of the cylinders is the sum of their energies over the windows and over the rest. Over
the rest it is small, by the hypothesis that no energy is lost. Over the window of the level `j`,
after the shift (Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_comp_add_right`), it tends
to the energy of `v j` over `[-R, R] × [0, 1)` plus the masses of `Z j`, by
`MeasureTheory.tendsto_setIntegral_Icc_prod_Icc_of_periodic`, the densities being of period one
in `t` (Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`). Last,
`R → ∞`, by the integrability of the density of `v j` over the strip. The computation of the shift
follows that of
`Trajectory.integrableOn_floerEnergyDensity_cylinderMap_comp_add_and_setIntegral_le_energy`
(`Limit/CylinderBubbling.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 and the proof of Theorem 5.3.1, on how the energy passes to the limit.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The cylinder part of the energy over a region is at most that energy.** The sum over the
cylinders `i` of the integrals over `S i × [0, 1]` of their energy densities is at most
`x.energyOn S`, since the energies of the sphere components are nonnegative. -/
theorem sum_setIntegral_floerEnergyDensity_le_energyOn (x : Trajectory σ γx γy β)
    (S : Fin (x.domain.length + 1) → Set ℝ) :
    ∑ i, ∫ z in S i ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) z ≤ x.energyOn S := by
  rw [energyOn_def]
  exact le_add_of_nonneg_right
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv)

/-- The energy of a cylinder of a trajectory over the window `[c - R, c + R] × [0, 1]` is that of
the cylinder shifted by `c` over `[-R, R] × [0, 1]`. -/
theorem setIntegral_floerEnergyDensity_cylinderMap_comp_add (x : Trajectory σ γx γy β)
    (i : Fin (x.domain.length + 1)) (c R : ℝ) :
    ∫ w in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
        (fun w ↦ x.cylinderMap i (c + w.1, w.2)) w =
      ∫ w in Icc (c - R) (c + R) ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) w := by
  have hshift (w : ℝ × ℝ) : (c + w.1, w.2) = w + (c, 0) := by
    ext <;> simp [add_comm]
  have hf : ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian (x.flowLine i) (c + w.1, w.2))
      (fun w ↦ x.cylinderMap i (c + w.1, w.2)) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i) ∘ (· + (c, 0)) := by
    funext w
    simp only [hshift, comp_apply]
    exact ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) _ _ (c, 0) w
  have hS : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (Icc (c - R) (c + R) ×ˢ Icc (0 : ℝ) 1) =
      Icc (-R) R ×ˢ Icc 0 1 := by
    ext w
    simp only [mem_preimage, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add, add_zero]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h₃⟩
  rw [hf, ← hS, comp_def,
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (c, 0)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (c, 0))]

variable [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- **The energies of the cylinders split along disjoint windows.** Let levels `l : Fin N` sit on
the cylinders `c l` of a trajectory at the shifts `τ l`, and suppose that any two of them on one
cylinder are more than `2 R` apart. Then the sum of the energies of the cylinders is the sum over
the levels of the energies of their windows `[τ l - R, τ l + R] × [0, 1]`, plus the sum over the
cylinders `i` of their energies over the set of `s` at distance more than `R` from every level on
`i`. -/
theorem sum_cylinderEnergy_eq_sum_add_sum (hω : ω.IsClosed) (x : Trajectory σ γx γy β) {N : ℕ}
    (c : Fin N → Fin (x.domain.length + 1)) (τ : Fin N → ℝ) (R : ℝ)
    (hsep : ∀ j l, j ≠ l → c j = c l → 2 * R < |τ j - τ l|) :
    ∑ i, x.cylinderEnergy i =
      ∑ l, (∫ w in Icc (τ l - R) (τ l + R) ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine (c l))) (x.cylinderMap (c l)) w) +
        ∑ i, ∫ w in {s | ∀ l, c l = i → R < |s - τ l|} ×ˢ Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
            (x.cylinderMap i) w := by
  classical
  have hwin (s τ' : ℝ) : s ∈ Icc (τ' - R) (τ' + R) ↔ |s - τ'| ≤ R := by
    rw [← Real.closedBall_eq_Icc, mem_closedBall, Real.dist_eq]
  have hcyl (i : Fin (x.domain.length + 1)) : x.cylinderEnergy i =
      ∑ l with c l = i, (∫ w in Icc (τ l - R) (τ l + R) ×ˢ Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
            (x.cylinderMap i) w) +
        ∫ w in {s | ∀ l, c l = i → R < |s - τ l|} ×ˢ Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
            (x.cylinderMap i) w := by
    have hint := x.integrableOn_floerEnergyDensity_cylinderMap hω i
    set t : Fin N → Set (ℝ × ℝ) := fun l ↦ Icc (τ l - R) (τ l + R) ×ˢ Icc (0 : ℝ) 1
    have hC : {s | ∀ l, c l = i → R < |s - τ l|} ×ˢ Icc (0 : ℝ) 1 =
        univ ×ˢ Icc 0 1 \ ⋃ l ∈ ({l | c l = i} : Finset (Fin N)), t l := by
      ext ⟨s, u⟩
      simp only [t, Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_iUnion₂, Finset.mem_filter,
        Finset.mem_univ, not_exists, hwin]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨hu, fun l hl ⟨hle, _⟩ ↦ (h l hl).not_ge hle⟩
      · rintro ⟨hu, h⟩
        exact ⟨fun l hl ↦ not_le.1 fun hle ↦ h l hl ⟨hle, hu⟩, hu⟩
    have hU : ⋃ l ∈ ({l | c l = i} : Finset (Fin N)), t l ⊆ univ ×ˢ Icc 0 1 :=
      iUnion₂_subset fun l _ ↦ prod_mono (subset_univ _) subset_rfl
    have hmeas : MeasurableSet (⋃ l ∈ ({l | c l = i} : Finset (Fin N)), t l) :=
      Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_Icc.prod measurableSet_Icc
    rw [cylinderEnergy_def, hC, ← integral_biUnion_finset (s := t) _
        (fun l _ ↦ measurableSet_Icc.prod measurableSet_Icc) ?_
        (fun l _ ↦ hint.mono_set (prod_mono (subset_univ _) subset_rfl)),
      ← setIntegral_union disjoint_sdiff_right
        ((MeasurableSet.univ.prod measurableSet_Icc).diff hmeas) (hint.mono_set hU)
        (hint.mono_set sdiff_subset), union_sdiff_cancel hU]
    -- Two windows of levels on the cylinder `i` are disjoint.
    intro l hl l' hl' hll'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hl hl'
    refine disjoint_left.2 fun w hw hw' ↦ ?_
    have h₁ := (hwin _ _).1 hw.1
    have h₂ := (hwin _ _).1 hw'.1
    have h₃ := hsep l l' hll' (hl.trans hl'.symm)
    have h₄ : |τ l - τ l'| ≤ |w.1 - τ l| + |w.1 - τ l'| := by
      simpa [abs_sub_comm] using abs_sub_le (τ l) w.1 (τ l')
    linarith
  simp only [hcyl, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ c fun l ↦ ∫ w in Icc (τ l - R) (τ l + R) ×ˢ
    Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine (c l)))
      (x.cylinderMap (c l)) w]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [(Finset.mem_filter.1 hl).2]

/-- **The cylinder energies of a chain of levels converge.** Let `ω` be a closed two-form on a
compact boundaryless Hausdorff manifold, `σ` a family of Floer data over the `n`-simplex, and `x ν`
trajectories of type `(σ, γx, γy, β)` with levels `j : Fin N`, the level `j` on the cylinder
`c ν j` at the shift `τ ν j`. Suppose that

* no energy is lost outside the windows of the levels: for every `ε > 0` there are `R` and `ν₀`
  such that for `ν ≥ ν₀` the energy of `x ν` over the set of points at distance more than `R` from
  every level on their cylinder is less than `ε`;
* two levels on one cylinder drift apart: for `j ≠ l` and every `R`, eventually, if
  `c ν j = c ν l` then `R < |τ ν j - τ ν l|`;
* on the level `j`, the energy densities of the shifted cylinders
  `(s, t) ↦ (x ν).cylinderMap (c ν j) (τ ν j + s, t)` converge to the energy density of `v j`
  over the flow line `ℓ j`, locally uniformly off the translates of a finite set
  `Z j ⊆ ℝ × [0, 1)`, where `v j` has period one in `t` and its energy density is integrable over
  the strip `ℝ × [0, 1)`;
* at every `z ∈ Z j`, for small `ε > 0`, the energies of the shifted cylinders over the ball
  `B_ε(z)` tend to `m j z` plus the energy of `v j` over `B_ε(z) \ {z}`.

Then the sum of the energies of the cylinders of `x ν` tends to the sum over the levels `j` of the
energy of `v j` over the strip and of the masses `m j z` of the points of `Z j`.

Apart from the separation of the levels and the convergence of the densities, these are among the
hypotheses of
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`),
and the convergence of the densities is the form in which
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
(`Limit/CylinderBubbling.lean`)
gives it. The separation is not a consequence of the other hypotheses: without it, a constant
sequence of one cylinder with two levels at the same shift would count the energy of that cylinder
twice. So the construction of the chain of levels (`Limit/Breaking.lean`) has to give this
separation as well. -/
theorem tendsto_sum_cylinderEnergy_of_chain (hω : ω.IsClosed) (x : ℕ → Trajectory σ γx γy β)
    {N : ℕ} (c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ)
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (x ν).energyOn (fun i ↦ {s | ∀ l, c ν l = i → R < |s - τ ν l|}) < ε)
    (hsep : ∀ j l, j ≠ l → ∀ R, ∀ᶠ ν in atTop, c ν j = c ν l → R < |τ ν j - τ ν l|)
    {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M}
    {m : Fin N → ℝ × ℝ → ℝ}
    (hZ : ∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ j s t, v j (s, t + 1) = v j (s, t))
    (hvint : ∀ j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) (univ ×ˢ Ico 0 1))
    (hm : ∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
          (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop
      (𝓝 (m j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y)))
    (hdens : ∀ j, TendstoLocallyUniformlyOn
      (fun ν ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
        (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) :
    Tendsto (fun ν ↦ ∑ i, (x ν).cylinderEnergy i) atTop
      (𝓝 (∑ j, ((∫ y in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y) +
          ∑ z ∈ Z j, m j z))) := by
  set g : Fin N → ℝ × ℝ → ℝ := fun j ↦
    ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)
  set A := ∑ j, ((∫ y in univ ×ˢ Ico 0 1, g j y) + ∑ z ∈ Z j, m j z)
  set AR : ℝ → ℝ := fun R ↦ ∑ j, ((∫ y in Icc (-R) R ×ˢ Ico 0 1, g j y) + ∑ z ∈ Z j, m j z)
  -- 1. The energies of the limits over `[-R, R] × [0, 1)` tend to those over the strip.
  have hAR : Tendsto AR atTop (𝓝 A) := by
    refine tendsto_finsetSum _ fun j _ ↦ Tendsto.add_const _ ?_
    have hU : (⋃ R : ℝ, Icc (-R) R ×ˢ Ico (0 : ℝ) 1) = univ ×ˢ Ico 0 1 := by
      ext ⟨s, t⟩
      simp only [mem_iUnion, mem_prod, mem_Icc, mem_univ, true_and]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨|s|, ⟨neg_abs_le s, le_abs_self s⟩, h⟩⟩
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := g j)
      (s := fun R : ℝ ↦ Icc (-R) R ×ˢ Ico (0 : ℝ) 1)
      (fun R ↦ measurableSet_Icc.prod measurableSet_Ico)
      (fun R R' h ↦ prod_mono (Icc_subset_Icc (neg_le_neg h) h) subset_rfl)
      (by rw [hU]; exact hvint j)
    rwa [hU] at this
  -- 2. For `R` beyond the bubbling points, the energies of the windows converge.
  have hW : ∀ R, (∀ j, ∀ z ∈ Z j, |z.1| < R) →
      Tendsto (fun ν ↦ ∑ j, ∫ y in Icc (-R) R ×ˢ Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
          (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop (𝓝 (AR R)) := by
    intro R hR
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    refine tendsto_setIntegral_Icc_prod_Icc_of_periodic
      (fun ν s t ↦ by
        exact ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
          (fun s t ↦ σ.flowLineHamiltonian_add_one _ (τ ν j + s) t)
          (fun s t ↦ (x ν).cylinderMap_add_one _ (τ ν j + s) t) s t)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
        (fun s t ↦ σ.flowLineHamiltonian_add_one _ _ _) (hvper j))
      (fun z hz ↦ ⟨abs_lt.1 (hR j z hz), (hZ j hz).2⟩)
      (.of_forall fun ν ↦
        ((integrableOn_floerEnergyDensity_cylinderMap_comp_add_and_setIntegral_le_energy
          hω (x ν) (c ν j) (τ ν j)).1).mono_set (prod_mono (subset_univ _) subset_rfl))
      ((hvint j).mono_set (prod_mono (subset_univ _) subset_rfl)) (hdens j) (hm j)
  have hRZ : ∀ᶠ R in atTop, ∀ j, ∀ z ∈ Z j, |z.1| < R :=
    eventually_all.2 fun j ↦ (Z j).eventually_all.2 fun z _ ↦ eventually_gt_atTop _
  -- 3. The `ε`-argument.
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨R₁, ν₁, hR₁⟩ := hlost (ε / 3) (by positivity)
  obtain ⟨R, hRZ', hRR₁, hRA⟩ := (hRZ.and ((eventually_ge_atTop R₁).and
    (Metric.tendsto_nhds.1 hAR (ε / 3) (by positivity)))).exists
  have hsepR : ∀ᶠ ν in atTop, ∀ j l, j ≠ l → c ν j = c ν l → 2 * R < |τ ν j - τ ν l| := by
    refine eventually_all.2 fun j ↦ eventually_all.2 fun l ↦ ?_
    by_cases hjl : j = l
    · exact .of_forall fun _ h ↦ absurd hjl h
    · exact (hsep j l hjl (2 * R)).mono fun _ h _ ↦ h
  filter_upwards [hsepR, Metric.tendsto_nhds.1 (hW R hRZ') (ε / 3) (by positivity),
    eventually_ge_atTop ν₁] with ν hsν hWν hν
  rw [sum_cylinderEnergy_eq_sum_add_sum hω (x ν) (c ν) (τ ν) R hsν]
  set C := ∑ i, ∫ w in {s | ∀ l, c ν l = i → R < |s - τ ν l|} ×ˢ Icc (0 : ℝ) 1,
    ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ((x ν).flowLine i))
      ((x ν).cylinderMap i) w
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg_of_ae_restrict
    (.of_forall ((x ν).floerEnergyDensity_cylinderMap_nonneg i))
  have hCε : C < ε / 3 := by
    refine ((x ν).sum_setIntegral_floerEnergyDensity_le_energyOn _).trans_lt
      (lt_of_le_of_lt ((x ν).energyOn_mono hω
        (S' := fun i ↦ {s | ∀ l, c ν l = i → R₁ < |s - τ ν l|})
        fun i s hs l hl ↦ ?_) (hR₁ ν hν))
    exact lt_of_le_of_lt hRR₁ (hs l hl)
  simp only [← setIntegral_floerEnergyDensity_cylinderMap_comp_add] at hWν ⊢
  rw [Real.dist_eq] at hWν hRA ⊢
  rw [abs_lt] at hWν hRA ⊢
  constructor <;> linarith [hWν.1, hWν.2, hRA.1, hRA.2]

end SymplecticGeometry.Floer.Trajectory

end
