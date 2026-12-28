/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limits of all the levels of a chain along one subsequence

Let `x ν` be Floer trajectories of energy at most `E₀`, with finitely many levels `j : Fin N`:
the level `j` of `x ν` is its cylinder `c ν j`, shifted by `τ ν j`. The theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
(`Limit/CylinderBubbling.lean`) gives, along a subsequence, the limit of one such level: a flow
line, a finite set of bubbling points with their masses, and a limit map off the translates of
that set. This file gives the limits of all the levels along one subsequence, with the threshold
`δ` of that theorem, which does not depend on the sequence.

## Main results

* `exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset`, in the namespace
  `SymplecticGeometry.Floer.Trajectory`: one strictly monotone `ψ` and, for every level
  `j`, a flow line `ℓ j`, a finite set `Z j` of the strip `ℝ × [0, 1)`, a map `v j` of period
  one in `t` and masses `m j`, with everything that the theorem for one level gives, for every
  level along `ψ`.

The per-level conclusions are stated as separate `∀ j` clauses, in the form that the theorems on
chains of levels take them as hypotheses:
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`), `tendsto_sum_cylinderEnergy_of_chain`
(`Limit/ChainEnergy.lean`) and
`exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`).

## Proof

The levels are treated one at a time with Tau Ceti's `TauCeti.extraction_forall_mem_finset`:
the theorem for one level, applied to the level `j` of the subsequence left by the earlier
levels, gives a further subsequence, and every conclusion for a level passes to every further
subsequence (`StrictMono.tendsto_atTop`, `Filter.Tendsto.eventually`,
`SymplecticGeometry.TendstoLocallyC1On.comp_tendsto`,
Tau Ceti's `TendstoLocallyUniformlyOn.comp_tendsto`). This is the scheme of
`Trajectory.exists_strictMono_forall_exists_bubbleTreeSpheres_cylinderMap`
(`Limit/CylinderBubbleTree/Levels.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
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
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The limits of all the levels of a chain along one subsequence.** Let `M` be a compact
boundaryless Hausdorff manifold with a closed two-form `ω`, `σ` a family of Floer data over the
`n`-simplex, and `e : M → F` an injective `C¹` map into a normed space. There is a threshold
`δ > 0` with the following property.

Let `x ν` be trajectories of type `(σ, γx, γy ν, β ν)` with energies at most `E₀`, and let
`j : Fin N` be levels, the level `j` of `x ν` being its cylinder `c ν j` with the shift `τ ν j`.
Write `u ν j (s, t) = (x ν).cylinderMap (c ν j) (τ ν j + s, t)` for the shifted cylinder maps.
Then there are a strictly monotone `ψ` and, for every level `j`, a flow line `ℓ j`, a finite set
`Z j` in the strip `ℝ × [0, 1)` with `#(Z j) δ ≤ E₀`, a map `v j` of period one in `t` and
masses `m j` such that, writing `G j` for the complement of the translates `Z j + (0, k)`,
along `ψ`, for every `j`:

* the points `(x ν).flowLine (c ν j) (τ ν j)` tend to `ℓ j 0`;
* every disc about a point of `Z j` eventually carries energy at least `δ`, and the energy
  densities are uniformly bounded on every compact subset of `G j`;
* `v j` is `C¹` on `G j`, and the `u ν j` converge to it in `C¹_loc` on `G j`
  (`SymplecticGeometry.TendstoLocallyC1On`);
* `v j` solves on `G j` the Floer equation along `ℓ j`, and on `G j` the energy densities
  converge locally uniformly to that of `v j`, which is integrable over the strip;
* every `z ∈ Z j` carries a mass `m j z ≥ δ`: for small `ε > 0` the energies over the disc
  `B_ε(z)` converge to `m j z` plus the energy of `v j` over `B_ε(z) \ {z}`;
* the energy of `v j` over the strip and the masses of `Z j` together are at most `E₀`.

This is the theorem for one level,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`,
for all the levels at once, with the same threshold. -/
theorem exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset
    (hω : ω.IsClosed) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀
      ⦃γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop γx)⦄
      ⦃x : (ν : ℕ) → Trajectory σ γx (γy ν) (β ν)⦄ ⦃E₀ : ℝ⦄, (∀ ν, (x ν).energy ≤ E₀) →
      ∀ ⦃N : ℕ⦄ (c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ),
      ∃ (ψ : ℕ → ℕ) (ℓ : Fin N → SimplexFlowLine n) (Z : Fin N → Finset (ℝ × ℝ))
        (v : Fin N → ℝ × ℝ → M) (m : Fin N → ℝ × ℝ → ℝ),
        StrictMono ψ ∧
        (∀ j, Tendsto (fun ν ↦ (x (ψ ν)).flowLine (c (ψ ν) j) (τ (ψ ν) j)) atTop
          (𝓝 (ℓ j 0))) ∧
        (∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) ∧ (∀ j, (Z j).card * δ ≤ E₀) ∧
        (∀ j, ∀ z ∈ Z j, ∀ ε > 0, ∀ᶠ ν in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
            (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y) ∧
        (∀ j L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j} →
          ∃ A, ∀ ν, ∀ y ∈ L, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
            (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y ≤ A) ∧
        (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v j) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) ∧
        (∀ j s t, v j (s, t + 1) = v j (s, t)) ∧
        (∀ j, TendstoLocallyC1On I e
          (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) (v j)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) ∧
        (∀ j, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J ((ℓ j).curve y.1)).almostComplexStructureAt (v j y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y).toLinearMap) ∧
        (∀ j, TendstoLocallyUniformlyOn
          (fun ν ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
            (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) ∧
        (∀ j, IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j))
          (univ ×ˢ Ico 0 1)) ∧
        (∀ j, ∀ z ∈ Z j, δ ≤ m j z) ∧
        (∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
                (τ (ψ ν) j + w.1, w.2))
              (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y) atTop
          (𝓝 (m j z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y))) ∧
        (∀ j, (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y) +
          ∑ z ∈ Z j, m j z ≤ E₀) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset
      (σ := σ) (γx := γx) hω he he_inj
  refine ⟨δ, hδ, fun γy β x E₀ hE N c τ ↦ ?_⟩
  obtain ⟨ψ, hψ, hP⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun j ψ ↦ ∃ (ℓ : SimplexFlowLine n) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
      (m : ℝ × ℝ → ℝ),
      Tendsto (fun ν ↦ (x (ψ ν)).flowLine (c (ψ ν) j) (τ (ψ ν) j)) atTop (𝓝 (ℓ 0)) ∧
      (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ ν in atTop, δ ≤ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
          (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y) ∧
      (∀ L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
        ∃ A, ∀ ν, ∀ y ∈ L, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
          (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y ≤ A) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyC1On I e
        (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) v
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((σ.J (ℓ.curve y.1)).almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y).toLinearMap) ∧
      TendstoLocallyUniformlyOn
        (fun ν ↦ ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j)) (τ (ψ ν) j + w.1, w.2))
          (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v) atTop
        {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
        (univ ×ˢ Ico 0 1) ∧
      (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
              (τ (ψ ν) j + w.1, w.2))
            (fun w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) ∧
      (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y) +
        ∑ z ∈ Z, m z ≤ E₀)
    (fun j _ ψ _ ↦ by
      -- The theorem for one level, applied to the level `j` along `ψ`.
      obtain ⟨χ, ℓ, Z, v, m, hχ, h⟩ := H (γy := fun ν ↦ γy (ψ ν)) (β := fun ν ↦ β (ψ ν))
        (x := fun ν ↦ x (ψ ν)) (i := fun ν ↦ c (ψ ν) j) (c := fun ν ↦ τ (ψ ν) j)
        (fun ν ↦ hE (ψ ν))
      exact ⟨χ, hχ, ℓ, Z, v, m, h⟩)
    (fun j _ ψ χ hχ ⟨ℓ, Z, v, m, hℓ, hZ, hcard, hconc, hbdd, hv, hvper, hconv, hvfl, hdens,
        hvint, hδm, hm, hmE⟩ ↦ by
      -- Every conclusion for the level `j` along `ψ` passes to `ψ ∘ χ`.
      have hχ' : Tendsto χ atTop atTop := hχ.tendsto_atTop
      refine ⟨ℓ, Z, v, m, hℓ.comp hχ', hZ, hcard, fun z hz ε hε ↦ hχ'.eventually (hconc z hz ε hε),
        fun L hL hLZ ↦ ?_, hv, hvper, hconv.comp_tendsto hχ', hvfl,
        TendstoLocallyUniformlyOn.comp_tendsto hdens hχ', hvint,
        hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ', hmE⟩
      obtain ⟨A, hA⟩ := hbdd L hL hLZ
      exact ⟨A, fun ν ↦ hA (χ ν)⟩)
  choose ℓ Z v m hℓ hZ hcard hconc hbdd hv hvper hconv hvfl hdens hvint hδm hm hmE using
    fun j ↦ hP j (Finset.mem_univ j)
  exact ⟨ψ, ℓ, Z, v, m, hψ, hℓ, hZ, hcard, hconc, hbdd, hv, hvper, hconv, hvfl, hdens, hvint, hδm,
    hm, hmE⟩

end SymplecticGeometry.Floer.Trajectory

end
