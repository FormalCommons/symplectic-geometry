/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
import TauCeti.Order.Filter.AtTopBot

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
  level along `ψ` (`IsCylinderLevelLimit`).

The theorems on chains of levels take some of these conclusions, along the sequence itself, as
separate `∀ j` clauses:
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`), `tendsto_sum_cylinderEnergy_of_chain`
(`Limit/ChainEnergy.lean`) and
`exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`).

## Proof

The levels are treated one at a time with Tau Ceti's `TauCeti.extraction_forall_mem_finset`:
the theorem for one level, applied to the level `j` of the subsequence left by the earlier
levels, gives a further subsequence, and every conclusion for a level passes to every further
subsequence (`IsCylinderLevelLimit.comp_tendsto`). This is the scheme of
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
along `ψ`, for every `j` (`IsCylinderLevelLimit`):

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
        StrictMono ψ ∧ ∀ j, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ ν)) (fun ν ↦ c (ψ ν) j)
          (fun ν ↦ τ (ψ ν) j) (ℓ j) (Z j) (v j) (m j) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset
      (σ := σ) (γx := γx) hω he he_inj
  refine ⟨δ, hδ, fun γy β x E₀ hE N c τ ↦ ?_⟩
  obtain ⟨ψ, hψ, hP⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun j ψ ↦ ∃ (ℓ : SimplexFlowLine n) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
      (m : ℝ × ℝ → ℝ), IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ ν)) (fun ν ↦ c (ψ ν) j)
        (fun ν ↦ τ (ψ ν) j) ℓ Z v m)
    (fun j _ ψ _ ↦ by
      -- The theorem for one level, applied to the level `j` along `ψ`.
      obtain ⟨χ, ℓ, Z, v, m, hχ, h⟩ := H (γy := fun ν ↦ γy (ψ ν)) (β := fun ν ↦ β (ψ ν))
        (x := fun ν ↦ x (ψ ν)) (i := fun ν ↦ c (ψ ν) j) (c := fun ν ↦ τ (ψ ν) j)
        (fun ν ↦ hE (ψ ν))
      exact ⟨χ, hχ, ℓ, Z, v, m, h⟩)
    (fun j _ ψ χ hχ ⟨ℓ, Z, v, m, h⟩ ↦ ⟨ℓ, Z, v, m, h.comp_tendsto hχ.tendsto_atTop⟩)
  choose ℓ Z v m h using fun j ↦ hP j (Finset.mem_univ j)
  exact ⟨ψ, ℓ, Z, v, m, hψ, h⟩

end SymplecticGeometry.Floer.Trajectory

end
