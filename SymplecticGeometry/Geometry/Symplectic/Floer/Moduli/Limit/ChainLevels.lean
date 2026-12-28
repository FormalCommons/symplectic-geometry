/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelEnds

/-!
# The levels of the chains on the cylinders of trajectories, numbered by one index

Let `x k` be Floer trajectories with a constant number `L + 1` of cylinders (`hL`), and let each
cylinder `r` carry a chain of `K r + 1` levels, with shifts `c r i k`
(`SymplecticGeometry.IsLevelChain`). Some results on the limits of trajectories number the levels
by pairs `⟨r, i⟩`, one chain per cylinder, as
`Trajectory.exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/BubblingLimit/Class.lean`) does; others number them by one index `j : Fin N`, each level
`j` being a cylinder `c ν j` of `x ν` with a shift `τ ν j`, as
`Trajectory.exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset`
(`Limit/LevelLimits.lean`) and `Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree`
(`Limit/TrajectoryEnergyLimit.lean`) do. An equivalence `lev : Fin N ≃ Σ r, Fin (K r + 1)`
passes from one numbering to the other: the level `j` is the cylinder `(lev j).1` of `x ν`, read
through `hL`, with the shift `c (lev j).1 (lev j).2 ν`.

This file gives what passes between the two numberings.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `eventually_lt_abs_sub_of_cast_eq`: two distinct levels `j ≠ l` on the same cylinder eventually
  have shifts more than any `R` apart, the hypothesis `hsep` of
  `tendsto_energy_of_chain_of_bubbleLevelTree`.
* `isCylinderLevelLimit_symm_apply`: the limits of the levels `j`, as
  `exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset` gives them, read at
  `j = lev.symm ⟨r, i⟩`, are the limits of the level `i` of the chain on the cylinder `r`, as
  the class theorem takes them.
* `forall_exists_energyOn_lt_iff_equiv`: no energy is lost away from the levels numbered by pairs
  `⟨r, i⟩` if and only if none is lost away from the levels `j`, the hypothesis `hlost` of
  `tendsto_energy_of_chain_of_bubbleLevelTree`.

In the other direction, the limits of the levels `⟨r, i⟩` are those of the levels `j` with
`r = (lev j).1` and `i = (lev j).2` with no translation, since the latter are stated through these
pairs.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Topology TauCeti

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] {e : M → F}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
  {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)} {L : ℕ} {K : Fin (L + 1) → ℕ}
  {c : ∀ r, Fin (K r + 1) → ℕ → ℝ} {N : ℕ}

/-- **Distinct levels on one cylinder are eventually far apart.** Let the trajectories `x k` have
`L + 1` cylinders, each cylinder `r` carrying a chain of levels with shifts `c r i`, and number
the levels by `j : Fin N` through `lev`. Then two distinct levels `j ≠ l` that lie on the same
cylinder eventually have shifts more than any given `R` apart. This is the hypothesis `hsep` of
`tendsto_energy_of_chain_of_bubbleLevelTree` for these levels. -/
theorem eventually_lt_abs_sub_of_cast_eq (hL : ∀ k, (x k).domain.length = L)
    {γ : ∀ r, Fin (K r + 2) → C(AddCircle (1 : ℝ), M)}
    (hchain : ∀ r, IsLevelChain e
      (fun k ↦ (x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)) (c r) (γ r))
    (lev : Fin N ≃ Σ r, Fin (K r + 1)) :
    ∀ j l, j ≠ l → ∀ R, ∀ᶠ k in atTop,
      Fin.cast (congrArg (· + 1) (hL k).symm) (lev j).1 =
        Fin.cast (congrArg (· + 1) (hL k).symm) (lev l).1 →
      R < |c (lev j).1 (lev j).2 k - c (lev l).1 (lev l).2 k| := by
  intro j l hjl R
  have hne : lev j ≠ lev l := lev.injective.ne hjl
  generalize lev j = a at hne ⊢
  generalize lev l = b at hne ⊢
  obtain ⟨r, i⟩ := a
  obtain ⟨r', i'⟩ := b
  by_cases hr : r = r'
  · subst hr
    have hii' : i ≠ i' := fun h ↦ hne (by rw [h])
    filter_upwards [(hchain r).eventually_lt_abs_sub hii' R] with k hk _ using hk
  · exact Eventually.of_forall fun k hk ↦ absurd (Fin.cast_injective _ hk) hr

/-- **The limits of the levels, read on the chains of the cylinders.** Let the trajectories `x k`
have `L + 1` cylinders, each cylinder `r` carrying shifts `c r i`, and number the levels by
`j : Fin N` through `lev`, the level `j` being the cylinder `(lev j).1` with the shift
`c (lev j).1 (lev j).2`. If every level `j` has the limit `ℓ j`, `Z j`, `v j`, `m j`
(`IsCylinderLevelLimit`), then the level `i` of the cylinder `r` has the limit of the level
`lev.symm ⟨r, i⟩`. This gives the hypotheses on the limits of the levels of
`exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass` from the conclusion of
`exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset`. -/
theorem isCylinderLevelLimit_symm_apply {δ E₀ : ℝ} (hL : ∀ k, (x k).domain.length = L)
    (lev : Fin N ≃ Σ r, Fin (K r + 1)) {ℓ : Fin N → SimplexFlowLine n}
    {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M} {m : Fin N → ℝ × ℝ → ℝ}
    (h : ∀ j, IsCylinderLevelLimit e δ E₀ x
      (fun k ↦ Fin.cast (congrArg (· + 1) (hL k).symm) (lev j).1) (c (lev j).1 (lev j).2)
      (ℓ j) (Z j) (v j) (m j))
    (r : Fin (L + 1)) (i : Fin (K r + 1)) :
    IsCylinderLevelLimit e δ E₀ x (fun k ↦ Fin.cast (congrArg (· + 1) (hL k).symm) r) (c r i)
      (ℓ (lev.symm ⟨r, i⟩)) (Z (lev.symm ⟨r, i⟩)) (v (lev.symm ⟨r, i⟩))
      (m (lev.symm ⟨r, i⟩)) := by
  have := h (lev.symm ⟨r, i⟩)
  rwa [Equiv.apply_symm_apply] at this

/-- **No energy lost away from the levels, in either numbering.** Let the trajectories `x k` have
`L + 1` cylinders, each cylinder `r` carrying shifts `c r i`, and number the levels by `j : Fin N`
through `lev`. Then the energy of `x k` away from the levels on its cylinders, more than `R` from
every shift, eventually drops below every `ε > 0` for a suitable `R` when the levels are taken as
pairs `⟨r, i⟩` if and only if it does when they are taken as `j`, since the two sets of points
away from the levels agree. This gives the hypothesis `hlost` of
`tendsto_energy_of_chain_of_bubbleLevelTree` in the numbering by `j`. -/
theorem forall_exists_energyOn_lt_iff_equiv (hL : ∀ k, (x k).domain.length = L)
    (lev : Fin N ≃ Σ r, Fin (K r + 1)) :
    (∀ ε > 0, ∃ R k₀, ∀ k ≥ k₀, (x k).energyOn (fun q ↦ {s | ∀ r i,
      Fin.cast (congrArg (· + 1) (hL k).symm) r = q → R < |s - c r i k|}) < ε) ↔
    ∀ ε > 0, ∃ R k₀, ∀ k ≥ k₀, (x k).energyOn (fun q ↦ {s | ∀ j,
      Fin.cast (congrArg (· + 1) (hL k).symm) (lev j).1 = q →
        R < |s - c (lev j).1 (lev j).2 k|}) < ε := by
  have hS : ∀ (R : ℝ) k, (fun q ↦ {s | ∀ r i,
      Fin.cast (congrArg (· + 1) (hL k).symm) r = q → R < |s - c r i k|}) =
      fun q ↦ {s | ∀ j, Fin.cast (congrArg (· + 1) (hL k).symm) (lev j).1 = q →
        R < |s - c (lev j).1 (lev j).2 k|} :=
    fun R k ↦ funext fun q ↦ Set.ext fun s ↦
      (Sigma.forall (p := fun a ↦ Fin.cast (congrArg (· + 1) (hL k).symm) a.1 = q →
        R < |s - c a.1 a.2 k|)).symm.trans lev.forall_congr_right.symm
  simp only [hS]

end SymplecticGeometry.Floer.Trajectory

end
