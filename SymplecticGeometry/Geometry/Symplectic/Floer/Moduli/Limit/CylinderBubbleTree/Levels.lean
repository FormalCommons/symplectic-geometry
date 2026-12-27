/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import TauCeti.Order.Filter.AtTopBot

/-!
# Trees of spheres at the bubbling points of every level of a chain, along one subsequence

Let `x ν` be Floer trajectories with finitely many levels `j : Fin N`: the cylinder `c ν j` of
`x ν` with the shift `τ ν j`, under which the shifted cylinders converge to a limit cylinder `v j`
off the translates of a finite set `Z j` of bubbling points, of positive masses `m j`. For each
level separately,
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
(`CylinderBubbleTree/Sphere.lean`, namespace `SymplecticGeometry.Floer.Trajectory`) gives,
below a threshold of the gap, a subsequence along which every bubbling point of that level carries
a balanced, stable, attached tree of spheres, whose root sphere at `∞` is the limit of `v j` at
the point. This file does the same for all the levels at once, along one subsequence,
with the gap of the level `j` at most a given `θ j > 0`.

## Main results

* `Trajectory.exists_strictMono_forall_exists_bubbleTreeSpheres_cylinderMap`: for every positive
  `θ : Fin N → ℝ` there are one subsequence `χ` and gaps `0 < η j ≤ θ j` such that, along `χ`,
  every bubbling point `z ∈ Z j` of every level carries a
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres` with roots that are `IsConvergentRoot z`, balanced
  for `η j`, stable and attached, with `v j y` tending to its root sphere at `∞` as `y → z`.

## Proof

The levels are treated one at a time (`TauCeti.extraction_forall_mem_finset`). The threshold of
the gap that the theorem for one level gives depends on the subsequence along which it is
applied, so the gap of a level is chosen only once the subsequence left by the earlier levels is
known: below that threshold and below `θ j`. The trees found for a level pass to every further
subsequence (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`, with
`SymplecticGeometry.IsConvergentRoot.comp_strictMono`), and keep their balance, stability and
attachment. This is the scheme of
`Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **Trees of spheres at the bubbling points of every level, along one subsequence.** Let
`x ν` be Floer trajectories with levels `j : Fin N`, the level `j` on the cylinder `c ν j` with
the shift `τ ν j`, each with the hypotheses of
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`:
the points `(x ν).flowLine (c ν j) (τ ν j)` tend to `ℓ j 0`, and the shifted cylinders
`(s, t) ↦ (x ν).cylinderMap (c ν j) (τ ν j + s, t)` converge to `v j` at every point `y` with
`(y.1, fract y.2) ∉ Z j`, with masses `m j z > 0` at the points `z ∈ Z j`. Then for every
positive `θ : Fin N → ℝ` there are a strictly increasing `χ` and gaps `η j` with
`0 < η j ≤ θ j` such that, for every level `j` and every `z ∈ Z j`, the shifted cylinders of
the level `j` along `χ` have at `z` a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T`, for the
structure `σ.J ((ℓ j).curve z.1)`, with roots that are `SymplecticGeometry.IsConvergentRoot`
for `z` and mass `m j z`, which is balanced for `η j`, stable and attached, and such that
`v j y` tends to `T.sphere T.root ∞` as `y → z`, `y ≠ z`. -/
theorem exists_strictMono_forall_exists_bubbleTreeSpheres_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop γx)}
    {x : (ν : ℕ) → Trajectory σ γx (γy ν) (β ν)} {N : ℕ}
    {c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)} {τ : ℕ → Fin N → ℝ}
    {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M}
    {m : Fin N → ℝ × ℝ → ℝ}
    (hℓ : ∀ j, Tendsto (fun ν ↦ (x ν).flowLine (c ν j) (τ ν j)) atTop (𝓝 (ℓ j 0)))
    (hZ : ∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ j s t, v j (s, t + 1) = v j (s, t))
    (hvint : ∀ j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j)) (univ ×ˢ Ico 0 1))
    (hm : ∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
          (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop
      (𝓝 (m j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y)))
    (hm₀ : ∀ j, ∀ z ∈ Z j, 0 < m j z)
    (hv : ∀ j, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j},
      Tendsto (fun ν ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) atTop (𝓝 (v j y)))
    {θ : Fin N → ℝ} (hθ : ∀ j, 0 < θ j) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ η : Fin N → ℝ, (∀ j, 0 < η j ∧ η j ≤ θ j) ∧
      ∀ j, ∀ z ∈ Z j, ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun ν w ↦ σ.flowLineHamiltonian ((x (χ ν)).flowLine (c (χ ν) j)) (τ (χ ν) j + w.1, w.2))
          (σ.J ((ℓ j).curve z.1)) e
          (fun ν w ↦ (x (χ ν)).cylinderMap (c (χ ν) j) (τ (χ ν) j + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z),
        T.IsBalanced (η j) ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
        Tendsto (v j) (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)) := by
  -- The theorem for the level `j` alone, along a subsequence `ψ`.
  have H (j : Fin N) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap
      (x := fun ν ↦ x (ψ ν)) (i := fun ν ↦ c (ψ ν) j) (c := fun ν ↦ τ (ψ ν) j) he he_inj
      ((hℓ j).comp hψ) (hZ j) (hvper j) (hvint j)
      (fun z hz ↦ (hm j z hz).mono fun _ h ↦ h.comp hψ) (hm₀ j) (fun y hy ↦ (hv j y hy).comp hψ)
  obtain ⟨χ, hχ, hP⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun j χ ↦ ∃ η, 0 < η ∧ η ≤ θ j ∧ ∀ z ∈ Z j,
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun ν w ↦ σ.flowLineHamiltonian ((x (χ ν)).flowLine (c (χ ν) j)) (τ (χ ν) j + w.1, w.2))
          (σ.J ((ℓ j).curve z.1)) e
          (fun ν w ↦ (x (χ ν)).cylinderMap (c (χ ν) j) (τ (χ ν) j + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z),
        T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
        Tendsto (v j) (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)))
    (fun j _ ψ hψ ↦ by
      -- The level `j` along `ψ`: its threshold is that of the subsequence `ψ`, and the gap is
      -- taken below it and below `θ j`.
      obtain ⟨η₁, hη₁, H⟩ := H j hψ.tendsto_atTop
      obtain ⟨χ, hχ, hT⟩ := H (lt_min (hθ j) hη₁) (min_le_right _ _)
      exact ⟨χ, hχ, _, lt_min (hθ j) hη₁, min_le_left _ _, fun z hz ↦ (hT z hz).2.2⟩)
    (fun j _ ψ ψ' hψ' ⟨η, hη, hηθ, hT⟩ ↦ by
      -- The trees of the level `j` along `ψ` pass to the further subsequence `ψ ∘ ψ'`.
      refine ⟨η, hη, hηθ, fun z hz ↦ ?_⟩
      have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hψ'
      obtain ⟨T, hTb, hTs, hTa, hTv⟩ := hT z hz
      exact ⟨T.compStrictMono hψ' hP, (T.isBalanced_compStrictMono_iff hψ' hP).2 hTb,
        (T.isStable_compStrictMono_iff hψ' hP).2 hTs,
        (T.isAttached_compStrictMono_iff hψ' hP).2 hTa, by simpa using hTv⟩)
  choose η hη hηθ hT using fun j ↦ hP j (Finset.mem_univ j)
  exact ⟨χ, hχ, η, fun j ↦ ⟨hη j, hηθ j⟩, hT⟩

end SymplecticGeometry.Floer.Trajectory

end
