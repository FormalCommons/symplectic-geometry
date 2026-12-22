/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck
import SymplecticGeometry.Analysis.Convex.OrderedSimplex

/-!
# Attached bubble trees at the bubbling points of the cylinders of a sequence of trajectories

The trees of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree` sit at
the bubbling points `z ∈ Z` of the shifted cylinder maps `u_k (s, t) = x_k.cylinderMap i_k
(c_k + s, t)` of a sequence of Floer trajectories. This file shows that, for a neck threshold `δ`
below a constant `δ₀ > 0` that depends only on the family of Floer data, these trees can be chosen
with all their levels attached (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`): at every level and
every bubbling point `z'` of it, the sphere of each child level at `z'` that keeps the mass there up
to the gap `η` has, at infinity, the value of the parent at `z'`. Along the same subsequence, the
neck between the limit cylinder and every level of the rescalings at centres `0` and scales `1`,
such as the root of a tree, has the energy bounds of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck`; these are what the
attachment of the root to the limit cylinder needs.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_cylinderMap`: there are
  `δ₀ > 0` and `η₁ > 0` such that for every gap `η` and threshold `δ` with `0 < η ≤ η₁` and
  `η < δ ≤ δ₀` there is one subsequence along which every `z ∈ Z` carries an attached bubble tree
  of mass `m z` with gap `η` and neck energy below `δ`, together with the root-neck bounds at `z`.

The sphere form of the attachment, `V'' ∞ = V z`, for the spheres of
`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`, is
`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_infty_eq`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSphere`), which does not
mention trajectories.

## Proof

The shifted cylinder maps solve the Floer equation for the data `σ.cylinderJ φ r_k`, `0`,
`σ.cylinderKt φ r_k` at parameters `r_k` in a compact set `C` of a parametrization `φ` of the
simplex (`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`,
`Floer.Trajectory.exists_mem_cylinderKt_eq`), and these data are uniform over `C × D` for every
compact `D` (`Floer.JHSimplex.exists_isUniformFloerData_cylinderJ_cylinderKt`). Take for `D` a
closed ball about `0` whose interior holds `Z`; the threshold `δ₀` is a positive number below the
thresholds, for these data and each of the finitely many structures `σ.J (ℓ (z.1))`, of the
library's `IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric`
(in the namespace `TauCeti.SmoothTwoForm`). The trees and the root-neck bounds are those of
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_and_annulus_cylinderMap`;
once their Hamiltonians are written as `σ.cylinderKt φ r_k`, the parametric theorem applies to them
on the open ball, with root centres `0`, root scales `1` and `c₀ = z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {p : DiscCappedOrbit ω (σ.vertexH 0)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **Attached bubble trees, and the neck at their roots, for shifted cylinders.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`,
write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. There are `δ₀ > 0` and `η₁ > 0` such that
for every gap `η` and threshold `δ` with `0 < η ≤ η₁` and `η < δ ≤ δ₀` there is one subsequence
`χ` along which:

* every `z ∈ Z` carries a bubble tree of mass `m z` with mass gap `η` whose levels are attached
  (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`), for the rescalings `w ↦ u_{χ k}(0 + 1 • w)`,
  the energies of the data `0`, `K_{χ k} dt`, and the structure `σ.J (ℓ (z.1))`, as in that
  theorem;
* every level at `z ∈ Z` of these rescalings, with scales `ε'ₖ`, centres `s'ₖ` and unit-disc
  energy `a`, satisfies the bounds of
  `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap` about `s'ₖ`: on the outer
  collars for small `r`, on the annulus `2 ε'ₖ ≤ |w - s'ₖ| ≤ 2 ρ` below `δ` for small `ρ` when
  `m z ≤ a + η`, and on the inner collars for large `R`.

The threshold `δ₀` depends only on `σ`, `e` and the structures `σ.J (ℓ (z.1))`, and the theorem
holds for every `δ ≤ δ₀`, so a caller may take `δ` below a threshold of its own. The attachment
takes the soft-rescaling hypotheses of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel` from the neck
bounds of the trees (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), as the library's
`IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric` does. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x : (k : ℕ) → Trajectory σ p (q k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ δ₀ > 0, ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → δ ≤ δ₀ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) ∧
      ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄
        ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
          (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
        (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < η') ∧
        (m z ≤ a + η → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | 2 * ε' k ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < δ) ∧
        (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | R * ε' k / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < η') := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset `C`,
  -- parameters of the shifted cylinders in `C`, and data uniform over `C × D`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U := hφ.of_le (by simp)
  choose r hrC hr' hKt using fun k ↦ (x k).exists_mem_cylinderKt_eq hφC (i k) (c k)
  have hu (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) :=
    (x k).contMDiff_cylinderMap (i k) |>.comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨c', B, hFU⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt hU hφ he
  have hF := hFU.mono hCU (subset_univ (closedBall (0 : ℝ × ℝ) S))
  -- The attachment threshold for each of the finitely many frozen structures, and a threshold
  -- below all of them.
  have hatt (z : ℝ × ℝ) :=
    σ.isNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric
      (J₀ := σ.J (ℓ.curve z.1)) (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC
      (isCompact_closedBall 0 S) hF
  choose δz hδz hatt using hatt
  obtain ⟨δ₀, hδ₀z, hδ₀⟩ := (((eventually_all_finset Z).2 fun z _ ↦
    nhdsWithin_le_nhds (gt_mem_nhds (hδz z))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_and_annulus_cylinderMap
      he he_inj hℓ hZ hvper hvint hm hm₀
  refine ⟨δ₀, hδ₀, η₁, hη₁, fun δ η hη hηη₁ hηδ hδδ₀ ↦ ?_⟩
  obtain ⟨χ, hχ, hT⟩ := htree hη hηη₁ hηδ
  refine ⟨χ, hχ, fun z hz ↦ ⟨?_, (hT z hz).2⟩⟩
  -- The Hamiltonians of the shifted cylinders are those of the data at the parameters `r_{χ k}`.
  have hK : (fun k ↦ σ.cylinderKt φ (r (χ k))) = fun k w ↦
      σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2) :=
    funext fun k ↦ hKt (χ k)
  have htz := (hT z hz).1
  rw [← hK] at htz ⊢
  exact hatt z (p := r ∘ χ) htz (hδδ₀.trans (hδ₀z z hz).le) (.of_forall fun k ↦ hrC (χ k))
    isOpen_ball ball_subset_closedBall (hS hz)
    (.of_forall fun k ↦ ((hu (χ k)).of_le (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      (x (χ k)).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i (χ k)) (hr' (χ k)) y)
    (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp)

end SymplecticGeometry.Floer.Trajectory

end
