/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostLevel

/-!
# No energy is lost on the necks of the bubble trees of trajectory cylinders

The trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic` sit at the
bubbling points `z ∈ Z` of the shifted cylinder maps `u_k (s, t) = x_k.cylinderMap i_k
(c_k + s, t)` of a sequence of Floer trajectories, where a mass `m z` concentrates. This file
shows that, for a mass gap small enough, these trees can be chosen along one subsequence so that
at every `z ∈ Z` the mass `m z` is the sum of the energies `TauCeti.SmoothTwoForm.energy` of the
spheres of the levels of the tree: no energy is lost on the necks, neither between two levels of
the tree nor between the limit cylinder and the root. The same levels have the mass identity at
each level, and each of them whose map is constant has at least two bubbling points, so that its
sphere is stable.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_and_eq_sum_energy_cylinderMap`:
  there is `η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one subsequence along which
  every `z ∈ Z` carries a bubble tree of mass `m z` with gap `η`, whose finitely many levels, each
  with its place and its mass in the tree, have spheres whose energies sum to `m z`; the mass of
  each level is the area of its map plus the masses of its bubbling points, and each ghost level
  has at least two bubbling points.
* `exists_pos_forall_exists_bubbleTreeSpheres_of_isBubbleTree_cylinderMap`: the step of the
  theorem above along one subsequence. Given the data of
  `exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`, there is a threshold below
  which, along every subsequence on which the parameters of these data converge, every bubble
  tree at `z ∈ Z` has such spheres.

## Proof

The trees are those of
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap`, along a further
subsequence on which the parameters `r_k` of the data `σ.cylinderJ φ`, `0`, `σ.cylinderKt φ` of the
shifted cylinders converge in their compact set `C`
(`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`). To each tree applies the
library's `IsNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/GhostLevel.lean`), for these data,
which are uniform over `C × closedBall 0 S`, on the domain `ball 0 S` that holds `Z`, with root
centres `0`, root scales `1`, `w₀ = c₀ = z`. Its hypotheses at the root are:

* the concentration of the mass, the hypothesis `hm`, with the error `g r` the energy of the limit
  `v` over `B_r(z) \ {z}`, which tends to `0` since the energy density of
  `v` has period one in `t` and is integrable over the strip
  (`TauCeti.SmoothTwoForm.tendsto_setIntegral_ball_sdiff_singleton_floerEnergyDensity_of_periodic`);
* the vanishing of the energy of the neck between the limit and the root,
  `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/CylinderRootNeck.lean`).

The gap is taken below the thresholds of these two theorems. The setup follows the proof of the
library's
`exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where no energy is lost on the necks.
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
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **The spheres of a bubble tree of shifted cylinders, along a subsequence on which the
parameters converge.** Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap` (without the
convergence of the starting points), write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`, and let `C`, `φ`, `r`, `S` be data of
`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`: parameters `r_k` in a compact
set `C`, at which the data of the simplex are those of the shifted cylinders, and uniform over
`C × closedBall 0 S` with `Z ⊆ ball 0 S`. There is `δ > 0` such that for every gap `0 < η < δ`,
every subsequence `χ` along which the parameters `r_{χ k}` converge, and every `z ∈ Z`, a bubble
tree of mass `m z` with gap `η` for the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, the energies of the
data `0`, `K_{χ k} dt` and the structure `σ.J (ℓ (z.1))` has a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` for that root and that mass, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, which is
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η` and each of whose levels with a
constant map has at least two bubbling points. -/
theorem exists_pos_forall_exists_bubbleTreeSpheres_of_isBubbleTree_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z)
    {C : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)}
    {r : ℕ → Fin (n + 1) → ℝ} {S c' B : ℝ} {W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))}
    (hC : IsCompact C) (hrC : ∀ k, r k ∈ C)
    (hr' : ∀ k, (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k))
    (hKt : ∀ k, σ.cylinderKt φ (r k) =
      fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
    (hS : (Z : Set (ℝ × ℝ)) ⊆ ball 0 S)
    (hF : σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0) (σ.cylinderKt φ) W
      C (closedBall 0 S) c' B) :
    ∃ δ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η < δ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ ⦃r₁ : Fin (n + 1) → ℝ⦄, Tendsto (fun k ↦ r (χ k)) atTop (𝓝 r₁) → ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) →
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
        T.IsBalanced η ∧
        ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card := by
  -- The thresholds of the sum over a tree and of the neck at the root.
  obtain ⟨δa, hδa, hsum⟩ :=
    σ.isNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  obtain ⟨δb, hδb, hneck⟩ :=
    exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap he he_inj hZ
      hvper hvint hm
  refine ⟨min δa δb, lt_min hδa hδb, fun η hη hηδ χ hχ r₁ hrχ z hz hT ↦ ?_⟩
  -- The Hamiltonians of the shifted cylinders are those of the data at the parameters.
  have hK : (fun k ↦ σ.cylinderKt φ (r (χ k))) = fun k w ↦
      σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2) :=
    funext fun k ↦ hKt (χ k)
  rw [← hK] at hT ⊢
  -- The shifted cylinders are smooth solutions of the Floer equation for the data at the
  -- parameters, with continuous energy densities, so integrable on balls.
  refine hsum (p := fun k ↦ r (χ k)) (Ω := ball 0 S) (c₀ := z) hT
    hη (hηδ.trans_le (min_le_left _ _)) (hm₀ z hz) hrχ (.of_forall fun k ↦ hrC _) isOpen_ball
    ball_subset_closedBall (hS hz)
    (.of_forall fun k ↦ (((x _).contMDiff_cylinderMap_comp_add (i _) (c _)).of_le
      (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      (x _).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i _) (hr' _) y)
    (.of_forall fun k ↦
      (((x _).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r _) (i _) (c _)
        ).continuousOn.integrableOn_compact (isCompact_closedBall 0 S)).mono_set
        ball_subset_closedBall)
    (IsConvergentRoot.zero_one z)
    (ω.tendsto_setIntegral_ball_sdiff_singleton_floerEnergyDensity_of_periodic
      (fun _ _ ↦ rfl) (σ.flowLineHamiltonian_add_one _) hvper hvint (hZ hz).2) ?_
    ⟨fun ε' s' Z' v' q' m' a hl hmη η' hη' ↦ ?_⟩
  · -- The mass concentrates at `z`.
    filter_upwards [hm z hz] with ε hε
    simpa only [zero_add, one_smul, one_mul, comp_def, hKt] using hε.comp hχ.tendsto_atTop
  · -- The neck between the limit and a root level.
    rw [hK] at hl
    simpa only [zero_add, one_smul, one_mul, mul_one, comp_apply, hKt] using
      hneck hχ hz hl hmη (hηδ.trans_le (min_le_right _ _)) le_rfl η' hη'

/-- **No energy is lost on the necks of the bubble trees of shifted cylinders.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` such that for every gap
`η` with `0 < η ≤ η₁` there is one subsequence `χ` along which every `z ∈ Z` carries a bubble
tree of mass `m z` with mass gap `η`, for the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, the energies of
the data `0`, `K_{χ k} dt`, and the structure `σ.J (ℓ (z.1))`, and these rescalings have a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` for that root and that mass:

* there are finitely many levels of these rescalings, indexed by a finite type `ι`, each with a
  root that is a `SymplecticGeometry.IsConvergentRoot` for `z` (eventually positive converging
  scales, with centres whose point at the root tends to `z`), and with a mass `mass i`;
* one of them, `root`, has root centres `0`, root scales `1`, root point `z` and mass `m z`, and
  every other one is the child, at a bubbling point of another level, with the mass of that
  bubbling point, and every bubbling point of a level has such a child among them;
* their spheres `sphere i`, the smooth pseudoholomorphic maps of `OnePoint ℂ` that are the maps of
  the levels on the plane and their limits at `∞`, have energies `TauCeti.SmoothTwoForm.energy`
  summing to `m z`.

Moreover:

* the levels are `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`: the masses of the
  bubbling points of each level lie between `η` and its mass minus `η`, its mass is the area
  of its map plus the masses of its bubbling points, and its normalisation is positive and at
  least its mass minus `η`;
* each level whose map is constant has at least two bubbling points.

The energy of the sphere of each level is the area of its map: this is
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.energy_sphere`.

None of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`
is taken: between two levels they are derived as in
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`, and between
the limit cylinder and the root as in
`exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_and_eq_sum_energy_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) ∧
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
        T.IsBalanced η ∧
        ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hr', hKt, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  -- The threshold of the spheres of a tree, and the trees.
  obtain ⟨δ, hδ, hsph⟩ :=
    exists_pos_forall_exists_bubbleTreeSpheres_of_isBubbleTree_cylinderMap he he_inj hZ hvper
      hvint hm hm₀ hC hrC hr' hKt hS hF
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap he he_inj hℓ hZ
      hvper hvint hm hm₀
  refine ⟨min η₁ (δ / 2), lt_min hη₁ (half_pos hδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < δ := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  obtain ⟨χ₀, hχ₀, hT⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  -- A further subsequence along which the parameters converge.
  obtain ⟨r₁, -, ψ, hψ, hrψ⟩ := hC.tendsto_subseq fun k ↦ hrC (χ₀ k)
  refine ⟨χ₀ ∘ ψ, hχ₀.comp hψ, fun z hz ↦ ?_⟩
  have hTz := (hT z hz).comp_strictMono hψ
  simp only [comp_def] at hTz
  exact ⟨hTz, hsph hη hηδ (hχ₀.comp hψ) hrψ z hz hTz⟩

end SymplecticGeometry.Floer.Trajectory

end
