/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostLevel
import SymplecticGeometry.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Attached bubble trees with their spheres at the bubbling points of trajectory cylinders

The trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic` sit at the
bubbling points `z ∈ Z` of the shifted cylinder maps `u_k (s, t) = x_k.cylinderMap i_k
(c_k + s, t)` of a sequence of Floer trajectories, which converge to a map `v` off the points over
`Z`. The two files next to this one give, each along a subsequence of its own, attached trees
whose roots are attached to `v`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Attachment`) and the
spheres of the levels of a tree, whose energies sum to the mass `m z`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Energy`). This
file gives all of it along one subsequence, and attaches the spheres to each other: the sphere of
each level at `∞` is the sphere of its parent at the point where the level is found, and `v`
tends at `z` to the sphere of the root at `∞`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`:
  there is `η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one subsequence along which
  every `z ∈ Z` carries an attached bubble tree of mass `m z` with gap `η`, every level at `z`
  whose unit disc keeps the mass up to `η` is attached to `v`, and the rescalings at `z` have a
  balanced `TauCeti.SmoothTwoForm.BubbleTreeSpheres` whose ghost levels have at least two
  bubbling points, whose spheres are attached to the spheres of their parents, and whose root
  sphere at `∞` is the limit of `v` at `z`.

## Proof

Take the trees of `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap`
along a further subsequence on which the parameters `r_k` of the data `σ.cylinderJ φ`, `0`,
`σ.cylinderKt φ` of the shifted cylinders converge in their compact set `C`
(`exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall`), as in the proof of
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_and_eq_sum_energy_cylinderMap`.
The gap is taken below four thresholds, all for these data on the domain `ball 0 S` that
holds `Z`:

* that of the library's `IsNondegenerate.exists_pos_forall_isAttachedChild_parametric`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeAttachment.lean`), for
  each of the finitely many structures `σ.J (ℓ (z.1))`: every level whose root is an
  `IsConvergentRoot` for `z` is then attached to its children. By
  `TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeWith_of_imp`, the tree at `z` is attached, and
  since the levels of the `BubbleTreeSpheres` have such roots, the spheres of its levels are
  attached to those of their parents
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.sphere_infty_eq_of_parent_eq_some`, with the unit
  condition of `BubbleTreeLevels.IsBalanced`);
* that of `IsNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/GhostLevel.lean`) and that of
  `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`, which give the
  `BubbleTreeSpheres` as in the proof of the energy theorem above;
* that of `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one`, which
  attaches a level of the identity rescaling to `v` from the root-neck bounds of
  `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`, as in the proof of
  `exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_tendsto_cylinderMap`.
  These bounds hold along every subsequence, so they hold along this one. The root of the
  `BubbleTreeSpheres` is such a level, and its sphere at `∞` is its limit at infinity.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **Attached bubble trees with their spheres, for shifted cylinders, along one subsequence.**
Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_tendsto_cylinderMap`,
write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`, so that the `u_k` converge to `v` at every
point `y` with `(y.1, Int.fract y.2) ∉ Z`. There is `η₁ > 0` such that for every gap
`0 < η ≤ η₁` there is one subsequence `χ` along which, at every `z ∈ Z`, for the rescalings
`w ↦ u_{χ k}(0 + 1 • w)`, the energies of the data `0`, `K_{χ k} dt`, and the structure
`σ.J (ℓ (z.1))`:

* there is a bubble tree of mass `m z` with mass gap `η` whose levels are attached
  (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`);
* every level at `z`, with limit `q'` at infinity, whose unit disc carries an energy `a` with
  `m z ≤ a + η` is attached to `v`: `v y → q'` as `y → z`, `y ≠ z`;
* there is a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` for the root of centres `0`, scales
  `1` and point `z`, the mass `m z` and roots that are `SymplecticGeometry.IsConvergentRoot` for
  `z`, so that the energies of its spheres sum to `m z`. It is
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`, each of its levels whose map is
  constant has at least two bubbling points, the sphere of each level `a` with parent `b` has at
  `∞` the value of the sphere of `b` at the point `T.w a` where `a` is found, and `v y` tends to
  the sphere of the root at `∞` as `y → z`, `y ≠ z`. -/
theorem
    exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap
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
    (hm₀ : ∀ z ∈ Z, 0 < m z)
    (hv : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) ∧
      (∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄
        ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
          (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
        m z ≤ a + η → Tendsto v (𝓝[≠] z) (𝓝 q')) ∧
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
        T.IsBalanced η ∧
        (∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
        (∀ ⦃a b : T.ι⦄, T.parent a = some b →
          T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
        Tendsto v (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)) := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hr', hKt, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  -- The thresholds: of the sum over a tree, of the neck at the root, of the attachment of a root
  -- level to the limit, and of the attachment of the levels with a convergent root to their
  -- children, for each of the finitely many frozen structures.
  obtain ⟨δa, hδa, hsum⟩ :=
    σ.isNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  obtain ⟨δb, hδb, hneck⟩ :=
    exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap he he_inj hZ
      hvper hvint hm
  obtain ⟨δr, hδr, hroot⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  have hatt (z : ℝ × ℝ) :=
    σ.isNondegenerate.exists_pos_forall_isAttachedChild_parametric
      (J₀ := σ.J (ℓ.curve z.1)) (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC
      (isCompact_closedBall 0 S) hF
  choose δz hδz hatt using hatt
  obtain ⟨δc, hδcz, hδc⟩ := (((eventually_all_finset Z).2 fun z _ ↦
    nhdsWithin_le_nhds (gt_mem_nhds (hδz z))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨η₀, hη₀, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap he he_inj hℓ hZ
      hvper hvint hm hm₀
  have hδ : 0 < min (min δa δb) (min δr δc) := lt_min (lt_min hδa hδb) (lt_min hδr hδc)
  refine ⟨min η₀ (min (min δa δb) (min δr δc) / 2), lt_min hη₀ (half_pos hδ),
    fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min (min δa δb) (min δr δc) :=
    (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hηa : η < δa := hηδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hηb : η < δb := hηδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hηr : η < δr := hηδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η < δc := hηδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- The trees, along a further subsequence on which the parameters converge.
  obtain ⟨χ₀, hχ₀, hT⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  obtain ⟨r₁, -, ψ, hψ, hrψ⟩ := hC.tendsto_subseq fun k ↦ hrC (χ₀ k)
  obtain ⟨χ, hχ, hrχ, hTχ⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun k ↦ r (χ k)) atTop (𝓝 r₁) ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) :=
    ⟨χ₀ ∘ ψ, hχ₀.comp hψ, hrψ, fun z hz ↦ (hT z hz).comp_strictMono hψ⟩
  refine ⟨χ, hχ, fun z hz ↦ ?_⟩
  -- The shifted cylinders are smooth solutions of the Floer equation for the data at the
  -- parameters `r_{χ k}`, with energy densities integrable on balls.
  have hu (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) :=
    (x k).contMDiff_cylinderMap_comp_add (i k) (c k)
  have hu3 : ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
      (fun w : ℝ × ℝ ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (ball 0 S) :=
    .of_forall fun k ↦ ((hu (χ k)).of_le (by simp)).contMDiffOn
  have hfl := Eventually.of_forall (f := atTop) fun k (y : ℝ × ℝ) (_ : y ∈ ball (0 : ℝ × ℝ) S) ↦
    (x (χ k)).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i (χ k)) (hr' (χ k)) y
  have hint (k : ℕ) (y : ℝ × ℝ) (R : ℝ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (σ.cylinderKt φ (r k)) (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) (ball y R) :=
    (((x k).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r k) (i k) (c k)
      ).continuousOn.integrableOn_compact (isCompact_closedBall y R)).mono_set
      ball_subset_closedBall
  have hpC : ∀ᶠ k in atTop, r (χ k) ∈ C := .of_forall fun k ↦ hrC (χ k)
  have hK : (fun k ↦ σ.cylinderKt φ (r (χ k))) = fun k w ↦
      σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2) :=
    funext fun k ↦ hKt (χ k)
  -- Every level of the identity rescaling that keeps the mass `m z` up to `η` is attached to the
  -- limit `v`: near `z`, the points other than `z` do not lie over `Z`, and there the shifted
  -- cylinders converge to `v`.
  have hlim : ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
      m z ≤ a + η → Tendsto v (𝓝[≠] z) (𝓝 q') := by
    intro ε' s' Z' v' q' m' a hlev hmη
    obtain ⟨hout, hann, hin⟩ :=
      eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap he.continuous he_inj hZ
        hvper hvint hm hχ hz hlev
    have hlev' := hlev
    rw [← hK] at hlev'
    refine hroot (p := fun k ↦ r (χ k)) hlev' le_rfl hpC isOpen_ball ball_subset_closedBall
      (hS hz) hu3 hfl (by simpa only [hKt] using hout) (by simpa only [hKt] using hann hmη hηr)
      (by simpa only [hKt] using hin) ?_
    filter_upwards [eventually_nhdsNE_fract_snd_notMem Z z] with y hy
    simpa only [comp_def] using ((he.continuous.tendsto _).comp (hv _ hy)).comp hχ.tendsto_atTop
  -- The energy density of the limit has period one in `t`, so it is integrable near `z`, and its
  -- energy over the punctured balls about `z` tends to `0`.
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (prod_mem_nhds univ_mem
    (Ioo_mem_nhds (by linarith [(hZ hz).2.1]) (hZ hz).2.2) : univ ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 z)
  have hg : Tendsto (fun r ↦ ∫ y in ball z r \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hρ
      ((ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic 0 (fun _ _ ↦ rfl)
        (σ.flowLineHamiltonian_add_one ℓ) hvper hvint).mono_set
          (sdiff_subset.trans (by simpa only [zero_sub, zero_add] using hρsub)))
  have hTz := hTχ z hz
  rw [← hK] at hTz hlim ⊢
  -- Every level whose root is an `IsConvergentRoot` for `z` is attached to its children.
  have hattz := hatt z (p := fun k ↦ r (χ k)) (Ω := ball 0 S) (c₀ := z)
    (hηc.trans (hδcz z hz)) hrχ hpC isOpen_ball ball_subset_closedBall (hS hz) hu3 hfl
    (.of_forall fun k ↦ hint _ 0 S)
  refine ⟨hTz.isBubbleTreeWith_of_imp (IsConvergentRoot z) (IsConvergentRoot.zero_one z)
    (fun _ _ _ _ _ _ _ _ _ _ hl hP z' _ ↦ hl.isConvergentRoot hP z')
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hattz hl hP), hlim, ?_⟩
  -- The spheres of the levels, as in the proof of the energy theorem: the mass concentrates at
  -- `z`, and the neck between the limit and a root level carries vanishing energy.
  obtain ⟨T, hbal, htwo⟩ := hsum (p := fun k ↦ r (χ k)) (Ω := ball 0 S) (c₀ := z) hTz
    hη hηa (hm₀ z hz) hrχ hpC isOpen_ball ball_subset_closedBall (hS hz) hu3 hfl
    (.of_forall fun k ↦ hint _ 0 S) (IsConvergentRoot.zero_one z) hg
    (by
      filter_upwards [hm z hz] with ε hε
      simpa only [zero_add, one_smul, one_mul, comp_def, hKt] using hε.comp hχ.tendsto_atTop)
    ⟨fun ε' s' Z' v' q' m' a hl hmη η' hη' ↦ by
      rw [hK] at hl
      simpa only [zero_add, one_smul, one_mul, mul_one, comp_apply, hKt] using
        hneck hχ hz hl hmη hηb le_rfl η' hη'⟩
  refine ⟨T, hbal, htwo, fun a b hab ↦ ?_, ?_⟩
  · exact T.sphere_infty_eq_of_parent_eq_some hab
      (hattz (T.isBubbleLevel b) (T.prop b) _ (T.mapsTo_w b hab)) (hbal.unit a).2
  · -- The root of `T` is a level of the identity rescaling that keeps the mass `m z` up to `η`.
    have hl := T.isBubbleLevel T.root
    rw [T.s_root, T.ε_root, T.w_root] at hl
    rw [T.sphere_infty]
    exact hlim hl (T.mass_root.ge.trans (hbal.unit T.root).2)

end SymplecticGeometry.Floer.Trajectory

end
