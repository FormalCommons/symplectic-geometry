/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostLevel
import TauCeti.MeasureTheory.Integral.EnergyConcentration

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
  `v` over `B_r(z) \ {z}`, which tends to `0` by Tau Ceti's
  `TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero` since the energy density of `v`
  has period one in `t` and is integrable over the strip;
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

open Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {p : DiscCappedOrbit ω (σ.vertexH 0)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **No energy is lost on the necks of the bubble trees of shifted cylinders.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` such that for every gap
`η` with `0 < η ≤ η₁` there is one subsequence `χ` along which every `z ∈ Z` carries a bubble
tree of mass `m z` with mass gap `η`, for the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, the energies of
the data `0`, `K_{χ k} dt`, and the structure `σ.J (ℓ (z.1))`, and:

* there are finitely many levels of these rescalings, indexed by a finite type `ι`, each with
  eventually positive converging scales and with centres whose point at the root tends to `z`;
* each level has a mass; one of them, `i₀`, has root centres `0`, root scales `1`, root point `z`
  and mass `m z`, and every other one is the child, at a bubbling point of another level, with the
  mass of that bubbling point; conversely, every bubbling point of a listed level has such a child
  among them;
* the masses of the bubbling points of each level lie between `η` and its mass minus `η`, and its
  mass is the area of its map plus the masses of its bubbling points;
* each level whose map is constant has at least two bubbling points;
* their spheres `Vᵢ`, the smooth pseudoholomorphic maps of `OnePoint ℂ` that are the maps of the
  levels on the plane and their limits at `∞`, have as energies `TauCeti.SmoothTwoForm.energy`
  the areas of the maps of the levels, and these energies sum to `m z`.

None of the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`
is taken: between two levels they are derived as in
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`, and between
the limit cylinder and the root as in
`exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_and_eq_sum_energy_cylinderMap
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
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) ∧
      ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
        (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
        (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ) (mᵢ : ι → ℝ)
        (Vᵢ : ι → OnePoint ℂ → M),
        (∀ j, SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
            (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
            (σ.J (ℓ.curve z.1)) e
            (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (sᵢ j) (εᵢ j) (wᵢ j)
            (εᵢ' j) (sᵢ' j) (Zᵢ j) (vᵢ j) (qᵢ j) (mᵢ' j) (aᵢ j) ∧
          ((∀ᶠ k in atTop, 0 < εᵢ j k) ∧ (∃ ε₀, Tendsto (εᵢ j) atTop (𝓝 ε₀)) ∧
            Tendsto (fun k ↦ sᵢ j k + εᵢ j k • wᵢ j) atTop (𝓝 z))) ∧
        (sᵢ i₀ = (fun _ ↦ 0) ∧ εᵢ i₀ = (fun _ ↦ 1) ∧ wᵢ i₀ = z ∧ mᵢ i₀ = m z) ∧
        (∀ j ≠ i₀, ∃ j', wᵢ j ∈ Zᵢ j' ∧ sᵢ j = (fun k ↦ sᵢ j' k + εᵢ j' k • sᵢ' j' k) ∧
          εᵢ j = (fun k ↦ εᵢ j' k * εᵢ' j' k) ∧ mᵢ j = mᵢ' j' (wᵢ j)) ∧
        (∀ j', ∀ w ∈ Zᵢ j', ∃ j ≠ i₀, wᵢ j = w ∧
          sᵢ j = (fun k ↦ sᵢ j' k + εᵢ j' k • sᵢ' j' k) ∧
          εᵢ j = (fun k ↦ εᵢ j' k * εᵢ' j' k) ∧ mᵢ j = mᵢ' j' w) ∧
        (∀ j, ∀ w ∈ Zᵢ j, η ≤ mᵢ' j w ∧ mᵢ' j w + η ≤ mᵢ j) ∧
        (∀ j, mᵢ j = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ j) y) +
          ∑ w ∈ Zᵢ j, mᵢ' j w) ∧
        (∀ j, (∀ y y', vᵢ j y = vᵢ j y') → 2 ≤ (Zᵢ j).card) ∧
        (∀ j, (∀ w : ℂ, Vᵢ j w = vᵢ j (equivRealProdCLM w)) ∧ Vᵢ j ∞ = qᵢ j ∧
          ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (Vᵢ j) ∧
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J (ℓ.curve z.1)) (Vᵢ j) ∧
          ω.energy (σ.J (ℓ.curve z.1))
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
                (finCongr ((finrank_real_of_complex ℂ).symm.trans
                  Complex.finrank_real_complex))) (Vᵢ j) =
            ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ j) y) ∧
        m z = ∑ j, ω.energy (σ.J (ℓ.curve z.1))
            (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
              (finCongr ((finrank_real_of_complex ℂ).symm.trans
                Complex.finrank_real_complex))) (Vᵢ j) := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hr', hKt, hS, hF⟩ :=
    exists_isCompact_mem_cylinderKt_eq_isUniformFloerData_closedBall (x := x) he i c Z
  -- The thresholds of the sum over a tree and of the neck at the root, and the trees.
  obtain ⟨δa, hδa, hsum⟩ :=
    σ.isNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  obtain ⟨δb, hδb, hneck⟩ :=
    exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap he he_inj hZ
      hvper hvint hm
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_cylinderMap he he_inj hℓ hZ
      hvper hvint hm hm₀
  have hδ : 0 < min δa δb := lt_min hδa hδb
  refine ⟨min η₁ (min δa δb / 2), lt_min hη₁ (half_pos hδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min δa δb := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  obtain ⟨χ₀, hχ₀, hT⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  -- A further subsequence along which the parameters converge.
  obtain ⟨r₁, -, ψ, hψ, hrψ⟩ := hC.tendsto_subseq fun k ↦ hrC (χ₀ k)
  refine ⟨χ₀ ∘ ψ, hχ₀.comp hψ, fun z hz ↦ ?_⟩
  have hTz := (hT z hz).comp_strictMono hψ
  simp only [comp_def] at hTz
  refine ⟨hTz, ?_⟩
  -- The levels of the tree at `z`, with their masses, the identity at each and the bound at its
  -- ghost levels, and then the spheres of the levels.
  suffices hlev : ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (sᵢ : ι → ℕ → ℝ × ℝ) (εᵢ : ι → ℕ → ℝ)
      (wᵢ : ι → ℝ × ℝ) (εᵢ' : ι → ℕ → ℝ) (sᵢ' : ι → ℕ → ℝ × ℝ) (Zᵢ : ι → Finset (ℝ × ℝ))
      (vᵢ : ι → ℝ × ℝ → M) (qᵢ : ι → M) (mᵢ' : ι → ℝ × ℝ → ℝ) (aᵢ : ι → ℝ) (mᵢ : ι → ℝ),
      (∀ j, SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ₀ (ψ k))).flowLine (i (χ₀ (ψ k))))
            (c (χ₀ (ψ k)) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ₀ (ψ k))).cylinderMap (i (χ₀ (ψ k))) (c (χ₀ (ψ k)) + w.1, w.2))
          (sᵢ j) (εᵢ j) (wᵢ j) (εᵢ' j) (sᵢ' j) (Zᵢ j) (vᵢ j) (qᵢ j) (mᵢ' j) (aᵢ j) ∧
        ((∀ᶠ k in atTop, 0 < εᵢ j k) ∧ (∃ ε₀, Tendsto (εᵢ j) atTop (𝓝 ε₀)) ∧
          Tendsto (fun k ↦ sᵢ j k + εᵢ j k • wᵢ j) atTop (𝓝 z))) ∧
      (sᵢ i₀ = (fun _ ↦ 0) ∧ εᵢ i₀ = (fun _ ↦ 1) ∧ wᵢ i₀ = z ∧ mᵢ i₀ = m z) ∧
      (∀ j ≠ i₀, ∃ j', wᵢ j ∈ Zᵢ j' ∧ sᵢ j = (fun k ↦ sᵢ j' k + εᵢ j' k • sᵢ' j' k) ∧
        εᵢ j = (fun k ↦ εᵢ j' k * εᵢ' j' k) ∧ mᵢ j = mᵢ' j' (wᵢ j)) ∧
      (∀ j', ∀ w ∈ Zᵢ j', ∃ j ≠ i₀, wᵢ j = w ∧ sᵢ j = (fun k ↦ sᵢ j' k + εᵢ j' k • sᵢ' j' k) ∧
        εᵢ j = (fun k ↦ εᵢ j' k * εᵢ' j' k) ∧ mᵢ j = mᵢ' j' w) ∧
      (∀ j, ∀ w ∈ Zᵢ j, η ≤ mᵢ' j w ∧ mᵢ' j w + η ≤ mᵢ j) ∧
      (∀ j, mᵢ j = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ j) y) +
        ∑ w ∈ Zᵢ j, mᵢ' j w) ∧
      (m z = ∑ j, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (vᵢ j) y) ∧
      ∀ j, (∀ y y', vᵢ j y = vᵢ j y') → 2 ≤ (Zᵢ j).card by
    obtain ⟨ι, _, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, mᵢ, hlev, hroot, hpar, hclos,
      hgap, hid, hsum, hghost⟩ := hlev
    choose Vᵢ hVv hVq hV hVh hE using fun j ↦
      (hlev j).1.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq
    refine ⟨ι, inferInstance, i₀, sᵢ, εᵢ, wᵢ, εᵢ', sᵢ', Zᵢ, vᵢ, qᵢ, mᵢ', aᵢ, mᵢ, Vᵢ, hlev, hroot,
      hpar, hclos, hgap, hid, hghost, fun j ↦ ⟨hVv j, hVq j, hV j, hVh j, hE j⟩, ?_⟩
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ (hE j).symm
  -- The energy densities of the shifted cylinders are continuous, so integrable on balls.
  have hint (k : ℕ) (y : ℝ × ℝ) (R : ℝ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (σ.cylinderKt φ (r k)) (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) (ball y R) :=
    (((x k).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r k) (i k) (c k)
      ).continuousOn.integrableOn_compact (isCompact_closedBall y R)).mono_set
      ball_subset_closedBall
  -- The energy density of the limit has period one in `t`, so it is integrable near `z`, and its
  -- energy over the punctured balls about `z` tends to `0`.
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (prod_mem_nhds univ_mem
    (Ioo_mem_nhds (by linarith [(hZ hz).2.1]) (hZ hz).2.2) : univ ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 z)
  have hg : Tendsto (fun r ↦ ∫ y in ball z r \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hρ
      ((ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic (fun _ _ ↦ rfl)
        (σ.flowLineHamiltonian_add_one ℓ) hvper hvint).mono_set (sdiff_subset.trans hρsub))
  -- The Hamiltonians of the shifted cylinders are those of the data at the parameters.
  have hK : (fun k ↦ σ.cylinderKt φ (r (χ₀ (ψ k)))) = fun k w ↦
      σ.flowLineHamiltonian ((x (χ₀ (ψ k))).flowLine (i (χ₀ (ψ k)))) (c (χ₀ (ψ k)) + w.1, w.2) :=
    funext fun k ↦ hKt (χ₀ (ψ k))
  rw [← hK] at hTz ⊢
  refine hsum (p := fun k ↦ r (χ₀ (ψ k))) (Ω := ball 0 S) (c₀ := z) hTz
    hη (hηδ.trans_le (min_le_left _ _)) (hm₀ z hz) hrψ (.of_forall fun k ↦ hrC _) isOpen_ball
    ball_subset_closedBall (hS hz)
    (.of_forall fun k ↦ (((x _).contMDiff_cylinderMap_comp_add (i _) (c _)).of_le
      (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      (x _).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i _) (hr' _) y)
    (.of_forall fun k ↦ hint _ 0 S) (.of_forall fun _ ↦ one_pos) tendsto_const_nhds
    (by simp) hg ?_
    ⟨fun ε' s' Z' v' q' m' a hl hmη η' hη' ↦ ?_⟩
  · -- The mass concentrates at `z`.
    filter_upwards [hm z hz] with ε hε
    simpa only [zero_add, one_smul, one_mul, comp_def, hKt] using
      hε.comp ((hχ₀.comp hψ).tendsto_atTop)
  · -- The neck between the limit and a root level.
    rw [hK] at hl
    simpa only [zero_add, one_smul, one_mul, mul_one, comp_apply, hKt] using
      hneck (hχ₀.comp hψ) hz hl hmη (hηδ.trans_le (min_le_right _ _)) le_rfl η' hη'

end SymplecticGeometry.Floer.Trajectory

end
