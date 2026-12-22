/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostLevel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereRootNeck
import SymplecticGeometry.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# No energy is lost on the necks of the bubble trees of spheres over the simplex

The trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic` sit at the
bubbling points of the readings of smooth pseudoholomorphic spheres `w_k` in the two charts of the
Riemann sphere, the affine chart and the chart `OnePoint.invChart.symm` at `∞`, in the real
coordinates `Complex.equivRealProdCLM`: at the points `z ∈ Z` of the affine reading, with masses
`m z`, and at the points `z ∈ Z'` of the reading at `∞`, with masses `m' z`. This file shows that,
for a mass gap small enough, these trees can be chosen along one subsequence so that at every such
point the mass is the sum of the energies `TauCeti.SmoothTwoForm.energy` of the spheres of the
levels of the tree: no energy is lost on the necks, neither between two levels of the tree nor
between the limit sphere and the root. The same levels have the mass identity at each level, and
each of them whose map is constant has at least two bubbling points, so that its sphere is
stable.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`, for spheres `w_k` that are smooth and
pseudoholomorphic for the structures `σ.J b_k` with `b_k → b₀`:

* `exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`: there is
  `η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one subsequence along which every
  bubbling point of either reading carries a bubble tree of its mass with gap `η`, whose finitely
  many levels have spheres whose energies sum to that mass; the mass of each level is the area of
  its map plus the masses of its bubbling points, and each ghost level has at least two bubbling
  points.

In the namespace `SymplecticGeometry.Floer.Trajectory`, the same for the sphere components of a
sequence of trajectories, reparametrized by pseudoholomorphic diffeomorphisms of the Riemann
sphere, on the discs of `exists_pos_forall_le_exists_strictMono_isBubbleTree_sphereMap`:

* `exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_sphereMap`.

## Proof

The readings solve the Floer equation for the data `σ.J (φ p)`, `0`, `0` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData`, at parameters `p_k` with
`φ p_k = b_k` in a compact set `C`, which converge along a subsequence
(`SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`); these data
are uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`. The trees are
those of `exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint` along that subsequence.
To the tree at each point applies the library's
`IsNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/GhostLevel.lean`), on the domain
`ball 0 S` that holds the bubbling points, with root centres `0`, root scales `1`, `w₀ = c₀ = z`.
Its hypotheses at the root are:

* the concentration of the mass, with the error `g r` the energy of the limit `v` over
  `B_r(z) \ {z}`, which tends to `0` by Tau Ceti's
  `TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`, since the energy density of `v`
  is integrable near `z`;
* the vanishing of the energy of the neck between the limit and the root,
  `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereRootNeck.lean`).

The gap is taken below the thresholds of these theorems, in both charts. This follows the proof of
the library's
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTree_and_eq_sum_energy_cylinderMap`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/CylinderBubbleTree/Energy.lean`),
which does the same for the shifted cylinders of trajectories, in one chart. As in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereRootNeck`, in the chart
`c = (g • ·)` the reading of `w_k` is the affine reading of the sphere `x ↦ w_k (g • x)`, so it is
smooth, pseudoholomorphic and of integrable energy density.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where no energy is lost on the necks.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- One chart of
`exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`: for the
readings `y ↦ w_k (c y)` in real coordinates of smooth spheres `w_k`, holomorphic for the complex
structure of the Riemann sphere and the structures `σ.J (φ (p k))` with `p k ∈ C` and `p k → p₀`,
in a map `c` that is the restriction to `ℂ` of a Möbius transformation, there is `δ₀ > 0` such
that, along any subsequence, a bubble tree with gap `0 < η < δ₀` at a bubbling point `z ∈ Z ∩ V`
has levels, with their spheres, whose energies sum to `m z`, balanced for `η`, with at least two
bubbling points at each ghost level. -/
private theorem exists_pos_forall_exists_bubbleTreeSpheres_of_reading (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {U C : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : IsCompact C) (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U)
    {p : ℕ → Fin (n + 1) → ℝ} {p₀ : Fin (n + 1) → ℝ} (hpC : ∀ k, p k ∈ C)
    (hp : Tendsto p atTop (𝓝 p₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p k))) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃η : ℝ⦄,
      0 < η → η < δ₀ → ∀ z ∈ Z, z ∈ V →
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) →
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z),
        T.IsBalanced η ∧ ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card := by
  -- Data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨c₀, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU hφ he
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  -- The thresholds of the sum over a tree and of the neck at the root.
  obtain ⟨δa, hδa, hsum⟩ :=
    σ.isNondegenerate.exists_pos_forall_exists_two_le_card_of_isBubbleTree_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S)
      (hF.mono hCU (subset_univ _))
  obtain ⟨δb, hδb, hneck⟩ :=
    σ.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint (b := φ ∘ p) he
      he_inj hw hhol hc hV hvint hm
  refine ⟨min δa δb, lt_min hδa hδb, fun χ hχ J₀ η hη hηδ z hz hzV hT ↦ ?_⟩
  suffices hlev : ∃ L : SmoothTwoForm.BubbleTreeLevels ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z), L.IsBalanced η ∧
      (m z = ∑ j, ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (L.v j) y) ∧
      ∀ j, (∀ y y', L.v j y = L.v j y') → 2 ≤ (L.Z j).card by
    obtain ⟨L, hL, hsum, hghost⟩ := hlev
    obtain ⟨T, rfl⟩ := L.exists_bubbleTreeSpheres hsum
    exact ⟨T, hL, hghost⟩
  -- In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of `w_k ∘ (g • ·)`.
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : w k (g • (z : OnePoint ℂ)) =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  -- The energy density of the limit is integrable near `z`, since `Z` is a null set, so its
  -- energy over the punctured balls about `z` tends to `0`.
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV z hzV
  have hg0 : Tendsto (fun r ↦ ∫ y in ball z r \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hρ
      ((hvint.congr_set_ae (sdiff_null_ae_eq_self (Z.finite_toSet.measure_zero _)).symm).mono_set
        (sdiff_subset.trans hρV))
  refine hsum (p := p ∘ χ) (Ω := ball 0 S) (c₀ := z) hT hη (hηδ.trans_le (min_le_left _ _))
    (hm₀ z hz hzV) (hp.comp hχ.tendsto_atTop) (.of_forall fun k ↦ hpC _) isOpen_ball
    ball_subset_closedBall (hS hz)
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_forall_smul_eq (hw (χ k)) g (hwu (χ k))).of_le
        (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_smul_eq ω (hhol (χ k)) g
        (hwu (χ k)) y)
    (.of_forall fun k ↦ (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_smul_eq
      (hw (χ k)) g (hwu (χ k))).integrableOn)
    (IsConvergentRoot.zero_one z) hg0 ?_
    ⟨fun ε' s' Z' v' q' m' a hl hmη η' hη' ↦ ?_⟩
  · -- The mass concentrates at `z`.
    filter_upwards [hm z hz hzV] with ε hε
    simpa only [zero_add, one_smul, one_mul, comp_def] using hε.comp hχ.tendsto_atTop
  · -- The neck between the limit and a root level.
    simpa only [zero_add, one_smul, one_mul, mul_one] using
      hneck hχ hz hzV hl hmη (hηδ.trans_le (min_le_right _ _)) le_rfl η' hη'

/-- **No energy is lost on the necks of the bubble trees of spheres over the simplex.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint`, write `u_k` for the
affine readings `y ↦ w_k y` and `u'_k` for the readings `y ↦ w_k (invChart.symm y)` at `∞`, in the
real coordinates `Complex.equivRealProdCLM`. There is `η₁ > 0` such that for every gap `η` with
`0 < η ≤ η₁` there is one subsequence `χ` along which every point `z` of `Z` in `V` carries a
bubble tree of mass `m z` with mass gap `η` for the rescalings `y ↦ u_{χ k}(0 + 1 • y)`, the zero
Hamiltonians and the limit structure `σ.J b₀`, and these rescalings have a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` for that root and that mass:

* there are finitely many levels of these rescalings, each with a root that is a
  `SymplecticGeometry.IsConvergentRoot` for `z` and with a mass;
* one of them has root centres `0`, root scales `1`, root point `z` and mass `m z`, every other one
  is the child, at a bubbling point of another level, with the mass of that bubbling point, and
  every bubbling point of a level has such a child among them;
* their spheres, smooth pseudoholomorphic maps of `OnePoint ℂ`, have energies
  `TauCeti.SmoothTwoForm.energy` summing to `m z`.

Moreover, the levels are `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`, and each
level whose map is constant has at least two bubbling points. The same holds, along the same
subsequence, at every point `z` of `Z'` in `V'`, with the mass `m' z` and the readings `u'_k`. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {b : ℕ → orderPolytope (Fin n)} {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {V V' : Set (ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V') {Z Z' : Finset (ℝ × ℝ)}
    {v v' : ℝ × ℝ → M} {m m' : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hvint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') (V' \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm' : ∀ z ∈ Z', z ∈ V' → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m' z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) ∧
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (IsConvergentRoot z) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z),
          T.IsBalanced η ∧ ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z) ∧
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (IsConvergentRoot z)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
          T.IsBalanced η ∧ ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset, and
  -- parameters of the structures, converging along a subsequence `ψ₀`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ :=
    exists_isCompact_forall_exists_tendsto_subseq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U := hφ.of_le (by simp)
  obtain ⟨p, p₀, ψ₀, hpC, hφp, -, hψ₀, hp₀, -⟩ := hφC b
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p (ψ₀ k))))
      (w (ψ₀ k)) := by
    rw [hφp]
    exact hhol _
  have hmψ := fun z hz hzV ↦ (hm z hz hzV).mono fun _ h ↦ h.comp hψ₀.tendsto_atTop
  have hmψ' := fun z hz hzV ↦ (hm' z hz hzV).mono fun _ h ↦ h.comp hψ₀.tendsto_atTop
  -- The trees along further subsequences of `ψ₀`, and the thresholds of the sums in each chart.
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint he
    he_inj (hb.comp hψ₀.tendsto_atTop) (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) (fun k ↦ hhol _)
    hV hV' hvint hvint' hmψ hmψ' hm₀ hm₀'
  obtain ⟨δ, hδ, hsph⟩ := exists_pos_forall_exists_bubbleTreeSpheres_of_reading σ he he_inj hU
    hCU hC hφ (p := p ∘ ψ₀) (fun k ↦ hpC _) hp₀ (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) hhol'
    (c := fun z : ℂ ↦ (z : OnePoint ℂ)) ⟨1, fun z ↦ (one_smul _ _).symm⟩ hV hvint hmψ hm₀
  obtain ⟨δ', hδ', hsph'⟩ := exists_pos_forall_exists_bubbleTreeSpheres_of_reading σ he he_inj hU
    hCU hC hφ (p := p ∘ ψ₀) (fun k ↦ hpC _) hp₀ (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) hhol'
    ⟨_, invChart_symm_eq_smul⟩ hV' hvint' hmψ' hm₀'
  have hδδ : 0 < min δ δ' := lt_min hδ hδ'
  refine ⟨min η₁ (min δ δ' / 2), lt_min hη₁ (half_pos hδδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min δ δ' := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδδ)
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  exact ⟨ψ₀ ∘ χ, hψ₀.comp hχ,
    fun z hz hzV ↦ ⟨hT z hz hzV,
      hsph hχ hη (hηδ.trans_le (min_le_left _ _)) z hz hzV (hT z hz hzV)⟩,
    fun z hz hzV ↦ ⟨hT' z hz hzV,
      hsph' hχ hη (hηδ.trans_le (min_le_right _ _)) z hz hzV (hT' z hz hzV)⟩⟩

end SymplecticGeometry.Floer.JHSimplex

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {e : M → F}

/-- **No energy is lost on the necks of the bubble trees of the sphere components of
trajectories.** Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_isBubbleTree_sphereMap`, for the spheres
`w_k = x_k.sphereMap hv_k ∘ g_k` and the discs `D_s = {|z| < s}` in the real coordinates
`Complex.equivRealProdCLM`, there is `η₁ > 0` such that for every gap `η` with `0 < η ≤ η₁` there
is one subsequence `χ` along which every point `z` of `Z` in `D_r` carries a bubble tree of mass
`m z` with mass gap `η` for the affine readings of the `w_{χ k}`, the zero Hamiltonians and the
structure `σ.J b₀`, and these readings have a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` for the
root at `z` with centres `0` and scales `1` and the mass `m z`: finitely many levels, closed under
taking the child at each bubbling point, whose spheres have energies
`TauCeti.SmoothTwoForm.energy` summing to `m z`. These levels are
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`, and each level whose map is constant
has at least two bubbling points. The same holds, along the same subsequence, at every point `z` of
`Z'` in `D_{r⁻¹}`, with the mass `m' z` and the readings at `∞`. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_sphereMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → DiscCappedOrbit ω (σ.vertexH 0)} {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
    {x : ∀ k, Trajectory σ (p k) (q k)} {v : ∀ k, (x k).domain.V}
    (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg : ∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k))
    {b₀ : orderPolytope (Fin n)}
    (hb : Tendsto (fun k ↦ ((x k).flowLine ((x k).domain.attachedIndex (v k))).curve
      (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1) atTop (𝓝 b₀))
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) {Z Z' : Finset (ℝ × ℝ)} {v₀ v₀' : ℝ × ℝ → M}
    {m m' : ℝ × ℝ → ℝ}
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀)
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀')
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (equivRealProdCLM.symm y))) y)
        atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y)))
    (hm' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (invChart.symm (equivRealProdCLM.symm y)))) y)
        atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → 0 < m z)
    (hm₀' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k)) (g (χ k) (equivRealProdCLM.symm y)))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) ∧
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ (x (χ k)).sphereMap (hv (χ k)) (g (χ k) (equivRealProdCLM.symm y)))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
          T.IsBalanced η ∧ ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
      (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k))
            (g (χ k) (invChart.symm (equivRealProdCLM.symm y))))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m' z) ∧
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ (x (χ k)).sphereMap (hv (χ k))
              (g (χ k) (invChart.symm (equivRealProdCLM.symm y))))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
          T.IsBalanced η ∧ ∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) := by
  obtain ⟨hw, hhol, hD, hD', hvint, hvint'⟩ :=
    contMDiff_isPseudoholomorphic_integrableOn_sphereMap_comp hv hg hr1 hr2 hint hint'
  exact σ.exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint he he_inj
    hb hw hhol hD hD' hvint hvint' hm hm' hm₀ hm₀'

end SymplecticGeometry.Floer.Trajectory

end
