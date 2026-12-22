/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Chart
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Neck estimates in a closed manifold for Floer data over a parameter window

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the Floer data `J_p(z, x)`,
`K_{s,p}`, `K_{t,p}` depend on a parameter `p` of a finite-dimensional real normed space `P`,
jointly `C²` in the parameter, the domain point and the chart coordinate on `W × (chart target)`
for an open set `W ⊆ P × (ℝ × ℝ)`. Let `C` be a compact window of parameters and `D` a compact
window of the domain with `C × D ⊆ W`, over which the structures are tamed by `ω` and uniformly
tame with respect to an injective differentiable map `e : M → F` and the Hamiltonian vector
fields are bounded through `e`. Tau Ceti proves the two neck estimates below
for data without a parameter; this file proves them with thresholds that serve every parameter of
`C`, for solutions of the Floer equation for `J_p`, `K_{s,p}`, `K_{t,p}` with `p ∈ C`:

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric`:
  a long annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` inside an annulus `a / 4 ≤ |w - w₀| ≤ 2b` of small
  energy, with `b²` small, has image of small diameter through `e`;
* `IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric`, in the same
  namespace: under the same hypotheses and `0 < a ≤ b`, the energy of the neck `a ≤ |w - w₀| ≤ b`
  is at most `C' (E_a + E_b + b²)`, for the energies `E_a`, `E_b` of its two collars.

Both proofs go by contradiction, through one private step along a sequence of annuli at parameters
in `C` whose energies and outer radii tend to `0`: along a subsequence the images shrink, and the
neck energies are eventually controlled by the collars with one constant.

The proofs adapt those of Tau Ceti's
`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt` and
`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`, and of their private
steps `IsNondegenerate.exists_pos_estimates_inChartAt`,
`IsNondegenerate.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus`,
`IsNondegenerate.tendsto_setIntegral_annulus_and_tendsto_of_floer` and
`IsNondegenerate.exists_strictMono_annulus_of_lt_one_div`, all in the namespace
`TauCeti.SmoothTwoForm` of `TauCeti/Geometry/Symplectic/Floer/Compactness/Annulus/Closed.lean`.
The arguments go by contradiction along a sequence of annuli; here the sequence also carries
parameters `pₙ ∈ C`, of which a subsequence converges to some `p₀ ∈ C`, and the estimates in a
chart are those for nearby parameters,
`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt_parametric` and
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt_parametric`,
at `p₀`. They are applied on the open set where the structures tame `ω`, which contains the
point at `p₀` since taming is open
(`TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_inter_setOf_tames_inChartAt`). The scaled energy
density and the circles are controlled by Tau Ceti's estimates over a parameter window,
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus` and
`IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus`. The step that Tau Ceti's proofs use
as it stands, `exists_strictMono_tendsto_of_shrinking_annuli`, is copied from Tau Ceti in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Annulus/Closed.lean`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (long cylinders of small energy) and Section 8.1 (the inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [CompactSpace M] in
/-- **The estimates in a chart with a common radius, for nearby parameters.** Let `q ∈ M` and
`(p₀, z₁) ∈ W`, with `J_{p₀}(z₁, q)` tamed by `ω`. There is `r > 0`, with the closed ball of
radius `r` about `φ q` in the target of the chart `φ` at `q`, for which both the small-image
estimate and the collar control in the chart hold for every parameter within `r` of `p₀`, for
annuli within `r` of `z₁` mapped into the chart within `r` of `φ q`. -/
private theorem IsNondegenerate.exists_pos_estimates_inChartAt_parametric
    (hω : ω.IsNondegenerate) {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (q : M) {p₀ : P} {z₁ : ℝ × ℝ} (hz₁ : (p₀, z₁) ∈ W)
    (hJt : (hω.symplecticFormAt q).Tames (J p₀ z₁ q)) :
    ∃ r > 0, closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      (∀ ε > 0, ∃ δ > 0, ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄
        ⦃a b : ℝ⦄, 0 < a → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
        IntegrableOn (fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w))
          {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
        ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b < δ →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ) →
        ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
            ε) ∧
      ∃ δ > 0, ∃ K, ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄
      ⦃a b : ℝ⦄, a ≤ b → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w))
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} →
      ∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ →
      ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      0 ≤ ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ≤
        K * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) + b ^ 2) := by
  -- The chart estimates are applied on the open set where the structures tame `ω`.
  set W' := W ×ˢ (extChartAt I q).target ∩ {y | (hω.symplecticFormAt
    ((extChartAt I q).symm y.2)).Tames (J y.1.1 y.1.2 ((extChartAt I q).symm y.2))}
  have hW'W : W' ⊆ W ×ˢ (extChartAt I q).target := inter_subset_left
  have hWo : IsOpen W' := hω.isOpen_inter_setOf_tames_inChartAt
    (hW.prod (isOpen_extChartAt_target q)) (fun y hy ↦ hy.2) (hJ q).continuousOn
  have hq₀ : ((p₀, z₁), extChartAt I q q) ∈ W' :=
    ⟨⟨hz₁, mem_extChartAt_target q⟩, by
      rwa [mem_ofPred_eq, (extChartAt I q).left_inv (mem_extChartAt_source q)]⟩
  obtain ⟨r₁, hr₁, hdiam⟩ :=
    hω.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt_parametric q hWo
      ((hJ q).mono hW'W) ((hXs q).mono hW'W) ((hXt q).mono hW'W) (fun y hy ↦ hy.2) hq₀
      (mem_extChartAt_target q)
  obtain ⟨r₂, hr₂, δ, hδ, K, hcol⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt_parametric q hWo
      ((hJ q).mono hW'W) ((hXs q).mono hW'W) ((hXt q).mono hW'W) (fun y hy ↦ hy.2) hq₀
      (mem_extChartAt_target q)
  obtain ⟨r₃, hr₃, hr₃t⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := I) q).mem_nhds (mem_extChartAt_target (I := I) q))
  -- Both estimates remain true for the smaller radius `r`.
  set r := min (min r₁ r₂) r₃
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r, lt_min (lt_min hr₁ hr₂) hr₃,
    (closedBall_subset_closedBall (min_le_right _ _)).trans hr₃t, fun ε hε ↦ ?_, δ, hδ, K,
    fun p hp u U w₀ a b hab hU hu hfl hAU hAK ↦
      hcol p (closedBall_subset_closedBall hrr₂ hp) hab hU hu hfl
        (fun w hw ↦ ⟨(hAU w hw).1, closedBall_subset_closedBall hrr₂ (hAU w hw).2⟩)
        fun w hw ↦ ⟨(hAK hw).1, closedBall_subset_closedBall hrr₂ (hAK hw).2⟩⟩
  obtain ⟨δ', hδ', h⟩ := hdiam ε hε
  exact ⟨δ', hδ', fun p hp u U w₀ a b ha hU hu hfl hAU hAK ↦
    h p (closedBall_subset_closedBall hrr₁ hp) ha hU hu hfl
      (fun w hw ↦ ⟨(hAU w hw).1, closedBall_subset_closedBall hrr₁ (hAU w hw).2⟩)
      fun w hw ↦ ⟨(hAK hw).1, closedBall_subset_closedBall hrr₁ (hAK hw).2⟩⟩

/-- **A neck whose inner circle is mapped near the centre of a chart lies in the chart, for
parameters near `p₀`.** Let `φ` be the chart at `q ∈ M`, let `r > 0` with the closed ball of radius
`r` about `φ q` in its target, and let the small-image estimate in the chart hold for parameters
within `r` of `p₀`, for annuli within `r` of `z₁` mapped within `r` of `φ q`, as given by
`IsNondegenerate.exists_pos_estimates_inChartAt_parametric`. For every `ε > 0` there is `δ > 0`
with the following property, for every parameter `p ∈ C` within `r` of `p₀`. Suppose that a `C³`
map `u` solves, for the data at `p`, the Floer equation on an open set `Ω ⊆ D` containing
the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a`, within `r` of `z₁`, and let `u` map the point
`w₀ + a / 2` into the chart within `r / 8` of `φ q`. If the energy of the annulus is less than
`δ` and `b < δ`, then `u` maps the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` into the chart, within `r`
of `φ q`, to a set of diameter less than `ε`. -/
private theorem IsNondegenerate.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {q : M} {p₀ : P} {z₁ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hrt : closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target)
    (hchart : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄
        ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
        IntegrableOn (fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w))
          {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
        ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b < δ →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ) →
        ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
            ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ C, p ∈ closedBall p₀ r → ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄
      ⦃a b : ℝ⦄, 0 < a → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        equivRealProdCLM w ∈ Ω ∩ closedBall z₁ r) →
      u (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) ∈
        (extChartAt I q).source ∩ extChartAt I q ⁻¹' ball (extChartAt I q q) (r / 8) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b < δ →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) ∧
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧
        ‖w - w₀‖ ≤ 3 * b / 2},
        ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
          ε := by
  set φ := extChartAt I q
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) :=
    (isCompact_closedBall (φ q) ρ).isClosed_extChartAt_source_inter_preimage q
      ((closedBall_subset_closedBall hρ).trans hrt)
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (by linarith : r / 8 ≤ r)) ((continuousOn_extChartAt q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) (isOpen_ball (x := φ q) (ε := r / 4)))
    fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  -- One diameter bound both keeps the image in the chart and gives the requested precision.
  obtain ⟨δ₁, hδ₁, hdiam⟩ := hchart (min (r / 4) ε) (lt_min (by positivity) hε)
  obtain ⟨δ₂, hδ₂, hsq⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus he he_inj hW
    hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt hδ₁
  obtain ⟨δ₃, hδ₃, hcirc⟩ := hω.exists_pos_forall_dist_lt_circle_of_annulus he he_inj hW hC hD
    hCDW hJ hXs hXt hJt hc hJc hBs hBt hm
  refine ⟨min (δ₁ / 2) (min (min δ₂ δ₃) 1), by positivity, fun p hpC hp u Ω w₀ a b ha hΩ hΩD hu
    hfl hAΩ hpS hE hb ↦ ?_⟩
  rcases lt_or_ge (3 * b) a with hab | hab
  · constructor <;> rintro w ⟨h₁, h₂⟩ <;> linarith
  rw [lt_min_iff, lt_min_iff] at hE hb
  have hAU := fun w hw ↦ (hAΩ w hw).1
  have hb2 : b ^ 2 < min δ₂ δ₃ := by nlinarith [hb.2.1, hb.2.2, min_le_right (min δ₂ δ₃) 1]
  have hsq' := hsq hpC hΩ hΩD hu hfl hAU (hE.2.1.trans_le (min_le_left _ _))
    (hb2.trans_le (min_le_left _ _))
  have hcirc' := hcirc hpC hΩ hΩD hu hfl hAU (hE.2.1.trans_le (min_le_right _ _))
    (hb2.trans_le (min_le_right _ _))
  have hi := integrableOn_floerEnergyDensity_annulus (V := Ω)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
      fun y hy ↦ ⟨hCDW ⟨hpC, hΩD hy.1⟩, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
      fun y hy ↦ ⟨hCDW ⟨hpC, hΩD hy.1⟩, hy.2⟩) hΩ subset_rfl (hu.of_le (by norm_num)) hAU
  set A := fun t : ℝ ↦ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t}
  have hsub {t : ℝ} (ht : t ≤ 3 * b / 2) : A t ⊆ {w | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b} :=
    setOf_le_norm_sub_le_subset (by linarith) (by linarith)
  have key (t : ℝ) (ht : t ≤ 3 * b / 2) (hS : MapsTo (fun w ↦ u (equivRealProdCLM w)) (A t)
      (φ.source ∩ φ ⁻¹' closedBall (φ q) r)) := by
    have hle := hω.setIntegral_annulus_le_setIntegral_annulus hfl
      (fun y hy ↦ hJt p hpC y (hΩD hy) _) hAU hi (hsub ht)
    exact hdiam p hp (half_pos ha) hΩ hu hfl (fun w hw ↦ hAΩ w (hsub ht hw)) hS
      (hi.mono_set (hsub ht)) (hle.trans_lt (by linarith [hE.1])) (by linarith [hb.1])
      (fun w hw ↦ hsq' w ⟨hw.1, hw.2.trans ht⟩)
  have hp' : ‖w₀ + ((a / 2 : ℝ) : ℂ) - w₀‖ = a / 2 := by
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos ha)]
  have hloc := mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (isOpen_extChartAt_source q)
    (continuousOn_extChartAt q) hr (hScl (by linarith)) (half_pos ha).le
    (hu.continuousOn.comp equivRealProdCLM.continuous.continuousOn
      fun w hw ↦ hAU w (hsub le_rfl hw)) hpS
    (fun z hz ↦ hsep _ _ ⟨hpS.1, ball_subset_closedBall hpS.2⟩
      (hcirc' _ (half_pos ha) le_rfl (by linarith) z _ hz hp'))
    fun t ht hS z hz ↦ (lt_min_iff.mp (key t ht hS z hz _ ⟨hp'.ge, hp'.le.trans
      (hz.1.trans hz.2)⟩)).1.le
  have hS := hloc.mono_right (inter_subset_inter_right φ.source
    (preimage_mono (closedBall_subset_closedBall (by linarith : 3 * r / 8 ≤ r))))
  exact ⟨hS, fun w hw z hz ↦ (lt_min_iff.mp (key _ le_rfl hS w hw z hz)).2⟩

/-- **The neck estimates along a sequence, with parameters in a compact window.** Let `uₙ` be `C³`
solutions of the Floer equation for the data at parameters `pₙ ∈ C` on open sets `Ωₙ ⊆ D`
containing the annuli `aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`, `0 < aₙ ≤ 3bₙ`, whose energies and `bₙ²` are less
than `1 / (n + 1)`. Then along a subsequence the images of the annuli
`aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` have diameters through `e` tending to `0`, and there is a constant
`K` such that eventually, if `aₙ ≤ bₙ`, the energy of the neck `aₙ ≤ |w - w₀ₙ| ≤ bₙ` is at most `K`
times the sum of the energies of its collars `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3aₙ / 2` and
`bₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` and of `bₙ²`.

The subsequence is chosen so that the parameters converge to some `p₀ ∈ C`, the points
`w₀ₙ + aₙ / 2` converge in the domain to some `z₁ ∈ D`, and their images converge to some `q ∈ M`;
the estimates in the chart at `q` for parameters near `p₀` then apply eventually. -/
private theorem IsNondegenerate.exists_strictMono_annulus_of_lt_one_div_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (hp : ∀ n, p n ∈ C) (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ 3 * b n) (hΩ : ∀ n, IsOpen (Ω n))
    (hΩD : ∀ n, Ω n ⊆ D) (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n))
    (hfl : ∀ n, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hAΩ : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ Ω n)
    (hE : ∀ n : ℕ, ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < 1 / (n + 1))
    (hb : ∀ n : ℕ, b n ^ 2 < 1 / (n + 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w₁ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
        ∀ w₂ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
          dist (e (u (σ k) (equivRealProdCLM w₁))) (e (u (σ k) (equivRealProdCLM w₂))) < ε) ∧
      ∃ K, ∀ᶠ k in atTop, a (σ k) ≤ b (σ k) →
        ∫ w in {w : ℂ | a (σ k) ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ b (σ k)},
            ω.floerEnergyDensity (Ks (p (σ k))) (Kt (p (σ k))) (u (σ k)) (equivRealProdCLM w) ≤
          K * ((∫ w in {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * a (σ k) / 2},
              ω.floerEnergyDensity (Ks (p (σ k))) (Kt (p (σ k))) (u (σ k))
                (equivRealProdCLM w)) +
            (∫ w in {w : ℂ | b (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
              ω.floerEnergyDensity (Ks (p (σ k))) (Kt (p (σ k))) (u (σ k))
                (equivRealProdCLM w)) + b (σ k) ^ 2) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  let A := fun n ↦ {w : ℂ | a n / 2 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 3 * b n / 2}
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : FirstCountableTopology M :=
    (hecont.isClosedEmbedding he_inj).isInducing.firstCountableTopology
  have hJtC (n : ℕ) : ∀ y ∈ Ω n, (hω.symplecticFormAt (u n y)).Tames (J (p n) y (u n y)) :=
    fun y hy ↦ hJt (p n) (hp n) y (hΩD n hy) _
  -- The energies and the outer radii tend to `0`.
  have hE₀ : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (L' w)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ setIntegral_nonneg_of_ae_restrict
      (hω.ae_nonneg_floerEnergyDensity_annulus (hfl n) (hJtC n) (hAΩ n)))
      (fun n ↦ (hE n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hb₀ : Tendsto b atTop (𝓝 0) :=
    Real.tendsto_sq_nhds_zero_iff.mp (squeeze_zero (fun n ↦ sq_nonneg (b n))
      (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  -- The parameters converge along a subsequence `τ`, then the annuli shrink along `τ ∘ σ'`.
  obtain ⟨p₀, hp₀, τ, hτ, hpτ⟩ := hC.tendsto_subseq hp
  obtain ⟨σ', hσ', q, z₁, hz₁, hq, hdiscs⟩ := exists_strictMono_tendsto_of_shrinking_annuli
    (u ∘ τ) hD (fun n ↦ (ha (τ n)).le) (fun n ↦ by linarith [ha (τ n), hab (τ n)])
    (fun n w hw ↦ hΩD _ (hAΩ (τ n) w hw)) (hb₀.comp hτ.tendsto_atTop)
  set σ := τ ∘ σ'
  have hσ : StrictMono σ := hτ.comp hσ'
  have hpσ : Tendsto (fun k ↦ p (σ k)) atTop (𝓝 p₀) := hpτ.comp hσ'.tendsto_atTop
  have hEσ := hE₀.comp hσ.tendsto_atTop
  have hbσ : Tendsto (fun k ↦ b (σ k)) atTop (𝓝 0) := hb₀.comp hσ.tendsto_atTop
  have hb2 : Tendsto (fun k ↦ b (σ k) ^ 2) atTop (𝓝 0) := by simpa using hbσ.pow 2
  obtain ⟨r, hr, hrt, hchart, δ₂, hδ₂, C₂, hcol⟩ :=
    hω.exists_pos_estimates_inChartAt_parametric hW hJ hXs hXt q (hCDW ⟨hp₀, hz₁⟩)
      (hJt p₀ hp₀ z₁ hz₁ q)
  have hpr : ∀ᶠ k in atTop, p (σ k) ∈ closedBall p₀ r :=
    hpσ.eventually (closedBall_mem_nhds p₀ hr)
  -- **Localization.** Eventually the annuli are mapped into the chart, with small image there.
  have hev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      MapsTo (fun w ↦ u (σ k) (L' w)) (A (σ k))
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) ∧
      ∀ w₁ ∈ A (σ k), ∀ w₂ ∈ A (σ k),
        ‖extChartAt I q (u (σ k) (L' w₁)) - extChartAt I q (u (σ k) (L' w₂))‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus_parametric he
      he_inj hW hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt hr hrt hchart hε
    have hnear := hq.eventually (inter_mem (extChartAt_source_mem_nhds (I := I) q)
      ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds
        (ball_mem_nhds _ (by positivity : 0 < r / 8))))
    filter_upwards [hdiscs hr, hnear, hEσ.eventually (gt_mem_nhds hδ),
      hbσ.eventually (gt_mem_nhds hδ), hpr] with k hdk hk hEk hbk hpk
    exact h _ (hp _) hpk (ha _) (hΩ _) (hΩD _) (hu _) (hfl _)
      (fun w hw ↦ ⟨hAΩ _ w hw, hdk w hw⟩) hk hEk hbk
  refine ⟨σ, hσ, fun ε hε ↦ ?_, C₂, ?_⟩
  · obtain ⟨δ, hδ, hg⟩ := hecont.exists_pos_forall_norm_extChartAt_sub_lt_dist_lt q hrt hε
    filter_upwards [hev hδ] with k hk w₁ hw₁ w₂ hw₂
    exact hg _ (hk.1 hw₁) _ (hk.1 hw₂) (hk.2 w₁ hw₁ w₂ hw₂)
  · -- **Collar control** in the chart, into which the annuli are eventually mapped.
    filter_upwards [hev (by positivity : 0 < r / 4), hdiscs hr, hEσ.eventually (gt_mem_nhds hδ₂),
      hb2.eventually (gt_mem_nhds hδ₂), hpr] with k hk hdk hEk hbk hpk hkab
    have hi := integrableOn_floerEnergyDensity_annulus (V := Ω (σ k))
      (Ks := Ks (p (σ k))) (Kt := Kt (p (σ k)))
      (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
        fun y hy ↦ ⟨hCDW ⟨hp (σ k), hΩD _ hy.1⟩, hy.2⟩)
      (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
        fun y hy ↦ ⟨hCDW ⟨hp (σ k), hΩD _ hy.1⟩, hy.2⟩)
      (hΩ (σ k)) subset_rfl ((hu _).of_le (by norm_num)) (hAΩ _)
    have hle {r₁ r₂ : ℝ} (h₁ : a (σ k) / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b (σ k)) :=
      hω.setIntegral_annulus_le_setIntegral_annulus (hfl (σ k)) (hJtC (σ k)) (hAΩ _) hi
        (setOf_le_norm_sub_le_subset h₁ h₂)
    have hak := ha (σ k)
    have hmid : A (σ k) ⊆ {w | a (σ k) / 4 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 2 * b (σ k)} :=
      setOf_le_norm_sub_le_subset (by linarith) (by linarith)
    exact (hcol _ hpk hkab (hΩ _) (hu _) (hfl _)
      (fun w hw ↦ ⟨hAΩ _ w (hmid hw), hdk w (hmid hw)⟩) hk.1 (hi.mono_set hmid)
      ((hle (by linarith) (by linarith)).trans_lt hEk)
      ((hle (by linarith) (by linarith)).trans_lt hEk) hbk).2

/-- **A long annulus of small energy of a Floer solution in a closed manifold has small image,
uniformly over a compact window of parameters.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`, and let `e : M → F` be an injective differentiable map into a normed
space, such as a Whitney embedding. Let the structures `J_p(z, x)` and the Hamiltonian vector
fields of `K_{s,p}` and `K_{t,p}`, read in every chart, be jointly `C²` on
`W × (chart target)` for an open set `W ⊆ P × (ℝ × ℝ)` of parameters and domain points, with `P` a
finite-dimensional real normed space. Let `C ⊆ P` and `D ⊆ ℝ × ℝ` be compact with `C × D ⊆ W`,
and over `C × D` let the structures be tamed by `ω` and uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, with `‖d e (X_{K_{s,p}})‖, ‖d e (X_{K_{t,p}})‖ ≤ B`.
For every `ε > 0` there is `δ > 0` with the following property, for every parameter `p ∈ C`.
Suppose that a `C³` map `u` solves the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p(z, u)`
on an open set `Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, read in the
complex coordinate `w` of `ℝ × ℝ`. If the energy of this annulus is less than `δ` and `b² < δ`,
then any two points of the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` have images within `ε` of each
other through `e`. The threshold does not depend on the parameter nor on the modulus `b / a`.

This is Tau Ceti's `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt` for data that
depend on a parameter. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, p ∈ C → 0 < a →
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  -- Otherwise there are solutions, at parameters in `C`, with energies and `b²` less than
  -- `1 / (n + 1)` and two points `ε` apart.
  by_contra! h
  choose p u Ω w₀ a b hp ha hΩ hΩD hu hfl hAΩ hE hb w₁ hw₁ w₂ hw₂ hdist using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨σ, -, hdiam, -⟩ := hω.exists_strictMono_annulus_of_lt_one_div_parametric he he_inj hW hC
    hD hCDW hJ hXs hXt hJt hc hJc hBs hBt hp ha
    (fun n ↦ by linarith [(hw₁ n).1, (hw₁ n).2]) hΩ hΩD hu hfl hAΩ hE hb
  obtain ⟨k, hk⟩ := (hdiam ε hε).exists
  exact (hdist (σ k)).not_gt (hk _ (hw₁ _) _ (hw₂ _))

/-- **The energy of a neck of a Floer solution in a closed manifold is controlled by its collars,
uniformly over a compact window of parameters.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric`, there are `δ > 0` and
`C'` with the following property, for every parameter `p ∈ C`. Suppose that a `C³` map `u`
solves, for the data at `p`, the Floer equation on an open set `Ω ⊆ D` containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, read in the complex coordinate `w`, with energy less than
`δ` there and with `b² < δ`. Then the energy of the neck `a ≤ |w - w₀| ≤ b` is at most
`C' (E_a + E_b + b²)`, where `E_a` and `E_b` are the energies of its collars
`a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`, whatever the parameter and the
modulus `b / a` of the neck.

This is Tau Ceti's `IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq` for
data that depend on a parameter. -/
theorem IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∃ C', ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, p ∈ C →
      0 < a → a ≤ b → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ≤
        C' * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) + b ^ 2) := by
  -- Otherwise there are solutions, at parameters in `C`, with energies and `b²` less than
  -- `1 / (n + 1)` whose necks carry more than `n (E_a + E_b + b²)`.
  by_contra! h
  choose p u Ω w₀ a b hp ha hab hΩ hΩD hu hfl hAΩ hE hb hlt using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hρ0 {n : ℕ} {r₁ r₂ : ℝ} (h₁ : a n / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b n) :
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) :=
    setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus (hfl n)
      (fun y hy ↦ hJt (p n) (hp n) y (hΩD n hy) _)
      fun w hw ↦ hAΩ n w ⟨h₁.trans hw.1, hw.2.trans h₂⟩)
  obtain ⟨σ, hσ, -, K, hK⟩ := hω.exists_strictMono_annulus_of_lt_one_div_parametric he he_inj hW
    hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt hp ha
    (fun n ↦ by linarith [ha n, hab n]) hΩ hΩD hu hfl hAΩ hE hb
  obtain ⟨k, hk, hkK⟩ := (hK.and (eventually_ge_atTop ⌈K⌉₊)).exists
  have hak := ha (σ k)
  have habk := hab (σ k)
  have hcol := add_nonneg (add_nonneg
    (hρ0 (n := σ k) (r₁ := a (σ k) / 2) (r₂ := 3 * a (σ k) / 2) (by linarith) (by linarith))
    (hρ0 (n := σ k) (r₁ := b (σ k) / 2) (r₂ := 3 * b (σ k) / 2) (by linarith) (by linarith)))
    (sq_nonneg (b (σ k)))
  have hKσ : K ≤ σ k := (Nat.le_ceil K).trans (by exact_mod_cast hkK.trans (hσ.id_le k))
  exact (hlt (σ k)).not_ge ((hk habk).trans (mul_le_mul_of_nonneg_right hKσ hcol))

end TauCeti.SmoothTwoForm

end
