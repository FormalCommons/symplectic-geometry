/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Annulus.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Coordinates
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Neck estimates in a chart for Floer data over a parameter window

On a manifold `M` with a nondegenerate two-form `ω`, let the Floer data `J_p(z, x)`,
`K_{s,p}`, `K_{t,p}` depend on a parameter `p` of a finite-dimensional real normed space `P`.
For data without a parameter, Tau Ceti controls the energy of a neck `a ≤ |w - w₀| ≤ b` of a
Floer solution mapped into one chart by the energies of its two collars
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
namespace `TauCeti.SmoothTwoForm`), and shows that a neck of small energy and small scaled energy
density has small image in the chart
(`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`, same
namespace). This file proves both estimates with one radius `r > 0` and constants that serve
every parameter within `r` of a given one `p₀`:

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_coordinates_parametric`: near a point
  `(p₀, z₀, y₀)` of parameter, domain point and chart coordinate, linear coordinates `T` of the
  chart, chosen at that point, in which the structures `J_p` of all nearby parameters are tamed
  by one constant form, and in which solutions for the data at such `p` solve a coordinate Floer
  equation whose energy density is comparable to theirs;
* `IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt_parametric`,
  in the same namespace: the collar control;
* `IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt_parametric`,
  in the same namespace: the small image of the whole neck.

The structures need to tame `ω` only at the given point `(p₀, z₀, y₀)`: taming is open
(`IsNondegenerate.isOpen_inter_setOf_tames_inChartAt`), so the proofs shrink the open set of
triples to one on which it holds.

The proofs adapt those of Tau Ceti's
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`, of
`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`, and of
their private steps `exists_pos_forall_half_mul_norm_sq_le_symplecticForm` and
`IsNondegenerate.exists_coordinates`, in
`TauCeti/Geometry/Symplectic/Floer/Compactness/Annulus/Chart.lean`, with the parameter added:
the coordinates `T` and the radius are chosen at `(p₀, z₀, y₀)`, the energy densities are
compared over the compact window of parameters
(`IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le`,
`exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq`), and the coordinate
estimates are those of the namespace `SymplecticGeometry.Floer`, uniform over a parameter window
(`exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le_parametric` and
`exists_pos_forall_norm_sub_lt_annulus_parametric`).
The steps that Tau Ceti's proofs use as they stand are copied from Tau Ceti in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Annulus/Chart.lean`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (long cylinders of small energy) and Section 8.1 (the inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [NormedSpace ℝ P] in
/-- Linear coordinates of the chart, chosen at `(p₀, z₀, y₀)`, in which `J_p(z, y)` is tamed with
constant `1 / 2` by one constant form for all `(p, z, y)` near `(p₀, z₀, y₀)`. -/
private theorem exists_pos_forall_half_mul_norm_sq_le_symplecticForm_parametric [I.Boundaryless]
    (α : M) {W : Set ((P × (ℝ × ℝ)) × E)} (hW : IsOpen W)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α (uncurry J)) W) {p₀ : P} {z₀ : ℝ × ℝ}
    {y₀ : E} (hq₀ : ((p₀, z₀), y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      (∀ p ∈ closedBall p₀ r, ∀ z ∈ closedBall z₀ r, ∀ y ∈ closedBall y₀ r,
        ((p, z), y) ∈ W ∧ y ∈ (extChartAt I α).target) ∧
      ∀ p ∈ closedBall p₀ r, ∀ z ∈ closedBall z₀ r, ∀ y ∈ closedBall y₀ r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJc v
          (T (Floer.almostComplexInChartAt I α (uncurry J) ((p, z), y) (T.symm v))) := by
  obtain ⟨Jc, hJc, T, hev⟩ :=
    AlmostComplexStructure.exists_eventually_half_mul_norm_sq_le_symplecticForm
      (hJ.continuousAt (hW.mem_nhds hq₀))
      (Floer.almostComplexInChartAt_apply_apply hy₀ (p₀, z₀))
  have hW₁ : IsOpen (W ∩ univ ×ˢ (extChartAt I α).target) :=
    hW.inter (isOpen_univ.prod (isOpen_extChartAt_target α))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.Eventually.and (hW₁.mem_nhds ⟨hq₀, mem_univ _, hy₀⟩) hev)
  rw [← closedBall_prod_same, ← closedBall_prod_same] at hsub
  refine ⟨r, hr, Jc, hJc, T, fun p hp z hz y hy ↦ ?_, fun p hp z hz y hy ↦
    (hsub (mk_mem_prod (mk_mem_prod hp hz) hy)).2.2⟩
  have h := hsub (mk_mem_prod (mk_mem_prod hp hz) hy)
  exact ⟨h.1.1, h.1.2.2⟩

variable [FiniteDimensional ℝ P]

/-- **Floer solutions in a chart for data over a parameter window, in coordinates tamed by a
constant form.** Let the structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and
`K_{t,p}`, read in the chart at `α`, be `C²` on an open set `W` of triples `((p, z), y)` of a
parameter, a domain point and a chart coordinate, and let `((p₀, z₀), y₀) ∈ W` with `y₀` in the
chart target and `J_{p₀}(z₀, x₀)` tamed by `ω` at the point `x₀` with chart coordinate `y₀`.
There are a radius `r > 0`, linear coordinates `T` of the chart on a Euclidean space `V`, a
constant symplectic form `ω₀` compatible with an orthogonal complex structure `J₀` on `V`, and
coordinate data `J'`, `X'` on `P × ℂ × V`, `C²` on an open set `W'` containing `S × D' × K'`,
where `S` is the closed ball of radius `r` about
`p₀`, `D'` the points `w` with `equivRealProdCLM w` within `r` of `z₀`, and `K'` the image under
`T` of the closed ball of radius `r` about `y₀`, such that `J'` squares to `-1` and is tamed by `ω₀`
with constant `1 / 2` on `S × D' × K'`. Moreover, for `p ∈ S` and at every point `w` of `D'` where
a solution `u` of the Floer equation for `J_p`, `K_{s,p}`, `K_{t,p}` is defined and has chart
coordinate within `r` of `y₀`, its coordinate expression `v = T ∘ φ ∘ u ∘ equivRealProdCLM` is `C³`,
solves `∂ₜv - X'(p, w, v) i = J'(p, w, v) (∂ₛv - X'(p, w, v) 1)`, the energy density `e(u)` is
nonnegative, and `e(u)` and `‖∂ₛv‖²` bound each other up to constants `A₁`, `A₂` that do not
depend on `p`. -/
theorem IsNondegenerate.exists_coordinates_parametric [I.Boundaryless] (hω : ω.IsNondegenerate)
    (α : M) {W : Set ((P × (ℝ × ℝ)) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J)) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks)) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt)) W)
    {p₀ : P} {z₀ : ℝ × ℝ} {y₀ : E} (hq₀ : ((p₀, z₀), y₀) ∈ W)
    (hy₀ : y₀ ∈ (extChartAt I α).target)
    (hJt : (hω.symplecticFormAt ((extChartAt I α).symm y₀)).Tames
      (J p₀ z₀ ((extChartAt I α).symm y₀))) :
    ∃ r > 0, ∃ (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ω₀ : SymplecticForm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (J₀ : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (J' : P × ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (X' : P × ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (W' : Set (P × ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (A₁ A₂ : ℝ),
      0 ≤ A₁ ∧ 0 ≤ A₂ ∧ (∀ v w, ω₀ v (J₀ w) = ⟪v, w⟫) ∧ IsOpen W' ∧ ContDiffOn ℝ 2 J' W' ∧
      ContDiffOn ℝ 2 X' W' ∧
      closedBall p₀ r ×ˢ (equivRealProdCLM ⁻¹' closedBall z₀ r) ×ˢ (T '' closedBall y₀ r) ⊆ W' ∧
      (∀ p ∈ closedBall p₀ r, ∀ w ∈ equivRealProdCLM ⁻¹' closedBall z₀ r,
        ∀ x ∈ T '' closedBall y₀ r, ∀ v, J' (p, w, x) (J' (p, w, x) v) = -v) ∧
      (∀ p ∈ closedBall p₀ r, ∀ w ∈ equivRealProdCLM ⁻¹' closedBall z₀ r,
        ∀ x ∈ T '' closedBall y₀ r, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ ω₀ v (J' (p, w, x) v)) ∧
      ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄, IsOpen U →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
        ∀ ⦃w : ℂ⦄, equivRealProdCLM w ∈ U → equivRealProdCLM w ∈ closedBall z₀ r →
          u (equivRealProdCLM w) ∈ (extChartAt I α).source →
          extChartAt I α (u (equivRealProdCLM w)) ∈ closedBall y₀ r →
          ContDiffAt ℝ 3 (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w ∧
          fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w Complex.I -
              X' (p, w, T (extChartAt I α (u (equivRealProdCLM w)))) Complex.I =
            J' (p, w, T (extChartAt I α (u (equivRealProdCLM w))))
              (fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 -
                X' (p, w, T (extChartAt I α (u (equivRealProdCLM w)))) 1) ∧
          0 ≤ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ∧
          ‖fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1‖ ^ 2 ≤
            A₁ * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) + A₁ ∧
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ≤
            A₂ * ‖fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1‖ ^ 2 +
              A₂ := by
  /- Taming is open, so `W` may be shrunk to an open set on which the structures tame `ω`, and
  which still contains `((p₀, z₀), y₀)`. -/
  obtain ⟨W, hWW, hW, hq₀, hJt⟩ : ∃ W' ⊆ W, IsOpen W' ∧ ((p₀, z₀), y₀) ∈ W' ∧
      ∀ q ∈ W', (hω.symplecticFormAt ((extChartAt I α).symm q.2)).Tames
        (J q.1.1 q.1.2 ((extChartAt I α).symm q.2)) :=
    ⟨W ∩ univ ×ˢ (extChartAt I α).target ∩ {q | (hω.symplecticFormAt
      ((extChartAt I α).symm q.2)).Tames (J q.1.1 q.1.2 ((extChartAt I α).symm q.2))},
      fun q hq ↦ hq.1.1, hω.isOpen_inter_setOf_tames_inChartAt
      (hW.inter (isOpen_univ.prod (isOpen_extChartAt_target α))) (fun q hq ↦ hq.2.2)
      (hJ.continuousOn.mono inter_subset_left), ⟨⟨hq₀, mem_univ _, hy₀⟩, hJt⟩, fun q hq ↦ hq.2⟩
  replace hJ := hJ.mono hWW
  replace hXs := hXs.mono hWW
  replace hXt := hXt.mono hWW
  obtain ⟨r, hr, Jc, hJc, T, hDK, htame⟩ :=
    exists_pos_forall_half_mul_norm_sq_le_symplecticForm_parametric α hW hJ.continuousOn hq₀ hy₀
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set Φ : P × ℂ × V → (P × (ℝ × ℝ)) × E := fun q ↦ ((q.1, equivRealProdCLM q.2.1), T.symm q.2.2)
  have hΦ : ContDiff ℝ 2 Φ :=
    (contDiff_fst.prodMk (equivRealProdCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (T.symm.contDiff.comp (contDiff_snd.comp contDiff_snd))
  have hCDKW : (closedBall p₀ r ×ˢ closedBall z₀ r) ×ˢ closedBall y₀ r ⊆ W :=
    fun q hq ↦ (hDK _ hq.1.1 _ hq.1.2 _ hq.2).1
  set W₁ := W ∩ univ ×ˢ (extChartAt I α).target
  have hW₁ : IsOpen W₁ := hW.inter (isOpen_univ.prod (isOpen_extChartAt_target α))
  have hKα : closedBall y₀ r ⊆ (extChartAt I α).target :=
    fun y hy ↦ (hDK _ (mem_closedBall_self hr.le) _ (mem_closedBall_self hr.le) y hy).2
  have hJt' (p : P) (hp : p ∈ closedBall p₀ r) (z : ℝ × ℝ) (hz : z ∈ closedBall z₀ r) (y : E)
      (hy : y ∈ closedBall y₀ r) :=
    hJt ((p, z), y) (hCDKW ⟨⟨hp, hz⟩, hy⟩)
  -- The comparisons of the energy densities, over the compact window of parameters.
  obtain ⟨A, hA, B, hB, hpt⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le
    (J := J) (Ks := Ks) (Kt := Kt) α (isCompact_closedBall p₀ r) (isCompact_closedBall z₀ r)
    (isCompact_closedBall y₀ r) hKα (hJ.continuousOn.mono hCDKW) (hXs.continuousOn.mono hCDKW)
    hJt'
  obtain ⟨A', hA', B', hB', hrev⟩ :=
    ω.exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq
      (J := J) (Ks := Ks) (Kt := Kt) α (isCompact_closedBall p₀ r) (isCompact_closedBall z₀ r)
      (isCompact_closedBall y₀ r) hKα (hJ.continuousOn.mono hCDKW) (hXs.continuousOn.mono hCDKW)
  refine ⟨r, hr, T, Jc.symplecticForm hJc, Jc,
    fun q ↦ (T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α (uncurry J) (Φ q) ∘L
      (T.symm : V →L[ℝ] E),
    fun q ↦ ((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α (uncurry Ks) (uncurry Kt) (Φ q))
      ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ),
    Φ ⁻¹' W₁, ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B), A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B',
    by positivity, by positivity, fun v w ↦ by simp [hJc],
    hW₁.preimage hΦ.continuous,
    contDiffOn_const.clm_comp ((hJ.comp (hΦ.contDiffOn (s := Φ ⁻¹' W₁)) fun _ hq ↦ hq.1).clm_comp
      contDiffOn_const),
    (contDiffOn_const.clm_comp ((contDiffOn_hamiltonianOneFormInChartAt hXs hXt).comp
      (hΦ.contDiffOn (s := Φ ⁻¹' W₁)) fun _ hq ↦ hq.1)).clm_comp contDiffOn_const,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, w, x⟩ ⟨hp, hw, y, hy, rfl⟩
    have h := hDK _ hp _ hw y hy
    simp only [Φ, mem_preimage, T.symm_apply_apply]
    exact ⟨h.1, mem_univ _, h.2⟩
  · rintro p - w - x ⟨y, hy, rfl⟩ v
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply]
    rw [Floer.almostComplexInChartAt_apply_apply (hKα hy), map_neg, T.apply_symm_apply]
  · rintro p hp w hw x ⟨y, hy, rfl⟩ v
    simpa only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply] using htame p hp _ hw y hy v
  · intro p hp u U hU hu hfl w hwU hwD hws hwK
    obtain ⟨hvc, hdv, hCR⟩ := contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt T hU hu hfl hwU hws
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (equivRealProdCLM w) :=
      (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (hU.mem_nhds hwU)
    have hρ0 := hω.floerEnergyDensity_nonneg_of_tames_inChartAt (hJt' p hp) hwD hws hwK
      (hfl _ hwU)
    have h := sq_norm_le_and_le_sq_norm T hρ0 hA hB hA' hB'
      (hpt hp hwD hws hwK hmd (hfl _ hwU)) (hrev hp hwD hws hwK hmd (hfl _ hwU))
    simp only [Φ, Floer.almostComplexInChartAt_uncurry, hamiltonianOneFormInChartAt_uncurry]
    rw [hdv]
    exact ⟨hvc, hdv ▸ hCR, hρ0, h⟩

open SymplecticGeometry.Floer in
/-- **The energy of a neck of a Floer solution in a chart is controlled by its collars, uniformly
over nearby parameters.** Fix a nondegenerate two-form `ω` on `M`, and let the structures
`J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}`, read in the chart at `α`,
be `C²` on an open set `W` of triples `((p, z), y)` of a parameter in a finite-dimensional real
normed space `P`, a domain point and a chart coordinate. For every `((p₀, z₀), y₀) ∈ W` with `y₀`
in the chart target and `J_{p₀}(z₀, x₀)` tamed by `ω` at the point `x₀` with chart coordinate
`y₀`, there are `r > 0`, `δ > 0` and `C` with the following property, for every parameter `p`
within `r` of `p₀`. Let `u` be `C³` and solve the Floer equation `(du - X_K)^{0,1} = 0`
for `J_p(z, u)`, `K_{s,p}`, `K_{t,p}` on an
open set `U`, which contains the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`, `a ≤ b`, read in the complex
coordinate of `ℝ × ℝ`, within `r` of `z₀`. Let `u` map the annulus into the chart source, with chart
coordinates within `r` of `y₀`, and let the energy density
`e(u) = ω(∂ₛu - X_{K_{s,p}}, ∂ₜu - X_{K_{t,p}})` be integrable on it. If the energies `E_a`, `E_b`
of the collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2` are less than `δ`, and
`b² < δ`, then the energy of the neck `a ≤ |w - w₀| ≤ b` is nonnegative and at most
`C (E_a + E_b + b²)`.

This is Tau Ceti's
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` for data
that depend on a parameter, with `r`, `δ` and `C` that do not depend on it. -/
theorem
    IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt_parametric
    [I.Boundaryless] (hω : ω.IsNondegenerate) (α : M) {W : Set ((P × (ℝ × ℝ)) × E)}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J)) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks)) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt)) W)
    {p₀ : P} {z₀ : ℝ × ℝ} {y₀ : E} (hq₀ : ((p₀, z₀), y₀) ∈ W)
    (hy₀ : y₀ ∈ (extChartAt I α).target)
    (hJt : (hω.symplecticFormAt ((extChartAt I α).symm y₀)).Tames
      (J p₀ z₀ ((extChartAt I α).symm y₀))) :
    ∃ r > 0, ∃ δ > 0, ∃ C, ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄
      ⦃a b : ℝ⦄, a ≤ b → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        equivRealProdCLM w ∈ U ∩ closedBall z₀ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w))
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} →
      ∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ →
      ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ →
      b ^ 2 < δ →
      0 ≤ ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) + b ^ 2) := by
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, A₂, hA₁, hA₂, hg, hW', hJ', hX', hSDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates_parametric α hW hJ hXs hXt hq₀ hy₀ hJt
  have hD' : IsCompact (equivRealProdCLM ⁻¹' closedBall z₀ r) :=
    equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z₀ r)
  obtain ⟨δ', hδ', C', hneck⟩ :=
    exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le_parametric
      one_half_pos hg hW' hJ' hX' (isCompact_closedBall p₀ r) hD'
      ((isCompact_closedBall y₀ r).image T.continuous) hSDKW' hJsq' htame'
  set K₁ := A₁ + A₁ + 1
  have hK₁ : 0 ≤ K₁ := by positivity
  have hκ : 1 ≤ K₁ * (3 * π + 1) + 1 := by have := pi_pos; nlinarith
  refine ⟨r, hr, δ' / (K₁ * (3 * π + 1) + 1), by positivity,
    (A₂ + A₂ + 1) * (max C' 0 * (5 * π * K₁ + 1) + 3 * π),
    fun p hp u U w₀ a b hab hU hu hfl hAU hAK hint hEa hEb hb ↦ ?_⟩
  have hsolA (w : ℂ) (hw : w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :=
    hsol p hp hU hu hfl (hAU w hw).1 (hAU w hw).2 (hAK hw).1 (hAK hw).2
  simp only [forall₂_and] at hsolA
  obtain ⟨hvc, hCR, hρ0, h₁, h₂⟩ := hsolA
  have hcmp {r₁ r₂ : ℝ} (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :=
    setIntegral_le_mul_add_setIntegral_annulus hA₁ hA₂ hvc hρ0 h₁ h₂ hint hsub
  obtain ⟨hEa0, hEva0, hEva, -⟩ := hcmp (r₁ := a / 2) (r₂ := 3 * a / 2)
    (setOf_le_norm_sub_le_subset le_rfl (by linarith))
  obtain ⟨hEb0, hEvb0, hEvb, -⟩ := hcmp (r₁ := b / 2) (r₂ := 3 * b / 2)
    (setOf_le_norm_sub_le_subset (by linarith) le_rfl)
  obtain ⟨hEN0, -, -, hEN⟩ :=
    hcmp (r₁ := a) (r₂ := b) (setOf_le_norm_sub_le_subset_half_three_halves w₀ a b)
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  -- The parts of the annulus have area at most `9π b² / 4`.
  have hV {r₁ r₂ : ℝ} (h : r₂ ≤ 3 * |b| / 2) :
      volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ≤ 9 / 4 * π * b ^ 2 :=
    (Complex.volume_real_setOf_le_norm_sub_le_le w₀ h).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hVa := hV (r₁ := a / 2) (by linarith [le_abs_self b] : 3 * a / 2 ≤ 3 * |b| / 2)
  have hVb := hV (r₁ := b / 2) (by linarith [le_abs_self b] : 3 * b / 2 ≤ 3 * |b| / 2)
  have hVN := hV (r₁ := a) (by linarith [le_abs_self b, abs_nonneg b] : b ≤ 3 * |b| / 2)
  -- The coordinate energies of the collars are below the threshold of the coordinate estimate.
  have hδ'a := mul_add_lt_of_lt_div hK₁ hδ' hEa hb hb0
  have hδ'b := mul_add_lt_of_lt_div hK₁ hδ' hEb hb hb0
  have hneck' := hneck p hp (u := fun w ↦ T (extChartAt I α (u (equivRealProdCLM w))))
    (z₀ := w₀) hab (fun w hw ↦ (hAU w hw).2) hvc hCR (fun w hw ↦ ⟨_, (hAK hw).2, rfl⟩)
    (hEva.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) hK₁).trans_lt hδ'a))
    (hEvb.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) hK₁).trans_lt hδ'b))
    (hb.trans_le (div_le_self hδ'.le hκ))
  refine ⟨hEN0, le_mul_add_add_of_le hK₁ (by positivity) (le_max_right _ _) hEa0 hEb0 hVN hVa
    hVb hEN (hneck'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)) hEva hEvb⟩
  linarith [hEva0, hEvb0]

open SymplecticGeometry.Floer in
/-- **A neck of a Floer solution in a chart, of small energy and small scaled energy density, has
small image, uniformly over nearby parameters.** Under the hypotheses on `ω`, `J`, `K_s`, `K_t`
and `((p₀, z₀), y₀)` of
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt_parametric`,
there is `r > 0` such that for every `ε > 0` there is `δ > 0` with the following property, for
every parameter `p` within `r` of `p₀`. Let `u` be `C³` and solve the Floer equation for
`J_p(z, u)`, `K_{s,p}`, `K_{t,p}` on an open set `U` which contains the annulus
`a ≤ |w - w₀| ≤ b`, `0 < a`, within `r` of `z₀`, and let `u` map the annulus into the chart source
with chart coordinates within `r` of `y₀`, with integrable energy density `e(u)` there. If the
energy of the annulus is less than `δ`, `b < δ`, and `|w - w₀|² e(u)(w) < δ` on the annulus, then
any two points of the annulus have chart coordinates within `ε` of each other, whatever the
modulus `b / a`.

This is Tau Ceti's
`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt` for data that
depend on a parameter, with `r` and `δ` that do not depend on it. -/
theorem
    IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt_parametric
    [I.Boundaryless] (hω : ω.IsNondegenerate) (α : M) {W : Set ((P × (ℝ × ℝ)) × E)}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J)) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks)) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt)) W)
    {p₀ : P} {z₀ : ℝ × ℝ} {y₀ : E} (hq₀ : ((p₀, z₀), y₀) ∈ W)
    (hy₀ : y₀ ∈ (extChartAt I α).target)
    (hJt : (hω.symplecticFormAt ((extChartAt I α).symm y₀)).Tames
      (J p₀ z₀ ((extChartAt I α).symm y₀))) :
    ∃ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ p ∈ closedBall p₀ r, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄
      ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₀ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w))
        {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b < δ →
      (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ) →
      ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ‖extChartAt I α (u (equivRealProdCLM w₁)) - extChartAt I α (u (equivRealProdCLM w₂))‖ <
          ε := by
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, _, hA₁, -, hg, hW', hJ', hX', hSDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates_parametric α hW hJ hXs hXt hq₀ hy₀ hJt
  have hD' : IsCompact (equivRealProdCLM ⁻¹' closedBall z₀ r) :=
    equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z₀ r)
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  -- The neck estimate in coordinates, uniform over the window, with the tolerance scaled by
  -- `‖T⁻¹‖`.
  obtain ⟨δA, hδA, hneck⟩ := exists_pos_forall_norm_sub_lt_annulus_parametric one_half_pos hg hW'
    hJ' hX' (isCompact_closedBall p₀ r) hD' ((isCompact_closedBall y₀ r).image T.continuous)
    hSDKW' hJsq' htame'
    (by positivity : 0 < ε / (‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ + 1))
  /- Small bounds on `e(u)` give small bounds on the coordinate density `‖∂ₛv‖² ≤ A₁ e(u) + A₁`;
  the thresholds are continuous in `x` and vanish at `0`. -/
  obtain ⟨δ, hδ, hδb, hδE, hδd⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
      ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x < δA from nhdsWithin_le_nhds (gt_mem_nhds hδA)).and
      ((((show Continuous fun x ↦ (A₁ + A₁ + 1) * (π * x ^ 2 + x) by fun_prop).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hδA |>.and
      ((((show Continuous fun x ↦ A₁ * x + A₁ * x ^ 2 by fun_prop).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const
          (by positivity : 0 < δA ^ 2))))).exists
  refine ⟨δ, hδ, fun p hp u U w₀ a b ha hU hu hfl hAU hAK hint hE hb hd w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set A := {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))
  have hsolA (w : ℂ) (hw : w ∈ A) :=
    hsol p hp hU hu hfl (hAU w hw).1 (hAU w hw).2 (hAK hw).1 (hAK hw).2
  have hAc := isCompact_setOf_le_norm_sub_le w₀ a b
  -- The energy of the coordinate expression is at most `(2 A₁ + 1) (π b² + ∫ e(u))`.
  have hEv : ∫ w in A, ‖fderiv ℝ v w 1‖ ^ 2 < δA := by
    have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) A :=
      ContinuousOn.integrableOn_compact hAc fun w hw ↦
        (((((hsolA w hw).1).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
          continuousAt_const).norm.pow 2).continuousWithinAt
    have h := setIntegral_le_mul_measureReal_add_setIntegral_of_le hAc.isClosed.measurableSet
      hAc.measure_lt_top.ne hA₁ hA₁ hvint hint (fun w hw ↦ (hsolA w hw).2.2.1)
      fun w hw ↦ (hsolA w hw).2.2.2.1
    have hV : volume.real A ≤ π * δ ^ 2 :=
      (Complex.volume_real_setOf_le_norm_sub_le_le w₀ hb.le).trans_eq rfl
    exact h.trans_lt ((mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hV hE)
      (by positivity)).trans hδE)
  -- The scaled derivative of the coordinate expression is less than `δA`.
  have hdv (w : ℂ) (hw : w ∈ A) : ‖w - w₀‖ * ‖fderiv ℝ v w 1‖ < δA := by
    refine (pow_lt_pow_iff_left₀ (by positivity) hδA.le two_ne_zero).1 ?_
    have hw2 : ‖w - w₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw.2.trans hb.le) 2
    have h1 := (hsolA w hw).2.2.2.1
    have hd' := (hd w hw).le
    rw [mul_pow]
    calc ‖w - w₀‖ ^ 2 * ‖fderiv ℝ v w 1‖ ^ 2
        ≤ ‖w - w₀‖ ^ 2 *
            (A₁ * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) + A₁) := by
          gcongr
      _ = A₁ * (‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w)) +
          A₁ * ‖w - w₀‖ ^ 2 := by ring
      _ ≤ A₁ * δ + A₁ * δ ^ 2 := by gcongr
      _ < δA ^ 2 := hδd
  exact norm_sub_lt_of_norm_sub_lt T hε (hneck p hp ha (fun w hw ↦ (hAU w hw).2)
    (fun w hw ↦ (hsolA w hw).1) (fun w hw ↦ (hsolA w hw).2.1)
    (fun w hw ↦ ⟨_, (hAK hw).2, rfl⟩) hEv (hb.trans hδb) hdv w₁ hw₁ w₂ hw₂)

end TauCeti.SmoothTwoForm

end
