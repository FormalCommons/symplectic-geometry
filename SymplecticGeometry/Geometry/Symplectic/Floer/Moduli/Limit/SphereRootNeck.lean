/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationAnnulus
import SymplecticGeometry.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# Energy of the neck between a limit sphere and the root level of a bubble tree

The bubble trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic` sit at the
bubbling points `z ∈ Z` of the readings `u_k y = w_k (c y)` of smooth pseudoholomorphic spheres
`w_k` in a chart `c` of the Riemann sphere (the affine chart or the chart `invChart.symm` at `∞`),
in the real coordinates `Complex.equivRealProdCLM`. These readings converge off `Z` to a map `v`
and concentrate a mass `m z` at `z`. The root level of the tree at `z` is a level of the
rescalings at centres `0` and scales `1`, with scales `ε'ₖ → 0` and centres `s'ₖ → z`. Its parent
is the sequence `u_k` itself, which is not a level of the tree, so
`TauCeti.SmoothTwoForm.IsBubbleTreeNeck` says nothing about the neck between `v` and the root.
This file bounds the energy of that neck: for annuli of `ℂ` about `s'ₖ`, read through
`Complex.equivRealProdCLM`, the energy of `u_k` is small on the outer collars
`r / 2 ≤ |y - s'ₖ| ≤ 3 r / 2` for small `r`, less than `δ` on the annulus
`2 ε'ₖ ≤ |y - s'ₖ| ≤ 2 ρ` for small `ρ` when the mass `m z` exceeds the energy `a` of the unit
disc of the level by `η < δ`, and small on the inner collars `R ε'ₖ / 2 ≤ |y - s'ₖ| ≤ 3 R ε'ₖ / 2`
for large `R`. From these, below a threshold `δ₀` fixed in advance, the energy of the necks
`R ε'ₖ ≤ |y - s'ₖ| ≤ r` tends to `0` for large `R` and then small `r`.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`, for spheres `w_k`, smooth and
pseudoholomorphic for the structures `σ.J b_k`, read in a chart `c` that is the restriction to
`ℂ` of a Möbius transformation, and for masses of the points of `Z` in an open set `V`:

* `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`: along any subsequence and for any
  level at `z ∈ Z ∩ V` of the rescalings at centres `0` and scales `1`, the three bounds above;
* `exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_and_annulus_onePoint`: the trees of
  `exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`, in both charts, along one
  subsequence, together with the three bounds at every level of the rescalings at centres `0` and
  scales `1` at each bubbling point, such as the root level of the tree there;
* `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint`: there is
  `δ₀ > 0` such that, along any subsequence and for any such level whose unit disc keeps the mass
  `m z` up to a gap `η < δ ≤ δ₀`, the necks between the limit and the level carry vanishing
  energy: the hypothesis `hneck₀` of
  `TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and
  the scales `1`.

## Proof

This follows the proofs of the library's
`Floer.Trajectory.eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap` and
`Floer.Trajectory.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck`), which do the same
for shifted cylinders.

The reading of `w_k` in the chart `c = (g • ·)` is the affine reading of the sphere
`x ↦ w_k (g • x)`, which is again smooth and pseudoholomorphic. So the energy densities of the
readings are integrable over the plane
(`TauCeti.SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq`) and
nonnegative, since `σ.J b_k` is tamed by `ω` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`).
The outer collars and the annulus are then bounded by
`MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball` and
`MeasureTheory.eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq`
(`SymplecticGeometry/MeasureTheory/Integral/ConcentrationAnnulus.lean`), at the centres `0` and the
scales `1`; the energy density of `v` is integrable near `z`, since `V` is a neighbourhood of `z`
and `Z` is a null set.

Unlike for cylinders, the Hamiltonians vanish, so the data of the readings do not depend on `k`
and no further subsequence is needed for the inner collars: they come from
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_tendsto`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`) with
constant parameters, as the centres of the level converge to `z` and its scales tend to `0`.

The vanishing of the neck energy is the library's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`) about the
centres `s'ₖ`, with the outer scales `1` and the ratios `ε'ₖ`, fed with the three bounds above.
Its data are `σ.J (φ p)`, `0`, `0` at parameters `p_k` with `φ p_k = b_k` in a compact set `C`
(`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`), uniform over `C × D`
(`SymplecticGeometry.Floer.JHSimplex.exists_isUniformFloerData_J_comp`) for a closed ball `D`
about `0` whose interior holds `Z`; the annuli eventually lie in that ball by the library's
`Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem`
(`SymplecticGeometry/Analysis/Complex/EquivRealProd.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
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

omit [NormedSpace ℝ F] in
/-- **The neck between a limit sphere and a root level.** Let `σ` be a family of Floer data over
the `n`-simplex on a compact boundaryless manifold `M`, and `e : M → F` continuous and injective.
Let `w_k` be smooth spheres, pseudoholomorphic for the complex structure of the Riemann sphere and
the structures `σ.J b_k`, and let `c : ℂ → OnePoint ℂ` be the restriction to `ℂ` of a Möbius
transformation, such as the affine chart or the chart `invChart.symm` at `∞`. Write
`u_k y = w_k (c y)` in the real coordinates `Complex.equivRealProdCLM`. Let `V` be open and `Z`
finite, the energy density of `v` integrable on `V \ Z`, and let every point `z` of `Z` in `V`
carry a mass `m z`: for small `ε > 0`, the energies of `u_k` over `ball z ε` converge to `m z` plus
the energy of `v` over the punctured ball.

Let `χ` be a subsequence, `z ∈ Z ∩ V`, and let a level of the rescalings
`y ↦ u_{χ k}(0 + 1 • y)` at `z` have scales `ε'ₖ`, centres `s'ₖ` and unit-disc energy `a`, for the
zero Hamiltonians and a structure `J₀`. Then, for annuli of `ℂ` about `s'ₖ`, read through
`Complex.equivRealProdCLM`:

* for every `η' > 0` and small `r > 0`, the annuli `r / 2 ≤ |y - s'ₖ| ≤ 3 r / 2` eventually carry
  energy less than `η'`;
* if `m z ≤ a + η` and `η < δ`, then for small `ρ > 0` the annuli `2 ε'ₖ ≤ |y - s'ₖ| ≤ 2 ρ`
  eventually carry energy less than `δ`;
* for every `η' > 0` and large `R`, the annuli `R ε'ₖ / 2 ≤ |y - s'ₖ| ≤ 3 R ε'ₖ / 2` eventually
  carry energy less than `η'`.

These are the bounds of `TauCeti.SmoothTwoForm.IsSmallNeck` for the pair formed by the identity
rescaling, as the outer level, and the given level. -/
theorem eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint (σ : JHSimplex ω n)
    (he : Continuous e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {z : ℝ × ℝ} (hz : z ∈ Z) (hzV : z ∈ V)
    {J₀ : SmoothAlmostComplexStructure I M} {ε' : ℕ → ℝ} {s' : ℕ → ℝ × ℝ} {Z' : Finset (ℝ × ℝ)}
    {v' : ℝ × ℝ → M} {q' : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}
    (hl : SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
      (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v' q'
      m' a) :
    (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ y in {y : ℂ | r / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
          ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < η') ∧
    (∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ y in {y : ℂ | 2 * ε' k ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
          ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < δ) ∧
    (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      ∫ y in {y : ℂ | R * ε' k / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
          ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < η') := by
  -- In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of `w_k ∘ (g • ·)`.
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : (fun x ↦ w k (g • x)) z =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  have hw' (k : ℕ) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun x ↦ w k (g • x)) :=
    (hw k).comp (contMDiff_const_smul (M := OnePoint ℂ) g)
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k))
      (fun x ↦ w k (g • x)) :=
    (hhol k).comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g)
  -- The energy densities of the readings are integrable and nonnegative.
  have hint (k : ℕ) : Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w k (c (equivRealProdCLM.symm y)))) :=
    SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq (hw' k) (hwu k)
  have hnn (k : ℕ) (y : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) y :=
    SmoothTwoForm.floerEnergyDensity_nonneg σ.isNondegenerate (σ.tames_symplecticFormAt_J _ _)
      (SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω (hhol' k) (hwu k) y)
  have hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y)))) (ball z r) ∧
      0 ≤ᵐ[volume.restrict (ball z r)] ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) :=
    .of_forall fun _ ↦ .of_forall fun k ↦ ⟨(hint (χ k)).integrableOn, .of_forall (hnn (χ k))⟩
  -- The energy density of the limit is integrable near `z`, since `Z` is a null set.
  have hf : IntegrableAtFilter
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (𝓝 z) :=
    ⟨V, hV.mem_nhds hzV,
      hvint.congr_set_ae (sdiff_null_ae_eq_self (Z.finite_toSet.measure_zero _)).symm⟩
  have hmz := (hm z hz hzV).mono fun _ h ↦ h.comp hχ.tendsto_atTop
  have hcen : Tendsto s' atTop (𝓝 z) := hl.tendsto_center
  have hscale : Tendsto ε' atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hl.tendsto_scale
  -- The general bounds at the centres `0` and the scales `1`, with `0 + 1 • z` and `1 * r`
  -- simplified.
  have h1 : ∀ᶠ _k : ℕ in atTop, (0 : ℝ) < 1 := .of_forall fun _ ↦ one_pos
  have hout := fun (g : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) z m ↦
    eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball (g := g) (f := f) (z := z)
      (m := m) (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  have hann := fun (g : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) z m ↦
    eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq (g := g) (f := f) (z := z)
      (m := m) (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  simp only [zero_add, one_smul, one_mul, mul_one] at hout hann
  refine ⟨hout _ _ _ _ h1 hf hmz hloc hcen,
    fun η δ hmη hηδ ↦ hann _ _ _ _ h1 hf hmz hloc hcen hscale
      (by simpa only [zero_add, one_smul, one_mul] using hl.eventually_setIntegral_ball_eq) hmη hηδ,
      ?_⟩
  -- The inner collars, for data that do not depend on `k`.
  have hinner := hl.eventually_setIntegral_annulus_lt_atTop_of_tendsto (P := ℝ)
    (Ks := fun _ _ _ ↦ 0) (Kt := fun _ _ _ ↦ 0) (p := fun _ ↦ 0) (p₀ := 0) tendsto_const_nhds
    (c₀ := z) (by simpa only [zero_add, one_smul] using hcen)
    (by simpa only [one_mul] using hscale)
    (by simpa only [one_mul] using hl.tendsto_scale.eventually self_mem_nhdsWithin)
    (.of_forall fun _ ↦ .of_forall fun k ↦ (hint (χ k)).integrableOn) isCompact_univ univ_mem
    (fun x _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    (fun x _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    he.continuousOn he_inj.injOn univ_mem
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_forall_eq (hw' (χ k)) (hwu (χ k))).mdifferentiable
        (by simp)).mdifferentiableOn)
    (.of_forall fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _)
  simpa only [zero_add, one_smul, one_mul] using hinner

/-- **Bubble trees with small neck energy, and the neck at their roots, for spheres over the
simplex.** Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`, there is `η₁ > 0` such that
for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and `η < δ` there is one subsequence
`χ` along which every point `z` of `Z` in `V` carries a bubble tree of mass `m z` with mass gap
`η` and neck energy below `δ` for the affine readings `y ↦ w_{χ k} y`, and every point `z` of `Z'`
in `V'` one of mass `m' z` for the readings `y ↦ w_{χ k} (invChart.symm y)` at `∞`, as in that
theorem; and along which every level at such a point of the rescalings `y ↦ u_{χ k}(0 + 1 • y)`
of the reading `u` there, for any structure `J₀`, with scales `ε'ₖ`, centres `s'ₖ` and unit-disc
energy `a`, satisfies the bounds of `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`
on the outer collars, the annulus when the mass is at most `a + η`, and the inner collars, about
`s'ₖ`. The root level of the tree at such a point is such a level, and its unit condition is that
bound on the mass. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_and_annulus_onePoint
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
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) ∧
        ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
          ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
          SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
            (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z''
            v'' q'' m'' a →
          (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | r / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (equivRealProdCLM.symm y)) (equivRealProdCLM y) < η') ∧
          (m z ≤ a + η → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | 2 * ε' k ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (equivRealProdCLM.symm y)) (equivRealProdCLM y) < δ) ∧
          (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | R * ε' k / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (equivRealProdCLM.symm y)) (equivRealProdCLM y) < η')) ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z) ∧
        ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
          ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
          SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
            (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
            (fun _ ↦ 1) z ε' s' Z'' v'' q'' m'' a →
          (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | r / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y)))
                (equivRealProdCLM y) < η') ∧
          (m' z ≤ a + η → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | 2 * ε' k ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y)))
                (equivRealProdCLM y) < δ) ∧
          (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
            ∫ y in {y : ℂ | R * ε' k / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
                ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y)))
                (equivRealProdCLM y) < η')) := by
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint he
    he_inj hb hw hhol hV hV' hvint hvint' hm hm' hm₀ hm₀'
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη hηη₁ hηδ
  refine ⟨χ, hχ, fun z hz hzV ↦ ⟨hT z hz hzV, fun J₀ ε' s' Z'' v'' q'' m'' a hl ↦ ?_⟩,
    fun z hz hzV ↦ ⟨hT' z hz hzV, fun J₀ ε' s' Z'' v'' q'' m'' a hl ↦ ?_⟩⟩
  · obtain ⟨houter, hannulus, hinner⟩ :=
      σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol
        (c := fun z : ℂ ↦ (z : OnePoint ℂ)) ⟨1, fun z ↦ (one_smul _ _).symm⟩ hV hvint hm hχ hz
        hzV hl
    exact ⟨houter, fun hmη ↦ hannulus hmη hηδ, hinner⟩
  · obtain ⟨houter, hannulus, hinner⟩ :=
      σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol
        ⟨_, invChart_symm_eq_smul⟩ hV' hvint' hm' hχ hz hzV hl
    exact ⟨houter, fun hmη ↦ hannulus hmη hηδ, hinner⟩

/-- **No energy is lost in the neck between a limit sphere and a root level.** Let `σ`, `e`, the
spheres `w_k`, the chart `c`, the open set `V`, the finite set `Z`, the map `v` and the masses `m`
be as in `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, with `e` moreover `C¹`,
and write `u_k y = w_k (c y)`. There is `δ₀ > 0` with the following property. Let `χ` be a
subsequence, `z ∈ Z ∩ V`, and let a level of the rescalings `y ↦ u_{χ k}(0 + 1 • y)` at `z` have
scales `ε'ₖ`, centres `s'ₖ` and unit-disc energy `a`, for the zero Hamiltonians and a structure
`J₀`. If `m z ≤ a + η` for some `η < δ` with `δ ≤ δ₀`, then for every `η' > 0`, for large `R` and
then small `r > 0`, the necks `R ε'ₖ ≤ |y - s'ₖ| ≤ r` of `ℂ`, read through
`Complex.equivRealProdCLM`, eventually carry energy less than `η'`.

This is the hypothesis `hneck₀` of
`TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and the
scales `1`, with `0 + 1 • s'ₖ`, `1 * ε'ₖ` and `r * 1` simplified. The threshold `δ₀` does not depend
on `J₀`, the subsequence or the level. -/
theorem exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {b : ℕ → orderPolytope (Fin n)} {w : ℕ → OnePoint ℂ → M}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → δ ≤ δ₀ →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∫ y in {y : ℂ | R * ε' k ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
            ‖y - equivRealProdCLM.symm (s' k)‖ ≤ r},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < η' := by
  -- A parametrization of the simplex, parameters `p k` in a compact set `C` with
  -- `φ (p k) = b k`, and data uniform over `C × D` for a closed ball `D` whose interior holds `Z`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U := hφ.of_le (by simp)
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨c₀, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU hφ he
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S)
      (hF.mono hCU (subset_univ _))
  refine ⟨δ₀, hδ₀, fun χ hχ z hz hzV J₀ ε' s' Z' v' q' m' a hl η δ hmη hηδ hδ η' hη' ↦ ?_⟩
  obtain ⟨hout, hann, hin⟩ :=
    σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol hc
      hV hvint hm hχ hz hzV hl
  -- In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of `w_k ∘ (g • ·)`.
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : (fun x ↦ w k (g • x)) z =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  have hw' (k : ℕ) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun x ↦ w k (g • x)) :=
    (hw k).comp (contMDiff_const_smul (M := OnePoint ℂ) g)
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p k)))
      (fun x ↦ w k (g • x)) :=
    (hφp k).symm ▸ (hhol k).comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g)
  -- For small `ρ`, the annuli `|y - s'ₖ| ≤ 2 ρ` eventually lie in the ball `ball 0 S`.
  have hsub : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      ∀ y ∈ {y : ℂ | 2 * (1 * ε' k) ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
        ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 2 * (ρ * 1)},
        equivRealProdCLM y ∈ ball (0 : ℝ × ℝ) S := by
    filter_upwards [eventually_nhdsGT_zero_mul_left two_pos
      (Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem hl.tendsto_center
        (isOpen_ball.mem_nhds (hS hz)))] with ρ hρ
    filter_upwards [hρ] with k hk y hy
    exact hk y (by simpa only [mul_one] using hy.2)
  have h := hneck (p := p ∘ χ) (u := fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y)))
    (Ω := fun _ ↦ ball 0 S) (σ := s') (κ := fun _ ↦ 1) (ε'' := ε') hl.tendsto_scale
    (.of_forall fun _ ↦ one_pos) hδ (.of_forall fun k ↦ hpC (χ k))
    (.of_forall fun _ ↦ isOpen_ball) (.of_forall fun _ ↦ ball_subset_closedBall)
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_forall_eq (hw' (χ k)) (hwu (χ k))).of_le (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω (hhol' (χ k))
        (hwu (χ k)) y)
    ?_ hsub ?_ ?_ η' hη'
  · simpa only [one_mul, mul_one] using h
  · simpa only [mul_one] using hout
  · filter_upwards [hann hmη hηδ] with ρ hρ
    simpa only [one_mul, mul_one] using hρ
  · simpa only [one_mul] using hin

end SymplecticGeometry.Floer.JHSimplex

end
