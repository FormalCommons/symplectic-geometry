/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.MeasureTheory.Measure.Prod

/-!
# The neck between a limit sphere and the root level of a bubble tree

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
`R ε'ₖ ≤ |y - s'ₖ| ≤ r` tends to `0` for large `R` and then small `r`. Below the same threshold
`δ₀`, the neck also shrinks to the level's value `e q'` at `∞`: points `yₖ → z` with
`‖(ε'ₖ)⁻¹ • (yₖ - s'ₖ)‖ → ∞` have values `e (u_k yₖ) → e q'`.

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
* `exists_isUniformFloerData_closedBall_forall_isBubbleLevel_onePoint`: for each radius `R`, data
  uniform over a window `C × closedBall 0 R` that depend only on `σ`, `e` and `R`, together with,
  for any such spheres, along any subsequence and for any such level at `z ∈ Z ∩ V`, parameters of
  the structures of the spheres in `C`, the regularity and the Floer equation of the readings, and
  the three bounds above. The next two theorems start from it;
* `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint`: for each radius
  `R` there is `δ₀ > 0`, depending only on `σ`, `e` and `R`, such that for any such spheres,
  along any subsequence and for any such level at a point `z` of the disc of radius `R` whose
  unit disc keeps the mass `m z` up to a gap `η < δ ≤ δ₀`, the necks between the limit and the
  level carry vanishing energy: the hypothesis `hneck₀` of
  `TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and
  the scales `1`;
* `exists_pos_forall_tendsto_of_isBubbleLevel_onePoint`: for each radius `R` there is `δ₀ > 0`,
  depending only on `σ`, `e` and `R`, such that for any such spheres, along any subsequence and
  for any such level at a point `z` of the disc of radius `R`, with limit `q'` at `∞`, whose unit
  disc keeps the mass `m z` up to a gap `η < δ ≤ δ₀`, points `yₖ → z` of the neck, those with
  `‖(ε'ₖ)⁻¹ • (yₖ - s'ₖ)‖ → ∞`, have values `e (u_{χ k} yₖ) → e q'`.

## Proof

This follows the proofs of the library's
`Floer.Trajectory.eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap` and
`Floer.Trajectory.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck`), which do the same
for shifted cylinders, through the same shared steps.

In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of the sphere
`x ↦ w_k (g • x)`. So the energy densities of the readings are integrable over the plane
(`TauCeti.SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul`) and
nonnegative, since `σ.J b_k` is tamed by `ω`
(`TauCeti.SmoothTwoForm.Tames.floerEnergyDensity_nonneg_of_exists_forall_eq_smul`).
The outer collars and the annulus are then bounded by the library's
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`); the
energy density of `v` is integrable near `z`, since `V` is a neighbourhood of `z` and `Z` is a
null set.

Unlike for cylinders, the Hamiltonians vanish, so the data of the readings do not depend on `k`
and no further subsequence is needed for the inner collars: they come from
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_tendsto`
(same file) with constant parameters, as the centres of the level converge to `z` and its scales
tend to `0`.

The vanishing of the neck energy is the library's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`), fed with
the three bounds above. Its data are `σ.J (φ p)`, `0`, `0` at parameters `p_k` with `φ p_k = b_k`
in a compact set `C`, uniform over a window `C × closedBall 0 R` fixed before the spheres, on
the preimage of the complex disc of radius `R`
(`Floer.JHSimplex.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall`),
so that its threshold does not depend on the spheres. These data, with the parameters of given
spheres and the three bounds, are
`exists_isUniformFloerData_closedBall_forall_isBubbleLevel_onePoint`.

The limit of the values at points of the neck follows the proof of
`exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint` above, with the
library's `IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/NeckPoint.lean`) in place of the
energy bound, fed with the same three bounds and the same data.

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
  -- The energy densities of the readings are integrable and nonnegative.
  have hint (k : ℕ) : Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w k (c (equivRealProdCLM.symm y)))) :=
    SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul (hw k) hc
  have hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y)))) (ball z r) ∧
      0 ≤ᵐ[volume.restrict (ball z r)] ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) :=
    .of_forall fun _ ↦ .of_forall fun k ↦ ⟨(hint (χ k)).integrableOn, .of_forall fun y ↦
      (σ.tames _).floerEnergyDensity_nonneg_of_exists_forall_eq_smul (hhol (χ k)) hc y⟩
  -- The energy density of the limit is integrable near `z`, since `Z` is a null set.
  have hf : IntegrableAtFilter
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (𝓝 z) :=
    ⟨V, hV.mem_nhds hzV,
      hvint.congr_set_ae (sdiff_null_ae_eq_self (Z.finite_toSet.measure_zero _)).symm⟩
  obtain ⟨hout, hann⟩ := hl.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball hf
    ((hm z hz hzV).mono fun _ h ↦ h.comp hχ.tendsto_atTop) hloc
  refine ⟨hout, fun η δ hmη hηδ ↦ hann hmη hηδ, ?_⟩
  -- The inner collars, for data that do not depend on `k`.
  have hinner := hl.eventually_setIntegral_annulus_lt_atTop_of_tendsto (P := ℝ)
    (Ks := fun _ _ _ ↦ 0) (Kt := fun _ _ _ ↦ 0) (p := fun _ ↦ 0) (p₀ := 0) tendsto_const_nhds
    (c₀ := z) (by simpa only [zero_add, one_smul] using hl.tendsto_center)
    (by simpa only [one_mul] using tendsto_nhds_of_tendsto_nhdsWithin hl.tendsto_scale)
    (by simpa only [one_mul] using hl.tendsto_scale.eventually self_mem_nhdsWithin)
    (.of_forall fun _ ↦ .of_forall fun k ↦ (hint (χ k)).integrableOn) isCompact_univ univ_mem
    (fun x _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    (fun x _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    he.continuousOn he_inj.injOn univ_mem
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_exists_forall_eq_smul (hw (χ k)) hc).mdifferentiable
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
        (c := fun z : ℂ ↦ (z : OnePoint ℂ)) exists_forall_coe_eq_smul hV hvint hm hχ hz
        hzV hl
    exact ⟨houter, fun hmη ↦ hannulus hmη hηδ, hinner⟩
  · obtain ⟨houter, hannulus, hinner⟩ :=
      σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol
        ⟨_, invChart_symm_eq_smul⟩ hV' hvint' hm' hχ hz hzV hl
    exact ⟨houter, fun hmη ↦ hannulus hmη hηδ, hinner⟩

/-- **Uniform data and the root-neck bounds in parametric form, for spheres.** Let `σ` be a
family of Floer data over the `n`-simplex on a compact boundaryless manifold, `e : M → F` an
injective `C¹` map and `R` a radius. There are a compact set `C` of parameters, a map `φ` from
the parameters to the simplex, constants `c₁`, `B` and a set `W` such that the structures
`σ.J (φ p)`, the same at every domain point, with zero Hamiltonians, satisfy `IsUniformFloerData`
on `W` over the window `C × closedBall 0 R`, the points of `ℝ²` whose complex coordinate has norm
less than `R` lie in `closedBall 0 R`, and the following holds. Let the spheres `w_k`, the chart
`c`, the open set `V`, the finite set `Z`, the map `v` and the masses `m` be as in
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, and write `u_k y = w_k (c y)`. Let
`χ` be a subsequence, `z ∈ Z ∩ V`, and let a level of the rescalings `y ↦ u_{χ k}(0 + 1 • y)` at
`z` be given, for the zero Hamiltonians and a structure `J₀`. Then there are parameters `p_k ∈ C`
with `φ p_k = b_{χ k}` such that, on the preimage of the complex disc of radius `R` and eventually
in `k`, the `u_{χ k}` are `C³` and solve the Floer equation for the structures `σ.J (φ p_k)`, and
the bounds of `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint` on the outer collars,
the annulus and the inner collars hold.

These are the data and the hypotheses on the maps and the neck that the library's parametric
theorems on the neck between the identity rescaling and a level take, such as
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one`;
the data depend only on `σ`, `e` and `R`. -/
theorem exists_isUniformFloerData_closedBall_forall_isBubbleLevel_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (R : ℝ) :
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)) (c₁ B : ℝ)
      (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧
      σ.isNondegenerate.IsUniformFloerData e
        (fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) W
        C (closedBall 0 R) c₁ B ∧
      equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R ⊆ closedBall 0 R ∧
      ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃V : Set (ℝ × ℝ)⦄, IsOpen V → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ × ℝ → ℝ⦄,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z) →
      (∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∃ p : ℕ → Fin (n + 1) → ℝ, (∀ k, p k ∈ C) ∧ (∀ k, φ (p k) = b (χ k)) ∧
        (∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
          (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM.symm ⁻¹' ball 0 R)) ∧
        (∀ᶠ k in atTop, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J (φ (p k))).almostComplexStructureAt (w (χ k) (c (equivRealProdCLM.symm y))))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) y).toLinearMap) ∧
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
        (∀ η' > 0, ∀ᶠ R' in atTop, ∀ᶠ k in atTop,
          ∫ y in {y : ℂ | R' * ε' k / 2 ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
              ‖y - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R' * ε' k) / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < η') := by
  -- Data uniform over a window `C × closedBall 0 R` that does not depend on the spheres, for a
  -- parametrization `φ` of the simplex by a compact set `C`.
  obtain ⟨C, φ, c₁, B, W, hC, hφC, hF, hDR⟩ :=
    σ.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall he R
  refine ⟨C, φ, c₁, B, W, hC, hF, hDR, fun b w hw hhol c hc V hV Z v m hvint hm χ hχ z hz hzV J₀
    ε' s' Z' v' q' m' a hl ↦ ?_⟩
  -- Parameters of the structures of the spheres, and the root-neck bounds.
  obtain ⟨p, -, -, hpC, hφp, -⟩ := hφC b
  obtain ⟨hsm, hlin, -⟩ :=
    σ.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint
      (fun k ↦ hw (χ k)) (fun k ↦ hhol (χ k)) (fun k ↦ hφp (χ k)) hc
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R)
  exact ⟨p ∘ χ, fun k ↦ hpC (χ k), fun k ↦ hφp (χ k), hsm, hlin,
    σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol hc
      hV hvint hm hχ hz hzV hl⟩

/-- **No energy is lost in the neck between a limit sphere and a root level.** Let `σ` be a
family of Floer data over the `n`-simplex on a compact boundaryless manifold, `e : M → F` an
injective `C¹` map and `R` a radius. There is `δ₀ > 0` with the following property. Let the spheres
`w_k`, the chart `c`, the open set `V`, the finite set `Z`, the map `v` and the masses `m` be as in
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, and write `u_k y = w_k (c y)`. Let
`χ` be a subsequence, `z ∈ Z ∩ V` a point whose complex coordinate has norm less than `R`, and let
a level of the rescalings `y ↦ u_{χ k}(0 + 1 • y)` at `z` have scales `ε'ₖ`, centres `s'ₖ` and
unit-disc energy `a`, for the zero Hamiltonians and a structure `J₀`. If `m z ≤ a + η` for some
`η < δ` with `δ ≤ δ₀`, then for every `η' > 0`, for large `R'` and then small `r > 0`, the necks
`R' ε'ₖ ≤ |y - s'ₖ| ≤ r` of `ℂ`, read through `Complex.equivRealProdCLM`, eventually carry energy
less than `η'`.

This is the hypothesis `hneck₀` of
`TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and the
scales `1`, with `0 + 1 • s'ₖ`, `1 * ε'ₖ` and `r * 1` simplified. The threshold `δ₀` depends only
on `σ`, `e` and `R`: not on the spheres, the parameters `b_k`, `Z`, `J₀`, the subsequence or the
level. -/
theorem exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (R : ℝ) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃V : Set (ℝ × ℝ)⦄, IsOpen V → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ × ℝ → ℝ⦄,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z) →
      (∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → δ ≤ δ₀ →
      ∀ η' > 0, ∀ᶠ R' in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∫ y in {y : ℂ | R' * ε' k ≤ ‖y - equivRealProdCLM.symm (s' k)‖ ∧
            ‖y - equivRealProdCLM.symm (s' k)‖ ≤ r},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (equivRealProdCLM y) < η' := by
  -- Data uniform over a window `C × closedBall 0 R` that does not depend on the spheres, for a
  -- parametrization `φ` of the simplex by a compact set `C`.
  obtain ⟨C, φ, c₁, B, _, hC, hF, hDR, hbd⟩ :=
    σ.exists_isUniformFloerData_closedBall_forall_isBubbleLevel_onePoint he he_inj R
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 R) hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc V hV Z v m hvint hm χ hχ z hz hzV hzR J₀ ε' s' Z' v' q' m'
    a hl η δ hmη hηδ hδ ↦ ?_⟩
  obtain ⟨p, hpC, -, hsm, hlin, hout, hann, hin⟩ := hbd hw hhol hc hV hvint hm hχ hz hzV hl
  exact hneck (p := p) (U := equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R) hl hδ (.of_forall hpC)
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous) hDR hzR hsm hlin hout (hann hmη hηδ)
    hin

/-- **Points in the neck between a limit sphere and a root level tend to the level's value at
`∞`.** Let `σ` be a family of Floer data over the `n`-simplex on a compact boundaryless manifold,
`e : M → F` an injective `C¹` map and `R` a radius. There is `δ₀ > 0` with the following property.
Let the spheres `w_k`, the chart `c`, the open set `V`, the finite set `Z`, the map `v` and the
masses `m` be as in `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, and write
`u_k y = w_k (c y)`. Let `χ` be a subsequence, `z ∈ Z ∩ V` a point whose complex coordinate has
norm less than `R`, and let a level of the rescalings `y ↦ u_{χ k}(0 + 1 • y)` at `z` have scales
`ε'ₖ`, centres `s'ₖ`, limit `q'` at `∞` and unit-disc energy `a`, for the zero Hamiltonians and a
structure `J₀`. If `m z ≤ a + η` for some `η < δ` with `δ ≤ δ₀`, then every sequence of points
`yₖ → z` with `‖(ε'ₖ)⁻¹ • (yₖ - s'ₖ)‖ → ∞`, points of the neck between `u` and the level, has
`e (u_{χ k} yₖ) → e q'`.

The threshold `δ₀` depends only on `σ`, `e` and `R`: not on the spheres, the parameters `b_k`,
`Z`, `J₀`, the subsequence, the level or the points. -/
theorem exists_pos_forall_tendsto_of_isBubbleLevel_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (R : ℝ) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃V : Set (ℝ × ℝ)⦄, IsOpen V → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ × ℝ → ℝ⦄,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z) →
      (∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → δ ≤ δ₀ → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
      Tendsto y atTop (𝓝 z) → Tendsto (fun k ↦ ‖(ε' k)⁻¹ • (y k - s' k)‖) atTop atTop →
      Tendsto (fun k ↦ e (w (χ k) (c (equivRealProdCLM.symm (y k))))) atTop (𝓝 (e q')) := by
  -- Data uniform over a window `C × closedBall 0 R` that does not depend on the spheres, for a
  -- parametrization `φ` of the simplex by a compact set `C`.
  obtain ⟨C, φ, c₁, B, _, hC, hF, hDR, hbd⟩ :=
    σ.exists_isUniformFloerData_closedBall_forall_isBubbleLevel_onePoint he he_inj R
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 R) hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc V hV Z v m hvint hm χ hχ z hz hzV hzR J₀ ε' s' Z' v' q' m'
    a hl η δ hmη hηδ hδ y hy hy' ↦ ?_⟩
  obtain ⟨p, hpC, -, hsm, hlin, hout, hann, hin⟩ := hbd hw hhol hc hV hvint hm hχ hz hzV hl
  exact hneck (p := p) (U := equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R) hl hδ (.of_forall hpC)
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous) hDR hzR hsm hlin hout (hann hmη hηδ)
    hin hy hy'

end SymplecticGeometry.Floer.JHSimplex

end
