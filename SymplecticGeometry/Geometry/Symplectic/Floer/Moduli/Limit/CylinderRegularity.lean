/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderCompactness
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# `C¹` convergence, the limit equation and the masses on the shifted cylinders

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, and `φ` a
parametrization of the simplex by a finite-dimensional normed space, `C³` on an open set `U` and
onto the simplex from a compact `C ⊆ U`. The theorem
`Floer.JHSimplex.exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset`
of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderCompactness` gives, for
solutions `u_ν` of period one in `t` of the Floer equation for the data `σ.cylinderJ φ p_ν`,
`σ.cylinderKt φ p_ν` with bounded energies over the strip `ℝ × [0, 1)`, convergence of the
parameters to some `p₀ ∈ C` and locally uniform convergence of the solutions off the translates
`Z + (0, k)` of a finite set `Z` of the strip. This file upgrades it, for smooth solutions and with
the same threshold `δ`, chosen before the sequence: along a further subsequence,

* the limit `v` is `C¹` off the translates of `Z` and the solutions converge to it in `C¹` there:
  in the chart at every point of `M`, the derivatives of the coordinate expressions converge
  locally uniformly where `v` lies in the chart source;
* `v` solves there the Floer equation for the limit data `σ.cylinderJ φ p₀`, `σ.cylinderKt φ p₀`,
  and the energy densities converge locally uniformly there to that of `v`;
* the energy density of `v` is integrable over the strip, every point `z ∈ Z` carries a mass
  `m z ≥ δ`, the limit of the energies of small discs about `z` minus the energy of `v` over the
  punctured disc, and the energy of `v` over the strip plus the masses is at most the bound.

## Main results

* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset`:
  the theorem above.

## Proof

The proof adapts that of Tau Ceti's
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`
and `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`), which treat data fixed
along the sequence, to data that move with converging parameters, as
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric`, in
the same namespace (`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`), does
on one window. On the open set `G` of points off the translates of `Z`
(`TauCeti.isOpen_setOf_fract_snd_notMem`), with the open set `W = U × ℝ²` of parameters and
domain points and the regularity of the data from
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`, it applies

* the `C¹` upgrade over converging parameters,
  `contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, with the bounds of the energy densities on
  compact subsets of `G` from the `C⁰` theorem;
* the locally uniform convergence of the energy densities over converging parameters,
  `TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`;
* the accounting of the energy on the cylinder,
  `TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`, to
  the energy densities, which are nonnegative and of period one in `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : P → orderPolytope (Fin n)} {U C : Set P}

/-- **`C¹` convergence off bubbling points on the shifted cylinders, with the limit equation and
the masses.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `σ` a
family of Floer data over the `n`-simplex, and `e : M → F` an injective `C¹` map into a normed
space. Let `φ` map a finite-dimensional normed space `P` to the simplex, `C³` on an open set `U`
and onto the simplex from a compact set `C ⊆ U`. There is a threshold `δ > 0` with the following
property.

Let `u_ν : ℝ × ℝ → M` be smooth maps of period one in `t` that solve the Floer equation for the
data `σ.cylinderJ φ (p_ν)`, `σ.cylinderKt φ (p_ν) dt` at parameters `p_ν ∈ C`, with integrable
energy densities over the strip `ℝ × [0, 1)` and energies there at most `E₀`. Then there are a
subsequence, a limit `p₀ ∈ C` of the parameters along it, a finite set `Z` in the strip with
`#Z δ ≤ E₀`, a map `v` of period one in `t` and masses `m` such that, writing `G` for the
complement of the translates `Z + (0, k)` of `Z`, along the subsequence

* every disc about a point of `Z` eventually carries energy at least `δ`, and the energy densities
  are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`: locally uniformly after `e`,
  pointwise in `M`, and with the derivatives of their coordinate expressions in the chart at every
  point of `M`, locally uniformly where `v` lies in the chart source;
* `v` solves on `G` the Floer equation for the limit data `σ.cylinderJ φ p₀`, `σ.cylinderKt φ p₀`,
  and on `G` the energy densities converge locally uniformly to that of `v`;
* the energy density of `v` is integrable over the strip;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies over the disc `B_ε(z)`
  converge to `m z` plus the energy of `v` over the punctured disc `B_ε(z) \ {z}`;
* the energy of `v` over the strip and the masses together are at most `E₀`. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset
    (hω : ω.IsNondegenerate) (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hU : IsOpen U) (hCU : C ⊆ U) (hC : IsCompact C)
    (hφ : ContDiffOn ℝ 3 (fun p ↦ (φ p : Fin n → ℝ)) U)
    (hφC : ∀ b : orderPolytope (Fin n), ∃ p ∈ C, φ p = b) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) → (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (p k) z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (p₀ : P) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        StrictMono ψ ∧ p₀ ∈ C ∧ Tendsto (fun j ↦ p (ψ j)) atTop (𝓝 p₀) ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ j in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)) y) ∧
        (∀ L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ j, ∀ y ∈ L,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun j ↦ e ∘ u (ψ j)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun j ↦ u (ψ j) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun j ↦ fderiv ℝ (extChartAt I α ∘ u (ψ j)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (σ.cylinderJ φ p₀ y (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ p₀) v y).toLinearMap) ∧
        TendstoLocallyUniformlyOn
          (fun j ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p₀) v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p₀) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun j ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p₀) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ p₀) v y) +
          ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset hω σ he he_inj hU
      hCU hC hφ hφC
  refine ⟨δ, hδ, fun p u E₀ hpC hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨ψ₁, p₀, Z, v, hψ₁, hp₀C, hp₀, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 hpC (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  set G : Set (ℝ × ℝ) := {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  have hG : IsOpen G := isOpen_setOf_fract_snd_notMem Z
  -- The data over `W = U × ℝ²`, read in the charts of `M`, are `C²`.
  have hW : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hJ (α : M) := σ.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ (k := 2)
    (hφ.of_le (by norm_num)) α
  have hXs (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (_ : P) (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)))
      ((U ×ˢ univ) ×ˢ (extChartAt I α).target) :=
    ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α
  have hXt (α : M) := σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt (k := 2)
    (hφ.of_le (by norm_num)) α
  have he' : ContinuousOn e univ := he.continuous.continuousOn
  have hWp₀ (z : ℝ × ℝ) : U ×ˢ univ ∈ 𝓝 (p₀, z) := hW.mem_nhds ⟨hCU hp₀C, mem_univ z⟩
  -- The convergence holds in `C¹`, and the limit solves the equation of the limit data.
  obtain ⟨hvC1, hdconv, hvfl, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := σ.cylinderJ φ) (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) hG isCompact_univ hW
      (prod_mono hCU (subset_univ _)) (fun α _ ↦ hJ α) hXs hXt he' he_inj.injOn
      (fun q _ z _ x ↦ σ.tames_symplecticFormAt_cylinderJ hω φ q z x) (fun k ↦ hpC (ψ₁ k)) hp₀C
      hp₀ (fun k ↦ (hu (ψ₁ k)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun k z _ ↦ hfl (ψ₁ k) z)
      (fun y hy ↦ by
        obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hy)
        obtain ⟨A, hA⟩ := hbd _ (isCompact_closedBall y r) hrG
        exact ⟨closedBall y r, closedBall_mem_nhds y hr, A, .of_forall fun k ↦ hA k⟩)
      hv (mapsTo_univ _ _) hconv hpt
  -- The energy densities converge locally uniformly off the translates of `Z`.
  have hdens := SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric
    (Ks := fun _ _ _ ↦ (0 : ℝ)) (Kt := σ.cylinderKt φ) isCompact_univ
    (fun α _ ↦ (hXs α).continuousOn) (fun α _ ↦ (hXt α).continuousOn) he' he_inj.injOn hG hp₀
    (fun z _ ↦ hWp₀ z) (fun k ↦ ((hu (ψ₁ k)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hvC1 (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α (mem_univ α)
  -- The energy is accounted for at the bubbling points, with the energy densities, which are
  -- nonnegative and of period one in `t`.
  obtain ⟨ψ, m, hψ, hvint, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic
      (e := fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ₁ k))) (u (ψ₁ k)))
      hZ (fun k y ↦ σ.floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ φ (hfl _ y))
      (fun k ↦ ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
        (σ.cylinderKt_add_one φ _) (hper _))
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (σ.cylinderKt_add_one φ _) hvper)
      (fun k ↦ hint _) (fun k ↦ hE _) hdens hconc
  exact ⟨ψ₁ ∘ ψ, p₀, Z, v, m, hψ₁.comp hψ, hp₀C, hp₀.comp hψ.tendsto_atTop, hZ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun L hL hLG ↦ (hbd L hL hLG).imp fun _ h j ↦ h (ψ j), hvC1, hvper,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α (mem_univ α)).comp_tendsto hψ.tendsto_atTop, hvfl,
    hdens.comp_tendsto hψ.tendsto_atTop, hvint, hδm, hm, hmE⟩

end SymplecticGeometry.Floer.JHSimplex

end
