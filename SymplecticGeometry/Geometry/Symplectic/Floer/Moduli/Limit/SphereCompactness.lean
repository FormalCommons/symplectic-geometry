/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness off bubbling points for spheres over the simplex

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, and let
`w_ν : OnePoint ℂ → M` be smooth spheres, pseudoholomorphic for the structures `σ.J b_ν` at points
`b_ν` of the simplex, with energies `TauCeti.SmoothTwoForm.energy` at most `E₀`. This file proves
that, with a threshold `δ > 0` chosen before the sequence, along a subsequence the `b_ν` converge
to some `b₀`, and the spheres converge off finitely many bubbling points to a map `W` whose
readings `v`, `v'` in the two charts are `C¹` and `σ.J b₀`-holomorphic there, with integrable
energy densities, and with the accounting of the energy at the bubbling points
(`Floer.JHSimplex.exists_pos_forall_tendsto_onePoint_subseq_off_finset`).

The sphere is read in its two charts, the affine chart `ℂ → OnePoint ℂ` and the chart
`OnePoint.invChart.symm` at `∞`, in the real coordinates `Complex.equivRealProdCLM`, on the
Euclidean disc `|z| < 2` of each. The theorem gives the bubbling points of each reading in that
disc, the limit of each reading off them, and a radius `r ∈ (1, 2)` such that the circle `|z| = r`
of the affine chart, which is the circle `|z| = r⁻¹` of the chart at `∞`, meets no bubbling point.
The bubbling points of the sphere are those of the affine reading in `|z| < r` and those of the
reading at `∞` in `|z| < r⁻¹`; each carries a mass at least `δ`, read in that chart, and the
energies of the two limits on these two discs, off the bubbling points, and all the masses together
are at most `E₀`.

## Proof

Over a parametrization `φ` of the simplex, `C²` on an open set and onto the simplex from a compact
set (`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`), each reading of
`w_ν` solves the unperturbed Floer equation for the data `p ↦ σ.J (φ p)` at a parameter `p_ν`
with `φ p_ν = b_ν` (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq`
and its analogue for the chart at `∞`). These data are uniform
(`Floer.JHSimplex.exists_isUniformFloerData_J_comp`), so the parametric compactness theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, applies to both readings, along one
subsequence, with one threshold. The radius `r` avoids the finitely many radii of the bubbling
points. The energies of the two readings over the discs `|z| < r` and `|z| < r⁻¹`, which do not
overlap on the sphere, add up to at most the energy of `w_ν`
(`SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv_le_energy`),
and Tau Ceti's accounting of the energy of finitely many sequences, in the namespace `TauCeti`,
`exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le_of_concentration`
gives the masses and the bound. This accounting over the two charts adapts the proof of Tau
Ceti's `exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, with the two charts in place of the two
pieces of the plumbed sphere. The limit `W` on the sphere is the pointwise limit, which both
readings of the limit compute.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points).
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

open scoped Classical in
/-- The accounting of the energy over two open sets `U ⊆ Ω` and `U' ⊆ Ω'`, a step of
`exists_pos_forall_tendsto_onePoint_subseq_off_finset`, where `U` and `U'` are the discs
`|z| < r` and `|z| < r⁻¹` of the two charts. Let `f k ≥ 0` and `g k ≥ 0` be integrable on `Ω`
and `Ω'`, with energies on `U` and `U'` together at most `E₀`, converging locally uniformly to
`F` off `Z` and to `G` off `Z'`, and concentrating energy at least `δ` at the points of `Z` and
`Z'`. Along a subsequence, each point of `Z` in `U` and of `Z'` in `U'` carries a mass at least
`δ`, and the energies of `F` on `U \ Z` and of `G` on `U' \ Z'` and these masses together are at
most `E₀`. -/
private theorem exists_strictMono_tendsto_setIntegral_ball_of_two {δ E₀ : ℝ}
    {Ω Ω' U U' : Set (ℝ × ℝ)} {f g : ℕ → ℝ × ℝ → ℝ} {F G : ℝ × ℝ → ℝ} {Z Z' : Finset (ℝ × ℝ)}
    (hU : IsOpen U) (hU' : IsOpen U') (hUΩ : U ⊆ Ω) (hU'Ω' : U' ⊆ Ω')
    (hf : ∀ k, IntegrableOn (f k) Ω) (hg : ∀ k, IntegrableOn (g k) Ω')
    (hf0 : ∀ k, ∀ y ∈ Ω, 0 ≤ f k y) (hg0 : ∀ k, ∀ y ∈ Ω', 0 ≤ g k y)
    (hE : ∀ k, (∫ y in U, f k y) + ∫ y in U', g k y ≤ E₀)
    (hF : TendstoLocallyUniformlyOn f F atTop (Ω \ ↑Z))
    (hG : TendstoLocallyUniformlyOn g G atTop (Ω' \ ↑Z'))
    (hcf : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, f k y)
    (hcg : ∀ z ∈ Z', ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', g k y) :
    ∃ (ψ : ℕ → ℕ) (m m' : ℝ × ℝ → ℝ), StrictMono ψ ∧
      (∀ z ∈ Z, z ∈ U → δ ≤ m z ∧ ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, f (ψ k) y)
        atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, F y))) ∧
      (∀ z ∈ Z', z ∈ U' → δ ≤ m' z ∧ ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε, g (ψ k) y)
        atTop (𝓝 (m' z + ∫ y in ball z ε \ {z}, G y))) ∧
      (∫ y in U \ ↑Z, F y) + (∑ z ∈ Z with z ∈ U, m z) +
        ((∫ y in U' \ ↑Z', G y) + ∑ z ∈ Z' with z ∈ U', m' z) ≤ E₀ := by
  obtain ⟨ψ, m, hψ, -, -, hδm, hmass, hsum⟩ := (
  exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le_of_concentration
      (ι := Bool) (μ := volume) (δ := δ) (E := E₀) (W := fun i ↦ cond i U U')
      (e := fun i ↦ cond i f g) (f := fun i ↦ cond i F G)
      (Z := fun i ↦ cond i (Z.filter (· ∈ U)) (Z'.filter (· ∈ U')))
      (by rintro (_ | _) <;> assumption)
      (by rintro (_ | _) z hz <;> exact (Finset.mem_filter.1 hz).2)
      (by rintro (_ | _) k y hy; exacts [hg0 k y (hU'Ω' hy), hf0 k y (hUΩ hy)])
      (by rintro (_ | _) k; exacts [(hg k).mono_set hU'Ω', (hf k).mono_set hUΩ])
      (fun k ↦ by rw [Fintype.sum_bool]; exact hE k)
      (by
        rintro (_ | _)
        · exact hG.mono fun y hy ↦ ⟨hU'Ω' hy.1, fun h ↦ hy.2 (Finset.mem_filter.2 ⟨h, hy.1⟩)⟩
        · exact hF.mono fun y hy ↦ ⟨hUΩ hy.1, fun h ↦ hy.2 (Finset.mem_filter.2 ⟨h, hy.1⟩)⟩)
      (by
        rintro (_ | _) z hz ε hε <;> obtain ⟨hzZ, hzU⟩ := Finset.mem_filter.1 hz
        · exact forall_eventually_le_setIntegral_ball_inter_of_subset hU' hzU hU'Ω' hg hg0
            (hcg z hzZ) ε hε
        · exact forall_eventually_le_setIntegral_ball_inter_of_subset hU hzU hUΩ hf hf0
            (hcf z hzZ) ε hε))
  have hset (S : Set (ℝ × ℝ)) (Z₀ : Finset (ℝ × ℝ)) : S \ ↑(Z₀.filter (· ∈ S)) = S \ ↑Z₀ := by
    rw [Finset.coe_filter]
    exact sdiff_inter_self_eq_sdiff
  rw [Fintype.sum_bool] at hsum
  simp only [Bool.cond_true, Bool.cond_false, hset] at hsum
  exact ⟨ψ, m true, m false, hψ,
    fun z hz hzU ↦ ⟨hδm true z (Finset.mem_filter.2 ⟨hz, hzU⟩),
      hmass true z (Finset.mem_filter.2 ⟨hz, hzU⟩)⟩,
    fun z hz hzU ↦ ⟨hδm false z (Finset.mem_filter.2 ⟨hz, hzU⟩),
      hmass false z (Finset.mem_filter.2 ⟨hz, hzU⟩)⟩, hsum⟩

open scoped Classical in
/-- **Compactness off finitely many bubbling points for pseudoholomorphic spheres over the
simplex.** Let `ω` be a two-form on a compact boundaryless manifold `M`, `σ` a family of Floer
data over the `n`-simplex, and `e : M → F` an injective `C¹` map into a normed space. There is a
threshold `δ > 0` with the following property.

Let `w_ν : OnePoint ℂ → M` be smooth spheres, pseudoholomorphic for the complex structure of the
Riemann sphere and `σ.J b_ν`, with energies at most `E₀`. Write `D_s` for the Euclidean disc
`|z| < s` in the real coordinates `Complex.equivRealProdCLM`, and read `w_ν` in the affine chart
and in the chart `invChart.symm` at `∞`. Then there are a subsequence, a limit `b₀` of the `b_ν`
along it, a radius `r ∈ (1, 2)`, finite sets `Z ⊆ D_2` and `Z' ⊆ D_2` of bubbling points of the two
readings, none on the circles `|z| = r` and `|z| = r⁻¹` respectively, limits `v`, `v'` of the
readings and a map `W` of the sphere such that, along the subsequence,

* off `Z`, the affine readings converge to `v` pointwise, locally uniformly after `e`, and with the
  derivatives of their expressions in every chart of `M`; `v` is `C¹` there and holomorphic for
  `σ.J b₀`; its energy density is integrable there, and is the locally uniform limit of the
  energy densities of the affine readings; and likewise for the readings at `∞`, `v'` and `Z'`;
* `W` is `v` in the affine chart off `Z`, and `v'` in the chart at `∞` off `Z'`;
* every point of `Z` in `D_r` carries a mass `m z ≥ δ`: for small `ε > 0`, the energies of the
  affine readings over the square `ball z ε` converge to `m z` plus the energy of `v` over the
  punctured square; and likewise every point of `Z'` in `D_{r⁻¹}`, with masses `m'`;
* the energy of `v` over `D_r` off `Z`, that of `v'` over `D_{r⁻¹}` off `Z'`, and the masses of the
  points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}` together are at most `E₀`.

On the sphere, the discs `D_r` of the affine chart and `D_{r⁻¹}` of the chart at `∞` are the two
sides of the circle `|z| = r`, which meets no bubbling point. -/
theorem exists_pos_forall_tendsto_onePoint_subseq_off_finset (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J (b k)) (w k)) →
      (∀ k, ω.energy (σ.J (b k)) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (w k) ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (b₀ : orderPolytope (Fin n)) (r : ℝ) (Z Z' : Finset (ℝ × ℝ))
        (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ) (W : OnePoint ℂ → M),
        StrictMono ψ ∧ Tendsto (fun k ↦ b (ψ k)) atTop (𝓝 b₀) ∧ 1 < r ∧ r < 2 ∧
        ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) ∧ (∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹) ∧
        -- The affine chart.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          Tendsto (fun k ↦ w (ψ k) (equivRealProdCLM.symm y)) atTop (𝓝 (v y))) ∧
        TendstoLocallyUniformlyOn (fun k y ↦ e (w (ψ k) (equivRealProdCLM.symm y))) (e ∘ v)
          atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun y ↦ w (ψ k) (equivRealProdCLM.symm y)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J b₀).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w (ψ k) (equivRealProdCLM.symm y)))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        -- The chart at `∞`.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          Tendsto (fun k ↦ w (ψ k) (invChart.symm (equivRealProdCLM.symm y))) atTop
            (𝓝 (v' y))) ∧
        TendstoLocallyUniformlyOn
          (fun k y ↦ e (w (ψ k) (invChart.symm (equivRealProdCLM.symm y)))) (e ∘ v')
          atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun k ↦ fderiv ℝ
            (extChartAt I α ∘ fun y ↦ w (ψ k) (invChart.symm (equivRealProdCLM.symm y))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((σ.J b₀).almostComplexStructureAt (v' y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v')
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w (ψ k) (invChart.symm (equivRealProdCLM.symm y))))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        -- The limit on the sphere.
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          W (equivRealProdCLM.symm y) = v y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          W (invChart.symm (equivRealProdCLM.symm y)) = v' y) ∧
        -- The masses and the energy.
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → δ ≤ m z ∧
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (ψ k) (equivRealProdCLM.symm y)) y) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → δ ≤ m' z ∧
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ w (ψ k) (invChart.symm (equivRealProdCLM.symm y))) y) atTop
            (𝓝 (m' z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y))) ∧
        (∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r \ ↑Z,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          (∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
          ((∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ \ ↑Z',
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y) +
          ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z) ≤ E₀ := by
  classical
  -- The parametrization of the simplex and the threshold of the parametric theorem.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU (hφ.of_le (by norm_cast)) he
  open SmoothTwoForm.IsNondegenerate in
  obtain ⟨δ, hδ, hpar⟩ := (
  exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric
      σ.isNondegenerate
      (fun x ↦ he.mdifferentiable (by norm_num) x) he_inj hC (isCompact_closedBall (0 : ℝ × ℝ) 2)
      (hF.mono hCU (subset_univ _)))
  refine ⟨δ, hδ, fun b w E₀ hw hhol hE ↦ ?_⟩
  set D : ℝ → Set (ℝ × ℝ) := fun s ↦ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s
  have hDo (s : ℝ) : IsOpen (D s) := isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hD2D : D 2 ⊆ closedBall 0 2 := fun _ hy ↦
    setOf_norm_equivRealProdCLM_symm_le_subset_closedBall 2 (mem_ball_zero_iff.1 hy).le
  -- The two readings of the spheres.
  set u : ℕ → ℝ × ℝ → M := fun k y ↦ w k (equivRealProdCLM.symm y) with hu_def
  set u' : ℕ → ℝ × ℝ → M := fun k y ↦ w k (invChart.symm (equivRealProdCLM.symm y))
    with hu'_def
  have hwu (k : ℕ) (z : ℂ) : w k z = u k (equivRealProdCLM z) := by
    simp only [hu_def, ContinuousLinearEquiv.symm_apply_apply]
  have hwu' (k : ℕ) (z : ℂ) : w k (invChart.symm z) = u' k (equivRealProdCLM z) := by
    simp only [hu'_def, ContinuousLinearEquiv.symm_apply_apply]
  have hus (k : ℕ) := contMDiff_of_onePoint_of_forall_eq (hw k) (hwu k)
  have hus' (k : ℕ) := contMDiff_of_onePoint_of_forall_invChart_symm_eq (hw k) (hwu' k)
  -- Parameters of the structures, and a subsequence along which they converge.
  choose p hpC hφp using fun k ↦ hφC (b k)
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p k))) (w k) :=
    (hφp k).symm ▸ hhol k
  obtain ⟨p₀, hp₀C, ψ₀, hψ₀, hp₀⟩ := hC.tendsto_subseq hpC
  have hfl (k : ℕ) (y : ℝ × ℝ) :=
    SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω (hhol' k) (hwu k) y
  have hfl' (k : ℕ) (y : ℝ × ℝ) :=
    SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_invChart_symm_eq ω (hhol' k)
      (hwu' k) y
  have hint (k : ℕ) := SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq (ω := ω)
    (hw k) (hwu k)
  have hint' (k : ℕ) :=
    SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq (ω := ω) (hw k)
      (hwu' k)
  have hnn (k : ℕ) (y : ℝ × ℝ) := SmoothTwoForm.floerEnergyDensity_nonneg σ.isNondegenerate
    (σ.tames_symplecticFormAt_J (φ (p k)) _) (hfl k y)
  have hnn' (k : ℕ) (y : ℝ × ℝ) := SmoothTwoForm.floerEnergyDensity_nonneg σ.isNondegenerate
    (σ.tames_symplecticFormAt_J (φ (p k)) _) (hfl' k y)
  have hA (k : ℕ) : ∫ y in D 2, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y ≤ E₀ :=
    ((σ.tames (b k)).setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq (hw k) (hhol k)
      (hwu k) _).trans (hE k)
  have hA' (k : ℕ) : ∫ y in D 2, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u' k) y ≤ E₀ :=
    ((σ.tames (b k)).setIntegral_floerEnergyDensity_zero_le_energy_of_forall_invChart_symm_eq
      (hw k) (hhol k) (hwu' k) _).trans (hE k)
  -- Compactness in the affine chart, then in the chart at `∞`.
  obtain ⟨φ₁, Z, v, -, hφ₁, hZ, -, hconc, hvC1, hconv, hpt, hdconv, hveq, hvint, hdens, -, -, -⟩ :=
    hpar (Ω := D 2) (p := fun k ↦ p (ψ₀ k)) (p₀ := p₀) (u := fun k ↦ u (ψ₀ k)) (A := E₀)
      (hDo 2) hD2D (fun k ↦ hpC _) hp₀ (fun k ↦ (hus _).contMDiffOn) (fun k y _ ↦ hfl _ y)
      (fun k ↦ (hint _).integrableOn) (fun k ↦ hA _)
  obtain ⟨φ₂, Z', v', -, hφ₂, hZ', -, hc', hvC1', hconv', hpt', hd', hveq', hvint', hρ', -, -, -⟩ :=
    hpar (Ω := D 2) (p := fun k ↦ p (ψ₀ (φ₁ k))) (p₀ := p₀) (u := fun k ↦ u' (ψ₀ (φ₁ k)))
      (A := E₀) (hDo 2) hD2D (fun k ↦ hpC _) (hp₀.comp hφ₁.tendsto_atTop)
      (fun k ↦ (hus' _).contMDiffOn) (fun k y _ ↦ hfl' _ y) (fun k ↦ (hint' _).integrableOn)
      (fun k ↦ hA' _)
  -- A radius whose circle meets no bubbling point.
  obtain ⟨r, ⟨hr1, hr2⟩, hrZ⟩ := (Ioo_infinite (by norm_num : (1 : ℝ) < 2)).exists_notMem_finset
    (Z.image (fun z ↦ ‖equivRealProdCLM.symm z‖) ∪ Z'.image (fun z ↦ ‖equivRealProdCLM.symm z‖⁻¹))
  have hrZ₀ (z : ℝ × ℝ) (hz : z ∈ Z) : ‖equivRealProdCLM.symm z‖ ≠ r := fun h ↦
    hrZ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, h⟩))
  have hrZ₁ (z : ℝ × ℝ) (hz : z ∈ Z') : ‖equivRealProdCLM.symm z‖ ≠ r⁻¹ := fun h ↦
    hrZ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hz, by rw [h, inv_inv]⟩))
  have hr0 : 0 < r := by linarith
  have hDr : D r ⊆ D 2 := preimage_mono (ball_subset_ball hr2.le)
  have hDr' : D r⁻¹ ⊆ D 2 := preimage_mono (ball_subset_ball (by
    rw [inv_le_comm₀ hr0 (by norm_num)]; linarith))
  -- The accounting of the energy on the two discs.
  obtain ⟨ψ, m, m', hψ, hm, hm', hsum⟩ := exists_strictMono_tendsto_setIntegral_ball_of_two
    (f := fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u (ψ₀ (φ₁ (φ₂ k)))))
    (g := fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u' (ψ₀ (φ₁ (φ₂ k)))))
    (hDo r) (hDo r⁻¹) hDr hDr' (fun k ↦ (hint _).integrableOn) (fun k ↦ (hint' _).integrableOn)
    (fun k y _ ↦ hnn _ y) (fun k y _ ↦ hnn' _ y)
    (fun k ↦ (hE (ψ₀ (φ₁ (φ₂ k)))).trans' <|
      (σ.tames _).setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv_le_energy
        (hw _) (hhol _) (hwu _) (hwu' _) r)
    (hdens.comp_tendsto hφ₂.tendsto_atTop) hρ'
    (fun z hz ε hε ↦ hφ₂.tendsto_atTop.eventually (hconc z hz ε hε)) hc'
  -- Assemble the conclusions along the final subsequence.
  have hχ : StrictMono (φ₂ ∘ ψ) := hφ₂.comp hψ
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have : Nonempty M := ⟨w 0 ∞⟩
  have hb : Tendsto (fun k ↦ b (ψ₀ (φ₁ (φ₂ (ψ k))))) atTop (𝓝 (φ p₀)) := by
    simp only [← hφp]
    exact tendsto_subtype_rng.2 <|
      (hφ.continuousOn.continuousAt (hU.mem_nhds (hCU hp₀C))).tendsto.comp
        (hp₀.comp (hφ₁.comp hχ).tendsto_atTop)
  exact ⟨ψ₀ ∘ φ₁ ∘ φ₂ ∘ ψ, φ p₀, r, Z, Z', v, v', m, m',
    fun x ↦ limUnder atTop fun k ↦ w (ψ₀ (φ₁ (φ₂ (ψ k)))) x, hψ₀.comp (hφ₁.comp hχ), hb, hr1,
    hr2, hZ, hZ', hrZ₀, hrZ₁, hvC1, fun y hy ↦ (hpt y hy).comp hχ.tendsto_atTop,
    hconv.comp_tendsto hχ.tendsto_atTop, fun α ↦ (hdconv α).comp_tendsto hχ.tendsto_atTop, hveq,
    hvint, hdens.comp_tendsto hχ.tendsto_atTop, hvC1',
    fun y hy ↦ (hpt' y hy).comp hψ.tendsto_atTop, hconv'.comp_tendsto hψ.tendsto_atTop,
    fun α ↦ (hd' α).comp_tendsto hψ.tendsto_atTop, hveq', hvint', hρ'.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ ((hpt y hy).comp hχ.tendsto_atTop).limUnder_eq,
    fun y hy ↦ ((hpt' y hy).comp hψ.tendsto_atTop).limUnder_eq, hm, hm', hsum⟩

end SymplecticGeometry.Floer.JHSimplex

end
