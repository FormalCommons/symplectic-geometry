/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.Compact

/-!
# Convergence off bubbling points on the shifted cylinders, with one threshold

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, and let
`φ : P → orderPolytope (Fin n)` be a parametrization of the simplex by a finite-dimensional normed
space, `C³` on an open set `U` and onto the simplex from a compact `C ⊆ U`, such as the one of
`SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope`. The data `σ.cylinderJ φ p`,
`σ.cylinderKt φ p` of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`
carry, as `p` runs over `C`, the data of every shifted cylinder of every trajectory of type `σ`.

This file proves compactness off finitely many bubbling points for solutions `u_ν` of the Floer
equation for the data at parameters `p_ν ∈ C`, of period one in `t`, on the whole cylinder and with
one threshold `δ > 0`, chosen before the sequence: along a subsequence the parameters converge to
some `p₀ ∈ C`, and the solutions converge off the translates `Z + (0, k)` of a finite set `Z` of
the strip `ℝ × [0, 1)` with `#Z δ ≤ E`, the bound of the energies over the strip. As in Tau Ceti,
sizes in `M` are measured through an injective `C¹` map `e : M → F` into a normed space; the
solutions converge locally uniformly after `e`, and pointwise in `M`.

## Main results

* `Floer.JHSimplex.exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset`:
  the compactness theorem above.

## Proof

The proof adapts those of Tau Ceti's private theorems `exists_pos_forall_subseq_ball_add_int`
and `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed`), which treat data invariant
under integer translations or independent of `s` near the ends, window by window. The data here are
neither, but by the translation rule (`Floer.JHSimplex.cylinderJ_add`,
`Floer.JHSimplex.cylinderKt_add`) the data at `p` on the unit disc about an integer point `(m, k)`
are, translated back to the origin, the data at a parameter `p' ∈ C` with
`φ p' = simplexFlow n m (φ p)`, which exists since `φ` maps `C` onto the simplex. So the threshold
of Tau Ceti's compactness theorem over a compact parameter window,
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the same
namespace, on `C × closedBall 0 1` serves every window. The energy over such a disc is at most
twice the energy over the strip (`TauCeti.setIntegral_ball_intCast_le_two_mul_of_periodic`),
and the windows are assembled by
`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`, which accounts for the
threshold `δ / 2` of the result.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points).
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

/-- The windows: one threshold `δ` serves for the open unit disc about every integer point
`c = (m, k)`. Solutions for the data at parameters `p_ν ∈ C`, with energy at most `E₀` over the
disc about `c`, have a subsequence and a finite set `Z` in the unit disc `ball 0 1` such that,
along it, energy at least `δ` concentrates at the points of `Z + c`, and off `Z + c` the energy
densities are bounded on compact subsets of the disc about `c` and the solutions read through `e`
converge locally uniformly there. -/
private theorem exists_pos_forall_subseq_ball_add_int (hω : ω.IsNondegenerate)
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : IsCompact C) (hφ : ContDiffOn ℝ 3 (fun p ↦ (φ p : Fin n → ℝ)) U)
    (hφC : ∀ b : orderPolytope (Fin n), ∃ p ∈ C, φ p = b) :
    ∃ δ > 0, ∀ (m : ℤ × ℤ) ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (p k) z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z).toLinearMap) →
      (∀ k, ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → F), StrictMono ψ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ k))) (u (ψ k)) y) ∧
        (∀ L, IsCompact L → L ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ A, ∀ k, ∀ y ∈ L,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ k))) (u (ψ k)) y ≤ A) ∧
        TendstoLocallyUniformlyOn (fun k ↦ e ∘ u (ψ k)) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z)) := by
  -- The threshold of the compactness theorem over the window `C × closedBall 0 1`.
  obtain ⟨c, hc, hJc⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ hω φ he
  obtain ⟨B, hB, hBt⟩ := σ.exists_forall_norm_mvfderiv_hamiltonianVectorField_cylinderKt_le hω φ he
  obtain ⟨δ, hδ, hwin⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) (J := σ.cylinderJ φ)
      (fun x ↦ he.mdifferentiable (by norm_num) x) he_inj (hU.prod isOpen_univ) hC
      (isCompact_closedBall (0 : ℝ × ℝ) 1) (prod_mono hCU (subset_univ _))
      (fun α ↦ σ.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ (hφ.of_le (by norm_num)) α)
      (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
      (fun α ↦ σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt hω hU (k := 2)
        (by exact_mod_cast hφ) α)
      (fun p _ z _ x ↦ σ.tames_symplecticFormAt_cylinderJ hω φ p z x) hc
      (fun p _ z _ x v ↦ hJc p z x v)
      (fun p _ z _ x ↦ (ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e x).trans hB)
      fun p _ z _ x ↦ hBt p z x
  refine ⟨δ, hδ, fun m p u E₀ hpC hu hfl hE ↦ ?_⟩
  set c : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))
  -- The parameters `q k` whose data at the origin are the data of `p k` at `c`.
  have hq (k : ℕ) : ∃ q ∈ C, (φ q : Fin n → ℝ) = simplexFlow n m.1 (φ (p k)) := by
    obtain ⟨q, hq, hφq⟩ := hφC ⟨_, simplexFlow_mem_orderPolytope (m.1 : ℝ) (φ (p k)).property⟩
    exact ⟨q, hq, congrArg Subtype.val hφq⟩
  choose q hqC hφq using hq
  have hJq (k : ℕ) (y : ℝ × ℝ) : σ.cylinderJ (I := I) φ (p k) (y + c) = σ.cylinderJ φ (q k) y :=
    σ.cylinderJ_add φ (hφq k) _ y
  have hKq (k : ℕ) : σ.cylinderKt φ (q k) = fun y ↦ σ.cylinderKt φ (p k) (y + c) :=
    funext fun y ↦ (σ.cylinderKt_add φ (hφq k) m.2 y).symm
  -- The window `y ↦ u k (y + c)` has the translated energy density.
  have hρ (k : ℕ) : ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (q k))
      (fun y ↦ u k (y + c)) =
        fun y ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) (y + c) := by
    rw [hKq]
    exact funext (ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) _ (u k) c)
  -- The energy densities are continuous and nonnegative.
  have hcont (k : ℕ) :
      Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k)) :=
    continuousOn_univ.1 (SmoothTwoForm.continuousOn_floerEnergyDensity_of_parametric
      (Ks := fun _ _ _ ↦ 0) (W := U ×ˢ univ)
      (fun α ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 0) α).continuousOn)
      (fun α ↦ (σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt hω hU (k := 0)
        (hφ.of_le (by norm_num)) α).continuousOn) isOpen_univ
      (fun _ _ ↦ ⟨hCU (hpC k), mem_univ _⟩) ((hu k).of_le (by norm_num)).contMDiffOn)
  have hnn (k : ℕ) (y : ℝ × ℝ) :
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) y :=
    SmoothTwoForm.floerEnergyDensity_nonneg hω (σ.tames_symplecticFormAt_cylinderJ hω φ _ _ _)
      (hfl k y)
  obtain ⟨ψ, hψ, -, -, -, Z, -, -, hconc, hbd, v, -, hlim, -⟩ := hwin (Ω := ball 0 1) (p := q)
    (u := fun k y ↦ u k (y + c)) (E₀ := E₀) isOpen_ball ball_subset_closedBall hqC
    (fun k ↦ ((hu k).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn)
    (fun k y _ ↦ by
      have h := ω.perturbedMFDeriv_comp_add_right (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) c y
      beta_reduce at h ⊢
      rw [← hJq, hKq, h]
      exact hfl k (y + c))
    (fun k ↦ by
      rw [hρ k]
      exact (((hcont k).comp (continuous_id.add continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
    (fun k ↦ by
      rw [hρ k, setIntegral_ball_comp_add_right, zero_add]
      exact hE k)
  -- Carry the conclusions back from the window to the plane.
  refine ⟨ψ, Z, fun y ↦ e (v (y - c)), hψ, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun k hk ↦ ?_,
    fun L hL hLZ ↦ ?_, (hlim.comp (· - c) (mapsTo_preimage _ _)
      (continuous_sub_right _).continuousOn).congr fun k y _ ↦ ?_⟩
  · beta_reduce at hk
    rw [hρ] at hk
    rw [← setIntegral_ball_comp_add_right]
    exact hk.trans (setIntegral_mono_set
      (((hcont _).comp (continuous_id.add continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall z ε) |>.mono_set ball_subset_closedBall)
      (Eventually.of_forall fun y ↦ hnn _ _) inter_subset_left.eventuallySubset)
  · obtain ⟨A, hA⟩ := hbd _ (hL.image (continuous_sub_right c)) (image_subset_iff.2 hLZ)
    refine ⟨A, fun k y hy ↦ ?_⟩
    simpa [hρ] using hA k (y - c) (mem_image_of_mem _ hy)
  · simp

/-- **Convergence off finitely many bubbling points on the shifted cylinders, with one
threshold.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `σ` a
family of Floer data over the `n`-simplex, and `e : M → F` an injective `C¹` map into a normed
space. Let `φ` map a finite-dimensional normed space `P` to the simplex, `C³` on an open set `U`
and onto the simplex from a compact set `C ⊆ U`. There is a threshold `δ > 0` with the following
property.

Let `u_ν : ℝ × ℝ → M` be `C³` maps of period one in `t` that solve the Floer equation for the data
`σ.cylinderJ φ (p_ν)`, `σ.cylinderKt φ (p_ν) dt` at parameters `p_ν ∈ C`, with integrable energy
densities over the strip `ℝ × [0, 1)` and energies there at most `E₀`. Then there are a subsequence,
a limit `p₀ ∈ C` of the parameters along it, a finite set `Z` in the strip with `#Z δ ≤ E₀`, and a
map `v` of period one in `t`, continuous off the translates `Z + (0, k)` of `Z`, such that along the
subsequence

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact set disjoint from the translates
  of `Z`;
* off the translates of `Z`, the solutions converge to `v` locally uniformly after `e`, and
  pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset
    (hω : ω.IsNondegenerate) (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hU : IsOpen U) (hCU : C ⊆ U) (hC : IsCompact C)
    (hφ : ContDiffOn ℝ 3 (fun p ↦ (φ p : Fin n → ℝ)) U)
    (hφC : ∀ b : orderPolytope (Fin n), ∃ p ∈ C, φ p = b) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) → (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (p k) z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (p₀ : P) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧ p₀ ∈ C ∧
        Tendsto (fun j ↦ p (ψ j)) atTop (𝓝 p₀) ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ j in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)) y) ∧
        (∀ L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ j, ∀ y ∈ L,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ j))) (u (ψ j)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun j ↦ e ∘ u (ψ j)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun j ↦ u (ψ j) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hwin⟩ :=
    exists_pos_forall_subseq_ball_add_int hω σ he he_inj hU hCU hC hφ hφC
  refine ⟨δ / 2, half_pos hδ, fun p u E₀ hpC hu hper hfl hint hE ↦ ?_⟩
  -- First make the parameters converge.
  obtain ⟨p₀, hp₀, ψ₀, hψ₀, hlim₀⟩ := hC.tendsto_subseq hpC
  set f : ℕ → ℝ × ℝ → ℝ :=
    fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ₀ k))) (u (ψ₀ k))
  -- The energy densities are nonnegative, continuous and of period one in `t`, and the energy
  -- over the unit disc about each integer point is at most `2 * E₀`.
  have hf0 (k : ℕ) (y : ℝ × ℝ) : 0 ≤ f k y :=
    SmoothTwoForm.floerEnergyDensity_nonneg hω (σ.tames_symplecticFormAt_cylinderJ hω φ _ _ _)
      (hfl _ y)
  have hKper (q : P) (s t : ℝ) : σ.cylinderKt φ q (s, t + 1) = σ.cylinderKt φ q (s, t) := by
    funext y
    simp only [cylinderKt_apply]
    rw [σ.periodic]
  have hfper (k : ℕ) (s t : ℝ) : f k (s, t + 1) = f k (s, t) :=
    ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (hKper _) (hper _) s t
  have hcont (k : ℕ) : Continuous (f k) :=
    continuousOn_univ.1 (SmoothTwoForm.continuousOn_floerEnergyDensity_of_parametric
      (Ks := fun _ _ _ ↦ 0) (W := U ×ˢ univ)
      (fun α ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 0) α).continuousOn)
      (fun α ↦ (σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt hω hU (k := 0)
        (hφ.of_le (by norm_num)) α).continuousOn) isOpen_univ
      (fun _ _ ↦ ⟨hCU (hpC _), mem_univ _⟩) ((hu _).of_le (by norm_num)).contMDiffOn)
  have hE2 (k : ℕ) (m : ℤ × ℤ) : ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, f k z ≤ 2 * E₀ :=
    setIntegral_ball_intCast_le_two_mul_of_periodic (μ := volume) (hf0 k) (hfper k) (hint _)
      (hE _) (m.1 : ℝ) m.2
  -- The windows apply to every subsequence; they are assembled into one subsequence.
  obtain ⟨φ', Z, w, hφ', hZ, hcard, hconc, hbd, -, hlim⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic
      (F := fun k ↦ e ∘ u (ψ₀ k)) (g := f) hδ hf0 hfper (fun k ↦ hint _) (fun k ↦ hE _)
      (fun k s t ↦ by simp [hper]) hcont fun m ψ _ ↦ by
        obtain ⟨φ, Z, v, hφ, hconc, hbd, hlim⟩ := hwin m (p := fun k ↦ p (ψ₀ (ψ k)))
          (u := fun k ↦ u (ψ₀ (ψ k))) (fun k ↦ hpC _) (fun k ↦ hu _) (fun k ↦ hfl _)
          fun k ↦ hE2 _ m
        exact ⟨φ, hφ, Z, v, hconc, hbd, hlim⟩
  -- The limit is read back in `M` through `e`; as a pointwise limit it has period one in `t`.
  have hec : Continuous e := he.continuous
  have hw : ContinuousOn w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    hlim.continuousOn (Frequently.of_forall fun n ↦ (hec.comp (hu _).continuous).continuousOn)
  obtain ⟨v, hv, -, hev, hpt⟩ := isCompact_univ.exists_tendsto_of_tendsto_comp hec.continuousOn
    he_inj.injOn (fun _ _ ↦ .of_forall fun _ ↦ mem_univ _) hw fun z hz ↦ hlim.tendsto_at hz
  have : T2Space M := .of_injective_continuous he_inj hec
  have : Nonempty M := ⟨u 0 0⟩
  have hvv : EqOn (fun y ↦ limUnder atTop fun n ↦ u (ψ₀ (φ' n)) y) v
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦ (hpt y hy).limUnder_eq
  refine ⟨ψ₀ ∘ φ', p₀, Z, fun y ↦ limUnder atTop fun n ↦ u (ψ₀ (φ' n)) y, hψ₀.comp hφ', hp₀,
    hlim₀.comp hφ'.tendsto_atTop, hZ, by linarith,
    fun z hz ε hε ↦ (hconc z hz ε hε).mono fun j hj ↦ (half_le_self hδ.le).trans hj, hbd,
    hv.congr hvv, fun s t ↦ by simp only [hper], hlim.congr_right fun y hy ↦ ?_,
    fun y hy ↦ hvv hy ▸ hpt y hy⟩
  simp only [comp_apply, hvv hy]
  exact (hev hy).symm

end SymplecticGeometry.Floer.JHSimplex

end
