/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereCompactness
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationLimit
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ

/-!
# The sphere limit over the bubbling points, and the energy

The compactness theorem for spheres over the simplex,
`Floer.JHSimplex.exists_pos_forall_tendsto_onePoint_subseq_off_finset`
(`Limit/SphereCompactness.lean`), gives, along a subsequence, a limit `W : OnePoint ℂ → M` of
the spheres off finitely many bubbling points. It is read in the two charts of the Riemann
sphere, the affine chart and the chart `OnePoint.invChart.symm` at `∞`, in the real coordinates
`Complex.equivRealProdCLM`, on the Euclidean disc `|z| < 2` of each: there it is a `C¹` map `v`
(resp. `v'`) off a finite set `Z` (resp. `Z'`), holomorphic for the limit structure `σ.J b₀`, with
integrable energy density. This file proves that such a limit agrees off the bubbling points with
a smooth sphere which is pseudoholomorphic for the complex structure of the Riemann sphere and
`σ.J b₀` (`Floer.JHSimplex.exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset`).

Since the Riemann sphere is compact, no energy escapes in the limit: the energies of the spheres
converge to the energy of the smooth limit sphere plus the masses of the bubbling points, those
of the affine chart in `|z| < r` and those of the chart at `∞` in `|z| < r⁻¹`
(`TauCeti.SmoothTwoForm.tendsto_energy_onePoint_of_tendstoLocallyUniformlyOn`). This only
needs the convergence of the energy densities and the masses that
`Floer.JHSimplex.exists_pos_forall_tendsto_onePoint_subseq_off_finset` gives, and holds for any
almost complex structures.

The extension holds for any smooth almost complex structure `J₀` tamed by a nondegenerate form
`ω` on a compact manifold, with a uniform tameness constant with respect to an injective
differentiable map `e : M → F`
(`exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`); for a family of Floer data over the simplex the
constant comes from the compactness of `M`
(`Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le`).

Both results apply to the sphere components of a sequence of Floer trajectories of bounded
energy, reparametrized by any pseudoholomorphic diffeomorphisms of the Riemann sphere, such as
Möbius maps: along a subsequence, the reparametrized spheres converge off finitely many bubbling
points to a smooth pseudoholomorphic limit sphere, in both charts of the Riemann sphere and in the
sense of `Floer.JHSimplex.exists_pos_forall_tendsto_onePoint_subseq_off_finset`: pointwise,
locally uniformly after `e`, with the derivatives of their expressions in every chart of `M`, and
with their energy densities. Their energies
`Floer.Trajectory.sphereEnergy` converge to its energy plus the masses of the bubbling points
(`Floer.Trajectory.exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset`).

## Proof

In each chart, Tau Ceti's removal of finitely many finite-energy punctures,
`exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, fills the reading over its bubbling points to a map
that is smooth and `J₀`-holomorphic on the whole disc. The two filled readings are compatible
on the annulus where both charts read the disc of radius `2`: off finitely many points both
compute `W`, and both are continuous, so they agree there (`M` is Hausdorff, since `e` is
injective and continuous). They then glue to the sphere by
`TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_eq_inv`
(`Floer/Compactness/Sphere.lean`), which needs no removal of singularities.

For the energy, the energy of a sphere is that of its affine reading over `|z| < r` plus that of
its reading at `∞` over `|z| < r⁻¹`, since the circle `|z| = r` is a null set
(`energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv`, in the namespace
`TauCeti.SmoothTwoForm`).
On each disc, whose closure lies in `|z| < 2` and whose boundary meets no bubbling point, the
energies converge to that of the limit plus the masses inside
(`MeasureTheory.tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset`), and the limit
reading agrees with that of the limit sphere off the bubbling points.

For trajectories, a sphere component composed with a pseudoholomorphic diffeomorphism is smooth
and pseudoholomorphic for the structure of `σ` at its point of attachment
(`Floer.Trajectory.isPseudoholomorphic_sphereMap`), and has the energy of the component, by Tau
Ceti's `TauCeti.SmoothTwoForm.energy_comp_diffeomorph`; that energy is at most the energy of the
trajectory (`Floer.Trajectory.sphereEnergy_le_energy`). So the compactness theorem and the two
results above apply to these spheres.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 4.6 (bubbling off finitely many points, and
  the energy of the limit and of the bubbles).
-/

public section

open Complex Filter Function Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A limit off finitely many points of the Riemann sphere extends to a pseudoholomorphic
sphere.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M` taming a
smooth almost complex structure `J₀`, uniformly with constant `c > 0` with respect to an injective
differentiable map `e : M → F`. Write `D` for the Euclidean disc `|z| < 2` in the real
coordinates `Complex.equivRealProdCLM`. Let `W : OnePoint ℂ → M` be read as `v` in the affine
chart off a finite set `Z ⊆ D`, and as `v'` in the chart `invChart.symm` at `∞` off a finite set
`Z' ⊆ D`, where `v` and `v'` are `C¹` and `J₀`-holomorphic, with integrable energy densities, on
`D \ Z` and `D \ Z'`. Then there is a smooth sphere `w`, pseudoholomorphic for the complex
structure of the Riemann sphere and `J₀`, which is `v` in the affine chart off `Z` and `v'` in the
chart at `∞` off `Z'`; so `w` agrees with `W` there. -/
theorem IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {Z Z' : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M} {W : OnePoint ℂ → M}
    (hZ : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2)
    (hZ' : ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hhol : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hint : MeasureTheory.IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hv' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hhol' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (v' y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y).toLinearMap)
    (hint' : MeasureTheory.IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v')
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hW : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      W (equivRealProdCLM.symm y) = v y)
    (hW' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      W (invChart.symm (equivRealProdCLM.symm y)) = v' y) :
    ∃ w : OnePoint ℂ → M, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ w ∧
      (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
        w (equivRealProdCLM.symm y) = v y) ∧
      (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
        w (invChart.symm (equivRealProdCLM.symm y)) = v' y) := by
  set R : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set D : Set (ℝ × ℝ) := R.symm ⁻¹' ball (0 : ℂ) 2
  have hD : IsOpen D := isOpen_ball.preimage R.symm.continuous
  have hmemD (z : ℂ) : R z ∈ D ↔ ‖z‖ < 2 := by
    simp only [D, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]
  have : T2Space M := .of_injective_continuous he_inj (continuous_iff_continuousAt.2
    fun x ↦ (he x).continuousAt)
  -- Fill the bubbling points of each reading.
  obtain ⟨u, hu, huC, huhol, -⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite J₀ hJ₀ he he_inj hc hJc hD
      hZ hv hhol hint
  obtain ⟨u', hu', huC', huhol', -⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite J₀ hJ₀ he he_inj hc hJc hD
      hZ' hv' hhol' hint'
  -- The two fillings agree on the annulus where both charts read the disc of radius `2`.
  have hcompat (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 2) (hz' : ‖z⁻¹‖ < 2) :
      u (R z) = u' (R z⁻¹) := by
    have hA : ContinuousAt (fun p ↦ u (R p)) z :=
      ((huC.continuousOn.continuousAt (hD.mem_nhds ((hmemD z).2 hz)))).comp
        R.continuous.continuousAt
    have hi : ContinuousAt (fun p : ℂ ↦ R p⁻¹) z :=
      R.continuous.continuousAt.comp (f := fun p : ℂ ↦ p⁻¹) (continuousAt_inv₀ hz0)
    have hB : ContinuousAt (fun p ↦ u' (R p⁻¹)) z :=
      ((huC'.continuousOn.continuousAt (hD.mem_nhds ((hmemD _).2 hz')))).comp
        (f := fun p : ℂ ↦ R p⁻¹) hi
    set S : Set ℂ := R.symm '' ↑Z ∪ (fun y ↦ (R.symm y)⁻¹) '' ↑Z'
    have hS : S.Finite := (Z.finite_toSet.image _).union (Z'.finite_toSet.image _)
    have hU : {p : ℂ | ‖p‖ < 2 ∧ p ≠ 0 ∧ ‖p⁻¹‖ < 2} ∈ 𝓝[≠] z :=
      nhdsWithin_le_nhds ((continuous_norm.continuousAt.eventually_lt continuousAt_const hz).and
        ((eventually_ne_nhds hz0).and
          ((continuousAt_inv₀ hz0).norm.eventually_lt continuousAt_const hz')))
    have hev : (fun p ↦ u (R p)) =ᶠ[𝓝[≠] z] fun p ↦ u' (R p⁻¹) := by
      filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite hU hS.to_subtype] with p ⟨⟨hp, hp0, hp'⟩, hpS⟩
      have hpZ : R p ∈ D \ ↑Z :=
        ⟨(hmemD p).2 hp, fun h ↦ hpS (Or.inl ⟨R p, h, R.symm_apply_apply p⟩)⟩
      have hpZ' : R p⁻¹ ∈ D \ ↑Z' := ⟨(hmemD _).2 hp', fun h ↦
        hpS (Or.inr ⟨R p⁻¹, h, by simp only [R.symm_apply_apply, inv_inv]⟩)⟩
      rw [(hu _ hpZ).eq_of_nhds, (hu' _ hpZ').eq_of_nhds, ← hW _ hpZ, ← hW' _ hpZ',
        R.symm_apply_apply, R.symm_apply_apply, invChart_symm_of_ne_zero (inv_ne_zero hp0),
        inv_inv]
    exact ((hA.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hB).1 hev).eq_of_nhds
  -- Glue the two fillings into a sphere.
  obtain ⟨w, hwC, hwhol, hw, hw'⟩ :=
    exists_contMDiff_isPseudoholomorphic_onePoint_of_eq_inv one_lt_two huC huhol huC' huhol'
      hcompat
  refine ⟨w, hwC, hwhol, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hw _ (mem_ball_zero_iff.1 hy.1), R.apply_symm_apply]
    exact (hu y hy).eq_of_nhds
  · rw [hw' _ (mem_ball_zero_iff.1 hy.1), R.apply_symm_apply]
    exact (hu' y hy).eq_of_nhds

section Energy

open MeasureTheory

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
open scoped Classical in
/-- One chart of `tendsto_energy_onePoint_of_tendstoLocallyUniformlyOn`: on the Euclidean disc
`D_s`, `s < 2`, whose circle meets no point of `Z`, the energies of `u k` converge to that of `u₀`
plus the masses of the points of `Z` in `D_s`. -/
private theorem tendsto_setIntegral_floerEnergyDensity_zero_ball {u : ℕ → ℝ × ℝ → M}
    {u₀ v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {s : ℝ} (hs : s < 2)
    (hu : ∀ k, Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k)))
    (hu₀ : Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u₀))
    (hZs : ∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ s)
    (hv : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z, u₀ y = v y)
    (hdens : TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) :
    Tendsto (fun k ↦ ∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y) atTop
      (𝓝 ((∫ y in equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u₀ y) +
        ∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s, m z)) := by
  -- Instance search does not see `volume` on `ℝ × ℝ` as a product measure.
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := Measure.prod.instNullSingletonClass_fst
  set R : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set ρ : (ℝ × ℝ → M) → ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  have hopen (t : ℝ) : IsOpen (R.symm ⁻¹' ball (0 : ℂ) t) :=
    isOpen_ball.preimage R.symm.continuous
  -- The densities of `u₀` and `v` agree off `Z` in the disc of radius `2`.
  have hρ : ∀ y ∈ R.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z, ρ u₀ y = ρ v y := fun y hy ↦
    floerEnergyDensity_congr_of_eventuallyEq ω _ _ <| Filter.eventually_of_mem
      (((hopen 2).sdiff Z.finite_toSet.isClosed).mem_nhds hy) hv
  have hclosure : closure (R.symm ⁻¹' ball (0 : ℂ) s) ⊆ R.symm ⁻¹' closedBall (0 : ℂ) s :=
    closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage R.symm.continuous)
  have hsub : R.symm ⁻¹' ball (0 : ℂ) s \ ↑Z ⊆ R.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z :=
    sdiff_subset_sdiff_left (preimage_mono (ball_subset_ball hs.le))
  have hnull : (R.symm ⁻¹' ball (0 : ℂ) s \ ↑Z : Set (ℝ × ℝ)) =ᵐ[volume]
      R.symm ⁻¹' ball (0 : ℂ) s :=
    sdiff_null_ae_eq_self (Z.finite_toSet.countable.measure_zero _)
  have hint : IntegrableOn (ρ v) (R.symm ⁻¹' ball (0 : ℂ) s) := by
    refine (integrableOn_congr_set_ae hnull).1 ?_
    exact (hu₀.integrableOn.congr_fun (fun y hy ↦ hρ y (hsub hy))
      ((hopen s).measurableSet.diff Z.finite_toSet.measurableSet))
  have hlim := tendsto_setIntegral_of_tendstoLocallyUniformlyOn_sdiff_finset (hopen s)
    ((R.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)).of_isClosed_subset
      isClosed_closure hclosure)
    (fun z hz hzc ↦ mem_ball_zero_iff.2 <| lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 (hclosure hzc)) (hZs z hz))
    (Filter.Eventually.of_forall fun k ↦ (hu k).integrableOn) hint
    (hdens.mono (sdiff_subset_sdiff_left
      (hclosure.trans (preimage_mono (closedBall_subset_ball hs))))) hm
  rwa [setIntegral_congr_fun ((hopen s).measurableSet.diff Z.finite_toSet.measurableSet)
    (fun y hy ↦ (hρ y (hsub hy)).symm), setIntegral_congr_set hnull] at hlim

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
open scoped Classical in
/-- **No energy is lost in the limit of pseudoholomorphic spheres.** Let `w_k` be smooth spheres,
pseudoholomorphic for the complex structure of the Riemann sphere and `J k`, and `w₀` a smooth
sphere, pseudoholomorphic for `J₀`. Write `D_s` for the Euclidean disc `|z| < s` in the real
coordinates `Complex.equivRealProdCLM`, and let `2⁻¹ < r < 2`. Let the energy densities of the
readings of `w_k` in the affine chart converge locally uniformly on `D_2 \ Z`, for a finite set
`Z` none of whose points has `|z| = r`, to the energy density of a map `v` that agrees with the
reading of `w₀` there, and let every point `z` of `Z` in `D_r` carry a mass `m z`: for small
`ε > 0`, the energies of the readings over `ball z ε` converge to `m z` plus the energy of `v` over
the punctured ball. Let the same hold in the chart `invChart.symm` at `∞`, with `Z'`, `r⁻¹`, `v'`
and `m'`. Then the energies of the `w_k` converge to the energy of `w₀` plus the masses of the
points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`.

This is what `Floer.JHSimplex.exists_pos_forall_tendsto_onePoint_subseq_off_finset` and
`Floer.JHSimplex.exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset` give for a sequence
of pseudoholomorphic spheres `w k` over the simplex, along the subsequence `ψ` that the former
chooses: applied to the spheres `w (ψ k)`, with `J k = σ.J (b (ψ k))` and `J₀ = σ.J b₀`. -/
theorem tendsto_energy_onePoint_of_tendstoLocallyUniformlyOn
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {w : ℕ → OnePoint ℂ → M} {w₀ : OnePoint ℂ → M}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (J k) (w k))
    (hw₀ : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀)
    (hhol₀ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w₀)
    {r : ℝ} (hr1 : 2⁻¹ < r) (hr2 : r < 2) {Z Z' : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M}
    {m m' : ℝ × ℝ → ℝ}
    (hZr : ∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r)
    (hZr' : ∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹)
    (hdens : TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w k (equivRealProdCLM.symm y)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hdens' : TendstoLocallyUniformlyOn
      (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') atTop
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hw₀v : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      w₀ (equivRealProdCLM.symm y) = v y)
    (hw₀v' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      w₀ (invChart.symm (equivRealProdCLM.symm y)) = v' y)
    (hm : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
        (𝓝 (m' z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y))) :
    Tendsto (fun k ↦ ω.energy (J k)
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (w k)) atTop
      (𝓝 (ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
            (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) w₀ +
        ((∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
          ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z))) := by
  have hr0 : 0 < r := (inv_pos.2 two_pos).trans hr1
  have hr2' : r⁻¹ < 2 := (inv_lt_comm₀ hr0 two_pos).2 hr1
  have hwu (u : OnePoint ℂ → M) (z : ℂ) : u z = (fun y ↦ u (equivRealProdCLM.symm y))
      (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hwu' (u : OnePoint ℂ → M) (z : ℂ) : u (invChart.symm z) =
      (fun y ↦ u (invChart.symm (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hA := tendsto_setIntegral_floerEnergyDensity_zero_ball hr2
    (fun k ↦ integrable_floerEnergyDensity_zero_of_forall_eq (hw k) (hwu (w k)))
    (integrable_floerEnergyDensity_zero_of_forall_eq hw₀ (hwu w₀)) hZr hw₀v hdens hm
  have hB := tendsto_setIntegral_floerEnergyDensity_zero_ball hr2'
    (fun k ↦ integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq (hw k) (hwu' (w k)))
    (integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq hw₀ (hwu' w₀)) hZr' hw₀v'
    hdens' hm'
  rw [energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv hw₀ hhol₀
    (v := fun y ↦ w₀ (equivRealProdCLM.symm y))
    (v' := fun y ↦ w₀ (invChart.symm (equivRealProdCLM.symm y))) (hwu w₀) (hwu' w₀) hr0,
    add_add_add_comm]
  exact (hA.add hB).congr fun k ↦
    (energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv (hw k) (hhol k)
      (v := fun y ↦ w k (equivRealProdCLM.symm y))
      (v' := fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) (hwu (w k)) (hwu' (w k))
      hr0).symm

end Energy

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The sphere limit over the simplex extends over the bubbling points.** Let `σ` be a family of
Floer data over the `n`-simplex on a compact boundaryless manifold `M`, `b₀` a point of the
simplex, and `e : M → F` an injective `C¹` map into a normed space. Write `D` for the Euclidean
disc `|z| < 2` in the real coordinates `Complex.equivRealProdCLM`. Let `W : OnePoint ℂ → M` be
read as `v` in the affine chart off a finite set `Z ⊆ D` and as `v'` in the chart `invChart.symm`
at `∞` off a finite set `Z' ⊆ D`, where `v` and `v'` are `C¹` and `σ.J b₀`-holomorphic, with
integrable energy densities, on `D \ Z` and `D \ Z'`. This is what
`exists_pos_forall_tendsto_onePoint_subseq_off_finset` gives for the limit of a subsequence of
pseudoholomorphic spheres. Then there is a smooth sphere `w`, pseudoholomorphic for the complex
structure of the Riemann sphere and `σ.J b₀`, which is `v` in the affine chart off `Z` and `v'` in
the chart at `∞` off `Z'`, so which agrees with `W` there. -/
theorem exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset (σ : JHSimplex ω n)
    (b₀ : orderPolytope (Fin n)) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) {Z Z' : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M} {W : OnePoint ℂ → M}
    (hZ : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2)
    (hZ' : ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hhol : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J b₀).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hint : MeasureTheory.IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z))
    (hv' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hhol' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((σ.J b₀).almostComplexStructureAt (v' y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y).toLinearMap)
    (hint' : MeasureTheory.IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v')
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z'))
    (hW : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      W (equivRealProdCLM.symm y) = v y)
    (hW' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      W (invChart.symm (equivRealProdCLM.symm y)) = v' y) :
    ∃ w : OnePoint ℂ → M, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J b₀) w ∧
      (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
        w (equivRealProdCLM.symm y) = v y) ∧
      (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
        w (invChart.symm (equivRealProdCLM.symm y)) = v' y) := by
  obtain ⟨c, hc, hJc⟩ := σ.exists_pos_forall_mul_norm_mvfderiv_sq_le he
  exact σ.isNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset (σ.J b₀)
    (σ.tames_symplecticFormAt_J b₀) (fun x ↦ he.mdifferentiable (by norm_num) x) he_inj hc
    (hJc b₀) hZ hZ' hv hhol hint hv' hhol' hint' hW hW'

end SymplecticGeometry.Floer.JHSimplex

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Classical in
/-- **The limit of the sphere components of a sequence of trajectories, and their energies.** Let
`σ` be a family of Floer data over the `n`-simplex on a compact boundaryless manifold `M`, and
`e : M → F` an injective `C¹` map into a normed space. There is a threshold `δ > 0` with the
following property.

Let `x_k` be Floer trajectories of types `(σ, p_k, q_k)` with energies `Trajectory.energy` at most
`E₀`, let `v_k` be components of their domains that are not cylinders, and let `g_k` be
diffeomorphisms of the Riemann sphere that are pseudoholomorphic for its complex structure, such as
the Möbius maps `Diffeomorph.constSmul`. Let `b_k` be the point of the simplex at the point of
attachment of `v_k`, so that the sphere `w_k = x_k.sphereMap hv_k ∘ g_k` is pseudoholomorphic for
`σ.J b_k`. Write `D_s` for the Euclidean disc `|z| < s` in the real coordinates
`Complex.equivRealProdCLM`. Then there are a subsequence `ψ`, a limit `b₀` of the `b_k` along it, a
radius `r ∈ (1, 2)`, finite sets `Z ⊆ D_2` and `Z' ⊆ D_2` of bubbling points, none on the circles
`|z| = r` and `|z| = r⁻¹` respectively, maps `v₀`, `v₀'`, masses `m`, `m'`, and a smooth sphere
`w₀`, pseudoholomorphic for the complex structure of the Riemann sphere and `σ.J b₀`, such that,
along the subsequence,

* off `Z`, the readings of the `w_k` in the affine chart converge to `v₀` pointwise, locally
  uniformly after `e`, and with the derivatives of their expressions in every chart of `M`; `v₀`
  is `C¹` there and is the reading of `w₀`, and the energy densities of the readings converge
  locally uniformly to that of `v₀`; and likewise in the chart `invChart.symm` at `∞`, off `Z'`,
  with `v₀'`;
* every point `z` of `Z` in `D_r` carries a mass `m z ≥ δ`: for small `ε > 0`, the energies of the
  affine readings of the `w_k` over `ball z ε` converge to `m z` plus the energy of `v₀` over the
  punctured ball; and likewise every point of `Z'` in `D_{r⁻¹}`, with `m'` and `v₀'`;
* the energies `Trajectory.sphereEnergy` of the `v_k` converge to the energy of `w₀` plus the
  masses of the points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`. -/
theorem exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset (σ : JHSimplex ω n)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → DiscCappedOrbit ω (σ.vertexH 0)⦄
      ⦃q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))⦄ ⦃x : ∀ k, Trajectory σ (p k) (q k)⦄
      ⦃v : ∀ k, (x k).domain.V⦄ (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄ ⦃E₀ : ℝ⦄,
      (∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k)) →
      (∀ k, (x k).energy ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (b₀ : orderPolytope (Fin n)) (r : ℝ) (Z Z' : Finset (ℝ × ℝ))
        (v₀ v₀' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ) (w₀ : OnePoint ℂ → M),
        StrictMono ψ ∧
        Tendsto (fun k ↦ ((x (ψ k)).flowLine ((x (ψ k)).domain.attachedIndex (v (ψ k)))).curve
          (OnePoint.cylinderCoord ((x (ψ k)).domain.attachmentPoint (v (ψ k)))).1) atTop
          (𝓝 b₀) ∧
        1 < r ∧ r < 2 ∧
        ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) ∧ (∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹) ∧
        -- The limit sphere.
        ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀ ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b₀) w₀ ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          w₀ (equivRealProdCLM.symm y) = v₀ y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y) ∧
        -- The convergence off the bubbling points in the affine chart.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀ (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          Tendsto (fun k ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y)))
            atTop (𝓝 (v₀ y))) ∧
        TendstoLocallyUniformlyOn
          (fun k y ↦ e ((x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))))
          (e ∘ v₀) atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun k ↦ fderiv ℝ (extChartAt I α ∘
            fun y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))))
          (fderiv ℝ (extChartAt I α ∘ v₀)) atTop
          ((equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∩ v₀ ⁻¹' (extChartAt I α).source)) ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀) atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        -- The convergence off the bubbling points in the chart at `∞`.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          Tendsto (fun k ↦ (x (ψ k)).sphereMap (hv (ψ k))
            (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))) atTop (𝓝 (v₀' y))) ∧
        TendstoLocallyUniformlyOn
          (fun k y ↦ e ((x (ψ k)).sphereMap (hv (ψ k))
            (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))))
          (e ∘ v₀') atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun y ↦ (x (ψ k)).sphereMap (hv (ψ k))
            (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))))
          (fderiv ℝ (extChartAt I α ∘ v₀')) atTop
          ((equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∩ v₀' ⁻¹' (extChartAt I α).source)) ∧
        TendstoLocallyUniformlyOn
          (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k))
              (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))))
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀') atTop
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        -- The masses and the energy.
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → δ ≤ m z ∧
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))) y)
            atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y))) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → δ ≤ m' z ∧
          ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k))
                  (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))) y)
            atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y))) ∧
        Tendsto (fun k ↦ (x (ψ k)).sphereEnergy (hv (ψ k))) atTop
          (𝓝 (ω.energy (σ.J b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
                (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
              w₀ +
            ((∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
              ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z))) := by
  obtain ⟨δ, hδ, H⟩ := σ.exists_pos_forall_tendsto_onePoint_subseq_off_finset he he_inj
  refine ⟨δ, hδ, fun p q x v hv g E₀ hg hE ↦ ?_⟩
  -- The spheres `w k` are smooth and pseudoholomorphic, with the energies of the `v k`.
  have hwC (k : ℕ) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) fun z ↦ (x k).sphereMap (hv k) (g k z) :=
    ((x k).contMDiff_sphereMap (hv k)).comp (g k).contMDiff
  have hwhol (k : ℕ) := ((x k).isPseudoholomorphic_sphereMap (hv k)).comp (hg k)
  have ho :=
    SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
      (N := OnePoint ℂ) ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)
  have hwE (k : ℕ) := (x k).sphereEnergy_def (hv k) ▸
    ω.energy_comp_diffeomorph ho ho (g k) (by simp) (isPseudoholomorphic_iff.1 (hg k))
  obtain ⟨ψ, b₀, r, Z, Z', v₀, v₀', m, m', W, hψ, hb, hr1, hr2, hZ, hZ', hZr, hZr', hv₀, hpt, hunif,
      hderiv, hhol, hint, hdens, hv₀', hpt', hunif', hderiv', hhol', hint', hdens', hW, hW', hm,
      hm', -⟩ :=
    H hwC hwhol fun k ↦ (hwE k).trans_le (((x k).sphereEnergy_le_energy (hv k)).trans (hE k))
  obtain ⟨w₀, hw₀C, hw₀hol, hw₀, hw₀'⟩ :=
    σ.exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset b₀ he he_inj hZ hZ' hv₀ hhol
      hint hv₀' hhol' hint' hW hW'
  have hlim := SmoothTwoForm.tendsto_energy_onePoint_of_tendstoLocallyUniformlyOn
    (fun k ↦ hwC (ψ k)) (fun k ↦ hwhol (ψ k)) hw₀C hw₀hol ((inv_lt_one_of_one_lt₀ one_lt_two).trans
      hr1) hr2 hZr hZr' hdens hdens' hw₀ hw₀' (fun z hz hzr ↦ (hm z hz hzr).2)
    (fun z hz hzr ↦ (hm' z hz hzr).2)
  exact ⟨ψ, b₀, r, Z, Z', v₀, v₀', m, m', w₀, hψ, hb, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol,
    hw₀, hw₀', hv₀, hpt, hunif, hderiv, hdens, hv₀', hpt', hunif', hderiv', hdens', hm, hm',
    hlim.congr fun k ↦ hwE (ψ k)⟩

end SymplecticGeometry.Floer.Trajectory

end
