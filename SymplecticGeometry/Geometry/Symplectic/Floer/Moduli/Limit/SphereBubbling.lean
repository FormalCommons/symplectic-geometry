/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.UniformBounds
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete

/-!
# The sphere limit extends over the bubbling points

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

The statement holds for any smooth almost complex structure `J₀` tamed by a nondegenerate form
`ω` on a compact manifold, with a uniform tameness constant with respect to an injective
differentiable map `e : M → F`
(`exists_contMDiff_isPseudoholomorphic_onePoint_eq_off_finset`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`); for a family of Floer data over the simplex the
constant comes from the compactness of `M`
(`Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le`).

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

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 4.6 (bubbling off finitely many points).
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

end
