/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint

/-!
# Pseudoholomorphic spheres and holomorphic planes

This file passes between pseudoholomorphic spheres and solutions of the unperturbed Floer equation
on the plane, in both directions.

## From a plane to a sphere


Let `v : ℝ × ℝ → M` be a `C¹` map of the plane, holomorphic for a smooth almost complex structure
`J₀` on `M`, that is, a solution of the Floer equation with zero perturbation and the structure
`J₀`. Read `v` in the chart at infinity of the Riemann sphere, as `y ↦ v(y⁻¹)`, and fill the point
`0` with a point `q`. If this filled map is smooth and `J₀`-holomorphic at `0`, then the map
`V : OnePoint ℂ → M` equal to `v` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and to `q` at `∞`, is smooth and pseudoholomorphic for the complex
structure of the Riemann sphere and `J₀`
(`TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`).

Both properties are tested in the two charts of the Riemann sphere
(`TauCeti.contMDiff_onePoint_iff`,
`TauCeti.isPseudoholomorphic_onePoint_iff`). On the plane, a `C¹` `J₀`-holomorphic map is smooth
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`); at `∞` the
hypotheses give what is needed. A map of the plane is `J₀`-holomorphic at a point exactly when it is
differentiable there and its derivative, the perturbed derivative with zero data, is complex linear
(`TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`).

The proof of the extension follows the end of the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere`), which builds the same sphere once the
singularity at infinity is removed, and the end of the proof of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`, for the
plane chart. Here the behaviour at infinity is a hypothesis, so no removal of singularities, and
neither tameness nor compactness of `M`, is needed.

## From a sphere to two planes

Conversely, let `w : OnePoint ℂ → M` be smooth and pseudoholomorphic for the complex structure of
the Riemann sphere and `J₀`, and read it in the real coordinates `Complex.equivRealProdCLM` of
each of the two charts: the affine chart `ℂ → OnePoint ℂ` and the chart `invChart.symm` at `∞`.
Each reading is smooth and solves the Floer equation with zero perturbation and the structure `J₀`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq` and
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_invChart_symm_eq`). If
`ω` tames `J₀`, its Floer energy density with zero data is integrable, and its integral over any
set is at most the energy `TauCeti.SmoothTwoForm.energy` of `w`
(`TauCeti.SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq` and
`SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_invChart_symm_eq`).
In the affine chart the density is the area density of `w`, which is nonnegative and has integral
the energy of `w` (`TauCeti.SmoothTwoForm.energy_eq_integral_eval₂_of_forall_eq`). On the plane,
the chart at `∞` is the Möbius transformation `z ↦ 1 / z` (`OnePoint.invChart_symm_eq_smul`), so
the reading of `w` there is the reading in the affine chart of `w` after that transformation,
which has the same energy (`TauCeti.SmoothTwoForm.energy_comp_smul`).

The two readings are related by the inversion `ζ ↦ ζ⁻¹` of the plane, in real coordinates. The
energy density with zero data is the area density, which changes by the Jacobian of a change of
coordinates (`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image`), and the inversion is
holomorphic, so preserves orientation. Hence the integral of the density of the reading at `∞`
over a set is that of the affine reading over the image of the set, off `0`, under the inversion
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv`).
So parts of the two readings that do not overlap on the sphere, such as the Euclidean discs
`|z| < r` in the affine chart and `|z| < r⁻¹` in the chart at `∞`, together carry at most the
energy of `w` (`SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy`
and
`SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv_le_energy`).
The proof of the change of variables follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`), which compares the area of a map near
`∞` with that of its reading in the chart at `∞`.

## Main results

* `TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`:
  pseudoholomorphicity of a map of the plane at a point, in terms of the perturbed derivative.
* `TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`: a
  holomorphic plane that is smooth and holomorphic in the chart at infinity extends to a smooth
  pseudoholomorphic sphere.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq`,
  `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_invChart_symm_eq`: a
  pseudoholomorphic sphere, read in either chart, solves the unperturbed Floer equation.
* `TauCeti.SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq`,
  `SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_invChart_symm_eq`:
  the energy of either reading over any set is at most the energy of the sphere.
* `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv`:
  change of variables between the two readings.
* `SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy`,
  `SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv_le_energy`:
  the energies of non-overlapping parts of the two readings add up to at most that of the sphere.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 2.2 (the energy of a pseudoholomorphic
  sphere).
-/

public section

open Complex Function OnePoint
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- A map `u` of the plane is `J₀`-holomorphic at `z` exactly when it is differentiable at `z` and
its perturbed derivative with zero data, which is its derivative, is complex linear for the
standard complex structure of the plane and `J₀`. The two-form `ω` occurs only in
`SmoothTwoForm.perturbedMFDeriv`, so it is explicit. -/
theorem isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero
    (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M} {z : ℝ × ℝ} :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ u z ↔
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap := by
  rw [perturbedMFDeriv_zero, ← SmoothAlmostComplexStructure.product_almostComplexStructureAt]
  exact ⟨fun hu ↦ ⟨hu.mdifferentiableAt, hu.mfderiv_isComplexLinear⟩, fun ⟨hd, hlin⟩ ↦
    isPseudoholomorphicAt_iff_isComplexLinearMap.2 ⟨_, hd.hasMFDerivAt, hlin⟩⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **A holomorphic plane that is holomorphic at infinity is a pseudoholomorphic sphere.** Let
`v : ℝ × ℝ → M` be a `C¹` map, holomorphic for `J₀`, and let `q ∈ M`. Suppose that the map
`y ↦ v(y⁻¹)` of the chart at infinity, filled with `q` at `0`, is smooth and `J₀`-holomorphic at
`0`. Then the map `V` of the Riemann sphere `OnePoint ℂ` into `M` which is `v` on the plane, read in
the real coordinates `Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and pseudoholomorphic
for the complex structure of the Riemann sphere and `J₀`. -/
theorem exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv {v : ℝ × ℝ → M} {q : M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hhol : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) 0)
    (hgh : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q 0))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) 0).toLinearMap) :
    ∃ V : OnePoint ℂ → M, (∀ z : ℂ, V z = v (equivRealProdCLM z)) ∧ V ∞ = q ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V := by
  -- On the plane, the `C¹` `J₀`-holomorphic map `v` is smooth.
  have hvs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v := contMDiffOn_univ.1 <|
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ isOpen_univ
      hv.contMDiffOn fun y _ ↦ hhol y
  set g : ℝ × ℝ → M := update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q
  -- In the inverted chart of the Riemann sphere, the extension of `v` by `q` at `∞` is the filled
  -- map `g` read in complex coordinates.
  have hgc : (fun x : OnePoint ℂ ↦ x.elim q fun z ↦ v (equivRealProdCLM z)) ∘ invChart.symm =
      g ∘ equivRealProdCLM := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [comp_apply, invChart_symm_zero, elim_infty, map_zero, g, update_self]
    · have hz' : equivRealProdCLM z ≠ 0 := (map_ne_zero_iff _ equivRealProdCLM.injective).2 hz
      simp only [comp_apply, invChart_symm_of_ne_zero hz, elim_some, g, update_of_ne hz',
        Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hg₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) g (equivRealProdCLM 0) := by
    rwa [map_zero]
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    rw [map_zero]
    exact ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.2
      ⟨hg.mdifferentiableAt (by simp), hgh⟩
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  exact ⟨fun x ↦ x.elim q fun z ↦ v (equivRealProdCLM z), fun _ ↦ rfl, rfl,
    contMDiff_onePoint_iff.2 ⟨hvs.comp hRs, hgc ▸ hg₀.comp 0 (hRs 0)⟩,
    isPseudoholomorphic_onePoint_iff.2
      ⟨isPseudoholomorphic_iff.2 fun z ↦
        (ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.2
          ⟨(hvs _).mdifferentiableAt (by simp), hhol _⟩).comp (hRe z),
        hgc ▸ hgh₀.comp (hRe 0)⟩⟩

/-! ### A pseudoholomorphic sphere read in the two charts of the Riemann sphere -/

section Charts

open MeasureTheory

variable {w : OnePoint ℂ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A pseudoholomorphic sphere `w` which on the plane is a map `v : ℝ × ℝ → M`, read in the real
coordinates `Complex.equivRealProdCLM`, gives a solution `v` of the Floer equation with zero
perturbation and the structure `J₀`: at every point the perturbed derivative of `v` with zero data
is complex linear. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq (ω : SmoothTwoForm I M)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z)) (y : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap := by
  obtain rfl : v = (fun z : ℂ ↦ w z) ∘ equivRealProdCLM.symm :=
    funext fun y ↦ by rw [comp_apply, hwv, ContinuousLinearEquiv.apply_symm_apply]
  have h := (isPseudoholomorphic_onePoint_iff.1 hhol).1.comp
    isPseudoholomorphic_equivRealProdCLM_symm
  rw [← SmoothAlmostComplexStructure.product_eq_constSmooth] at h
  exact (ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.1
    (isPseudoholomorphic_iff.1 h y)).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A pseudoholomorphic sphere `w` which in the chart at `∞` is a map `v : ℝ × ℝ → M`, read in the
real coordinates `Complex.equivRealProdCLM`, gives a solution `v` of the Floer equation with zero
perturbation and the structure `J₀`: at every point the perturbed derivative of `v` with zero data
is complex linear. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_of_forall_invChart_symm_eq
    (ω : SmoothTwoForm I M)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w (invChart.symm z) = v (equivRealProdCLM z))
    (y : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap := by
  -- On the plane, the chart at `∞` is the Möbius transformation `z ↦ 1 / z`.
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℂ, ∀ z : ℂ, invChart.symm z = g • (z : OnePoint ℂ) :=
    ⟨_, invChart_symm_eq_smul⟩
  exact isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω
    (hhol.comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
    (fun z ↦ by rw [comp_apply, ← hg, hwv]) y

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Floer energy density with zero data of the plane `v` that a smooth sphere `w` restricts
to, read in the real coordinates `Complex.equivRealProdCLM`, is integrable over `ℝ × ℝ`. -/
theorem integrable_floerEnergyDensity_zero_of_forall_eq (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z)) :
    Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) :=
  (integrable_eval₂_mfderiv_of_forall_eq (form := ω) hw hwv).congr
    (Filter.Eventually.of_forall fun y ↦ (floerEnergyDensity_zero ω v y).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Floer energy density with zero data of the map `v` that a smooth sphere `w` is in the chart
at `∞`, read in the real coordinates `Complex.equivRealProdCLM`, is integrable over `ℝ × ℝ`. -/
theorem integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w) {v : ℝ × ℝ → M}
    (hwv : ∀ z : ℂ, w (invChart.symm z) = v (equivRealProdCLM z)) :
    Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) := by
  -- On the plane, the chart at `∞` is the Möbius transformation `z ↦ 1 / z`.
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℂ, ∀ z : ℂ, invChart.symm z = g • (z : OnePoint ℂ) :=
    ⟨_, invChart_symm_eq_smul⟩
  exact integrable_floerEnergyDensity_zero_of_forall_eq (w := fun x ↦ w (g • x))
    (hw.comp (contMDiff_const_smul g)) fun z ↦ by rw [← hg, hwv]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a pseudoholomorphic sphere bounds that of its plane chart.** Let `ω` tame
`J₀`, and let `w` be a smooth pseudoholomorphic sphere which on the plane is a map
`v : ℝ × ℝ → M`, read in the real coordinates `Complex.equivRealProdCLM`. Then over every set `S`,
the integral of the Floer energy density of `v` with zero data is at most the energy of `w`. -/
theorem Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq (htame : ω.Tames J₀)
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z)) (S : Set (ℝ × ℝ)) :
    ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) w := by
  rw [energy_eq_integral_eval₂_of_forall_eq hw hhol hwv]
  refine (setIntegral_le_integral (integrable_floerEnergyDensity_zero_of_forall_eq hw hwv)
    (Filter.Eventually.of_forall fun y ↦ floerEnergyDensity_nonneg htame.isNondegenerate
      (htame.isNondegenerate.tames_iff.mp htame _)
      (isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω hhol hwv y))).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ floerEnergyDensity_zero ω v y))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a pseudoholomorphic sphere bounds that of its chart at `∞`.** Let `ω` tame
`J₀`, and let `w` be a smooth pseudoholomorphic sphere which in the chart at `∞` is a map
`v : ℝ × ℝ → M`, read in the real coordinates `Complex.equivRealProdCLM`. Then over every set `S`,
the integral of the Floer energy density of `v` with zero data is at most the energy of `w`. -/
theorem Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_invChart_symm_eq
    (htame : ω.Tames J₀) (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w (invChart.symm z) = v (equivRealProdCLM z))
    (S : Set (ℝ × ℝ)) :
    ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) w := by
  -- On the plane, the chart at `∞` is the Möbius transformation `z ↦ 1 / z`.
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℂ, ∀ z : ℂ, invChart.symm z = g • (z : OnePoint ℂ) :=
    ⟨_, invChart_symm_eq_smul⟩
  rw [← energy_comp_smul g]
  exact htame.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq
    (hw.comp (contMDiff_const_smul g))
    (hhol.comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
    (fun z ↦ by rw [comp_apply, ← hg, hwv]) S

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Change of variables between the two chart readings of a sphere.** Let `w` be a smooth map
of the Riemann sphere which on the plane is a map `v : ℝ × ℝ → M`, and in the chart at `∞` a map
`v' : ℝ × ℝ → M`, both read in the real coordinates `Complex.equivRealProdCLM`. Then over every
measurable set `S`, the integral of the Floer energy density of `v'` with zero data equals the
integral of that of `v` over the image of `S \ {0}` under the inversion `ζ ↦ ζ⁻¹`, read in real
coordinates. The energy density with zero data is the area density, a two-form on the domain, and
the inversion is holomorphic, so preserves orientation. -/
theorem setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w) {v v' : ℝ × ℝ → M}
    (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z))
    (hwv' : ∀ z : ℂ, w (invChart.symm z) = v' (equivRealProdCLM z))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y =
      ∫ z in Complex.realChart (fun ζ ↦ ζ⁻¹) '' (S \ {0}),
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z := by
  set ι : ℝ × ℝ → ℝ × ℝ := Complex.realChart fun ζ ↦ ζ⁻¹
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v := by
    obtain rfl : v = (fun z : ℂ ↦ w z) ∘ equivRealProdCLM.symm :=
      funext fun y ↦ by rw [comp_apply, hwv, ContinuousLinearEquiv.apply_symm_apply]
    exact (contMDiff_onePoint_iff.1 hw).1.comp equivRealProdCLM.symm.contDiff.contMDiff
  have hder (y : ℝ × ℝ) (hy : y ≠ 0) : HasDerivAt (fun ζ : ℂ ↦ ζ⁻¹)
      (-((equivRealProdCLM.symm y) ^ 2)⁻¹) (equivRealProdCLM.symm y) :=
    hasDerivAt_inv (by simpa using hy)
  -- Off `0`, the reading `v'` in the chart at `∞` is `v ∘ ι`, so they have the same density.
  have hv'v (y : ℝ × ℝ) (hy : y ≠ 0) : v' y = v (ι y) := by
    have hy' : equivRealProdCLM.symm y ≠ 0 := by simpa using hy
    calc v' y = w (invChart.symm (equivRealProdCLM.symm y)) := by
          rw [hwv', ContinuousLinearEquiv.apply_symm_apply]
      _ = v (ι y) := by simp only [invChart_symm_of_ne_zero hy', hwv, ι, Complex.realChart_apply]
  have hdens (y : ℝ × ℝ) (hy : y ≠ 0) :
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (v ∘ ι) y :=
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ <| by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy' using hv'v y' hy'
  -- The puncture `0` is a null set; change variables along `ι` on the rest.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hS₀ : MeasurableSet (S \ {0}) := hS.diff (measurableSet_singleton 0)
  rw [← setIntegral_congr_set (sdiff_null_ae_eq_self (s := S) (measure_singleton 0)),
    ω.integral_floerEnergyDensity_image hS₀ (Complex.realChart_injective inv_injective).injOn
      (fun y hy ↦ (Complex.hasFDerivAt_realChart (hder y hy.2)).differentiableAt)
      (fun y hy ↦ Complex.det_fderiv_realChart_nonneg (hder y hy.2))
      (fun y _ ↦ (hv _).mdifferentiableAt (by simp)) (fun _ _ ↦ mdifferentiableAt_const)
      (fun _ _ ↦ mdifferentiableAt_const)]
  simp only [Floer.perturbationPullback_zero]
  exact setIntegral_congr_fun hS₀ fun y hy ↦ hdens y hy.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a pseudoholomorphic sphere bounds that of non-overlapping parts of its two
chart readings.** Let `ω` tame `J₀`, and let `w` be a smooth pseudoholomorphic sphere which on the
plane is a map `v : ℝ × ℝ → M`, and in the chart at `∞` a map `v' : ℝ × ℝ → M`, both read in the
real coordinates `Complex.equivRealProdCLM`. Let `A` be a set and `B` a measurable set such that `A`
contains no image of a point of `B \ {0}` under the inversion `ζ ↦ ζ⁻¹`, read in real
coordinates: on the sphere, `A` in the affine chart and `B` in the chart at `∞` do not overlap.
Then the integral of the Floer energy density of `v` with zero data over `A`, plus that of `v'`
over `B`, is at most the energy of `w`. -/
theorem Tames.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy (htame : ω.Tames J₀)
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v v' : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z))
    (hwv' : ∀ z : ℂ, w (invChart.symm z) = v' (equivRealProdCLM z)) {A B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B)
    (hAB : Disjoint A (Complex.realChart (fun ζ ↦ ζ⁻¹) '' (B \ {0}))) :
    (∫ y in A, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
        ∫ y in B, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y ≤
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) w := by
  have hint := integrable_floerEnergyDensity_zero_of_forall_eq (ω := ω) hw hwv
  -- The inversion is a measurable involution, so it maps measurable sets to measurable sets.
  have hι : Measurable (Complex.realChart fun ζ : ℂ ↦ ζ⁻¹) := by
    rw [show Complex.realChart (fun ζ : ℂ ↦ ζ⁻¹) =
        fun y ↦ equivRealProdCLM (equivRealProdCLM.symm y)⁻¹ from
      funext (Complex.realChart_apply _)]
    fun_prop
  have hB' : MeasurableSet (Complex.realChart (fun ζ ↦ ζ⁻¹) '' (B \ {0})) := by
    rw [Complex.realChart_inv_involutive.image_eq_preimage_symm]
    exact hι (hB.diff (measurableSet_singleton 0))
  rw [setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv hw hwv hwv' hB,
    ← setIntegral_union hAB hB' hint.integrableOn hint.integrableOn]
  exact htame.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq hw hhol hwv _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a pseudoholomorphic sphere bounds that of two complementary discs.** Let `ω`
tame `J₀`, and let `w` be a smooth pseudoholomorphic sphere which on the plane is a map
`v : ℝ × ℝ → M`, and in the chart at `∞` a map `v' : ℝ × ℝ → M`, both read in the real
coordinates `Complex.equivRealProdCLM`. Then for every `r`, the integral of the Floer energy
density of `v` with zero data over the Euclidean disc `|z| < r`, plus that of `v'` over the
Euclidean disc `|z| < r⁻¹`, is at most the energy of `w`: for `r > 0`, the two discs are the two
sides of the circle `|z| = r` on the sphere. -/
theorem Tames.setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv_le_energy
    (htame : ω.Tames J₀) (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v v' : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z))
    (hwv' : ∀ z : ℂ, w (invChart.symm z) = v' (equivRealProdCLM z)) (r : ℝ) :
    (∫ y in equivRealProdCLM.symm ⁻¹' Metric.ball 0 r,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
      ∫ y in equivRealProdCLM.symm ⁻¹' Metric.ball 0 r⁻¹,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y ≤
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) w := by
  refine htame.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy hw hhol hwv hwv'
    (Metric.isOpen_ball.preimage equivRealProdCLM.symm.continuous).measurableSet ?_
  -- The inversion sends the punctured disc `|y| < r⁻¹` into the exterior `|z| > r`.
  refine Set.disjoint_left.2 fun z hz ⟨y, ⟨hy, hy₀⟩, hyz⟩ ↦ ?_
  rw [Set.mem_preimage, mem_ball_zero_iff] at hz hy
  have hpos : 0 < ‖equivRealProdCLM.symm y‖ := norm_pos_iff.2 (by simpa using hy₀)
  have hr : 0 < r := inv_pos.1 (hpos.trans hy)
  rw [← hyz, Complex.norm_equivRealProdCLM_symm_realChart_inv] at hz
  exact lt_asymm hz ((lt_inv_comm₀ hpos hr).1 hy)

end Charts

end TauCeti.SmoothTwoForm

end
