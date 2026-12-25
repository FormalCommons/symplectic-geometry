/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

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
(`TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`),
so such a map, read in complex coordinates, is smooth and pseudoholomorphic at the point
(`TauCeti.SmoothTwoForm.contMDiffAt_and_isPseudoholomorphicAt_comp_equivRealProdCLM`).

The same test glues two discs into a sphere. Let `r > 1` and let `q q' : ℝ × ℝ → M` be smooth
and `J₀`-holomorphic on the disc `|z| < r`, with `q z = q' z⁻¹` wherever both sides are read in
the disc. The map of the Riemann sphere that is `q` on the disc of the affine chart and `q'`
elsewhere, read through the inversion, is a smooth pseudoholomorphic sphere
(`TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_eq_inv`).

The proofs of the extension and of the gluing follow the end of the proof of Tau Ceti's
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
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul`). If
`ω` tames `J₀`, its Floer energy density with zero data is nonnegative and integrable, and its
integral over any set is at most the energy `TauCeti.SmoothTwoForm.energy` of `w`
(`TauCeti.SmoothTwoForm.Tames.floerEnergyDensity_nonneg_of_forall_eq`,
`TauCeti.SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq` and
their forms `…_of_exists_forall_eq_smul`).
In the affine chart the density is the area density of `w`, which has integral the energy of `w`
(`TauCeti.SmoothTwoForm.energy_eq_integral_eval₂_of_forall_eq`). On the plane,
the chart at `∞` is the Möbius transformation `z ↦ 1 / z` (`OnePoint.invChart_symm_eq_smul`), so
the reading of `w` there is the reading in the affine chart of `w` after that transformation,
which has the same energy (`TauCeti.SmoothTwoForm.energy_comp_smul`). The same argument serves for
the reading in any map `c : ℂ → OnePoint ℂ` that is the restriction to the plane of a Möbius
transformation `g • ·`, so the facts for the chart at `∞` are those for such a `c` (the lemmas
`…_of_exists_forall_eq_smul`), applied with `OnePoint.invChart_symm_eq_smul`.
Two maps of the plane that agree on an open set have there the same density
(`TauCeti.SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn`, in
`SymplecticGeometry.Geometry.Symplectic.Floer.Equation`).

The two readings are related by the inversion `ζ ↦ ζ⁻¹` of the plane, in real coordinates. The
energy density with zero data is the area density, which changes by the Jacobian of a change of
coordinates (`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image`), and the inversion is
holomorphic, so preserves orientation. Hence the integral of the density of the reading at `∞`
over a set is that of the affine reading over the image of the set, off `0`, under the inversion
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv`).
So parts of the two readings that do not overlap on the sphere, such as the Euclidean discs
`|z| < r` in the affine chart and `|z| < r⁻¹` in the chart at `∞`, together carry at most the
energy of `w` (`SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy`),
and the discs `|z| < r` and `|z| < r⁻¹`, which miss only the null circle `|z| = r`, carry all of it
(`energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv`).
The proof of the change of variables follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_le_of_eq_comp_inv`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`), which compares the area of a map near
`∞` with that of its reading in the chart at `∞`.

Composing a Möbius transformation `A` with a dilation `D : z ↦ λ z`, which fixes `∞`, changes the
reading in the chart at `∞` by the scaling `y ↦ λ⁻¹ y` of the plane. The density of the rescaled
reading is the scaled density (`TauCeti.SmoothTwoForm.floerEnergyDensity_rescale`), so by the
change of variables `LinearMap.integral_image_affine`
(`SmoothTwoForm.setIntegral_abs_floerEnergyDensity_rescale`, the sibling for the absolute value of
Tau Ceti's `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale`, and proved as it is)
the integral of its absolute value over a bounded set `S` is that of the absolute value of a
fixed integrable density over the image of `S`, which lies in a small ball about `0` for large
`λ`. So that integral can be made as small as
wanted, keeping the value at `∞`
(`SmoothTwoForm.exists_smul_infty_eq_and_setIntegral_abs_floerEnergyDensity_zero_invChart_lt`).

## Main results

* `TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`:
  pseudoholomorphicity of a map of the plane at a point, in terms of the perturbed derivative.
* `TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`: a
  holomorphic plane that is smooth and holomorphic in the chart at infinity extends to a smooth
  pseudoholomorphic sphere.
* `TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_eq_inv`: two
  holomorphic discs that agree on their overlap glue to a smooth pseudoholomorphic sphere.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq`,
  `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul`: a
  pseudoholomorphic sphere, read in the affine chart or after a Möbius transformation,
  solves the unperturbed Floer equation.
* `TauCeti.SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq`,
  `SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_exists_forall_eq_smul`:
  the energy of either reading over any set is at most the energy of the sphere.
* `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv`:
  change of variables between the two readings.
* `SmoothTwoForm.Tames.setIntegral_floerEnergyDensity_zero_add_setIntegral_le_energy`:
  the energies of non-overlapping parts of the two readings add up to at most that of the sphere.
* `SmoothTwoForm.energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv`: the
  energy of the sphere is that of the two complementary discs.
* `SmoothTwoForm.setIntegral_abs_floerEnergyDensity_rescale`: the integral of the absolute value
  of the energy density is invariant under the rescaling `w ↦ c + ε w`.
* `SmoothTwoForm.exists_smul_infty_eq_and_setIntegral_abs_floerEnergyDensity_zero_invChart_lt`: a
  Möbius reparametrization, with its value at `∞` kept, can be chosen so that the absolute value
  of the energy density of a smooth sphere has as small an integral as wanted over a given bounded
  part of its chart at `∞`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 2.2 (the energy of a pseudoholomorphic
  sphere).
-/

public section

open Complex Function OnePoint
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation)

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

/-- A map `q` of the plane that is smooth at `equivRealProdCLM z`, with complex linear derivative
there for the standard complex structure of the plane and `J₀`, is, read in complex coordinates as
`q ∘ equivRealProdCLM`, smooth and pseudoholomorphic at `z` for the complex structure of `ℂ` and
`J₀`. -/
theorem contMDiffAt_and_isPseudoholomorphicAt_comp_equivRealProdCLM (ω : SmoothTwoForm I M)
    {q : ℝ × ℝ → M} {z : ℂ} (hq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) q (equivRealProdCLM z))
    (hhol : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (q (equivRealProdCLM z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) q (equivRealProdCLM z)).toLinearMap) :
    ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (q ∘ equivRealProdCLM) z ∧
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀
        (q ∘ equivRealProdCLM) z :=
  ⟨hq.comp z (equivRealProdCLM.contDiff.contMDiff z),
    (ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.2
      ⟨hq.mdifferentiableAt (by simp), hhol⟩).comp
      (isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM z)⟩

/-- **Two holomorphic discs that agree on their overlap glue to a pseudoholomorphic sphere.** Let
`r > 1` and let `q q' : ℝ × ℝ → M` be smooth and `J₀`-holomorphic on the Euclidean disc `|z| < r`
in the real coordinates `Complex.equivRealProdCLM`. Suppose that `q z = q' z⁻¹` whenever `z ≠ 0`
and both `z` and `z⁻¹` lie in the disc. Then there is a smooth sphere `w : OnePoint ℂ → M`,
pseudoholomorphic for the complex structure of the Riemann sphere and `J₀`, which on the disc is
`q` in the affine chart and `q'` in the chart `invChart.symm` at `∞`. -/
theorem exists_contMDiff_isPseudoholomorphic_onePoint_of_eq_inv {r : ℝ} (hr : 1 < r)
    {q q' : ℝ × ℝ → M}
    (hq : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) q
      (equivRealProdCLM.symm ⁻¹' Metric.ball (0 : ℂ) r))
    (hqhol : ∀ y ∈ equivRealProdCLM.symm ⁻¹' Metric.ball (0 : ℂ) r,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (q y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) q y).toLinearMap)
    (hq' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) q'
      (equivRealProdCLM.symm ⁻¹' Metric.ball (0 : ℂ) r))
    (hqhol' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' Metric.ball (0 : ℂ) r,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (q' y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) q' y).toLinearMap)
    (hcompat : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z⁻¹‖ < r →
      q (equivRealProdCLM z) = q' (equivRealProdCLM z⁻¹)) :
    ∃ w : OnePoint ℂ → M, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ w ∧
      (∀ z : ℂ, ‖z‖ < r → w z = q (equivRealProdCLM z)) ∧
      (∀ z : ℂ, ‖z‖ < r → w (invChart.symm z) = q' (equivRealProdCLM z)) := by
  set R : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hr0 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; linarith
  set w : OnePoint ℂ → M := fun x ↦ x.elim (q' 0) fun z ↦ if ‖z‖ < r then q (R z) else q' (R z⁻¹)
  have hw (z : ℂ) (hz : ‖z‖ < r) : w z = q (R z) := by simp [w, hz]
  have hw' (ζ : ℂ) (hζ : ‖ζ‖ < r) : w (invChart.symm ζ) = q' (R ζ) := by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [w, invChart_symm_zero]
    · rw [invChart_symm_of_ne_zero hζ0]
      by_cases h : ‖ζ⁻¹‖ < r
      · rw [hw _ h, hcompat _ (inv_ne_zero hζ0) h (by rwa [inv_inv]), inv_inv]
      · simp only [w, elim_some, h, ↓reduceIte, inv_inv]
  -- Near a point of the disc, a map of the plane that reads `q` or `q'` there is smooth and
  -- holomorphic.
  have hloc {g : ℂ → M} {p : ℝ × ℝ → M}
      (hpC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) p (R.symm ⁻¹' Metric.ball (0 : ℂ) r))
      (hphol : ∀ y ∈ R.symm ⁻¹' Metric.ball (0 : ℂ) r, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (p y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) p y).toLinearMap)
      (hgp : ∀ z, ‖z‖ < r → g z = p (R z)) (z : ℂ) (hz : ‖z‖ < r) :
      ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) g z ∧
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀ g z := by
    have hev : g =ᶠ[nhds z] p ∘ R :=
      ((isOpen_lt continuous_norm continuous_const).eventually_mem hz).mono fun x hx ↦ hgp x hx
    have hRz : R z ∈ R.symm ⁻¹' Metric.ball (0 : ℂ) r := by
      rwa [Set.mem_preimage, R.symm_apply_apply, mem_ball_zero_iff]
    have h := ω.contMDiffAt_and_isPseudoholomorphicAt_comp_equivRealProdCLM
      (hpC.contMDiffAt ((Metric.isOpen_ball.preimage R.symm.continuous).mem_nhds hRz))
      (hphol _ hRz)
    exact ⟨h.1.congr_of_eventuallyEq hev, h.2.congr_of_eventuallyEq hev⟩
  have hA := hloc hq hqhol hw
  have hB := hloc hq' hqhol' hw'
  -- Off the disc of the affine chart, a point of the plane is read in the chart at `∞`.
  have hplane (z : ℂ) : ContMDiffAt 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun z : ℂ ↦ w z) z ∧
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀
        (fun z : ℂ ↦ w z) z := by
    by_cases hz : ‖z‖ < r
    · exact hA z hz
    have hz0 : z ≠ 0 := by rintro rfl; exact hz hr0
    have hzi : ‖z⁻¹‖ < r := by
      rw [norm_inv]
      exact (inv_anti₀ (by linarith) (not_lt.1 hz)).trans_lt ((inv_lt_one_of_one_lt₀ hr).trans hr)
    have hev : (fun z : ℂ ↦ w z) =ᶠ[nhds z] (w ∘ invChart.symm) ∘ (·⁻¹) :=
      (eventually_ne_nhds hz0).mono fun p hp ↦ by
        simp [invChart_symm_of_ne_zero (inv_ne_zero hp)]
    have hinvh : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) (·⁻¹ : ℂ → ℂ) z :=
      isPseudoholomorphicAt_ofComplexManifold_iff.2 (differentiableAt_inv hz0).mdifferentiableAt
    exact ⟨((hB _ hzi).1.comp z (contDiffAt_inv ℝ hz0).contMDiffAt).congr_of_eventuallyEq hev,
      ((hB _ hzi).2.comp hinvh).congr_of_eventuallyEq hev⟩
  exact ⟨w, contMDiff_onePoint_iff.2 ⟨fun z ↦ (hplane z).1, (hB 0 hr0).1⟩,
    isPseudoholomorphic_onePoint_iff.2
      ⟨isPseudoholomorphic_iff.2 fun z ↦ (hplane z).2, (hB 0 hr0).2⟩, hw, hw'⟩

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
  have h₀ := ω.contMDiffAt_and_isPseudoholomorphicAt_comp_equivRealProdCLM (q := g) (z := 0)
    (by rwa [map_zero]) (by rwa [map_zero])
  have hz (z : ℂ) :=
    ω.contMDiffAt_and_isPseudoholomorphicAt_comp_equivRealProdCLM (z := z) (hvs _) (hhol _)
  exact ⟨fun x ↦ x.elim q fun z ↦ v (equivRealProdCLM z), fun _ ↦ rfl, rfl,
    contMDiff_onePoint_iff.2 ⟨fun z ↦ (hz z).1, hgc ▸ h₀.1⟩,
    isPseudoholomorphic_onePoint_iff.2
      ⟨isPseudoholomorphic_iff.2 fun z ↦ (hz z).2, hgc ▸ h₀.2⟩⟩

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
/-- A pseudoholomorphic sphere `w`, read in a map `c : ℂ → OnePoint ℂ` that is the restriction to
the plane of a Möbius transformation `g • ·` and in the real coordinates
`Complex.equivRealProdCLM`, gives a solution of the Floer equation with zero perturbation and the
structure `J₀`: at every point the perturbed derivative of the reading with zero data is complex
linear. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul (ω : SmoothTwoForm I M)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    (y : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (w (c (equivRealProdCLM.symm y))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (c (equivRealProdCLM.symm y))) y).toLinearMap := by
  obtain ⟨g, hg⟩ := hc
  exact isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω
    (hhol.comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
    (fun z ↦ by simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply, hg]) y

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Floer energy density with zero data of the plane `v` that a smooth sphere `w` restricts
to, read in the real coordinates `Complex.equivRealProdCLM`, is integrable over `ℝ × ℝ`. -/
theorem integrable_floerEnergyDensity_zero_of_forall_eq (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z)) :
    Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) :=
  (integrable_eval₂_mfderiv_of_forall_eq (form := ω) hw hwv).congr
    (Filter.Eventually.of_forall fun y ↦ (floerEnergyDensity_zero ω v y).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Floer energy density with zero data of the reading of a smooth sphere `w` in a map
`c : ℂ → OnePoint ℂ` that is the restriction to the plane of a Möbius transformation `g • ·`, in
the real coordinates `Complex.equivRealProdCLM`, is integrable over `ℝ × ℝ`. -/
theorem integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w) {c : ℂ → OnePoint ℂ}
    (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) :
    Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w (c (equivRealProdCLM.symm y)))) := by
  obtain ⟨g, hg⟩ := hc
  exact integrable_floerEnergyDensity_zero_of_forall_eq (w := fun x ↦ w (g • x))
    (hw.comp (contMDiff_const_smul g))
    fun z ↦ by simp only [ContinuousLinearEquiv.symm_apply_apply, hg]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If `ω` tames `J₀`, the Floer energy density with zero data of the plane `v` that a
pseudoholomorphic sphere `w` restricts to, read in the real coordinates `Complex.equivRealProdCLM`,
is nonnegative. -/
theorem Tames.floerEnergyDensity_nonneg_of_forall_eq (htame : ω.Tames J₀)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z)) (y : ℝ × ℝ) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y :=
  floerEnergyDensity_nonneg htame.isNondegenerate (htame.isNondegenerate.tames_iff.mp htame _)
    (isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω hhol hwv y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If `ω` tames `J₀`, the Floer energy density with zero data of the reading of a
pseudoholomorphic sphere `w` in a map `c : ℂ → OnePoint ℂ` that is the restriction to the plane of
a Möbius transformation `g • ·`, in the real coordinates `Complex.equivRealProdCLM`, is
nonnegative. -/
theorem Tames.floerEnergyDensity_nonneg_of_exists_forall_eq_smul (htame : ω.Tames J₀)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    (y : ℝ × ℝ) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w (c (equivRealProdCLM.symm y))) y := by
  obtain ⟨g, hg⟩ := hc
  exact htame.floerEnergyDensity_nonneg_of_forall_eq
    (hhol.comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
    (fun z ↦ by simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply, hg]) y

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
        (complexCurveOrientation ℂ (OnePoint ℂ)) w := by
  rw [energy_eq_integral_eval₂_of_forall_eq hw hhol hwv]
  refine (setIntegral_le_integral (integrable_floerEnergyDensity_zero_of_forall_eq hw hwv)
    (Filter.Eventually.of_forall (htame.floerEnergyDensity_nonneg_of_forall_eq hhol hwv))).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ floerEnergyDensity_zero ω v y))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a pseudoholomorphic sphere bounds that of its plane chart after a Möbius
transformation.** Let `ω` tame `J₀`, let `w` be a smooth pseudoholomorphic sphere, and let
`c : ℂ → OnePoint ℂ` be the restriction to the plane of a Möbius transformation `g • ·`. Then over
every set `S`, the integral of the Floer energy density with zero data of the reading of `w` in `c`,
in the real coordinates `Complex.equivRealProdCLM`, is at most the energy of `w`. -/
theorem Tames.setIntegral_floerEnergyDensity_zero_le_energy_of_exists_forall_eq_smul
    (htame : ω.Tames J₀) (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    (S : Set (ℝ × ℝ)) :
    ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (c (equivRealProdCLM.symm y))) y ≤
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) w := by
  obtain ⟨g, hg⟩ := hc
  rw [← energy_comp_smul g]
  exact htame.setIntegral_floerEnergyDensity_zero_le_energy_of_forall_eq
    (hw.comp (contMDiff_const_smul g))
    (hhol.comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
    (fun z ↦ by simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply, hg]) S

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
    eqOn_floerEnergyDensity_of_eqOn isOpen_compl_singleton (fun y' hy' ↦ hv'v y' hy') hy
  -- The puncture `0` is a null set; change variables along `ι` on the rest.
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
        (complexCurveOrientation ℂ (OnePoint ℂ)) w := by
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
/-- **The energy of a pseudoholomorphic sphere splits over two complementary discs.** Let `w` be
a smooth pseudoholomorphic sphere which on the plane is a map `v : ℝ × ℝ → M`, and in the chart
at `∞` a map `v' : ℝ × ℝ → M`, both read in the real coordinates `Complex.equivRealProdCLM`. Then
for every `r > 0`, the energy of `w` is the integral of the Floer energy density of `v` with zero
data over the Euclidean disc `|z| < r` plus that of `v'` over the Euclidean disc `|z| < r⁻¹`. On
the sphere, the two discs are the two sides of the circle `|z| = r`, a null set. -/
theorem energy_eq_setIntegral_floerEnergyDensity_zero_ball_add_setIntegral_ball_inv
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J₀ w) {v v' : ℝ × ℝ → M} (hwv : ∀ z : ℂ, w z = v (equivRealProdCLM z))
    (hwv' : ∀ z : ℂ, w (invChart.symm z) = v' (equivRealProdCLM z)) {r : ℝ} (hr : 0 < r) :
    ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) w =
      (∫ y in equivRealProdCLM.symm ⁻¹' Metric.ball 0 r,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
      ∫ y in equivRealProdCLM.symm ⁻¹' Metric.ball 0 r⁻¹,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y := by
  have hint := integrable_floerEnergyDensity_zero_of_forall_eq (ω := ω) hw hwv
  -- The inversion sends the punctured disc `|y| < r⁻¹` onto the exterior `|z| > r`.
  have himage : Complex.realChart (fun ζ ↦ ζ⁻¹) ''
      (equivRealProdCLM.symm ⁻¹' Metric.ball 0 r⁻¹ \ {0}) =
      (equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 r)ᶜ := by
    rw [Complex.realChart_inv_involutive.image_eq_preimage_symm]
    ext y
    have h0 : Complex.realChart (fun ζ : ℂ ↦ ζ⁻¹) y = 0 ↔ (equivRealProdCLM.symm y)⁻¹ = 0 := by
      rw [← equivRealProdCLM.symm.injective.eq_iff, map_zero,
        Complex.equivRealProdCLM_symm_realChart]
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff, h0,
      Complex.equivRealProdCLM_symm_realChart]
    constructor
    · rintro ⟨hy, hy0⟩
      simpa using mapsTo_inv_ball_diff_singleton_compl_closedBall (𝕜 := ℂ) r ⟨hy, hy0⟩
    · intro hy
      exact mapsTo_inv_compl_closedBall_ball_diff_singleton (𝕜 := ℂ) hr hy
  -- The circle `|z| = r` is a null set.
  have hcircle : (equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) r : Set (ℝ × ℝ)) =ᵐ[volume]
      equivRealProdCLM.symm ⁻¹' Metric.ball 0 r :=
    Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.preimage_ae_eq
      (volume.addHaar_closedBall_ae_eq_ball 0 r)
  have hB : MeasurableSet (equivRealProdCLM.symm ⁻¹' Metric.ball (0 : ℂ) r⁻¹) :=
    (Metric.isOpen_ball.preimage equivRealProdCLM.symm.continuous).measurableSet
  have hC : MeasurableSet (equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) r) :=
    (Metric.isClosed_closedBall.preimage equivRealProdCLM.symm.continuous).measurableSet
  rw [setIntegral_floerEnergyDensity_zero_eq_setIntegral_image_realChart_inv hw hwv hwv' hB,
    himage, setIntegral_compl hC hint, setIntegral_congr_set hcircle, add_sub_cancel,
    energy_eq_integral_eval₂_of_forall_eq hw hhol hwv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    (floerEnergyDensity_zero ω v y).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The absolute energy density of a rescaled map.** The integral over a set `s` of the absolute
value of the energy density of the rescaled map `w ↦ u(c + ε w)` for the rescaled perturbation
`ε K(c + ε w)` is the integral of the absolute value of the energy density of `u` for `K` over the
image `c + ε • s`. As for `setIntegral_floerEnergyDensity_rescale`, this is the affine change of
variables `LinearMap.integral_image_affine`, and needs neither measurability of `s` nor
`ε ≠ 0`. -/
theorem setIntegral_abs_floerEnergyDensity_rescale (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {c : ℝ × ℝ} {ε : ℝ} (s : Set (ℝ × ℝ)) :
    ∫ w in s, |ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
        (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w)) w| =
      ∫ z in (fun w ↦ c + ε • w) '' s, |ω.floerEnergyDensity Ks Kt u z| := by
  have h := LinearMap.integral_image_affine (ε • LinearMap.id) c
    (fun z ↦ |ω.floerEnergyDensity Ks Kt u z|) s volume
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
  simp [h, ω.floerEnergyDensity_rescale, LinearMap.det_smul, abs_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A Möbius reparametrization of a smooth sphere, with the same value at `∞`, has little energy
over a bounded part of its chart at `∞`.** Let `w` be a smooth map of the Riemann sphere, `A` a
Möbius transformation, `S` a bounded set of the plane and `c > 0`. Then there is a Möbius
transformation `B` with `B • ∞ = A • ∞` such that the absolute value of the Floer energy density
with zero data of the reading `y ↦ w (B • invChart.symm y)` of `w` in the chart at `∞`, in the real
coordinates `Complex.equivRealProdCLM`, has integral less than `c` over `S`. That density is
integrable over the plane for every `B`
(`integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul`). -/
theorem exists_smul_infty_eq_and_setIntegral_abs_floerEnergyDensity_zero_invChart_lt
    (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w) (A : GL (Fin 2) ℂ) {S : Set (ℝ × ℝ)}
    (hSb : Bornology.IsBounded S) {c : ℝ} (hc : 0 < c) :
    ∃ B : GL (Fin 2) ℂ, B • (∞ : OnePoint ℂ) = A • ∞ ∧
      ∫ y in S, |ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (B • invChart.symm (equivRealProdCLM.symm y))) y| < c := by
  -- For a dilation `D`, the reading through `A * D` in the chart at `∞` is the reading `v` of `w`
  -- through `A * σ`, where `σ • z = 1 / z`, composed with a scaling of the plane.
  set σ : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  set v : ℝ × ℝ → M := fun y ↦ w ((A * σ) • (equivRealProdCLM.symm y : OnePoint ℂ))
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  have hf : Integrable f :=
    integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul hw ⟨A * σ, fun _ ↦ rfl⟩
  -- The balls about `0` of small radius `ε` carry less than `c` of `|f|`.
  have hlim : Filter.Tendsto (fun ε ↦ ∫ y in Metric.ball (0 : ℝ × ℝ) ε, |f y|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hf.abs.integrableOn (s := Set.univ)).tendsto_setIntegral_ball_nhds_zero
      (0 : ℝ × ℝ) |>.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεc, hε⟩ := ((hlim.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hSr⟩ := hSb.subset_ball_lt 0 0
  -- The dilation `D : z ↦ (r / ε) z` fixes `∞`, and is the scaling by `μ = ε / r` in the chart
  -- at `∞`.
  set μ : ℝ := ε / r
  have hμ : 0 < μ := div_pos hε hr
  set D : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![((μ⁻¹ : ℝ) : ℂ), 0; 0, 1]
    (by simp [hμ.ne'])
  have hD : D • (∞ : OnePoint ℂ) = ∞ := by simp [D, smul_infty_eq_self_iff]
  have hread : (fun y ↦ w ((A * D) • invChart.symm (equivRealProdCLM.symm y))) =
      fun y ↦ v (μ • y) := by
    funext y
    simp only [v, _root_.map_smul, Complex.real_smul, mul_smul]
    congr 2
    rw [← invChart_symm_eq_smul]
    rcases eq_or_ne (equivRealProdCLM.symm y) 0 with h | h
    · rw [h, mul_zero, invChart_symm_zero, hD]
    · have hμz : (μ : ℂ) * equivRealProdCLM.symm y ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hμ.ne') h
      rw [invChart_symm_of_ne_zero h, invChart_symm_of_ne_zero hμz, smul_some_eq_ite]
      simp [D, mul_comm]
  refine ⟨A * D, by rw [mul_smul, hD], ?_⟩
  -- The integral of `|·|` of the rescaled density over `S` is that of `|f|` over the image of `S`.
  have himage := ω.setIntegral_abs_floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0)
    (Kt := fun _ _ ↦ 0) (u := v) (c := 0) (ε := μ) S
  simp only [mul_zero, zero_add] at himage
  rw [hread, himage]
  -- The image of `S` lies in the ball of radius `ε` about `0`.
  have hsub : (fun y ↦ μ • y) '' S ⊆ Metric.ball 0 ε := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hμ.le]
    calc μ * ‖y‖ < μ * r := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (hSr hy)) hμ
      _ = ε := div_mul_cancel₀ ε hr.ne'
  exact (setIntegral_mono_set hf.abs.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
    (.of_forall hsub)).trans_lt hεc

end Charts

end TauCeti.SmoothTwoForm

end
