/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import SymplecticGeometry.MeasureTheory.Integral.PuncturedBall
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# Solutions of the Floer equation on a manifold

Facts about solutions `u : ℝ × ℝ → M` of the Floer equation, written as the vanishing of Tau
Ceti's operator `TauCeti.SmoothTwoForm.floerOperator` for a family `J` of smooth almost complex
structures on `M` parametrized by the domain.

## Main results

* `TauCeti.SmoothTwoForm.floerOperator_toEndomorphism_eq_zero_iff`: Floer's equation for a family
  of smooth almost complex structures is complex linearity of the perturbed derivative.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg_of_floerOperator_eq_zero`: at a point where
  `u` solves the Floer equation for a structure tamed by `ω`, the Floer energy density of `u` is
  nonnegative.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_zero_fun_const`: a constant map has zero area
  density.
* `TauCeti.SmoothTwoForm.floerEnergyDensity_eq_zero_of_forall_apply_eq`: a map that does not
  depend on `s` has zero Floer energy density for a perturbation `Kt dt`, whatever `Kt`.
* `TauCeti.SmoothTwoForm.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic`: for data and
  a map of period one in `t`, the Floer energy density is integrable over every strip
  `ℝ × (a - 1, a + 1)` once it is integrable over `ℝ × [0, 1)`.
* `TauCeti.SmoothTwoForm.integrableAtFilter_floerEnergyDensity_of_periodic`,
  `TauCeti.SmoothTwoForm.tendsto_setIntegral_ball_sdiff_singleton_floerEnergyDensity_of_periodic`:
  under the same hypotheses, the density is integrable near each point `z` of `ℝ × [0, 1)`, and
  so its integral over the punctured balls `B_r(z) \ {z}` tends to `0` as `r → 0⁺`.
* `TauCeti.SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn`,
  `TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_of_eqOn`: two maps that agree on an open
  set have there the same Floer energy density, and so the same integrability for any measure.
* `TauCeti.SmoothTwoForm.floerOperator_comp_add_right`: translating the map and the data by a
  vector of `ℝ × ℝ` translates the Floer operator, as Tau Ceti's
  `TauCeti.SymplecticForm.floerOperator_comp_add_right` does on a vector space; the velocities are
  moved by `TauCeti.Manifold.curveVelocity_comp_add_right`.

The two last results follow from Tau Ceti's
`TauCeti.SmoothTwoForm.floerEnergyDensity_congr_of_eventuallyEq`: the density at a point depends
only on the germ of the map there.

The proof of the nonnegativity of the energy density follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`, with the Floer
equation written through `TauCeti.SmoothTwoForm.floerOperator`, which the first result turns
into complex linearity of the perturbed derivative.

The integrability over the strip of height two combines Tau Ceti's
`TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`, which makes the density periodic,
with `TauCeti.integrableOn_prod_Ico_iff_of_periodic`, which moves integrability to the band
`ℝ × [a, a + 1)`, and `TauCeti.integrableOn_prod_Ico_sub_add_of_periodic`. The limit over
punctured balls is then
`MeasureTheory.IntegrableAtFilter.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`.

The first result is Tau Ceti's `TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff` with the
structures given by their endomorphisms. The two families of endomorphisms agree only after
unfolding `SmoothAlmostComplexStructure.almostComplexStructureAt`, which this module does not
see, so the equation that a Floer trajectory satisfies does not elaborate against Tau Ceti's
lemma directly.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §8.1, for the energy of solutions of the Floer equation.
-/

public section

open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer's equation for a family of smooth almost complex structures.** At a point `z` where
`u` is differentiable, `u` solves Floer's equation for the family `J` of smooth almost complex
structures and the perturbation `Ks ds + Kt dt` exactly when its perturbed derivative at `z` is
complex linear for the structure `J z` at `u z`. This is Tau Ceti's
`TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff`, with the structures given by their
endomorphisms `SmoothAlmostComplexStructure.toEndomorphism`. -/
theorem floerOperator_toEndomorphism_eq_zero_iff (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → SmoothAlmostComplexStructure I M) (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) :
    ω.floerOperator (fun w y ↦ (J w).toEndomorphism y) Ks Kt u z = 0 ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J z).almostComplexStructureAt (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap := by
  have hJ : (fun w y ↦ ((J w).almostComplexStructureAt y).toLinearMap.toContinuousLinearMap) =
      fun w y ↦ (J w).toEndomorphism y := by
    funext w y
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
  rw [← hJ]
  exact ω.floerOperator_eq_zero_iff (fun w y ↦ (J w).almostComplexStructureAt y) _ _ hu

/-- **The energy density of a Floer solution is nonnegative.** If `u` is differentiable at `z`
and solves there the Floer equation for the family `J` of almost complex structures and the
perturbation `Ks ds + Kt dt`, and `ω` tames `J z`, then the Floer energy density of `u` at `z`
is nonnegative. -/
theorem floerEnergyDensity_nonneg_of_floerOperator_eq_zero {ω : SmoothTwoForm I M}
    {J : ℝ × ℝ → SmoothAlmostComplexStructure I M} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (htame : ω.Tames (J z)) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (h : ω.floerOperator (fun w y ↦ (J w).toEndomorphism y) Ks Kt u z = 0) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z := by
  have hω := htame.isNondegenerate
  refine ω.floerEnergyDensity_nonneg hω (hω.tames_iff.1 htame (u z)) ?_
  exact (ω.floerOperator_toEndomorphism_eq_zero_iff J Ks Kt hu).1 h

omit [FiniteDimensional ℝ E] in
/-- A constant map has zero area density: its Floer energy density for the zero perturbation
vanishes. This is the case of the zero perturbation of Tau Ceti's
`TauCeti.SymplecticForm.floerEnergyDensity_fun_const`, for a form on a manifold. -/
theorem floerEnergyDensity_zero_fun_const (ω : SmoothTwoForm I M) (x : M) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ x) z = 0 := by
  rw [floerEnergyDensity_zero, mfderiv_const]
  -- `exact` rather than `rw`: `stdComplexLineReal` is typed in `ℝ × ℝ`, not `TangentSpace`.
  exact (congrArg₂ _ (zero_apply _) (zero_apply _)).trans (SmoothBundleForm.eval₂_zero_left _ _ _)

omit [FiniteDimensional ℝ E] in
/-- **A map that does not depend on `s` has zero energy density.** If `u (s, t) = u (s', t)` for
all `s, s', t`, then the Floer energy density of `u` for a perturbation `Kt dt` vanishes
everywhere, for every `Kt`: its first entry `∂ₛ u` is zero. This extends Tau Ceti's
`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_snd`, stated for a perturbation that does not
depend on `s` either, through `TauCeti.SmoothTwoForm.floerEnergyDensity_congr_perturbation`. -/
theorem floerEnergyDensity_eq_zero_of_forall_apply_eq (ω : SmoothTwoForm I M)
    (Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} (hu : ∀ s s' t, u (s, t) = u (s', t)) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z = 0 := by
  have hu' : u = fun w ↦ u (0, w.2) := funext fun w ↦ hu w.1 0 w.2
  rw [ω.floerEnergyDensity_congr_perturbation u (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ Kt (z.1, w.2)) rfl rfl, hu']
  exact ω.floerEnergyDensity_comp_snd (H := fun t ↦ Kt (z.1, t)) (x := fun t ↦ u (0, t))

omit [FiniteDimensional ℝ E] in
/-- **The energy density of a periodic map, on a strip of height two.** Let the perturbation
`Ks ds + Kt dt` and the map `u` have period one in `t`, and let the Floer energy density of `u`
be integrable over the strip `ℝ × [0, 1)`. Then, for every `a : ℝ`, it is integrable over the
strip `ℝ × (a - 1, a + 1)`, which is a neighbourhood of every point of `ℝ × {a}`. -/
theorem integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic (ω : SmoothTwoForm I M)
    (a : ℝ) {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) {u : ℝ × ℝ → M}
    (hu : ∀ s t, u (s, t + 1) = u (s, t))
    (h : MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt u) (Set.univ ×ˢ Set.Ico 0 1)) :
    MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt u)
      (Set.univ ×ˢ Set.Ioo (a - 1) (a + 1)) := by
  have hper := ω.floerEnergyDensity_add_one_of_periodic hKs hKt hu
  refine (integrableOn_prod_Ico_sub_add_of_periodic (μ := MeasureTheory.volume) hper
    ((integrableOn_prod_Ico_iff_of_periodic one_pos hper a).2 h)).mono_set ?_
  exact Set.prod_mono subset_rfl Set.Ioo_subset_Ico_self

omit [FiniteDimensional ℝ E] in
open Topology in
/-- **The energy density of a periodic map is integrable near the strip.** Let the perturbation
`Ks ds + Kt dt` and the map `u` have period one in `t`, and let the Floer energy density of `u`
be integrable over the strip `ℝ × [0, 1)`. Then this density is integrable on a neighbourhood of
every point `z` of that strip. -/
theorem integrableAtFilter_floerEnergyDensity_of_periodic {ω : SmoothTwoForm I M}
    {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) {u : ℝ × ℝ → M}
    (hu : ∀ s t, u (s, t + 1) = u (s, t))
    (h : MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt u) (Set.univ ×ˢ Set.Ico 0 1))
    {z : ℝ × ℝ} (hz : z.2 ∈ Set.Ico 0 1) :
    MeasureTheory.IntegrableAtFilter (ω.floerEnergyDensity Ks Kt u) (𝓝 z) :=
  ⟨Set.univ ×ˢ Set.Ioo (0 - 1) (0 + 1),
    prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])),
    ω.integrableOn_univ_prod_Ioo_floerEnergyDensity_of_periodic 0 hKs hKt hu h⟩

omit [FiniteDimensional ℝ E] in
open Topology in
/-- **The energy of a periodic map over small punctured balls tends to zero.** Under the
hypotheses of `integrableAtFilter_floerEnergyDensity_of_periodic`, the Floer energy of `u` over
`B_r(z) \ {z}` tends to `0` as `r → 0⁺`. -/
theorem tendsto_setIntegral_ball_sdiff_singleton_floerEnergyDensity_of_periodic
    {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) {u : ℝ × ℝ → M}
    (hu : ∀ s t, u (s, t + 1) = u (s, t))
    (h : MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt u) (Set.univ ×ˢ Set.Ico 0 1))
    {z : ℝ × ℝ} (hz : z.2 ∈ Set.Ico 0 1) :
    Filter.Tendsto (fun r ↦ ∫ y in Metric.ball z r \ {z}, ω.floerEnergyDensity Ks Kt u y)
      (𝓝[>] 0) (𝓝 0) :=
  (integrableAtFilter_floerEnergyDensity_of_periodic hKs hKt hu h
    hz).tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero

omit [FiniteDimensional ℝ E] in
/-- If two maps `u`, `v` of the plane agree on an open set `O`, their Floer energy densities agree
on `O`, for the same Hamiltonians, since there they only depend on the germs of the maps. -/
theorem eqOn_floerEnergyDensity_of_eqOn {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u v : ℝ × ℝ → M} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (huv : Set.EqOn u v O) :
    Set.EqOn (ω.floerEnergyDensity Ks Kt u) (ω.floerEnergyDensity Ks Kt v) O := fun _ hy ↦
  floerEnergyDensity_congr_of_eventuallyEq ω Ks Kt (Filter.eventually_of_mem (hO.mem_nhds hy) huv)

omit [FiniteDimensional ℝ E] in
/-- If two maps `u`, `v` of the plane agree on an open set `O` and the Floer energy density of `u`
is integrable on `O` for a measure `μ`, so is that of `v`, for the same Hamiltonians: the two
densities agree on `O`, since there they only depend on the germs of the maps. -/
theorem integrableOn_floerEnergyDensity_of_eqOn {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
    {u v : ℝ × ℝ → M} {O : Set (ℝ × ℝ)} {μ : MeasureTheory.Measure (ℝ × ℝ)} (hO : IsOpen O)
    (hu : MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt u) O μ)
    (huv : Set.EqOn u v O) :
    MeasureTheory.IntegrableOn (ω.floerEnergyDensity Ks Kt v) O μ :=
  hu.congr_fun (eqOn_floerEnergyDensity_of_eqOn hO huv) hO.measurableSet

omit [FiniteDimensional ℝ E] in
/-- **The Floer operator commutes with translations of the domain**: translating the map and the
data by `v` translates the Floer operator by `v`. -/
theorem floerOperator_comp_add_right (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (v z : ℝ × ℝ) :
    ω.floerOperator (fun w ↦ J (w + v)) (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v))
        (fun w ↦ u (w + v)) z =
      ω.floerOperator J Ks Kt u (z + v) := by
  have hs : Manifold.curveVelocity I (fun s ↦ u ((s, z.2) + v)) z.1 =
      Manifold.curveVelocity I (fun s ↦ u (s, (z + v).2)) (z + v).1 :=
    Manifold.curveVelocity_comp_add_right I (fun s ↦ u (s, (z + v).2)) z.1 v.1
  have ht : Manifold.curveVelocity I (fun t ↦ u ((z.1, t) + v)) z.2 =
      Manifold.curveVelocity I (fun t ↦ u ((z + v).1, t)) (z + v).2 :=
    Manifold.curveVelocity_comp_add_right I (fun t ↦ u ((z + v).1, t)) z.2 v.2
  rw [floerOperator_def, floerOperator_def, hs, ht]

end SmoothTwoForm

end TauCeti

end
