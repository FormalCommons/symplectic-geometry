/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Deriv
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.NormalizedCoords
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The cross-ratio chart as a local homeomorphism

Let `C` be a stable tree of spheres with labels in `L`. This file shows that the cross-ratio
chart `TreeCurve.crossRatioChart C hC : Moduli L → (Fin (Fintype.card L - 3) → ℂ)` of
`Smooth/Chart/Basic.lean` restricts to a homeomorphism of an open neighbourhood of the class
`C.toModuli hC` onto an open set, whose inverse is the plumbing of `C`, as in McDuff–Salamon
[McDuffSalamon2012], Appendix D.

Write `G` for the chart of the plumbing as a local homeomorphism at `0`
(`TreeCurve.plumbChartOpenPartialHomeomorph` of `Smooth/Chart/Deriv.lean`), and
`TreeCurve.crossRatioChartInv C hC y` for the plumbing of `C` at the parameters
`plumbParams (G.symm y)`. Since `G` is the cross-ratio chart of the plumbing, this map is a right
inverse of the cross-ratio chart on the target of `G`. It is continuous near the value of the
chart at the class of `C`, and takes that value to the class of `C`; near the class the chart is
injective (`TreeCurve.exists_mem_nhds_injOn_crossRatioChart`), so there the map is also a left
inverse. Tau Ceti's `ContinuousOn.toOpenPartialHomeomorph` then turns the two maps, restricted to
suitable open sets, into the local homeomorphism
`TreeCurve.crossRatioChartOpenPartialHomeomorph`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioChartOpenPartialHomeomorph`: the cross-ratio
  chart at a stable tree `C`, as a homeomorphism of an open neighbourhood of `C.toModuli hC` in
  `Moduli L` onto an open set of `Fin (Fintype.card L - 3) → ℂ`, and
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatioChartInv`: its inverse, the plumbing of `C`
  at the parameters given by the inverse of the chart of the plumbing.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioChart_plumb`: on the target of the chart,
  the cross-ratio chart of the plumbing at the parameters given by the inverse of the chart of the
  plumbing is the identity.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb_crossRatioChart`: on the source of the chart,
  the plumbing at the parameters given by the inverse of the chart of the plumbing, evaluated at
  the cross-ratio chart, is the identity.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Set Filter Topology

variable {L : Type*} [Fintype L] {C : TreeCurve L} (hC : C.IsStable)

variable (C) in
/-- **The inverse of the cross-ratio chart**: the plumbing of `C` at the parameters
`plumbParams (G.symm y)`, where `G` is the chart of the plumbing as a local homeomorphism at `0`.
Near the value of the cross-ratio chart at the class of `C` it is an inverse of that chart
(`crossRatioChart_plumb`, `plumb_crossRatioChart`). -/
noncomputable def crossRatioChartInv (y : Fin (Fintype.card L - 3) → ℂ) : Moduli L :=
  C.plumb hC ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
    ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2

theorem crossRatioChartInv_def (y : Fin (Fintype.card L - 3) → ℂ) :
    C.crossRatioChartInv hC y = C.plumb hC
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2 :=
  (rfl)

/-- The value of the cross-ratio chart at the class of `C` lies in the target of the chart of the
plumbing. -/
theorem crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target :
    C.crossRatioChart hC (C.toModuli hC) ∈ (C.plumbChartOpenPartialHomeomorph hC).target := by
  rw [← plumbChart_zero]
  exact C.plumbChart_zero_mem_plumbChartOpenPartialHomeomorph_target hC

/-- The inverse of the chart of the plumbing takes the value of the cross-ratio chart at the class
of `C` to `0`. -/
@[simp]
theorem plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli :
    (C.plumbChartOpenPartialHomeomorph hC).symm (C.crossRatioChart hC (C.toModuli hC)) = 0 := by
  rw [← plumbChart_zero, ← coe_plumbChartOpenPartialHomeomorph]
  exact (C.plumbChartOpenPartialHomeomorph hC).left_inv
    (C.zero_mem_plumbChartOpenPartialHomeomorph_source hC)

/-- The inverse of the cross-ratio chart is a right inverse of the chart on the target of the
chart of the plumbing. -/
theorem crossRatioChart_crossRatioChartInv {y : Fin (Fintype.card L - 3) → ℂ}
    (hy : y ∈ (C.plumbChartOpenPartialHomeomorph hC).target) :
    C.crossRatioChart hC (C.crossRatioChartInv hC y) = y := by
  rw [crossRatioChartInv_def, ← plumbChart_def, ← coe_plumbChartOpenPartialHomeomorph,
    (C.plumbChartOpenPartialHomeomorph hC).right_inv hy]

/-- The inverse of the cross-ratio chart takes the value of the chart at the class of `C` to that
class. -/
@[simp]
theorem crossRatioChartInv_crossRatioChart_toModuli :
    C.crossRatioChartInv hC (C.crossRatioChart hC (C.toModuli hC)) = C.toModuli hC := by
  rw [crossRatioChartInv_def, plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli,
    map_zero, Prod.fst_zero, Prod.snd_zero, plumb_zero]

/-- The inverse of the cross-ratio chart is continuous near the value of the chart at the class
of `C`. -/
theorem eventually_continuousAt_crossRatioChartInv :
    ∀ᶠ y in 𝓝 (C.crossRatioChart hC (C.toModuli hC)),
      ContinuousAt (C.crossRatioChartInv hC) y := by
  set G := C.plumbChartOpenPartialHomeomorph hC
  have hT := C.crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target hC
  have hP := C.eventually_continuousAt_plumb_plumbParams hC
  rw [← C.plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli hC] at hP
  filter_upwards [(G.continuousAt_symm hT).eventually hP, G.open_target.mem_nhds hT]
    with _ hy hyT
  exact hy.comp (G.continuousAt_symm hyT)

/-- An open neighbourhood of the class of `C`, inside the domain of the cross-ratio chart, on which
the chart is injective. -/
private theorem exists_isOpen_injOn :
    ∃ U : Set (Moduli L), IsOpen U ∧ C.toModuli hC ∈ U ∧ U ⊆ C.crossRatioChartSource hC ∧
      InjOn (C.crossRatioChart hC) U := by
  obtain ⟨U₀, hU₀, hinj⟩ := C.exists_mem_nhds_injOn_crossRatioChart hC
  obtain ⟨U, hUsub, hUo, hU⟩ := mem_nhds_iff.1 (inter_mem hU₀
    ((C.isOpen_crossRatioChartSource hC).mem_nhds (C.toModuli_mem_crossRatioChartSource hC)))
  exact ⟨U, hUo, hU, fun w hw ↦ (hUsub hw).2, hinj.mono fun w hw ↦ (hUsub hw).1⟩

/-- An open neighbourhood of the value of the cross-ratio chart at the class of `C`, inside the
target of the chart of the plumbing, on which the inverse of the cross-ratio chart is
continuous. -/
private theorem exists_isOpen_continuousOn_crossRatioChartInv :
    ∃ T : Set (Fin (Fintype.card L - 3) → ℂ), IsOpen T ∧
      C.crossRatioChart hC (C.toModuli hC) ∈ T ∧
      T ⊆ (C.plumbChartOpenPartialHomeomorph hC).target ∧
      ContinuousOn (C.crossRatioChartInv hC) T := by
  obtain ⟨T, hT, hTo, hφT⟩ := eventually_nhds_iff.1
    ((C.eventually_continuousAt_crossRatioChartInv hC).and
      ((C.plumbChartOpenPartialHomeomorph hC).open_target.mem_nhds
        (C.crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target hC)))
  exact ⟨T, hTo, hφT, fun y hy ↦ (hT y hy).2, fun y hy ↦ (hT y hy).1.continuousWithinAt⟩

/-- The open set of `Moduli L` on which the cross-ratio chart is restricted. -/
private noncomputable def chartDomain : Set (Moduli L) :=
  (exists_isOpen_injOn hC).choose

/-- The open set of the coordinate space on which the inverse of the cross-ratio chart is
restricted: the points of an open set where the inverse is continuous, which the inverse takes
into `chartDomain hC`. -/
private noncomputable def chartRange : Set (Fin (Fintype.card L - 3) → ℂ) :=
  (exists_isOpen_continuousOn_crossRatioChartInv hC).choose ∩
    C.crossRatioChartInv hC ⁻¹' chartDomain hC

private theorem isOpen_chartDomain : IsOpen (chartDomain hC) :=
  (exists_isOpen_injOn hC).choose_spec.1

private theorem toModuli_mem_chartDomain : C.toModuli hC ∈ chartDomain hC :=
  (exists_isOpen_injOn hC).choose_spec.2.1

private theorem chartDomain_subset : chartDomain hC ⊆ C.crossRatioChartSource hC :=
  (exists_isOpen_injOn hC).choose_spec.2.2.1

private theorem injOn_chartDomain : InjOn (C.crossRatioChart hC) (chartDomain hC) :=
  (exists_isOpen_injOn hC).choose_spec.2.2.2

private theorem chartRange_subset :
    chartRange hC ⊆ (C.plumbChartOpenPartialHomeomorph hC).target := fun _ hy ↦
  (exists_isOpen_continuousOn_crossRatioChartInv hC).choose_spec.2.2.1 hy.1

private theorem continuousOn_chartRange : ContinuousOn (C.crossRatioChartInv hC) (chartRange hC) :=
  (exists_isOpen_continuousOn_crossRatioChartInv hC).choose_spec.2.2.2.mono inter_subset_left

private theorem isOpen_chartRange : IsOpen (chartRange hC) :=
  (exists_isOpen_continuousOn_crossRatioChartInv hC).choose_spec.2.2.2.isOpen_inter_preimage
    (exists_isOpen_continuousOn_crossRatioChartInv hC).choose_spec.1 (isOpen_chartDomain hC)

private theorem leftInvOn_chartDomain :
    LeftInvOn (C.crossRatioChartInv hC) (C.crossRatioChart hC)
      (chartDomain hC ∩ C.crossRatioChart hC ⁻¹' chartRange hC) := fun _ hw ↦
  injOn_chartDomain hC hw.2.2 hw.1
    (C.crossRatioChart_crossRatioChartInv hC (chartRange_subset hC hw.2))

private theorem rightInvOn_chartRange :
    RightInvOn (C.crossRatioChartInv hC) (C.crossRatioChart hC)
      (chartRange hC ∩ C.crossRatioChartInv hC ⁻¹' chartDomain hC) := fun _ hy ↦
  C.crossRatioChart_crossRatioChartInv hC (chartRange_subset hC hy.1)

variable (C) in
/-- **The cross-ratio chart as a local homeomorphism.** The cross-ratio chart
`C.crossRatioChart hC` at a stable tree `C` restricts to a homeomorphism of an open
neighbourhood of the class `C.toModuli hC` in `Moduli L`
(`toModuli_mem_crossRatioChartOpenPartialHomeomorph_source`)
onto an open set of `Fin (Fintype.card L - 3) → ℂ`, whose inverse is the plumbing of `C`
(`crossRatioChartOpenPartialHomeomorph_symm_apply`). -/
noncomputable def crossRatioChartOpenPartialHomeomorph :
    OpenPartialHomeomorph (Moduli L) (Fin (Fintype.card L - 3) → ℂ) :=
  ((C.continuousOn_crossRatioChart hC).mono (chartDomain_subset hC)).toOpenPartialHomeomorph
    (continuousOn_chartRange hC) (isOpen_chartDomain hC) (isOpen_chartRange hC)
    (leftInvOn_chartDomain hC) (rightInvOn_chartRange hC)

@[simp]
theorem coe_crossRatioChartOpenPartialHomeomorph :
    ⇑(C.crossRatioChartOpenPartialHomeomorph hC) = C.crossRatioChart hC :=
  ContinuousOn.coe_toOpenPartialHomeomorph ..

@[simp]
theorem coe_crossRatioChartOpenPartialHomeomorph_symm :
    ⇑(C.crossRatioChartOpenPartialHomeomorph hC).symm = C.crossRatioChartInv hC :=
  ContinuousOn.coe_toOpenPartialHomeomorph_symm ..

/-- The inverse of the cross-ratio chart is the plumbing of `C` at the parameters given by the
inverse of the chart of the plumbing. -/
theorem crossRatioChartOpenPartialHomeomorph_symm_apply (y : Fin (Fintype.card L - 3) → ℂ) :
    (C.crossRatioChartOpenPartialHomeomorph hC).symm y = C.plumb hC
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2 := by
  rw [coe_crossRatioChartOpenPartialHomeomorph_symm, crossRatioChartInv_def]

private theorem crossRatioChartOpenPartialHomeomorph_source :
    (C.crossRatioChartOpenPartialHomeomorph hC).source =
      chartDomain hC ∩ C.crossRatioChart hC ⁻¹' chartRange hC :=
  ContinuousOn.toOpenPartialHomeomorph_source ..

private theorem crossRatioChartOpenPartialHomeomorph_target :
    (C.crossRatioChartOpenPartialHomeomorph hC).target =
      chartRange hC ∩ C.crossRatioChartInv hC ⁻¹' chartDomain hC :=
  ContinuousOn.toOpenPartialHomeomorph_target ..

/-- The class of `C` lies in the source of its cross-ratio chart. -/
theorem toModuli_mem_crossRatioChartOpenPartialHomeomorph_source :
    C.toModuli hC ∈ (C.crossRatioChartOpenPartialHomeomorph hC).source := by
  rw [crossRatioChartOpenPartialHomeomorph_source]
  refine ⟨toModuli_mem_chartDomain hC,
    (exists_isOpen_continuousOn_crossRatioChartInv hC).choose_spec.2.1, ?_⟩
  rw [mem_preimage, crossRatioChartInv_crossRatioChart_toModuli]
  exact toModuli_mem_chartDomain hC

/-- The source of the cross-ratio chart lies where every cross ratio that it reads is finite. -/
theorem crossRatioChartOpenPartialHomeomorph_source_subset :
    (C.crossRatioChartOpenPartialHomeomorph hC).source ⊆ C.crossRatioChartSource hC := by
  rw [crossRatioChartOpenPartialHomeomorph_source]
  exact inter_subset_left.trans (chartDomain_subset hC)

/-- The target of the cross-ratio chart lies in the target of the chart of the plumbing. -/
theorem crossRatioChartOpenPartialHomeomorph_target_subset :
    (C.crossRatioChartOpenPartialHomeomorph hC).target ⊆
      (C.plumbChartOpenPartialHomeomorph hC).target := by
  rw [crossRatioChartOpenPartialHomeomorph_target]
  exact inter_subset_left.trans (chartRange_subset hC)

/-- **The cross-ratio chart of the plumbing.** On the target of the cross-ratio chart at `C`, the
cross-ratio chart of the plumbing of `C` at the parameters given by the inverse of the chart of
the plumbing is the identity. -/
theorem crossRatioChart_plumb {y : Fin (Fintype.card L - 3) → ℂ}
    (hy : y ∈ (C.crossRatioChartOpenPartialHomeomorph hC).target) :
    C.crossRatioChart hC (C.plumb hC
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2) = y := by
  rw [← crossRatioChartInv_def]
  exact C.crossRatioChart_crossRatioChartInv hC
    (C.crossRatioChartOpenPartialHomeomorph_target_subset hC hy)

/-- **The plumbing at the cross-ratio chart.** On the source of the cross-ratio chart at `C`, the
plumbing of `C` at the parameters given by the inverse of the chart of the plumbing, evaluated at
the cross-ratio chart, is the identity. -/
theorem plumb_crossRatioChart {w : Moduli L}
    (hw : w ∈ (C.crossRatioChartOpenPartialHomeomorph hC).source) :
    C.plumb hC
      ((C.chartLabels hC).plumbParams
        ((C.plumbChartOpenPartialHomeomorph hC).symm (C.crossRatioChart hC w))).1
      ((C.chartLabels hC).plumbParams
        ((C.plumbChartOpenPartialHomeomorph hC).symm (C.crossRatioChart hC w))).2 = w := by
  have h := (C.crossRatioChartOpenPartialHomeomorph hC).left_inv hw
  rwa [coe_crossRatioChartOpenPartialHomeomorph_symm, coe_crossRatioChartOpenPartialHomeomorph,
    crossRatioChartInv_def] at h

end TreeCurve

end StableCurve

end SymplecticGeometry

end
