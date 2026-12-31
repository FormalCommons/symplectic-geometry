/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ImageOver

/-!
# The Sobolev seminorm of a section over an open set

Let `A` be a finite bundle atlas of a vector bundle `V → M`, and `U` an open set of `M`. An
element `w` of Tau Ceti's Sobolev space `TauCeti.SobolevSection A μ p k` is a tuple of scalar
Sobolev functions `w i j` on the chart images `A.image i`, whose norm is the maximum of their
`W^{k,p}` norms. This file measures `w` over `U` only: the part of the chart image `A.image i`
that lies over `U` is the open set `A.imageOver i hU`, for `hU : IsOpen U`, the image of
`A.dom i ∩ U` under the chart, and `TauCeti.SobolevSection.seminormOn A μ p k hU w` is the maximum
over `i` and `j` of the `W^{k,p}` norms of the restrictions `TauCeti.Wkp.restrictL` of `w i j` to
`A.imageOver i hU`.

It is a seminorm (`Seminorm ℝ`), bounded by the norm (`TauCeti.SobolevSection.seminormOn_le_norm`),
and it depends only on `w` over `U`: elements whose chart data agree almost everywhere over `U`
have the same seminorm (`TauCeti.SobolevSection.seminormOn_congr_ae`), in particular elements
represented by sections that agree on `U` (`TauCeti.SobolevSection.seminormOn_congr`). It grows
with `U` (`TauCeti.SobolevSection.seminormOn_mono`), and over the whole base it is the norm
(`TauCeti.SobolevSection.seminormOn_univ`).

The parts `A.imageOver i hU` of the chart images and their basic facts are in
`SymplecticGeometry.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ImageOver`.

## Main definitions

* `TauCeti.SobolevSection.restrictComponentsL`: the components of a Sobolev section, restricted to
  the parts of the chart images over `U`.
* `TauCeti.SobolevSection.seminormOn`: the Sobolev seminorm over `U`.

## Main results

* `TauCeti.SobolevSection.seminormOn_le_norm`: the seminorm over `U` is at most the norm.
* `TauCeti.SobolevSection.seminormOn_mono`, `TauCeti.SobolevSection.seminormOn_univ`: it grows
  with `U`, and over the whole base it is the norm.
* `TauCeti.SobolevSection.seminormOn_congr_ae`, `TauCeti.SobolevSection.seminormOn_congr`: it
  depends only on the section over `U`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ENNReal

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [MeasurableSpace E] [BorelSpace E]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
  [Fact (1 ≤ p)] (k : ℕ) {U : Set M} (hU : IsOpen U)

/-- The components of a Sobolev section over an open set `U`: the restrictions of the components
`w i j` of `w ∈ W^{k,p}(V)` to the parts `A.imageOver i hU` of the chart images over `U`. -/
def restrictComponentsL :
    SobolevSection A μ p k →L[ℝ]
      ∀ (i : Fin A.n) (_ : Fin (finrank ℝ F)), Wkp μ (A.imageOver i hU) p k :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (Wkp.restrictL (A.imageOver_le_image i hU) k).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (finrank ℝ F) ↦ Wkp μ (A.image i) p k) j).comp
        (A.sectionChartData.componentsL μ p k i))

@[simp]
theorem restrictComponentsL_apply (w : SobolevSection A μ p k) (i : Fin A.n)
    (j : Fin (finrank ℝ F)) :
    restrictComponentsL A μ p k hU w i j =
      Wkp.restrictL (A.imageOver_le_image i hU) k
        ((w : A.sectionChartData.SobolevData μ p k) i j) := by
  simp only [restrictComponentsL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
  exact congrArg _ ((ContinuousLinearMap.comp_apply _ _ w).trans
    ((ContinuousLinearMap.proj_apply _ _).trans
      (congrFun (SectionChartData.componentsL_apply _ μ p k i w) j)))

/-- **The Sobolev seminorm over an open set `U`** of an element `w` of `W^{k,p}(V)`: the maximum
over the charts `i` and the basis vectors `j` of the model fibre of the `W^{k,p}` norms of the
components `w i j` on the parts `A.imageOver i hU` of the chart images over `U`. -/
def seminormOn : Seminorm ℝ (SobolevSection A μ p k) :=
  (normSeminorm ℝ _).comp (restrictComponentsL A μ p k hU).toLinearMap

theorem seminormOn_apply (w : SobolevSection A μ p k) :
    seminormOn A μ p k hU w = ‖restrictComponentsL A μ p k hU w‖ :=
  (rfl)

/-- The seminorm over `U` is at most the norm of `W^{k,p}(V)`. -/
theorem seminormOn_le_norm (w : SobolevSection A μ p k) : seminormOn A μ p k hU w ≤ ‖w‖ := by
  rw [seminormOn_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j ↦ ?_
  rw [restrictComponentsL_apply]
  exact (Wkp.norm_restrictL_le _ k _).trans (SectionChartData.norm_component_le w i j)

variable {A μ p k hU} in
/-- The seminorm over `U` is at most the seminorm over a larger open set `U'`. -/
theorem seminormOn_mono {U' : Set M} (hU' : IsOpen U') (h : U ⊆ U')
    (w : SobolevSection A μ p k) : seminormOn A μ p k hU w ≤ seminormOn A μ p k hU' w := by
  rw [seminormOn_apply, seminormOn_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
  have hle : A.imageOver i hU ≤ A.imageOver i hU' := A.imageOver_mono i h
  calc ‖restrictComponentsL A μ p k hU w i j‖
      = ‖Wkp.restrictL hle k (restrictComponentsL A μ p k hU' w i j)‖ := by
        rw [restrictComponentsL_apply, restrictComponentsL_apply]
        exact congrArg norm (Wkp.restrictL_restrictL _ hle k _).symm
    _ ≤ ‖restrictComponentsL A μ p k hU' w i j‖ := Wkp.norm_restrictL_le hle k _
    _ ≤ ‖restrictComponentsL A μ p k hU' w‖ :=
      (norm_le_pi_norm (restrictComponentsL A μ p k hU' w i) j).trans (norm_le_pi_norm _ i)

/-- Over the whole base, the seminorm is the norm of `W^{k,p}(V)`. -/
@[simp]
theorem seminormOn_univ (w : SobolevSection A μ p k) :
    seminormOn A μ p k isOpen_univ w = ‖w‖ := by
  refine le_antisymm (seminormOn_le_norm A μ p k isOpen_univ w) ?_
  -- The restriction to an open set equal to the chart image keeps the norm. This is stated for
  -- a variable set `W`, since the type of the restriction depends on the set.
  have key (i : Fin A.n) (j : Fin (finrank ℝ F)) : ∀ {W : Opens E} (hW : W ≤ A.image i),
      W = A.image i → ‖(w : A.sectionChartData.SobolevData μ p k) i j‖ =
        ‖Wkp.restrictL hW k ((w : A.sectionChartData.SobolevData μ p k) i j)‖ := by
    rintro _ _ rfl
    exact congrArg norm (Wkp.restrictL_self k _).symm
  calc ‖w‖ = ‖(w : A.sectionChartData.SobolevData μ p k)‖ := (Submodule.norm_coe w).symm
    _ ≤ seminormOn A μ p k isOpen_univ w := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
      calc ‖(w : A.sectionChartData.SobolevData μ p k) i j‖
          = ‖restrictComponentsL A μ p k isOpen_univ w i j‖ :=
            (key i j _ (A.imageOver_univ i)).trans
              (congrArg norm (restrictComponentsL_apply A μ p k isOpen_univ w i j).symm)
        _ ≤ seminormOn A μ p k isOpen_univ w := by
          rw [seminormOn_apply]
          exact (norm_le_pi_norm (restrictComponentsL A μ p k isOpen_univ w i) j).trans
            (norm_le_pi_norm _ i)

variable {A μ p k hU} in
/-- **The seminorm over `U` depends only on the section over `U`**: if in every chart the chart
data of `w` and `w'` agree almost everywhere on the part of the chart image over `U`, then the
components of `w` and `w'` over `U` agree. -/
theorem restrictComponentsL_eq_of_ae_eq {w w' : SobolevSection A μ p k}
    (h : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.imageOver i hU)]
      A.sectionChartData.chartValueL μ p k i w') :
    restrictComponentsL A μ p k hU w = restrictComponentsL A μ p k hU w' := by
  funext i j
  simp only [restrictComponentsL_apply]
  have hsub : (A.imageOver i hU : Set E) ⊆ A.sectionChartData.image i :=
    A.imageOver_le_image i hU
  have hv (w : SobolevSection A μ p k) :
      (Wkp.value k (Wkp.restrictL (A.imageOver_le_image i hU) k
        ((w : A.sectionChartData.SobolevData μ p k) i j)) : E → ℝ)
        =ᵐ[μ.restrict (A.imageOver i hU)]
          fun y ↦ (finBasis ℝ F).repr (A.sectionChartData.chartValueL μ p k i w y) j :=
    (Wkp.value_restrictL_ae _ k _).trans (ae_restrict_of_ae_restrict_of_subset hsub
      (SectionChartData.value_ae_eq_repr_coord (Filter.EventuallyEq.refl _ _) j))
  refine Wkp.ext k (Lp.ext ((hv w).trans (Filter.EventuallyEq.trans ?_ (hv w').symm)))
  filter_upwards [h i] with y hy
  rw [hy]

variable {A μ p k hU} in
/-- Elements of `W^{k,p}(V)` whose chart data agree almost everywhere over `U`, in every chart,
have the same seminorm over `U`. -/
theorem seminormOn_congr_ae {w w' : SobolevSection A μ p k}
    (h : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.imageOver i hU)]
      A.sectionChartData.chartValueL μ p k i w') :
    seminormOn A μ p k hU w = seminormOn A μ p k hU w' := by
  rw [seminormOn_apply, seminormOn_apply, restrictComponentsL_eq_of_ae_eq h]

variable {A μ p k hU} in
/-- Elements of `W^{k,p}(V)` represented by sections that agree on `U` have the same seminorm over
`U`. -/
theorem seminormOn_congr {w w' : SobolevSection A μ p k} {s s' : ∀ x, V x}
    (hs : w.Represents s) (hs' : w'.Represents s') (h : ∀ x ∈ U, s x = s' x) :
    seminormOn A μ p k hU w = seminormOn A μ p k hU w' := by
  refine seminormOn_congr_ae fun i ↦ ?_
  have hsub : (A.imageOver i hU : Set E) ⊆ A.image i := A.imageOver_le_image i hU
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs i),
    ae_restrict_of_ae_restrict_of_subset hsub (hs' i),
    ae_restrict_mem (A.imageOver i hU).isOpen.measurableSet] with y hy hy' hyU
  rw [hy, hy', A.coord_eqOn_imageOver hU h hyU]

end SobolevSection

end TauCeti
