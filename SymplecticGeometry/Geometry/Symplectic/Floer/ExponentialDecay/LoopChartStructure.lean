/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Transport
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Symplectic.Floer.Chart

/-!
# The almost complex structure pulled back along a family of charts

Let `J₀` be a smooth almost complex structure on a manifold `M` modelled on `E`, and
`κ : ℝ × F → M` a family of maps from a complex vector space `F`, such as the periodic family of
Darboux charts along an orbit in
`SymplecticGeometry.Floer.exists_loopChart_floer_of_tendsto_orbit_atTop` (`HalfCylinder.lean`).
Where the differential `d κ_t (y)` is invertible, the structure `J₀` at
`κ (t, y)` pulls back to the structure `(d κ_t (y))⁻¹ ∘ J₀ ∘ d κ_t (y)` on `F`. This file packages
these structures as one function `J' : ℝ → F → AlmostComplexStructure F`, the form in which
Tau Ceti's
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`
(`Floer/ExponentialDecay.lean`) and
`SymplecticGeometry.Floer.exists_norm_fderiv_fderiv_le_exp_of_floer` (`SecondOrder.lean`) take
them, and shows that it is periodic when `κ` is, and smooth where `κ` is smooth with invertible
differentials.

## Main definitions

* `SymplecticGeometry.Floer.loopChartAlmostComplexStructure I J₀ κ t y`: the structure `J₀`
  pulled back along `κ t` at `y`, and multiplication by `Complex.I` where `d κ_t (y)` is not
  invertible.

## Main results

* `SymplecticGeometry.Floer.loopChartAlmostComplexStructure_of_isInvertible`: where
  `d κ_t (y)` is invertible, the structure is the transport of `J₀` along its inverse.
* `SymplecticGeometry.Floer.toContinuousLinearMap_loopChartAlmostComplexStructure_of_isInvertible`:
  as an operator, it is then `(d κ_t (y))⁻¹ ∘ J₀ ∘ d κ_t (y)`.
* `SymplecticGeometry.Floer.loopChartAlmostComplexStructure_add_one`: it has period one in `t`
  when `κ` has.
* `SymplecticGeometry.Floer.contDiffOn_loopChartAlmostComplexStructure`: it is smooth in
  `(t, y)` on `univ ×ˢ ball 0 ρ` when `κ` is smooth there with invertible differentials `d κ_t`.

The smoothness is read near each point `p₀` in the chart at `α = κ p₀`: there the structure is
`A⁻¹ ∘ J_α ∘ A`, where `J_α` is `J₀` in the chart, smooth by Tau Ceti's
`TauCeti.Floer.contDiffOn_almostComplexInChartAt_const`, and `A` is `d κ_t (y)` in the tangent
coordinates at `α`, smooth by the library's
`ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv` and invertible, so that its inverse is
smooth by Mathlib's `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Set Function Filter Topology Metric TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open scoped Classical in
/-- The almost complex structure `J₀` pulled back along `κ t` at `y`: where the differential
`d κ_t (y) : F → T_{κ (t, y)} M` is invertible, the structure `(d κ_t (y))⁻¹ ∘ J₀ ∘ d κ_t (y)` on
`F`, the transport of `J₀` at `κ (t, y)` along `(d κ_t (y))⁻¹`; elsewhere, multiplication by
`Complex.I`, a value that only makes the function total. -/
noncomputable def loopChartAlmostComplexStructure (J₀ : SmoothAlmostComplexStructure I M)
    (κ : ℝ × F → M) (t : ℝ) (y : F) : AlmostComplexStructure F :=
  if h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible then
    (J₀.almostComplexStructureAt (κ (t, y))).transport
      h.toContinuousLinearEquiv.toLinearEquiv.symm
  else AlmostComplexStructure.ofComplexModule F

open scoped Classical in
/-- The body of `loopChartAlmostComplexStructure`. -/
theorem loopChartAlmostComplexStructure_def (J₀ : SmoothAlmostComplexStructure I M)
    (κ : ℝ × F → M) (t : ℝ) (y : F) :
    loopChartAlmostComplexStructure I J₀ κ t y =
      if h : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible then
        (J₀.almostComplexStructureAt (κ (t, y))).transport
          h.toContinuousLinearEquiv.toLinearEquiv.symm
      else AlmostComplexStructure.ofComplexModule F :=
  (rfl)

variable {I}

/-- Where `d κ_t (y)` is invertible, the pulled-back structure is the transport of `J₀` at
`κ (t, y)` along the inverse of `d κ_t (y)`, for any proof of invertibility. -/
theorem loopChartAlmostComplexStructure_of_isInvertible (J₀ : SmoothAlmostComplexStructure I M)
    {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    loopChartAlmostComplexStructure I J₀ κ t y =
      -- stated on `TangentSpace 𝓘(ℝ, F) y`, the type that the conclusion of
      -- `exists_loopChart_floer_of_tendsto_orbit_atTop` gives this structure
      ((J₀.almostComplexStructureAt (κ (t, y))).transport
        hinv.toContinuousLinearEquiv.toLinearEquiv.symm :
        AlmostComplexStructure (TangentSpace 𝓘(ℝ, F) y)) := by
  rw [loopChartAlmostComplexStructure_def]
  exact dite_eq_left_of_eq_true (eq_true hinv)

/-- If `κ` has period one in `t`, so has the pulled-back structure. -/
theorem loopChartAlmostComplexStructure_add_one (J₀ : SmoothAlmostComplexStructure I M)
    {κ : ℝ × F → M} (hκper : ∀ t y, κ (t + 1, y) = κ (t, y)) (t : ℝ) (y : F) :
    loopChartAlmostComplexStructure I J₀ κ (t + 1) y =
      loopChartAlmostComplexStructure I J₀ κ t y := by
  have h : (fun y ↦ κ (t + 1, y)) = fun y ↦ κ (t, y) := funext (hκper t)
  rw [loopChartAlmostComplexStructure_def, loopChartAlmostComplexStructure_def, h, hκper]

/-- Where `d κ_t (y)` is invertible, the pulled-back structure, as an operator on `F`, is
`(d κ_t (y))⁻¹ ∘ J₀ ∘ d κ_t (y)`. -/
theorem toContinuousLinearMap_loopChartAlmostComplexStructure_of_isInvertible
    [FiniteDimensional ℂ F] (J₀ : SmoothAlmostComplexStructure I M)
    {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap =
      ((mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse ∘L
        J₀.toEndomorphism (κ (t, y)) ∘L mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] F) := by
  ext v
  rw [loopChartAlmostComplexStructure_of_isInvertible J₀ hinv, LinearMap.coe_toContinuousLinearMap']
  refine (AlmostComplexStructure.transport_apply (W := F) _ _ v).trans ?_
  have h1 (w : F) : hinv.toContinuousLinearEquiv.toLinearEquiv.symm.symm w =
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y w :=
    hinv.toContinuousLinearEquiv_apply w
  have h2 (w : E) : hinv.toContinuousLinearEquiv.toLinearEquiv.symm w =
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse w :=
    hinv.toContinuousLinearEquiv_symm_apply w
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  exact (h2 _).trans (congrArg (fun w ↦ (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse
    (J₀.toEndomorphism (κ (t, y)) w)) (h1 v))

variable [FiniteDimensional ℂ F] [FiniteDimensional ℝ E]

/-- **The pulled-back structure is smooth.** If `κ` is smooth on `univ ×ˢ ball 0 ρ` and each
differential `d κ_t (y)` with `y` in the ball is invertible, then the structure `J₀` pulled back
along `κ t` at `y`, as an operator on `F`, is smooth in `(t, y)` on `univ ×ˢ ball 0 ρ`. -/
theorem contDiffOn_loopChartAlmostComplexStructure (J₀ : SmoothAlmostComplexStructure I M)
    {κ : ℝ × F → M} {ρ : ℝ}
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ ball 0 ρ))
    (hinv : ∀ t, ∀ y ∈ ball (0 : F) ρ, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × F ↦
        (loopChartAlmostComplexStructure I J₀ κ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (univ ×ˢ ball 0 ρ) := by
  set S := univ ×ˢ ball (0 : F) ρ
  have hS : IsOpen S := isOpen_univ.prod isOpen_ball
  have hκ' : ContMDiffOn 𝓘(ℝ, ℝ × F) I (⊤ : ℕ∞) κ S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact hκ
  -- the derivative of `κ t` is that of `κ` along the second factor
  have hpart : ∀ p ∈ S, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (p.1, y)) p.2 =
      mfderiv 𝓘(ℝ, ℝ × F) I κ p ∘L ContinuousLinearMap.inr ℝ ℝ F := by
    intro p hp
    have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I κ (p.1, p.2) :=
      (hκ.contMDiffAt (hS.mem_nhds hp)).mdifferentiableAt (by simp)
    ext w
    rw [← mfderiv_prod_modelWithCornersSelf_source]
    exact (hd.mfderiv_apply_zero_mk w).symm
  intro p₀ hp₀
  refine ContDiffAt.contDiffWithinAt ?_
  set α := κ p₀
  set e := trivializationAt E (TangentSpace I) α
  have hκc : ContinuousAt κ p₀ := (hκ.contMDiffAt (hS.mem_nhds hp₀)).continuousAt
  have hbase : ∀ᶠ p in 𝓝 p₀, κ p ∈ e.baseSet :=
    hκc.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ α))
  -- the derivative of `κ t`, read in the trivialization at `α`, is smooth
  set A : ℝ × F → F →L[ℝ] E := fun p ↦
    e.continuousLinearMapAt ℝ (κ p) ∘L mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (p.1, y)) p.2
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) A p₀ := by
    have h := hκ'.contDiffOn_continuousLinearMapAt_comp_mfderiv (m := (⊤ : ℕ∞)) (by simp) hS e
    refine ((h.contDiffAt (inter_mem (hS.mem_nhds hp₀) hbase)).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℝ F))).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hp₀] with p hp
    simp only [A, hpart p hp]
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hD₀ := hinv p₀.1 p₀.2 hp₀.2
  have hΦ (b : M) (hb : b ∈ e.baseSet) : (e.continuousLinearMapAt ℝ b).IsInvertible :=
    ⟨e.continuousLinearEquivAt ℝ b hb, e.coe_continuousLinearEquivAt_eq' hb⟩
  have hAinv : (A p₀).IsInvertible := (hΦ α (mem_baseSet_trivializationAt E _ α)).comp hD₀
  -- the structure `J₀` read in the chart at `α` along `κ` is smooth
  have hsrc : ∀ᶠ p in 𝓝 p₀, κ p ∈ (extChartAt I α).source :=
    hκc.eventually ((isOpen_extChartAt_source α).mem_nhds (mem_extChartAt_source α))
  set g : ℝ × F → E := fun p ↦ extChartAt I α (κ p)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g p₀ :=
    contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_extChartAt.comp p₀ (hκ'.contMDiffAt (hS.mem_nhds hp₀)))
  set Jc : ℝ × F → E →L[ℝ] E := fun p ↦ TauCeti.Floer.almostComplexInChartAt I α
    (fun (_ : ℝ × F) ↦ J₀.almostComplexStructureAt) (p, g p)
  have hJc : ContDiffAt ℝ (⊤ : ℕ∞) Jc p₀ := by
    have h := TauCeti.Floer.contDiffOn_almostComplexInChartAt_const J₀ α (Q := ℝ × F) (n := ⊤)
    have hpg : ContDiffAt ℝ (⊤ : ℕ∞) (fun p ↦ (p, g p)) p₀ := contDiffAt_id.prodMk hg
    refine ((h (p₀, g p₀) ⟨mem_univ _, (extChartAt I α).map_source (mem_extChartAt_source α)⟩).comp
      p₀ hpg.contDiffWithinAt (s := {p | κ p ∈ (extChartAt I α).source}) ?_).contDiffAt hsrc
    exact fun p hp ↦ ⟨mem_univ _, (extChartAt I α).map_source hp⟩
  -- near `p₀`, the pulled-back structure is `A⁻¹ ∘ Jc ∘ A`
  refine ((hAinv.contDiffAt_map_inverse.comp p₀ hA).clm_comp
    (hJc.clm_comp hA)).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hp₀, hbase, hsrc] with p hp hpb hps
  have hD := hinv p.1 p.2 hp.2
  rw [toContinuousLinearMap_loopChartAlmostComplexStructure_of_isInvertible J₀ hD]
  ext v
  set D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (p.1, y)) p.2
  have hJc (w : E) : Jc p w = e.continuousLinearMapAt ℝ (κ p)
      (J₀.toEndomorphism (κ p) (e.symmL ℝ (κ p) w)) := by
    simp only [Jc, g]
    rw [TauCeti.Floer.almostComplexInChartAt_apply, (extChartAt I α).left_inv hps]
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe]
  have h1 (u : E) : e.symmL ℝ (κ p) (e.continuousLinearMapAt ℝ (κ p) u) = u :=
    e.symmL_continuousLinearMapAt hpb u
  have h2 (u : E) : (A p).inverse (e.continuousLinearMapAt ℝ (κ p) u) = D.inverse u :=
    (hΦ _ hpb).inverse_comp_apply_of_left.trans
      (congrArg D.inverse ((hΦ _ hpb).inverse_apply_self u))
  simp only [ContinuousLinearMap.comp_apply, comp_apply, hJc]
  exact ((h2 _).trans (congrArg (D.inverse ∘ J₀.toEndomorphism (κ p)) (h1 (D v)))).symm

end SymplecticGeometry.Floer

end
