/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart.Structure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Topology.VectorBundle.Basic

/-!
# Frames along a map read in a family of charts, pulled back to the charts

Let `κ : ℝ × F → M` be a family of maps from a complex vector space `F` into a manifold `M`, such
as the periodic family of Darboux charts along an orbit of
`SymplecticGeometry.Floer.ThickenedTrajectory.exists_loopChart_cylinderMap_atTop`
(`Sobolev/EndDecay.lean`), and let `u : ℝ × ℝ → M` be a map that is read in these charts on an
open set `W`: `u (s, t) = κ (t, v (s, t))` there. A frame `Φ (s, t) : F → T_{u (s, t)} M` along `u`
is pulled back to `F` by the differentials `d κ_t (v (s, t))`, as
`B (s, t) = (d κ_t (v (s, t)))⁻¹ ∘ Φ (s, t)`. This file shows that `B` is smooth on `W` where `κ`
and `v` are smooth, the differentials are invertible and `Φ` is smooth into the tangent bundle on
each vector, and that `B (s, t)` is complex linear from multiplication by `Complex.I` to the
structure `SymplecticGeometry.Floer.loopChartAlmostComplexStructure` pulled back along `κ t` at
`v (s, t)` when `Φ (s, t)` is complex linear for the structure `J₀` at `u (s, t)`. Near the
positive end of a cylinder `W` is `Ioi a ×ˢ univ`, near the negative end `Iio a ×ˢ univ`.

## Main results

* `SymplecticGeometry.Floer.contDiffOn_inverse_mfderiv_comp`: the pulled-back
  frame is smooth on `W`.
* `SymplecticGeometry.Floer.inverse_mfderiv_comp_apply_I_smul`: it is complex linear for the
  pulled-back structure.

The smoothness is read near each point in the tangent coordinates at its image in `M`, as in
`SymplecticGeometry.Floer.contDiffOn_loopChartAlmostComplexStructure` (`LoopChart/Structure.lean`)
reads `d κ_t`: there `B` is `A⁻¹ ∘ P`, with `A` the reading of `d κ_t`, smooth by
`ContMDiffOn.contDiffAt_continuousLinearMapAt_comp_mfderiv_prodMk_right`, and `P` that of `Φ`,
smooth because each of its values on a vector is, by
`Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt`. The inverse is smooth by Mathlib's
`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2.
-/

public section

open Set Function Filter Topology Bundle TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **A frame pulled back to a family of charts is complex linear.** Let `d κ_t (y)` be invertible
and `Φ : F → T_x M` carry multiplication by `Complex.I` to the structure `J₀` at
`x = κ (t, y)`. Then `(d κ_t (y))⁻¹ ∘ Φ` carries multiplication by `Complex.I` to the structure
`J₀` pulled back along `κ t` at `y`. -/
theorem inverse_mfderiv_comp_apply_I_smul (J₀ : SmoothAlmostComplexStructure I M)
    {κ : ℝ × F → M} {t : ℝ} {y : F} {x : M} (hx : x = κ (t, y))
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) {Φ : F →L[ℝ] E}
    (hΦ : ∀ w, Φ (Complex.I • w) = J₀ x (Φ w)) (w : F) :
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse (Φ (Complex.I • w)) =
      loopChartAlmostComplexStructure I J₀ κ t y
        ((mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse (Φ w)) := by
  subst hx
  have h := congrArg (fun L : F →L[ℝ] F ↦ L ((mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse
    (Φ w))) (toContinuousLinearMap_loopChartAlmostComplexStructure_of_isInvertible J₀ hinv)
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [hΦ, h]
  -- `J₀ x v` is the `CoeFun` notation for `J₀.toEndomorphism x v`, and the right side applies
  -- the composition `D⁻¹ ∘ J₀ ∘ D` to `D⁻¹ (Φ w)`
  exact congrArg (fun x ↦ (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).inverse
    (J₀.toEndomorphism (κ (t, y)) x)) (hinv.self_apply_inverse (Φ w)).symm

/-- **A frame pulled back to a family of charts is smooth.** Let `U` be an open subset of `F`,
`κ : ℝ × F → M` smooth on `univ ×ˢ U` with invertible differentials `d κ_t (y)` for `y ∈ U`, and
`W` an open subset of `ℝ × ℝ` on which `v : ℝ × ℝ → F` is smooth with values in `U` and
`u (s, t) = κ (t, v (s, t))`. If `Φ` is a family of maps `F → T_{u z} M` that is smooth on `W`
into the tangent bundle on each vector, then `(d κ_t (v (s, t)))⁻¹ ∘ Φ (s, t)` is smooth on `W`
as a map into `F →L[ℝ] F`. -/
theorem contDiffOn_inverse_mfderiv_comp {κ : ℝ × F → M} {U : Set F}
    (hU : IsOpen U) (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {v : ℝ × ℝ → F} (hv : ContDiffOn ℝ ∞ v W)
    (hvU : MapsTo v W U) {u : ℝ × ℝ → M} (hu : ∀ z ∈ W, u z = κ (z.2, v z))
    {Φ : ℝ × ℝ → F →L[ℝ] E}
    (hΦ : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      (fun z ↦ (⟨u z, Φ z w⟩ : TangentBundle I M)) W) :
    ContDiffOn ℝ ∞ (fun z ↦
      ((mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)).inverse ∘L Φ z : F →L[ℝ] F)) W := by
  -- the smoothness of the reading of `d κ_t` below, to order `∞`, needs this instance
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  set q : ℝ × ℝ → ℝ × F := fun z ↦ (z.2, v z)
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) q z₀ :=
    contDiffAt_snd.prodMk (hv.contDiffAt (hW.mem_nhds hz₀))
  have hqS : q z₀ ∈ univ ×ˢ U := ⟨mem_univ _, hvU hz₀⟩
  set α := u z₀
  set e := trivializationAt E (TangentSpace I) α
  have huc : ContinuousAt u z₀ :=
    (contMDiffAt_totalSpace_iff.1 ((hΦ 0).contMDiffAt (hW.mem_nhds hz₀))).1.continuousAt
  have hbase : ∀ᶠ z in 𝓝 z₀, u z ∈ e.baseSet :=
    huc.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ α))
  have hαq : κ (q z₀) = α := (hu z₀ hz₀).symm
  -- the derivative of `κ t`, read in the trivialization at `α`, is smooth
  set A : ℝ × F → F →L[ℝ] E := fun p ↦
    e.continuousLinearMapAt ℝ (κ p) ∘L mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (p.1, y)) p.2
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) A (q z₀) :=
    hκ.contDiffAt_continuousLinearMapAt_comp_mfderiv_prodMk_right (m := (⊤ : ℕ∞)) (by simp)
      (isOpen_univ.prod hU) e hqS (hαq ▸ mem_baseSet_trivializationAt E _ α)
  have hAinv : (A (q z₀)).IsInvertible :=
    (e.isInvertible_continuousLinearMapAt (hαq ▸ mem_baseSet_trivializationAt E _ α)).comp
      (hinv _ _ (hvU hz₀))
  -- the frame, read in the trivialization at `α`, is smooth
  set P : ℝ × ℝ → F →L[ℝ] E := fun z ↦ e.continuousLinearMapAt ℝ (u z) ∘L Φ z
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) P z₀ :=
    Bundle.contDiffAt_continuousLinearMapAt_comp_of_contMDiffAt (F := E) (V := TangentSpace I)
      (x₀ := z₀) (f := u) (L := fun z ↦ (Φ z : F →L[ℝ] TangentSpace I (u z)))
      fun w ↦ (hΦ w).contMDiffAt (hW.mem_nhds hz₀)
  -- near `z₀`, the pulled-back frame is `A⁻¹ ∘ P`
  refine ((hAinv.contDiffAt_map_inverse.comp z₀ (hA.comp z₀ hq)).clm_comp
    hP).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hz₀, hbase] with z hz hzb
  ext w
  set D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (z.2, y)) (v z)
  have h2 (x : E) : (A (q z)).inverse (e.continuousLinearMapAt ℝ (u z) x) = D.inverse x := by
    have hA' : A (q z) = e.continuousLinearMapAt ℝ (u z) ∘L D := by
      simp only [A, q, D]
      exact congrArg (fun b ↦ e.continuousLinearMapAt ℝ b ∘L D) (hu z hz).symm
    rw [hA']
    exact e.inverse_continuousLinearMapAt_comp_apply' hzb D x
  simp only [ContinuousLinearMap.comp_apply, comp_apply, P]
  exact (h2 _).symm

end SymplecticGeometry.Floer

end
