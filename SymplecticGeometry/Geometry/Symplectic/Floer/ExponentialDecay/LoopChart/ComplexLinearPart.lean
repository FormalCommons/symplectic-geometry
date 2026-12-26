/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart.Structure
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# Complex-linear parts for the structure pulled back along a family of charts

Let `J₀` be a smooth almost complex structure on `M`, `κ : ℝ × F → M` a family of maps from a
complex vector space, and `J'_t (y) = Floer.loopChartAlmostComplexStructure I J₀ κ t y` the
structure `J₀` pulled back along `κ t` at `y` (`LoopChart/Structure.lean`). For a real-linear
`B : F → F`, take its complex-linear part `C` from multiplication by `Complex.I` to `J'_t (y)`
(`TauCeti.complexLinearPartContinuousLinearMap`) and push it forward by `D = d κ_t (y)`. Where
`D` is invertible, `D` is complex linear from `J'_t (y)` to `J₀` at `κ (t, y)`, so `D ∘ C` is the
`J₀`-linear part `½ (D ∘ B - J₀ ∘ D ∘ B ∘ i)` of the frame `D ∘ B`. This file proves that, and
that the result is complex linear for `J₀`; and that for families `p : X → ℝ × F` and
`B : X → (F →L[ℝ] F)`, smooth on an open set that `p` sends to points where `κ` is smooth with
invertible differentials, `x ↦ (κ (p x), D x (C x w))` is smooth into the tangent bundle.

Such frames, with `B` the pull-back by `d κ_t` of a frame along a Floer cylinder, change that
frame near an end into a smooth function of `t` and of the point of the cylinder read in the
chart.

## Main results

* `SymplecticGeometry.Floer.mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart`: the
  push-forward of the complex-linear part is the `J₀`-linear part of the pushed-forward frame,
  as Tau Ceti's complex-linear part, and
  `mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_eq_inv_two_smul`, written out as
  `½ (D ∘ B - J₀ ∘ D ∘ B ∘ i)`.
* `mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_apply_I_smul`, in that namespace:
  it carries multiplication by `Complex.I` to `J₀`.
* `SymplecticGeometry.Floer.contMDiffOn_mfderiv_comp_complexLinearPartContinuousLinearMap`: it is
  smooth into the tangent bundle on each vector.

The smoothness is `ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_smulIEquiv` for the
map `κ ∘ p` and the frame `D ∘ B`. That frame is smooth in tangent coordinates by Mathlib's
`ContMDiffAt.mfderiv`, applied on `ℝ × F` to `κ` along the second factor, and the library's
`ContMDiffAt.inTangentCoordinates_clm_comp`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §2.2, for complex-linear parts.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (trivializations along
  Floer cylinders).
-/

public section

open Set Function Filter Topology TauCeti Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Where `D = d κ_t (y)` is invertible, `D` is complex linear from the pulled-back structure
`J'_t (y)` to `J₀` at `κ (t, y)`, so that pushing forward by `D` the complex-linear part of
`B : F → F` from `Complex.I` to `J'_t (y)` gives the complex-linear part of `D ∘ B` from
`Complex.I` to `J₀` at `κ (t, y)`. -/
theorem mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart
    (J₀ : SmoothAlmostComplexStructure I M) {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) (B : F →L[ℝ] F) :
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y : F →L[ℝ] E) ∘L
        complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap B =
      complexLinearPartContinuousLinearMap (W := E) (Complex.smulIEquiv F : F →L[ℝ] F)
        (J₀.toEndomorphism (κ (t, y))) (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y ∘L B) := by
  rw [toContinuousLinearMap_loopChartAlmostComplexStructure_of_isInvertible J₀ hinv]
  exact comp_complexLinearPartContinuousLinearMap_inverse_comp_comp (W := F) (U := E) hinv B

/-- Where `D = d κ_t (y)` is invertible, pushing forward by `D` the complex-linear part of
`B : F → F` from `Complex.I` to the pulled-back structure `J'_t (y)` gives
`½ (D ∘ B - J₀ ∘ D ∘ B ∘ i)`, with `J₀` at `κ (t, y)` and `i` multiplication by `Complex.I`. -/
theorem mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_eq_inv_two_smul
    (J₀ : SmoothAlmostComplexStructure I M) {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) (B : F →L[ℝ] F) :
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y ∘L
        complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap B =
      (2⁻¹ : ℝ) • (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y ∘L B -
        (J₀.toEndomorphism (κ (t, y)) ∘L mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y ∘L B) ∘L
          (Complex.smulIEquiv F : F →L[ℝ] F)) :=
  (mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart J₀ hinv B).trans
    (complexLinearPartContinuousLinearMap_apply_eq_smul_sub (W := E) _ _ _)

/-- Where `D = d κ_t (y)` is invertible, pushing forward by `D` the complex-linear part of
`B : F → F` from `Complex.I` to the pulled-back structure `J'_t (y)` gives a map that carries
multiplication by `Complex.I` to `J₀` at `κ (t, y)`. -/
theorem mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_apply_I_smul
    (J₀ : SmoothAlmostComplexStructure I M) {κ : ℝ × F → M} {t : ℝ} {y : F}
    (hinv : (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible) (B : F →L[ℝ] F) (v : F) :
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y
        (complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap B
          (Complex.I • v)) =
      J₀.toEndomorphism (κ (t, y)) (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y
        (complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ t y).toLinearMap.toContinuousLinearMap B v)) := by
  have h (u : F) := congrArg (fun G : F →L[ℝ] E ↦ G u)
    (mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart J₀ hinv B)
  have hc := (isComplexLinear_complexLinearPartContinuousLinearMap (W := E)
    (Complex.smulIEquiv_comp_smulIEquiv F) (J₀.square_neg (κ (t, y)))
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y ∘L B)).apply v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply] at hc
  exact (h _).trans (hc.trans (congrArg (fun u ↦ J₀.toEndomorphism (κ (t, y)) u) (h v).symm))

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

/-- **The pushed-forward complex-linear part is smooth into the tangent bundle.** Let `U ⊆ F` and
`W ⊆ X` be open, `κ` smooth on `univ ×ˢ U` with invertible differentials `d κ_t (y)` for `y ∈ U`,
and `p : X → ℝ × F` and `B : X → (F →L[ℝ] F)` smooth on `W`, with `p` sending `W` into
`univ ×ˢ U`. Write `(t, y) = p x`, `D x = d κ_t (y)` and `C x` for the complex-linear part of
`B x` from `Complex.I` to the pulled-back structure `J'_t (y)`. Then for each `w : F`, the map
`x ↦ (κ (p x), D x (C x w))` is smooth on `W` into the tangent bundle of `M`. -/
theorem contMDiffOn_mfderiv_comp_complexLinearPartContinuousLinearMap
    (J₀ : SmoothAlmostComplexStructure I M) {κ : ℝ × F → M} {U : Set F} (hU : IsOpen U)
    (hκ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ U))
    (hinv : ∀ t, ∀ y ∈ U, (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible)
    {p : X → ℝ × F} {B : X → F →L[ℝ] F} {W : Set X} (hW : IsOpen W)
    (hp : ContMDiffOn IX 𝓘(ℝ, ℝ × F) ∞ p W) (hpW : MapsTo p W (univ ×ˢ U))
    (hB : ContMDiffOn IX 𝓘(ℝ, F →L[ℝ] F) ∞ B W) (w : F) :
    ContMDiffOn IX I.tangent ∞ (fun x ↦ (⟨κ (p x),
      mfderiv 𝓘(ℝ, F) I (fun y ↦ κ ((p x).1, y)) (p x).2
        (complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ (p x).1 (p x).2).toLinearMap.toContinuousLinearMap
          (B x) w)⟩ : TangentBundle I M)) W := by
  intro x₀ hx₀
  have hWx := hW.mem_nhds hx₀
  have hpx₀ : ContMDiffAt IX 𝓘(ℝ, ℝ × F) ∞ p x₀ := hp.contMDiffAt hWx
  have hι : ContMDiffAt IX I ∞ (fun x ↦ κ (p x)) x₀ :=
    ((contMDiffOn_prod_modelWithCornersSelf_iff.1 hκ).contMDiffAt
      ((isOpen_univ.prod hU).mem_nhds (hpW hx₀))).comp x₀ hpx₀
  -- the frame `D x ∘ B x`, read in tangent coordinates at `x₀`, is smooth at `x₀`
  set D : ∀ x, F →L[ℝ] TangentSpace I (κ (p x)) := fun x ↦
    mfderiv 𝓘(ℝ, F) I (fun y ↦ κ ((p x).1, y)) (p x).2
  have hDB : ContMDiffAt IX 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) I (fun x ↦ (p x).2) (fun x ↦ κ (p x))
        (fun x ↦ D x ∘L B x) x₀) x₀ := by
    -- `D` is the differential of `κ` along the second factor, read on `ℝ × F`
    have hf : ContMDiffAt (𝓘(ℝ, ℝ × F).prod 𝓘(ℝ, F)) I ∞
        (uncurry fun (q : ℝ × F) (y : F) ↦ κ (q.1, y)) (p x₀, (p x₀).2) :=
      ((contMDiffOn_prod_modelWithCornersSelf_iff.1 hκ).contMDiffAt
        ((isOpen_univ.prod hU).mem_nhds (hpW hx₀))).comp (p x₀, (p x₀).2)
          (contMDiffAt_prod_prod_modelWithCornersSelf_iff.1
            (contMDiffAt_fst.fst.prodMk_space contMDiffAt_snd))
    have hD := ContMDiffAt.mfderiv (fun (q : ℝ × F) (y : F) ↦ κ (q.1, y)) Prod.snd hf
      (contDiff_snd.contMDiff.contMDiffAt) (m := ∞) (by simp)
    exact ContMDiffAt.inTangentCoordinates_clm_comp I (f := fun x ↦ (p x).2)
      (hD.comp x₀ hpx₀) (hB.contMDiffAt hWx)
  have hG := hι.inTangentCoordinates_inv_two_smul_sub_comp_smulIEquiv J₀ hDB
  -- on `W`, the pushed-forward complex-linear part is the `J₀`-linear part of `D ∘ B`
  have hG' : ContMDiffAt IX 𝓘(ℝ, F →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, F) I (fun x ↦ (p x).2) (fun x ↦ κ (p x))
        (fun x ↦ D x ∘L complexLinearPartContinuousLinearMap (Complex.smulIEquiv F : F →L[ℝ] F)
          (loopChartAlmostComplexStructure I J₀ κ (p x).1 (p x).2).toLinearMap.toContinuousLinearMap
          (B x)) x₀) x₀ := by
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [hWx] with x hx
    exact congrArg (ContinuousLinearMap.inCoordinates F (TangentSpace 𝓘(ℝ, F)) E (TangentSpace I)
      _ _ _ _) (mfderiv_comp_complexLinearPartContinuousLinearMap_loopChart_eq_inv_two_smul J₀
        (hinv _ _ (hpW hx).2) (B x))
  have hv : ContMDiffAt IX 𝓘(ℝ, F).tangent ∞
      (fun _ : X ↦ (⟨(0 : F), w⟩ : TangentBundle 𝓘(ℝ, F) F)) x₀ := contMDiffAt_const
  exact (ContMDiffAt.clm_apply_of_inCoordinates (F₁ := F) (F₂ := E)
    (E₁ := TangentSpace 𝓘(ℝ, F)) (E₂ := TangentSpace I) (b₁ := fun _ : X ↦ (0 : F))
    (b₂ := fun x ↦ κ (p x)) (v := fun _ ↦ w)
    (inTangentCoordinates_model_space_source (M := M) I _ (fun _ ↦ (0 : F)) _ _ x₀ ▸ hG') hv
    hι).contMDiffWithinAt

end SymplecticGeometry.Floer

end
