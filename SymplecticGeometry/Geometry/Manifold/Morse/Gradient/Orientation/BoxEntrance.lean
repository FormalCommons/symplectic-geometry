/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable

/-!
# The stable coorientation read in a box chart

Let `c` be a nondegenerate critical point of a `C²` function `f`, `or` an orientation of
`unstableTangent g hf c`, and `B` a box chart at `c` that reads the stable set `W^s(c)` as
`range B.P` on a closed ball of radius `ρ`. Restricted to the open ball, `B.q` is a slice chart of
`W^s(c)` (`TauCeti.isSliceChart_restr_ball_range`), so it reads the normal spaces of `W^s(c)` as
`E ⧸ range B.P`; the unstable component of the splitting `B.addLEquiv.symm` vanishes on
`range B.P` and identifies that quotient with the unstable factor `B.unstable`
(`SymplecticGeometry.NegGradientBoxChart.quotientRangeEquivUnstable`).

Take a point `y₀ ∈ W^s(c)`, a time `s₁` after which the orbit of `y₀` stays in the open ball of
`B.q`, and a linear map `ι₀` from a real normed space `C` to the tangent space at `y₀` that,
followed by the quotient map, is an isomorphism onto the normal space of `W^s(c)` at `y₀`. This
file shows that `ι₀`, followed by the derivative of the time-`s₁` map read in `B` and by the
projection onto `B.unstable` along `B.stable`, is an isomorphism from `C` onto `B.unstable`, and
that it carries the orientation of `C` given by `stableCoorientation g hf hc or` to the
orientation of `B.unstable` given by `or`. This is the orientation at the entrance of a box chart
from which tangent spaces are followed through the box (`Orientation/BoxTransit.lean`).

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.quotientRangeEquivUnstable`: the linear equivalence
  `E ⧸ range B.P ≃ₗ[ℝ] B.unstable` induced by the unstable component of `B.addLEquiv.symm`.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`:
  the reading of the stable coorientation in the box chart, as above.

The proof carries the coorientation from `y₀` to `φ_{s₁} y₀` with
`SymplecticGeometry.stableCoorientation_negGradientFlow`, reads it there in the restricted chart
as `or` read at `r` with `SymplecticGeometry.map_stableCoorientation_eq_of_forall_norm_lt`, and
checks that the composite of the maps of quotients is the projected derivative. This reading of
the normal spaces of the stable manifold on the local stable disc is the entrance step of the
λ-lemma ([PalisdeMelo1982], Chapter 2, §7).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The quotient by the stable factor of a box chart is its unstable factor.** The linear
equivalence from `E ⧸ range B.P` onto the unstable subspace `B.unstable` that sends the class of
`v` to the unstable component of `B.addLEquiv.symm v`, the reading of `v - B.P v`
(`NegGradientBoxChart.quotientRangeEquivUnstable_mk`). -/
noncomputable def quotientRangeEquivUnstable :
    (E ⧸ LinearMap.range (B.P : E →ₗ[ℝ] E)) ≃ₗ[ℝ] B.unstable :=
  (Submodule.quotientEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P)).trans
      B.unstableEquivKer.symm.toLinearEquiv

theorem quotientRangeEquivUnstable_def :
    B.quotientRangeEquivUnstable = (Submodule.quotientEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P)).trans
        B.unstableEquivKer.symm.toLinearEquiv :=
  (rfl)

/-- `NegGradientBoxChart.quotientRangeEquivUnstable` sends the class of `v` to the unstable
component of `B.addLEquiv.symm v`. -/
@[simp]
theorem quotientRangeEquivUnstable_mk (v : E) :
    B.quotientRangeEquivUnstable (Submodule.Quotient.mk v) = (B.addLEquiv.symm v).2 := by
  have hv : (Submodule.Quotient.mk v : E ⧸ LinearMap.range (B.P : E →ₗ[ℝ] E)) =
      Submodule.Quotient.mk (v - B.P v) := by
    rw [eq_comm, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    exact LinearMap.mem_range_self _ v
  rw [quotientRangeEquivUnstable_def, LinearEquiv.trans_apply, hv, addLEquiv_symm_apply]
  exact congrArg B.unstableEquivKer.symm
    (Submodule.quotientEquivOfIsCompl_apply_mk_right _
      ⟨v - B.P v, ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P v⟩)

variable (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)

/-- **A box chart reads the stable coorientation carried to the local stable disc as the given
orientation.** Let `B` be a box chart at a nondegenerate critical point `c`, `or` an orientation of
`unstableTangent g hf c`, and `ρ` a radius such that a point `w` of the closed ball of radius `ρ`
is read from the stable set `W^s(c)` exactly when `w ∈ range B.P`. Let `y₀ ∈ W^s(c)` and `s₁` a
time such that `φ t (φ s₁ y₀)` lies in the source of `B.q` with reading in the open ball of radius
`ρ` for every `t ≥ 0`, `φ` being the negative gradient flow. Let `ι₀` be a continuous linear map
from a real normed space `C` to the tangent space at `y₀` that, followed by the quotient map onto
the normal space of `W^s(c)` at `y₀`, is a linear equivalence, and `oC` an orientation of `C` that
this equivalence carries to `stableCoorientation g hf hc or` at `y₀`.

Then the composite of `ι₀`, the derivative of `φ s₁` at `y₀`, the derivative of `B.q` at
`φ s₁ y₀`, `B.addLEquiv.symm` and the projection onto `B.unstable` is a continuous linear
equivalence `F`, and `F` carries `oC` to the image of `or` under
`unstableTangentEquivQuotientStable`, the reading in the box chart, restricted to the open ball,
at `c` (`TauCeti.IsSliceChart.mfderivQuotientEquiv`) and
`NegGradientBoxChart.quotientRangeEquivUnstable`. -/
theorem exists_continuousLinearEquiv_eq_and_orientation_map_eq
    (or : Orientation ℝ (unstableTangent g hf c) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f c)))
    {ρ : ℝ} (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hs₁ : ∀ t, 0 ≤ t → negGradientFlow g hf t (negGradientFlow g hf s₁ y₀) ∈ B.q.source ∧
      ‖B.q (negGradientFlow g hf t (negGradientFlow g hf s₁ y₀))‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    (oC : Orientation ℝ C (Fin (manifoldMorseIndex 𝓘(ℝ, E) f c)))
    (hoC : oC.map _ (LinearEquiv.ofBijective _ hι₀) = stableCoorientation g hf hc or hy₀) :
    ∃ F : C ≃L[ℝ] B.unstable,
      (F : C →L[ℝ] B.unstable) = ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
        (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ ∘L ι₀ ∧
      oC.map _ F.toLinearEquiv =
        ((or.map _ (unstableTangentEquivQuotientStable g hf hc)).map _
          ((isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
            ).mfderivQuotientEquiv one_ne_zero
            (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
              (B.q.isOpen_inter_preimage isOpen_ball))
            (Submodule.isClosed_of_finiteDimensional _)
            ((B.q.mem_restr_inter_preimage_source isOpen_ball).2
              ⟨B.mem_source, by
                rw [B.apply_self]
                exact mem_ball_self ((norm_nonneg _).trans_lt (hs₁ 0 le_rfl).2)⟩)
            (self_mem_stableSet_negGradientFlow g hf hc.mem_criticalPoints))).map _
          B.quotientRangeEquivUnstable := by
  have hS' := Flow.isInvariant_stableSet (negGradientFlow g hf) c
  have hφ := contMDiff_negGradientFlow_apply g hf le_rfl hf
  have hx₁ := hS' s₁ hy₀
  have hslice := isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
  have he := restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
    (B.q.isOpen_inter_preimage (isOpen_ball (x := (0 : E)) (ε := ρ)))
  have hx₁e : negGradientFlow g hf s₁ y₀ ∈ (B.q.restr (B.q.source ∩ B.q ⁻¹' ball 0 ρ)).source :=
    (B.q.mem_restr_inter_preimage_source isOpen_ball).2 <| by
      simpa only [Flow.map_zero_apply, mem_ball_zero_iff] using hs₁ 0 le_rfl
  -- The chain of linear equivalences through the normal spaces.
  let N₁ := Flow.mfderivQuotientEquiv _ hφ one_ne_zero hS' s₁ (y := y₀) rfl
  let N₂ := hslice.mfderivQuotientEquiv one_ne_zero he (Submodule.isClosed_of_finiteDimensional _)
    hx₁e hx₁
  let T : C ≃ₗ[ℝ] B.unstable :=
    (((LinearEquiv.ofBijective _ hι₀).trans N₁).trans N₂).trans B.quotientRangeEquivUnstable
  have : FiniteDimensional ℝ C := T.symm.finiteDimensional
  have hT (v : C) : T v = (B.addLEquiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q
      (negGradientFlow g hf s₁ y₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀
        (ι₀ v)))).2 := by
    have h₁ := Flow.mfderivQuotientEquiv_mk hφ one_ne_zero hS' s₁ (y := y₀) rfl (ι₀ v)
    have h₂ := hslice.mfderivQuotientEquiv_mk one_ne_zero he
      (Submodule.isClosed_of_finiteDimensional _) hx₁e hx₁
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ (ι₀ v))
    calc T v = B.quotientRangeEquivUnstable (N₂ (N₁ (Submodule.Quotient.mk (ι₀ v)))) := rfl
      _ = B.quotientRangeEquivUnstable (Submodule.Quotient.mk
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q.restr (B.q.source ∩ B.q ⁻¹' ball 0 ρ))
            (negGradientFlow g hf s₁ y₀)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ (ι₀ v)))) := by
        rw [h₁]
        -- `h₂` states its target as a quotient of `E`, the goal as one of the tangent space; the
        -- two are the same type by definition, so `rw` fails where `exact` succeeds.
        exact congrArg _ h₂
      _ = _ := (B.quotientRangeEquivUnstable_mk _).trans (by rw [OpenPartialHomeomorph.restr_apply])
  refine ⟨T.toContinuousLinearEquiv, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv', hT]
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` and `simp` do not
    -- see as `E`; the two sides agree by unfolding the composition.
    rfl
  · rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]
    simp only [T, Orientation.map_trans]
    rw [hoC, stableCoorientation_negGradientFlow g hf hc or hy₀ s₁,
      map_stableCoorientation_eq_of_forall_norm_lt hc or B.mem_maximalAtlas_one hS B.mem_source
        B.apply_self hx₁ hs₁]

end NegGradientBoxChart

end SymplecticGeometry

end
