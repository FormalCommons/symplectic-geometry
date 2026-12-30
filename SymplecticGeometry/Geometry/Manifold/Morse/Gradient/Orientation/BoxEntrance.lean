/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The stable coorientation read in a box chart

Let `c` be a nondegenerate critical point of a `C²` function `f`, `or` an orientation of
`unstableTangent g hf c`, and `B` a box chart at `c` that reads the stable set `W^s(c)` as
`range B.P` on a closed ball of radius `ρ`. Restricted to the open ball, `B.q` is a slice chart of
`W^s(c)` (`TauCeti.isSliceChart_restr_ball_range`), so it reads the normal spaces of `W^s(c)` as
`E ⧸ range B.P`; the unstable component of the splitting `B.addLEquiv.symm` vanishes on
`range B.P` and identifies that quotient with the unstable factor `B.unstable`
(`SymplecticGeometry.NegGradientBoxChart.quotientRangeEquivUnstable`, in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`).

Take a point `y₀ ∈ W^s(c)`, a time `s₁` after which the orbit of `y₀` stays in the open ball of
`B.q`, and a linear map `ι₀` from a real normed space `C` to the tangent space at `y₀` that,
followed by the quotient map, is an isomorphism onto the normal space of `W^s(c)` at `y₀`. This
file shows that `ι₀`, followed by the derivative of the time-`s₁` map read in `B` and by the
projection onto `B.unstable` along `B.stable`, is an isomorphism from `C` onto `B.unstable`, and
that it carries the orientation of `C` given by `stableCoorientation g hf hc or` to the
orientation of `B.unstable` given by `or`. This is the orientation at the entrance of a box chart
from which tangent spaces are followed through the box (`Orientation/BoxTransit.lean`).

The file then perturbs `y₀`: for points `yₙ → y₀` and maps `ιₙ` into the tangent spaces at `yₙ`
whose readings in a `C¹` chart tend to that of `ι₀`, the same composites map the ranges of `ιₙ`,
for large `n`, onto graphs `{(τₙ u, u)}` over `B.unstable` of linear maps `τₙ` with a limit, and
still carry the orientation of `C` to the one given by `or`. These are the graphs at the entrance
of the box that
`NegGradientBoxChart.exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`
follows through it.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`:
  the reading of the stable coorientation in the box chart, as above.
* `NegGradientBoxChart.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq`:
  the graphs over `B.unstable` and their orientations near `y₀`.

The proof carries the coorientation from `y₀` to `φ_{s₁} y₀` with
`SymplecticGeometry.stableCoorientation_negGradientFlow`, reads it there in the restricted chart
as `or` read at `c` with `SymplecticGeometry.map_stableCoorientation_eq_of_forall_norm_lt`, and
checks that the composite of the maps of quotients is the projected derivative. This reading of
the normal spaces of the stable manifold on the local stable disc is the entrance step of the
λ-lemma ([PalisdeMelo1982], Chapter 2, §7).

Near `y₀`, the derivatives of `B.q ∘ φ_{s₁}`, read through the chart at `yₙ`, tend to the one at
`y₀` (`ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart`), as in
`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq`.
The graphs then come from `ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto`,
and the orientation from Tau Ceti's `Orientation.eventually_map_eq_map_of_continuousAt`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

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


/-- **Near a point of the stable set, the bounded flow into a box chart carries complements of the
stable set to graphs over the unstable factor, with the unstable orientation.** Let `B`, `or`,
`ρ`, `y₀ ∈ W^s(c)`, `s₁`, `ι₀ : C →L[ℝ] T_{y₀}M` and `oC` be as in
`NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`: `ι₀` followed by
the quotient map is an isomorphism onto the normal space of `W^s(c)` at `y₀`, and `oC` is the
orientation of `C` that it carries to `stableCoorientation g hf hc or`. Let `yₙ → y₀`, and let
`ιₙ : C →L[ℝ] T_{yₙ}M` be continuous linear maps whose readings through the differential at `yₙ`
of a chart `e` of the maximal `C¹` atlas at `y₀` tend to the reading of `ι₀` at `y₀`.

Write `Dₙ` for the derivative of `φ s₁` at `yₙ` followed by the derivative of `B.q` at `φ s₁ yₙ`
and by `B.addLEquiv.symm`, a linear map from the tangent space at `yₙ` to
`B.stable × B.unstable`. Then there are linear maps `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`
such that, for large `n`, `Dₙ` maps the range of `ιₙ` onto the graph `{(τₙ u, u)}`, and the
composite of `ιₙ`, `Dₙ` and the projection onto `B.unstable` is a continuous linear equivalence
from `C` onto `B.unstable` that carries `oC` to the orientation of `B.unstable` given by `or`, as
in `NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`. The limit
`τₙ → τ₀` is taken for the norms that the metric `g` gives the tangent spaces. -/
theorem exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq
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
    (hoC : oC.map _ (LinearEquiv.ofBijective _ hι₀) = stableCoorientation g hf hc or hy₀)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e.source) {y : ℕ → M} (hy : Tendsto y atTop (𝓝 y₀))
    {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y₀ ∘L ι₀ : C →L[ℝ] E))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ τ : ℕ → B.unstable →L[ℝ] B.stable, ∃ τ₀ : B.unstable →L[ℝ] B.stable,
      Tendsto τ atTop (𝓝 τ₀) ∧ ∀ᶠ n in atTop,
        Submodule.map ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) :
                TangentSpace 𝓘(ℝ, E) (y n) →ₗ[ℝ] B.stable × B.unstable)
            (LinearMap.range (ι n : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (y n))) =
          LinearMap.range ((τ n).prod (.id ℝ B.unstable) :
            B.unstable →ₗ[ℝ] B.stable × B.unstable) ∧
        ∃ F : C ≃L[ℝ] B.unstable,
          (F : C →L[ℝ] B.unstable) = ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
            (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n ∧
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
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨F₀, hF₀, hoF₀⟩ :=
    B.exists_continuousLinearEquiv_eq_and_orientation_map_eq hc or hS hy₀ hs₁ ι₀ hι₀ oC hoC
  have : FiniteDimensional ℝ C := F₀.symm.toLinearEquiv.finiteDimensional
  have hx₁q : negGradientFlow g hf s₁ y₀ ∈ B.q.source := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).1
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf s₁) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf s₁
  -- The derivatives of `B.q ∘ φ s₁`, read through `e`, are continuous at `y₀`.
  have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (B.q ∘ negGradientFlow g hf s₁) y₀ :=
    ((contMDiffOn_of_mem_maximalAtlas B.mem_maximalAtlas_one).contMDiffAt
      (B.q.open_source.mem_nhds hx₁q)).comp y₀ hφs.contMDiffAt
  have hcomp : ∀ᶠ z in 𝓝 y₀, z ∈ e.source ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q ∘ negGradientFlow g hf s₁) z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ z) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) z := by
    filter_upwards [e.open_source.mem_nhds hy₀e,
      hφs.continuous.continuousAt.preimage_mem_nhds (B.q.open_source.mem_nhds hx₁q)] with z hze hz
    exact ⟨hze, mfderiv_comp z (((contMDiffOn_of_mem_maximalAtlas B.mem_maximalAtlas_one
      ).contMDiffAt (B.q.open_source.mem_nhds hz)).mdifferentiableAt one_ne_zero)
      (hφs.mdifferentiableAt one_ne_zero)⟩
  have hread {z : M} (hz : z ∈ e.source ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q ∘ negGradientFlow g hf s₁) z =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ z) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) z)
      (L : C →L[ℝ] TangentSpace 𝓘(ℝ, E) z) :
      ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q ∘ negGradientFlow g hf s₁) z ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z).inverse : E →L[ℝ] E) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z ∘L L : C →L[ℝ] E))) =
      (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ z) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) z ∘L L := by
    have hinv := (isInvertible_mfderiv_chart he hz.1).inverse_comp_self
    refine congrArg ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp ·)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv := congrArg (fun T ↦ T (L v)) hinv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
    -- The composites are stated on tangent spaces, which `rw` does not see as `E`; both sides
    -- unfold to the same application.
    exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q ∘ negGradientFlow g hf s₁) z) hv).trans
      (congrArg (fun T : TangentSpace 𝓘(ℝ, E) z →L[ℝ] E ↦ T (L v)) hz.2)
  set A : ℕ → C →L[ℝ] B.stable × B.unstable := fun n ↦
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n
  set A₀ : C →L[ℝ] B.stable × B.unstable :=
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ ∘L ι₀ with hA₀def
  have hA : Tendsto A atTop (𝓝 A₀) := by
    have hG := (hh.continuousAt_mfderiv_comp_inverse_mfderiv_chart he hy₀e).tendsto.comp hy
    have hM := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := C) (F := E) (G := E)).continuous.tendsto _
      |>.comp (hG.prodMk_nhds hι)
    have hlim := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := C) (F := E)
      (G := B.stable × B.unstable)).continuous.tendsto _ |>.comp
        ((tendsto_const_nhds (x := (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable))).prodMk_nhds
          hM)
    refine Tendsto.congr' ((hy.eventually hcomp).mono fun n hn ↦ hread hn (ι n)) ?_
    rw [hA₀def, ← hread hcomp.self_of_nhds ι₀]
    exact hlim
  have hsnd : ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L A₀ = F₀ := hF₀.symm
  obtain ⟨τ, hτ, hlim⟩ :=
    ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto hA hsnd
  -- The dimension of `C` is the Morse index, through `F₀` and the reading of `or` in the box.
  have hι' : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f c)) = Module.finrank ℝ C := by
    rw [card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf) hc]
    exact ((((unstableTangentEquivQuotientStable g hf hc).trans
      ((isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
        ).mfderivQuotientEquiv one_ne_zero
        (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
          (B.q.isOpen_inter_preimage isOpen_ball))
        (Submodule.isClosed_of_finiteDimensional _)
        ((B.q.mem_restr_inter_preimage_source isOpen_ball).2
          ⟨B.mem_source, by
            rw [B.apply_self]
            exact mem_ball_self ((norm_nonneg _).trans_lt (hs₁ 0 le_rfl).2)⟩)
        (self_mem_stableSet_negGradientFlow g hf hc.mem_criticalPoints))).trans
      B.quotientRangeEquivUnstable).finrank_eq).trans F₀.toLinearEquiv.finrank_eq.symm
  have hsndA : Tendsto (fun n ↦ ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L A n) atTop
      (𝓝 (F₀ : C →L[ℝ] B.unstable)) := by
    rw [← hsnd]
    exact (isBoundedBilinearMap_comp.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hA)
  refine ⟨τ, _, hlim, ?_⟩
  filter_upwards [hτ, hsndA.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨F₀, rfl⟩),
    hsndA.eventually (Orientation.eventually_map_eq_map_of_continuousAt hι' oC (L := id)
      (fun _ ↦ continuousAt_id) rfl)] with n hn ⟨F, hF⟩ hFo
  refine ⟨?_, F, hF, ?_⟩
  · rw [← LinearMap.range_comp]
    exact hn
  · rw [hFo F hF, hoF₀]

end NegGradientBoxChart

end SymplecticGeometry

end
