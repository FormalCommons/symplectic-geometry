/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold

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
`eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`
follows through it.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.unstableTangentEquivUnstable`: the linear equivalence
  from the unstable tangent space at `c` onto `B.unstable` through the normal space of `W^s(c)`
  at `c`, read in the restricted chart; `NegGradientBoxChart.unstableTangentEquivUnstable_apply`
  gives its values.
* `SymplecticGeometry.NegGradientBoxChart.stableNormalEquivUnstable`: the linear equivalence from
  the normal space of `W^s(c)` at `y₀` onto `B.unstable`, through the derivative of the time-`s₁`
  map and the restricted chart; `NegGradientBoxChart.stableNormalEquivUnstable_mk` gives its
  values.
* `SymplecticGeometry.NegGradientBoxChart.stableNormalEquivUnstableOfBijective`: the same
  equivalence precomposed with the bijection that `ι₀` gives onto the normal space, as a continuous
  linear equivalence from `C`; `NegGradientBoxChart.coe_stableNormalEquivUnstableOfBijective` says
  that it is the projected composite at `y₀`.
* `NegGradientBoxChart.tendsto_snd_comp_addLEquiv_symm_comp_mfderiv_comp`: near `y₀`, the
  projected composites tend to it.
* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`:
  the reading of the stable coorientation in the box chart, as above.
* `NegGradientBoxChart.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq`:
  the graphs over `B.unstable` and their orientations near `y₀`.
* `NegGradientBoxChart.exists_eventually_norm_le_mul_norm_snd_comp`: near `y₀`, the projected
  composites onto `B.unstable` are bounded below by one constant.

The proof carries the coorientation from `y₀` to `φ_{s₁} y₀` with
`SymplecticGeometry.stableCoorientation_negGradientFlow`, reads it there in the restricted chart
as `or` read at `c` with `SymplecticGeometry.map_stableCoorientation_eq_of_forall_norm_lt`, and
checks that the composite of the maps of quotients is the projected derivative. This reading of
the normal spaces of the stable manifold on the local stable disc is the entrance step of the
λ-lemma ([PalisdeMelo1982], Chapter 2, §7).

Since `B.q ∘ φ_{s₁}` is `C¹` near `y₀`, the composites `d(B.q) ∘ dφ_{s₁} ∘ ιₙ` at `yₙ` tend to
the one at `y₀`
(`ContMDiffAt.tendsto_mfderiv_comp_mfderiv_comp_of_tendsto_mfderiv_chart_comp`), as in
`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`.
The graphs then come from `ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto`,
and the orientation from
`Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto`. Since their limit is
invertible, the projected composites are bounded below by one constant for large `n`
(`Filter.Tendsto.eventually_norm_le_mul_norm_apply_of_continuousLinearEquiv`).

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

/-- **The entrance reading of the unstable tangent space in a box chart.** Let `B` be a box chart
at a nondegenerate critical point `c`, and `ρ > 0` a radius such that a point `w` of the closed
ball of radius `ρ` is read from the stable set `W^s(c)` exactly when `w ∈ range B.P`. This is the
linear equivalence from `unstableTangent g hf c` onto `B.unstable` through the normal space of
`W^s(c)` at `c`, read as `E ⧸ range B.P` in `B.q` restricted to the open ball of radius `ρ`
(`unstableTangentEquivQuotientRange`), followed by
`NegGradientBoxChart.quotientRangeEquivUnstable`. It sends `v` to the `B.unstable` component of
`B.addLEquiv.symm (d(B.q)_c v)` (`NegGradientBoxChart.unstableTangentEquivUnstable_apply`). -/
noncomputable def unstableTangentEquivUnstable {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P)) :
    unstableTangent g hf c ≃ₗ[ℝ] B.unstable :=
  (unstableTangentEquivQuotientRange hc B.mem_maximalAtlas_one hρ hS B.mem_source
    B.apply_self).trans B.quotientRangeEquivUnstable

theorem unstableTangentEquivUnstable_def {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P)) :
    B.unstableTangentEquivUnstable hc hρ hS =
      (unstableTangentEquivQuotientRange hc B.mem_maximalAtlas_one hρ hS B.mem_source
        B.apply_self).trans B.quotientRangeEquivUnstable :=
  (rfl)

/-- `NegGradientBoxChart.unstableTangentEquivUnstable` sends a vector `v` of the unstable tangent
space at `c` to the `B.unstable` component of `B.addLEquiv.symm` applied to the differential of
`B.q` at `c` on `v`. -/
@[simp]
theorem unstableTangentEquivUnstable_apply {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    (v : unstableTangent g hf c) :
    B.unstableTangentEquivUnstable hc hρ hS v =
      (B.addLEquiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q c (v : TangentSpace 𝓘(ℝ, E) c))).2 := by
  rw [unstableTangentEquivUnstable_def, LinearEquiv.trans_apply,
    unstableTangentEquivQuotientRange_apply]
  -- The value of the differential lies in the tangent space at `B.q c`, the same type as `E` by
  -- definition; `rw [quotientRangeEquivUnstable_mk]` cannot see through this, `exact` can.
  exact B.quotientRangeEquivUnstable_mk _

/-- **The normal space of the stable set at a point, read at the entrance of a box chart.** Let
`ρ` be a radius such that a point `w` of the closed ball of radius `ρ` is read from the stable set
`W^s(c)` exactly when `w ∈ range B.P`, `y₀ ∈ W^s(c)`, and `s₁` a time such that `φ s₁ y₀` lies in
the source of `B.q` with reading in the open ball of radius `ρ`, `φ` being the negative gradient
flow. This is the linear equivalence from the normal space of `W^s(c)` at `y₀` onto `B.unstable`
given by the derivative of `φ s₁` on normal spaces (`Flow.mfderivQuotientEquiv`), the reading of
the normal space at `φ s₁ y₀` in `B.q` restricted to the open ball of radius `ρ`, and
`NegGradientBoxChart.quotientRangeEquivUnstable`. It sends the class of `w` to the `B.unstable`
component of `B.addLEquiv.symm (d(B.q) (dφ_{s₁} w))`
(`NegGradientBoxChart.stableNormalEquivUnstable_mk`). -/
noncomputable def stableNormalEquivUnstable {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ) :
    (TangentSpace 𝓘(ℝ, E) y₀ ⧸ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)) ≃ₗ[ℝ] B.unstable :=
  ((Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
      (Flow.isInvariant_stableSet _ c) s₁ rfl).trans
    ((isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
      ).mfderivQuotientEquiv one_ne_zero (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
        (B.q.isOpen_inter_preimage isOpen_ball)) (Submodule.isClosed_of_finiteDimensional _)
      ((B.q.mem_restr_inter_preimage_source isOpen_ball).2 ⟨hx₁, mem_ball_zero_iff.2 hx₁ρ⟩)
      (Flow.isInvariant_stableSet _ c s₁ hy₀))).trans B.quotientRangeEquivUnstable

theorem stableNormalEquivUnstable_def {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ) :
    B.stableNormalEquivUnstable hS hy₀ hx₁ hx₁ρ =
      ((Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
          (Flow.isInvariant_stableSet _ c) s₁ rfl).trans
        ((isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
          ).mfderivQuotientEquiv one_ne_zero (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
            (B.q.isOpen_inter_preimage isOpen_ball)) (Submodule.isClosed_of_finiteDimensional _)
          ((B.q.mem_restr_inter_preimage_source isOpen_ball).2 ⟨hx₁, mem_ball_zero_iff.2 hx₁ρ⟩)
          (Flow.isInvariant_stableSet _ c s₁ hy₀))).trans B.quotientRangeEquivUnstable :=
  (rfl)

/-- `NegGradientBoxChart.stableNormalEquivUnstable` sends the class of a tangent vector `w` at
`y₀` to the `B.unstable` component of `B.addLEquiv.symm` applied to the differential of `B.q` at
`φ s₁ y₀` on the differential of `φ s₁` at `y₀` on `w`. -/
@[simp]
theorem stableNormalEquivUnstable_mk {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    (w : TangentSpace 𝓘(ℝ, E) y₀) :
    B.stableNormalEquivUnstable hS hy₀ hx₁ hx₁ρ (Submodule.Quotient.mk w) =
      (B.addLEquiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ w))).2 := by
  have h₁ := Flow.mfderivQuotientEquiv_mk (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ c) s₁ (y := y₀) rfl w
  have h₂ := (isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
    ).mfderivQuotientEquiv_mk one_ne_zero (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one
      (B.q.isOpen_inter_preimage isOpen_ball)) (Submodule.isClosed_of_finiteDimensional _)
    ((B.q.mem_restr_inter_preimage_source isOpen_ball).2 ⟨hx₁, mem_ball_zero_iff.2 hx₁ρ⟩)
    (Flow.isInvariant_stableSet _ c s₁ hy₀)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ w)
  rw [stableNormalEquivUnstable_def]
  -- The composite of the three equivalences, applied to a class, is the equivalences applied in
  -- turn; `LinearEquiv.trans_apply` does not match it, the quotients being stated on tangent
  -- spaces on one side and on `E` on the other.
  refine (congrArg B.quotientRangeEquivUnstable (congrArg ((isSliceChart_restr_ball_range
    fun w hw ↦ hS w (ball_subset_closedBall hw)).mfderivQuotientEquiv one_ne_zero
      (restr_mem_maximalAtlas _ B.mem_maximalAtlas_one (B.q.isOpen_inter_preimage isOpen_ball))
      (Submodule.isClosed_of_finiteDimensional _)
      ((B.q.mem_restr_inter_preimage_source isOpen_ball).2 ⟨hx₁, mem_ball_zero_iff.2 hx₁ρ⟩)
      (Flow.isInvariant_stableSet _ c s₁ hy₀)) h₁)).trans ?_
  calc _ = B.quotientRangeEquivUnstable (Submodule.Quotient.mk
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (B.q.restr (B.q.source ∩ B.q ⁻¹' ball 0 ρ))
            (negGradientFlow g hf s₁ y₀)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ w))) :=
        -- `h₂` states its target as a quotient of `E`, the goal as one of the tangent space; the
        -- two are the same type by definition, so `rw` fails where `exact` succeeds.
        congrArg _ h₂
    _ = _ := (B.quotientRangeEquivUnstable_mk _).trans (by rw [OpenPartialHomeomorph.restr_apply])

/-- **A complement of the stable set at a point, read at the entrance of a box chart.** Let `ρ`,
`y₀ ∈ W^s(c)` and `s₁` be as in `NegGradientBoxChart.stableNormalEquivUnstable`, and
`ι₀ : C →L[ℝ] T_{y₀}M` such that `ι₀` followed by the quotient map is a bijection onto the normal
space of `W^s(c)` at `y₀`. This is that bijection followed by
`NegGradientBoxChart.stableNormalEquivUnstable`, as a continuous linear equivalence from `C` onto
`B.unstable`; `C` is finite-dimensional, being isomorphic to `B.unstable`. As a map, it is the
composite of `ι₀`, the derivative of `φ s₁` at `y₀`, the derivative of `B.q` at `φ s₁ y₀`,
`B.addLEquiv.symm` and the projection onto `B.unstable`
(`NegGradientBoxChart.coe_stableNormalEquivUnstableOfBijective`). -/
noncomputable def stableNormalEquivUnstableOfBijective {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀))) :
    C ≃L[ℝ] B.unstable :=
  haveI : FiniteDimensional ℝ C := ((LinearEquiv.ofBijective _ hι₀).trans
    (B.stableNormalEquivUnstable hS hy₀ hx₁ hx₁ρ)).symm.finiteDimensional
  ((LinearEquiv.ofBijective _ hι₀).trans
    (B.stableNormalEquivUnstable hS hy₀ hx₁ hx₁ρ)).toContinuousLinearEquiv

theorem toLinearEquiv_stableNormalEquivUnstableOfBijective {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀))) :
    (B.stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀).toLinearEquiv =
      (LinearEquiv.ofBijective _ hι₀).trans (B.stableNormalEquivUnstable hS hy₀ hx₁ hx₁ρ) :=
  (rfl)

/-- `NegGradientBoxChart.stableNormalEquivUnstableOfBijective` is the composite of `ι₀`, the
derivative of `φ s₁` at `y₀`, the derivative of `B.q` at `φ s₁ y₀`, `B.addLEquiv.symm` and the
projection onto `B.unstable`. -/
theorem coe_stableNormalEquivUnstableOfBijective {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀))) :
    (B.stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀ : C →L[ℝ] B.unstable) =
      ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
        (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ ∘L ι₀ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe,
    ← ContinuousLinearEquiv.coe_toLinearEquiv (B.stableNormalEquivUnstableOfBijective hS hy₀ hx₁
      hx₁ρ ι₀ hι₀), toLinearEquiv_stableNormalEquivUnstableOfBijective, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]
  -- `LinearMap.comp_apply` and `ContinuousLinearMap.comp_apply` are stated on tangent spaces,
  -- which `rw` and `simp` do not see as `E`; the two sides agree by unfolding the compositions.
  exact B.stableNormalEquivUnstable_mk hS hy₀ hx₁ hx₁ρ (ι₀ v)

/-- Near `y₀`, the composites `d(B.q) ∘ dφ_{s₁} ∘ ιₙ` at points `yₙ → y₀`, followed by
`B.addLEquiv.symm`, tend to the composite at `y₀`, when `φ s₁ y₀` lies in the source of `B.q` and
the readings of `ιₙ` through the differential of a chart `e` of the maximal `C¹` atlas at `y₀`
tend to the reading of `ι₀`. -/
theorem tendsto_addLEquiv_symm_comp_mfderiv_comp {y₀ : M} {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e.source) {y : ℕ → M} (hy : Tendsto y atTop (𝓝 y₀))
    {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y₀ ∘L ι₀ : C →L[ℝ] E))) :
    Tendsto (fun n ↦ (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n) atTop
      (𝓝 ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ ∘L ι₀)) := by
  -- `Filter.Tendsto.clm_comp` needs a norm on the tangent space at `c`, which has none by default;
  -- the metric gives one. The statement uses only the topology, which does not depend on it.
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 B.q (negGradientFlow g hf s₁ y₀) :=
    (contMDiffOn_of_mem_maximalAtlas B.mem_maximalAtlas_one).contMDiffAt
      (B.q.open_source.mem_nhds hx₁)
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf s₁) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf s₁
  have hM := hq.tendsto_mfderiv_comp_mfderiv_comp_of_tendsto_mfderiv_chart_comp
    (k := negGradientFlow g hf s₁) hφs.contMDiffAt he hy₀e hy hι
  exact tendsto_const_nhds.clm_comp hM

/-- Near `y₀`, the composites `d(B.q) ∘ dφ_{s₁} ∘ ιₙ` at points `yₙ → y₀`, followed by
`B.addLEquiv.symm` and the projection onto `B.unstable`, tend to the continuous linear equivalence
`NegGradientBoxChart.stableNormalEquivUnstableOfBijective`, when the readings of `ιₙ` through the
differential of a chart `e` of the maximal `C¹` atlas at `y₀` tend to the reading of `ι₀`. -/
theorem tendsto_snd_comp_addLEquiv_symm_comp_mfderiv_comp {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e.source) {y : ℕ → M} (hy : Tendsto y atTop (𝓝 y₀))
    {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y₀ ∘L ι₀ : C →L[ℝ] E))) :
    Tendsto (fun n ↦ ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
      (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n) atTop
      (𝓝 (B.stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀ :
        C →L[ℝ] B.unstable)) := by
  -- As in `NegGradientBoxChart.tendsto_addLEquiv_symm_comp_mfderiv_comp`, the metric gives the
  -- tangent space at `c` the norm that `Filter.Tendsto.clm_comp` needs.
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [B.coe_stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀]
  exact tendsto_const_nhds.clm_comp (B.tendsto_addLEquiv_symm_comp_mfderiv_comp hx₁ he hy₀e hy hι)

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
equivalence `F`, and `F` carries `oC` to the image of `or` under the entrance reading
`NegGradientBoxChart.unstableTangentEquivUnstable` of the unstable tangent space at `c`. -/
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
        or.map _ (B.unstableTangentEquivUnstable hc
          ((norm_nonneg _).trans_lt (hs₁ 0 le_rfl).2) hS) := by
  have hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).1
  have hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).2
  refine ⟨B.stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀,
    B.coe_stableNormalEquivUnstableOfBijective hS hy₀ hx₁ hx₁ρ ι₀ hι₀, ?_⟩
  rw [toLinearEquiv_stableNormalEquivUnstableOfBijective, stableNormalEquivUnstable_def]
  simp only [Orientation.map_trans]
  rw [hoC, stableCoorientation_negGradientFlow g hf hc or hy₀ s₁,
    map_stableCoorientation_eq_of_forall_norm_lt hc or B.mem_maximalAtlas_one hS B.mem_source
      B.apply_self (Flow.isInvariant_stableSet _ c s₁ hy₀) hs₁, unstableTangentEquivUnstable_def,
    Orientation.map_trans]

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
in `NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`. -/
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
            or.map _ (B.unstableTangentEquivUnstable hc
              ((norm_nonneg _).trans_lt (hs₁ 0 le_rfl).2) hS) := by
  -- The linear algebra below needs a norm on the tangent space at `c`, which has none by default;
  -- the metric gives one. The statement uses only the topology, which does not depend on it.
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hx₁q : negGradientFlow g hf s₁ y₀ ∈ B.q.source := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).1
  have hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).2
  obtain ⟨F₀, hF₀, hoF₀⟩ :=
    B.exists_continuousLinearEquiv_eq_and_orientation_map_eq hc or hS hy₀ hs₁ ι₀ hι₀ oC hoC
  have : FiniteDimensional ℝ C := F₀.symm.toLinearEquiv.finiteDimensional
  set A : ℕ → C →L[ℝ] B.stable × B.unstable := fun n ↦
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n
  set A₀ : C →L[ℝ] B.stable × B.unstable :=
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y₀ ∘L ι₀
  have hA : Tendsto A atTop (𝓝 A₀) :=
    B.tendsto_addLEquiv_symm_comp_mfderiv_comp hx₁q he hy₀e hy hι
  have hsnd : ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L A₀ = F₀ := hF₀.symm
  obtain ⟨τ, hτ, hlim⟩ :=
    ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto hA hsnd
  -- The dimension of `C` is the Morse index, through the normal space of `W^s(c)` at `y₀`.
  have hι' : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f c)) = Module.finrank ℝ C := by
    rw [Fintype.card_fin, ← finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hc
      hy₀]
    exact (LinearEquiv.ofBijective _ hι₀).finrank_eq.symm
  have hsndA : Tendsto (fun n ↦ ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L A n) atTop
      (𝓝 (F₀ : C →L[ℝ] B.unstable)) := by
    rw [hF₀, ← B.coe_stableNormalEquivUnstableOfBijective hS hy₀ hx₁q hx₁ρ ι₀ hι₀]
    exact B.tendsto_snd_comp_addLEquiv_symm_comp_mfderiv_comp hS hy₀ hx₁q hx₁ρ ι₀ hι₀ he hy₀e hy hι
  refine ⟨τ, _, hlim, ?_⟩
  filter_upwards [hτ, Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto
    hsndA hι'] with n hn ⟨F, hF, hFo⟩
  refine ⟨?_, F, hF, ?_⟩
  · rw [← LinearMap.range_comp]
    exact hn
  · rw [hFo oC, hoF₀]

/-- **Into a box chart, the projected derivatives have uniformly bounded inverses.** Let `ρ` be
a radius such that a point `w` of the closed ball of radius `ρ` is read from the stable set
`W^s(c)` exactly when `w ∈ range B.P`, `y₀ ∈ W^s(c)`, and `s₁` a time such that `φ s₁ y₀` lies in
the source of `B.q` with reading in the open ball of radius `ρ`. Let `ι₀ : C →L[ℝ] T_{y₀}M` be such
that `ι₀` followed by the quotient map is an isomorphism onto the normal space of `W^s(c)` at
`y₀`, let `yₙ → y₀`, and let `ιₙ : C →L[ℝ] T_{yₙ}M` be continuous linear maps whose readings
through the differential at `yₙ` of a chart `e` of the maximal `C¹` atlas at `y₀` tend to the
reading of `ι₀` at `y₀`.

Then there is a constant `K` such that, for large `n`, `‖v‖ ≤ K * ‖Fₙ v‖` for every `v : C`,
where `Fₙ` is `ιₙ` followed by the derivative of `φ s₁` at `yₙ`, the derivative of `B.q` at
`φ s₁ yₙ`, `B.addLEquiv.symm` and the projection onto `B.unstable`: the maps that
`NegGradientBoxChart.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq`
shows to be eventually invertible. -/
theorem exists_eventually_norm_le_mul_norm_snd_comp {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range B.P))
    {y₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) c) {s₁ : ℝ}
    (hx₁ : negGradientFlow g hf s₁ y₀ ∈ B.q.source)
    (hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e.source) {y : ℕ → M} (hy : Tendsto y atTop (𝓝 y₀))
    {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y₀ ∘L ι₀ : C →L[ℝ] E))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ v : C, ‖v‖ ≤ K * ‖(ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
      (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n) v‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact ⟨_, (B.tendsto_snd_comp_addLEquiv_symm_comp_mfderiv_comp hS hy₀ hx₁ hx₁ρ ι₀ hι₀ he hy₀e hy
    hι).eventually_norm_le_mul_norm_apply_of_continuousLinearEquiv⟩

end NegGradientBoxChart

end SymplecticGeometry

end
