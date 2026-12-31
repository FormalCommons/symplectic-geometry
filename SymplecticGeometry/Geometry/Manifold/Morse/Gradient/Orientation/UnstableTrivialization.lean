/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Confinement
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxChartContinuity
import TauCeti.Dynamics.Flow.MFDeriv

/-!
# An oriented trivialization of the tangent spaces of an unstable manifold

Let `p` be a nondegenerate critical point of a `C²` function `f` on a compact boundaryless
manifold `M`, `g` a smooth Riemannian metric, `W^u(p)` the unstable set of `p` under the negative
gradient flow `φ`, and `o` an orientation of `unstableTangent g hf p`. This file identifies the
tangent spaces of `W^u(p)` (the spans of its tangent cones) at the points `y` near a point `y₀` of
`W^u(p)` with the fixed space `unstableTangent g hf p`, by linear isomorphisms `τ_y` that

* carry `o` to the orientation `SymplecticGeometry.unstableSetOrientation g hf hp o` at `y`, and
* vary continuously with `y ∈ W^u(p)` at `y₀`, once read in `E` through the differential at `y` of
  a chart `e` of the maximal `C¹` atlas at `y₀`.

The construction: take a box chart `(q, P, ρ)` at `p` such that every point of `W^u(p)` near `p`
has its whole backward orbit in the open ball of radius `ρ`
(`SymplecticGeometry.exists_isNegGradientBallChart_eventually_forall_nonpos_mem_ball`), and a time
`s` at which `φ s y₀` is that near `p`. For `y ∈ W^u(p)` with `φ s y` that near `p` too, which is
an open condition on `y`, the orbit of `y` stays in the ball at every time `u ≤ s`; so `τ_y` is the
inverse of the transport `SymplecticGeometry.unstableSetTangentEquiv g hf p s y` followed by the
box-chart isomorphism `SymplecticGeometry.unstableSetBoxChartEquiv` at `φ s y`, and it carries `o`
to the orientation of the unstable manifold by
`SymplecticGeometry.orientation_map_unstableSetOrientation`. Read through `e`, the vector `τ_y v`
is the derivative of `e ∘ φ (-s)` at `z = φ s y`, applied to `dq_z⁻¹ (dq_p v)`
(`SymplecticGeometry.coe_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_symm_apply`), and
this depends continuously on `z`, by
`SymplecticGeometry.continuousAt_mfderiv_comp_inverse_mfderiv_comp_unstableTangent`
(`Orientation/BoxChartContinuity.lean`) applied to `e ∘ φ (-s)`, which is `C¹` since the time
maps of the flow are
(`SymplecticGeometry.contMDiff_negGradientFlow_apply`).

This follows the pattern of Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.unstableFrame` and
`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`
(`TauCeti.Geometry.Manifold.Morse.Stable.Frame`): flow the points back by one time, chosen for all
nearby points at once, into a chart at `p`, and read the frame there. In Tau Ceti the field is
linear in a Morse chart, so that the frame is explicit there; here the reading in the box chart is
the box-chart isomorphism, and the time is chosen with the confinement lemma of
`Morse/Gradient/Box/Confinement.lean` in place of the linear flow.

## Main results

* `SymplecticGeometry.coe_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_symm_apply`: the
  inverse of the transport for the time `s` followed by the box-chart isomorphism at the image,
  as a formula through the differentials of `q` and of the flow at time `-s`;
* `SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet`: the isomorphisms
  `τ_y`, their compatibility with `SymplecticGeometry.unstableSetOrientation`, and their
  continuity at `y₀` read through any chart of the maximal `C¹` atlas at `y₀`;
* `SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet_of_tendsto`: the same
  along a sequence `yₙ → y₀` of `W^u(p)`, as isomorphisms `τ₀` at `y₀` and `τ n` at every `yₙ`,
  oriented and read through a given chart `e₀` at `y₀` for all large `n`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
-/

public section

open Bundle Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

section BoxChart

variable {p : M} {P : E →L[ℝ] E} {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
  (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
  (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
  (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
    (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))

/-- **The inverse of the transport followed by a box-chart isomorphism.** Let `q` be a box chart
at `p`, as in `SymplecticGeometry.unstableSetBoxChartEquiv`, and `s` a time such that the image
`z` of `y` by the negative gradient flow at time `s` lies on the local unstable disc of `q`. The
inverse of the transport `SymplecticGeometry.unstableSetTangentEquiv g hf p s y` followed by the
box-chart isomorphism at `z` sends `v ∈ unstableTangent g hf p` to the differential at `z` of the
flow at time `-s`, applied to `dq_z⁻¹ (dq_p v)`. -/
theorem coe_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_symm_apply
    (hp : p ∈ q.source) (hp0 : q p = 0) (s : ℝ) {y : M}
    (hz : negGradientFlow g hf s y ∈ q.source) (hzρ : ‖q (negGradientFlow g hf s y)‖ < ρ)
    (hPz : P (q (negGradientFlow g hf s y)) = 0) (v : unstableTangent g hf p) :
    (((unstableSetTangentEquiv g hf p s y).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz)).symm v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (-s)) (negGradientFlow g hf s y)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (negGradientFlow g hf s y)).inverse
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p (v : TangentSpace 𝓘(ℝ, E) p))) := by
  have hφ (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf t) :=
    contMDiff_negGradientFlow_apply g hf le_rfl hf t
  set B := unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz
  set T := unstableSetTangentEquiv g hf p s y
  rw [LinearEquiv.symm_trans_apply, ← coe_unstableSetBoxChartEquiv_symm_apply g hf hn hq hρq hU
    hp hp0 hz hzρ hPz, ← LinearEquiv.apply_symm_apply T (B.symm v), unstableSetTangentEquiv_apply,
    LinearEquiv.symm_apply_apply]
  have h := Flow.mfderiv_neg_comp (ϕ := negGradientFlow g hf) (t := s) (x := y)
    ((hφ _).mdifferentiable one_ne_zero _) ((hφ _).mdifferentiable one_ne_zero _)
  exact (DFunLike.congr_fun h (T.symm (B.symm v) : E)).symm

end BoxChart

variable {g hf} {p : M}

/-- **A continuous oriented trivialization of the tangent spaces of an unstable manifold.** Let
`p` be a nondegenerate critical point of `f`, `o` an orientation of `unstableTangent g hf p`,
indexed by `Fin` of the Morse index, and `y₀` a point of the unstable set `W^u(p)` of `p` under
the negative gradient flow. There are a neighbourhood `U` of `y₀` and, for every `y ∈ U ∩ W^u(p)`,
a linear isomorphism `τ y` from `unstableTangent g hf p` onto the tangent space of `W^u(p)` at
`y` (the span of its tangent cone) such that

* `τ y` sends `o` to the orientation `SymplecticGeometry.unstableSetOrientation g hf hp o` of the
  unstable manifold at `y`;
* for every chart `e` of the maximal `C¹` atlas with `y₀` in its source, there is a map
  `F : M → (unstableTangent g hf p →L[ℝ] E)`, continuous at `y₀`, that agrees with `de_y ∘ τ y`
  at every `y ∈ U ∩ W^u(p)` in the source of `e`. In this sense `y ↦ de_y ∘ τ y` is continuous
  within `W^u(p)` at `y₀`. -/
theorem exists_trivialization_span_mtangentConeAt_unstableSet
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {y₀ : M} (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p) :
    ∃ U ∈ 𝓝 y₀, ∃ τ : ∀ y ∈ U ∩ (negGradientFlow g hf).unstableSet p,
        unstableTangent g hf p ≃ₗ[ℝ]
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y),
      (∀ y (hy : y ∈ U ∩ (negGradientFlow g hf).unstableSet p),
        Orientation.map _ (τ y hy) o = unstableSetOrientation g hf hp o hy.2) ∧
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M, y₀ ∈ e.source →
        ∃ F : M → (unstableTangent g hf p →L[ℝ] E), ContinuousAt F y₀ ∧
          ∀ y (hy : y ∈ U ∩ (negGradientFlow g hf).unstableSet p), y ∈ e.source →
            ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y (τ y hy v : E) = F y v := by
  set φ := negGradientFlow g hf
  obtain ⟨q, P, ρ, hc, hV⟩ := exists_isNegGradientBallChart_eventually_forall_nonpos_mem_ball
    (g := g) (hf := hf) hp
  obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 hV
  -- A time `s` at which the orbit of `y₀` is in `V`; nearby points are there at that time too.
  obtain ⟨s, hs⟩ := ((Flow.mem_unstableSet.1 hy₀).eventually (hVo.mem_nhds hpV)).exists
  have hφ (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (φ t) :=
    contMDiff_negGradientFlow_apply g hf le_rfl hf t
  -- Every point `y` of the unstable set with `φ s y ∈ V` stays in the ball up to time `s`.
  have hball {y : M} (hy : y ∈ φ s ⁻¹' V ∩ φ.unstableSet p) (u : ℝ) (hu : u ≤ s) :
      φ u y ∈ q.source ∧ ‖q (φ u y)‖ < ρ := by
    have := hVsub hy.1 (Flow.isInvariant_unstableSet _ p s hy.2) (u - s) (by linarith)
    rwa [← Flow.map_add, sub_add_cancel] at this
  have hPz {y : M} (hy : y ∈ φ s ⁻¹' V ∩ φ.unstableSet p) : P (q (φ s y)) = 0 :=
    apply_chart_eq_zero_of_mem_unstableSet hc.mem_unstableSet_iff
      (Flow.isInvariant_unstableSet _ p s hy.2) (hball hy s le_rfl).1 (hball hy s le_rfl).2.le
  refine ⟨φ s ⁻¹' V, (hφ s).continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hs),
    fun y hy ↦ ((unstableSetTangentEquiv g hf p s y).trans
      (unstableSetBoxChartEquiv g hf le_rfl hc.mem_maximalAtlas hc.closedBall_subset_target
        hc.mem_unstableSet_iff hc.mem_source hc.apply_self (hball hy s le_rfl).1
        (hball hy s le_rfl).2 (hPz hy))).symm, fun y hy ↦ ?_, fun e he hy₀e ↦ ?_⟩
  · rw [← Orientation.map_symm, Equiv.symm_apply_eq]
    exact (orientation_map_unstableSetOrientation g hf hp o hy.2 le_rfl hc.mem_maximalAtlas
      hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self
      (hball hy)).symm
  · -- Read through `e`, the trivialization at `y` is a continuous function of `φ s y`.
    let G : M → (unstableTangent g hf p →L[ℝ] E) := fun z ↦
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ φ (-s)) z ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p ∘L (unstableTangent g hf p).subtypeL
    have hy₀' : φ (-s) (φ s y₀) = y₀ := Flow.map_neg_apply_map _ _ _
    have hG : ContinuousAt G (φ s y₀) :=
      continuousAt_mfderiv_comp_inverse_mfderiv_comp_unstableTangent g hf le_rfl
        hc.mem_maximalAtlas (hball ⟨hs, hy₀⟩ s le_rfl).1
        ((contMDiffAt_of_mem_maximalAtlas he (by rwa [hy₀'])).comp _ ((hφ (-s)).contMDiffAt))
    refine ⟨G ∘ φ s, hG.comp (hφ s).continuous.continuousAt, fun y hy hye v ↦ ?_⟩
    have hy' : φ (-s) (φ s y) = y := Flow.map_neg_apply_map _ _ _
    rw [coe_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_symm_apply g hf le_rfl
      hc.mem_maximalAtlas hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source
      hc.apply_self s (hball hy s le_rfl).1 (hball hy s le_rfl).2 (hPz hy) v]
    simp only [G, Function.comp_apply]
    rw [mfderiv_comp (φ s y) (mdifferentiableAt_of_mem_maximalAtlas he (by rwa [hy']))
      ((hφ (-s)).mdifferentiable one_ne_zero _), hy']
    -- The right side is a composite of continuous linear maps, applied to `v`.
    rfl

/-- **The oriented trivialization along a sequence.** Let `p` be a nondegenerate critical point of
`f`, `o` an orientation of `unstableTangent g hf p`, `yₙ` a sequence of points of `W^u(p)` that
tends to `y₀ ∈ W^u(p)`, and `e₀` a chart of the maximal `C¹` atlas with `y₀` in its source. There
are linear isomorphisms `τ₀` and `τ n` from `unstableTangent g hf p` onto the tangent spaces of
`W^u(p)` at `y₀` and at `yₙ`, and a map `F : M → (unstableTangent g hf p →L[ℝ] E)`, continuous at
`y₀`, such that

* `τ₀` sends `o` to `SymplecticGeometry.unstableSetOrientation g hf hp o` at `y₀`, and for all
  large `n`, `τ n` sends `o` to it at `yₙ`;
* `de₀ ∘ τ₀` is `F y₀`, and for all large `n`, `de₀ ∘ τ n` is `F yₙ` (on `unstableTangent g hf p`).

This is `SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet` read along the
sequence: `τ n` is the trivialization at `yₙ` once `yₙ` lies in its neighbourhood of `y₀`, and an
arbitrary isomorphism for the finitely many other `n`. -/
theorem exists_trivialization_span_mtangentConeAt_unstableSet_of_tendsto
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {y₀ : M} (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p) {y : ℕ → M}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p) (hy : Tendsto y atTop (𝓝 y₀))
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) :
    ∃ (τ₀ : unstableTangent g hf p ≃ₗ[ℝ]
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀))
      (τ : ∀ n, unstableTangent g hf p ≃ₗ[ℝ]
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)))
      (F : M → (unstableTangent g hf p →L[ℝ] E)),
      Orientation.map _ τ₀ o = unstableSetOrientation g hf hp o hy₀ ∧
      (∀ᶠ n in atTop, Orientation.map _ (τ n) o = unstableSetOrientation g hf hp o (hyn n)) ∧
      ContinuousAt F y₀ ∧ (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ (τ₀ v : E) = F y₀ v) ∧
      ∀ᶠ n in atTop, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) (τ n v : E) = F (y n) v := by
  obtain ⟨U, hU, τ', hτ'o, hτ'F⟩ := exists_trivialization_span_mtangentConeAt_unstableSet hp o hy₀
  obtain ⟨F, hF, hFτ'⟩ := hτ'F e₀ he₀ hy₀e
  have hy₀U : y₀ ∈ U ∩ (negGradientFlow g hf).unstableSet p := ⟨mem_of_mem_nhds hU, hy₀⟩
  -- Every tangent space of `W^u(p)` is isomorphic to `unstableTangent g hf p`.
  have hex (n : ℕ) : Nonempty (unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))) := by
    obtain ⟨U', hU', τ'', -⟩ := exists_trivialization_span_mtangentConeAt_unstableSet hp o (hyn n)
    exact ⟨τ'' (y n) ⟨mem_of_mem_nhds hU', hyn n⟩⟩
  classical
  let τ (n : ℕ) : unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)) :=
    if hn : y n ∈ U then τ' (y n) ⟨hn, hyn n⟩ else (hex n).some
  have hτU : ∀ᶠ n in atTop, ∃ hn : y n ∈ U, τ n = τ' (y n) ⟨hn, hyn n⟩ := by
    filter_upwards [hy.eventually hU] with n hn
    exact ⟨hn, dite_eq_left hn⟩
  refine ⟨τ' y₀ hy₀U, τ, F, hτ'o y₀ hy₀U, ?_, hF, hFτ' y₀ hy₀U hy₀e, ?_⟩
  · filter_upwards [hτU] with n ⟨hn, hτn⟩
    rw [hτn]
    exact hτ'o _ _
  · filter_upwards [hτU, hy.eventually (e₀.open_source.mem_nhds hy₀e)] with n ⟨hn, hτn⟩ hne
    rw [hτn]
    exact hFτ' _ _ hne

end SymplecticGeometry

end
