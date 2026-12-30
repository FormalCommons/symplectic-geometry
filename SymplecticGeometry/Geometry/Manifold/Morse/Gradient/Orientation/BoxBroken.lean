/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxCrossing
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxEntrance
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BrokenPassage
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxUnstable

/-!
# Orientations carried past a once-broken trajectory

Let `r` be a nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0`
nor `finrank ℝ E`, `φ` the negative gradient flow, `or` an orientation of
`unstableTangent g hf r`, and `B` a box chart at `r` that reads the stable set `W^s(r)` as
`range B.P` and the unstable set `W^u(r)` as `ker B.P` on a closed ball. Let `yₙ → y₀ ∈ W^s(r)`
and `Tₙ → ∞` with `zₙ = φ_{Tₙ} yₙ → z₀ ∈ W^u(r)`: the orbits of the `yₙ` approach the broken
trajectory through `y₀`, `r` and `z₀`.

Let `ιₙ : C →L[ℝ] T_{yₙ}M` be linear maps whose readings in a chart at `y₀` tend to that of
`ι₀ : C →L[ℝ] T_{y₀}M`, where `ι₀` followed by the quotient map is an isomorphism onto the normal
space of `W^s(r)` at `y₀`, and give `C` the orientation that this isomorphism carries to
`stableCoorientation g hf hr or`. Read the tangent spaces at the `zₙ` in a chart `e` at `z₀`, and
fix a complement `H` of the reading `V` of the tangent space of `W^u(r)` at `z₀`. This file shows
that, for large `n`, the derivative of `φ_{Tₙ}` at `yₙ` maps the range of `ιₙ` onto a subspace
whose reading is the graph over `V` of a linear map into `H`, these maps tending to `0`, and that
this derivative followed by the projection onto `V` along `H` carries the orientation of `C` to
`unstableSetOrientation g hf hr or` at `z₀`.

In the setting of step 3 of the orientations near a broken trajectory in the design, `ιₙ` is the
inclusion of the complement `Cₙ`, transported by the trivialization of the unstable tangent
spaces, and the theorem is the comparison of the orientation of `Cₙ` with the unstable orientation
at the far end of the broken trajectory.

## Main results

* `NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
  the graphs at `zₙ` and the orientation that they carry, as above.

The proof chooses times `s₁` into the box chart and `s` out of it
(`NegGradientBoxChart.eventually_exists_passage_of_tendsto`), so that the orbit of `φ_{s₁} yₙ`
stays in the box until time `Tₙ - s₁ - s`. The bounded flow into the box carries the range of
`ιₙ` to graphs over `B.unstable` with the orientation given by `or`
(`NegGradientBoxChart.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq`);
the passage through the box and the bounded flow out of it carry those graphs to graphs over `V`,
with the orientation given by `or` sent to the unstable orientation
(`NegGradientBoxChart.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq`);
the two readings of `or` on `B.unstable` agree
(`NegGradientBoxChart.map_quotientRangeEquivUnstable_eq_map_unstableEquivKer`). The chain rule at
`φ_{s₁} yₙ` joins the two legs, the derivative of `B.q` cancelling against its inverse.

This follows Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`,
the dual λ-lemma for an adapted pseudo-gradient: it follows frames at `yₙ`, read through a chart
after a time `a` into a Morse chart of `r`, along orbits that cross that chart between the times
`a` and `Tₙ - b`. The proof here has the same three legs, for any metric: a box chart, where the
flow is not linear, replaces the Morse chart, and orientations replace the limits of normal
coordinates. The passage of tangent spaces near a hyperbolic critical point is the λ-lemma
([PalisdeMelo1982], Chapter 2, §7).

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
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r : M} (B : NegGradientBoxChart g hf r)

/-- **The flow carries the orientation of a complement past a once-broken trajectory to the
unstable orientation.** Let `B` be a box chart at a nondegenerate critical point `r` whose Morse
index is neither `0` nor `finrank ℝ E`, `φ` the negative gradient flow, `or` an orientation of
`unstableTangent g hf r`, and `ρ > 0` a radius whose closed ball lies in the target of `B.q`, on
which `B.q.symm` reads the stable set of `r` as `range B.P` and the unstable set as `ker B.P`.
Let `y₀` lie in the stable set and `z₀` in the unstable set of `r`, and `yₙ → y₀`, `Tₙ → ∞` with
`φ_{Tₙ} yₙ → z₀`.

Let `ι₀ : C →L[ℝ] T_{y₀}M` be a map that, followed by the quotient map onto the normal space of
the stable set at `y₀`, is a linear equivalence, `oC` the orientation of `C` that it carries to
`stableCoorientation g hf hr or` at `y₀`, and `ιₙ : C →L[ℝ] T_{yₙ}M` maps whose readings through
the differential at `yₙ` of a chart `e₀` of the maximal `C¹` atlas at `y₀` tend to the reading of
`ι₀`. Let `e` be a chart of the maximal `C¹` atlas at `z₀`, `D` the linear equivalence given by
its differential from the tangent space of the unstable set at `z₀` onto a subspace `V` of `E`,
and `H` a topological complement of `V`.

Then there are linear maps `ψₙ : V →L[ℝ] H` tending to `0` such that, for large `n`, the
derivative of `φ_{Tₙ}` at `yₙ` read through the differential of `e` maps the range of `ιₙ` onto
the graph `{v + ψₙ v}` of `ψₙ`, and its composite with `ιₙ` and the projection onto `V` along `H`
is a continuous linear equivalence from `C` onto `V` that carries `oC` to the image under `D` of
`unstableSetOrientation g hf hr or` at `z₀`. -/
theorem eventually_orientation_map_mfderiv_negGradientFlow_of_broken
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {ρ : ℝ} (hρ : 0 < ρ) (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) r ↔ w ∈ range B.P))
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ B.P w = 0))
    {y₀ z₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r) {y : ℕ → M} {T : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) r) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    (oC : Orientation ℝ C (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (hoC : oC.map _ (LinearEquiv.ofBijective _ hι₀) = stableCoorientation g hf hr or hy₀)
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {V H : Submodule ℝ E}
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E)) (hH : V.IsTopCompl H) :
    ∃ ψ : ℕ → V →L[ℝ] H, Tendsto ψ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      Submodule.map ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) :
            TangentSpace 𝓘(ℝ, E) (y n) →L[ℝ] E) : TangentSpace 𝓘(ℝ, E) (y n) →ₗ[ℝ] E)
          (LinearMap.range (ι n : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (y n))) =
        LinearMap.range ((V.subtypeL + H.subtypeL ∘L ψ n : V →L[ℝ] E) : V →ₗ[ℝ] E) ∧
      ∃ F : C ≃L[ℝ] V,
        (F : C →L[ℝ] V) = V.projectionOntoL H hH ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n ∧
        oC.map _ F.toLinearEquiv = (unstableSetOrientation g hf hr or hz₀).map _ D := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- A radius `δ` for the crossing of the box, and the times into and out of the box for it.
  obtain ⟨δ, hcross, hpass⟩ :=
    ((B.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq hr hind hind' or
      hρq hU).and (B.eventually_exists_passage_of_tendsto hr hρ (fun w hw h ↦ (hS w hw).1 h) hy₀
        hz₀ hy hT hyz)).exists
  obtain ⟨s₁, s, w, w₀, t, -, -, ht_eq, hs₁, hw₀, hs, hw, hread, -, hw₀q, ht, hwn, hx⟩ := hpass
  -- The entrance leg.
  obtain ⟨τ, τ₀, hτ, hent⟩ :=
    B.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq hr or hS hy₀ hs₁ ι₀
      hι₀ oC hoC he₀ hy₀e hy hι
  -- Write `z₀` as the image at time `s` of the point `x₀` where the crossing ends.
  obtain ⟨x₀, rfl⟩ : ∃ x₀, negGradientFlow g hf s x₀ = z₀ :=
    ⟨negGradientFlow g hf (-s) z₀, by rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]⟩
  have hx₀s : negGradientFlow g hf (-s) (negGradientFlow g hf s x₀) = x₀ := by
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  rw [hx₀s] at hs hx
  have hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r :=
    (Flow.apply_mem_unstableSet_iff _ s).1 hz₀
  -- The crossing leg.
  obtain ⟨ψ, hψ, hcr⟩ := hcross hx₀ hs s he hz₀e D hD hH w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn hx
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hent, hcr, hread, hwn, ht.eventually_ge_atTop 0]
    with n ⟨hrange₁, F₁, hF₁, hoF₁⟩ ⟨hrange₂, F₂, hF₂, hoF₂⟩ hrn hwn ht0
  rw [hrn] at hrange₂ hF₂ hwn
  set x := negGradientFlow g hf s₁ (y n)
  have hxq : x ∈ B.q.source := by
    simpa only [Flow.map_zero_apply] using (hwn 0 ⟨le_rfl, ht0⟩).1
  -- The two legs, as continuous linear maps.
  set P : TangentSpace 𝓘(ℝ, E) (y n) →L[ℝ] B.stable × B.unstable :=
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q x ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n)
  set A : B.stable × B.unstable →L[ℝ] E :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (t n + s) x) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t n + s)) x ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q x).inverse : E →L[ℝ] E) ∘L B.addL
  -- The chain rule at `x` joins them.
  have hTn : negGradientFlow g hf (T n) = negGradientFlow g hf (t n + s) ∘
      negGradientFlow g hf s₁ := funext fun z ↦ by
    rw [Function.comp_apply, ← Flow.map_add, ht_eq n]
    ring_nf
  have hφd (u : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf u) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf u
  have hAP : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) :
        TangentSpace 𝓘(ℝ, E) (y n) →L[ℝ] E) = A ∘L P := by
    rw [hTn, mfderiv_comp (y n) ((hφd _).mdifferentiableAt one_ne_zero)
      ((hφd _).mdifferentiableAt one_ne_zero)]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hinv := (isInvertible_mfderiv_chart B.mem_maximalAtlas_one hxq).inverse_apply_self
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) v)
    simp only [A, P, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      addL_addLEquiv_symm, Function.comp_apply]
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`;
    -- the two sides agree by unfolding the composition.
    exact congrArg (fun z ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e _
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t n + s)) x z)) hinv.symm
  refine ⟨?_, F₁.trans F₂, ?_, ?_⟩
  · rw [hAP, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hrange₁, hrange₂]
  · refine ContinuousLinearMap.ext fun c ↦ ?_
    -- `P (ι c)` lies on the graph of `τ n`, over `F₁ c`.
    obtain ⟨u, hu⟩ : P (ι n c) ∈ LinearMap.range ((τ n).prod (.id ℝ B.unstable) :
        B.unstable →ₗ[ℝ] B.stable × B.unstable) := hrange₁ ▸ Submodule.mem_map_of_mem ⟨c, rfl⟩
    have hu' : u = F₁ c := by
      have h : u = (P (ι n c)).2 := by rw [← hu]; simp
      -- `P` is a local abbreviation of the composite in `hF₁`.
      exact h.trans (DFunLike.congr_fun hF₁ c).symm
    have hF₂c := DFunLike.congr_fun hF₂ (F₁ c)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hF₂c
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, hF₂c, ← hu']
    -- As above, the composites are applied by unfolding them.
    exact congrArg (V.projectionOntoL H hH)
      ((congrArg A hu).trans (DFunLike.congr_fun hAP (ι n c)).symm)
  · rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans, hoF₁,
      B.map_quotientRangeEquivUnstable_eq_map_unstableEquivKer hr or hρ hS hρ hρq hU]
    exact hoF₂

end NegGradientBoxChart

end SymplecticGeometry

end
