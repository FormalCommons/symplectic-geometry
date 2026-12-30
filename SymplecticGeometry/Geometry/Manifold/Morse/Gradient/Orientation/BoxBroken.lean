/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Reading
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxCrossing
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxEntrance
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BrokenPassage
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxUnstable
import TauCeti.Dynamics.Flow.MFDeriv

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
`unstableSetOrientation g hf hr or` at `z₀`. It also shows that these maps from `C` to `V` have
inverses whose norms tend to `0`, so that vectors `cₙ` of `C` whose images at `zₙ` stay bounded
tend to `0`.

In the setting of step 3 of the orientations near a broken trajectory in the design, `ιₙ` is the
inclusion of the complement `Cₙ`, transported by the trivialization of the unstable tangent
spaces, and the theorem is the comparison of the orientation of `Cₙ` with the unstable orientation
at the far end of the broken trajectory.

## Main results

* `NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
  the graphs at `zₙ` and the orientation that they carry, as above.
* `NegGradientBoxChart.mfderiv_comp_mfderiv_negGradientFlow_add_eq_comp`: the derivative of the
  flow, read in a chart, factors through the box chart at an intermediate point.
* `exists_tendsto_zero_eventually_norm_le_mul_norm_projectionOntoL_comp_of_broken`:
  constants `Kₙ → 0` with `‖c‖ ≤ Kₙ ‖Fₙ c‖` for the projected derivatives `Fₙ` above.
* `tendsto_zero_of_isBoundedUnder_norm_mfderiv_negGradientFlow_of_broken`:
  vectors `cₙ` with bounded images at `zₙ` tend to `0`, and so do the readings of `ιₙ cₙ` at `yₙ`.

The proof chooses times `s₁` into the box chart and `s` out of it
(`NegGradientBoxChart.eventually_exists_passage_of_tendsto`), so that the orbit of `φ_{s₁} yₙ`
stays in the box until time `Tₙ - s₁ - s`. The bounded flow into the box carries the range of
`ιₙ` to graphs over `B.unstable` with the orientation given by `or`
(`NegGradientBoxChart.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq`);
the passage through the box and the bounded flow out of it carry those graphs to graphs over `V`,
with the orientation given by `or` sent to the unstable orientation
(`NegGradientBoxChart.eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq`);
the two readings of `or` on `B.unstable` agree
(`NegGradientBoxChart.map_unstableTangentEquivUnstable_eq_map_unstableEquivKer`). The chain rule at
`φ_{s₁} yₙ` joins the two legs, the derivative of `B.q` cancelling against its inverse
(`NegGradientBoxChart.mfderiv_comp_mfderiv_negGradientFlow_add_eq_comp`), and the projections of
the two legs compose (`ContinuousLinearMap.comp_eq_coe_trans_of_range_le_range_prod`). For the
bound, the entrance leg has uniformly bounded inverses
(`NegGradientBoxChart.exists_eventually_norm_le_mul_norm_snd_comp`) and the crossing leg inverses
of norm tending to `0`
(`eventually_exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_projectionOntoL_comp`).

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

/-- The derivative at `y` of the flow for time `u + s₁`, read through `e`, factors through the box
chart at `x = φ_{s₁} y`: it is the derivative of `φ_{s₁}` at `y`, read through `B.q` and split
along `B.stable × B.unstable`, followed by the sum of the two components, the inverse of the
derivative of `B.q` at `x`, the derivative of `φ_u` at `x` and that of `e` at `φ_u x`. -/
theorem mfderiv_comp_mfderiv_negGradientFlow_add_eq_comp {y : M} {s₁ : ℝ}
    (hx : negGradientFlow g hf s₁ y ∈ B.q.source) (u : ℝ) (e : M → E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (u + s₁) y) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (u + s₁)) y :
          TangentSpace 𝓘(ℝ, E) y →L[ℝ] E) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf u (negGradientFlow g hf s₁ y)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf u) (negGradientFlow g hf s₁ y) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y)).inverse :
              E →L[ℝ] E) ∘L B.addL) ∘L
        (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ y) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y := by
  have hφd (u : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf u) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf u
  rw [Flow.mfderiv_add ((hφd _).mdifferentiableAt one_ne_zero)
    ((hφd _).mdifferentiableAt one_ne_zero), Flow.map_add]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hinv := (isInvertible_mfderiv_chart B.mem_maximalAtlas_one hx).inverse_apply_self
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) y v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    addL_addLEquiv_symm]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`;
  -- the two sides agree by unfolding the composition.
  exact congrArg (fun z ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e _
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf u) _ z)) hinv.symm

/-- **The flow carries the orientation of a complement past a once-broken trajectory to the
unstable orientation.** Let `B` be a box chart at a nondegenerate critical point `r` whose Morse
index is neither `0` nor `finrank ℝ E`, `φ` the negative gradient flow, `or` an orientation of
`unstableTangent g hf r`, and `ρ > 0` a radius whose closed ball lies in the target of `B.q`, on
which `B.q.symm` reads the stable set of `r` as `range B.P` and the unstable set as `ker B.P`
(`B.ReadsInvariantSets B ρ ρ`).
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
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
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
  obtain ⟨hρq, hU, -, hS⟩ := hB
  -- A radius `δ` for the crossing of the box, and the times into and out of the box for it.
  obtain ⟨δ, hcross, hpass⟩ :=
    ((B.eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq hr hind hind' or
      hρq hU).and (B.eventually_exists_passage_of_tendsto hr hρ (fun w hw h ↦ (hS w hw).1 h) hy₀
        hz₀ hy hT hyz)).exists
  obtain ⟨s₁, s, w, w₀, t, -, -, ht_eq, hs₁, hw₀, hs, hw, hread, -, hw₀q, ht, hwn, hx⟩ := hpass
  -- The entrance leg.
  obtain ⟨τ, τ₀, hτ, hent⟩ :=
    B.exists_tendsto_eventually_map_range_eq_range_prod_and_orientation_map_eq hr or hS hy₀ hs₁ ι₀
      hι₀ oC hoC he₀ hy₀e hy hι
  -- Write `z₀` as the image at time `s` of the point `x₀` where the crossing ends.
  obtain ⟨x₀, rfl⟩ : ∃ x₀, negGradientFlow g hf s x₀ = z₀ := ⟨_, Flow.map_apply_map_neg _ s z₀⟩
  rw [Flow.map_neg_apply_map] at hs hx
  have hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r :=
    (Flow.apply_mem_unstableSet_iff _ s).1 hz₀
  -- The crossing leg.
  obtain ⟨ψ, hψ, hcr⟩ := hcross hx₀ hs s he hz₀e D hD hH w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn hx
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hent, hcr, hread, hwn, ht.eventually_ge_atTop 0]
    with n ⟨hrange₁, F₁, hF₁, hoF₁⟩ ⟨hrange₂, F₂, hF₂, hoF₂⟩ hrn hwn ht0
  rw [hrn] at hrange₂ hF₂
  have hxq : negGradientFlow g hf s₁ (y n) ∈ B.q.source := by
    simpa only [Flow.map_zero_apply, hrn] using hwn.mem_source ⟨le_rfl, ht0⟩
  -- The chain rule at `φ_{s₁} yₙ` joins the two legs.
  have hAP := B.mfderiv_comp_mfderiv_negGradientFlow_add_eq_comp hxq (t n + s) e
  rw [show t n + s + s₁ = T n by linarith [ht_eq n]] at hAP
  refine ⟨?_, F₁.trans F₂, ?_, ?_⟩
  · rw [hAP, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hrange₁, hrange₂]
  · -- The goal groups the derivatives as `π ∘ (de ∘ (dφ ∘ ι))`; `ContinuousLinearMap.comp_assoc`
    -- cannot regroup them by `rw` or `simp`, since `de` maps into a tangent space, so the goal
    -- is matched with `h` up to the definitional associativity of composition.
    have h := congrArg (fun L ↦ V.projectionOntoL H hH ∘L L ∘L ι n) hAP
    refine Eq.trans ?_ h.symm
    rw [ContinuousLinearMap.comp_assoc _ _ (ι n), ← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.comp_eq_coe_trans_of_range_le_range_prod (τ := τ n) ?_ hF₁ ?_).symm
    · -- The image of `ι c` under the entrance leg lies on the graph of `τ n`; the composite is
      -- applied by unfolding it.
      rintro _ ⟨c, rfl⟩
      exact hrange₁ ▸ Submodule.mem_map_of_mem ⟨c, rfl⟩
    · rw [hF₂]
      simp only [ContinuousLinearMap.comp_assoc]
  · rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans, hoF₁,
      B.map_unstableTangentEquivUnstable_eq_map_unstableEquivKer hr or hρ hS hρ hρq hU]
    exact hoF₂

/-- **Past a once-broken trajectory, the projected derivatives have inverses tending to `0`.**
Let `B`, `ρ`, `y₀`, `z₀`, `yₙ`, `Tₙ`, `ι₀`, `ιₙ`, `e₀`, `e`, `D`, `V` and `H` be as in
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`; no orientation
is needed. Then there are constants `Kₙ → 0` such that, for large `n`, `‖c‖ ≤ Kₙ ‖Fₙ c‖` for every
`c : C`, where `Fₙ` is `ιₙ` followed by the derivative of `φ_{Tₙ}` at `yₙ`, the differential of
`e` and the projection onto `V` along `H`. The equivalences `Fₙ` of that theorem thus have inverses
of norm at most `Kₙ`. -/
theorem exists_tendsto_zero_eventually_norm_le_mul_norm_projectionOntoL_comp_of_broken
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
    {y₀ z₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r) {y : ℕ → M} {T : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) r) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {V H : Submodule ℝ E}
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E)) (hH : V.IsTopCompl H) :
    ∃ K : ℕ → ℝ, Tendsto K atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ c : C,
      ‖c‖ ≤ K n * ‖(V.projectionOntoL H hH ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n) c‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hρq, hU, -, hS⟩ := hB
  -- A radius `δ` for the crossing of the box, and the times into and out of the box for it.
  obtain ⟨δ, hcross, hpass⟩ :=
    ((B.eventually_exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_projectionOntoL_comp
      hr hind hind' hρq hU).and (B.eventually_exists_passage_of_tendsto hr hρ
        (fun w hw h ↦ (hS w hw).1 h) hy₀ hz₀ hy hT hyz)).exists
  obtain ⟨s₁, s, w, w₀, t, -, -, ht_eq, hs₁, hw₀, hs, hw, hread, -, hw₀q, ht, hwn, hx⟩ := hpass
  -- The entrance leg: graphs over `B.unstable`, and a uniform bound on the inverses.
  have hx₁q : negGradientFlow g hf s₁ y₀ ∈ B.q.source := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).1
  have hx₁ρ : ‖B.q (negGradientFlow g hf s₁ y₀)‖ < ρ := by
    simpa only [Flow.map_zero_apply] using (hs₁ 0 le_rfl).2
  obtain ⟨τ, hτ, hτlim⟩ := ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto
    (B.tendsto_addLEquiv_symm_comp_mfderiv_comp hx₁q he₀ hy₀e hy hι)
    (B.coe_stableNormalEquivUnstableOfBijective hS hy₀ hx₁q hx₁ρ ι₀ hι₀).symm
  obtain ⟨K₁, hK₁⟩ :=
    B.exists_eventually_norm_le_mul_norm_snd_comp hS hy₀ hx₁q hx₁ρ ι₀ hι₀ he₀ hy₀e hy hι
  -- Write `z₀` as the image at time `s` of the point `x₀` where the crossing ends.
  obtain ⟨x₀, rfl⟩ : ∃ x₀, negGradientFlow g hf s x₀ = z₀ := ⟨_, Flow.map_apply_map_neg _ s z₀⟩
  rw [Flow.map_neg_apply_map] at hs hx
  have hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r :=
    (Flow.apply_mem_unstableSet_iff _ s).1 hz₀
  have hx₀q : x₀ ∈ B.q.source := by simpa only [Flow.map_zero_apply] using (hs 0 le_rfl).1
  have hx₀ρ : ‖B.q x₀‖ < ρ := by simpa only [Flow.map_zero_apply] using (hs 0 le_rfl).2
  -- The crossing leg: inverses of norm at most `K₂ₙ → 0`.
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    hcross hx₀ hx₀q hx₀ρ s he hz₀e D hD hH w w₀ t τ _ hw hτlim ht hw₀q hw₀ hwn hx
  refine ⟨fun n ↦ |K₁| * |K₂ n|, by simpa using hK₂0.abs.const_mul |K₁|, ?_⟩
  filter_upwards [hτ, hK₁, hK₂, hread, hwn, ht.eventually_ge_atTop 0]
    with n hτn hK₁n hK₂n hrn hwn ht0 c
  rw [hrn] at hK₂n
  have hxq : negGradientFlow g hf s₁ (y n) ∈ B.q.source := by
    simpa only [Flow.map_zero_apply, hrn] using hwn.mem_source ⟨le_rfl, ht0⟩
  -- The chain rule at `φ_{s₁} yₙ` joins the two legs.
  have hAP := B.mfderiv_comp_mfderiv_negGradientFlow_add_eq_comp hxq (t n + s) e
  rw [show t n + s + s₁ = T n by linarith [ht_eq n]] at hAP
  -- The entrance leg maps `ιₙ c` to a point `(τₙ u, u)` of the graph of `τₙ`.
  set p := ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable) ∘L
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf s₁ (y n)) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s₁) (y n) ∘L ι n) c
  obtain ⟨u, hu⟩ : p ∈ LinearMap.range ((τ n).prod (.id ℝ B.unstable) :
      B.unstable →ₗ[ℝ] B.stable × B.unstable) := hτn ▸ ⟨c, rfl⟩
  have hu2 : u = p.2 := by rw [← hu]; rfl
  have h1 : ‖c‖ ≤ |K₁| * ‖u‖ := by
    rw [hu2]
    exact (hK₁n c).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have h2 := (hK₂n u).trans (mul_le_mul_of_nonneg_right (le_abs_self (K₂ n)) (norm_nonneg _))
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq ?_)
  rw [← mul_assoc]
  congr 2
  have hprod : (τ n).prod (.id ℝ B.unstable) u = p := hu
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hprod]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as
  -- `E`; the two sides agree by unfolding the compositions in `hAP` and in `p`.
  exact congrArg (V.projectionOntoL H hH) (DFunLike.congr_fun hAP (ι n c)).symm

/-- **Past a once-broken trajectory, vectors with bounded image tend to `0`.** Let `B`, `ρ`,
`y₀`, `z₀`, `yₙ`, `Tₙ`, `ι₀`, `ιₙ`, `e₀` and `e` be as in
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`; no orientation,
subspace `V` or complement `H` is needed. Let `cₙ : C` be vectors such that the readings through
the differential of `e` of the images of `ιₙ cₙ` under the derivative of `φ_{Tₙ}` at `yₙ` are
bounded, for instance convergent. Then `cₙ → 0`, and the readings of `ιₙ cₙ` through the
differential of `e₀` at `yₙ` tend to `0`. The proof applies
`NegGradientBoxChart.exists_tendsto_zero_eventually_norm_le_mul_norm_projectionOntoL_comp_of_broken`
to the reading of the tangent space of the unstable set at `z₀` and a complement of it. -/
theorem tendsto_zero_of_isBoundedUnder_norm_mfderiv_negGradientFlow_of_broken
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
    {y₀ z₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r) {y : ℕ → M} {T : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀)
    (hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) r) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)))
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
    (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {c : ℕ → C}
    (hc : IsBoundedUnder (· ≤ ·) atTop fun n ↦
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n : C →L[ℝ] E) (c n)‖) :
    Tendsto c atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E) (c n)) atTop
        (𝓝 0) := by
  -- The reading of the tangent space of the unstable set at `z₀`, and a complement of it.
  set W := Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀
  set V := W.map (L : E →ₗ[ℝ] E)
  obtain ⟨H, hVH⟩ := V.exists_isCompl
  have hH : V.IsTopCompl H :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hVH
      (Submodule.isClosed_of_finiteDimensional V)
  obtain ⟨K, hK0, hK⟩ :=
    B.exists_tendsto_zero_eventually_norm_le_mul_norm_projectionOntoL_comp_of_broken hr hind hind'
      hρ hB hy₀ hz₀ hy hT hyz ι₀ hι₀ he₀ hy₀e hι he hz₀e
      (W.equivMapOfInjective _ (isInvertible_mfderiv_chart he hz₀e).injective) (fun _ ↦ rfl) hH
  set P := V.projectionOntoL H hH
  set X : ℕ → C →L[ℝ] E := fun n ↦
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n : C →L[ℝ] E)
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have hKP : Tendsto (fun n ↦ |K n| * ‖P‖) atTop (𝓝 0) := by
      simpa using hK0.abs.mul_const ‖P‖
    refine squeeze_zero_norm' ?_ (hKP.zero_mul_isBoundedUnder_le
      (g := fun n ↦ ‖X n (c n)‖) (by simpa only [Function.comp_def, norm_norm] using hc))
    filter_upwards [hK] with n hn
    refine (hn (c n)).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm _) (abs_nonneg _)
  refine ⟨hc0, squeeze_zero_norm (fun n ↦ ContinuousLinearMap.le_opNorm _ (c n)) ?_⟩
  exact isBoundedUnder_le_mul_tendsto_zero
    (by simpa only [Function.comp_def, norm_norm] using hι.norm.isBoundedUnder_le)
    (tendsto_norm_zero.comp hc0)

end NegGradientBoxChart

end SymplecticGeometry

end
