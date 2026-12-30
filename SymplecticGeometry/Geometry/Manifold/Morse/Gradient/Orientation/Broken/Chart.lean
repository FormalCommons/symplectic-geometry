/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxBroken
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Analysis.Normed.Operator.GraphLimit
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Chart readings near a once-broken trajectory

Let `B` be a box chart at a nondegenerate critical point `r`, and let orbits through points
`yₙ → y₀ ∈ W^s(r)` reach, after times `Tₙ → ∞`, points `zₙ = φ_{Tₙ} yₙ` tending to
`z₀ ∈ W^u(r)`, all `yₙ` lying in `W^s(q)`. Write `Dₙ` for the derivative of `φ_{Tₙ}` at `yₙ`,
and let `ιₙ : C →L[ℝ] T_{yₙ}M` tend, read in a chart at `y₀`, to a map `ι₀` from `C` onto the
normal space of `W^s(r)` at `y₀`.

Read the tangent spaces at `zₙ` in two charts at `z₀`: a chart `e`, in which the tangent space of
`W^u(r)` at `z₀` is carried by `D` onto a subspace `V` of `E` with a topological complement `H`,
and a slice chart `e'` of `W^s(q)` onto a subspace `L`. The passage past `r` (in the namespace
`SymplecticGeometry`,
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`)
gives maps `ψₙ : V →L[ℝ] H` whose graphs carry the readings in `e` of the images of `Dₙ ∘ ιₙ`.
Projected to the normal directions `E ⧸ L` of `W^s(q)` in `e'`, these graphs give maps
`Lₙ : V →L[ℝ] E ⧸ L`. This file collects what both
`SymplecticGeometry.IsMorseSmaleGradient.eventually_exists_basis_append_orientation_eq_of_broken`
and the existence of the vectors of the two blocks
(`SymplecticGeometry.IsMorseSmaleGradient.exists_tendsto_mfderiv_negGradientFlow_of_broken`) read
off these maps.

## Main results

* `SymplecticGeometry.exists_linearEquiv_mfderiv_chart_apply_and_isTopCompl`: the reading `V` in a
  chart `e` at `z` of a subspace `U` of the tangent space at `z`, the isomorphism `D : U ≃ V` that
  the differential of `e` gives, and a topological complement `H` of `V`;
* `SymplecticGeometry.NegGradientBoxChart.exists_tendsto_mkQL_graph_of_broken`: the graphs tend
  to `V`, the maps `Lₙ` tend to `L₀ = L.mkQL ∘L G ∘L V.subtypeL`, where `G` is the change of charts
  on tangent vectors at `z₀`, and eventually: the reading in `e` of `Dₙ (ιₙ c)` lies on the graph
  over its projection to `V`, `Lₙ` reads that projection as the class of `Dₙ (ιₙ c)` in the normal
  space of `W^s(q)` at `zₙ`, and the projection is a linear equivalence `C ≃ V` that carries the
  given orientation of `C` to the unstable orientation at `z₀`.

That `L₀` is onto, and what its kernel is, are proved in
`SymplecticGeometry/Geometry/Manifold/Morse/Gradient/Orientation/Broken/Transversality.lean`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A subspace of a tangent space, read in a chart.** For a chart `e` of the maximal `C¹` atlas
at `z`, the differential of `e` at `z` carries a subspace `U` of the tangent space `E` at `z` onto
a subspace `V` of `E`, through a linear equivalence `D : U ≃ V`, and `V` has a topological
complement `H`. -/
theorem exists_linearEquiv_mfderiv_chart_apply_and_isTopCompl {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {z : M} (hz : z ∈ e.source)
    (U : Submodule ℝ E) :
    ∃ (V H : Submodule ℝ E) (D : U ≃ₗ[ℝ] V),
      (∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z (v : E)) ∧ V.IsTopCompl H := by
  set de : TangentSpace 𝓘(ℝ, E) z →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z
  have hinj : Function.Injective ((de : TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] E) ∘ₗ U.subtype) :=
    (isInvertible_mfderiv_chart he hz).injective.comp Subtype.val_injective
  obtain ⟨H, hH⟩ :=
    (LinearMap.range ((de : TangentSpace 𝓘(ℝ, E) z →ₗ[ℝ] E) ∘ₗ U.subtype)).exists_isCompl
  -- `LinearEquiv.ofInjective_apply` followed by `LinearMap.comp_apply`, which `rw` cannot use since
  -- the composite is stated on the tangent space at `z`, which is `E` only by definition.
  exact ⟨_, H, LinearEquiv.ofInjective _ hinj, fun _ ↦ rfl,
    Submodule.IsCompl.isTopCompl_of_finiteDimensional hH⟩

namespace NegGradientBoxChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r q : M}

/-- **Chart readings near a once-broken trajectory.** Take the setting and the hypotheses of
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`, with all `yₙ`
in `W^s(q)`, and let `e'` be a chart of the maximal `C¹` atlas at `z₀` that is a slice chart of
`W^s(q)` onto a subspace `L`. Write `xₙ c` for the reading in `e` of `Dₙ (ιₙ c)`, where
`Dₙ` is the derivative of `φ_{Tₙ}` at `yₙ`, `P` for the projection onto `V` along `H`, and
`G x = de'_x ∘ (de_x)⁻¹`. Then there are maps `ψₙ : V →L[ℝ] H` such that

* `V.subtypeL + H.subtypeL ∘L ψₙ` tends to `V.subtypeL`;
* `Lₙ = L.mkQL ∘L G zₙ ∘L (V.subtypeL + H.subtypeL ∘L ψₙ)` tends to `L.mkQL ∘L G z₀ ∘L V.subtypeL`;
* eventually, for all `c`, `xₙ c` is the point `P (xₙ c) + ψₙ (P (xₙ c))` of the graph of `ψₙ`;
* eventually, when `zₙ` lies in the source of `e'`, `Lₙ (P (xₙ c))` is the class of `Dₙ (ιₙ c)`
  in the normal space of `W^s(q)` at `zₙ`, read in `e'`;
* eventually there is a continuous linear equivalence `F : C ≃L[ℝ] V` with `F c = P (xₙ c)` that
  carries `oC` to the image under `D` of `unstableSetOrientation g hf hr or` at `z₀`. -/
theorem exists_tendsto_mkQL_graph_of_broken (B : NegGradientBoxChart g hf r)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
    {y₀ z₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r) {y : ℕ → M} {T : ℕ → ℝ}
    (hyq : ∀ n, y n ∈ (negGradientFlow g hf).stableSet q)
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
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E)) (hH : V.IsTopCompl H)
    {L : Submodule ℝ E} {e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e' : z₀ ∈ e'.source)
    (hslice : IsSliceChart e' (L : Set E) ((negGradientFlow g hf).stableSet q)) :
    ∃ ψ : ℕ → V →L[ℝ] H,
      Tendsto (fun n ↦ V.subtypeL + H.subtypeL ∘L ψ n) atTop (𝓝 V.subtypeL) ∧
      Tendsto (fun n ↦ L.mkQL ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (negGradientFlow g hf (T n) (y n)) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))).inverse :
            E →L[ℝ] E) ∘L (V.subtypeL + H.subtypeL ∘L ψ n)) atTop
        (𝓝 (L.mkQL ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' z₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀).inverse : E →L[ℝ] E) ∘L V.subtypeL)) ∧
      (∀ᶠ n in atTop, ∀ c : C, (V.subtypeL + H.subtypeL ∘L ψ n) (V.projectionOntoL H hH
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c))) ∧
      (∀ᶠ n in atTop, ∀ (hn' : negGradientFlow g hf (T n) (y n) ∈ e'.source) (c : C),
        (L.mkQL ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (negGradientFlow g hf (T n) (y n)) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))).inverse :
            E →L[ℝ] E) ∘L (V.subtypeL + H.subtypeL ∘L ψ n)) (V.projectionOntoL H hH
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) =
        hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hn'
          (Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n))
          (Submodule.Quotient.mk
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) ∧
      ∀ᶠ n in atTop, ∃ F : C ≃L[ℝ] V,
        (∀ c, F c = V.projectionOntoL H hH
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) ∧
        oC.map _ F.toLinearEquiv = (unstableSetOrientation g hf hr or hz₀).map _ D := by
  obtain ⟨ψ, hψ, h3⟩ := B.eventually_orientation_map_mfderiv_negGradientFlow_of_broken hr hind
    hind' or hρ hB hy₀ hz₀ hy hT hyz ι₀ hι₀ oC hoC he₀ hy₀e hι he hz₀e D hD hH
  have hgraph : Tendsto (fun n ↦ V.subtypeL + H.subtypeL ∘L ψ n) atTop (𝓝 V.subtypeL) := by
    have hlim := (tendsto_const_nhds (x := V.subtypeL)).add
      ((tendsto_const_nhds (x := H.subtypeL)).clm_comp hψ)
    rwa [ContinuousLinearMap.comp_zero, add_zero] at hlim
  -- The reading in `e` of `Dₙ (ιₙ c)` lies on the graph of `ψ n`, so it is recovered from its
  -- projection to `V`.
  have hx : ∀ᶠ n in atTop, ∀ c : C, (V.subtypeL + H.subtypeL ∘L ψ n) (V.projectionOntoL H hH
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)) := by
    filter_upwards [h3] with n ⟨hrange, _⟩ c
    exact Submodule.subtypeL_add_subtypeL_comp_apply_projectionOntoL_of_mem_range hH
      (hrange ▸ Submodule.mem_map_of_mem ⟨c, rfl⟩)
  refine ⟨ψ, hgraph, ((continuousAt_const (y := L.mkQL)).clm_comp
      (ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart
        (contMDiffAt_of_mem_maximalAtlas he' hz₀e') he hz₀e)).tendsto.comp hyz |>.clm_comp hgraph,
    hx, ?_, ?_⟩
  · filter_upwards [hx, hyz.eventually (e.open_source.mem_nhds hz₀e)] with n hxn hne hn' c
    simp only [ContinuousLinearMap.comp_apply, hxn c]
    exact hslice.mkQ_mfderiv_comp_inverse_mfderiv_apply one_ne_zero he he'
      L.isClosed_of_finiteDimensional hne hn'
      (Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n)) _
  · filter_upwards [h3] with n ⟨_, F, hF, hoF⟩
    refine ⟨F, fun c ↦ ?_, hoF⟩
    rw [← ContinuousLinearEquiv.coe_coe, hF]
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as
    -- `E`; the two sides agree by unfolding the composition.
    rfl

end NegGradientBoxChart

end SymplecticGeometry

end
