/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxBroken
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Transversality
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension

/-!
# The sign of the second block near a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale, `r` and `q` nondegenerate critical points
with `ind r = m₂ + 1 + ind q`, and let orbits through points `yₙ → y₀ ∈ W^s(r)` of `W^s(q)` reach,
after times `Tₙ → ∞`, points `zₙ = φ_{Tₙ} yₙ` tending to `z₀ ∈ W^u(r) ∩ W^s(q)`. Write `Dₙ` for
the derivative of `φ_{Tₙ}` at `yₙ`. Let `ιₙ : C →L[ℝ] T_{yₙ}M` and the orientation `oC` of `C` be
as in `NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
`oC` is matched at `y₀` with the coorientation of `W^s(r)`.

This file shows that the orientation `oC` is read off two blocks of vectors of `C`: vectors
`c' n j`, `j < m₂ + 1`, with `Dₙ (ιₙ (c' n j))` tangent to `W^s(q)` at `zₙ` and tending, read in a
chart at `z₀`, to a basis of the tangent space of `W^u(r) ∩ W^s(q)` at `z₀` positive for
`unstableSetInterStableSetOrientation`; followed by vectors `w n l` whose images under `Dₙ ∘ ιₙ`
form a basis of the normal space of `W^s(q)` at `zₙ` positive for its coorientation. Eventually
these vectors form a basis of `C` positive for `oC`. Neither block needs to converge in `C`, and
the second need not converge at all.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.eventually_exists_basis_append_orientation_eq_of_broken`:
  the second block followed by the lifts of the coorientation is eventually a basis of `C`
  positive for `oC`.

The proof reads everything in the subspace `V` of `E` that represents the tangent space of
`W^u(r)` at `z₀` in a chart `e`, with a complement `H` of `V`. The passage past `r`
(`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`)
gives graphs `v + ψₙ v`, `ψₙ → 0`, carrying the image of `C`, and linear equivalences `Fₙ : C ≃ V`
that carry `oC` to the unstable orientation at `z₀`. A slice chart `e'` of `W^s(q)` at `z₀` gives
maps `Lₙ : V → E ⧸ L`, the readings of the graphs projected to the normal directions of `W^s(q)`;
they tend to a surjection `L₀`. These readings are those of
`SymplecticGeometry.NegGradientBoxChart.exists_tendsto_mkQL_graph_of_broken`. A positive basis
of the tangent space of `W^u(r) ∩ W^s(q)` at `z₀`,
read in `e`, is a basis of the kernel of `L₀` that, with the coorientation of `W^s(q)` read in
`e'`, induces on `V` the image of the unstable orientation (in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`,
`exists_basis_ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_and_shortExact_eq`).
The vectors `Fₙ (c' n j)` lie in the kernel of `Lₙ`, and the `Lₙ (Fₙ (w n l))` are the readings of
the coorientation at `zₙ` (`TauCeti.IsSliceChart.mkQ_mfderiv_comp_inverse_mfderiv_apply`), which
agree with its reading at `z₀` (`SymplecticGeometry.eventually_map_stableCoorientation_eq`). The
limit lemma `Orientation.eventually_exists_basis_append_orientation_eq_shortExact_of_tendsto` then
orients the basis of `V` that they form, and `Fₙ` carries it back to `C`.

The argument has the shape of Tau Ceti's
`IsAdaptedPseudoGradient.eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken`
(namespace `TauCeti`), for an adapted pseudo-gradient: there the comparison maps near the broken
trajectory tend to a surjection whose short exact sequence orients the limit, their convergence
coming from the limits of normal coordinates and of frames carried along the flow
(`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken` and
`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`, in
`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Frame.lean`). For any metric those limits do not
exist; the maps `Lₙ`, built from the graphs `v + ψₙ v` of the passage past `r`, take the place of
the comparison maps, and the comparison of orientations along that passage supplies the sign.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r q : M}

/-- **Near a once-broken trajectory, the second block and the lifts are positive in the
complement.** Take the setting and the hypotheses of
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
a box chart `B` at `r` reading `W^s(r)` and `W^u(r)` on a closed ball, `yₙ → y₀ ∈ W^s(r)` and
`Tₙ → ∞` with `zₙ = φ_{Tₙ} yₙ → z₀ ∈ W^u(r)`, maps `ιₙ : C →L[ℝ] T_{yₙ}M` tending in a chart at `y₀`
to `ι₀`, and the orientation `oC` of `C` that `ι₀` matches with `stableCoorientation g hf hr or`.
Let moreover the negative gradient be Morse–Smale, `q` a nondegenerate critical point with
`ind r = m₂ + 1 + ind q` and `oq` an orientation of its unstable tangent space, `z₀ ∈ W^s(q)` and
all `yₙ ∈ W^s(q)`. Let `e` be a chart of the maximal `C¹` atlas at `z₀`, `b` a basis of the tangent
space of `W^u(r) ∩ W^s(q)` at `z₀` positive for `unstableSetInterStableSetOrientation`, and

* `c' n : Fin (m₂ + 1) → C` vectors with `Dₙ (ιₙ (c' n j))` eventually tangent to `W^s(q)`
  at `zₙ`, whose readings through the differential of `e` tend to those of `b`, where `Dₙ` is
  the derivative of `φ_{Tₙ}` at `yₙ`;
* `w n : Fin (ind q) → C` vectors such that, eventually, the classes of the `Dₙ (ιₙ (w n l))` form
  a basis of the normal space of `W^s(q)` at `zₙ` positive for `stableCoorientation g hf hq oq`.

Then eventually `c' n` followed by `w n` is a basis of `C` positive for `oC`, reindexed by `hk`. -/
theorem eventually_exists_basis_append_orientation_eq_of_broken (h : IsMorseSmaleGradient g f)
    (B : NegGradientBoxChart g hf r) (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {m₂ : ℕ} (hk : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    {y₀ z₀ : M} (hy₀ : y₀ ∈ Flow.stableSet (negGradientFlow g hf) r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    {y : ℕ → M} {T : ℕ → ℝ} (hyq : ∀ n, y n ∈ (negGradientFlow g hf).stableSet q)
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
    (hz₀e : z₀ ∈ e.source)
    (b : Module.Basis (Fin (m₂ + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀)))
    (hb : b.orientation = h.unstableSetInterStableSetOrientation hf hr hq or oq hk hz₀)
    {c' : ℕ → Fin (m₂ + 1) → C}
    (hc'S : ∀ᶠ n in atTop, ∀ j,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c' n j)) ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
        (negGradientFlow g hf (T n) (y n))))
    (hc' : Tendsto (fun n j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c' n j)))) atTop
      (𝓝 fun j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (b j : E)))
    {w : ℕ → Fin (manifoldMorseIndex 𝓘(ℝ, E) f q) → C}
    (hw : ∀ᶠ n in atTop, ∃ β : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
        (TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
            (negGradientFlow g hf (T n) (y n)))),
      (∀ l, β l = Submodule.Quotient.mk
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (w n l)))) ∧
        β.orientation = stableCoorientation g hf hq oq
          (Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n))) :
    ∀ᶠ n in atTop, ∃ Bc : Module.Basis (Fin (m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ C,
      ⇑Bc = Fin.append (c' n) (w n) ∧
        Bc.orientation = Orientation.reindex ℝ C (finCongr hk) oC := by
  have hr0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints
  have hq0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints
  have hzq (n : ℕ) : negGradientFlow g hf (T n) (y n) ∈ (negGradientFlow g hf).stableSet q :=
    Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n)
  -- The reading `V` in `e` of the tangent space of `W^u(r)` at `z₀`, and a complement `H` of it.
  set U := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
  set de : TangentSpace 𝓘(ℝ, E) z₀ →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀
  have hinj : Function.Injective ((de : TangentSpace 𝓘(ℝ, E) z₀ →ₗ[ℝ] E) ∘ₗ U.subtype) :=
    (isInvertible_mfderiv_chart he hz₀e).injective.comp Subtype.val_injective
  set V := LinearMap.range ((de : TangentSpace 𝓘(ℝ, E) z₀ →ₗ[ℝ] E) ∘ₗ U.subtype)
  set D : U ≃ₗ[ℝ] V := LinearEquiv.ofInjective _ hinj
  -- `LinearEquiv.ofInjective_apply` followed by `LinearMap.comp_apply`, which `rw` cannot use since
  -- the composite is stated on the tangent space at `z₀`, which is `E` only by definition.
  have hD (v : U) : (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E) := rfl
  obtain ⟨H, hH⟩ := V.exists_isCompl
  have hH' := Submodule.IsCompl.isTopCompl_of_finiteDimensional hH
  set P := V.projectionOntoL H hH'
  -- A slice chart of `W^s(q)` at `z₀`.
  obtain ⟨L, -, hL⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow (g := g) hf hq
  obtain ⟨e', hz₀e', he', hslice⟩ := hL 1 hf z₀ hz₀.2
  -- An instance: the quotient norm on `E ⧸ L` used below needs `L` closed.
  have : IsClosed (L : Set E) := L.isClosed_of_finiteDimensional
  -- The passage past `r`, read in `e` and `e'`: the readings `Lₙ` of the graphs, projected to
  -- `E ⧸ L`, tend to `L₀`.
  obtain ⟨ψ, -, hLn, -, hread, hF⟩ := B.exists_tendsto_mkQL_graph_of_broken hr hind hind' or hρ hB
    hy₀ hz₀.1 hyq hy hT hyz ι₀ hι₀ oC hoC he₀ hy₀e hι he hz₀e D hD hH' he' hz₀e' hslice
  let Ln : ℕ → V →L[ℝ] E ⧸ L := fun n ↦ L.mkQL ∘L
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (negGradientFlow g hf (T n) (y n)) ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))).inverse :
      E →L[ℝ] E) ∘L (V.subtypeL + H.subtypeL ∘L ψ n)
  have hL₀ := h.surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL hr0 hq0 hz₀ he hz₀e
    he' hz₀e' hslice D hD
  -- The images of `b` in `V` form a basis of the kernel of `L₀`, oriented as the unstable set.
  obtain ⟨b₀, hb₀, hseq⟩ :=
    h.exists_basis_ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_and_shortExact_eq hr hq
      or oq hk hz₀ he hz₀e he' hz₀e' hslice D hD b hb
  -- The vectors of the two blocks, read in `V`.
  let v : ℕ → Fin (m₂ + 1) → V := fun n j ↦ P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e
    (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c' n j))))
  let w' : ℕ → Fin (manifoldMorseIndex 𝓘(ℝ, E) f q) → V := fun n l ↦ P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e
    (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (w n l))))
  have hvL : ∀ᶠ n in atTop, ∀ j, Ln n (v n j) = 0 := by
    filter_upwards [hread, hc'S, hyz.eventually (e'.open_source.mem_nhds hz₀e')]
      with n hn hS hn' j
    -- `hn` is stated on the composite that `Ln n` names, so it is matched up to unfolding `Ln`.
    rw [show Ln n (v n j) = _ from hn hn' (c' n j), (Submodule.Quotient.mk_eq_zero _).2 (hS j)]
    exact LinearEquiv.map_zero _
  have hv : Tendsto v atTop (𝓝 fun j ↦ (b₀ j : V)) := by
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    rw [← V.projectionOntoL_apply_left hH' (b₀ j : V), hb₀]
    exact (P.continuous.tendsto _).comp (tendsto_pi_nhds.1 hc' j)
  set eW := hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hz₀e' hz₀.2
  have hcq : Module.finrank ℝ (E ⧸ L) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
    eW.finrank_eq.symm.trans (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf
      hq hz₀.2)
  have hw' : ∀ᶠ n in atTop, ∃ β : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ (E ⧸ L),
      ⇑β = Ln n ∘ w' n ∧
        β.orientation = (stableCoorientation g hf hq oq hz₀.2).map _ eW := by
    filter_upwards [hw, hread, hyz.eventually (e'.open_source.mem_nhds hz₀e'),
      hyz.eventually (eventually_map_stableCoorientation_eq hq oq hz₀.2 he' hslice hz₀e')]
      with n ⟨β, hβ, hβo⟩ hn hn' hst
    refine ⟨β.map (hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hn'
      (hzq n)), funext fun l ↦ ?_, ?_⟩
    · simp only [Module.Basis.map_apply, Function.comp_apply, hβ]
      exact (hn hn' (w n l)).symm
    · rw [Module.Basis.orientation_map, hβo]
      exact hst (hzq n) hn'
  have key := Orientation.eventually_exists_basis_append_orientation_eq_shortExact_of_tendsto hLn
    hL₀ hcq b₀ hv hvL _ hw'
  filter_upwards [key, hF] with n ⟨Bv, hBv, hBo⟩ ⟨F, hFc, hoF⟩
  refine ⟨Bv.map F.symm.toLinearEquiv, ?_, ?_⟩
  · ext i
    refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) i <;>
      simp only [Module.Basis.map_apply, hBv, Fin.append_left, Fin.append_right, v, w',
        ContinuousLinearEquiv.coe_toLinearEquiv] <;>
      exact F.symm_apply_eq.2 (hFc _).symm
  · rw [Module.Basis.orientation_map, hBo, hseq, Orientation.map_reindex, ← hoF,
      ← Orientation.map_reindex, ContinuousLinearEquiv.toLinearEquiv_symm, Orientation.map_symm_map]

end IsMorseSmaleGradient

end SymplecticGeometry

end
