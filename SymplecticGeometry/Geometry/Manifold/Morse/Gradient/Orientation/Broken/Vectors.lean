/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxBroken
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Analysis.Normed.Operator.GraphLimit
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Transversality
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The vectors of the two blocks near a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale, `r` and `q` nondegenerate critical points
with `0 < ind r`, and let orbits through points `yₙ → y₀ ∈ W^s(r)` of `W^s(q)` reach,
after times `Tₙ → ∞`, points `zₙ = φ_{Tₙ} yₙ` tending to `z₀ ∈ W^u(r) ∩ W^s(q)`. Write `Dₙ` for
the derivative of `φ_{Tₙ}` at `yₙ` and `Sₙ` for the tangent space of `W^s(q)` at `zₙ`. Let
`ιₙ : C →L[ℝ] T_{yₙ}M` tend, read in a chart at `y₀`, to a map `ι₀` that is an isomorphism from
`C` onto the normal space of `W^s(r)` at `y₀`, and write `Gₙ` for the image of `Dₙ ∘ ιₙ`.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`,
`eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken` reads the
orientation of `W^u(p) ∩ W^s(q)`, for a critical point `p` above `r`, near a trajectory
broken at `r`, on two blocks of vectors, which it takes as hypotheses.
This file shows that such vectors exist.

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken`: eventually
  `Gₙ + Sₙ` is the whole tangent space at `zₙ`, and `Dₙ ∘ ιₙ` is injective;
* `eventually_forall_exists_mfderiv_negGradientFlow_sub_mem_of_broken`: eventually, for every
  tangent vector `k` at `yₙ` there is a `c ∈ C` with `Dₙ (k - ιₙ c) ∈ Sₙ`, which gives the first
  block;
* `eventually_finrank_range_inf_eq_of_broken`: if `ind r = m₂ + 1 + ind q`,
  eventually `Gₙ ∩ Sₙ` has dimension `m₂ + 1`;
* `exists_tendsto_mfderiv_negGradientFlow_of_broken`: every finite family `b` of tangent vectors
  of `W^u(r) ∩ W^s(q)` at `z₀` is, read in a chart at `z₀`, the limit of vectors `Dₙ (ιₙ (cₙ j))`
  of `Gₙ ∩ Sₙ`, which gives the second block.

The proof reads the tangent spaces at `zₙ` in a chart `e` at `z₀` and in a slice chart `e'` of
`W^s(q)` at `z₀`, as `eventually_exists_basis_append_orientation_eq_of_broken` does, in the same
namespace. The passage past `r` (in the namespace `SymplecticGeometry`,
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`) makes the
reading of `Gₙ` in `e` the graph of a map `ψₙ → 0` over the reading `V` of the tangent space of
`W^u(r)` at `z₀`, through an isomorphism `Fₙ : C ≃ V`. Projected to the normal directions of
`W^s(q)` in `e'`, these graphs give maps `Lₙ : V → E ⧸ L` that tend to the reading `L₀` of the map
from the tangent space of `W^u(r)` to the normal space of `W^s(q)` at `z₀`; `L₀` is onto, with
kernel the reading of the tangent space of `W^u(r) ∩ W^s(q)`, by transversality at `z₀`
(`surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL` and
`ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL`, in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`). Surjectivity onto a finite-dimensional space is an
open condition (`TauCeti.isOpen_setOf_surjective`), and the kernel vectors of `L₀` are limits of
kernel vectors of the `Lₙ` (`ContinuousLinearMap.exists_tendsto_mem_ker_of_surjective`); `Fₙ⁻¹`
brings both back to `C`.

Tau Ceti proves the counterparts of these limits for an adapted pseudo-gradient from the limits of
normal coordinates and of frames carried along the flow
(`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken` and
`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`, in
`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Frame.lean`). For any metric those limits need not
exist, and the proof here does not follow them: the graphs of the passage past `r` take their
place.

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

variable (h : IsMorseSmaleGradient g f) (B : NegGradientBoxChart g hf r)
  (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
  (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
  (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
  {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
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
  {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
  (hy₀e : y₀ ∈ e₀.source) {ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n)}
  (hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
    (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)))

include h B hr hind hind' hρ hB hq hy₀ hz₀ hyq hy hT hyz hι₀ he₀ hy₀e hι

/-- The facts of this file, read in a chart `e` at `z₀`: eventually `Dₙ ∘ ιₙ` is injective and
onto the normal space of `W^s(q)` at `zₙ`, and every tangent vector of `W^u(r) ∩ W^s(q)` at `z₀`
is, read in `e`, the limit of vectors `Dₙ (ιₙ (cₙ))` tangent to `W^s(q)`. -/
private theorem eventually_surjective_and_exists_tendsto_of_broken
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) :
    (∀ᶠ n in atTop, Function.Surjective (fun c : C ↦
        (Submodule.Quotient.mk
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)) :
          TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
              (negGradientFlow g hf (T n) (y n))))) ∧
      Function.Injective (fun c : C ↦
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c))) ∧
    ∀ v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀),
      ∃ c : ℕ → C, (∀ᶠ n in atTop,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n)) ∈
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
              (negGradientFlow g hf (T n) (y n)))) ∧
        Tendsto (fun n ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n)))) atTop
          (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E))) := by
  have hr0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints
  have hq0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints
  have hzq (n : ℕ) : negGradientFlow g hf (T n) (y n) ∈ (negGradientFlow g hf).stableSet q :=
    Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n)
  -- Orientations `or` of the unstable tangent space at `r` and `oC` of `C`, matched by `ι₀`; the
  -- passage past `r` needs them, though the statement does not.
  let or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) :=
    (Module.finBasisOfFinrankEq ℝ _ (finrank_unstableTangent (g := g) (hf := hf) hr)).orientation
  let oC : Orientation ℝ C (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) :=
    (Orientation.map _ (LinearEquiv.ofBijective _ hι₀)).symm (stableCoorientation g hf hr or hy₀)
  have hoC : oC.map _ (LinearEquiv.ofBijective _ hι₀) = stableCoorientation g hf hr or hy₀ :=
    Equiv.apply_symm_apply _ _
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
  -- The passage past `r`.
  obtain ⟨ψ, hψ, h3⟩ := B.eventually_orientation_map_mfderiv_negGradientFlow_of_broken hr hind
    hind' or hρ hB hy₀ hz₀.1 hy hT hyz ι₀ hι₀ oC hoC he₀ hy₀e hι he hz₀e D hD hH'
  -- A slice chart of `W^s(q)` at `z₀`.
  obtain ⟨L, -, hL⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow (g := g) hf hq
  obtain ⟨e', hz₀e', he', hslice⟩ := hL 1 hf z₀ hz₀.2
  have : IsClosed (L : Set E) := L.isClosed_of_finiteDimensional
  -- The readings `Lₙ` of the graphs, projected to `E ⧸ L`, and their limit `L₀`.
  let G : M → E →L[ℝ] E := fun x ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' x ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x).inverse
  let Ln : ℕ → V →L[ℝ] E ⧸ L := fun n ↦
    L.mkQL ∘L G (negGradientFlow g hf (T n) (y n)) ∘L (V.subtypeL + H.subtypeL ∘L ψ n)
  let L₀ : V →L[ℝ] E ⧸ L := L.mkQL ∘L G z₀ ∘L V.subtypeL
  have hgraph : Tendsto (fun n ↦ V.subtypeL + H.subtypeL ∘L ψ n) atTop (𝓝 V.subtypeL) := by
    have hlim := (tendsto_const_nhds (x := V.subtypeL)).add
      ((tendsto_const_nhds (x := H.subtypeL)).clm_comp hψ)
    rwa [ContinuousLinearMap.comp_zero, add_zero] at hlim
  have hLn : Tendsto Ln atTop (𝓝 L₀) :=
    (((continuousAt_const (y := L.mkQL)).clm_comp
        (ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart
          (contMDiffAt_of_mem_maximalAtlas he' hz₀e')
          he hz₀e)).tendsto.comp hyz).clm_comp hgraph
  have hL₀ : Function.Surjective L₀ :=
    h.surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL hr0 hq0 hz₀ he hz₀e he'
      hz₀e' hslice D hD
  -- `Lₙ` reads the image of a vector of `C` as its class in the normal space of `W^s(q)` at `zₙ`.
  have hread : ∀ᶠ n in atTop, ∀ (hn' : negGradientFlow g hf (T n) (y n) ∈ e'.source) (c : C),
      Ln n (P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)))) =
      hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hn' (hzq n)
        (Submodule.Quotient.mk
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c))) := by
    filter_upwards [h3, hyz.eventually (e.open_source.mem_nhds hz₀e)] with n ⟨hrange, _⟩ hne hn' c
    set x : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c))
    -- `x` lies on the graph of `ψ n`, so it is recovered from its projection to `V`.
    have hx : (V.subtypeL + H.subtypeL ∘L ψ n) (P x) = x :=
      Submodule.subtypeL_add_subtypeL_comp_apply_projectionOntoL_of_mem_range hH'
        (hrange ▸ Submodule.mem_map_of_mem ⟨c, rfl⟩)
    simp only [Ln, G, ContinuousLinearMap.comp_apply, hx]
    exact hslice.mkQ_mfderiv_comp_inverse_mfderiv_apply one_ne_zero he he'
      L.isClosed_of_finiteDimensional hne hn' (hzq n) _
  -- At each `n` where the passage gives an isomorphism `F : C ≃ V`, it is the projection to `V`
  -- of the reading in `e`.
  have hFc : ∀ᶠ n in atTop, ∀ F : C ≃L[ℝ] V, (F : C →L[ℝ] V) = P ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n → ∀ c,
      F c = P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c))) :=
    Eventually.of_forall fun n F hF c ↦ by
      rw [← ContinuousLinearEquiv.coe_coe, hF]
      -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as
      -- `E`; the two sides agree by unfolding the composition.
      rfl
  refine ⟨?_, fun v ↦ ?_⟩
  · filter_upwards [h3, hread, hFc, hyz.eventually (e'.open_source.mem_nhds hz₀e'),
      hLn.eventually (isOpen_setOf_surjective.mem_nhds hL₀)]
      with n ⟨_, F, hF, _⟩ hn hFn hn' hs
    refine ⟨fun w ↦ ?_, fun c₁ c₂ hc ↦ F.injective ?_⟩
    · set Φ := hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hn'
        (hzq n)
      obtain ⟨u, hu⟩ := hs (Φ w)
      refine ⟨F.symm u, Φ.injective ?_⟩
      simp only
      rw [← hn hn', ← hFn F hF, ContinuousLinearEquiv.apply_symm_apply, hu]
    · simp only at hc
      rw [hFn F hF, hFn F hF, hc]
  · -- The image of `v` in `V` lies in the kernel of `L₀`, so it is a limit of kernel vectors of
    -- the `Lₙ`.
    set v' : U := Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (q := q) (z := z₀)) v
    have hker : L₀ (D v') = 0 := by
      have hmem : D v' ∈ LinearMap.ker (L₀ : V →ₗ[ℝ] E ⧸ L) := by
        rw [h.ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL hr hq hz₀ he hz₀e he'
          hz₀e' hslice D hD]
        exact ⟨v, rfl⟩
      exact LinearMap.mem_ker.1 hmem
    obtain ⟨u, hu, huL⟩ := ContinuousLinearMap.exists_tendsto_mem_ker_of_surjective hLn hL₀ hker
    -- Pull the kernel vectors back to `C` through the isomorphisms of the passage.
    have hc0 (n : ℕ) : ∃ c : C, ∀ F : C ≃L[ℝ] V, (F : C →L[ℝ] V) = P ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n → F c = u n := by
      by_cases hex : ∃ F : C ≃L[ℝ] V, (F : C →L[ℝ] V) = P ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n)) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n
      · obtain ⟨F, hF⟩ := hex
        refine ⟨F.symm (u n), fun F' hF' ↦ ?_⟩
        rw [ContinuousLinearEquiv.coe_inj.1 (hF'.trans hF.symm),
          ContinuousLinearEquiv.apply_symm_apply]
      · exact ⟨0, fun F hF ↦ absurd ⟨F, hF⟩ hex⟩
    choose c hc using hc0
    -- Eventually the reading of `Dₙ (ιₙ (c n))` in `e` is the point of the graph over `u n`.
    have hx : ∀ᶠ n in atTop, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n))) =
        (V.subtypeL + H.subtypeL ∘L ψ n) (u n) ∧
        P (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n)))) = u n := by
      filter_upwards [h3, hFc] with n ⟨hrange, F, hF, _⟩ hFn
      have hP := (hFn F hF (c n)).symm.trans (hc n F hF)
      refine ⟨?_, hP⟩
      rw [← hP]
      exact (Submodule.subtypeL_add_subtypeL_comp_apply_projectionOntoL_of_mem_range hH'
        (hrange ▸ Submodule.mem_map_of_mem ⟨c n, rfl⟩)).symm
    refine ⟨c, ?_, ?_⟩
    · filter_upwards [hx, hread, huL, hyz.eventually (e'.open_source.mem_nhds hz₀e')]
        with n ⟨_, hP⟩ hn hu0 hn'
      refine (Submodule.Quotient.mk_eq_zero _).1 <| (LinearEquiv.map_eq_zero_iff
        (hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hn'
          (hzq n))).1 ?_
      rw [← hn hn', hP, hu0]
    · have hlim : Tendsto (fun n ↦ (V.subtypeL + H.subtypeL ∘L ψ n) (u n)) atTop
          (𝓝 (V.subtypeL (D v'))) :=
        (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hgraph.prodMk_nhds hu)
      rw [Submodule.subtypeL_apply, hD] at hlim
      exact hlim.congr' (hx.mono fun n hn ↦ hn.1.symm)

/-- **Near a once-broken trajectory, `Gₙ + Sₙ` is the whole tangent space.** Take the setting of
`NegGradientBoxChart.eventually_orientation_map_mfderiv_negGradientFlow_of_broken`:
a box chart `B` at `r` reading `W^s(r)` and `W^u(r)` on a closed ball, `yₙ → y₀ ∈ W^s(r)` and
`Tₙ → ∞` with `zₙ = φ_{Tₙ} yₙ → z₀ ∈ W^u(r)`, and maps `ιₙ : C →L[ℝ] T_{yₙ}M` tending in a chart at
`y₀` to a map `ι₀` that is an isomorphism from `C` onto the normal space of `W^s(r)` at `y₀`. Let
moreover `0 < ind r`, the negative gradient be Morse–Smale, `q` a nondegenerate critical point,
`z₀ ∈ W^s(q)` and all `yₙ ∈ W^s(q)`. Then eventually the map
`c ↦ [Dₙ (ιₙ c)]` from `C` to the normal space of `W^s(q)` at `zₙ` is onto, where `Dₙ` is the
derivative of `φ_{Tₙ}` at `yₙ`, and `Dₙ ∘ ιₙ` is injective. -/
theorem eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken :
    ∀ᶠ n in atTop, Function.Surjective (fun c : C ↦
        (Submodule.Quotient.mk
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)) :
          TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
              (negGradientFlow g hf (T n) (y n))))) ∧
      Function.Injective (fun c : C ↦
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n c)) :=
  (eventually_surjective_and_exists_tendsto_of_broken h B hr hind hind' hρ hB hq hy₀ hz₀ hyq hy
    hT hyz ι₀ hι₀ he₀ hy₀e hι (IsManifold.chart_mem_maximalAtlas z₀) (mem_chart_source E z₀)).1

/-- **Near a once-broken trajectory, the first block exists.** In the setting of
`eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken`,
eventually every tangent vector `k` at `yₙ` has a `c ∈ C` with `Dₙ (k - ιₙ c)` tangent to `W^s(q)`
at `zₙ`. -/
theorem eventually_forall_exists_mfderiv_negGradientFlow_sub_mem_of_broken :
    ∀ᶠ n in atTop, ∀ k : TangentSpace 𝓘(ℝ, E) (y n), ∃ c : C,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (k - ι n c) ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf (T n) (y n))) := by
  filter_upwards [eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken h B hr
    hind hind' hρ hB hq hy₀ hz₀ hyq hy hT hyz ι₀ hι₀ he₀ hy₀e hι] with n ⟨hs, _⟩ k
  obtain ⟨c, hc⟩ := hs (Submodule.Quotient.mk
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) k))
  refine ⟨c, ?_⟩
  rw [map_sub]
  exact (Submodule.Quotient.eq _).1 hc.symm

omit hind in
/-- **Near a once-broken trajectory, `Gₙ ∩ Sₙ` has dimension `m₂ + 1`.** In the setting of
`eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken`, but with
`ind r = m₂ + 1 + ind q` in place of `0 < ind r`, eventually the image of `Dₙ ∘ ιₙ` meets the
tangent space of `W^s(q)` at `zₙ` in a subspace of dimension `m₂ + 1`. -/
theorem eventually_finrank_range_inf_eq_of_broken {m₂ : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) :
    ∀ᶠ n in atTop, Module.finrank ℝ ↥(LinearMap.range
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n : C →L[ℝ] E) :
          C →ₗ[ℝ] E) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf (T n) (y n)))) = m₂ + 1 := by
  have hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r := by omega
  have hC : Module.finrank ℝ C = manifoldMorseIndex 𝓘(ℝ, E) f r :=
    (LinearEquiv.ofBijective _ hι₀).finrank_eq.trans
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hr hy₀)
  have : FiniteDimensional ℝ C := Module.Finite.equiv (LinearEquiv.ofBijective _ hι₀).symm
  filter_upwards [eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken h B hr
    hind hind' hρ hB hq hy₀ hz₀ hyq hy hT hyz ι₀ hι₀ he₀ hy₀e hι] with n ⟨hs, hi⟩
  set S : Submodule ℝ E :=
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
    (negGradientFlow g hf (T n) (y n)))
  set A : C →ₗ[ℝ] E :=
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) ∘L ι n : C →L[ℝ] E) :
      C →ₗ[ℝ] E)
  -- `Gₙ ∩ Sₙ` is the image under the injective `A` of the kernel of `[A]`, which is onto.
  -- `A` and `[A]` are the maps of `hi` and `hs`, read with values in `E` rather than in the
  -- tangent space at `zₙ`, which is `E` only by definition, so `simp` cannot match them.
  have hAi : Function.Injective A := hi
  have hAs : Function.Surjective (S.mkQ ∘ₗ A) := hs
  rw [← Submodule.map_comap_eq, ← (Submodule.equivMapOfInjective A hAi _).finrank_eq,
    ← Submodule.ker_mkQ S, ← LinearMap.ker_comp]
  have h1 := (S.mkQ ∘ₗ A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hAs, finrank_top] at h1
  have h2 : Module.finrank ℝ (E ⧸ S) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
    finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq
      (Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyq n))
  omega

/-- **Near a once-broken trajectory, the second block exists.** In the setting of
`eventually_surjective_mk_and_injective_mfderiv_negGradientFlow_of_broken`,
let `e` be a chart of the maximal `C¹` atlas at `z₀`, and `b` a finite family of tangent vectors of
`W^u(r) ∩ W^s(q)` at `z₀`. Then there are vectors `c n j ∈ C` such that `Dₙ (ιₙ (c n j))` is
eventually tangent to `W^s(q)` at `zₙ` and, read through the differential of `e`, tends to
`b j` read in the same way. -/
theorem exists_tendsto_mfderiv_negGradientFlow_of_broken
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {κ : Type*} [Finite κ]
    (b : κ → Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀)) :
    ∃ c : ℕ → κ → C, (∀ᶠ n in atTop, ∀ j,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n j)) ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
            (negGradientFlow g hf (T n) (y n)))) ∧
      Tendsto (fun n j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (c n j)))) atTop
        (𝓝 fun j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (b j : E)) := by
  choose c hcS hc using fun j ↦ (eventually_surjective_and_exists_tendsto_of_broken h B hr hind
    hind' hρ hB hq hy₀ hz₀ hyq hy hT hyz ι₀ hι₀ he₀ hy₀e hι he hz₀e).2 (b j)
  exact ⟨fun n j ↦ c j n, eventually_all.2 hcS, tendsto_pi_nhds.2 hc⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
