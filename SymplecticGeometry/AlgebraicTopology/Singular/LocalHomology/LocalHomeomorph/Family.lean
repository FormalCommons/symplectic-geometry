/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalDegreeFibre
import SymplecticGeometry.Topology.MetricSpace.Tube

/-!
# Continuous families of local homeomorphisms are injective on a common neighbourhood

Let `M` and `N` be charted on a finite-dimensional real normed space `E`, let `P` be a topological
space and let `Φ : C(P × M, N)` be such that every `Φ.curry t` is a local homeomorphism. Each
`Φ.curry t` is injective near each point, but the neighbourhood depends on `t`. This file shows
that for `t` near a given `t₀` one neighbourhood `W` of a point `x` serves for all of them:
`∃ W ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, Set.InjOn (Φ.curry t) W`
(`ContinuousMap.exists_mem_nhds_eventually_injOn_curry`).

This is a degree argument; pointwise local injectivity does not give it. Read in charts, the maps
become maps `G t` from an open set of `E` to `E`. Take a closed ball `closedBall c ρ` about the
chart value `c` of `x` on which `G t₀` is injective. On the sphere `sphere c ρ`, the values of
`G t₀` keep a positive distance from `G t₀ c`, hence from every `z` near it, and for `t` near
`t₀` the map `G t` is uniformly close to `G t₀` on that compact sphere
(`IsCompact.exists_pos_le_dist_and_eventually_dist_lt`). By Rouché's principle
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_norm_sub_lt`), `G t` and `G t₀` have
the same local degree on the ball `ball c ρ` at `z`. For a local homeomorphism on a preconnected
set, the absolute value of that degree is the number of points of the fibre
(`TauCeti.HomologicalOrientation.natAbs_localDegree_restrict_eq_ncard`), so the two fibres in the
ball have the same size. For the injective `G t₀` the fibre has at most one point, so the same
holds for `G t`
(`TauCeti.HomologicalOrientation.subsingleton_preimage_singleton_inter_of_norm_sub_lt`, applied
in `SymplecticGeometry.exists_pos_eventually_subsingleton_preimage_inter_ball`). The orientations
that the local degree needs are those of the simply connected space `E`
(`TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace`) and of its open subsets
(`TauCeti.HomologicalOrientation.comap`); the spaces `M` and `N` need not be orientable.

Tau Ceti states these local degree results for spaces in `Type` only, so the ball lemma
`SymplecticGeometry.exists_pos_eventually_subsingleton_preimage_inter_ball` takes `E : Type`.
The theorems on `ContinuousMap` hold for a model space `E` in any universe: they read the family
in the charts of `M` and `N` followed by Mathlib's `toEuclidean`, a continuous linear
equivalence of `E` with `EuclideanSpace ℝ (Fin (finrank ℝ E))`, which lies in `Type`.

## Main results

* `SymplecticGeometry.exists_pos_eventually_subsingleton_preimage_inter_ball`: if `G t₀` is
  injective on a closed ball about `c`, the maps `G t` are local homeomorphisms near it and
  `(t, v) ↦ G t v` is continuous at `t₀` on its sphere, then for `t` near `t₀` each `G t` takes
  each value near `G t₀ c` at most once in the open ball.
* `ContinuousMap.exists_mem_nhds_eventually_injOn_curry_of_isLocalHomeomorphOn`: a continuous
  family of maps that are local homeomorphisms near `x`, for parameters near `t₀`, is injective on
  a neighbourhood of `x` that does not depend on the parameter.
* `ContinuousMap.exists_mem_nhds_eventually_injOn_curry`: the same for a family of local
  homeomorphisms.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the local degree as a sum over a
  finite fibre, and Section 3.3, orientations through local homology.
-/

public section

open Filter Metric Module Set Topology TopologicalSpace

variable {P : Type*} [TopologicalSpace P]

namespace SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A family of local homeomorphisms near an injective one takes values near the centre at most
once.** Let `G t` be local homeomorphisms on an open set `O` of a finite-dimensional real normed
space `E`, for `t` near `t₀`, with `(t, v) ↦ G t v` continuous at the points `(t₀, v)` with `v` on
the sphere `sphere c ρ`. Let `closedBall c ρ ⊆ O`, with `0 < ρ`, and let `G t₀` be injective on
`closedBall c ρ`. Then there is `ε > 0` such that, for all `t` near `t₀`, each `z` at distance
less than `ε` from `G t₀ c` has at most one preimage under `G t` in the open ball `ball c ρ`.

The space `E` lies in `Type` because the Tau Ceti local degree results that the proof uses,
such as `TauCeti.HomologicalOrientation.subsingleton_preimage_singleton_inter_of_norm_sub_lt`,
are stated there. -/
theorem exists_pos_eventually_subsingleton_preimage_inter_ball {G : P → E → E} {t₀ : P}
    {O : Set E} (hO : IsOpen O) {c : E} {ρ : ℝ} (hρ : 0 < ρ) (hcO : closedBall c ρ ⊆ O)
    (hG : ∀ᶠ t in 𝓝 t₀, IsLocalHomeomorphOn (G t) O)
    (hcont : ∀ v ∈ sphere c ρ, ContinuousAt (fun p : P × E ↦ G p.1 p.2) (t₀, v))
    (hinj : InjOn (G t₀) (closedBall c ρ)) :
    ∃ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ z ∈ ball (G t₀ c) ε, (G t ⁻¹' {z} ∩ ball c ρ).Subsingleton := by
  have hG₀ := hG.self_of_nhds
  -- The orientations: of `E`, of the open set `O`, and the ball `U` in `O`.
  obtain ⟨oE⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := E) (E := E) (d := finrank ℝ E) rfl
  let B : Opens E := ⟨O, hO⟩
  let oB := oE.comap B.isOpenEmbedding'
  let U : Opens B := ⟨Subtype.val ⁻¹' ball c ρ, isOpen_ball.preimage continuous_subtypeVal⟩
  have hUeq : (U : Set B) = Subtype.val ⁻¹' ball c ρ := Opens.coe_mk
  have hUcl : closure (U : Set B) = Subtype.val ⁻¹' closedBall c ρ := by
    rw [hUeq, ← B.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtypeVal, closure_ball c hρ.ne']
  have hUc : IsCompact (closure (U : Set B)) := by
    rw [hUcl, Subtype.isCompact_iff, image_preimage_eq_of_subset fun v hv ↦ ⟨⟨v, hcO hv⟩, rfl⟩]
    exact isCompact_closedBall c ρ
  have hfr : ∀ v ∈ frontier (U : Set B), (v : E) ∈ sphere c ρ := fun v hv ↦ by
    rwa [hUeq, ← B.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtypeVal, frontier_ball c hρ.ne'] at hv
  have hUp : IsPreconnected (U : Set B) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball c ρ).isPreconnected using 1
    exact (Subtype.image_preimage_coe _ _).trans
      (inter_eq_right.2 (ball_subset_closedBall.trans hcO))
  -- The margin: `G t₀` keeps a distance `δ` from `G t₀ c` on the sphere, and on that compact
  -- sphere `G t` is uniformly within `δ / 3` of `G t₀` for `t` near `t₀`.
  have hy : G t₀ c ∉ G t₀ '' sphere c ρ := by
    rintro ⟨v, hv, hvc⟩
    have := hinj (sphere_subset_closedBall hv) (mem_closedBall_self hρ.le) hvc
    rw [this, mem_sphere, dist_self] at hv
    exact hρ.ne hv
  obtain ⟨δ, hδ, hδK, hclose⟩ :=
    (isCompact_sphere c ρ).exists_pos_le_dist_and_eventually_dist_lt hcont hy
  refine ⟨δ / 3, by positivity, ?_⟩
  -- A local homeomorphism on `O` is a continuous map on `B`, and a local homeomorphism there.
  have hmk : ∀ {f : E → E}, IsLocalHomeomorphOn f O →
      ∃ g : C(B, E), ⇑g = f ∘ (↑) ∧ IsLocalHomeomorphOn g univ := fun hf ↦
    ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩, rfl,
      hf.comp B.isOpenEmbedding'.isLocalHomeomorph.isLocalHomeomorphOn fun v _ ↦ v.property⟩
  obtain ⟨g₀, hg₀G, hg₀⟩ := hmk hG₀
  filter_upwards [hG, hclose] with t ht htc z hz
  obtain ⟨g, hgG, hg⟩ := hmk ht
  -- On the frontier of `U`, `G t` is closer to `G t₀` than `G t₀` is to `z`.
  have hfg : ∀ v ∈ frontier (U : Set B), ‖g v - g₀ v‖ < ‖g₀ v - z‖ := fun v hv ↦ by
    have h₂ := dist_triangle (G t₀ v) z (G t₀ c)
    rw [mem_ball] at hz
    rw [hgG, hg₀G, Function.comp_apply, Function.comp_apply, ← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_comm z (G t₀ c), htc v (hfr v hv), hδK v (hfr v hv)]
  have hsub₀ : (g₀ ⁻¹' {z} ∩ U).Subsingleton := fun a ha b hb ↦ Subtype.ext <|
    hinj (ball_subset_closedBall ha.2) (ball_subset_closedBall hb.2) (by
      simpa [hg₀G] using ha.1.trans hb.1.symm)
  have hsub := oB.subsingleton_preimage_singleton_inter_of_norm_sub_lt rfl rfl
    (hg₀.mono (subset_univ _)) (hg.mono (subset_univ _)) hUp hUc
    (fun v hv ↦ (hfg v hv).trans_le (le_add_of_nonneg_right (norm_nonneg _))) hsub₀
  intro a ha b hb
  have hB : ∀ {w}, w ∈ ball c ρ → w ∈ O := fun hw ↦ hcO (ball_subset_closedBall hw)
  have hgU : ∀ {w} (hw : w ∈ G t ⁻¹' {z} ∩ ball c ρ), (⟨w, hB hw.2⟩ : B) ∈ g ⁻¹' {z} ∩ U :=
    fun hw ↦ ⟨by rw [mem_preimage, hgG]; exact hw.1, hw.2⟩
  exact congrArg Subtype.val (hsub (hgU ha) (hgU hb))

end SymplecticGeometry

namespace ContinuousMap

/-- **A continuous family of local homeomorphisms is injective on a common neighbourhood.** Let
`M` and `N` be charted on a finite-dimensional real normed space `E`, and let `Φ : C(P × M, N)` be
such that `Φ.curry t` is a local homeomorphism at the points of a neighbourhood `s` of `x`, for all
`t` near `t₀`. Then there is a neighbourhood `W` of `x` on which `Φ.curry t` is injective for all
`t` near `t₀`. -/
theorem exists_mem_nhds_eventually_injOn_curry_of_isLocalHomeomorphOn {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N] (Φ : C(P × M, N)) {s : Set M}
    {t₀ : P} {x : M} (hs : s ∈ 𝓝 x) (hΦ : ∀ᶠ t in 𝓝 t₀, IsLocalHomeomorphOn (Φ.curry t) s) :
    ∃ W ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, InjOn (Φ.curry t) W := by
  -- The charts of `M` at `x` and of `N` at `Φ (t₀, x)`, followed by `toEuclidean`: the degree
  -- argument of `SymplecticGeometry.exists_pos_eventually_subsingleton_preimage_inter_ball` needs
  -- a model space in `Type`, and `EuclideanSpace ℝ (Fin (finrank ℝ E))` is one for any `E`.
  set e := (chartAt E x).transHomeomorph (toEuclidean (E := E)).toHomeomorph
  set e' := (chartAt E (Φ (t₀, x))).transHomeomorph (toEuclidean (E := E)).toHomeomorph
  have hx : x ∈ e.source := by simp [e]
  have hx' : Φ (t₀, x) ∈ e'.source := by simp [e']
  have hex : e x ∈ e.target := e.map_source hx
  -- The family read in these charts.
  set G : P → EuclideanSpace ℝ (Fin (finrank ℝ E)) → EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    fun t ↦ e' ∘ Φ.curry t ∘ e.symm
  have hGeq : (fun p : P × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ G p.1 p.2) =
      fun p ↦ e' (Φ (p.1, e.symm p.2)) := by
    ext p; simp [G, curry_apply]
  have hΦc : ∀ {t v}, v ∈ e.target →
      ContinuousAt (fun p : P × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ Φ (p.1, e.symm p.2))
        (t, v) :=
    fun hv ↦ Φ.continuous.continuousAt.comp <|
      continuousAt_fst.prodMk ((e.continuousAt_symm hv).comp continuousAt_snd)
  -- A neighbourhood of `x` on which `Φ.curry t₀` is injective and everything is defined.
  obtain ⟨h, hxh, hΦh⟩ := hΦ.self_of_nhds x (mem_of_mem_nhds hs)
  have hA : e.source ∩ h.source ∩ s ∩ {y | Φ (t₀, y) ∈ e'.source} ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (e.open_source.mem_nhds hx) (h.open_source.mem_nhds hxh)) hs)
      ((Φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (e'.open_source.mem_nhds hx'))
  have hA' : e.target ∩ e.symm ⁻¹' (e.source ∩ h.source ∩ s ∩ {y | Φ (t₀, y) ∈ e'.source}) ∈
      𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hex)
      ((e.continuousAt_symm hex).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, hrA⟩ := nhds_basis_closedBall.mem_iff.1 hA'
  -- For `t` near `t₀`, `Φ.curry t` maps the closed ball of radius `r` into the chart of `N`.
  have htube : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ closedBall (e x) r, Φ (t, e.symm v) ∈ e'.source :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun v hv ↦
      (hΦc (hrA hv).1).preimage_mem_nhds (e'.open_source.mem_nhds (hrA hv).2.2)
  have hG : ∀ᶠ t in 𝓝 t₀, IsLocalHomeomorphOn (G t) (ball (e x) r) := by
    filter_upwards [hΦ, htube] with t ht htt
    refine (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn e').comp (ht.comp
      ((IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn e.symm).mono ?_) ?_) ?_
    · exact fun v hv ↦ (hrA (ball_subset_closedBall hv)).1
    · exact fun v hv ↦ (hrA (ball_subset_closedBall hv)).2.1.2
    · exact fun v hv ↦ by simpa [curry_apply] using htt v (ball_subset_closedBall hv)
  have hsub : closedBall (e x) (r / 2) ⊆ closedBall (e x) r :=
    closedBall_subset_closedBall (half_le_self hr.le)
  have hinj : InjOn (G t₀) (closedBall (e x) (r / 2)) := by
    refine e'.injOn.comp ((hΦh ▸ h.injOn).comp (e.symm.injOn.mono ?_) ?_) ?_
    · exact fun v hv ↦ by simpa [curry_apply] using (hrA (hsub hv)).2.2
    · exact fun v hv ↦ (hrA (hsub hv)).1
    · exact fun v hv ↦ (hrA (hsub hv)).2.1.1.2
  obtain ⟨ε, hε, hεG⟩ :=
    SymplecticGeometry.exists_pos_eventually_subsingleton_preimage_inter_ball isOpen_ball
      (half_pos hr) (closedBall_subset_ball (half_lt_self hr)) hG (fun v hv ↦ by
        have hv' := hrA (hsub (sphere_subset_closedBall hv))
        rw [hGeq]
        exact ContinuousAt.comp (g := e')
          (f := fun p : P × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ Φ (p.1, e.symm p.2))
          (e'.continuousAt hv'.2.2) (hΦc hv'.1)) hinj
  -- For `w` near `x` and `t` near `t₀`, the value `Φ (t, w)` lies in the chart of `N`, where its
  -- chart value is within `ε` of that of `Φ (t₀, x)`.
  have hGx : G t₀ (e x) = e' (Φ (t₀, x)) := by simp [G, e.left_inv hx, curry_apply]
  have hnear : ∀ᶠ p in 𝓝 t₀ ×ˢ 𝓝 x, e' (Φ p) ∈ ball (G t₀ (e x)) ε := by
    rw [← nhds_prod_eq, hGx]
    exact ((e'.continuousAt hx').comp Φ.continuous.continuousAt).eventually
      (ball_mem_nhds _ hε)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hnear
  set W := e.source ∩ e ⁻¹' ball (e x) (r / 2) ∩ {w | pb w}
  refine ⟨W, inter_mem (inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hr)))) hpb, ?_⟩
  filter_upwards [hpa, hεG] with t hta htG w₁ hw₁ w₂ hw₂ hw
  have hmem : ∀ {w}, w ∈ W → e w ∈ G t ⁻¹' {e' (Φ (t, w))} ∩ ball (e x) (r / 2) :=
    fun hw' ↦ ⟨by simp [G, e.left_inv hw'.1.1, curry_apply], hw'.1.2⟩
  have h₂ := hmem hw₂
  rw [curry_apply, curry_apply] at hw
  rw [← hw] at h₂
  exact e.injOn hw₁.1.1 hw₂.1.1 (htG _ (hp hta hw₁.2) (hmem hw₁) h₂)

/-- **A continuous family of local homeomorphisms is injective on a common neighbourhood.** Let
`M` and `N` be charted on a finite-dimensional real normed space `E`, and let `Φ : C(P × M, N)` be
such that every `Φ.curry t` is a local homeomorphism. Then for `x : M` and `t₀ : P` there is a
neighbourhood `W` of `x` on which `Φ.curry t` is injective for all `t` near `t₀`. -/
theorem exists_mem_nhds_eventually_injOn_curry {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N] (Φ : C(P × M, N))
    (hΦ : ∀ t, IsLocalHomeomorph (Φ.curry t)) (x : M) (t₀ : P) :
    ∃ W ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, InjOn (Φ.curry t) W :=
  Φ.exists_mem_nhds_eventually_injOn_curry_of_isLocalHomeomorphOn (E := E) univ_mem
    (Eventually.of_forall fun t ↦ (hΦ t).isLocalHomeomorphOn)

end ContinuousMap

end
