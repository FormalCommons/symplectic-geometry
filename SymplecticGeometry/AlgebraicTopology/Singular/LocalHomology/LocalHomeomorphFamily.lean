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
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalDegreeFibre
import SymplecticGeometry.Topology.IsLocalHomeomorph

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
`G t₀` keep a positive distance from `G t₀ c`, hence from every `z` near it. For `t` near `t₀`,
the map `G t` is uniformly close to `G t₀` on that sphere, which is compact. By Rouché's principle
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_norm_sub_lt`), `G t` and `G t₀` have
the same local degree on the ball `ball c ρ` at `z`. For a local homeomorphism on a preconnected
set, the absolute value of that degree is the number of points of the fibre
(`TauCeti.HomologicalOrientation.natAbs_localDegree_restrict_eq_ncard`). For the injective `G t₀`
the fibre has at most one point, so the same holds for `G t`
(`TauCeti.HomologicalOrientation.subsingleton_preimage_inter_of_norm_sub_lt`, applied in
`exists_pos_eventually_subsingleton_preimage_inter_ball`). The orientations that the local degree
needs are those of the simply connected space `E`
(`TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace`) and of its open subsets
(`TauCeti.HomologicalOrientation.comap`); the spaces `M` and `N` need not be orientable.

## Main results

* `TauCeti.HomologicalOrientation.subsingleton_preimage_inter_of_norm_sub_lt`: on a preconnected
  open set with compact closure in an oriented space, a local homeomorphism to a normed space
  that is close enough on the frontier to an injective one takes each value at most once.
* `exists_pos_eventually_subsingleton_preimage_inter_ball`: if `G t₀` is injective on a closed
  ball about `c`, the maps `G t` are local homeomorphisms near it and `(t, v) ↦ G t v` is
  continuous at `t₀` on its sphere, then for `t` near `t₀` each `G t` takes each value near
  `G t₀ c` at most once in the open ball.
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

namespace TauCeti.HomologicalOrientation

variable {M E F : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}

/-- **A local homeomorphism close to an injective one takes each value at most once.** Let `M` be
oriented, let `U` be a preconnected open set of `M` with compact closure, and let `f, g : M → F`
be local homeomorphisms at the points of `U`, with `f` injective on `U`. If
`‖g x - f x‖ < ‖f x - y‖` on the frontier of `U`, then `g` takes the value `y` at most once in
`U`. -/
theorem subsingleton_preimage_inter_of_norm_sub_lt (o : HomologicalOrientation M E n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {f g : C(M, F)} {U : Opens M}
    (hf : IsLocalHomeomorphOn f U) (hg : IsLocalHomeomorphOn g U)
    (hUc : IsPreconnected (U : Set M)) (hU : IsCompact (closure (U : Set M)))
    (hinj : InjOn f U) {y : F} (hfg : ∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < ‖f x - y‖) :
    (g ⁻¹' {y} ∩ U).Subsingleton := by
  obtain ⟨o'⟩ := nonempty_of_simplyConnectedSpace (M := F) (E := F) hF
  have hmiss : ∀ x ∈ frontier (U : Set M), g x ≠ y := fun x hx h ↦ by
    have := hfg x hx
    rw [h, norm_sub_rev] at this
    exact this.false
  have hsub₀ : (f ⁻¹' {y} ∩ U).Subsingleton := fun a ha b hb ↦
    hinj ha.2 hb.2 (ha.1.trans hb.1.symm)
  have hfin := hg.finite_preimage_singleton_inter g.continuous subset_rfl hU hmiss
  have hdeg := o.localDegree_restrict_eq_of_norm_sub_lt o' hE hF hU (f := f) (g := g) (y := y)
    fun x hx ↦ by linarith [hfg x hx, norm_nonneg (g x - y)]
  have := hfin.to_subtype
  have := hsub₀.finite.to_subtype
  rw [← ncard_le_one_iff_subsingleton,
    ← o.natAbs_localDegree_restrict_eq_ncard o' hE hF hg subset_rfl hUc hfin, ← hdeg,
    o.natAbs_localDegree_restrict_eq_ncard o' hE hF hf subset_rfl hUc hsub₀.finite]
  exact ncard_le_one_iff_subsingleton.2 hsub₀

end TauCeti.HomologicalOrientation

section Euclidean

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A family of local homeomorphisms near an injective one takes values near the centre at most
once.** Let `G t` be local homeomorphisms on an open set `O` of a finite-dimensional real normed
space `E`, for `t` near `t₀`, with `(t, v) ↦ G t v` continuous at the points `(t₀, v)` with `v` on
the sphere `sphere c ρ`. Let `closedBall c ρ ⊆ O`, with `0 < ρ`, and let `G t₀` be injective on
`closedBall c ρ`. Then there is `ε > 0` such that, for all `t` near `t₀`, each `z` at distance
less than `ε` from `G t₀ c` has at most one preimage under `G t` in the open ball `ball c ρ`. -/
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
  have hUcl : closure (U : Set B) ⊆ Subtype.val ⁻¹' closedBall c ρ :=
    closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage continuous_subtypeVal)
  have hUc : IsCompact (closure (U : Set B)) := by
    refine IsCompact.of_isClosed_subset ?_ isClosed_closure hUcl
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun v hv ↦ ⟨⟨v, hcO hv⟩, rfl⟩]
    exact isCompact_closedBall c ρ
  have hfr : ∀ v ∈ frontier (U : Set B), (v : E) ∈ sphere c ρ := fun v hv ↦ by
    rw [U.isOpen.frontier_eq] at hv
    exact mem_sphere.2 (le_antisymm (hUcl hv.1) (not_lt.1 hv.2))
  have hUp : IsPreconnected (U : Set B) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball c ρ).isPreconnected using 1
    exact (Subtype.image_preimage_coe _ _).trans
      (inter_eq_right.2 (ball_subset_closedBall.trans hcO))
  -- The margin: `G t₀` keeps a distance `ε` from `G t₀ c` on the sphere.
  have hK : IsCompact (G t₀ '' sphere c ρ) := (isCompact_sphere c ρ).image_of_continuousOn
    (hG₀.continuousOn.mono (sphere_subset_closedBall.trans hcO))
  have hy : G t₀ c ∉ G t₀ '' sphere c ρ := by
    rintro ⟨v, hv, hvc⟩
    have := hinj (sphere_subset_closedBall hv) (mem_closedBall_self hρ.le) hvc
    rw [this, mem_sphere, dist_self] at hv
    exact hρ.ne hv
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hy
  refine ⟨ε / 2, half_pos hε, ?_⟩
  -- On the compact sphere, `G t` is uniformly close to `G t₀` for `t` near `t₀`.
  have hclose : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ sphere c ρ, ‖G t v - G t₀ v‖ < ε / 2 :=
    (isCompact_sphere c ρ).eventually_forall_of_forall_eventually fun v hv ↦ by
      have h := (hcont v hv).sub ((hcont v hv).comp_of_eq
        (continuousAt_const.prodMk continuousAt_snd) rfl)
      filter_upwards [h.eventually (ball_mem_nhds _ (half_pos hε))] with p hp
      simpa [dist_eq_norm] using hp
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
    have h₁ : ε ≤ dist (G t₀ v) (G t₀ c) :=
      not_lt.1 fun h ↦ hεK (mem_ball.2 h) ⟨v, hfr v hv, rfl⟩
    have h₂ := dist_triangle (G t₀ v) z (G t₀ c)
    rw [mem_ball] at hz
    rw [hgG, hg₀G, Function.comp_apply, Function.comp_apply, ← dist_eq_norm (G t₀ v) z]
    linarith [dist_comm z (G t₀ c), htc v (hfr v hv)]
  have hinj₀ : InjOn g₀ U := fun a ha b hb hab ↦ Subtype.ext <|
    hinj (ball_subset_closedBall ha) (ball_subset_closedBall hb) (by simpa [hg₀G] using hab)
  have hsub := oB.subsingleton_preimage_inter_of_norm_sub_lt rfl rfl (hg₀.mono (subset_univ _))
    (hg.mono (subset_univ _)) hUp hUc hinj₀ hfg
  intro a ha b hb
  have hB : ∀ {w}, w ∈ ball c ρ → w ∈ O := fun hw ↦ hcO (ball_subset_closedBall hw)
  have hgU : ∀ {w} (hw : w ∈ G t ⁻¹' {z} ∩ ball c ρ), (⟨w, hB hw.2⟩ : B) ∈ g ⁻¹' {z} ∩ U :=
    fun hw ↦ ⟨by rw [mem_preimage, hgG]; exact hw.1, hw.2⟩
  exact congrArg Subtype.val (hsub (hgU ha) (hgU hb))

end Euclidean

namespace ContinuousMap

/-- **A continuous family of local homeomorphisms is injective on a common neighbourhood.** Let
`M` and `N` be charted on a finite-dimensional real normed space `E`, and let `Φ : C(P × M, N)` be
such that `Φ.curry t` is a local homeomorphism at the points of a neighbourhood `s` of `x`, for all
`t` near `t₀`. Then there is a neighbourhood `W` of `x` on which `Φ.curry t` is injective for all
`t` near `t₀`. -/
theorem exists_mem_nhds_eventually_injOn_curry_of_isLocalHomeomorphOn {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N] (Φ : C(P × M, N)) {s : Set M}
    {t₀ : P} {x : M} (hs : s ∈ 𝓝 x) (hΦ : ∀ᶠ t in 𝓝 t₀, IsLocalHomeomorphOn (Φ.curry t) s) :
    ∃ W ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, InjOn (Φ.curry t) W := by
  set e := chartAt E x
  set e' := chartAt E (Φ (t₀, x))
  have hx : x ∈ e.source := mem_chart_source E x
  have hex : e x ∈ e.target := e.map_source hx
  -- The family read in the charts of `M` at `x` and of `N` at `Φ (t₀, x)`.
  set G : P → E → E := fun t ↦ e' ∘ Φ.curry t ∘ e.symm
  have hGeq : (fun p : P × E ↦ G p.1 p.2) = fun p ↦ e' (Φ (p.1, e.symm p.2)) := by
    ext p; simp [G, curry_apply]
  have hΦc : ∀ {t v}, v ∈ e.target → ContinuousAt (fun p : P × E ↦ Φ (p.1, e.symm p.2)) (t, v) :=
    fun hv ↦ Φ.continuous.continuousAt.comp <|
      continuousAt_fst.prodMk ((e.continuousAt_symm hv).comp continuousAt_snd)
  -- A neighbourhood of `x` on which `Φ.curry t₀` is injective and everything is defined.
  obtain ⟨h, hxh, hΦh⟩ := hΦ.self_of_nhds x (mem_of_mem_nhds hs)
  have hA : e.source ∩ h.source ∩ s ∩ {y | Φ (t₀, y) ∈ e'.source} ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (e.open_source.mem_nhds hx) (h.open_source.mem_nhds hxh)) hs)
      ((Φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (e'.open_source.mem_nhds (mem_chart_source E _)))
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
  obtain ⟨ε, hε, hεG⟩ := exists_pos_eventually_subsingleton_preimage_inter_ball isOpen_ball
    (half_pos hr) (closedBall_subset_ball (half_lt_self hr)) hG (fun v hv ↦ by
      have hv' := hrA (hsub (sphere_subset_closedBall hv))
      rw [hGeq]
      exact ContinuousAt.comp (g := e') (f := fun p : P × E ↦ Φ (p.1, e.symm p.2))
        (e'.continuousAt hv'.2.2) (hΦc hv'.1)) hinj
  -- For `w` near `x` and `t` near `t₀`, the value `Φ (t, w)` lies in the chart of `N`, where its
  -- chart value is within `ε` of that of `Φ (t₀, x)`.
  have hGx : G t₀ (e x) = e' (Φ (t₀, x)) := by simp [G, e.left_inv hx, curry_apply]
  have hnear : ∀ᶠ p in 𝓝 t₀ ×ˢ 𝓝 x, e' (Φ p) ∈ ball (G t₀ (e x)) ε := by
    rw [← nhds_prod_eq, hGx]
    exact ((e'.continuousAt (mem_chart_source E _)).comp Φ.continuous.continuousAt).eventually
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
    [TopologicalSpace N] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N] (Φ : C(P × M, N))
    (hΦ : ∀ t, IsLocalHomeomorph (Φ.curry t)) (x : M) (t₀ : P) :
    ∃ W ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, InjOn (Φ.curry t) W :=
  Φ.exists_mem_nhds_eventually_injOn_curry_of_isLocalHomeomorphOn (E := E) univ_mem
    (Eventually.of_forall fun t ↦ (hΦ t).isLocalHomeomorphOn)

end ContinuousMap

end
