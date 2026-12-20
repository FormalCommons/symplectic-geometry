/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.CurveFamily
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The vertical linearization at a fixed point as a linear map

`SymplecticGeometry.StableMap.linearization η u e z` is defined along a family `t ↦ (u t, e t)`.
When `M` has no boundary it depends only on the first-order data of a smooth family at `t = 0`
(`SymplecticGeometry.StableMap.linearization_eq_of_eq`), linearly
(`SymplecticGeometry.StableMap.linearization_eq_smul_add_smul`). This file bundles it, at a
fixed point `(u₀, e₀)`, as a linear map on pairs `(ξ, ė)` of a vector field along `u₀` and a
parameter direction.

* `SymplecticGeometry.StableMap.IsRealizedAt I d u₀ e₀ p`: the pair `p = (ξ, ė)` is the
  first-order data, at `t = 0`, of a smooth family through `(u₀, e₀)` whose maps take equal
  values at the two points of each node of `d`
  (`SymplecticGeometry.StableMap.isRealizedAt_iff`). The data of any such family is realized
  (`SymplecticGeometry.StableMap.isRealizedAt_variation`). Such a `ξ` agrees at the two points
  of each node (`SymplecticGeometry.StableMap.IsRealizedAt.fst_fstPoint`), and `0` is realized
  at a map that is smooth on each component and respects the nodes
  (`SymplecticGeometry.StableMap.isRealizedAt_zero`). The realized pairs are closed under
  scalars (`SymplecticGeometry.StableMap.IsRealizedAt.smul`), by reparametrizing the family.
  The vector field of a realized pair is smooth on each component
  (`SymplecticGeometry.StableMap.IsRealizedAt.contMDiff_tangentBundle`), as the variation of a
  smooth family is (`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_variation`). When `M`
  is σ-compact, Hausdorff, boundaryless and modelled on a finite-dimensional space, the realized
  pairs are exactly the pairs whose vector field is smooth on each component and agrees at the
  two points of each node, at a map `u₀` that respects the nodes
  (`SymplecticGeometry.StableMap.isRealizedAt_of_contMDiff`,
  `SymplecticGeometry.StableMap.isRealizedAt_iff_contMDiff`): such a pair is realized by
  following, from each `u₀ z`, a curve with initial velocity the vector field at `z`, given by
  `SymplecticGeometry.exists_contMDiff_tangentBundle_curves`. So the realized pairs are closed
  under sums (`SymplecticGeometry.StableMap.IsRealizedAt.add`).
* `SymplecticGeometry.StableMap.linearizationMap d η u₀ e₀ V hV`: for a submodule `V` of pairs
  each of which is realized (`hV`), the linear map from `V` to sections along `u₀` that sends a
  pair to the vertical linearization along any family that realizes it
  (`SymplecticGeometry.StableMap.linearizationMap_apply`). For nested submodules `V ≤ W`,
  the map on `V` is the map on `W` restricted along the inclusion
  (`SymplecticGeometry.StableMap.linearizationMap_eq_comp_inclusion`).
* `SymplecticGeometry.StableMap.isRegularAt_of_forall_mem_range`: a zero of the thickened
  operator, smooth on each component, at which every smooth antilinear section is in the range
  of such a map, is a regular point;
  `SymplecticGeometry.StableMap.isRegularAt_iff_forall_exists_mem_range` characterizes regular
  points this way, with a submodule that may depend on the section.
* `SymplecticGeometry.StableMap.realizedPairs I d u₀ e₀`: the span of the realized pairs. When
  `u₀` is smooth on each component and respects the nodes, and `M` is as for
  `IsRealizedAt.add`, its elements are exactly the realized pairs
  (`SymplecticGeometry.StableMap.mem_realizedPairs_iff`).
* `SymplecticGeometry.StableMap.realizedLinearizationMap d η u₀ e₀ hu₀ hn`: `linearizationMap`
  on `realizedPairs I d u₀ e₀`, for `u₀` smooth on each component (`hu₀`) and respecting the
  nodes (`hn`). On a submodule of realized pairs, `linearizationMap` is this map restricted
  along the inclusion
  (`SymplecticGeometry.StableMap.linearizationMap_eq_realizedLinearizationMap_comp_inclusion`).
  `SymplecticGeometry.StableMap.isRegularAt_iff_forall_mem_range_realizedLinearizationMap`
  characterizes regular points as those where this one map reaches every smooth antilinear
  section; a regular point respects the nodes
  (`SymplecticGeometry.StableMap.IsRegularAt.fstPoint_eq`).

*Why a submodule is an input.* `SymplecticGeometry.StableMap.linearizationMap` is defined for
any submodule of realized pairs, given with the proof that its elements are realized, and asks
nothing of `M` beyond what the vertical linearization needs. Closure under sums
(`SymplecticGeometry.StableMap.IsRealizedAt.add`) uses further hypotheses on `M`, and so does
`realizedLinearizationMap`.

*Why a span.* The realized pairs form a submodule only when `0` is realized, which needs `u₀`
smooth on each component and respecting the nodes (`isRealizedAt_zero`). Taking their span gives
a submodule with no hypotheses; the hypotheses enter only where its elements are shown to be
realized.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Flag : Type*}

variable (I) in
/-- A pair `p = (ξ, ė)` of a vector field along `u₀` on the normalization and a parameter
direction is **realized** at `(u₀, e₀)`, for the nodes `d`, when it is the first-order data at
`t = 0` of a smooth family `t ↦ (u t, e t)` through `(u₀, e₀)` whose maps take equal values at
the two points of each node: `ξ` is the variation of `u` and `ė = ∂_t e t` at `t = 0`. -/
def IsRealizedAt (d : NodalGluing.FlagPairData ι Flag C) (u₀ : (Σ i, C i) → M) (e₀ : E)
    (p : (∀ w, TangentSpace I (u₀ w)) × E) : Prop :=
  ∃ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), u 0 = u₀ ∧ e 0 = e₀ ∧ IsSmoothFamily I u ∧
    ContDiff ℝ ∞ e ∧ (∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) ∧
    (∀ z, variation I u z = p.1 z) ∧ deriv e 0 = p.2

/-- The definition of a realized pair. -/
theorem isRealizedAt_iff {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E} :
    IsRealizedAt I d u₀ e₀ p ↔ ∃ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), u 0 = u₀ ∧ e 0 = e₀ ∧
      IsSmoothFamily I u ∧ ContDiff ℝ ∞ e ∧
      (∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) ∧
      (∀ z, variation I u z = p.1 z) ∧ deriv e 0 = p.2 :=
  Iff.rfl

/-- The first-order data at `t = 0` of a smooth family `t ↦ (u t, e t)` whose maps take equal
values at the two points of each node is realized at `(u 0, e 0)`. -/
theorem isRealizedAt_variation {d : NodalGluing.FlagPairData ι Flag C}
    {u : ℝ → (Σ i, C i) → M} {e : ℝ → E} (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e)
    (hn : ∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) :
    IsRealizedAt I d (u 0) (e 0) (variation I u, deriv e 0) :=
  isRealizedAt_iff.2 ⟨u, e, rfl, rfl, hu, he, hn, fun _ ↦ rfl, rfl⟩

omit [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)] in
/-- The variation of a family whose maps take equal values at the two points of a node agrees
at those two points. -/
theorem variation_fstPoint_eq {d : NodalGluing.FlagPairData ι Flag C}
    {u : ℝ → (Σ i, C i) → M}
    (hu : ∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) (f : Flag) :
    variation I u (NodalGluing.fstPoint d f) = variation I u (NodalGluing.sndPoint d f) := by
  have h : (fun t ↦ u t (NodalGluing.fstPoint d f)) = fun t ↦ u t (NodalGluing.sndPoint d f) :=
    funext fun t ↦ hu t f
  -- The two variations lie in different tangent spaces, both `E'` by definition, so the
  -- comparison is made in `E'`.
  have key (g g' : ℝ → M) (hg : g = g') :
      (TauCeti.Manifold.curveVelocity I g 0 : E') = TauCeti.Manifold.curveVelocity I g' 0 := by
    subst hg
    rfl
  rw [variation_apply, variation_apply]
  exact key _ _ h

/-- The vector field of a realized pair agrees at the two points of each node. -/
theorem IsRealizedAt.fst_fstPoint {d : NodalGluing.FlagPairData ι Flag C}
    {u₀ : (Σ i, C i) → M} {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E}
    (hp : IsRealizedAt I d u₀ e₀ p) (f : Flag) :
    p.1 (NodalGluing.fstPoint d f) = p.1 (NodalGluing.sndPoint d f) := by
  obtain ⟨u, e, -, -, -, -, hn, hξ, -⟩ := isRealizedAt_iff.1 hp
  rw [← hξ, ← hξ]
  exact variation_fstPoint_eq hn f

/-- At a map that is smooth on each component and takes equal values at the two points of each
node, the zero pair is realized, by the constant family. -/
theorem isRealizedAt_zero {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) (e₀ : E) :
    IsRealizedAt I d u₀ e₀ 0 := by
  refine isRealizedAt_iff.2 ⟨fun _ ↦ u₀, fun _ ↦ e₀, rfl, rfl, isSmoothFamily_const hu₀,
    contDiff_const, fun _ f ↦ hn f, fun z ↦ ?_, deriv_const 0 e₀⟩
  rw [variation_apply, TauCeti.Manifold.curveVelocity_const, Prod.fst_zero, Pi.zero_apply]

/-- The realized pairs are closed under scalars: if `(ξ, ė)` is realized by `t ↦ (u t, e t)`,
then `c • (ξ, ė)` is realized by `t ↦ (u (c * t), e (c * t))`. -/
theorem IsRealizedAt.smul {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E} (hp : IsRealizedAt I d u₀ e₀ p) (c : ℝ) :
    IsRealizedAt I d u₀ e₀ (c • p) := by
  obtain ⟨u, e, hu0, he0, hu, he, hn, hξ, hė⟩ := isRealizedAt_iff.1 hp
  refine isRealizedAt_iff.2 ⟨fun t ↦ u (c * t), fun t ↦ e (c * t),
    by simp only [mul_zero, hu0], by simp only [mul_zero, he0], hu.comp_mul c,
    he.comp (contDiff_const.mul contDiff_id), fun t f ↦ hn _ f, fun z ↦ ?_, ?_⟩
  · rw [variation_comp_mul u c z, hξ z, Prod.smul_fst, Pi.smul_apply]
    -- The two sides use the scalar actions on two tangent spaces of `M`, both that of `E'`.
    rfl
  · rw [deriv_comp_mul_left, mul_zero, hė, Prod.smul_snd]

/-- The vector field of a realized pair is, on each component `C i`, a smooth section of the
tangent bundle of `M` along `u₀`. -/
theorem IsRealizedAt.contMDiff_tangentBundle [IsManifold I 1 M]
    [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)] {d : NodalGluing.FlagPairData ι Flag C}
    {u₀ : (Σ i, C i) → M} {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E}
    (hp : IsRealizedAt I d u₀ e₀ p) (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) I.tangent ∞ fun y : C i ↦
      (⟨u₀ ⟨i, y⟩, p.1 ⟨i, y⟩⟩ : TangentBundle I M) := by
  obtain ⟨u, e, rfl, -, hu, -, -, hξ, -⟩ := isRealizedAt_iff.1 hp
  simpa only [hξ] using hu.contMDiff_variation i

/-- **Smooth vector fields that agree at the nodes are realized.** On a σ-compact Hausdorff
boundaryless smooth manifold `M` modelled on a finite-dimensional space, let `u₀` take equal
values at the two points of each node, and let `ξ` be a vector field along `u₀` that is smooth
on each component, as a map to the tangent bundle, and agrees at the two points of each node.
Then `(ξ, ė)` is realized at `(u₀, e₀)` for every `ė`: by the family
`t ↦ (z ↦ F (t, ξ z), e₀ + t • ė)`, where `F (t, v)` is a curve through the base point of `v`
with velocity `v` (`SymplecticGeometry.exists_contMDiff_tangentBundle_curves`). -/
theorem isRealizedAt_of_contMDiff [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {d : NodalGluing.FlagPairData ι Flag C}
    {u₀ : (Σ i, C i) → M}
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) (e₀ : E)
    {p : (∀ w, TangentSpace I (u₀ w)) × E}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I.tangent ∞ fun y : C i ↦
      (⟨u₀ ⟨i, y⟩, p.1 ⟨i, y⟩⟩ : TangentBundle I M))
    (hsn : ∀ f, p.1 (NodalGluing.fstPoint d f) = p.1 (NodalGluing.sndPoint d f)) :
    IsRealizedAt I d u₀ e₀ p := by
  obtain ⟨F, hF, hF0, hF1⟩ := exists_contMDiff_tangentBundle_curves (I := I) (M := M)
  refine isRealizedAt_iff.2 ⟨fun t z ↦ F (t, ⟨u₀ z, p.1 z⟩), fun t ↦ e₀ + t • p.2,
    funext fun z ↦ hF0 _, by simp, isSmoothFamily_iff.2 fun i ↦ hF.comp (contMDiff_fst.prodMk
    ((hs i).comp contMDiff_snd)), by fun_prop, fun t f ↦ ?_,
    fun z ↦ (variation_apply _ z).trans (hF1 _), ?_⟩
  · exact congrArg (fun v ↦ F (t, v)) (Bundle.TotalSpace.ext (hn f) (heq_of_eq (hsn f)))
  · exact (((hasDerivAt_id (0 : ℝ)).smul_const p.2).const_add e₀).deriv.trans (one_smul _ _)

/-- **Realized pairs are the smooth vector fields that agree at the nodes.** On a σ-compact
Hausdorff boundaryless smooth manifold `M` modelled on a finite-dimensional space, at a map `u₀`
that takes equal values at the two points of each node, a pair `(ξ, ė)` is realized at
`(u₀, e₀)` if and only if `ξ` is smooth on each component, as a map to the tangent bundle, and
agrees at the two points of each node. -/
theorem isRealizedAt_iff_contMDiff [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
    {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) {e₀ : E}
    {p : (∀ w, TangentSpace I (u₀ w)) × E} :
    IsRealizedAt I d u₀ e₀ p ↔ (∀ i, ContMDiff 𝓘(ℝ, ℂ) I.tangent ∞ fun y : C i ↦
      (⟨u₀ ⟨i, y⟩, p.1 ⟨i, y⟩⟩ : TangentBundle I M)) ∧
      ∀ f, p.1 (NodalGluing.fstPoint d f) = p.1 (NodalGluing.sndPoint d f) :=
  ⟨fun hp ↦ ⟨hp.contMDiff_tangentBundle, hp.fst_fstPoint⟩,
    fun h ↦ isRealizedAt_of_contMDiff hn e₀ h.1 h.2⟩

/-- **The realized pairs are closed under sums.** On a σ-compact Hausdorff boundaryless smooth
manifold `M` modelled on a finite-dimensional space, if `p` and `q` are realized at `(u₀, e₀)`,
so is `p + q`. -/
theorem IsRealizedAt.add [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
    {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M} {e₀ : E}
    {p q : (∀ w, TangentSpace I (u₀ w)) × E} (hp : IsRealizedAt I d u₀ e₀ p)
    (hq : IsRealizedAt I d u₀ e₀ q) :
    IsRealizedAt I d u₀ e₀ (p + q) := by
  obtain ⟨u, -, rfl, -, -, -, hn, -, -⟩ := isRealizedAt_iff.1 hp
  exact isRealizedAt_of_contMDiff (hn 0) e₀
    (fun i ↦ (hp.contMDiff_tangentBundle i).add_sectionAlong (hq.contMDiff_tangentBundle i))
    fun f ↦ congrArg₂ (· + ·) (hp.fst_fstPoint f) (hq.fst_fstPoint f)

variable (I) in
/-- The **submodule of realized pairs** at `(u₀, e₀)` for the nodes `d`: the span of the pairs
`(ξ, ė)` that are realized there (`IsRealizedAt`). When `M` is as in `IsRealizedAt.add`, and `u₀`
is smooth on each component and takes equal values at the two points of each node, its elements
are exactly the realized pairs (`mem_realizedPairs_iff`). -/
def realizedPairs (d : NodalGluing.FlagPairData ι Flag C) (u₀ : (Σ i, C i) → M) (e₀ : E) :
    Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E) :=
  Submodule.span ℝ {p | IsRealizedAt I d u₀ e₀ p}

variable (I) in
/-- The definition of the submodule of realized pairs. -/
theorem realizedPairs_def (d : NodalGluing.FlagPairData ι Flag C) (u₀ : (Σ i, C i) → M)
    (e₀ : E) : realizedPairs I d u₀ e₀ = Submodule.span ℝ {p | IsRealizedAt I d u₀ e₀ p} :=
  (rfl)

/-- A realized pair lies in the submodule of realized pairs. -/
theorem IsRealizedAt.mem_realizedPairs {d : NodalGluing.FlagPairData ι Flag C}
    {u₀ : (Σ i, C i) → M} {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E}
    (hp : IsRealizedAt I d u₀ e₀ p) : p ∈ realizedPairs I d u₀ e₀ := by
  rw [realizedPairs_def]
  exact Submodule.subset_span hp

/-- A submodule of pairs that are realized at `(u₀, e₀)` lies in the submodule of realized
pairs. -/
theorem le_realizedPairs {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M} {e₀ : E}
    {V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E)}
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p) : V ≤ realizedPairs I d u₀ e₀ :=
  fun p hp ↦ (hV p hp).mem_realizedPairs

/-- **The submodule of realized pairs consists of the realized pairs.** On a σ-compact Hausdorff
boundaryless smooth manifold `M` modelled on a finite-dimensional space, at a map `u₀` that is
smooth on each component and takes equal values at the two points of each node, a pair lies in
`realizedPairs I d u₀ e₀` if and only if it is realized at `(u₀, e₀)`. -/
theorem mem_realizedPairs_iff [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
    {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) {e₀ : E}
    {p : (∀ w, TangentSpace I (u₀ w)) × E} :
    p ∈ realizedPairs I d u₀ e₀ ↔ IsRealizedAt I d u₀ e₀ p := by
  refine ⟨fun hp ↦ ?_, IsRealizedAt.mem_realizedPairs⟩
  rw [realizedPairs_def] at hp
  induction hp using Submodule.span_induction with
  | mem _ hp => exact hp
  | zero => exact isRealizedAt_zero hu₀ hn e₀
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.smul c

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [I.Boundaryless]
  {J : SmoothAlmostComplexStructure I M}

/-- The **vertical linearization at `(u₀, e₀)`** of the thickened Cauchy–Riemann operator
`(u, e) ↦ ∂bar_J u + η u e`, on a submodule `V` of pairs `(ξ, ė)` each of which is realized by a
smooth family through `(u₀, e₀)` that respects the nodes `d` (`hV`): the linear map sending
`(ξ, ė)` to the section `z ↦ linearization η u e z` along `u₀`, for a family `t ↦ (u t, e t)`
that realizes it. By `linearizationMap_apply` the value does not depend on that family.

The domain is an input: any submodule of realized pairs may be used. Under the hypotheses of
`IsRealizedAt.add` the realized pairs are closed under sums, and under scalars by
`IsRealizedAt.smul`. -/
def linearizationMap (d : NodalGluing.FlagPairData ι Flag C) (η : Perturbation C E J)
    (u₀ : (Σ i, C i) → M) (e₀ : E) (V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E))
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p) :
    V →ₗ[ℝ] ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z) where
  toFun p z := linearization η (hV p p.property).choose (hV p p.property).choose_spec.choose z
  map_add' p q := by
    -- The tangent spaces of `M` are `E'` and those of the curves `ℂ`, by definition.
    have hE (x y : E') : x + y = (1 : ℝ) • x + (1 : ℝ) • y := by simp
    have hL (x y : ℂ →L[ℝ] E') : (1 : ℝ) • x + (1 : ℝ) • y = x + y := by simp
    obtain ⟨hu0, he0, hu, he, -, hξ, hė⟩ := (hV _ (p + q).property).choose_spec.choose_spec
    obtain ⟨hu0₁, he0₁, hu₁, he₁, -, hξ₁, hė₁⟩ := (hV _ p.property).choose_spec.choose_spec
    obtain ⟨hu0₂, he0₂, hu₂, he₂, -, hξ₂, hė₂⟩ := (hV _ q.property).choose_spec.choose_spec
    funext z
    have h := linearization_eq_smul_add_smul η 1 1 hu hu₁ hu₂ he he₁ he₂ (hu0₁.trans hu0.symm)
      (hu0₂.trans hu0.symm) (he0₁.trans he0.symm) (he0₂.trans he0.symm)
      (fun w ↦ by rw [hξ, hξ₁, hξ₂]; exact hE _ _)
      (by rw [hė, hė₁, hė₂]; simp) z
    exact h.trans (hL _ _)
  map_smul' c p := by
    -- The tangent spaces of `M` are `E'` and those of the curves `ℂ`, by definition.
    have hE (x : E') : c • x = c • x + (0 : ℝ) • x := by simp
    have hL (x : ℂ →L[ℝ] E') : c • x + (0 : ℝ) • x = c • x := by simp
    obtain ⟨hu0, he0, hu, he, -, hξ, hė⟩ := (hV _ (c • p).property).choose_spec.choose_spec
    obtain ⟨hu0₁, he0₁, hu₁, he₁, -, hξ₁, hė₁⟩ := (hV _ p.property).choose_spec.choose_spec
    funext z
    have h := linearization_eq_smul_add_smul η c 0 hu hu₁ hu₁ he he₁ he₁ (hu0₁.trans hu0.symm)
      (hu0₁.trans hu0.symm) (he0₁.trans he0.symm) (he0₁.trans he0.symm)
      (fun w ↦ by rw [hξ, hξ₁]; exact hE _)
      (by rw [hė, hė₁]; simp) z
    exact h.trans (hL _)

/-- **Evaluation of the bundled linearization on a family.** At a pair `p` of `V`, the bundled
vertical linearization is the vertical linearization `linearization η u e` along any smooth
family `t ↦ (u t, e t)` through `(u₀, e₀)` whose first-order data at `t = 0` is `p`. The family
need not respect the nodes. -/
theorem linearizationMap_apply {d : NodalGluing.FlagPairData ι Flag C} (η : Perturbation C E J)
    {u₀ : (Σ i, C i) → M} {e₀ : E} {V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E)}
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p) (p : V) {u : ℝ → (Σ i, C i) → M} {e : ℝ → E}
    (hu0 : u 0 = u₀) (he0 : e 0 = e₀) (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e)
    (hξ : ∀ z, variation I u z = (p : (∀ w, TangentSpace I (u₀ w)) × E).1 z)
    (hė : deriv e 0 = (p : (∀ w, TangentSpace I (u₀ w)) × E).2) (z : Σ i, C i) :
    linearizationMap d η u₀ e₀ V hV p z = linearization η u e z := by
  obtain ⟨hu0', he0', hu', he', -, hξ', hė'⟩ := (hV _ p.property).choose_spec.choose_spec
  exact linearization_eq_of_eq η hu' hu he' he (hu0'.trans hu0.symm) (he0'.trans he0.symm)
    (fun w ↦ (hξ' w).trans (hξ w).symm) (hė'.trans hė.symm) z

/-- **Nested submodules.** For submodules `V ≤ W` of realized pairs, the bundled vertical
linearization on `V` is that on `W` composed with the inclusion of `V` into `W`. -/
theorem linearizationMap_eq_comp_inclusion {d : NodalGluing.FlagPairData ι Flag C}
    (η : Perturbation C E J) {u₀ : (Σ i, C i) → M} {e₀ : E}
    {V W : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E)}
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p) (hW : ∀ p ∈ W, IsRealizedAt I d u₀ e₀ p)
    (h : V ≤ W) :
    linearizationMap d η u₀ e₀ V hV =
      (linearizationMap d η u₀ e₀ W hW).comp (Submodule.inclusion h) := by
  ext p z : 2
  obtain ⟨u, e, hu0, he0, hu, he, -, hξ, hė⟩ := isRealizedAt_iff.1 (hV _ p.property)
  rw [LinearMap.comp_apply, linearizationMap_apply η hV p hu0 he0 hu he hξ hė z,
    linearizationMap_apply η hW _ hu0 he0 hu he (by rwa [Submodule.coe_inclusion])
      (by rwa [Submodule.coe_inclusion]) z]

/-- **Regularity through the bundled linearization.** A point `(u₀, e₀)` is regular exactly when
`u₀` is smooth on each component, `(u₀, e₀)` is a zero of the thickened operator, and every smooth
section along `u₀` with antilinear values is in the range of `linearizationMap d η u₀ e₀ V hV`
for some submodule `V` of pairs realized by smooth families that respect the nodes. In the
forward direction, `V` is the line spanned by the first-order data of a family that the
definition of `IsRegularAt` gives; `V` depends on the section. -/
theorem isRegularAt_iff_forall_exists_mem_range {d : NodalGluing.FlagPairData ι Flag C}
    {η : Perturbation C E J} {u₀ : (Σ i, C i) → M} {e₀ : E} :
    IsRegularAt d η u₀ e₀ ↔ (∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) ∧
      (∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0) ∧
      ∀ s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
        (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
          (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
        (∀ z, IsComplexAntilinear
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt (u₀ z)).toLinearMap (s z).toLinearMap) →
        ∃ (V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E))
          (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p),
          s ∈ LinearMap.range (linearizationMap d η u₀ e₀ V hV) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu₀, h0, hs⟩ ↦ isRegularAt_iff.2 ⟨hu₀, h0, fun s hsm hsa ↦ ?_⟩⟩
  · obtain ⟨hu₀, h0, hs⟩ := isRegularAt_iff.1 h
    refine ⟨hu₀, h0, fun s hsm hsa ↦ ?_⟩
    obtain ⟨u, e, rfl, rfl, hu, he, hn, hlin⟩ := hs s hsm hsa
    refine ⟨ℝ ∙ (variation I u, deriv e 0), fun q hq ↦ ?_,
      ⟨⟨_, Submodule.mem_span_singleton_self _⟩, ?_⟩⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hq
      exact (isRealizedAt_variation hu he hn).smul c
    · funext z
      rw [linearizationMap_apply η _ _ rfl rfl hu he (fun _ ↦ rfl) rfl z, hlin z]
  · obtain ⟨V, hV, p, rfl⟩ := hs s hsm hsa
    obtain ⟨u, e, hu0, he0, hu, he, hn, hξ, hė⟩ := isRealizedAt_iff.1 (hV _ p.property)
    exact ⟨u, e, hu0, he0, hu, he, hn, fun z ↦
      (linearizationMap_apply η hV p hu0 he0 hu he hξ hė z).symm⟩

/-- **Regularity from the bundled linearization.** Let `V` be a submodule of pairs realized at
`(u₀, e₀)` by smooth families that respect the nodes. If `u₀` is smooth on each component,
`(u₀, e₀)` is a zero of the thickened operator, and every smooth section along `u₀` with
antilinear values is in the range of `linearizationMap d η u₀ e₀ V hV`, then `(u₀, e₀)` is a
regular point. -/
theorem isRegularAt_of_forall_mem_range {d : NodalGluing.FlagPairData ι Flag C}
    {η : Perturbation C E J} {u₀ : (Σ i, C i) → M} {e₀ : E}
    {V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E)}
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p)
    (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (h0 : ∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0)
    (hs : ∀ s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
      (∀ z, IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u₀ z)).toLinearMap (s z).toLinearMap) →
      s ∈ LinearMap.range (linearizationMap d η u₀ e₀ V hV)) :
    IsRegularAt d η u₀ e₀ :=
  isRegularAt_iff_forall_exists_mem_range.2 ⟨hu₀, h0, fun s hsm hsa ↦ ⟨V, hV, hs s hsm hsa⟩⟩

/-- **The vertical linearization on all realized pairs.** On a σ-compact Hausdorff manifold `M`
modelled on a finite-dimensional space, at a map `u₀` that is smooth on each component (`hu₀`)
and takes equal values at the two points of each node (`hn`): the map `linearizationMap` on the
submodule `realizedPairs I d u₀ e₀` of all realized pairs, whose elements are realized by
`mem_realizedPairs_iff`. -/
def realizedLinearizationMap [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M]
    (d : NodalGluing.FlagPairData ι Flag C) (η : Perturbation C E J) (u₀ : (Σ i, C i) → M)
    (e₀ : E) (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)) :
    realizedPairs I d u₀ e₀ →ₗ[ℝ]
      ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z) :=
  linearizationMap d η u₀ e₀ (realizedPairs I d u₀ e₀) fun _ hp ↦
    -- a complex curve is a smooth real surface
    have (i : ι) : IsManifold 𝓘(ℝ, ℂ) 1 (C i) :=
      IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
    (mem_realizedPairs_iff hu₀ hn).1 hp

/-- The vertical linearization on all realized pairs is `linearizationMap` on the submodule of
realized pairs. -/
theorem realizedLinearizationMap_def [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M]
    {d : NodalGluing.FlagPairData ι Flag C} {η : Perturbation C E J} {u₀ : (Σ i, C i) → M}
    {e₀ : E} (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f))
    (hV : ∀ p ∈ realizedPairs I d u₀ e₀, IsRealizedAt I d u₀ e₀ p) :
    realizedLinearizationMap d η u₀ e₀ hu₀ hn =
      linearizationMap d η u₀ e₀ (realizedPairs I d u₀ e₀) hV :=
  (rfl)

/-- **Evaluation of the vertical linearization on all realized pairs.** At a pair `p` of
`realizedPairs I d u₀ e₀`, it is the vertical linearization `linearization η u e` along any
smooth family `t ↦ (u t, e t)` through `(u₀, e₀)` whose first-order data at `t = 0` is `p`. The
family need not respect the nodes. -/
theorem realizedLinearizationMap_apply [FiniteDimensional ℝ E'] [T2Space M]
    [SigmaCompactSpace M] {d : NodalGluing.FlagPairData ι Flag C} (η : Perturbation C E J)
    {u₀ : (Σ i, C i) → M} {e₀ : E} (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f))
    (p : realizedPairs I d u₀ e₀) {u : ℝ → (Σ i, C i) → M} {e : ℝ → E}
    (hu0 : u 0 = u₀) (he0 : e 0 = e₀) (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e)
    (hξ : ∀ z, variation I u z = (p : (∀ w, TangentSpace I (u₀ w)) × E).1 z)
    (hė : deriv e 0 = (p : (∀ w, TangentSpace I (u₀ w)) × E).2) (z : Σ i, C i) :
    realizedLinearizationMap d η u₀ e₀ hu₀ hn p z = linearization η u e z :=
  linearizationMap_apply η _ p hu0 he0 hu he hξ hė z

/-- On a submodule `V` of realized pairs, `linearizationMap` is the vertical linearization on all
realized pairs restricted along the inclusion of `V` into `realizedPairs I d u₀ e₀`. -/
theorem linearizationMap_eq_realizedLinearizationMap_comp_inclusion [FiniteDimensional ℝ E']
    [T2Space M] [SigmaCompactSpace M] {d : NodalGluing.FlagPairData ι Flag C}
    (η : Perturbation C E J) {u₀ : (Σ i, C i) → M} {e₀ : E}
    (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f))
    {V : Submodule ℝ ((∀ w, TangentSpace I (u₀ w)) × E)}
    (hV : ∀ p ∈ V, IsRealizedAt I d u₀ e₀ p) :
    linearizationMap d η u₀ e₀ V hV =
      (realizedLinearizationMap d η u₀ e₀ hu₀ hn).comp
        (Submodule.inclusion (le_realizedPairs hV)) := by
  -- a complex curve is a smooth real surface
  have (i : ι) : IsManifold 𝓘(ℝ, ℂ) 1 (C i) :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
  have hW : ∀ q ∈ realizedPairs I d u₀ e₀, IsRealizedAt I d u₀ e₀ q := fun q hq ↦
    (mem_realizedPairs_iff hu₀ hn).1 hq
  rw [realizedLinearizationMap_def hu₀ hn hW]
  exact linearizationMap_eq_comp_inclusion η hV hW _

omit [I.Boundaryless] in
/-- At a regular point `(u₀, e₀)`, the map `u₀` takes equal values at the two points of each
node: the zero section is smooth and antilinear, so regularity gives a family through `u₀` that
respects the nodes. -/
theorem IsRegularAt.fstPoint_eq {d : NodalGluing.FlagPairData ι Flag C}
    {η : Perturbation C E J} {u₀ : (Σ i, C i) → M} {e₀ : E} (h : IsRegularAt d η u₀ e₀)
    (f : Flag) : u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f) := by
  obtain ⟨hu₀, -, hs⟩ := isRegularAt_iff.1 h
  obtain ⟨u, e, rfl, -, -, -, hn, -⟩ := hs 0 (fun i ↦ by
      -- the zero section along `u₀`, read through `Bundle.zeroSection`
      simpa only [Pi.zero_apply, zero_apply, Function.comp_def, Bundle.zeroSection] using
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp ((hu₀ i).comp
          (Bundle.contMDiff_proj fun y : C i ↦ TangentSpace 𝓘(ℝ, ℂ) y)))
    fun z ↦ by
      rw [Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero]
      exact isComplexAntilinear_zero
  exact hn 0 f

/-- **Regularity as surjectivity of the vertical linearization on all realized pairs.** On a
σ-compact Hausdorff manifold `M` modelled on a finite-dimensional space, a point `(u₀, e₀)` is
regular exactly when `u₀` is smooth on each component and takes equal values at the two points of
each node, `(u₀, e₀)` is a zero of the thickened operator, and every smooth section along `u₀`
with antilinear values is in the range of the single map `realizedLinearizationMap`. -/
theorem isRegularAt_iff_forall_mem_range_realizedLinearizationMap [FiniteDimensional ℝ E']
    [T2Space M] [SigmaCompactSpace M] {d : NodalGluing.FlagPairData ι Flag C}
    {η : Perturbation C E J} {u₀ : (Σ i, C i) → M} {e₀ : E} :
    IsRegularAt d η u₀ e₀ ↔ ∃ (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
      (hn : ∀ f, u₀ (NodalGluing.fstPoint d f) = u₀ (NodalGluing.sndPoint d f)),
      (∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0) ∧
      ∀ s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
        (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
          (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
        (∀ z, IsComplexAntilinear
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt (u₀ z)).toLinearMap (s z).toLinearMap) →
        s ∈ LinearMap.range (realizedLinearizationMap d η u₀ e₀ hu₀ hn) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu₀, hn, h0, hs⟩ ↦ isRegularAt_of_forall_mem_range _ hu₀ h0 hs⟩
  obtain ⟨hu₀, h0, hs⟩ := isRegularAt_iff_forall_exists_mem_range.1 h
  refine ⟨hu₀, h.fstPoint_eq, h0, fun s hsm hsa ↦ ?_⟩
  obtain ⟨V, hV, p, rfl⟩ := hs s hsm hsa
  rw [linearizationMap_eq_realizedLinearizationMap_comp_inclusion η hu₀ h.fstPoint_eq hV,
    LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

end StableMap

end SymplecticGeometry

end
