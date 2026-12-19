/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv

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

*Why a submodule is an input.* Closure of the realized pairs under sums would need a smooth
family whose variation is the sum of two given ones, which the library does not build. So the
domain is any submodule of realized pairs, given with the proof that its elements are realized.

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
      (mfderiv 𝓘(ℝ) I g 0 (1 : ℝ) : E') = mfderiv 𝓘(ℝ) I g' 0 (1 : ℝ) := by
    subst hg
    rfl
  rw [variation_def, variation_def]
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
  rw [variation_def, mfderiv_const, Prod.fst_zero, Pi.zero_apply]
  exact zero_apply _

/-- The realized pairs are closed under scalars: if `(ξ, ė)` is realized by `t ↦ (u t, e t)`,
then `c • (ξ, ė)` is realized by `t ↦ (u (c * t), e (c * t))`. -/
theorem IsRealizedAt.smul {d : NodalGluing.FlagPairData ι Flag C} {u₀ : (Σ i, C i) → M}
    {e₀ : E} {p : (∀ w, TangentSpace I (u₀ w)) × E} (hp : IsRealizedAt I d u₀ e₀ p) (c : ℝ) :
    IsRealizedAt I d u₀ e₀ (c • p) := by
  obtain ⟨u, e, hu0, he0, hu, he, hn, hξ, hė⟩ := isRealizedAt_iff.1 hp
  refine isRealizedAt_iff.2 ⟨fun t ↦ u (c * t), fun t ↦ e (c * t),
    by simp only [mul_zero, hu0], by simp only [mul_zero, he0], hu.comp_mul c,
    he.comp (contDiff_const.mul contDiff_id), fun t f ↦ hn _ f, fun z ↦ ?_, ?_⟩
  · rw [variation_comp_mul hu c z, hξ z, Prod.smul_fst, Pi.smul_apply]
    -- The two sides use the scalar actions on two tangent spaces of `M`, both that of `E'`.
    rfl
  · rw [deriv_comp_mul_left, mul_zero, hė, Prod.smul_snd]

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [I.Boundaryless]
  {J : SmoothAlmostComplexStructure I M}

/-- The **vertical linearization at `(u₀, e₀)`** of the thickened Cauchy–Riemann operator
`(u, e) ↦ ∂bar_J u + η u e`, on a submodule `V` of pairs `(ξ, ė)` each of which is realized by a
smooth family through `(u₀, e₀)` that respects the nodes `d` (`hV`): the linear map sending
`(ξ, ė)` to the section `z ↦ linearization η u e z` along `u₀`, for a family `t ↦ (u t, e t)`
that realizes it. By `linearizationMap_apply` the value does not depend on that family.

The domain is an input because the library does not show that the realized pairs are closed
under sums; any submodule of realized pairs may be used. -/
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

end StableMap

end SymplecticGeometry

end
