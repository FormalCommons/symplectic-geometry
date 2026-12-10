/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Chart
public import TauCeti.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Distribution.FlatChart
import SymplecticGeometry.Geometry.Manifold.Foliation.Constancy

/-!
# Transport along the leaves of a foliation

Let `𝓕` be a smooth foliation of rank `k` of a boundaryless finite-dimensional manifold `M`
modelled on `E`. This file studies how points move along the leaves of `𝓕`.

Its local tool is Tau Ceti's notion of a foliation chart, `TauCeti.Foliation.IsFoliationChart`,
whose plaques lie in leaves (`TauCeti.Foliation.IsFoliationChart.sameLeaf_of_snd_eq`). Tau Ceti's
`TauCeti.Foliation.exists_isFoliationChart` puts every point in the source of one when the model
`I` is boundaryless; `TauCeti.Foliation.exists_isFoliationChart_of_boundarylessManifold` does so
when only `M` is, from the flat partial diffeomorphism of
`TauCeti.IsInvolutiveDistribution.exists_flatPartialDiffeomorph` (a form of the Frobenius theorem)
and Tau Ceti's `TauCeti.Foliation.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd`. The second
coordinate of such a chart is a transverse coordinate of `𝓕`
(`TauCeti.Foliation.exists_transverseCoordinate`).

The file then shows that leaves can be followed smoothly
(`TauCeti.Foliation.SameLeaf.exists_transport`): if `x` and `y` lie on one leaf, a map `φ`,
smooth near `x`, sends `x` to `y` and every nearby point `z` to a point of the leaf of `z`. In a
foliation chart, translating the image by a vector with second component `0` moves two points of
the same plaque into each other. Along a curve tangent to `𝓕`, the second coordinate in a
foliation chart has derivative `0`, so it is constant on a piece of the curve near each parameter
(`TauCeti.Foliation.apply_eq_of_contMDiffOn_of_tangent`); composing such translations and using
that `[0, 1]` is connected (`IsPreconnected.induction₂'`) handles one curve, and Tau Ceti's
`TauCeti.Foliation.sameLeaf_le` handles chains of curves. It follows that the union of the leaves
through an open set is open (`TauCeti.Foliation.isOpen_saturation`): a point of the union is
carried back into the open set by such a map, and so are the points near it.

## Main results

* `TauCeti.Foliation.rank_le_finrank`: the rank of a foliation is at most the dimension of the
  model space.
* `TauCeti.Foliation.IsFoliationChart.snd_mfderiv_apply_eq_zero_iff`: in a foliation chart, a
  tangent vector lies in the tangent space of the foliation exactly when its image is horizontal.
* `TauCeti.Foliation.exists_isFoliationChart_of_boundarylessManifold`: a foliation chart around
  any point of a boundaryless manifold.
* `TauCeti.Foliation.exists_transverseCoordinate`: the second coordinate of a foliation chart, a
  map to `F₂` that is smooth near `x`, whose derivative has kernel the tangent space of `𝓕`, and
  whose fibres near `x` lie in leaves.
* `TauCeti.Foliation.SameLeaf.exists_transport`: smooth local transport along a leaf.
* `TauCeti.Foliation.isOpen_saturation`: the saturation of an open set is open.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19
  (foliations and flat charts)
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §5.4
-/

public section

noncomputable section

open Set Function Manifold Module TopologicalSpace TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace Foliation

section Rank

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (n + 1) M] {k : ℕ}

/-- The rank of a foliation of a nonempty manifold modelled on `E` is at most the dimension of
`E`. The point `x` only makes `M` nonempty: the empty manifold has foliations of every rank. -/
theorem rank_le_finrank (𝓕 : Foliation I n M k) (x : M) : k ≤ finrank 𝕜 E :=
  𝓕.finrank_distribution x ▸ Submodule.finrank_le _

end Rank

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n m : ℕ∞ω} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (n + 1) M] {k : ℕ} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- At a point `y` of the source of a foliation chart `φ`, a tangent vector `v` lies in the tangent
space of the foliation exactly when `dφ_y v` is horizontal. -/
theorem IsFoliationChart.snd_mfderiv_apply_eq_zero_iff {𝓕 : Foliation I n M k}
    {φ : PartialDiffeomorph I 𝓘(ℝ, F₁ × F₂) M (F₁ × F₂) m} (hφ : 𝓕.IsFoliationChart φ)
    (hm : m ≠ 0) {y : M} (hy : y ∈ φ.source) (v : TangentSpace I y) :
    (mfderiv I 𝓘(ℝ, F₁ × F₂) φ y v).2 = 0 ↔ v ∈ 𝓕.distribution y := by
  have h := hφ.map_mfderiv_distribution y hy
  obtain ⟨e, he⟩ := φ.isInvertible_mfderiv hm hy
  constructor
  · intro hv
    have hv' : (mfderiv I 𝓘(ℝ, F₁ × F₂) φ y).toLinearMap v ∈
        (𝓕.distribution y).map (mfderiv I 𝓘(ℝ, F₁ × F₂) φ y).toLinearMap := by
      rw [h]
      exact hv
    obtain ⟨w, hw, hwv⟩ := hv'
    rw [← he] at hwv
    exact e.injective hwv ▸ hw
  · intro hv
    have hv' := Submodule.mem_map_of_mem (f := (mfderiv I 𝓘(ℝ, F₁ × F₂) φ y).toLinearMap) hv
    rw [h] at hv'
    exact hv'

end Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {k : ℕ}
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- **Foliation charts on a boundaryless manifold.** Let `𝓕` be a smooth foliation of rank `k` of a
boundaryless manifold modelled on `E`, and let `F₁`, `F₂` be normed spaces with `dim F₁ = k` and
`dim E = k + dim F₂`. Every point `x` lies in the source of a foliation chart of `𝓕` into
`F₁ × F₂` whose target is a ball centred at the image of `x`.

Tau Ceti's `TauCeti.Foliation.exists_isFoliationChart` asks the model `I` to be boundaryless;
here only the manifold is. -/
theorem exists_isFoliationChart_of_boundarylessManifold (𝓕 : Foliation I ∞ M k)
    (h₁ : finrank ℝ F₁ = k)
    (h₂ : finrank ℝ E = k + finrank ℝ F₂) (x : M) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, F₁ × F₂) M (F₁ × F₂) ∞) (r : ℝ),
      𝓕.IsFoliationChart φ ∧ x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r := by
  obtain ⟨Φ, hx, -, -, hflat⟩ :=
    𝓕.isInvolutiveDistribution.exists_flatPartialDiffeomorph 𝓕.isContMDiffDistribution h₁ h₂ x
  have hΦ (y : M) (hy : y ∈ Φ.source) :
      (𝓕.distribution y).map (mfderiv I 𝓘(ℝ, F₁ × F₂) Φ y).toLinearMap =
        LinearMap.ker (LinearMap.snd ℝ F₁ F₂) := by
    obtain ⟨e, he⟩ := Φ.isInvertible_mfderiv (by simp) hy
    ext w
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hflat y hy v).2 hv, fun hw ↦ ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    refine ⟨v, (hflat y hy v).1 ?_, by simp [← he]⟩
    rw [← he]
    exact hw
  obtain ⟨φ, r, hφ, hxφ, hr, ht, -, -⟩ :=
    𝓕.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd Φ hΦ hx
  exact ⟨φ, r, hφ, hxφ, hr, ht⟩

/-- **Transverse coordinates of a foliation.** Let `𝓕` be a smooth foliation of rank `k` of a
boundaryless manifold modelled on `E`, and let `F₂` be a normed space with
`dim E = k + dim F₂`. Every point `x` has an open neighbourhood `V` with a map `ψ : M → F₂`,
smooth at every point of `V`, such that
* at every `z ∈ V`, the kernel of `dψ_z` is the tangent space of `𝓕`;
* two points of `V` with the same image under `ψ` lie on the same leaf of `𝓕`.

The map `ψ` is the second coordinate of a foliation chart
(`exists_isFoliationChart_of_boundarylessManifold`). -/
theorem exists_transverseCoordinate (𝓕 : Foliation I ∞ M k)
    (h₂ : finrank ℝ E = k + finrank ℝ F₂) (x : M) :
    ∃ (V : Opens M) (ψ : M → F₂), x ∈ V ∧ (∀ z ∈ V, ContMDiffAt I 𝓘(ℝ, F₂) ∞ ψ z) ∧
      (∀ z ∈ V, ∀ v : TangentSpace I z,
        mfderiv I 𝓘(ℝ, F₂) ψ z v = 0 ↔ v ∈ 𝓕.distribution z) ∧
      ∀ z ∈ V, ∀ z' ∈ V, ψ z = ψ z' → 𝓕.SameLeaf z z' := by
  obtain ⟨φ, -, hφ, hx, -, -⟩ := 𝓕.exists_isFoliationChart_of_boundarylessManifold
    (F₁ := EuclideanSpace ℝ (Fin k)) (F₂ := F₂) finrank_euclideanSpace_fin h₂ x
  refine ⟨⟨φ.source, φ.open_source⟩, fun z ↦ (φ z).2, hx, fun z hz ↦ ?_, fun z hz v ↦ ?_,
    fun z hz z' hz' h ↦ hφ.sameLeaf_of_snd_eq (by simp) hz hz' h⟩
  · exact contDiff_snd.contMDiff.contMDiffAt.comp z
      (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz))
  · -- The derivative of the second coordinate is the second component of that of the chart.
    have e : mfderiv I 𝓘(ℝ, F₂) (fun z ↦ (φ z).2) z v =
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × F₂) φ z v).2 :=
      (φ.mdifferentiableAt (by simp) hz).mvfderiv_snd_apply v
    rw [e]
    exact hφ.snd_mfderiv_apply_eq_zero_iff (by simp) hz v

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ F₁]
  [FiniteDimensional ℝ F₂] in
/-- The point `x` can be carried to `y` along the leaves of `𝓕` by a map that is smooth near `x`:
a map `φ`, smooth on a neighbourhood `V` of `x`, with `φ x = y` and each `z ∈ V` on the leaf of
`φ z`. -/
private def Transportable (𝓕 : Foliation I ∞ M k) (x y : M) : Prop :=
  ∃ V ∈ 𝓝 x, ∃ φ : M → M, ContMDiffOn I I ∞ φ V ∧ φ x = y ∧ ∀ z ∈ V, 𝓕.SameLeaf z (φ z)

variable {𝓕 : Foliation I ∞ M k}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ F₁]
  [FiniteDimensional ℝ F₂] in
private theorem transportable_refl (x : M) : Transportable 𝓕 x x :=
  ⟨univ, Filter.univ_mem, id, contMDiffOn_id, rfl, fun z _ ↦ SameLeaf.refl 𝓕 z⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ F₁]
  [FiniteDimensional ℝ F₂] in
private theorem Transportable.trans {x y z : M} (hxy : Transportable 𝓕 x y)
    (hyz : Transportable 𝓕 y z) : Transportable 𝓕 x z := by
  obtain ⟨V₁, hV₁, φ₁, hφ₁, rfl, hl₁⟩ := hxy
  obtain ⟨V₂, hV₂, φ₂, hφ₂, rfl, hl₂⟩ := hyz
  have hc : ContinuousAt φ₁ x := (hφ₁.contMDiffAt hV₁).continuousAt
  exact ⟨V₁ ∩ φ₁ ⁻¹' V₂, Filter.inter_mem hV₁ (hc.preimage_mem_nhds hV₂), φ₂ ∘ φ₁,
    hφ₂.comp (hφ₁.mono inter_subset_left) fun _ hz ↦ hz.2, rfl,
    fun z hz ↦ (hl₁ z hz.1).trans (hl₂ _ hz.2)⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ F₁]
  [FiniteDimensional ℝ F₂] in
/-- Two points of the source of a foliation chart with the same second coordinate can be carried
to each other: near `a`, translate the image by `φ b - φ a`, which stays in one plaque. -/
private theorem transportable_of_snd_eq {φ : PartialDiffeomorph I 𝓘(ℝ, F₁ × F₂) M (F₁ × F₂) ∞}
    (hφ : 𝓕.IsFoliationChart φ) {a b : M} (ha : a ∈ φ.source) (hb : b ∈ φ.source)
    (h : (φ a).2 = (φ b).2) : Transportable 𝓕 a b := by
  set d := φ b - φ a
  have hd : d.2 = 0 := by simp [d, h]
  let W : Set (F₁ × F₂) := φ.target ∩ (· + d) ⁻¹' φ.target
  have hW : IsOpen W :=
    φ.open_target.inter (φ.open_target.preimage (continuous_id.add continuous_const))
  refine ⟨φ.source ∩ φ ⁻¹' W,
    (φ.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_source hW).mem_nhds
      ⟨ha, φ.map_source ha, by simpa [d] using φ.map_source hb⟩,
    fun z ↦ φ.symm (φ z + d), ?_, by simp [d, φ.left_inv hb], fun z hz ↦ ?_⟩
  · exact φ.symm.contMDiffOn.comp ((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      (φ.contMDiffOn.mono inter_subset_left)) fun z hz ↦ hz.2.2
  · exact hφ.sameLeaf_of_snd_eq (by simp) hz.1 (φ.map_target hz.2.2)
      (by simp [φ.right_inv hz.2.2, hd])

/-- Along a curve tangent to `𝓕`, each point can be carried to each nearby point of the curve and
back: in a foliation chart around it, the second coordinate is constant along the curve. -/
private theorem eventually_transportable_curve (h₁ : finrank ℝ F₁ = k)
    (h₂ : finrank ℝ E = k + finrank ℝ F₂) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (htan : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) t ∈ 𝓕.distribution (γ t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝[Icc 0 1] t, Transportable 𝓕 (γ t) (γ s) ∧ Transportable 𝓕 (γ s) (γ t) := by
  obtain ⟨φ, -, hφ, hx, -, -⟩ := 𝓕.exists_isFoliationChart_of_boundarylessManifold h₁ h₂ (γ t)
  have hγO : γ ⁻¹' φ.source ∈ 𝓝[Icc 0 1] t :=
    (hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hx)
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhdsWithin_iff.mp hγO
  set S := Metric.ball t δ ∩ Icc 0 1
  -- The second coordinate of `φ` has derivative `0` along `𝓕`, so it is constant along `γ`
  -- on the convex set `S`.
  have hsnd (y : M) (hy : y ∈ φ.source) :
      MDifferentiableAt I 𝓘(ℝ, F₂) (fun y ↦ (φ y).2) y :=
    (ContinuousLinearMap.snd ℝ F₁ F₂).mdifferentiableAt.comp y (φ.mdifferentiableAt (by simp) hy)
  have hker (y : M) (hy : y ∈ φ.source) :
      𝓕.distribution y ≤ (mfderiv I 𝓘(ℝ, F₂) (fun y ↦ (φ y).2) y).ker := fun v hv ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ((φ.mdifferentiableAt (by simp) hy).mvfderiv_snd_apply v).trans
      ((hφ.snd_mfderiv_apply_eq_zero_iff (by simp) hy v).2 hv)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hδ)] with s hs
  have hs' : s ∈ S := ⟨hs.2, hs.1⟩
  have hst : (φ (γ s)).2 = (φ (γ t)).2 :=
    apply_eq_of_contMDiffOn_of_tangent hsnd hker hγ ((convex_ball t δ).inter (convex_Icc 0 1))
      inter_subset_right (fun r hr ↦ hδO hr) (fun r hr ↦ htan r hr.2) hs'
      ⟨Metric.mem_ball_self hδ, ht⟩
  exact ⟨transportable_of_snd_eq hφ hx (hδO hs') hst.symm,
    transportable_of_snd_eq hφ (hδO hs') hx hst⟩

/-- The ends of a curve tangent to `𝓕` can be carried to each other, by connectedness of
`[0, 1]`. -/
private theorem JoinedByTangentCurve.transportable (h₁ : finrank ℝ F₁ = k)
    (h₂ : finrank ℝ E = k + finrank ℝ F₂) {x y : M} (h : 𝓕.JoinedByTangentCurve x y) :
    Transportable 𝓕 x y ∧ Transportable 𝓕 y x := by
  obtain ⟨γ, hγ', rfl, rfl⟩ := joinedByTangentCurve_iff.mp h
  obtain ⟨hγ, htan⟩ := isLeafwisePath_iff.mp hγ'
  have key {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      Transportable 𝓕 (γ s) (γ t) :=
    isPreconnected_Icc.induction₂' (fun s t ↦ Transportable 𝓕 (γ s) (γ t))
      (fun _ hr ↦ eventually_transportable_curve h₁ h₂ hγ htan hr)
      (fun _ _ _ _ _ _ h h' ↦ h.trans h') hs ht
  exact ⟨key (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one),
    key (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)⟩

/-- **Transport along a leaf.** If `x` and `y` lie on the same leaf of a smooth foliation `𝓕` of a
boundaryless manifold, there are a neighbourhood `V` of `x` and a map `φ : M → M`, smooth on `V`,
with `φ x = y` and such that every `z ∈ V` lies on the same leaf as `φ z`. -/
theorem SameLeaf.exists_transport {x y : M} (h : 𝓕.SameLeaf x y) :
    ∃ V ∈ 𝓝 x, ∃ φ : M → M, ContMDiffOn I I ∞ φ V ∧ φ x = y ∧ ∀ z ∈ V, 𝓕.SameLeaf z (φ z) := by
  have hk := 𝓕.rank_le_finrank x
  refine (sameLeaf_le (r := fun a b ↦ Transportable 𝓕 a b ∧ Transportable 𝓕 b a)
    ⟨fun a ↦ ⟨transportable_refl a, transportable_refl a⟩, fun h ↦ h.symm,
      fun h h' ↦ ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
    (fun a b hab ↦ hab.transportable (F₁ := Fin k → ℝ) (F₂ := Fin (finrank ℝ E - k) → ℝ)
      (Module.finrank_fin_fun ℝ) (by rw [Module.finrank_fin_fun]; omega)) x y h).1

variable (𝓕) in
/-- **Saturations of open sets are open.** The union of the leaves of a smooth foliation of a
boundaryless manifold through the points of an open set is open. -/
theorem isOpen_saturation {s : Set M} (hs : IsOpen s) : IsOpen (⋃ x ∈ s, 𝓕.leaf x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
  obtain ⟨V, hV, φ, hφ, rfl, hl⟩ := (mem_leaf.1 hxy).symm.exists_transport
  filter_upwards [hV, (hφ.contMDiffAt hV).continuousAt.preimage_mem_nhds (hs.mem_nhds hx)]
    with z hz hz'
  exact mem_iUnion₂.2 ⟨φ z, hz', mem_leaf.2 (hl z hz).symm⟩

end Foliation

end TauCeti

end
