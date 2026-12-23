/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Divisor
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Arith
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Transversality of a map to a divisor with corners at a point

A thickening datum of a Floer trajectory carries a divisor `D ⊆ M × S¹ × Δⁿ` with a chart of
`Trajectory/Divisor.lean` at each of its points, and a thickened trajectory meets `D`
transversally. This file states that condition at a point, for a map `f` from any manifold `S`
into `X = M × S¹ × ℝⁿ`: at a point `z` with `f z ∈ D`, and through a chart `c` of `D` whose source
contains `f z`, the two normal coordinates `normal₁`, `normal₂` of the model of `c`, composed with
the derivatives of `c.chart` at `f z` and of `f` at `z`, give a linear map onto `ℝ × ℝ`.

The condition does not depend on the chart. On the divisor set of a model, the positive tangent
cone at `0` spans exactly the kernel of the two normal coordinates
(`DivisorModel.span_posTangentConeAt_divisorSet_zero`). Recentring both charts at the
point (`DivisorChart.recenter`) changes neither the normal coordinates nor the derivative of the
chart there, and the derivative at `0` of the transition between two charts at one point carries
the positive tangent cone of one divisor set into that of the other
(`DivisorChart.mapsTo_fderiv_transition`). So the two charts have the same kernel of normal
coordinates in the tangent space of `X` (`DivisorChart.ker_normalDeriv_eq`), and a linear map
composed with either is onto exactly when its range and that kernel span the tangent space
(`LinearMap.map_eq_top_iff`).

## Main definitions

* `SymplecticGeometry.Floer.DivisorModel.normalMap`: the two normal coordinates of a model.
* `SymplecticGeometry.Floer.DivisorChart.normalDeriv`: the normal coordinates of a chart composed
  with its derivative at a point.
* `SymplecticGeometry.Floer.IsTransverseAt I_S I D f z`: `f` is transverse to `D` at `z`.
* `SymplecticGeometry.Floer.IsTransverse I_S I D f`: `f` is transverse to `D` at every point.
* `SymplecticGeometry.Floer.IsTransverseAt.normalEquiv`: for `S` of dimension two and `f`
  transverse to `D` at a point sent into `D`, the normal coordinates of a chart after the
  derivative of `f`, as a linear isomorphism from the tangent space of `S` onto `ℝ × ℝ`.
* `SymplecticGeometry.Floer.PreservesNormalAt I_S I D f z a v`: moving `z` along `a` while the
  value moves by `v` keeps the normal coordinates of every chart at `f z` constant to first order.

## Main results

* `SymplecticGeometry.Floer.DivisorChart.mem_image_iff_normalMap_eq_zero`: on the source of a
  chart without an `extra` coordinate, a point of `M × S¹ × Δⁿ` lies in `D` if and only if the
  normal coordinates of its image vanish.
* `SymplecticGeometry.Floer.DivisorChart.mfderiv_normalMap_comp`: the derivative of the normal
  coordinates of a map read in a chart is the normal derivative of the chart composed with the
  derivative of the map.
* `SymplecticGeometry.Floer.DivisorChart.ker_normalDeriv_eq`: two charts of `D` whose sources
  contain a point of `D` have the same kernel of normal coordinates there.
* `SymplecticGeometry.Floer.isTransverseAt_iff`: transversality at a point can be checked through
  any one chart whose source contains the image of the point.
* `SymplecticGeometry.Floer.IsTransverseAt.normalEquiv_symm_normalDeriv_eq`: the inverse of
  `normalEquiv` after the normal coordinates of the chart is the same map for every chart,
  since all charts have the same kernel of normal coordinates.
* `SymplecticGeometry.Floer.IsTransverseAt.preservesNormalAt_normalCorrection` and
  `SymplecticGeometry.Floer.PreservesNormalAt.eq_normalCorrection`: for a transverse map from a
  surface, the normal correction of `v` is the one tangent vector that keeps the normal
  coordinates against `v`.
* `SymplecticGeometry.Floer.isTransverseAt_of_notMem` and
  `SymplecticGeometry.Floer.isTransverse_of_forall_notMem`: a map that misses `D` is transverse
  to it.
* `SymplecticGeometry.Floer.isTransverseAt_iff_surjective_mfderiv`: for a differentiable map,
  transversality at a point is the surjectivity of the derivative of the normal coordinates of
  one chart composed with the map.
* `SymplecticGeometry.Floer.isTransverse_halfLine_plane`: the planes `(a, b) ↦ ((t, a, b), θ)`
  are transverse to the ray `[0, ∞) × {0}` of `ℝ³` times the circle, `halfLine`; for `t ≥ 0`
  they meet it (`halfLine_plane_mem_image_simplexIncl_iff`), at a point of its essential boundary
  exactly when `t = 0` (`mem_essBoundary_halfLine_iff`).
* `SymplecticGeometry.Floer.not_isTransverseAt_of_rank_mfderiv_le_one`: a map whose
  derivative at a point sent into `D` has rank at most one is not transverse to `D` there;
  `SymplecticGeometry.Floer.IsDivisorModel.not_isTransverseAt_of_rank_mfderiv_le_one` takes the
  chart from `IsDivisorModel I D`.
* `SymplecticGeometry.Floer.not_isTransverse_const`: a constant map from a nonempty manifold onto
  a point at which `D` has a chart is not transverse to `D`;
  `SymplecticGeometry.Floer.not_isTransverse_halfLine_const` is its case for `halfLine`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, the transversality of a thickened
  Floer trajectory to the divisor of a thickening datum. Pardon asks that the derivative of the
  map be onto the quotient of the tangent space of `X` by that of `D`; here `D` is seen only
  through its charts, whose normal coordinates identify that quotient with `ℝ × ℝ`, since the
  span of the positive tangent cone at `0` of the divisor set of a model is their kernel
  (`DivisorModel.span_posTangentConeAt_divisorSet_zero`). The other conditions of that item
  (no node or mark is sent into `D`, and the closure of the image misses the essential boundary)
  are not part of the predicate.
-/

public section

open Set Module Function
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

/-! ### The normal coordinates of a model -/

namespace DivisorModel

variable {N : ℕ} (m : DivisorModel N)

/-- The two normal coordinates `normal₁`, `normal₂` of a model, as a continuous linear map
`ℝ^N → ℝ × ℝ`. -/
noncomputable def normalMap : (Fin N → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj m.normal₁).prod (ContinuousLinearMap.proj m.normal₂)

@[simp]
theorem normalMap_apply (y : Fin N → ℝ) : m.normalMap y = (y m.normal₁, y m.normal₂) :=
  (rfl)

theorem mem_ker_normalMap_iff {y : Fin N → ℝ} :
    y ∈ m.normalMap.ker ↔ y m.normal₁ = 0 ∧ y m.normal₂ = 0 := by
  simp [Prod.ext_iff]

/-- The normal coordinates of a model take every value. -/
theorem surjective_normalMap : Surjective m.normalMap := fun x ↦
  ⟨Pi.single m.normal₁ x.1 + Pi.single m.normal₂ x.2, by
    simp [m.normal₁_ne_normal₂, m.normal₁_ne_normal₂.symm]⟩

/-- Recentring a model keeps its normal coordinates. -/
@[simp]
theorem normalMap_recenter (z : Fin N → ℝ) : (m.recenter z).normalMap = m.normalMap := by
  ext1 y
  simp

/-- The divisor set lies in the kernel of the normal coordinates. -/
theorem divisorSet_subset_ker_normalMap :
    m.divisorSet ⊆ (m.normalMap.ker : Set (Fin N → ℝ)) := fun _ hy ↦ by
  obtain ⟨-, h₁, h₂, -⟩ := mem_divisorSet_iff.1 hy
  exact m.mem_ker_normalMap_iff.2 ⟨h₁, h₂⟩

/-- The positive tangent cone of the divisor set at any of its points lies in the kernel of the
normal coordinates. -/
theorem posTangentConeAt_divisorSet_subset_ker_normalMap {z : Fin N → ℝ} (hz : z ∈ m.divisorSet) :
    posTangentConeAt m.divisorSet z ⊆ (m.normalMap.ker : Set (Fin N → ℝ)) := by
  refine tangentConeAt_mono_field.trans ((tangentConeAt_mono (𝕜 := ℝ)
    m.divisorSet_subset_ker_normalMap).trans ?_)
  rw [Submodule.tangentConeAt_eq _ m.normalMap.isClosed_ker (m.divisorSet_subset_ker_normalMap hz)]

/-- The kernel of the normal coordinates is spanned by the positive tangent cone at `0` of the
divisor set: a vector `v` there is the difference of the two points `v + w` and `w` of the
divisor set, where `w` has the absolute values of the coordinates of `v` off the normal ones. -/
theorem ker_normalMap_le_span_posTangentConeAt :
    m.normalMap.ker ≤ Submodule.span ℝ (posTangentConeAt m.divisorSet 0) := by
  intro v hv
  rw [mem_ker_normalMap_iff] at hv
  set w : Fin N → ℝ := fun i ↦ if i = m.normal₁ ∨ i = m.normal₂ then 0 else |v i| with hw
  have hmem : ∀ i, i ≠ m.normal₁ → i ≠ m.normal₂ → ∀ y : Fin N → ℝ, y i = v i + w i ∨ y i = w i →
      0 ≤ y i := by
    intro i h₁ h₂ y hy
    have : w i = |v i| := by simp [hw, h₁, h₂]
    rcases hy with hy | hy <;> rw [hy, this]
    · linarith [neg_abs_le (v i)]
    · exact abs_nonneg _
  have hcone : ∀ y ∈ m.divisorSet, y ∈ posTangentConeAt m.divisorSet 0 := fun y hy ↦
    mem_posTangentConeAt_of_segment_subset (by
      simpa using m.convex_divisorSet.segment_subset m.zero_mem_divisorSet hy)
  have hw₁ : w m.normal₁ = 0 := by simp [hw]
  have hw₂ : w m.normal₂ = 0 := by simp [hw]
  have hD : ∀ y : Fin N → ℝ, (∀ i, y i = v i + w i) ∨ (∀ i, y i = w i) → y ∈ m.divisorSet := by
    intro y hy
    have hy' : ∀ i, y i = v i + w i ∨ y i = w i := fun i ↦ hy.imp (· i) (· i)
    refine mem_divisorSet_iff.2 ⟨mem_ambientSet_iff.2 fun i hi ↦
      hmem i (fun h ↦ m.normal₁_notMem_corners (h ▸ hi))
        (fun h ↦ m.normal₂_notMem_corners (h ▸ hi)) y (hy' i),
      ?_, ?_, fun c hc ↦ hmem c (m.extra_ne_normal₁ c hc) (m.extra_ne_normal₂ c hc) y (hy' c)⟩
    · rcases hy' m.normal₁ with h | h <;> simp [h, hv.1, hw₁]
    · rcases hy' m.normal₂ with h | h <;> simp [h, hv.2, hw₂]
  have h₁ := hcone (v + w) (hD _ (.inl fun _ ↦ rfl))
  have h₂ := hcone w (hD _ (.inr fun _ ↦ rfl))
  simpa using Submodule.sub_mem _ (Submodule.subset_span h₁) (Submodule.subset_span h₂)

/-- The positive tangent cone at `0` of the divisor set spans the kernel of the normal
coordinates. -/
theorem span_posTangentConeAt_divisorSet_zero :
    Submodule.span ℝ (posTangentConeAt m.divisorSet 0) = m.normalMap.ker :=
  le_antisymm (Submodule.span_le.2
      (m.posTangentConeAt_divisorSet_subset_ker_normalMap m.zero_mem_divisorSet))
    m.ker_normalMap_le_span_posTangentConeAt

end DivisorModel

/-! ### The normal coordinates of a chart in the tangent space -/

section Charts

variable {E_S H_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [TopologicalSpace H_S]
  (I_S : ModelWithCorners ℝ E_S H_S) {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
  {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}
  {p p' q : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)}

namespace DivisorChart

/-- On the source of a chart without an `extra` coordinate, a point of `M × S¹ × Δⁿ` lies in `D`
if and only if the two normal coordinates of its image under the chart vanish. -/
theorem mem_image_iff_normalMap_eq_zero (c : DivisorChart I D p) (h : c.model.extra = none)
    {x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)} (hx : x ∈ c.chart.source)
    (hxr : x ∈ range (simplexIncl M n)) :
    x ∈ simplexIncl M n '' D ↔ c.model.normalMap (c.chart x) = 0 := by
  obtain ⟨q, rfl⟩ := hxr
  refine ⟨fun ⟨q', hq'D, hq'⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← hq'] at hx ⊢
    exact c.model.divisorSet_subset_ker_normalMap (c.chart_apply_mem_divisorSet hq'D hx)
  · obtain ⟨h₁, h₂⟩ := c.model.mem_ker_normalMap_iff.1 h0
    have hmem : c.chart (simplexIncl M n q) ∈ c.chart.target ∩ c.model.divisorSet :=
      ⟨c.chart.map_source hx, DivisorModel.mem_divisorSet_iff.2
        ⟨c.chart_apply_mem_ambientSet hx, h₁, h₂, by simp [h]⟩⟩
    rw [← c.image_source_inter_image] at hmem
    obtain ⟨y, ⟨hy, hyD⟩, hyx⟩ := hmem
    rwa [← c.chart.injOn hy hx hyx]

/-- The normal coordinates of a chart `c` composed with the derivative of `c.chart` at a point
`x` of `X = M × S¹ × ℝⁿ`: a linear map from the tangent space of `X` at `x` to `ℝ × ℝ`. -/
noncomputable def normalDeriv (c : DivisorChart I D p) (x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)) :
    TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) x →L[ℝ] ℝ × ℝ :=
  c.model.normalMap.comp
    (mfderiv (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ) c.chart x)

theorem normalDeriv_def (c : DivisorChart I D p) (x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)) :
    c.normalDeriv x = c.model.normalMap.comp
      (mfderiv (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ)
        c.chart x) :=
  (rfl)

variable {I_S} in
/-- The derivative of the normal coordinates of a map `f` read in a chart `c`, at a point `z`
where `f` is differentiable and `f z` lies in the source of the chart, is the normal derivative
of the chart at `f z` composed with the derivative of `f` at `z`. -/
theorem mfderiv_normalMap_comp (c : DivisorChart I D p)
    {f : S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)} {z : S}
    (hf : MDifferentiableAt I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z)
    (hz : f z ∈ c.chart.source) :
    mfderiv I_S 𝓘(ℝ, ℝ × ℝ) (c.model.normalMap ∘ c.chart ∘ f) z =
      (c.normalDeriv (f z)).comp (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z) := by
  rw [mfderiv_comp z c.model.normalMap.mdifferentiableAt
      ((c.mdifferentiable.mdifferentiableAt hz).comp z hf),
    mfderiv_comp z (c.mdifferentiable.mdifferentiableAt hz) hf,
    ContinuousLinearMap.mfderiv_eq, normalDeriv_def]
  -- the two sides differ only by the associativity of composition
  rfl

/-- On the source of a chart, its normal coordinates in the tangent space take every value. -/
theorem surjective_normalDeriv (c : DivisorChart I D p) {x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)}
    (hx : x ∈ c.chart.source) : Surjective (c.normalDeriv x) :=
  c.model.surjective_normalMap.comp (c.mdifferentiable.mfderiv_surjective hx)

/-- Recentring a chart changes neither its normal coordinates nor its derivative. -/
@[simp]
theorem normalDeriv_recenter (c : DivisorChart I D p) (hq : q ∈ D)
    (h : simplexIncl M n q ∈ c.chart.source) (x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)) :
    (c.recenter hq h).normalDeriv x = c.normalDeriv x := by
  have hc : ⇑(c.recenter hq h).chart = fun y ↦ c.chart y - c.chart (simplexIncl M n q) :=
    funext (recenter_chart_apply c hq h)
  rw [normalDeriv_def, normalDeriv_def, hc, mfderiv_sub_const, recenter_model,
    DivisorModel.normalMap_recenter]

/-- For two charts at the same point `p`, the kernel of the normal coordinates of the first at
`p` lies in that of the second: the derivative at `0` of the transition carries the span of the
positive tangent cone of the first divisor set, which contains that kernel, into the span of that
of the second, which lies in its kernel. -/
theorem ker_normalDeriv_le (c c' : DivisorChart I D p) :
    (c.normalDeriv (simplexIncl M n p)).ker ≤
      (c'.normalDeriv (simplexIncl M n p)).ker := by
  set τ := c.chart.symm ≫ₕ c'.chart
  have hτ : (c'.chart : _ → _) =ᶠ[𝓝 (simplexIncl M n p)] τ ∘ c.chart := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source] with y hy
    rw [Function.comp_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      c.chart.left_inv hy]
  have hτ0 : HasMFDerivAt 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ) τ (c.chart (simplexIncl M n p)) (fderiv ℝ τ 0) := by
    rw [c.chart_apply]
    exact (hasFDerivAt_transition c c').hasMFDerivAt
  have hd : mfderiv (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ)
      c'.chart (simplexIncl M n p) = (fderiv ℝ τ 0).comp
        (mfderiv (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ)
          c.chart (simplexIncl M n p)) :=
    HasMFDerivAt.mfderiv <| HasMFDerivAt.congr_of_eventuallyEq_abuse
      (hτ0.comp _ (c.mdifferentiable.mdifferentiableAt c.mem_source).hasMFDerivAt) hτ
  have hspan : Submodule.span ℝ (posTangentConeAt c.model.divisorSet 0) ≤
      c'.model.normalMap.ker.comap (fderiv ℝ τ 0 : _ →ₗ[ℝ] _) :=
    Submodule.span_le.2 fun v hv ↦ c'.model.posTangentConeAt_divisorSet_subset_ker_normalMap
      c'.model.zero_mem_divisorSet
      (mapsTo_fderiv_transition c c' c.image_source_inter_image c'.image_source_inter_image hv)
  intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, normalDeriv_def] at hv ⊢
  rw [hd]
  exact LinearMap.mem_ker.1 (Submodule.mem_comap.1
    (hspan (c.model.ker_normalMap_le_span_posTangentConeAt (LinearMap.mem_ker.2 hv))))

/-- **The normal coordinates of two charts have the same kernel.** Two charts of `D`, at any
points, whose sources contain a point `x` of `D`, have the same kernel of normal coordinates in the
tangent space of `X` at `x`: recentring both at `x` reduces this to two charts at one point
(`ker_normalDeriv_le`). -/
theorem ker_normalDeriv_eq (c : DivisorChart I D p) (c' : DivisorChart I D p')
    {x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)} (hx : x ∈ simplexIncl M n '' D)
    (h : x ∈ c.chart.source) (h' : x ∈ c'.chart.source) :
    (c.normalDeriv x).ker = (c'.normalDeriv x).ker := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [← normalDeriv_recenter c hq h, ← normalDeriv_recenter c' hq h']
  exact le_antisymm (ker_normalDeriv_le _ _) (ker_normalDeriv_le _ _)

/-- Composed with a linear map `L` into the tangent space at a point `x` of `D`, the normal
coordinates of one chart whose source contains `x` are onto exactly when those of another are. -/
theorem surjective_normalDeriv_comp_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (c : DivisorChart I D p) (c' : DivisorChart I D p')
    {x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)} (hx : x ∈ simplexIncl M n '' D)
    (h : x ∈ c.chart.source) (h' : x ∈ c'.chart.source)
    (L : F →L[ℝ] TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) x) :
    Surjective ((c.normalDeriv x).comp L) ↔ Surjective ((c'.normalDeriv x).comp L) := by
  have key : ∀ A : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) x →L[ℝ] ℝ × ℝ,
      Surjective A → (Surjective (A.comp L) ↔ LinearMap.range (L : F →ₗ[ℝ] _) ⊔ A.ker = ⊤) :=
    fun A hA ↦ by
      rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
        LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 hA)]
  rw [key _ (c.surjective_normalDeriv h), key _ (c'.surjective_normalDeriv h'),
    ker_normalDeriv_eq c c' hx h h']

end DivisorChart

/-! ### Transversality at a point -/

variable (I D) in
/-- **Transversality to a divisor at a point.** A map `f : S → M × S¹ × ℝⁿ` is transverse to
`D ⊆ M × S¹ × Δⁿ` at `z` if, when `f z` lies in `D`, for every chart `c` of `D` whose source
contains `f z`, the normal coordinates of `c` composed with the derivatives of `c.chart` at `f z`
and of `f` at `z` are onto `ℝ × ℝ`. By `isTransverseAt_iff`, one such chart is enough.
The predicate does not ask that `D` have a chart at `f z`; at a point of `D` that no chart covers
it holds vacuously, so it is meant for divisors with `IsDivisorModel I D`. -/
def IsTransverseAt (f : S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)) (z : S) : Prop :=
  f z ∈ simplexIncl M n '' D → ∀ (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))
    (c : DivisorChart I D p), f z ∈ c.chart.source →
      Surjective ((c.normalDeriv (f z)).comp
        (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z))

variable (I D) in
/-- A map `f : S → M × S¹ × ℝⁿ` is transverse to `D` if it is transverse to `D` at every point. -/
def IsTransverse (f : S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ z, IsTransverseAt I_S I D f z

variable {I_S} {f : S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)} {z : S}

theorem isTransverseAt_def :
    IsTransverseAt I_S I D f z ↔ (f z ∈ simplexIncl M n '' D →
      ∀ (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) (c : DivisorChart I D p),
        f z ∈ c.chart.source →
          Surjective ((c.normalDeriv (f z)).comp
            (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z))) :=
  Iff.rfl

theorem isTransverse_iff : IsTransverse I_S I D f ↔ ∀ z, IsTransverseAt I_S I D f z :=
  Iff.rfl

/-- A map transverse to `D` is transverse to `D` at each point. -/
theorem IsTransverse.isTransverseAt (h : IsTransverse I_S I D f) (z : S) :
    IsTransverseAt I_S I D f z :=
  isTransverse_iff.1 h z

/-- **Transversality can be checked through one chart.** At a point `z` with `f z ∈ D`, for any
chart `c` of `D` whose source contains `f z`, `f` is transverse to `D` at `z` exactly when the
normal coordinates of `c` composed with the derivatives of `c.chart` and of `f` are onto. -/
theorem isTransverseAt_iff (hz : f z ∈ simplexIncl M n '' D) (c : DivisorChart I D p)
    (hc : f z ∈ c.chart.source) :
    IsTransverseAt I_S I D f z ↔
      Surjective ((c.normalDeriv (f z)).comp
        (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z)) := by
  rw [isTransverseAt_def]
  exact ⟨fun h ↦ h hz p c hc,
    fun h _ _ c' hc' ↦ (c.surjective_normalDeriv_comp_iff c' hz hc hc' _).1 h⟩

/-- **Transversality through one chart, as a derivative.** At a point `z` where `f` is
differentiable with `f z ∈ D`, for any chart `c` of `D` whose source contains `f z`, `f` is
transverse to `D` at `z` exactly when the derivative at `z` of the normal coordinates of
`c.chart ∘ f` is onto `ℝ × ℝ`. -/
theorem isTransverseAt_iff_surjective_mfderiv (hz : f z ∈ simplexIncl M n '' D)
    (c : DivisorChart I D p) (hc : f z ∈ c.chart.source)
    (hf : MDifferentiableAt I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z) :
    IsTransverseAt I_S I D f z ↔
      Surjective (mfderiv I_S 𝓘(ℝ, ℝ × ℝ) (c.model.normalMap ∘ c.chart ∘ f) z) := by
  rw [isTransverseAt_iff hz c hc, c.mfderiv_normalMap_comp hf hc]
  -- the two sides differ only in how the tangent spaces are written
  rfl

/-! ### The normal coordinates of a transverse map from a surface -/

section NormalEquiv

variable (h : IsTransverseAt I_S I D f z)
  (hz : f z ∈ simplexIncl M n '' D) (c : DivisorChart I D p) (hc : f z ∈ c.chart.source)
  (hS : finrank ℝ E_S = 2)

/-- **The normal coordinates of a transverse map from a surface.** If `S` is modelled on a real
space of dimension two and `f` is transverse to `D` at a point `z` that it sends into `D`, then
for a chart `c` of `D` whose source contains `f z`, the normal coordinates of `c` composed with the
derivative of `f` at `z` are a linear isomorphism from the tangent space of `S` at `z` onto
`ℝ × ℝ`: they are onto by transversality, and both spaces have dimension two. -/
noncomputable def IsTransverseAt.normalEquiv : TangentSpace I_S z ≃ₗ[ℝ] ℝ × ℝ :=
  haveI : FiniteDimensional ℝ E_S := Module.finite_of_finrank_eq_succ hS
  LinearEquiv.ofBijective
    ((c.normalDeriv (f z)).comp (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z) :
      TangentSpace I_S z →ₗ[ℝ] ℝ × ℝ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        -- the tangent space of `S` at `z` is `E_S` by definition
        rw [Module.finrank_prod, Module.finrank_self]; exact hS)).2
      ((isTransverseAt_iff hz c hc).1 h), (isTransverseAt_iff hz c hc).1 h⟩

@[simp]
theorem IsTransverseAt.normalEquiv_apply (v : TangentSpace I_S z) :
    h.normalEquiv hz c hc hS v =
      c.normalDeriv (f z) (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z v) :=
  (rfl)

/-- The derivative of `f` after the inverse of `IsTransverseAt.normalEquiv` has the prescribed
normal coordinates. -/
@[simp]
theorem IsTransverseAt.normalDeriv_mfderiv_normalEquiv_symm (w : ℝ × ℝ) :
    c.normalDeriv (f z) (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z
      ((h.normalEquiv hz c hc hS).symm w)) = w := by
  rw [← h.normalEquiv_apply hz c hc hS, LinearEquiv.apply_symm_apply]

/-- The inverse of `IsTransverseAt.normalEquiv` sends the normal coordinates of `mfderiv f z v`
back to `v`. -/
@[simp]
theorem IsTransverseAt.normalEquiv_symm_apply_normalDeriv_mfderiv (v : TangentSpace I_S z) :
    (h.normalEquiv hz c hc hS).symm
      (c.normalDeriv (f z) (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z v)) = v := by
  rw [← h.normalEquiv_apply hz c hc hS, LinearEquiv.symm_apply_apply]

/-- The inverse of `IsTransverseAt.normalEquiv` after the normal coordinates, followed by the
derivative of `f` at `z`, differs from the identity of the tangent space of `X` at `f z` by a
vector in the kernel of the normal coordinates of `c`. -/
theorem IsTransverseAt.mfderiv_normalEquiv_symm_normalDeriv_sub_mem_ker
    (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z
        ((h.normalEquiv hz c hc hS).symm (c.normalDeriv (f z) v)) - v ∈
      (c.normalDeriv (f z)).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    h.normalDeriv_mfderiv_normalEquiv_symm, sub_self]

/-- A tangent vector `a` of `S` at `z` such that `mfderiv f z a + v` lies in the kernel of the
normal coordinates of `c` is minus the inverse of `IsTransverseAt.normalEquiv` applied to the
normal coordinates of `v`. -/
theorem IsTransverseAt.eq_neg_normalEquiv_symm_normalDeriv_of_add_mem_ker
    {a : TangentSpace I_S z} {v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)}
    (hav : mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z a + v ∈
      (c.normalDeriv (f z)).ker) :
    a = -(h.normalEquiv hz c hc hS).symm (c.normalDeriv (f z) v) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, add_eq_zero_iff_eq_neg] at hav
  rw [← map_neg, ← hav, h.normalEquiv_symm_apply_normalDeriv_mfderiv]

/-- **The inverse of `normalEquiv` after the normal coordinates does not depend on the chart:
kernels.** For two charts `c`, `c'` of `D` whose sources contain `f z`, a tangent vector `v` of
`X` at `f z` minus `mfderiv f z` of the preimage under the `normalEquiv` of `c` of its normal
coordinates for `c` lies in the kernel of the normal coordinates of `c'` too. -/
theorem IsTransverseAt.mfderiv_normalEquiv_symm_normalDeriv_sub_mem_ker_of_chart
    (c' : DivisorChart I D p') (hc' : f z ∈ c'.chart.source)
    (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z
        ((h.normalEquiv hz c hc hS).symm (c.normalDeriv (f z) v)) - v ∈
      (c'.normalDeriv (f z)).ker :=
  DivisorChart.ker_normalDeriv_eq c c' hz hc hc' ▸
    h.mfderiv_normalEquiv_symm_normalDeriv_sub_mem_ker hz c hc hS v

/-- **The inverse of `normalEquiv` after the normal coordinates does not depend on the
chart.** For two charts `c`, `c'` of `D` whose sources contain `f z`, the inverse of
`IsTransverseAt.normalEquiv` after the normal coordinates is the same map from the tangent space
of `X` at `f z` to that of `S` at `z`. -/
theorem IsTransverseAt.normalEquiv_symm_normalDeriv_eq (c' : DivisorChart I D p')
    (hc' : f z ∈ c'.chart.source)
    (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    (h.normalEquiv hz c hc hS).symm (c.normalDeriv (f z) v) =
      (h.normalEquiv hz c' hc' hS).symm (c'.normalDeriv (f z) v) := by
  exact (h.normalEquiv hz c' hc' hS).injective <| by
    simpa [sub_eq_zero] using
      h.mfderiv_normalEquiv_symm_normalDeriv_sub_mem_ker_of_chart hz c hc hS c' hc' v

end NormalEquiv

/-! ### First-order motions that keep the normal coordinates -/

variable (I_S I D) in
/-- **A first-order motion that keeps the normal coordinates.** For a map
`f : S → M × S¹ × ℝⁿ`, a tangent vector `a` of `S` at `z` and a tangent vector `v` of
`X = M × S¹ × ℝⁿ` at `f z`, this says that for every chart `c` of `D` whose source contains `f z`,
`mfderiv f z a + v` lies in the kernel of the normal coordinates of `c` at `f z`: moving `z` along
`a` while the value moves by `v` keeps the normal coordinates of every such chart constant to
first order. It holds vacuously when no chart of `D` has `f z` in its source. -/
def PreservesNormalAt (f : S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)) (z : S)
    (a : TangentSpace I_S z) (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    Prop :=
  ∀ (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) (c : DivisorChart I D p),
    f z ∈ c.chart.source →
      mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z a + v ∈ (c.normalDeriv (f z)).ker

theorem preservesNormalAt_def {a : TangentSpace I_S z}
    {v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)} :
    PreservesNormalAt I_S I D f z a v ↔
      ∀ (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) (c : DivisorChart I D p),
        f z ∈ c.chart.source →
          mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z a + v ∈
            (c.normalDeriv (f z)).ker :=
  Iff.rfl

/-! ### The normal correction of a transverse map from a surface -/

section NormalCorrection

variable (hD : IsDivisorModel I D) (h : IsTransverseAt I_S I D f z)
  (hz : f z ∈ simplexIncl M n '' D) (hS : finrank ℝ E_S = 2)

/-- **The normal correction of a transverse map from a surface.** If `D` has a chart at each of its
points, `S` is modelled on a real space of dimension two and `f` is transverse to `D` at a point
`z` that it sends into `D`, the normal correction sends a tangent vector `v` of `X` at `f z` to
minus the inverse of `IsTransverseAt.normalEquiv` applied to the normal coordinates of `v`, for a
chart of `D` at the point `f z`. It does not depend on the chart
(`IsTransverseAt.normalCorrection_apply`), and it is the one tangent vector `a` of `S` at `z` for
which `mfderiv f z a + v` lies in the kernel of the normal coordinates
(`IsTransverseAt.mfderiv_normalCorrection_add_mem_ker`,
`IsTransverseAt.eq_normalCorrection_of_add_mem_ker`). -/
noncomputable def IsTransverseAt.normalCorrection :
    TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z) →ₗ[ℝ] TangentSpace I_S z :=
  let c := (isDivisorModel_iff.1 hD _ hz.choose_spec.1).some;
  -(LinearEquiv.toLinearMap
      (h.normalEquiv hz c (hz.choose_spec.2.subst (motive := (· ∈ c.chart.source)) c.mem_source)
        hS).symm ∘ₗ
    (c.normalDeriv (f z)).toLinearMap)

/-- The normal correction through any chart `c` of `D` whose source contains `f z`: minus the
inverse of the `normalEquiv` of `c` applied to the normal coordinates of `c`. -/
theorem IsTransverseAt.normalCorrection_apply (c : DivisorChart I D p)
    (hc : f z ∈ c.chart.source) (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    h.normalCorrection hD hz hS v = -(h.normalEquiv hz c hc hS).symm (c.normalDeriv (f z) v) := by
  rw [normalCorrection, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe, h.normalEquiv_symm_normalDeriv_eq hz _ _ hS c hc]

/-- **The normal correction keeps the point on the divisor to first order**: for a tangent vector
`v` of `X` at `f z`, the derivative of `f` at `z` applied to the normal correction of `v`, plus
`v`, lies in the kernel of the normal coordinates of every chart of `D` whose source contains
`f z`. -/
theorem IsTransverseAt.mfderiv_normalCorrection_add_mem_ker (c : DivisorChart I D p)
    (hc : f z ∈ c.chart.source) (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z (h.normalCorrection hD hz hS v) + v ∈
      (c.normalDeriv (f z)).ker := by
  rw [h.normalCorrection_apply hD hz hS c hc, map_neg, neg_add_eq_sub, ← neg_sub]
  exact Submodule.neg_mem _ (h.mfderiv_normalEquiv_symm_normalDeriv_sub_mem_ker hz c hc hS v)

/-- **The normal correction is the only such vector**: a tangent vector `a` of `S` at `z` such that
`mfderiv f z a + v` lies in the kernel of the normal coordinates of a chart of `D` whose source
contains `f z` is the normal correction of `v`. -/
theorem IsTransverseAt.eq_normalCorrection_of_add_mem_ker (c : DivisorChart I D p)
    (hc : f z ∈ c.chart.source) {a : TangentSpace I_S z}
    {v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)}
    (hav : mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z a + v ∈
      (c.normalDeriv (f z)).ker) :
    a = h.normalCorrection hD hz hS v :=
  (h.eq_neg_normalEquiv_symm_normalDeriv_of_add_mem_ker hz c hc hS hav).trans
    (h.normalCorrection_apply hD hz hS c hc v).symm

/-- **The normal correction keeps the normal coordinates to first order**, against the vector
that it corrects. -/
theorem IsTransverseAt.preservesNormalAt_normalCorrection
    (v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)) :
    PreservesNormalAt I_S I D f z (h.normalCorrection hD hz hS v) v :=
  preservesNormalAt_def.2 fun _ c hc ↦ h.mfderiv_normalCorrection_add_mem_ker hD hz hS c hc v

/-- **Only the normal correction keeps the normal coordinates to first order**: a tangent vector
`a` of `S` at `z` that keeps them against `v` is the normal correction of `v`. -/
theorem PreservesNormalAt.eq_normalCorrection {a : TangentSpace I_S z}
    {v : TangentSpace (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (f z)}
    (ha : PreservesNormalAt I_S I D f z a v) : a = h.normalCorrection hD hz hS v := by
  have ⟨q, hq, hqf⟩ := hz
  obtain ⟨c⟩ := isDivisorModel_iff.1 hD q hq
  have hc : f z ∈ c.chart.source := hqf ▸ c.mem_source
  exact h.eq_normalCorrection_of_add_mem_ker hD hz hS c hc (preservesNormalAt_def.1 ha _ c hc)

end NormalCorrection

/-- A map is transverse to `D` at a point that it does not send into `D`. -/
theorem isTransverseAt_of_notMem (h : f z ∉ simplexIncl M n '' D) :
    IsTransverseAt I_S I D f z :=
  isTransverseAt_def.2 fun h' ↦ (h h').elim

/-- **A map that misses a divisor is transverse to it.** -/
theorem isTransverse_of_forall_notMem (h : ∀ z, f z ∉ simplexIncl M n '' D) :
    IsTransverse I_S I D f :=
  isTransverse_iff.2 fun z ↦ isTransverseAt_of_notMem (h z)

/-- **Every map is transverse to the empty divisor.** -/
@[simp]
theorem isTransverse_empty : IsTransverse I_S I (∅ : Set (M × AddCircle (1 : ℝ) ×
    TauCeti.orderPolytope (Fin n))) f :=
  isTransverse_of_forall_notMem fun _ ↦ by simp

/-- **A map whose derivative has rank at most one is not transverse to a divisor.** If `f` sends
`z` into `D`, `D` has a chart whose source contains `f z`, and the derivative of `f` at `z` has
rank at most one, then `f` is not transverse to `D` at `z`: the normal coordinates of the chart
composed with that derivative have rank at most one, so they are not onto `ℝ × ℝ`. -/
theorem not_isTransverseAt_of_rank_mfderiv_le_one (hz : f z ∈ simplexIncl M n '' D)
    (c : DivisorChart I D p) (hc : f z ∈ c.chart.source)
    (hf : (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z).toLinearMap.rank ≤ 1) :
    ¬IsTransverseAt I_S I D f z := by
  rw [isTransverseAt_iff hz c hc]
  intro hs
  have hle := (LinearMap.lift_rank_comp_le_right _ (c.normalDeriv (f z)).toLinearMap).trans
    (Cardinal.lift_le.2 hf)
  rw [LinearMap.rank, ← ContinuousLinearMap.toLinearMap_comp, rank_range_of_surjective _ hs,
    rank_prod', rank_self, Cardinal.lift_one, Cardinal.lift_le_one_iff] at hle
  exact absurd hle (by norm_num)

/-- **A map whose derivative has rank at most one is not transverse to a modelled divisor.** If
`D` has a chart at each of its points, `f` sends `z` into `D`, and the derivative of `f` at `z`
has rank at most one, then `f` is not transverse to `D` at `z`. -/
theorem IsDivisorModel.not_isTransverseAt_of_rank_mfderiv_le_one (hD : IsDivisorModel I D)
    (hz : f z ∈ simplexIncl M n '' D)
    (hf : (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f z).toLinearMap.rank ≤ 1) :
    ¬IsTransverseAt I_S I D f z := by
  obtain ⟨q, hq, hqf⟩ := hz
  obtain ⟨c⟩ := isDivisorModel_iff.1 hD q hq
  exact Floer.not_isTransverseAt_of_rank_mfderiv_le_one ⟨q, hq, hqf⟩ c (hqf ▸ c.mem_source) hf

/-- **A constant map onto a point of a divisor is not transverse to it.** If `D` has a chart `c`
at `p`, then a constant map from a nonempty manifold onto `p` has zero derivative, so the normal
coordinates of `c` composed with it are not onto `ℝ × ℝ`. -/
theorem not_isTransverse_const [Nonempty S] (c : DivisorChart I D p) :
    ¬IsTransverse I_S I D fun _ : S ↦ simplexIncl M n p := by
  intro h
  obtain ⟨z⟩ := ‹Nonempty S›
  refine not_isTransverseAt_of_rank_mfderiv_le_one (f := fun _ : S ↦ simplexIncl M n p)
    (z := z) (mem_image_of_mem _ c.mem) c c.mem_source ?_ (h.isTransverseAt z)
  simp [mfderiv_const]

/-! ### Example: planes and the ray times the circle -/

/-- The plane `(a, b) ↦ ((t, a, b), θ)` of `ℝ³ × S¹ × ℝ⁰` meets the divisor `halfLine` at `w`
exactly when `w = 0` and `0 ≤ t`. -/
theorem halfLine_plane_mem_image_simplexIncl_iff (t : ℝ) (θ : AddCircle (1 : ℝ)) (w : ℝ × ℝ) :
    ((t, w.1, w.2), θ, (0 : Fin 0 → ℝ)) ∈ simplexIncl (ℝ × ℝ × ℝ) 0 '' halfLine ↔
      w = 0 ∧ 0 ≤ t := by
  rw [image_simplexIncl_halfLine]
  simp [Prod.ext_iff]

/-- **A plane is transverse to the ray times the circle.** For `t : ℝ` and `θ ∈ S¹`, the plane
`(a, b) ↦ ((t, a, b), θ)` of `ℝ³ × S¹ × ℝ⁰` is transverse to the divisor `halfLine` of
`isDivisorModel_halfLine`. By `halfLine_plane_mem_image_simplexIncl_iff`, the plane meets the
divisor only for `t ≥ 0`, at `(a, b) = 0`, and by `mem_essBoundary_halfLine_iff` the point where
they meet lies in the essential boundary exactly when `t = 0`. -/
theorem isTransverse_halfLine_plane (t : ℝ) (θ : AddCircle (1 : ℝ)) :
    IsTransverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine
      (fun w : ℝ × ℝ ↦ ((t, w.1, w.2), θ, (0 : Fin 0 → ℝ))) := by
  set f : ℝ × ℝ → (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ) :=
    fun w ↦ ((t, w.1, w.2), θ, 0) with hf_def
  refine isTransverse_iff.2 fun z ↦ ?_
  by_cases hz : f z ∈ simplexIncl (ℝ × ℝ × ℝ) 0 '' halfLine
  · obtain ⟨q, hq, hqz⟩ := id hz
    rw [simplexIncl_apply] at hqz
    have hq₁ : q.1 = (t, z.1, z.2) := congrArg Prod.fst hqz
    have hq₂ : q.2.1 = θ := congrArg (fun x ↦ x.2.1) hqz
    set c := halfLineDivisorChart q hq
    have hsrc : ∀ w, f w ∈ c.chart.source := fun w ↦ by
      rw [halfLineDivisorChart_chart_source, hq₁, hq₂]
      exact ⟨fun h ↦ h, mem_chart_source ℝ θ, mem_univ _⟩
    have hdiff : MDifferentiable 𝓘(ℝ, ℝ × ℝ)
        (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, Fin 0 → ℝ))) f := fun w ↦
      ((by fun_prop : Differentiable ℝ fun w : ℝ × ℝ ↦ (t, w.1, w.2)).mdifferentiable w).prodMk
        mdifferentiableAt_const
    have hid : c.model.normalMap ∘ c.chart ∘ f = id := funext fun w ↦ by
      simp [c, halfLineDivisorChart_chart_apply_normal₁, halfLineDivisorChart_chart_apply_normal₂,
        hf_def]
    rw [isTransverseAt_iff_surjective_mfderiv hz c (hsrc z) (hdiff z), hid,
      mfderiv_id]
    exact surjective_id
  · exact isTransverseAt_of_notMem hz

/-- A constant map from a nonempty manifold onto a point of `halfLine` is not transverse to
`halfLine`. -/
theorem not_isTransverse_halfLine_const [Nonempty S]
    {p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0)} (hp : p ∈ halfLine) :
    ¬IsTransverse I_S 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine fun _ : S ↦ simplexIncl (ℝ × ℝ × ℝ) 0 p :=
  not_isTransverse_const (halfLineDivisorChart p hp)

end Charts

end SymplecticGeometry.Floer
