/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import TauCeti.Geometry.Manifold.Boundary.Collar.Euclidean

/-!
# Local collars from a half-space chart

A chart of a space `M` into the half-space `EuclideanHalfSpace (m + 1)` that reads a set `B` of `M`
as the points with first coordinate `0` gives local collars of `B` in `M` as small as wanted
(`OpenPartialHomeomorph.exists_isCollar_of_mem_nhds`): every point `x` of `B` in the source of the
chart has an open neighbourhood `D` in `B` whose inclusion into `M` has a collar inside a given
neighbourhood of `x`, meeting `B` only at depth `0`.

The proof carries back by the inverse of the chart the explicit collar of the boundary of the
half-space, `TauCeti.EuclideanHalfSpace.isCollar_boundaryParam`. First that collar is cut down near
the boundary point read by the chart: a collar of a map `f`, near a point `z`, restricts to an open
neighbourhood of `z` and shrinks in depth so that it stays in a given open neighbourhood of `f z`
(`TauCeti.IsCollar.exists_isCollar_restrict_range_subset`). This is a neighbourhood version of
Tau Ceti's `TauCeti.IsCollar.exists_isCollar_forall_mem`, which shrinks only the collar above `z`.

Both proofs adapt Tau Ceti's `TauCeti.isLocallyCollared_subtypeVal_boundary_of_isCollared`, which
takes the same steps for the charts of a charted space over a collared model, to a single chart
into the half-space.

For a chart `φ` into a half-space `{x | 0 ≤ f x}` of any real normed space and a vector `v` with
`f v = 1`, there is also an explicit collar: on the points that `φ` reads on the hyperplane
`f = 0` near a point `c`, the straight collar `(m, τ) ↦ φ⁻¹ (φ m + δ τ v)`
(`OpenPartialHomeomorph.isCollar_symm_image_halfSpace_add_smul`), carried by `φ⁻¹` from the
straight collar `(x, τ) ↦ x + δ τ v` of the hyperplane in the half-space.

Both collars are moved from the base `N` of a collar `c` of `f : N → M` to the range of `f` by
`TauCeti.IsCollar.exists_isCollar_subtypeVal`, whose proof is that of Tau Ceti's
`TauCeti.IsCollared.subtypeVal_range`, with the formula of the new collar kept.

A collar is the collared map at every point of depth `0`
(`TauCeti.IsCollar.apply_eq_of_coe_eq_zero`).

## Main results

* `TauCeti.IsCollar.exists_isCollar_restrict_range_subset`: near a point `z`, a collar of `f`
  restricts to a collar of `f` on an open neighbourhood of `z` with values in a given open
  neighbourhood of `f z`.
* `OpenPartialHomeomorph.exists_isCollar_of_mem_nhds`: a half-space chart gives local collars of
  the set it reads as the boundary, inside any neighbourhood of a point.
* `TauCeti.IsCollar.exists_isCollar_subtypeVal`: a collar of `f` gives a collar of the inclusion
  of the range of `f`.
* `StrongDual.isCollar_halfSpace_add_smul`: the straight collar of the hyperplane `f = 0` in the
  half-space `{x | 0 ≤ f x}`.
* `OpenPartialHomeomorph.isCollar_symm_image_halfSpace_add_smul`: the straight collar in a chart
  to a half-space.

## References

* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open Set Topology

namespace TauCeti.IsCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

/-- A collar takes the value of the map it collars at every point of depth `0`. -/
theorem apply_eq_of_coe_eq_zero (h : IsCollar f c) {q : N × Ico (0 : ℝ) 1} (hq : (q.2 : ℝ) = 0) :
    c q = f q.1 := by
  obtain ⟨x, t⟩ := q
  obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext hq
  exact h.apply_zero x

/-- **Shrinking a collar near a point.** Let `c` be a collar of `f : N → M`, and `W` an open
neighbourhood of `f z`. Then there are an open neighbourhood `U` of `z` and a collar `c'` of the
restriction of `f` to `U` with values in `W`. Each point `c' (p, t)` is a point `c (p, s)` of the
collar above the same point `p`. -/
theorem exists_isCollar_restrict_range_subset (h : IsCollar f c) {W : Set M} (hW : IsOpen W)
    {z : N} (hz : f z ∈ W) :
    ∃ U : Set N, IsOpen U ∧ z ∈ U ∧ ∃ c' : U × Ico (0 : ℝ) 1 → M,
      IsCollar (f ∘ ((↑) : U → N)) c' ∧ range c' ⊆ W ∧ ∀ q, ∃ t, c' q = c ((q.1 : N), t) := by
  have hmem : (z, (⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)) ∈ c ⁻¹' W := by
    rw [mem_preimage, h.apply_zero]
    exact hz
  obtain ⟨u, hu, v, hv, huv⟩ :=
    mem_nhds_prod_iff.1 ((hW.preimage h.isOpenEmbedding.continuous).mem_nhds hmem)
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  have hr : min ε 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  -- Restrict to the open set `interior u` and scale the depth by `min ε 1`.
  refine ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.2 hu, _,
    (h.restrict isOpen_interior).scale _ hr, ?_, fun q ↦ ⟨_, rfl⟩⟩
  rintro _ ⟨⟨p, t⟩, rfl⟩
  refine huv ⟨interior_subset p.property, hεv ?_⟩
  simp only [Prod.map_apply, id_eq]
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hr.1.le t.property.1)]
  exact (mul_lt_of_lt_one_right hr.1 t.property.2).trans_le (min_le_left _ _)

/-- **A collar of the inclusion of the image.** If `c` is a collar of `f : N → M` and `D` is the
range of `f`, then the inclusion of `D` into `M` has a collar `c'` with
`c' (f x, t) = c (x, t)`. -/
theorem exists_isCollar_subtypeVal (h : IsCollar f c) {D : Set M} (hD : range f = D) :
    ∃ c' : D × Ico (0 : ℝ) 1 → M, IsCollar (Subtype.val : D → M) c' ∧
      ∀ x (hx : f x ∈ D) t, c' (⟨f x, hx⟩, t) = c (x, t) := by
  subst hD
  let ψ := h.isEmbedding.toHomeomorph
  have hf : f ∘ ψ.symm = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val (ψ.apply_symm_apply y)
  refine ⟨c ∘ Prod.map ψ.symm id, hf ▸ h.comp_homeomorph ψ.symm, fun x _ t ↦ ?_⟩
  simp [ψ]

end TauCeti.IsCollar

open TauCeti

/-- **A local collar from a half-space chart.** Let `e` be a chart of `M` into the half-space
`{v ∈ ℝ^(m + 1) | 0 ≤ v₀}` that reads the points of `B` in its source as those with `v₀ = 0`. Then
for every `x ∈ B` in the source of `e` and every neighbourhood `V` of `x`, there are a set
`D ⊆ B` containing `x` and open in `B`, and a collar `c` of the inclusion of `D` into `M`, with
values in `V`, whose points of positive depth lie outside `B`. -/
theorem OpenPartialHomeomorph.exists_isCollar_of_mem_nhds {M : Type*} [TopologicalSpace M]
    {m : ℕ} (e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))) {B : Set M}
    (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).val 0 = 0) {x : M} (hx : x ∈ e.source) (hxB : x ∈ B)
    {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ (D : Set M) (c : D × Ico (0 : ℝ) 1 → M), D ⊆ B ∧ x ∈ D ∧
      IsOpen (Subtype.val ⁻¹' D : Set B) ∧ IsCollar (Subtype.val : D → M) c ∧ range c ⊆ V ∧
        ∀ q, c q ∈ B → (q.2 : ℝ) = 0 := by
  have hκ := EuclideanHalfSpace.isCollar_boundaryParam m
  set b₀ := EuclideanHalfSpace.boundaryProj m (e x)
  have hb₀ : EuclideanHalfSpace.boundaryParam m b₀ = e x := by
    simp only [b₀, EuclideanHalfSpace.boundaryProj_coe]
    exact EuclideanHalfSpace.boundaryParam_boundaryProj ((hB x hx).1 hxB)
  -- The model collar near `e x`, inside the target of `e` and sent into `V` by `e.symm`.
  obtain ⟨U, -, hb₀U, c₁, hc₁, hc₁W, hc₁κ⟩ := hκ.exists_isCollar_restrict_range_subset
    (e.isOpen_inter_preimage_symm isOpen_interior)
    (show _ ∈ e.target ∩ e.symm ⁻¹' interior V by
      rw [hb₀, mem_inter_iff, mem_preimage, e.left_inv hx]
      exact ⟨e.map_source hx, mem_interior_iff_mem_nhds.2 hV⟩)
  have hc₁S (q) : c₁ q ∈ e.target ∩ e.symm ⁻¹' interior V := hc₁W (mem_range_self q)
  -- A point `e.symm (c₁ q)` lies in `B` exactly when its depth is `0`.
  have hc₁B (q) : e.symm (c₁ q) ∈ B ↔ (q.2 : ℝ) = 0 := by
    rw [hB _ (e.map_target (hc₁S q).1), e.right_inv (hc₁S q).1, ← hc₁.apply_mem_range_iff]
    obtain ⟨t, ht⟩ := hc₁κ q
    rw [ht, EuclideanHalfSpace.boundaryCollar_apply_zero]
    refine ⟨fun ht₀ ↦ ⟨q.1, ?_⟩, fun ⟨u, hu⟩ ↦ hκ.apply_mem_range_iff.1 ⟨u, hu⟩⟩
    rw [Function.comp_apply, ← hκ.apply_zero]
    exact congrArg _ (Prod.ext rfl (Subtype.ext ht₀.symm))
  -- Carry the collar into `M` by `e.symm`, and reparametrize its base by its image `D`.
  have hc₂ := hc₁.openPartialHomeomorph_comp e.symm (range_subset_iff.2 fun q ↦ (hc₁S q).1)
  obtain ⟨c, hc, hcc⟩ := hc₂.exists_isCollar_subtypeVal rfl
  have hcq (q : _ × Ico (0 : ℝ) 1) : ∃ w, c q = e.symm (c₁ (w, q.2)) := by
    obtain ⟨⟨_, w, rfl⟩, t⟩ := q
    exact ⟨w, hcc w _ t⟩
  have hcB (q) : c q ∈ B → (q.2 : ℝ) = 0 := by
    obtain ⟨w, hw⟩ := hcq q
    exact hw ▸ (hc₁B (w, q.2)).1
  refine ⟨_, c, ?_, ⟨⟨b₀, hb₀U⟩, ?_⟩, ?_, hc, range_subset_iff.2 fun q ↦ ?_, hcB⟩
  · rintro _ ⟨w, rfl⟩
    rw [← hc₂.apply_zero]
    exact (hc₁B _).2 rfl
  · simp [hb₀, e.left_inv hx]
  · -- The part of `B` in `D` is the part of `B` in the open set `range c`.
    convert hc.isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal using 1
    ext y
    refine ⟨fun hy ↦ hc.range_subset_range ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨d, hd⟩ := hc.apply_mem_range_iff.2 (hcB q (hq ▸ y.property))
    rw [mem_preimage, ← hq, ← hd]
    exact d.property
  · obtain ⟨w, hw⟩ := hcq q
    exact hw ▸ interior_subset (hc₁S _).2

/-! ### A straight collar in a chart to a half-space -/

section HalfSpace

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E} {v : E}

/-- A point `x` of the half-space `{x | 0 ≤ f x}`, moved by `s • v` with `s ≥ 0` and `f v = 1`,
stays in the half-space. -/
theorem StrongDual.nonneg_apply_add_smul (hv : f v = 1) {x : E} (hx : 0 ≤ f x) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ f (x + s • v) := by
  rw [map_add, map_smul, hv, smul_eq_mul, mul_one]
  exact add_nonneg hx hs

/-- **The straight collar of a half-space.** Let `f` be a continuous linear functional on a real
normed space `E`, `v` a vector with `f v = 1`, `U` an open set of `E` and `δ > 0`. The points of
the hyperplane `f = 0` in `U`, as a subset of the half-space `{x | 0 ≤ f x}`, have the collar
`(x, τ) ↦ x + δ τ v`. -/
theorem StrongDual.isCollar_halfSpace_add_smul (hv : f v = 1) {U : Set E} (hU : IsOpen U)
    {δ : ℝ} (hδ : 0 < δ) :
    IsCollar (Subtype.val : {x : {x : E | 0 ≤ f x} | f x = 0 ∧ (x : E) ∈ U} → {x : E | 0 ≤ f x})
      (fun q ↦ ⟨(q.1.val : E) + (δ * q.2) • v,
        nonneg_apply_add_smul hv q.1.val.property (mul_nonneg hδ.le q.2.property.1)⟩) := by
  set κ : {x : {x : E | 0 ≤ f x} | f x = 0 ∧ (x : E) ∈ U} × Ico (0 : ℝ) 1 → {x : E | 0 ≤ f x} :=
    fun q ↦ ⟨(q.1.val : E) + (δ * q.2) • v,
      nonneg_apply_add_smul hv q.1.val.property (mul_nonneg hδ.le q.2.property.1)⟩
  have hf (q) : f (κ q : E) = δ * q.2 := by
    simp only [κ, map_add, map_smul, hv, smul_eq_mul, mul_one, q.1.property.1, zero_add]
  have hκc : Continuous κ := Continuous.subtype_mk (by fun_prop) _
  -- `κ` followed by `y ↦ (y - f y • v, f y / δ)` is the inclusion into `E × ℝ`.
  have hemb : IsEmbedding κ := by
    refine IsEmbedding.of_comp hκc
      (g := fun y : {x : E | 0 ≤ f x} ↦ ((y : E) - f y • v, f y / δ)) (by fun_prop) ?_
    convert ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap
      IsEmbedding.subtypeVal) using 1
    funext q
    simp only [Function.comp_apply, hf]
    refine Prod.ext ?_ ?_
    · simp [κ]
    · simp [hδ.ne']
  have hrange : range κ = {y : {x : E | 0 ≤ f x} | (y : E) - f y • v ∈ U ∧ f y < δ} := by
    refine Set.ext fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hf]
        simpa [κ] using q.1.property.2
      · rw [hf]
        exact mul_lt_of_lt_one_right hδ q.2.property.2
    · rintro ⟨hyU, hyδ⟩
      have hy0 : f ((y : E) - f y • v) = 0 := by simp [hv]
      refine ⟨(⟨⟨_, hy0.ge⟩, hy0, hyU⟩, ⟨f y / δ, div_nonneg y.property hδ.le,
        (div_lt_one hδ).2 hyδ⟩), Subtype.ext ?_⟩
      simp [κ, mul_div_cancel₀ _ hδ.ne']
  refine ⟨⟨hemb, ?_⟩, fun x ↦ Subtype.ext (by simp [κ])⟩
  rw [hrange]
  have hfc : Continuous fun y : {x : E | 0 ≤ f x} ↦ f y := f.continuous.comp continuous_subtypeVal
  exact (hU.preimage (continuous_subtypeVal.sub (hfc.smul continuous_const))).inter
    (isOpen_lt hfc continuous_const)

/-- **A straight collar in a chart to a half-space.** Let `φ : M → {x | 0 ≤ f x}` be a chart,
`v` a vector with `f v = 1`, and `δ, ρ, R` with `δ > 0`, `ρ + δ ‖v‖ ≤ R` and the ball of radius
`R` about `c` in the target of `φ`. Let `D` be the set of points of `M` that `φ` sends to the
hyperplane `f = 0` within distance `ρ` of `c`. Then `(m, τ) ↦ φ⁻¹ (φ m + δ τ v)` is a collar of
the inclusion of `D` into `M`. -/
theorem OpenPartialHomeomorph.isCollar_symm_image_halfSpace_add_smul {M : Type*}
    [TopologicalSpace M] (φ : OpenPartialHomeomorph M {x : E | 0 ≤ f x}) (hv : f v = 1)
    {c : {x : E | 0 ≤ f x}} {ρ δ R : ℝ} (hδ : 0 < δ) (hR : ball c R ⊆ φ.target)
    (hρδ : ρ + δ * ‖v‖ ≤ R) :
    IsCollar (Subtype.val : φ.symm '' {x | f x = 0 ∧ (x : E) ∈ ball (c : E) ρ} → M)
      (fun q ↦ φ.symm ⟨(φ q.1 : E) + (δ * q.2) • v,
        StrongDual.nonneg_apply_add_smul hv (φ q.1).property
          (mul_nonneg hδ.le q.2.property.1)⟩) := by
  have hκ := StrongDual.isCollar_halfSpace_add_smul hv (isOpen_ball (x := (c : E)) (ε := ρ)) hδ
  have hT : range (fun q : {x : {x : E | 0 ≤ f x} | f x = 0 ∧ (x : E) ∈ ball (c : E) ρ} ×
      Ico (0 : ℝ) 1 ↦ (⟨(q.1.val : E) + (δ * q.2) • v,
        StrongDual.nonneg_apply_add_smul hv q.1.val.property
          (mul_nonneg hδ.le q.2.property.1)⟩ :
          {x : E | 0 ≤ f x})) ⊆ φ.target := by
    rintro _ ⟨q, rfl⟩
    refine hR ?_
    rw [mem_ball, Subtype.dist_eq]
    calc dist ((q.1.val : E) + (δ * q.2) • v) c ≤ dist (q.1.val : E) c + ‖(δ * q.2) • v‖ :=
          (dist_triangle _ (q.1.val : E) _).trans_eq (by rw [dist_self_add_left, add_comm])
      _ < ρ + δ * ‖v‖ := by
          refine add_lt_add_of_lt_of_le (mem_ball.1 q.1.property.2) ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hδ.le q.2.property.1)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hδ.le q.2.property.2.le) (norm_nonneg v)
      _ ≤ R := hρδ
  obtain ⟨c', hc', hc'κ⟩ := (hκ.openPartialHomeomorph_comp φ.symm hT).exists_isCollar_subtypeVal
    (D := φ.symm '' {x | f x = 0 ∧ (x : E) ∈ ball (c : E) ρ})
    (by rw [range_comp, Subtype.range_coe])
  convert hc' using 1
  funext ⟨⟨m, hm⟩, τ⟩
  obtain ⟨x, hx, rfl⟩ := hm
  refine Eq.trans ?_ (hc'κ ⟨x, hx⟩ ⟨x, hx, rfl⟩ τ).symm
  have hxT : x ∈ φ.target := hR (mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hx.2) (by
    nlinarith [norm_nonneg v])))
  exact congrArg φ.symm (Subtype.ext (by simp [φ.right_inv hxT]))

end HalfSpace

end
