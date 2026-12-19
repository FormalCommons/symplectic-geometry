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

## Main results

* `TauCeti.IsCollar.exists_isCollar_restrict_range_subset`: near a point `z`, a collar of `f`
  restricts to a collar of `f` on an open neighbourhood of `z` with values in a given open
  neighbourhood of `f z`.
* `OpenPartialHomeomorph.exists_isCollar_of_mem_nhds`: a half-space chart gives local collars of
  the set it reads as the boundary, inside any neighbourhood of a point.

## References

* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open Set Topology

namespace TauCeti.IsCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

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
    rw [hB _ (e.map_target (hc₁S q).1), e.right_inv (hc₁S q).1]
    obtain ⟨t, ht⟩ := hc₁κ q
    rw [ht, EuclideanHalfSpace.boundaryCollar_apply_zero]
    refine ⟨fun ht₀ ↦ ?_, fun hq ↦ ?_⟩
    · -- At depth `0` the model collar is the boundary, which `c₁` meets only at depth `0`.
      have hq : q = (q.1, ⟨0, by norm_num⟩) := hc₁.isOpenEmbedding.injective <| by
        rw [ht, hc₁.apply_zero, Function.comp_apply, ← hκ.apply_zero]
        exact congrArg _ (Prod.ext rfl (Subtype.ext ht₀))
      exact congrArg (fun q : U × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) hq
    · -- At depth `0`, `c₁` is the boundary, which the model collar meets only at depth `0`.
      have hq₀ : q = (q.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext hq)
      have h₀ : c₁ q = EuclideanHalfSpace.boundaryCollar m ((q.1 : _), ⟨0, by norm_num⟩) := by
        conv_lhs => rw [hq₀]
        rw [hc₁.apply_zero, Function.comp_apply, hκ.apply_zero]
      exact congrArg (fun q : _ × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ))
        (hκ.isOpenEmbedding.injective (ht.symm.trans h₀))
  -- Carry the collar into `M` by `e.symm`, and reparametrize its base by its image `D`.
  have hc₂ := hc₁.openPartialHomeomorph_comp e.symm (range_subset_iff.2 fun q ↦ (hc₁S q).1)
  let ψ := hc₂.isEmbedding.toHomeomorph
  have hψ : (e.symm ∘ EuclideanHalfSpace.boundaryParam m ∘ (↑)) ∘ ψ.symm =
      ((↑) : range (e.symm ∘ EuclideanHalfSpace.boundaryParam m ∘ (↑) : U → M) → M) :=
    funext fun y ↦ congrArg Subtype.val (ψ.apply_symm_apply y)
  have hc := hψ ▸ hc₂.comp_homeomorph ψ.symm
  set c := (e.symm ∘ c₁) ∘ Prod.map ψ.symm id
  have hcB (q) : c q ∈ B → (q.2 : ℝ) = 0 := (hc₁B _).1
  refine ⟨_, c, ?_, ⟨⟨b₀, hb₀U⟩, ?_⟩, ?_, hc,
    range_subset_iff.2 fun q ↦ interior_subset (hc₁S _).2, hcB⟩
  · rintro _ ⟨w, rfl⟩
    rw [← hc₂.apply_zero]
    exact (hc₁B _).2 rfl
  · simp [hb₀, e.left_inv hx]
  · -- The part of `B` in `D` is the part of `B` in the open set `range c`.
    convert hc.isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal using 1
    ext y
    refine ⟨fun hy ↦ hc.range_subset_range ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hq₀ : q = (q.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext (hcB q (hq ▸ y.property)))
    rw [mem_preimage, ← hq, hq₀, hc.apply_zero]
    exact q.1.property

end
