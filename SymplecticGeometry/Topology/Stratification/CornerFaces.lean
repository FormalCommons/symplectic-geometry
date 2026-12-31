/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import SymplecticGeometry.Geometry.Manifold.LocallyFlat.TwoSided
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# Two faces meeting along a corner of codimension two

Let `B` be a topological manifold of dimension `d` without boundary inside a space `X`, and let
`(F, bF)` and `(F', bF')` be manifolds with boundary of the same dimension `d` contained in `B`:
the two faces at a corner `C ⊆ bF ∩ bF'`. Suppose that near a point `y` the two faces cover `B`
and meet only in `C`.

If `F'` is locally closed at `y`, then near `y` every boundary point of `F` lies in `F'`
(`TauCeti.IsManifoldBoundaryPair.eventually_mem_of_mem_boundary`). Indeed, a boundary point `x`
of `F` near `y` outside `F'` lies outside the closure of `F'`, so a whole neighbourhood of `x` in
`B` lies in `F`; then invariance of domain
(`TauCeti.IsManifoldBoundaryPair.notMem_and_diff_mem_nhdsWithin`, applied to `B` and `F`) says
that `x` is not a boundary point of `F`.

In a Hausdorff space both faces are locally closed
(`TauCeti.IsManifoldBoundaryPair.isLocallyClosed`). So when `y ∈ C`, the point `y` has open
neighbourhoods `U`, inside any given neighbourhood, on which `bF`, `C` and `bF'` agree, on which
`F ∩ F'` lies in `C`, and in which `F` and `F'` are closed
(`TauCeti.IsManifoldBoundaryPair.exists_isOpen_boundary_inter_eq`). These properties pass to every
subset of `U`, in particular to the neighbourhood `U ∩ B` of `y` in `B`. Nothing depends on the
dimension: for `d = 0` the boundaries `bF`, `bF'`, and so `C`, are empty.

Near `y` the corner is then bicollared in `B`, with one half of the bicollar in each face
(`TauCeti.IsManifoldBoundaryPair.exists_isBicollar_inclusion`): a part `D` of `C` around `y`,
open in `C`, has a bicollar `b : D × ℝ → B` inside any given neighbourhood of `y`, whose points of
nonnegative depth are those in `F` and whose points of nonpositive depth are those in `F'`. Take
collars of `bF` in `F` and of `bF'` in `F'` inside `U`
(`TauCeti.IsManifoldBoundaryPair.exists_isOpen_forall_isCollar_inclusion`) on a common base `D`.
Their points of positive depth form two disjoint sets that are open in `B`, since `F` and `F'` are
closed in `U` and cover `U ∩ B`, and together with `D` they form an open set of `B`. So Tau
Ceti's gluing of two one-sided collars into a bicollar, `TauCeti.exists_isBicollar_of_isCollar`
(copied from `TauCeti/Geometry/Manifold/LocallyFlat/TwoSided.lean`, where it is `private`),
applies to them.

## References

* [A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain)][Hatcher2002]
* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open Set Topology Filter
open scoped Set.Notation

namespace TauCeti

namespace IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X] {B F bF F' bF' C : Set X} {d : ℤ} {y : X}

/-- **Boundary points of one face lie in the other face.** Let `B` be a manifold of dimension `d`
without boundary and `(F, bF)` a manifold with boundary of dimension `d` with `F ⊆ B`. If near `y`
every point of `B` lies in `F` or in a set `F'` that is locally closed at `y`, then near `y` every
point of `bF` lies in `F'`. -/
theorem eventually_mem_of_mem_boundary (hB : IsManifoldBoundaryPair B ∅ d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B) (hF' : IsLocallyClosedAt F' y)
    (hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F') :
    ∀ᶠ x in 𝓝 y, x ∈ bF → x ∈ F' := by
  filter_upwards [isLocallyClosedAt_iff_coborder_mem_nhds.1 hF', hcover.eventually_nhds]
    with x hxF' hx hxbF
  by_contra hxF
  -- Near `x`, the points of `B` avoid the closure of `F'`, so they lie in `F`.
  have hx' : x ∉ closure F' := by
    rw [coborder_eq_union_closure_compl] at hxF'
    exact hxF'.resolve_left hxF
  have hFx : F ∈ 𝓝[B] x := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hx, isClosed_closure.isOpen_compl.mem_nhds hx'] with z hz hzF' hzB
    exact (hz hzB).resolve_right fun h ↦ hzF' (subset_closure h)
  exact (hB.notMem_and_diff_mem_nhdsWithin hF (hFB (hF.subset hxbF)) (notMem_empty x) hFx).1 hxbF

/-- **Near a corner of codimension two, the boundaries of the two faces agree and the faces are
closed.** In a Hausdorff space, let `B` be a manifold of dimension `d` without boundary, and
`(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`C ⊆ bF ∩ bF'`. Let `y ∈ C` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'` and
`W ∩ F ∩ F' ⊆ C`. Then inside every neighbourhood `N` of `y` there is an open neighbourhood `U` of
`y` such that `bF ∩ U = C ∩ U = bF' ∩ U`, `U ∩ F ∩ F' ⊆ C`, and `F` and `F'` are closed in `U`. -/
theorem exists_isOpen_boundary_inter_eq [T2Space X] (hB : IsManifoldBoundaryPair B ∅ d)
    (hF : IsManifoldBoundaryPair F bF d) (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hCF : C ⊆ bF) (hCF' : C ⊆ bF') (hy : y ∈ C) {W : Set X} (hW : W ∈ 𝓝 y)
    (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ N ∧ bF ∩ U = C ∩ U ∧ bF' ∩ U = C ∩ U ∧ U ∩ F ∩ F' ⊆ C ∧
      IsClosed (U ↓∩ F) ∧ IsClosed (U ↓∩ F') := by
  have hyF : y ∈ F := hF.subset (hCF hy)
  have hyF' : y ∈ F' := hF'.subset (hCF' hy)
  have hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F' :=
    mem_of_superset hW fun x hxW hxB ↦ hWB ⟨hxW, hxB⟩
  have h₁ := hB.eventually_mem_of_mem_boundary hF hFB (hF'.isLocallyClosed.isLocallyClosedAt hyF')
    hcover
  have h₂ := hB.eventually_mem_of_mem_boundary hF' hF'B (hF.isLocallyClosed.isLocallyClosedAt hyF)
    (by simpa only [union_comm] using hcover)
  obtain ⟨V₁, hV₁, hV₁F'⟩ := h₁.exists_mem
  obtain ⟨V₂, hV₂, hV₂F⟩ := h₂.exists_mem
  have hcobF : coborder F ∈ 𝓝 y :=
    hF.isLocallyClosed.isOpen_coborder.mem_nhds (subset_coborder hyF)
  have hcobF' : coborder F' ∈ 𝓝 y :=
    hF'.isLocallyClosed.isOpen_coborder.mem_nhds (subset_coborder hyF')
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.1 <|
    inter_mem (inter_mem (inter_mem hV₁ hV₂) (inter_mem hW hN)) (inter_mem hcobF hcobF')
  simp only [subset_inter_iff] at hUsub
  obtain ⟨⟨⟨hUV₁, hUV₂⟩, hUW, hUN⟩, hUcobF, hUcobF'⟩ := hUsub
  refine ⟨U, hUo, hyU, hUN, ?_, ?_, fun x hx ↦ hWC ⟨⟨hUW hx.1.1, hx.1.2⟩, hx.2⟩,
    isClosed_preimage_val_coborder.preimage (continuous_inclusion hUcobF),
    isClosed_preimage_val_coborder.preimage (continuous_inclusion hUcobF')⟩
  · ext x
    refine ⟨fun ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hx, hxU⟩ ↦ ⟨hCF hx, hxU⟩⟩
    exact hWC ⟨⟨hUW hxU, hF.subset hx⟩, hV₁F' x (hUV₁ hxU) hx⟩
  · ext x
    refine ⟨fun ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hx, hxU⟩ ↦ ⟨hCF' hx, hxU⟩⟩
    exact hWC ⟨⟨hUW hxU, hV₂F x (hUV₂ hxU) hx⟩, hF'.subset hx⟩

/-- A collar of the inclusion of `D` into `F` is the inclusion at depth `0`. -/
private theorem coe_apply_of_coe_eq_zero {D : Set X} (hDF : D ⊆ F)
    {c : D × Ico (0 : ℝ) 1 → F} (hc : IsCollar (inclusion hDF) c) {q : D × Ico (0 : ℝ) 1}
    (hq : (q.2 : ℝ) = 0) : (c q : X) = q.1 := by
  rw [hc.apply_eq_of_coe_eq_zero hq, coe_inclusion]

/-- A collar `c` of the inclusion of `D ⊆ C` into `F ⊆ B` that meets `C` only at depth `0` is a
collar of the inclusion of `D` into `B`, read in the union of `D` with the side `A`, the points
of the range of `c` outside `C`. -/
private theorem exists_isCollar_sideRestrict {D : Set X} (hDF : D ⊆ F) (hFB : F ⊆ B)
    {c : D × Ico (0 : ℝ) 1 → F} (hc : IsCollar (inclusion hDF) c)
    (hcC : ∀ q, (c q : X) ∈ C → (q.2 : ℝ) = 0) :
    ∃ cA, IsCollar (sideRestrict (inclusion (hDF.trans hFB))
      (Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ C))) cA := by
  have hmem (q : D × Ico (0 : ℝ) 1) : (⟨c q, hFB (c q).property⟩ : B) ∈
      Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ C) ∪ range (inclusion (hDF.trans hFB)) := by
    by_cases hq : (c q : X) ∈ C
    · exact Or.inr ⟨q.1, Subtype.ext (coe_apply_of_coe_eq_zero hDF hc (hcC q hq)).symm⟩
    · exact Or.inl ⟨⟨q, rfl⟩, hq⟩
  let cA : D × Ico (0 : ℝ) 1 → ↥(Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ C) ∪
      range (inclusion (hDF.trans hFB))) := fun q ↦ ⟨⟨c q, hFB (c q).property⟩, hmem q⟩
  have hval : (Subtype.val ∘ Subtype.val) ∘ cA = Subtype.val ∘ c := rfl
  refine ⟨cA, ⟨⟨(IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1
    (by rw [hval]; exact IsEmbedding.subtypeVal.comp hc.isOpenEmbedding.isEmbedding), ?_⟩, fun x ↦
      Subtype.ext (Subtype.ext (coe_apply_of_coe_eq_zero hDF hc rfl))⟩⟩
  -- The collar `cA` is onto.
  convert isOpen_univ
  refine eq_univ_of_forall fun ⟨⟨z, hzB⟩, hz⟩ ↦ ?_
  rcases hz with ⟨⟨q, hq⟩, -⟩ | ⟨x, hx⟩
  · exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  · refine ⟨(x, ⟨0, by norm_num⟩), Subtype.ext (Subtype.ext ?_)⟩
    exact (coe_apply_of_coe_eq_zero hDF hc rfl).trans (congrArg Subtype.val hx)

/-- **Near a corner of codimension two, the corner is bicollared in the base, with its halves on
the two faces.** In a Hausdorff space, let `B` be a manifold of dimension `d` without boundary,
and `(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`C ⊆ bF ∩ bF'`. Let `y ∈ C` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'` and
`W ∩ F ∩ F' ⊆ C`. Then inside every neighbourhood `N` of `y` there are a set `D ⊆ C` containing
`y` and open in `C`, and a bicollar `b : D × ℝ → B` of the inclusion of `D` into `B` with values
in `N`, such that `b (x, t)` lies in `F` exactly when `0 ≤ t`, in `F'` exactly when `t ≤ 0`, and
in `C` exactly when `t = 0`, and lies in `bF`, or in `bF'`, exactly when it lies in `C`. -/
theorem exists_isBicollar_inclusion [T2Space X] (hB : IsManifoldBoundaryPair B ∅ d)
    (hF : IsManifoldBoundaryPair F bF d) (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hCF : C ⊆ bF) (hCF' : C ⊆ bF') (hy : y ∈ C) {W : Set X} (hW : W ∈ 𝓝 y)
    (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ (D : Set X) (hDC : D ⊆ C) (b : D × ℝ → B), y ∈ D ∧ IsOpen (Subtype.val ⁻¹' D : Set C) ∧
      IsBicollar (inclusion (hDC.trans (hCF.trans (hF.subset.trans hFB)))) b ∧
      ∀ p, (b p : X) ∈ N ∧ ((b p : X) ∈ F ↔ 0 ≤ p.2) ∧ ((b p : X) ∈ F' ↔ p.2 ≤ 0) ∧
        ((b p : X) ∈ C ↔ p.2 = 0) ∧ ((b p : X) ∈ bF ↔ (b p : X) ∈ C) ∧
        ((b p : X) ∈ bF' ↔ (b p : X) ∈ C) := by
  obtain ⟨U, hUo, hyU, hUNW, hbFU, hbF'U, hUFF', hUF, hUF'⟩ :=
    hB.exists_isOpen_boundary_inter_eq hF hF' hFB hF'B hCF hCF' hy hW hWB hWC (inter_mem hN hW)
  -- In `U`, the points of `B` lie in `F` or `F'`, those of both lie in `C`, the boundaries of
  -- `F` and `F'` are `C`, and closed sets `K`, `K'` of `X` cut out `F` and `F'`.
  have hcov (z : X) (hz : z ∈ U) (hzB : z ∈ B) : z ∈ F ∨ z ∈ F' := hWB ⟨(hUNW hz).2, hzB⟩
  have hFF' (z : X) (hz : z ∈ U) (h₁ : z ∈ F) (h₂ : z ∈ F') : z ∈ C := hUFF' ⟨⟨hz, h₁⟩, h₂⟩
  have hbF (z : X) (hz : z ∈ U) : z ∈ bF ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.1 hbFU z
  have hbF' (z : X) (hz : z ∈ U) : z ∈ bF' ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.1 hbF'U z
  have hCF₀ (z : X) (hz : z ∈ C) : z ∈ F := hF.subset (hCF hz)
  have hCF'₀ (z : X) (hz : z ∈ C) : z ∈ F' := hF'.subset (hCF' hz)
  obtain ⟨K, hKc, hKF⟩ := isClosed_induced_iff.1 hUF
  obtain ⟨K', hK'c, hKF'⟩ := isClosed_induced_iff.1 hUF'
  have hK (z : X) (hz : z ∈ U) : z ∈ K ↔ z ∈ F := Set.ext_iff.1 hKF ⟨z, hz⟩
  have hK' (z : X) (hz : z ∈ U) : z ∈ K' ↔ z ∈ F' := Set.ext_iff.1 hKF' ⟨z, hz⟩
  -- Collars of `bF` in `F` and of `bF'` in `F'` with values in `U`, on a common base `D`.
  obtain ⟨G₁, hG₁o, hyG₁, hG₁⟩ :=
    hF.exists_isOpen_forall_isCollar_inclusion (hCF hy) (hUo.mem_nhds hyU)
  obtain ⟨G₂, hG₂o, hyG₂, hG₂⟩ :=
    hF'.exists_isOpen_forall_isCollar_inclusion (hCF' hy) (hUo.mem_nhds hyU)
  set O := G₁ ∩ G₂ ∩ U
  have hOo : IsOpen O := (hG₁o.inter hG₂o).inter hUo
  obtain ⟨c₁, hc₁, hc₁U, hc₁b⟩ := hG₁ O hOo fun z hz ↦ hz.1.1
  obtain ⟨c₂, hc₂, hc₂U, hc₂b⟩ := hG₂ O hOo fun z hz ↦ hz.1.2
  have hDC : O ∩ C ⊆ C := inter_subset_right
  have hDF : O ∩ C ⊆ F := fun z hz ↦ hCF₀ z hz.2
  have hDF' : O ∩ C ⊆ F' := fun z hz ↦ hCF'₀ z hz.2
  let e₁ : ↥(O ∩ C) ≃ₜ ↥(O ∩ bF) :=
    Homeomorph.setCongr (by ext z; exact and_congr_right fun hz ↦ (hbF z hz.2).symm)
  let e₂ : ↥(O ∩ C) ≃ₜ ↥(O ∩ bF') :=
    Homeomorph.setCongr (by ext z; exact and_congr_right fun hz ↦ (hbF' z hz.2).symm)
  have ha₁ : IsCollar (inclusion hDF) (c₁ ∘ Prod.map e₁ id) := hc₁.comp_homeomorph e₁
  have ha₂ : IsCollar (inclusion hDF') (c₂ ∘ Prod.map e₂ id) := hc₂.comp_homeomorph e₂
  set a₁ := c₁ ∘ Prod.map e₁ id
  set a₂ := c₂ ∘ Prod.map e₂ id
  have ha₁C (q) (hq : (a₁ q : X) ∈ C) : (q.2 : ℝ) = 0 := hc₁b _ (hCF hq)
  have ha₂C (q) (hq : (a₂ q : X) ∈ C) : (q.2 : ℝ) = 0 := hc₂b _ (hCF' hq)
  -- The ranges `R₁` and `R₂` of the two collars, cut out of `F` and `F'` by open sets.
  set R₁ := range fun q ↦ (a₁ q : X)
  set R₂ := range fun q ↦ (a₂ q : X)
  obtain ⟨T₁, hT₁, hT₁R⟩ := isOpen_induced_iff.1 ha₁.isOpenEmbedding.isOpen_range
  obtain ⟨T₂, hT₂, hT₂R⟩ := isOpen_induced_iff.1 ha₂.isOpenEmbedding.isOpen_range
  have hR₁ (z : X) (hz : z ∈ F) : z ∈ R₁ ↔ z ∈ T₁ := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨q, rfl⟩
      exact (Set.ext_iff.1 hT₁R (a₁ q)).2 ⟨q, rfl⟩
    · obtain ⟨q, hq⟩ := (Set.ext_iff.1 hT₁R ⟨z, hz⟩).1 h
      exact ⟨q, congrArg Subtype.val hq⟩
  have hR₂ (z : X) (hz : z ∈ F') : z ∈ R₂ ↔ z ∈ T₂ := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨q, rfl⟩
      exact (Set.ext_iff.1 hT₂R (a₂ q)).2 ⟨q, rfl⟩
    · obtain ⟨q, hq⟩ := (Set.ext_iff.1 hT₂R ⟨z, hz⟩).1 h
      exact ⟨q, congrArg Subtype.val hq⟩
  have hR₁U (z : X) (hz : z ∈ R₁) : z ∈ U ∧ z ∈ F := by
    obtain ⟨q, rfl⟩ := hz
    exact ⟨hc₁U _, (a₁ q).property⟩
  have hR₂U (z : X) (hz : z ∈ R₂) : z ∈ U ∧ z ∈ F' := by
    obtain ⟨q, rfl⟩ := hz
    exact ⟨hc₂U _, (a₂ q).property⟩
  have hDR₁ (z : X) (hz : z ∈ O ∩ C) : z ∈ R₁ :=
    ⟨(⟨z, hz⟩, ⟨0, by norm_num⟩), coe_apply_of_coe_eq_zero hDF ha₁ rfl⟩
  have hDR₂ (z : X) (hz : z ∈ O ∩ C) : z ∈ R₂ :=
    ⟨(⟨z, hz⟩, ⟨0, by norm_num⟩), coe_apply_of_coe_eq_zero hDF' ha₂ rfl⟩
  have hR₁C (z : X) (hz : z ∈ R₁) (hzC : z ∈ C) : z ∈ O ∩ C := by
    obtain ⟨q, rfl⟩ := hz
    dsimp only
    rw [coe_apply_of_coe_eq_zero hDF ha₁ (ha₁C q hzC)]
    exact q.1.property
  have hR₂C (z : X) (hz : z ∈ R₂) (hzC : z ∈ C) : z ∈ O ∩ C := by
    obtain ⟨q, rfl⟩ := hz
    dsimp only
    rw [coe_apply_of_coe_eq_zero hDF' ha₂ (ha₂C q hzC)]
    exact q.1.property
  -- The two sides, open in `B`.
  set A₁ : Set B := Subtype.val ⁻¹' (R₁ \ C)
  set A₂ : Set B := Subtype.val ⁻¹' (R₂ \ C)
  have hA₁ : A₁ = Subtype.val ⁻¹' (T₁ ∩ U ∩ K'ᶜ) := by
    ext ⟨z, hzB⟩
    simp only [A₁, mem_preimage, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hz, hzC⟩ ↦ ?_, fun ⟨⟨hzT, hzU⟩, hzK⟩ ↦ ?_⟩
    · obtain ⟨hzU, hzF⟩ := hR₁U z hz
      exact ⟨⟨(hR₁ z hzF).1 hz, hzU⟩, fun h ↦ hzC (hFF' z hzU hzF ((hK' z hzU).1 h))⟩
    · have hzF' : z ∉ F' := fun h ↦ hzK ((hK' z hzU).2 h)
      have hzF := (hcov z hzU hzB).resolve_right hzF'
      exact ⟨(hR₁ z hzF).2 hzT, fun h ↦ hzF' (hCF'₀ z h)⟩
  have hA₂ : A₂ = Subtype.val ⁻¹' (T₂ ∩ U ∩ Kᶜ) := by
    ext ⟨z, hzB⟩
    simp only [A₂, mem_preimage, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hz, hzC⟩ ↦ ?_, fun ⟨⟨hzT, hzU⟩, hzK⟩ ↦ ?_⟩
    · obtain ⟨hzU, hzF'⟩ := hR₂U z hz
      exact ⟨⟨(hR₂ z hzF').1 hz, hzU⟩, fun h ↦ hzC (hFF' z hzU ((hK z hzU).1 h) hzF')⟩
    · have hzF : z ∉ F := fun h ↦ hzK ((hK z hzU).2 h)
      have hzF' := (hcov z hzU hzB).resolve_left hzF
      exact ⟨(hR₂ z hzF').2 hzT, fun h ↦ hzF (hCF₀ z h)⟩
  have hA₁o : IsOpen A₁ := hA₁ ▸ ((hT₁.inter hUo).inter hK'c.isOpen_compl).preimage
    continuous_subtypeVal
  have hA₂o : IsOpen A₂ := hA₂ ▸ ((hT₂.inter hUo).inter hKc.isOpen_compl).preimage
    continuous_subtypeVal
  set f := inclusion (hDC.trans (hCF.trans (hF.subset.trans hFB)))
  have hrange (z : B) : z ∈ range f ↔ (z : X) ∈ O ∩ C :=
    ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩
  have hA₁₂ : Disjoint A₁ A₂ := disjoint_left.2 fun z h₁ h₂ ↦
    h₁.2 (hFF' z (hR₁U z h₁.1).1 (hR₁U z h₁.1).2 (hR₂U z h₂.1).2)
  have hfA₂ : Disjoint (range f) A₂ := disjoint_left.2 fun z hz h₂ ↦ h₂.2 ((hrange z).1 hz).2
  -- The two sides and `D` make up an open set of `B`.
  have hunion : A₁ ∪ A₂ ∪ range f = A₁ ∪ A₂ ∪ Subtype.val ⁻¹' (T₁ ∩ T₂ ∩ U) := by
    ext z
    simp only [mem_union, hrange, mem_preimage, mem_inter_iff]
    constructor
    · rintro (h | hz)
      · exact Or.inl h
      · exact Or.inr ⟨⟨(hR₁ z (hDF hz)).1 (hDR₁ z hz), (hR₂ z (hDF' hz)).1 (hDR₂ z hz)⟩, hz.1.2⟩
    · rintro (h | ⟨⟨hz₁, hz₂⟩, hzU⟩)
      · exact Or.inl h
      · by_cases hzC : (z : X) ∈ C
        · exact Or.inr <| (hcov z hzU z.property).elim
            (fun hzF ↦ hR₁C z ((hR₁ z hzF).2 hz₁) hzC) fun hzF' ↦ hR₂C z ((hR₂ z hzF').2 hz₂) hzC
        · rcases hcov z hzU z.property with hzF | hzF'
          · exact Or.inl (Or.inl ⟨(hR₁ z hzF).2 hz₁, hzC⟩)
          · exact Or.inl (Or.inr ⟨(hR₂ z hzF').2 hz₂, hzC⟩)
  have hWo : IsOpen (A₁ ∪ A₂ ∪ range f) := hunion ▸ (hA₁o.union hA₂o).union
    (((hT₁.inter hT₂).inter hUo).preimage continuous_subtypeVal)
  -- Glue the two collars along `D`.
  obtain ⟨cA₁, hcA₁⟩ := exists_isCollar_sideRestrict hDF hFB ha₁ ha₁C
  obtain ⟨cA₂, hcA₂⟩ := exists_isCollar_sideRestrict hDF' hF'B ha₂ ha₂C
  obtain ⟨b, hb, hbA₁, hbA₂⟩ := exists_isBicollar_of_isCollar hA₁o hA₂o hA₁₂ hfA₂ hWo hcA₁ hcA₂
  have hb0 (x : ↥(O ∩ C)) : (b (x, 0) : X) = x := congrArg Subtype.val (hb.apply_zero x)
  refine ⟨O ∩ C, hDC, b, ⟨⟨⟨hyG₁, hyG₂⟩, hyU⟩, hy⟩, ?_, hb, fun ⟨x, t⟩ ↦ ?_⟩
  · have hDO : (Subtype.val ⁻¹' (O ∩ C) : Set C) = Subtype.val ⁻¹' O := by
      ext z
      simp
    rw [hDO]
    exact hOo.preimage continuous_subtypeVal
  have hpos (ht : 0 < t) : (b (x, t) : X) ∈ R₁ \ C := hbA₁ (mk_mem_prod (mem_univ x) ht)
  have hneg (ht : t < 0) : (b (x, t) : X) ∈ R₂ \ C := hbA₂ (mk_mem_prod (mem_univ x) ht)
  have hU : (b (x, t) : X) ∈ U := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hR₂U _ (hneg ht).1).1
    · rw [hb0]
      exact x.property.1.2
    · exact (hR₁U _ (hpos ht).1).1
  obtain ⟨h₁, h₂, h₃⟩ : ((b (x, t) : X) ∈ F ↔ 0 ≤ t) ∧ ((b (x, t) : X) ∈ F' ↔ t ≤ 0) ∧
      ((b (x, t) : X) ∈ C ↔ t = 0) := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨hR, hC⟩ := hneg ht
      have hF' := (hR₂U _ hR).2
      have hF : (b (x, t) : X) ∉ F := fun h ↦ hC (hFF' _ hU h hF')
      simp [hF, hF', hC, ht.le, ht.ne, ht.not_ge]
    · rw [hb0]
      simp [x.property.2, hDF x.property, hDF' x.property]
    · obtain ⟨hR, hC⟩ := hpos ht
      have hF := (hR₁U _ hR).2
      have hF' : (b (x, t) : X) ∉ F' := fun h ↦ hC (hFF' _ hU hF h)
      simp [hF, hF', hC, ht.le, ht.ne', ht.not_ge]
  exact ⟨(hUNW hU).1, h₁, h₂, h₃, hbF _ hU, hbF' _ hU⟩

end IsManifoldBoundaryPair

end TauCeti

end
