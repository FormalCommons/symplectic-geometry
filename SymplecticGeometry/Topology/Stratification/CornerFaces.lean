/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.SideRestrict
import SymplecticGeometry.Geometry.Manifold.LocallyFlat.TwoSided
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# Two faces meeting along a corner of codimension two

Let `(B, bB)` be a topological manifold with boundary, of dimension `d`, inside a space `X`, and
let `(F, bF)` and `(F', bF')` be manifolds with boundary of the same dimension `d` contained in
`B`: the two faces at a corner `C ⊆ bF ∩ bF'`. Suppose that near a point `y` the two faces cover
`B` and meet only in `C`, and that no point near `y` lies in `bB`, so that near `y` the
manifold `B` has no boundary.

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
applies to them, once each collar is read on its side
(`TauCeti.IsCollar.exists_isCollar_sideRestrict`).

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

variable {X : Type*} [TopologicalSpace X] {B bB F bF F' bF' C : Set X} {d : ℤ} {y : X}

/-- **Boundary points of one face lie in the other face.** Let `(B, bB)` be a manifold with
boundary of dimension `d` and `(F, bF)` a manifold with boundary of dimension `d` with `F ⊆ B`.
If near `y` no point lies in `bB`, and every point of `B` lies in `F` or in a set `F'` that is
locally closed at `y`, then near `y` every point of `bF` lies in `F'`. -/
theorem eventually_mem_of_mem_boundary (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B) (hF' : IsLocallyClosedAt F' y)
    (hbB : ∀ᶠ x in 𝓝 y, x ∉ bB) (hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F') :
    ∀ᶠ x in 𝓝 y, x ∈ bF → x ∈ F' := by
  filter_upwards [isLocallyClosedAt_iff_coborder_mem_nhds.1 hF', hcover.eventually_nhds, hbB]
    with x hxF' hx hxbB hxbF
  by_contra hxF
  -- Near `x`, the points of `B` avoid the closure of `F'`, so they lie in `F`.
  have hx' : x ∉ closure F' := by
    rw [coborder_eq_union_closure_compl] at hxF'
    exact hxF'.resolve_left hxF
  have hFx : F ∈ 𝓝[B] x := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hx, isClosed_closure.isOpen_compl.mem_nhds hx'] with z hz hzF' hzB
    exact (hz hzB).resolve_right fun h ↦ hzF' (subset_closure h)
  exact (hB.notMem_and_diff_mem_nhdsWithin hF (hFB (hF.subset hxbF)) hxbB hFx).1 hxbF

/-- **Near a corner of codimension two, the boundaries of the two faces agree and the faces are
closed.** In a Hausdorff space, let `(B, bB)` be a manifold with boundary of dimension `d`, and
`(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`C ⊆ bF ∩ bF'`. Let `y ∈ C` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'`,
`W ∩ F ∩ F' ⊆ C` and `W ∩ bB = ∅`. Then inside every neighbourhood `N` of `y` there is an open
neighbourhood `U` of `y` such that `bF ∩ U = C ∩ U = bF' ∩ U`, `U ∩ F ∩ F' ⊆ C`, and `F` and
`F'` are closed in `U`. -/
theorem exists_isOpen_boundary_inter_eq [T2Space X] (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hCF : C ⊆ bF) (hCF' : C ⊆ bF') (hy : y ∈ C) {W : Set X} (hW : W ∈ 𝓝 y)
    (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) (hWbB : W ∩ bB = ∅) {N : Set X}
    (hN : N ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ N ∧ bF ∩ U = C ∩ U ∧ bF' ∩ U = C ∩ U ∧ U ∩ F ∩ F' ⊆ C ∧
      IsClosed (U ↓∩ F) ∧ IsClosed (U ↓∩ F') := by
  have hyF : y ∈ F := hF.subset (hCF hy)
  have hyF' : y ∈ F' := hF'.subset (hCF' hy)
  have hcover : ∀ᶠ x in 𝓝 y, x ∈ B → x ∈ F ∪ F' :=
    mem_of_superset hW fun x hxW hxB ↦ hWB ⟨hxW, hxB⟩
  have hbB : ∀ᶠ x in 𝓝 y, x ∉ bB :=
    mem_of_superset hW fun x hxW hxbB ↦ hWbB.subset ⟨hxW, hxbB⟩
  have h₁ := hB.eventually_mem_of_mem_boundary hF hFB (hF'.isLocallyClosed.isLocallyClosedAt hyF')
    hbB hcover
  have h₂ := hB.eventually_mem_of_mem_boundary hF' hF'B (hF.isLocallyClosed.isLocallyClosedAt hyF)
    hbB (by simpa only [union_comm] using hcover)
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

/-- **One face at the corner.** Let `U` be open, with `U ∩ B ⊆ F ∪ F'`, `U ∩ F ∩ F' ⊆ C ⊆ F'`,
and `F'` closed in `U`. Let `c` be a collar of the inclusion of `D ⊆ C` into `F`, with values in
`U`, that meets `C` only at depth `0`, and let `R` be its range. Then the side `R \ C` is open in
`B`, `R` meets `C` exactly in `D`, and `R` is cut out of `F` by an open set of `X`. -/
private theorem isOpen_diff_of_isCollar {U D : Set X} (hUo : IsOpen U) {hDF : D ⊆ F}
    (hDC : D ⊆ C) (hCF' : C ⊆ F') {c : D × Ico (0 : ℝ) 1 → F} (hc : IsCollar (inclusion hDF) c)
    (hcU : ∀ q, (c q : X) ∈ U) (hcC : ∀ q, (c q : X) ∈ C → (q.2 : ℝ) = 0)
    (hUB : U ∩ B ⊆ F ∪ F') (hUC : U ∩ F ∩ F' ⊆ C) (hUF' : IsClosed (U ↓∩ F')) :
    IsOpen (Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ C) : Set B) ∧
      range (fun q ↦ (c q : X)) ∩ C = D ∧
      ∃ T, IsOpen T ∧ ∀ z ∈ F, z ∈ range (fun q ↦ (c q : X)) ↔ z ∈ T := by
  set R := range fun q ↦ (c q : X)
  obtain ⟨K', hK'c, hKF'⟩ := isClosed_induced_iff.1 hUF'
  have hK' (z : X) (hz : z ∈ U) : z ∈ K' ↔ z ∈ F' := Set.ext_iff.1 hKF' ⟨z, hz⟩
  obtain ⟨T, hT, hTR⟩ := isOpen_induced_iff.1 hc.isOpenEmbedding.isOpen_range
  have hR (z : X) (hz : z ∈ F) : z ∈ R ↔ z ∈ T := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨q, rfl⟩
      exact (Set.ext_iff.1 hTR (c q)).2 ⟨q, rfl⟩
    · obtain ⟨q, hq⟩ := (Set.ext_iff.1 hTR ⟨z, hz⟩).1 h
      exact ⟨q, congrArg Subtype.val hq⟩
  have hRU : R ⊆ U ∩ F := range_subset_iff.2 fun q ↦ ⟨hcU q, (c q).property⟩
  refine ⟨?_, ?_, T, hT, hR⟩
  · -- In `B`, the side is cut out by `T ∩ U` and the complement of `F'`.
    have hA : (Subtype.val ⁻¹' (R \ C) : Set B) = Subtype.val ⁻¹' (T ∩ U ∩ K'ᶜ) := by
      ext ⟨z, hzB⟩
      simp only [mem_preimage, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      refine ⟨fun ⟨hz, hzC⟩ ↦ ?_, fun ⟨⟨hzT, hzU⟩, hzK⟩ ↦ ?_⟩
      · obtain ⟨hzU, hzF⟩ := hRU hz
        exact ⟨⟨(hR z hzF).1 hz, hzU⟩, fun h ↦ hzC (hUC ⟨⟨hzU, hzF⟩, (hK' z hzU).1 h⟩)⟩
      · have hzF' : z ∉ F' := fun h ↦ hzK ((hK' z hzU).2 h)
        have hzF := (hUB ⟨hzU, hzB⟩).resolve_right hzF'
        exact ⟨(hR z hzF).2 hzT, fun h ↦ hzF' (hCF' h)⟩
    rw [hA]
    exact ((hT.inter hUo).inter hK'c.isOpen_compl).preimage continuous_subtypeVal
  · ext z
    refine ⟨fun ⟨⟨q, hq⟩, hzC⟩ ↦ ?_, fun hz ↦ ⟨⟨(⟨z, hz⟩, ⟨0, by norm_num⟩), ?_⟩, hDC hz⟩⟩
    · subst hq
      dsimp only
      rw [congrArg Subtype.val (hc.apply_eq_of_coe_eq_zero (hcC q hzC))]
      exact q.1.property
    · exact congrArg Subtype.val (hc.apply_eq_of_coe_eq_zero rfl)

/-- **Near a corner of codimension two, the corner is bicollared in the base, with its halves on
the two faces.** In a Hausdorff space, let `(B, bB)` be a manifold with boundary of dimension
`d`, and `(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`C ⊆ bF ∩ bF'`. Let `y ∈ C` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'`,
`W ∩ F ∩ F' ⊆ C` and `W ∩ bB = ∅`. Then inside every neighbourhood `N` of `y` there are a set
`D ⊆ C` containing `y` and open in `C`, and a bicollar `b : D × ℝ → B` of the inclusion of `D`
into `B` with values in `N`, such that `b (x, t)` lies in `F` exactly when `0 ≤ t`, in `F'`
exactly when `t ≤ 0`, and in `C` exactly when `t = 0`, and lies in `bF`, or in `bF'`, exactly
when it lies in `C`. -/
theorem exists_isBicollar_inclusion [T2Space X] (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hCF : C ⊆ bF) (hCF' : C ⊆ bF') (hy : y ∈ C) {W : Set X} (hW : W ∈ 𝓝 y)
    (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) (hWbB : W ∩ bB = ∅) {N : Set X}
    (hN : N ∈ 𝓝 y) :
    ∃ (D : Set X) (hDC : D ⊆ C) (b : D × ℝ → B), y ∈ D ∧ IsOpen (Subtype.val ⁻¹' D : Set C) ∧
      IsBicollar (inclusion (hDC.trans (hCF.trans (hF.subset.trans hFB)))) b ∧
      ∀ p, (b p : X) ∈ N ∧ ((b p : X) ∈ F ↔ 0 ≤ p.2) ∧ ((b p : X) ∈ F' ↔ p.2 ≤ 0) ∧
        ((b p : X) ∈ C ↔ p.2 = 0) ∧ ((b p : X) ∈ bF ↔ (b p : X) ∈ C) ∧
        ((b p : X) ∈ bF' ↔ (b p : X) ∈ C) := by
  obtain ⟨U, hUo, hyU, hUNW, hbFU, hbF'U, hUFF', hUF, hUF'⟩ :=
    hB.exists_isOpen_boundary_inter_eq hF hF' hFB hF'B hCF hCF' hy hW hWB hWC hWbB
      (inter_mem hN hW)
  -- In `U`, the points of `B` lie in `F` or `F'`, those of both lie in `C`, and the boundaries
  -- of `F` and `F'` are `C`.
  have hUB : U ∩ B ⊆ F ∪ F' := fun z hz ↦ hWB ⟨(hUNW hz.1).2, hz.2⟩
  have hFF' (z : X) (hz : z ∈ U) (h₁ : z ∈ F) (h₂ : z ∈ F') : z ∈ C := hUFF' ⟨⟨hz, h₁⟩, h₂⟩
  have hbF (z : X) (hz : z ∈ U) : z ∈ bF ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.1 hbFU z
  have hbF' (z : X) (hz : z ∈ U) : z ∈ bF' ↔ z ∈ C := by
    simpa [hz] using Set.ext_iff.1 hbF'U z
  have hCF₀ : C ⊆ F := hCF.trans hF.subset
  have hCF'₀ : C ⊆ F' := hCF'.trans hF'.subset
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
  have hDF : O ∩ C ⊆ F := fun z hz ↦ hCF₀ hz.2
  have hDF' : O ∩ C ⊆ F' := fun z hz ↦ hCF'₀ hz.2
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
  -- The ranges `R₁` and `R₂` of the two collars meet `C` in `D`, and the sides are open in `B`.
  set R₁ := range fun q ↦ (a₁ q : X)
  set R₂ := range fun q ↦ (a₂ q : X)
  obtain ⟨hA₁o, hR₁C, T₁, hT₁, hR₁⟩ :=
    isOpen_diff_of_isCollar hUo hDC hCF'₀ ha₁ (fun _ ↦ hc₁U _) ha₁C hUB hUFF' hUF'
  obtain ⟨hA₂o, hR₂C, T₂, hT₂, hR₂⟩ := isOpen_diff_of_isCollar hUo hDC hCF₀ ha₂
    (fun _ ↦ hc₂U _) ha₂C (fun z hz ↦ Or.symm (hUB hz))
    (fun z hz ↦ hUFF' ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩) hUF
  have hR₁U : R₁ ⊆ U ∩ F := range_subset_iff.2 fun q ↦ ⟨hc₁U _, (a₁ q).property⟩
  have hR₂U : R₂ ⊆ U ∩ F' := range_subset_iff.2 fun q ↦ ⟨hc₂U _, (a₂ q).property⟩
  -- Read the sides as the ranges outside `D`, as the gluing takes them.
  rw [← sdiff_self_inter, hR₁C] at hA₁o
  rw [← sdiff_self_inter, hR₂C] at hA₂o
  set A₁ : Set B := Subtype.val ⁻¹' (R₁ \ (O ∩ C))
  set A₂ : Set B := Subtype.val ⁻¹' (R₂ \ (O ∩ C))
  set f := inclusion (hDC.trans (hCF.trans (hF.subset.trans hFB)))
  have hrange (z : B) : z ∈ range f ↔ (z : X) ∈ O ∩ C :=
    ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩
  have hA₁₂ : Disjoint A₁ A₂ := disjoint_left.2 fun z h₁ h₂ ↦
    h₁.2 (hR₁C.subset ⟨h₁.1, hFF' z (hR₁U h₁.1).1 (hR₁U h₁.1).2 (hR₂U h₂.1).2⟩)
  have hfA₂ : Disjoint (range f) A₂ := disjoint_left.2 fun z hz h₂ ↦ h₂.2 ((hrange z).1 hz)
  -- The two sides and `D` make up an open set of `B`.
  have hunion : A₁ ∪ A₂ ∪ range f = A₁ ∪ A₂ ∪ Subtype.val ⁻¹' (T₁ ∩ T₂ ∩ U) := by
    ext z
    simp only [mem_union, hrange, mem_preimage, mem_inter_iff]
    constructor
    · rintro (h | hz)
      · exact Or.inl h
      · exact Or.inr ⟨⟨(hR₁ z (hDF hz)).1 (hR₁C.symm.subset hz).1,
          (hR₂ z (hDF' hz)).1 (hR₂C.symm.subset hz).1⟩, hz.1.2⟩
    · rintro (h | ⟨⟨hz₁, hz₂⟩, hzU⟩)
      · exact Or.inl h
      · by_cases hzD : (z : X) ∈ O ∩ C
        · exact Or.inr hzD
        · rcases hUB ⟨hzU, z.property⟩ with hzF | hzF'
          · exact Or.inl (Or.inl ⟨(hR₁ z hzF).2 hz₁, hzD⟩)
          · exact Or.inl (Or.inr ⟨(hR₂ z hzF').2 hz₂, hzD⟩)
  have hWo : IsOpen (A₁ ∪ A₂ ∪ range f) := hunion ▸ (hA₁o.union hA₂o).union
    (((hT₁.inter hT₂).inter hUo).preimage continuous_subtypeVal)
  -- Glue the two collars along `D`.
  obtain ⟨cA₁, hcA₁, -⟩ := ha₁.exists_isCollar_sideRestrict hFB
  obtain ⟨cA₂, hcA₂, -⟩ := ha₂.exists_isCollar_sideRestrict hF'B
  obtain ⟨b, hb, hbA₁, hbA₂⟩ := exists_isBicollar_of_isCollar hA₁o hA₂o hA₁₂ hfA₂ hWo hcA₁ hcA₂
  have hb0 (x : ↥(O ∩ C)) : (b (x, 0) : X) = x := congrArg Subtype.val (hb.apply_zero x)
  refine ⟨O ∩ C, hDC, b, ⟨⟨⟨hyG₁, hyG₂⟩, hyU⟩, hy⟩, ?_, hb, fun ⟨x, t⟩ ↦ ?_⟩
  · have hDO : (Subtype.val ⁻¹' (O ∩ C) : Set C) = Subtype.val ⁻¹' O := by
      ext z
      simp
    rw [hDO]
    exact hOo.preimage continuous_subtypeVal
  have hpos (ht : 0 < t) : (b (x, t) : X) ∈ R₁ \ C := by
    have h : (b (x, t) : X) ∈ R₁ \ (O ∩ C) := hbA₁ (mk_mem_prod (mem_univ x) ht)
    exact ⟨h.1, fun hC ↦ h.2 (hR₁C.subset ⟨h.1, hC⟩)⟩
  have hneg (ht : t < 0) : (b (x, t) : X) ∈ R₂ \ C := by
    have h : (b (x, t) : X) ∈ R₂ \ (O ∩ C) := hbA₂ (mk_mem_prod (mem_univ x) ht)
    exact ⟨h.1, fun hC ↦ h.2 (hR₂C.subset ⟨h.1, hC⟩)⟩
  have hU : (b (x, t) : X) ∈ U := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hR₂U (hneg ht).1).1
    · rw [hb0]
      exact x.property.1.2
    · exact (hR₁U (hpos ht).1).1
  obtain ⟨h₁, h₂, h₃⟩ : ((b (x, t) : X) ∈ F ↔ 0 ≤ t) ∧ ((b (x, t) : X) ∈ F' ↔ t ≤ 0) ∧
      ((b (x, t) : X) ∈ C ↔ t = 0) := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨hR, hC⟩ := hneg ht
      have hF' := (hR₂U hR).2
      have hF : (b (x, t) : X) ∉ F := fun h ↦ hC (hFF' _ hU h hF')
      simp [hF, hF', hC, ht.le, ht.ne, ht.not_ge]
    · rw [hb0]
      simp [x.property.2, hDF x.property, hDF' x.property]
    · obtain ⟨hR, hC⟩ := hpos ht
      have hF := (hR₁U hR).2
      have hF' : (b (x, t) : X) ∉ F' := fun h ↦ hC (hFF' _ hU hF h)
      simp [hF, hF', hC, ht.le, ht.ne', ht.not_ge]
  exact ⟨(hUNW hU).1, h₁, h₂, h₃, hbF _ hU, hbF' _ hU⟩

end IsManifoldBoundaryPair

end TauCeti

end
