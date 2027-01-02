/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Stratification.CellLike
public import Mathlib.Topology.LocallyClosed
import Mathlib.Geometry.Manifold.Instances.Real
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart
import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Topology.Stratification.Dimension
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The boundary of a topological manifold with boundary

For a topological manifold with boundary `(Y, B)` of dimension `n` inside a space `X`
(`TauCeti.IsManifoldBoundaryPair`), the boundary `B` is itself a topological manifold of
dimension `n - 1` with empty boundary
(`TauCeti.IsManifoldBoundaryPair.boundary`). Near a point of `B`, a
boundary chart of `Y` reads `B` as the hyperplane `x₀ = 0` of the half-space; deleting the
coordinate `x₀` (`EuclideanHalfSpace.boundaryProj`) turns its restriction to `B` into a chart of
`B` with values in `ℝ^(n - 1)`. The restriction is `OpenPartialHomeomorph.subtypeCoord`.

A manifold with boundary is a `T₁` space (`TauCeti.IsManifoldBoundaryPair.t1Space`), since every
point has a chart into a `T₁` space; it need not be Hausdorff. When `Y` is Hausdorff, so is `B`
(`TauCeti.IsManifoldBoundaryPair.t2Space_boundary`). A manifold with boundary is locally compact,
since its charts take values in locally compact spaces
(`TauCeti.IsManifoldBoundaryPair.locallyCompactSpace`): the source of a chart is open and
homeomorphic to an open subset of a locally compact model, so Mathlib's `IsOpen.locallyCompactSpace`
and `Homeomorph.locallyCompactSpace_iff` make it locally compact, and Tau Ceti's
`TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds` passes from the sources to `Y`. So in a
Hausdorff space `X` it is locally closed (`TauCeti.IsManifoldBoundaryPair.isLocallyClosed`,
through Tau Ceti's `TauCeti.isLocallyClosed_of_locallyCompactSpace`).

Read in the subspace `Y`, a manifold with boundary `(Y, B)` fills the whole space, with boundary
the preimage of `B` (`TauCeti.IsManifoldBoundaryPair.univ_preimage_subtypeVal`).

If `(Y₁, B₁)` and `(Y₂, B₂)` are manifolds with boundary of the same dimension and `Y₁ ⊆ Y₂`, then
the manifold interior `Y₁ \ B₁` is open in `Y₂`
(`TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff`). This is invariance of domain, in the
pointwise form `TauCeti.IsManifoldBoundaryPair.notMem_and_diff_mem_nhdsWithin`, read in the
subspace `Y₂` as in the proof of Tau Ceti's
`TauCeti.IsCellLikeOn.isOpen_domRestrict_preimage_singleton`. So if `Y₂ \ B₂` is open in a
subset `N` of `X`, then so is `Y₁ \ B₁`
(`TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff_trans`, and
`TauCeti.IsManifoldBoundaryPair.isOpen_diff_trans` for `N = X`). The same pointwise lemma, used once
in each direction, shows that two such boundaries agree on every open set `W` of `X` with
`W ∩ Y₂ ⊆ Y₁`: `W ∩ B₁ = W ∩ B₂` (`TauCeti.IsManifoldBoundaryPair.inter_eq_inter_of_isOpen`).

When `B` is the boundary of a manifold with boundary filling the whole space `X`, every point of
`B` has a local collar inside any given neighbourhood
(`TauCeti.IsManifoldBoundaryPair.exists_isCollar_of_mem_nhds`): an open part `D` of `B` around the
point and a collar `D × [0, 1) → X` of the inclusion of `D`, with values in the neighbourhood and
meeting `B` only at depth `0`. So the inclusion of `B` is locally collared in M. Brown's sense
(`TauCeti.IsManifoldBoundaryPair.isLocallyCollared_subtypeVal`). Both come from a half-space chart
at the point, through `OpenPartialHomeomorph.exists_isCollar_of_mem_nhds` in
`SymplecticGeometry/Geometry/Manifold/Boundary/Collar/Chart.lean`. For a manifold with boundary
`(Y, B)` inside `X`, read in the subspace `Y`, this gives every point of `B` an open neighbourhood
`G` in `X` such that `O ∩ B` is collared in `Y` for every open `O ⊆ G`
(`TauCeti.IsManifoldBoundaryPair.exists_isOpen_forall_isCollar_inclusion`).

Manifolds with boundary pull back along local homeomorphisms that respect the boundaries
(`TauCeti.IsManifoldBoundaryPair.of_isLocalHomeomorph`), as Tau Ceti's
`TauCeti.IsManifoldBoundaryPair.preimage_isEmbedding` pulls them back along embeddings, and a
Hausdorff finite-dimensional real topological vector space `V` is a manifold of dimension `dim V`
without boundary (`TauCeti.isManifoldBoundaryPair_univ_finrank`).

In a cell-like stratification this applies to the closed strata: the boundary `X^<u` of the
closed stratum of `u` is a manifold of dimension `dim u - 1` without boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 6.1][Pardon2016]
* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open Set Topology

namespace TauCeti

namespace IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X] {Y B : Set X} {n : ℤ}

/-- **The boundary of a manifold with boundary is a manifold without boundary.** If `Y` is an
`n`-dimensional topological manifold whose boundary is `B`, then `B` is an `(n - 1)`-dimensional
topological manifold whose boundary is empty. -/
theorem boundary (h : IsManifoldBoundaryPair Y B n) :
    IsManifoldBoundaryPair B ∅ (n - 1) := by
  refine isManifoldBoundaryPair_iff.2 ⟨empty_subset _, fun y hy ↦ Or.inl ?_⟩
  rcases (isManifoldBoundaryPair_iff.1 h).2 y (h.subset hy) with
    ⟨m, -, e, hye, heB⟩ | ⟨m, hm, e, hye, heB⟩
  · exact (heB _ hye hy).elim
  -- Restrict the boundary chart `e` to the points of `B`, read in the hyperplane `x₀ = 0`.
  have hne : Nonempty (Subtype.val ⁻¹' B : Set Y) := ⟨⟨⟨y, h.subset hy⟩, hy⟩⟩
  let c := e.subtypeCoord (Subtype.val ⁻¹' B) hne (EuclideanHalfSpace.boundaryParam m)
    (EuclideanHalfSpace.boundaryProj m)
    (fun {v} hv ↦ by
      rw [mem_preimage, heB _ (e.map_target hv), e.right_inv hv,
        EuclideanHalfSpace.boundaryParam_coe]
      simp)
    (fun {z} hz hzB ↦ by
      rw [EuclideanHalfSpace.boundaryProj_coe]
      exact EuclideanHalfSpace.boundaryParam_boundaryProj ((heB z hz).1 hzB))
    (fun v _ ↦ EuclideanHalfSpace.boundaryProj_boundaryParam v)
    EuclideanHalfSpace.continuous_boundaryParam
    EuclideanHalfSpace.continuous_boundaryProj.continuousOn
  -- The points of `B` are those of the subspace `Y` lying in `B`.
  let ψ := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (f := (Subtype.val : Y → X)) (s := B) (by simpa using h.subset)
  have hψ : ψ.symm ⟨y, hy⟩ = ⟨⟨y, h.subset hy⟩, hy⟩ :=
    ψ.symm_apply_eq.2 (Subtype.ext (by simp [ψ]))
  refine ⟨m, by omega, ψ.symm.toOpenPartialHomeomorph.trans c, ?_, fun _ _ ↦ notMem_empty _⟩
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
    mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, hψ]
  rw [show c.source = Subtype.val ⁻¹' e.source from OpenPartialHomeomorph.subtypeCoord_source ..]
  exact hye

/-- **A manifold with boundary is a `T₁` space.** If `y` specializes to `z` in `Y`, then `y` lies
in the source of a chart at `z`, and the chart, continuous at `z` with values in a `T₁` space,
takes the same value at `y` and at `z`, so `y = z`. -/
theorem t1Space (h : IsManifoldBoundaryPair Y B n) : T1Space Y := by
  refine t1Space_iff_specializes_imp_eq.2 fun y z hyz ↦ ?_
  have key {F : Type} [TopologicalSpace F] [T1Space F] (e : OpenPartialHomeomorph Y F)
      (hz : z ∈ e.source) : y = z :=
    e.injOn (hyz.mem_open e.open_source hz) hz (hyz.map_of_continuousAt (e.continuousAt hz)).eq
  rcases (isManifoldBoundaryPair_iff.1 h).2 z z.property with
    ⟨m, -, e, hz, -⟩ | ⟨m, -, e, hz, -⟩
  · exact key e hz
  · exact key e hz

/-- The boundary of a Hausdorff manifold with boundary is Hausdorff. -/
theorem t2Space_boundary [T2Space Y] (h : IsManifoldBoundaryPair Y B n) : T2Space B :=
  (Topology.IsEmbedding.inclusion h.subset).t2Space

/-- **A manifold with boundary is locally compact**: every point of `Y` lies in the source of a
chart, an open subset of `Y` homeomorphic to the open target of the chart in a locally compact
model space. -/
theorem locallyCompactSpace (h : IsManifoldBoundaryPair Y B n) : LocallyCompactSpace Y := by
  have key {H : Type} [TopologicalSpace H] [LocallyCompactSpace H]
      (e : OpenPartialHomeomorph Y H) : LocallyCompactSpace e.source :=
    have := e.open_target.locallyCompactSpace
    e.toHomeomorphSourceTarget.locallyCompactSpace_iff.2 this
  refine locallyCompactSpace_of_forall_exists_mem_nhds fun y ↦ ?_
  rcases (isManifoldBoundaryPair_iff.1 h).2 y y.property with
    ⟨m, -, e, hy, -⟩ | ⟨m, -, e, hy, -⟩
  · exact ⟨e.source, e.open_source.mem_nhds hy, key e⟩
  · have := (modelWithCornersEuclideanHalfSpace (m + 1)).locallyCompactSpace
    exact ⟨e.source, e.open_source.mem_nhds hy, key e⟩

/-- **A manifold with boundary in a Hausdorff space is locally closed**: it is open in its
closure, since it is locally compact. -/
theorem isLocallyClosed [T2Space X] (h : IsManifoldBoundaryPair Y B n) : IsLocallyClosed Y :=
  have := h.locallyCompactSpace
  isLocallyClosed_of_locallyCompactSpace

/-- **A manifold with boundary as a space of its own.** Let `(Y, B)` be an `n`-dimensional
topological manifold with boundary in `X`. Read in the subspace `Y`, the whole space `univ` is an
`n`-dimensional manifold with boundary `Subtype.val ⁻¹' B`. -/
theorem univ_preimage_subtypeVal (h : IsManifoldBoundaryPair Y B n) :
    IsManifoldBoundaryPair (univ : Set Y) (Subtype.val ⁻¹' B) n := by
  simpa using h.preimage_subtypeVal subset_rfl

/-- **The interior of a manifold with boundary is open in a manifold of the same dimension.** If
`(Y₁, B₁)` and `(Y₂, B₂)` are topological manifolds with boundary of the same dimension `n` and
`Y₁ ⊆ Y₂`, then `Y₁ \ B₁` is open in the subspace `Y₂`. -/
theorem isOpen_preimage_diff {Y₁ B₁ Y₂ B₂ : Set X} (h₁ : IsManifoldBoundaryPair Y₁ B₁ n)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n) (hY : Y₁ ⊆ Y₂) :
    IsOpen ((↑) ⁻¹' (Y₁ \ B₁) : Set Y₂) :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦ preimage_coe_mem_nhds_subtype.2
    (h₁.notMem_and_diff_mem_nhdsWithin h₂ hz.1 hz.2
      (Filter.mem_of_superset self_mem_nhdsWithin hY)).2

/-- **Openness of the interior passes up through a manifold of the same dimension.** Let
`(Y₁, B₁)` and `(Y₂, B₂)` be topological manifolds with boundary of the same dimension `n` with
`Y₁ ⊆ Y₂`, and let `N` be a subset of `X` in which `Y₂ \ B₂` is open. Then `Y₁ \ B₁` is open in
`N`: it is open in `Y₂` (`isOpen_preimage_diff`) and lies in `Y₂ \ B₂`
(`notMem_and_diff_mem_nhdsWithin`). -/
theorem isOpen_preimage_diff_trans {Y₁ B₁ Y₂ B₂ N : Set X} (h₁ : IsManifoldBoundaryPair Y₁ B₁ n)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n) (hY : Y₁ ⊆ Y₂)
    (hopen : IsOpen ((↑) ⁻¹' (Y₂ \ B₂) : Set N)) : IsOpen ((↑) ⁻¹' (Y₁ \ B₁) : Set N) := by
  have hsub {x : X} (hx : x ∈ Y₁ \ B₁) : x ∈ Y₂ \ B₂ :=
    ⟨hY hx.1, (h₁.notMem_and_diff_mem_nhdsWithin h₂ hx.1 hx.2
      (Filter.mem_of_superset self_mem_nhdsWithin hY)).1⟩
  obtain ⟨U, hU, hUY⟩ := isOpen_induced_iff.1 (h₁.isOpen_preimage_diff h₂ hY)
  convert hopen.inter (hU.preimage continuous_subtypeVal) using 1
  ext x
  refine ⟨fun hx ↦ ⟨hsub hx, ?_⟩, fun hx ↦ ?_⟩
  · exact (Set.ext_iff.1 hUY ⟨x, (hsub hx).1⟩).2 hx
  · exact (Set.ext_iff.1 hUY ⟨x, hx.1.1⟩).1 hx.2

/-- **Openness of the interior in the ambient space passes up through a manifold of the same
dimension.** If `(Y₁, B₁)` and `(Y₂, B₂)` are topological manifolds with boundary of the same
dimension `n` with `Y₁ ⊆ Y₂`, and `Y₂ \ B₂` is open in `X`, then so is `Y₁ \ B₁`. This is
`isOpen_preimage_diff_trans` for `N = univ`. -/
theorem isOpen_diff_trans {Y₁ B₁ Y₂ B₂ : Set X} (h₁ : IsManifoldBoundaryPair Y₁ B₁ n)
    (h₂ : IsManifoldBoundaryPair Y₂ B₂ n) (hY : Y₁ ⊆ Y₂) (hopen : IsOpen (Y₂ \ B₂)) :
    IsOpen (Y₁ \ B₁) := by
  simpa using isOpen_univ.isOpenMap_subtypeVal _ (h₁.isOpen_preimage_diff_trans h₂ hY
    (hopen.preimage (continuous_subtypeVal (p := (· ∈ (univ : Set X))))))

/-- **Two manifolds with boundary of the same dimension have the same boundary where one fills
the other.** Let `(Y, B)` and `(F, bF)` be topological manifolds with boundary of the same
dimension `n`, with `F ⊆ Y`, and let `W` be an open set of `X` with `W ∩ Y ⊆ F`. Then
`W ∩ bF = W ∩ B`. -/
theorem inter_eq_inter_of_isOpen {F bF : Set X} (h : IsManifoldBoundaryPair Y B n)
    (hF : IsManifoldBoundaryPair F bF n) (hFY : F ⊆ Y) {W : Set X} (hW : IsOpen W)
    (hWY : W ∩ Y ⊆ F) : W ∩ bF = W ∩ B := by
  ext x
  refine ⟨fun ⟨hxW, hx⟩ ↦ ⟨hxW, by_contra fun hxB ↦ ?_⟩,
    fun ⟨hxW, hx⟩ ↦ ⟨hxW, by_contra fun hxbF ↦ ?_⟩⟩
  · exact (h.notMem_and_diff_mem_nhdsWithin hF (hFY (hF.subset hx)) hxB
      (mem_nhdsWithin.2 ⟨W, hW, hxW, hWY⟩)).1 hx
  · exact (hF.notMem_and_diff_mem_nhdsWithin h (hWY ⟨hxW, h.subset hx⟩) hxbF
      (Filter.mem_of_superset self_mem_nhdsWithin hFY)).1 hx

end IsManifoldBoundaryPair

namespace IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X] {B : Set X} {n : ℤ}

/-- **Local collars of the boundary of a manifold with boundary.** Let `X` be a topological
manifold with boundary `B`. Every point `x ∈ B` has, inside any neighbourhood `V` of `x`, a local
collar: a set `D ⊆ B` containing `x` and open in `B`, and a collar `c : D × [0, 1) → X` of the
inclusion of `D`, with values in `V`, whose points of positive depth lie outside `B`. -/
theorem exists_isCollar_of_mem_nhds (h : IsManifoldBoundaryPair (univ : Set X) B n) {x : X}
    (hx : x ∈ B) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ (D : Set X) (c : D × Ico (0 : ℝ) 1 → X), D ⊆ B ∧ x ∈ D ∧
      IsOpen (Subtype.val ⁻¹' D : Set B) ∧ IsCollar (Subtype.val : D → X) c ∧ range c ⊆ V ∧
        ∀ q, c q ∈ B → (q.2 : ℝ) = 0 := by
  rcases (isManifoldBoundaryPair_iff.1 h).2 x trivial with
    ⟨m, -, e, hxe, heB⟩ | ⟨m, -, e, hxe, heB⟩
  · exact (heB _ hxe hx).elim
  -- Read the chart `e` of the subspace `univ` as a chart of `X`.
  exact ((Homeomorph.Set.univ X).symm.toOpenPartialHomeomorph.trans e).exists_isCollar_of_mem_nhds
    (fun z hz ↦ heB _ hz.2) ⟨trivial, hxe⟩ hx hV

/-- **The boundary of a manifold with boundary is locally collared**, in M. Brown's sense: every
point of `B` has an open neighbourhood in `B` whose inclusion into `X` has a collar meeting `B`
only at depth `0`. -/
theorem isLocallyCollared_subtypeVal (h : IsManifoldBoundaryPair (univ : Set X) B n) :
    IsLocallyCollared (Subtype.val : B → X) := by
  refine isLocallyCollared_iff.2 fun x ↦ ?_
  obtain ⟨D, c, hDB, hxD, hDo, hc, -, hcB⟩ :=
    h.exists_isCollar_of_mem_nhds x.property Filter.univ_mem
  refine ⟨_, hDo, hxD, c ∘ Prod.map (Homeomorph.Set.preimageVal hDB) id, ?_,
    fun q ⟨y, hy⟩ ↦ hcB _ (hy ▸ y.property)⟩
  -- Read the base `D` of the collar as the subset `Subtype.val ⁻¹' D` of `B`.
  convert hc.comp_homeomorph (Homeomorph.Set.preimageVal hDB) using 1
  funext
  simp

/-- **Local collars of the boundary of a manifold with boundary inside a space.** Let `(F, bF)` be a
topological manifold with boundary in a space `X`. Every point `x ∈ bF` has an open neighbourhood
`G` in `X` such that for every open set `O ⊆ G` of `X`, the inclusion of `O ∩ bF` into `F` has a
collar `c : (O ∩ bF) × [0, 1) → F` with values in a given neighbourhood `V` of `x`, whose points
of positive depth lie outside `bF`. -/
theorem exists_isOpen_forall_isCollar_inclusion {F bF : Set X} (h : IsManifoldBoundaryPair F bF n)
    {x : X} (hx : x ∈ bF) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ G : Set X, IsOpen G ∧ x ∈ G ∧ ∀ O : Set X, IsOpen O → O ⊆ G →
      ∃ c : ↥(O ∩ bF) × Ico (0 : ℝ) 1 → F,
        IsCollar (inclusion (inter_subset_right.trans h.subset)) c ∧ (∀ q, (c q : X) ∈ V) ∧
          ∀ q, (c q : X) ∈ bF → (q.2 : ℝ) = 0 := by
  obtain ⟨D, c, hDB, hxD, hDo, hc, hcV, hcB⟩ :=
    h.univ_preimage_subtypeVal.exists_isCollar_of_mem_nhds
    (x := ⟨x, h.subset hx⟩) hx (continuous_subtypeVal.continuousAt.preimage_mem_nhds hV)
  -- The part `D` of the boundary is cut out of it by an open set `G` of `X`.
  obtain ⟨G, hGo, hGD⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 hDo
  have hmem (z : F) (hz : (z : X) ∈ bF) : (z : X) ∈ G ↔ z ∈ D := Set.ext_iff.1 hGD ⟨z, hz⟩
  refine ⟨G, hGo, (hmem _ hx).2 hxD, fun O hO hOG ↦ ?_⟩
  let j : ↥(O ∩ bF) → D := fun z ↦
    ⟨⟨z, h.subset z.property.2⟩, (hmem _ z.property.2).1 (hOG z.property.1)⟩
  have hj : IsOpenEmbedding j := by
    have hval : (Subtype.val ∘ Subtype.val) ∘ j = Subtype.val := rfl
    refine ⟨(IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1
      (hval ▸ IsEmbedding.subtypeVal), ?_⟩
    have hrange : range j = (Subtype.val ∘ Subtype.val) ⁻¹' O := by
      ext ⟨⟨z, hzF⟩, hzD⟩
      exact ⟨by rintro ⟨w, hw⟩; exact hw ▸ w.property.1, fun hzO ↦ ⟨⟨z, hzO, hDB hzD⟩, rfl⟩⟩
    rw [hrange]
    exact hO.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  exact ⟨c ∘ Prod.map j id, hc.comp_isOpenEmbedding hj, fun q ↦ hcV ⟨_, rfl⟩,
    fun q hq ↦ hcB _ hq⟩

end IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X]

/-- **Manifolds with boundary pull back along local homeomorphisms.** If `(Y', B')` satisfies
`IsManifoldBoundaryPair` in dimension `n` and `f : Y → Y'` is a local homeomorphism
from a subspace `Y` of `X` such that a point of `Y` lies in `B ⊆ Y` exactly when its image lies
in `B'`, then `(Y, B)` satisfies it in the same dimension: its charts are
those of `Y'` composed with the local inverses of `f`. -/
theorem IsManifoldBoundaryPair.of_isLocalHomeomorph {X' : Type*} [TopologicalSpace X']
    {Y B : Set X} {Y' B' : Set X'} {n : ℤ} (h : IsManifoldBoundaryPair Y' B' n) {f : Y → Y'}
    (hf : IsLocalHomeomorph f) (hB : B ⊆ Y) (hfB : ∀ y : Y, (y : X) ∈ B ↔ (f y : X') ∈ B') :
    IsManifoldBoundaryPair Y B n := by
  refine isManifoldBoundaryPair_iff.2 ⟨hB, fun y hy ↦ ?_⟩
  obtain ⟨e, hye, rfl⟩ := hf ⟨y, hy⟩
  rcases (isManifoldBoundaryPair_iff.1 h).2 _ (e ⟨y, hy⟩).property with
      ⟨m, hm, c, hyc, hcB⟩ | ⟨m, hm, c, hyc, hcB⟩ <;>
    [left; right] <;>
    refine ⟨m, hm, e.trans c, ⟨hye, hyc⟩, fun z hz ↦ ?_⟩ <;>
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
  · exact fun hzB ↦ hcB _ hz.2 ((hfB z).1 hzB)
  · exact (hfB z).trans (hcB _ hz.2)

/-- **A Hausdorff finite-dimensional real topological vector space is a manifold without
boundary** of its dimension: `(V, ∅)` satisfies `IsManifoldBoundaryPair` in dimension `dim V`,
through a linear isomorphism onto `ℝ^(dim V)`. -/
theorem isManifoldBoundaryPair_univ_finrank (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] :
    IsManifoldBoundaryPair (univ : Set V) ∅ (Module.finrank ℝ V) :=
  isManifoldBoundaryPair_iff.2 ⟨empty_subset _, fun _ _ ↦ Or.inl ⟨Module.finrank ℝ V, rfl,
    (Homeomorph.Set.univ V).toOpenPartialHomeomorph.trans
      (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
        ).toHomeomorph.toOpenPartialHomeomorph,
    by simp, fun _ _ ↦ notMem_empty _⟩⟩

end TauCeti

end
