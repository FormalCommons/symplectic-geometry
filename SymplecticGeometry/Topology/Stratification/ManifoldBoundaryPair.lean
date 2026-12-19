/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Stratification.CellLike
import TauCeti.Geometry.Manifold.Boundary.Collar.Euclidean
import TauCeti.Geometry.Manifold.Boundary.Model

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
point has a chart into a `T₁` space; it need not be Hausdorff.

When `B` is the boundary of a manifold with boundary filling the whole space `X`, every point of
`B` has a local collar inside any given neighbourhood
(`TauCeti.IsManifoldBoundaryPair.exists_isCollar_of_mem_nhds`): an open part `D` of `B` around the
point and a collar `D × [0, 1) → X` of the inclusion of `D`, with values in the neighbourhood and
meeting `B` only at depth `0`. So the inclusion of `B` is locally collared in M. Brown's sense
(`TauCeti.IsManifoldBoundaryPair.isLocallyCollared_subtypeVal`). This comes from a half-space
chart (`OpenPartialHomeomorph.exists_isCollar_of_mem_nhds`): the explicit collar of the boundary
of the half-space, `TauCeti.EuclideanHalfSpace.isCollar_boundaryParam`, restricted to a small open
set of boundary points and shrunk in depth, is carried back by the inverse of the chart. The proof
adapts Tau Ceti's `TauCeti.isLocallyCollared_subtypeVal_boundary_of_isCollared`, which takes the
same steps for a charted space over the half-space, to a single chart.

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

end IsManifoldBoundaryPair

/-- **A local collar from a half-space chart.** Let `e` be a chart of `M` into the half-space
`{v ∈ ℝ^(m + 1) | 0 ≤ v₀}` that reads the points of `B` in its source as those with `v₀ = 0`. Then
for every `x ∈ B` in the source of `e` and every neighbourhood `V` of `x`, there are a set
`D ⊆ B` containing `x` and open in `B`, and a collar `c` of the inclusion of `D` into `M`, with
values in `V`, whose points of positive depth lie outside `B`. -/
theorem _root_.OpenPartialHomeomorph.exists_isCollar_of_mem_nhds {M : Type*} [TopologicalSpace M]
    {m : ℕ} (e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))) {B : Set M}
    (hB : ∀ z ∈ e.source, z ∈ B ↔ (e z).val 0 = 0) {x : M} (hx : x ∈ e.source) (hxB : x ∈ B)
    {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ (D : Set M) (c : D × Ico (0 : ℝ) 1 → M), D ⊆ B ∧ x ∈ D ∧
      IsOpen (Subtype.val ⁻¹' D : Set B) ∧ IsCollar (Subtype.val : D → M) c ∧ range c ⊆ V ∧
        ∀ q, c q ∈ B → (q.2 : ℝ) = 0 := by
  have hκ := EuclideanHalfSpace.isCollar_boundaryParam m
  set κ := EuclideanHalfSpace.boundaryCollar m
  -- The parameters of the model collar that land in the target and are sent into `V` by `e.symm`.
  set S := κ ⁻¹' (e.target ∩ e.symm ⁻¹' interior V)
  have hS : IsOpen S :=
    (e.isOpen_inter_preimage_symm isOpen_interior).preimage hκ.isOpenEmbedding.continuous
  set b₀ := EuclideanHalfSpace.boundaryProj m (e x)
  have hb₀ : EuclideanHalfSpace.boundaryParam m b₀ = e x := by
    simp only [b₀, EuclideanHalfSpace.boundaryProj_coe]
    exact EuclideanHalfSpace.boundaryParam_boundaryProj ((hB x hx).1 hxB)
  have hmem : (b₀, (⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)) ∈ S := by
    simp only [S, mem_preimage, mem_inter_iff, hκ.apply_zero, hb₀, e.left_inv hx]
    exact ⟨e.map_source hx, mem_interior_iff_mem_nhds.2 hV⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds hmem)
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
  have hr : min ε 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  -- The model collar over the open set `interior u` of boundary points, of depth below `min ε 1`.
  have hc₁ := (hκ.restrict isOpen_interior (U := interior u)).scale _ hr
  set c₁ := (κ ∘ Prod.map ((↑) : interior u → EuclideanSpace ℝ (Fin m)) id) ∘
    Prod.map id fun t : Ico (0 : ℝ) 1 ↦ (⟨min ε 1 * t, mul_nonneg hr.1.le t.property.1,
      (mul_le_of_le_one_left t.property.1 hr.2).trans_lt t.property.2⟩ : Ico (0 : ℝ) 1)
  have hc₁S (q) : c₁ q ∈ e.target ∩ e.symm ⁻¹' interior V := by
    refine huv ⟨interior_subset q.1.property, hεv ?_⟩
    simp only [Prod.map_snd, id_eq]
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hr.1.le q.2.property.1)]
    exact (mul_lt_of_lt_one_right hr.1 q.2.property.2).trans_le (min_le_left _ _)
  -- A point `e.symm (c₁ q)` lies in `B` exactly when its depth is `0`.
  have hc₁B (q) : e.symm (c₁ q) ∈ B ↔ (q.2 : ℝ) = 0 := by
    rw [hB _ (e.map_target (hc₁S q).1), e.right_inv (hc₁S q).1]
    obtain ⟨w, t⟩ := q
    simp only [c₁, κ, Function.comp_apply, Prod.map_apply, id_eq,
      EuclideanHalfSpace.boundaryCollar_apply_zero, mul_eq_zero, hr.1.ne', false_or]
  -- Carry the collar into `M` by `e.symm`, and reparametrize its base by its image `D`.
  have hc₂ := hc₁.openPartialHomeomorph_comp e.symm (range_subset_iff.2 fun q ↦ (hc₁S q).1)
  let ψ := hc₂.isEmbedding.toHomeomorph
  have hψ : (e.symm ∘ EuclideanHalfSpace.boundaryParam m ∘ (↑)) ∘ ψ.symm =
      ((↑) : range (e.symm ∘ EuclideanHalfSpace.boundaryParam m ∘ (↑) : interior u → M) → M) :=
    funext fun y ↦ congrArg Subtype.val (ψ.apply_symm_apply y)
  have hc := hψ ▸ hc₂.comp_homeomorph ψ.symm
  set c := (e.symm ∘ c₁) ∘ Prod.map ψ.symm id
  have hcB (q) : c q ∈ B → (q.2 : ℝ) = 0 := (hc₁B _).1
  refine ⟨_, c, ?_, ⟨⟨b₀, mem_interior_iff_mem_nhds.2 hu⟩, ?_⟩, ?_, hc,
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
  -- The points of `D`, read as points of `B`.
  let ψ : (Subtype.val ⁻¹' D : Set B) ≃ₜ D :=
    { toFun u := ⟨u.val, u.property⟩
      invFun d := ⟨⟨d, hDB d.property⟩, d.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨_, hDo, hxD, _, hc.comp_homeomorph ψ, fun q ⟨y, hy⟩ ↦ hcB _ (hy ▸ y.property)⟩

end IsManifoldBoundaryPair

end TauCeti

end
