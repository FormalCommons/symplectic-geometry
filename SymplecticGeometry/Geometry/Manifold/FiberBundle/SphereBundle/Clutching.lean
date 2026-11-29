/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Flow
import SymplecticGeometry.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Geometry.Manifold.FiberBundle.ChangeModelFiber
import SymplecticGeometry.Geometry.Manifold.Morse.BandFlow
import SymplecticGeometry.Geometry.Diffeomorphism.Smoothing
import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Trivializations of bundles across bands of a function

Let `p : M → B` be a map with a smooth atlas `A` whose fibre `Z` is compact and whose structure
group `K` is open for the weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an
oriented $S^2$-bundle (`SymplecticGeometry.isClopen_diffPlus`). This file proves the band step of
Milnor's handle induction for such bundles: a trivialization over a neighbourhood of the part
`{f ≤ a} \ ⋃ i, D i` of a sublevel set of a function `f` on a compact base gives one over a
neighbourhood of `{f ≤ b} \ ⋃ i, D i`, as long as `f` has no critical point in
`f⁻¹[a, b] \ ⋃ i, D i`. The sets `D i`, such as small discs around the local maxima of a Morse
function, are open, `f` exceeds a value `c i` on `D i` and is at most `c i` on its frontier. A
band that reaches the level of a local maximum has a critical value, inside the disc around that
maximum, so the hypothesis asks for no critical point outside the discs rather than for no
critical value.

The trivializations live on open subsets of `B` with the smooth structure of `B`: each is smooth
on its source with a smooth inverse on its target, and its coordinate changes with the charts of
`A` lie in `K`.

The proof takes the flow `φ` of `SymplecticGeometry.exists_flow_mapsTo_sublevel_diff`, whose
time-`(b - a)` map pushes `{f ≤ b} \ ⋃ i, D i` into `{f ≤ a} \ ⋃ i, D i`, and the sets `D i`
satisfy its hypothesis by `SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`. The
trivialization over the lower piece, moved along `φ` by
`SymplecticGeometry.exists_trivialization_flow_preimage` (the pullback along a lift of `φ` to the
total space by parallel transport), is the one over the upper piece.

The file also lets one change such a trivialization `e` over its base set by a family `g` of
elements of `K`, depending smoothly on the base point: the fibre coordinate `v` of `e` over `x`
becomes `g x v`. The result is built with `Bundle.Trivialization.transFiberwiseHomeomorph`, whose
smoothness `Bundle.Trivialization.contMDiffOn_transFiberwiseHomeomorph` gives, and its coordinate
changes with the charts of `A` are those of `e` composed with `(g x)⁻¹`, so they stay in `K`.
This is how a trivialization is corrected over a handle so that it matches another one.

Finally, the base set of such a trivialization over a neighbourhood of a closed set `S` can be
enlarged to contain any finitely many more points. Near a point `x` outside `S`, take a closed
neighbourhood `C` of `x` that misses `S` and lies in the base set of the chart `A.trivAt x`; the
old trivialization over the complement of `C` and the chart over the interior of `C` live over
disjoint sets, so `Bundle.Trivialization.glueOfEqOn` glues them with nothing to check on the
overlap. This is the
step of the handle induction at the local minima (Milnor's cell of index `0`): the sublevel set
`{f ≤ c - ε} \ ⋃ i, D i` is closed and does not contain the minima of `f` at level `c`.

On a surface, the step at a critical point of index `1` adds a descending arc, which meets
`{f ≤ c - ε}` in its two ends. The step is first proved for the square `[-1, 1]²` of a chart `φ`
to `ℝ × ℝ` whose source lies in the base set of a chart `e₀` of `A`, when the set `S` meets the
square only in its sides `{±1} × [-1, 1]` and these lie in the base set of the old
trivialization `e`. Near those sides the coordinate change from `e₀` to `e` is a smooth family
of elements of `K`. As `K` is clopen and path connected,
`Diffeomorph.exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends` gives a smooth family `g'` on
the whole plane that equals it near the two sides. Twisting `e₀` by `g' ∘ φ` with
`exists_trivialization_twist` gives a trivialization that equals `e` near the two sides, and
`Bundle.Trivialization.glueOfEqOn` glues the two over open sets that overlap only there.
In a Morse chart `ψ` where `f = c - y₀² + y₁²`, the square is the rectangle
`[-√ε, √ε] × [-δ, δ]` of the coordinates of `ψ`. It meets `{f ≤ c - ε}` only at the ends
`(±√ε, 0)` of the arc, and its short sides lie in the base set of `e` when `δ` is small. The arcs
of finitely many charts are added one after another. They are the cells of index `1` in
dimension `2` of `TauCeti.exists_inter_sublevel_union_cells_deformation`.

## Main results

* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.
* `SymplecticGeometry.exists_trivialization_twist`: twisting a trivialization by a smooth family
  of elements of the structure group.
* `SymplecticGeometry.exists_trivialization_insert`,
  `SymplecticGeometry.exists_trivialization_union_of_finite`: adding one point, or finitely many,
  to the base set of such a trivialization over a neighbourhood of a closed set; the index-`0`
  step.
* `SymplecticGeometry.exists_trivialization_union_square`: adding the square of a chart that
  meets the set only in two opposite sides.
* `SymplecticGeometry.exists_trivialization_union_descendingArcs`: the index-`1` step on a
  surface, adding the descending arcs of finitely many Morse charts.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorems 3.1 and 3.2).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified.
-/

public section

open Function Set Bundle
open scoped ContDiff Manifold TauCeti.DiffeomorphWeakWhitney

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {p : M → B} {A : TauCeti.MapFiber.Atlas Z p} {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

section Band

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ B] [J.Boundaryless] [T2Space B]
  [CompactSpace Z] [IsManifold IZ ∞ Z]

/-- **The band step.** Let `p : M → B` have a smooth atlas `A` with compact fibre `Z` and a
structure group `K` that is open for the weak Whitney topology, over a compact base `B`. Let
`f : B → ℝ` be smooth and `D i` open sets with `c i < f` on `D i` and `f ≤ c i` on the frontier of
`D i`, and suppose that `f` has no critical point in `f⁻¹[a, b] \ ⋃ i, D i`, for `a ≤ b`. Then
a trivialization of `p` over a set containing `{f ≤ a} \ ⋃ i, D i`, smooth with a smooth
inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set containing `{f ≤ b} \ ⋃ i, D i`. -/
theorem exists_trivialization_sublevel_diff [CompactSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x ∉ ⋃ i, D i, a ≤ f x → f x ≤ b → mfderiv J 𝓘(ℝ) f x ≠ 0)
    (e : Trivialization Z p) (hae : f ⁻¹' Iic a \ ⋃ i, D i ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p, f ⁻¹' Iic b \ ⋃ i, D i ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  have hfp : IsProperMap p := A.isProperMap_proj
  have := hfp.compactSpace
  have hW := forall_exists_subset_frontier_lt_iUnion (f := f) hDc hDfr
  have hcompact : IsCompact (f ⁻¹' Icc a b \ ⋃ i, D i) :=
    ((isClosed_Icc.preimage hf.continuous).sdiff (isOpen_iUnion hD)).isCompact
  obtain ⟨φ, hφ, -, -, hmaps⟩ := exists_flow_mapsTo_sublevel_diff hf hab hW hcompact hreg
  obtain ⟨e', he'base, he', he'_symm, he'K⟩ :=
    exists_trivialization_flow_preimage hA hAK hK φ hφ (b - a) e he he_symm heK
  exact ⟨e', fun x hx ↦ he'base ▸ hae (hmaps hx), he', he'_symm, he'K⟩

end Band

/-- **Twisting a trivialization by a family in the structure group.** Let `e` be a trivialization
of `p` that is smooth on its source, with a smooth inverse on its target, and whose coordinate
changes with the charts of `A` lie in a subgroup `K` of the diffeomorphisms of `Z`. Let
`g : B → K` be a family such that `(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are smooth on
`e.baseSet ×ˢ univ`. Then the trivialization `y ↦ (p y, g (p y) (e y).2)`, over the base set of
`e`, has the same three properties. -/
theorem exists_trivialization_twist (e : Trivialization Z p)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) (g : B → K)
    (hg : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2)
      (e.baseSet ×ˢ univ))
    (hg_inv : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ q.2)
      (e.baseSet ×ˢ univ)) :
    ∃ e' : Trivialization Z p, e'.baseSet = e.baseSet ∧
      (∀ y ∈ e'.source, e' y = (p y, (g (p y) : Z ≃ₘ⟮IZ, IZ⟯ Z) (e y).2)) ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  let U : TopologicalSpace.Opens B := e.baseSetOpens
  have hU : (U : Set B) ⊆ e.baseSet := e.coe_baseSetOpens.subset
  have hincl : ContMDiff (J.prod IZ) (J.prod IZ) ∞ fun q : U × Z ↦ ((q.1 : B), q.2) :=
    contMDiff_subtypeVal.prodMap contMDiff_id
  have hgU := hg.comp_contMDiff hincl fun q ↦ ⟨hU q.1.property, mem_univ _⟩
  have hgU' := hg_inv.comp_contMDiff hincl fun q ↦ ⟨hU q.1.property, mem_univ _⟩
  -- `Φ (x, v) = (x, g x v)` on `U × Z`.
  let Φ : U × Z ≃ₜ U × Z :=
    { toEquiv := (Equiv.refl U).prodShear fun x ↦ (g x : Z ≃ₘ⟮IZ, IZ⟯ Z).toEquiv
      continuous_toFun := continuous_fst.prodMk hgU.continuous
      continuous_invFun := continuous_fst.prodMk hgU'.continuous }
  have hΦ (q : U × Z) : Φ q = (q.1, (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2) := rfl
  have hΦ_symm (q : U × Z) : Φ.symm q = (q.1, (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ q.2) := rfl
  have hΦ1 (q : U × Z) : (Φ q).1 = q.1 := by rw [hΦ]
  refine ⟨e.transFiberwiseHomeomorph hU Φ hΦ1,
    (e.transFiberwiseHomeomorph_baseSet hU Φ hΦ1).trans e.coe_baseSetOpens,
    fun y hy ↦ ?_,
    e.contMDiffOn_transFiberwiseHomeomorph hU Φ hΦ1 he
      (contMDiff_fst.prodMk hgU |>.congr fun q ↦ hΦ q),
    e.contMDiffOn_transFiberwiseHomeomorph_symm hU Φ hΦ1 he_symm
      (contMDiff_fst.prodMk hgU' |>.congr fun q ↦ hΦ_symm q),
    Trivialization.coordChangeMem_iff.2 fun y x hx hy ↦ ?_⟩
  · rw [Trivialization.transFiberwiseHomeomorph_source] at hy
    rw [Trivialization.transFiberwiseHomeomorph_apply e hU Φ hΦ1 hy, hΦ]
  · rw [Trivialization.transFiberwiseHomeomorph_baseSet] at hx
    obtain ⟨k, hk, hk'⟩ := Trivialization.coordChangeMem_iff.1 heK y x (hU hx) hy
    refine ⟨k * (g x)⁻¹, K.mul_mem hk (K.inv_mem (g x).property), funext fun v ↦ ?_⟩
    rw [Trivialization.coordChange_transFiberwiseHomeomorph_left e hU Φ hΦ1 _ hx, hΦ_symm, ← hk',
      Diffeomorph.mul_apply, Subgroup.coe_inv]

section Points

/-- **Adding a point to the base set of a trivialization.** Let `p` have a smooth atlas `A` with
structure group `K`, over a regular space `B`, and let `e` be a trivialization of `p` over a set
containing a closed set `S`, smooth with a smooth inverse and with coordinate changes with the
charts of `A` in `K`. Then for every point `x` there is a trivialization with the same properties
over a set containing `S` and `x`. -/
theorem exists_trivialization_insert [RegularSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) {S : Set B} (hS : IsClosed S) (x : B) (e : Trivialization Z p)
    (hSe : S ⊆ e.baseSet) (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p, insert x S ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  by_cases hx : x ∈ S
  · exact ⟨e, by rwa [insert_eq_of_mem hx], he, he_symm, heK⟩
  -- A closed neighbourhood `C` of `x` in the base set of `A.trivAt x` that misses `S`.
  obtain ⟨C, hCx, hC, hCsub⟩ := exists_mem_nhds_isClosed_subset <|
    Filter.inter_mem ((A.trivAt x).open_baseSet.mem_nhds (A.mem_baseSet_trivAt x))
      (hS.isOpen_compl.mem_nhds hx)
  -- Over `Cᶜ` and `interior C`, which are disjoint, the agreement of `e` and the chart is vacuous.
  have heq : EqOn e (A.trivAt x) (p ⁻¹' ((e.baseSet ∩ Cᶜ) ∩ ((A.trivAt x).baseSet ∩ interior C))) :=
    fun _ hy ↦ (hy.1.2 (interior_subset hy.2.2)).elim
  have hU : IsOpen (e.baseSet ∩ Cᶜ) := e.open_baseSet.inter hC.isOpen_compl
  have hU' : IsOpen ((A.trivAt x).baseSet ∩ interior C) :=
    (A.trivAt x).open_baseSet.inter isOpen_interior
  refine ⟨e.glueOfEqOn (A.trivAt x) hU hU' inter_subset_left inter_subset_left heq, ?_,
    e.contMDiffOn_glueOfEqOn (A.trivAt x) hU hU' inter_subset_left inter_subset_left heq he
      (hA.contMDiffOn_trivAt x),
    e.contMDiffOn_glueOfEqOn_symm (A.trivAt x) hU hU' inter_subset_left inter_subset_left heq
      he_symm (hA.contMDiffOn_trivAt_symm x),
    heK.glueOfEqOn hU hU' inter_subset_left inter_subset_left heq (hAK.coordChangeMem_trivAt x)⟩
  rw [Trivialization.glueOfEqOn_baseSet]
  rintro y (rfl | hy)
  · exact Or.inr ⟨A.mem_baseSet_trivAt y, mem_interior_iff_mem_nhds.2 hCx⟩
  · exact Or.inl ⟨hSe hy, fun hyC ↦ (hCsub hyC).2 hy⟩

/-- **Adding finitely many points to the base set of a trivialization.** Let `p` have a smooth
atlas `A` with structure group `K`, over a regular space `B`, and let `e` be a trivialization
of `p` over a set containing a closed set `S`, smooth with a smooth inverse and with coordinate
changes with the charts of `A` in `K`. Then for every finite set `T` there is a trivialization
with the same properties over a set containing `S ∪ T`.

This is the index-`0` step of the handle induction: for `S = {f ≤ c - ε} \ ⋃ i, D i`, with `f`
continuous and the `D i` open, and `T` the local minima of `f` at level `c`, the new base set is
an open neighbourhood of each of these minima. -/
theorem exists_trivialization_union_of_finite [RegularSpace B]
    (hA : A.IsContMDiff ∞ J IZ I) (hAK : A.HasStructureGroup K) {S : Set B} (hS : IsClosed S)
    {T : Set B} (hT : T.Finite) (e : Trivialization Z p) (hSe : S ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p, S ∪ T ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨e, by rwa [union_empty], he, he_symm, heK⟩
  | @insert x T _ hT ih =>
    obtain ⟨e₁, h₁, he₁, he₁_symm, he₁K⟩ := ih
    -- In a regular space the closure of the finite set `T` stays in the open set `e₁.baseSet`.
    have h₁' : S ∪ closure T ⊆ e₁.baseSet := union_subset (subset_union_left.trans h₁)
      (hT.isCompact.closure_subset_of_isOpen e₁.open_baseSet (subset_union_right.trans h₁))
    obtain ⟨e₂, h₂, he₂, he₂_symm, he₂K⟩ :=
      exists_trivialization_insert hA hAK (hS.union isClosed_closure) x e₁ h₁' he₁ he₁_symm he₁K
    refine ⟨e₂, ?_, he₂, he₂_symm, he₂K⟩
    rw [union_insert]
    exact (insert_subset_insert (union_subset_union_right S subset_closure)).trans h₂

end Points

/-- The coordinate changes from a chart `A.trivAt b₀` to `e` at the points `σ z`, for `z` in a
set `V` of the plane that `σ` maps into both base sets, as a family of elements of `K` that is
smooth jointly in `z` and the fibre point when `σ` is smooth on `V`. -/
private theorem exists_coordChange_family (hA : A.IsContMDiff ∞ J IZ I) {V : Set (ℝ × ℝ)}
    {σ : ℝ × ℝ → B} (hσ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ σ V) {b₀ : B} {e : Trivialization Z p}
    (hσV : MapsTo σ V ((A.trivAt b₀).baseSet ∩ e.baseSet))
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ g : ℝ × ℝ → Z ≃ₘ⟮IZ, IZ⟯ Z, (∀ z ∈ V, ⇑(g z) = (A.trivAt b₀).coordChange e (σ z)) ∧
      MapsTo g V K ∧
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod IZ) IZ ∞ (fun q : (ℝ × ℝ) × Z ↦ g q.1 q.2) (V ×ˢ univ) := by
  classical
  set e₀ := A.trivAt b₀
  have he₀ := hA.contMDiffOn_trivAt b₀
  have he₀_symm := hA.contMDiffOn_trivAt_symm b₀
  let g : ℝ × ℝ → Z ≃ₘ⟮IZ, IZ⟯ Z := fun z ↦ if hz : z ∈ V then
    e₀.coordChangeDiffeomorph e he₀ he₀_symm he he_symm (hσV hz).1 (hσV hz).2 else 1
  have hg (z : ℝ × ℝ) (hz : z ∈ V) : ⇑(g z) = e₀.coordChange e (σ z) := by
    simp only [g, hz, ↓reduceDIte, Trivialization.coe_coordChangeDiffeomorph]
  refine ⟨g, hg, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := heK.exists_mem_coe_eq_coordChange_trivAt b₀ (hσV hz).1 (hσV hz).2
    rw [show g z = k from DFunLike.coe_injective ((hg z hz).trans hk'.symm)]
    exact hk
  · have h₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod IZ) (J.prod IZ) ∞
        (fun q : (ℝ × ℝ) × Z ↦ (σ q.1, q.2)) (V ×ˢ univ) :=
      (hσ.comp contMDiffOn_fst fun q (hq : q ∈ V ×ˢ univ) ↦ hq.1).prodMk contMDiffOn_snd
    refine ((e₀.contMDiffOn_coordChange_uncurry e he₀_symm he).comp h₁
      fun q hq ↦ ⟨hσV hq.1, mem_univ _⟩).congr fun q hq ↦ ?_
    simp only [comp_apply, hg q.1 hq.1]

section Arc

variable [FiniteDimensional ℝ EZ] [IZ.Boundaryless] [T2Space Z] [CompactSpace Z]
  [IsManifold IZ ∞ Z]

/-- **Extending a trivialization across a square.** Let `p` have a smooth atlas `A` with compact
fibre `Z` and structure group `K`, a path-connected clopen set of diffeomorphisms of `Z` for the
weak Whitney topology, such as `SymplecticGeometry.diffPlus`. Let `e` be a trivialization of `p`
over a set containing a set `S`, smooth with a smooth inverse and with coordinate changes
with the charts of `A` in `K`. Let `φ` be a chart of `B` onto an open set of `ℝ × ℝ`, smooth with
a smooth inverse, whose target contains the square `Q = [-1, 1]²` and whose source lies in the
base set of a chart of `A`. Suppose that `φ⁻¹` maps the two ends `{±1} × [-1, 1]` of `Q` into
`e.baseSet`, and that `S` meets `φ⁻¹ '' Q` only in the image of the ends. Then some
trivialization with the same three properties has a base set containing `S` and the image of
`[-1, 1] × (-1, 1)`. -/
theorem exists_trivialization_union_square [T2Space B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {S : Set B}
    (φ : OpenPartialHomeomorph B (ℝ × ℝ)) (hφ : ContMDiffOn J 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source)
    (hφ_symm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ φ.symm φ.target)
    (hQ : Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ φ.target) {b₀ : B}
    (hφA : φ.source ⊆ (A.trivAt b₀).baseSet)
    (hSQ : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, φ.symm z ∈ S → z.1 = -1 ∨ z.1 = 1)
    (e : Trivialization Z p) (hSe : S ⊆ e.baseSet)
    (hends : ∀ z ∈ ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, φ.symm z ∈ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p, S ∪ φ.symm '' (Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  classical
  set Q := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  set E := ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
  set e₀ := A.trivAt b₀
  have he₀ := hA.contMDiffOn_trivAt b₀
  have he₀_symm := hA.contMDiffOn_trivAt_symm b₀
  have hEQ : E ⊆ Q := fun z hz ↦ ⟨by rcases hz.1 with h | h <;> rw [h] <;> norm_num, hz.2⟩
  -- The chart points over `e.baseSet`, where the coordinate change from `e₀` to `e` is defined.
  set V : Set (ℝ × ℝ) := φ.target ∩ φ.symm ⁻¹' e.baseSet
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm e.open_baseSet
  have hEV : E ⊆ V := fun z hz ↦ ⟨hQ (hEQ hz), hends z hz⟩
  obtain ⟨g, hg, hgK, hgs⟩ := exists_coordChange_family hA (hφ_symm.mono inter_subset_left)
    (fun z (hz : z ∈ V) ↦ ⟨hφA (φ.map_target hz.1), hz.2⟩) he he_symm heK
  -- The band extension `g'`, equal to `g` on an open set `W ⊆ V` around the ends.
  obtain ⟨g', hg', hg'_symm, hg'K, hg'g⟩ :=
    Diffeomorph.exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends hKc hKp hVo hEV hgs hgK
  obtain ⟨W, hWo, hEW, hWg⟩ := mem_nhdsSet_iff_exists.1 (hg'g.and (hVo.mem_nhdsSet.2 hEV))
  -- The chart `e₀` over `φ.source`, twisted by `g' ∘ φ`.
  let e₁ := e₀.restrOpen φ.source φ.open_source
  have he₁base : e₁.baseSet = φ.source := by
    rw [Trivialization.restrOpen_baseSet, inter_eq_right.2 hφA]
  let G : B → K := fun x ↦ ⟨g' (φ x), hg'K _⟩
  have hφ₁ : ContMDiffOn (J.prod IZ) (𝓘(ℝ, ℝ × ℝ).prod IZ) ∞ (fun q : B × Z ↦ (φ q.1, q.2))
      (e₁.baseSet ×ˢ univ) :=
    (hφ.comp contMDiffOn_fst fun q hq ↦ he₁base ▸ hq.1).prodMk contMDiffOn_snd
  obtain ⟨e₂, he₂base, he₂apply, he₂, he₂_symm, he₂K⟩ := exists_trivialization_twist e₁
    (e₀.contMDiffOn_restrOpen _ he₀) (e₀.contMDiffOn_restrOpen_symm _ he₀_symm)
    ((hAK.coordChangeMem_trivAt b₀).restrOpen _) G (hg'.comp_contMDiffOn hφ₁)
    ((hg'_symm.comp_contMDiffOn hφ₁).congr fun q _ ↦ by
      simp only [G, Diffeomorph.inv_apply, comp_apply])
  rw [he₁base] at he₂base
  -- The two open sets to glue over.
  have hQW : IsClosed (φ.symm '' (Q \ W)) :=
    (((isCompact_Icc.prod isCompact_Icc).diff hWo).image_of_continuousOn
      (φ.continuousOn_symm.mono (sdiff_subset.trans hQ))).isClosed
  set U₁ := e.baseSet \ φ.symm '' (Q \ W)
  set U₂ := φ.symm '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∪ W)
  have hWV : W ⊆ V := fun z hz ↦ (hWg hz).2
  have hIQ : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Q :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU₂t : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∪ W ⊆ φ.target :=
    union_subset (hIQ.trans hQ) fun z hz ↦ (hWV hz).1
  have hU₁ : IsOpen U₁ := e.open_baseSet.sdiff hQW
  have hU₂ : IsOpen U₂ := φ.isOpen_image_symm_of_subset_target
    ((isOpen_Ioo.prod isOpen_Ioo).union hWo) hU₂t
  have hU₂e₂ : U₂ ⊆ e₂.baseSet := by
    rw [he₂base]
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hU₂t hz)
  -- Over `U₁ ∩ U₂` the base point reads in `W`, where `g' = g`, so `e₂` agrees with `e` there.
  have heq : EqOn e e₂ (p ⁻¹' (U₁ ∩ U₂)) := by
    rintro y ⟨⟨hye, hyQ⟩, z, hz, hzy⟩
    have hzW : z ∈ W := by
      by_contra hzW
      exact hyQ ⟨z, ⟨hIQ (hz.resolve_right hzW), hzW⟩, hzy⟩
    have hφy : φ (p y) = z := by rw [← hzy, φ.right_inv (hU₂t hz)]
    have hy₂ : y ∈ e₂.source := e₂.mem_source.2 (hU₂e₂ ⟨z, hz, hzy⟩)
    have hy₀ : p y ∈ e₁.baseSet := he₁base ▸ he₂base ▸ e₂.mem_source.1 hy₂
    rw [he₂apply y hy₂]
    refine Prod.ext (e.coe_fst' hye) ?_
    simp only [G]
    rw [hφy, (hWg hzW).1, hg _ (hWV hzW), hzy,
      ← Trivialization.coordChange_restrOpen_left e₀ φ.open_source e,
      Trivialization.coordChange_apply_snd _ _ hy₀]
  refine ⟨e.glueOfEqOn e₂ hU₁ hU₂ sdiff_subset hU₂e₂ heq, ?_,
    e.contMDiffOn_glueOfEqOn e₂ hU₁ hU₂ sdiff_subset hU₂e₂ heq he he₂,
    e.contMDiffOn_glueOfEqOn_symm e₂ hU₁ hU₂ sdiff_subset hU₂e₂ heq he_symm he₂_symm,
    heK.glueOfEqOn hU₁ hU₂ sdiff_subset hU₂e₂ heq he₂K⟩
  rw [Trivialization.glueOfEqOn_baseSet]
  rintro x (hx | ⟨z, ⟨hz₁, hz₂⟩, rfl⟩)
  · refine Or.inl ⟨hSe hx, ?_⟩
    rintro ⟨z, ⟨hzQ, hzW⟩, rfl⟩
    exact hzW (hEW ⟨by rcases hSQ z hzQ hx with h | h <;> simp [h], hzQ.2⟩)
  · refine Or.inr ⟨z, ?_, rfl⟩
    by_cases h : z.1 = -1 ∨ z.1 = 1
    · exact Or.inr (hEW ⟨by rcases h with h | h <;> simp [h], Ioo_subset_Icc_self hz₂⟩)
    · push Not at h
      exact Or.inl ⟨⟨lt_of_le_of_ne hz₁.1 h.1.symm, lt_of_le_of_ne hz₁.2 h.2⟩, hz₂⟩

/-- A chart `ψ` of `B` to the plane, followed by the rescaling `y ↦ (y 0 / a, y 1 / δ)` onto
`ℝ × ℝ`, is a chart with the same source, smooth with a smooth inverse when `ψ` is. -/
private theorem exists_rescaled_chart (ψ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source)
    (hψ_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ ψ.symm ψ.target) {a δ : ℝ}
    (ha : a ≠ 0) (hδ : δ ≠ 0) :
    ∃ φ : OpenPartialHomeomorph B (ℝ × ℝ), φ.source = ψ.source ∧
      (∀ q, q ∈ φ.target ↔ !₂[a * q.1, δ * q.2] ∈ ψ.target) ∧
      (∀ x, φ x = (ψ x 0 / a, ψ x 1 / δ)) ∧ (∀ q, φ.symm q = ψ.symm !₂[a * q.1, δ * q.2]) ∧
      ContMDiffOn J 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ φ.symm φ.target := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a⁻¹ (inv_ne_zero ha))).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ⁻¹ (inv_ne_zero hδ))))
  have hL (y : EuclideanSpace ℝ (Fin 2)) : L y = (y 0 / a, y 1 / δ) := by
    simp [L, div_eq_mul_inv]
  have hLs (q : ℝ × ℝ) : L.symm q = !₂[a * q.1, δ * q.2] := by
    ext i
    fin_cases i <;> simp [L, mul_comm]
  let φ := ψ.transHomeomorph L.toHomeomorph
  have hφ_apply (x : B) : φ x = L (ψ x) := by simp [φ]
  have hφ_symm_apply (q : ℝ × ℝ) : φ.symm q = ψ.symm (L.symm q) := by simp [φ]
  have hφ_source : φ.source = ψ.source := by simp [φ]
  have hφ_target : φ.target = L.symm ⁻¹' ψ.target := by simp [φ]
  refine ⟨φ, hφ_source, fun q ↦ by rw [hφ_target, mem_preimage, hLs], fun x ↦ by rw [hφ_apply, hL],
    fun q ↦ by rw [hφ_symm_apply, hLs], ?_, ?_⟩
  · exact (((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).contMDiff.comp_contMDiffOn hψ).congr
      fun x _ ↦ hφ_apply x).mono hφ_source.le
  · exact (hψ_symm.comp (L.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).contMDiff.contMDiffOn
      fun q hq ↦ by rwa [hφ_target] at hq).congr fun q _ ↦ hφ_symm_apply q

/-- One descending arc: the step `exists_trivialization_union_descendingArcs` for a single chart,
with a set `S` that need not be closed. The square of `exists_trivialization_union_square` is the
rectangle `[-√ε, √ε] × [-δ, δ]` in the coordinates of `ψ`, for a small `δ`. -/
private theorem exists_trivialization_union_descendingArc [T2Space B]
    (hA : A.IsContMDiff ∞ J IZ I) (hAK : A.HasStructureGroup K)
    (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    {S : Set B} (ψ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source)
    (hψ_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ ψ.symm ψ.target)
    {f : B → ℝ} {c ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hερ : ε < ρ ^ 2)
    (hρt : Metric.closedBall 0 ρ ⊆ ψ.target)
    (hfψ : ∀ x ∈ ψ.source, f x = c - ψ x 0 ^ 2 + ψ x 1 ^ 2)
    (hSf : ∀ x ∈ S, x ∈ ψ.source → f x ≤ c - ε) {b₀ : B}
    (hψA : ψ.source ⊆ (A.trivAt b₀).baseSet) (e : Trivialization Z p) (hSe : S ⊆ e.baseSet)
    (hends : ∀ x ∈ ψ.source, ‖ψ x‖ ^ 2 ≤ ε → ψ x 1 = 0 → f x ≤ c - ε → x ∈ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p,
      S ∪ (ψ.source ∩ ψ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0}) ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  have hnorm (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hball {y : EuclideanSpace ℝ (Fin 2)} (hy : y 0 ^ 2 + y 1 ^ 2 ≤ ρ ^ 2) : y ∈ ψ.target :=
    hρt <| mem_closedBall_zero_iff.2 <|
      (pow_le_pow_iff_left₀ (norm_nonneg y) hρ.le two_ne_zero).1 (by rw [hnorm]; exact hy)
  set a := √ε
  have ha : 0 < a := Real.sqrt_pos.2 hε
  have ha2 : a ^ 2 = ε := Real.sq_sqrt hε.le
  -- The chart points over `e.baseSet` form an open set `O` containing the ends `(±a, 0)` of the
  -- arc, so a ball of radius `r` around each end lies in `O`.
  set O := ψ.target ∩ ψ.symm ⁻¹' e.baseSet
  have hO : IsOpen O := ψ.isOpen_inter_preimage_symm e.open_baseSet
  have hwO (s : ℝ) (hs : s ^ 2 = 1) : !₂[s * a, 0] ∈ O := by
    have hw : !₂[s * a, 0] ∈ ψ.target := hball (by simp [mul_pow, hs, ha2, hερ.le])
    refine ⟨hw, hends _ (ψ.map_target hw) ?_ ?_ ?_⟩ <;>
      simp only [ψ.right_inv hw, hnorm, hfψ _ (ψ.map_target hw)] <;>
      simp [mul_pow, hs, ha2]
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.1 hO _ (hwO (-1) (by norm_num))
  obtain ⟨r₂, hr₂, hr₂O⟩ := Metric.isOpen_iff.1 hO _ (hwO 1 (by norm_num))
  -- The half-height `δ` of the rectangle.
  set δ := min (min r₁ r₂ / 2) √(ρ ^ 2 - ε)
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 (sub_pos.2 hερ))
  have hδr₁ : δ < r₁ := (min_le_left _ _).trans_lt (by linarith [min_le_left r₁ r₂])
  have hδr₂ : δ < r₂ := (min_le_left _ _).trans_lt (by linarith [min_le_right r₁ r₂])
  have hδ2 : δ ^ 2 ≤ ρ ^ 2 - ε := by
    calc δ ^ 2 ≤ √(ρ ^ 2 - ε) ^ 2 := pow_le_pow_left₀ hδ.le (min_le_right _ _) 2
      _ = ρ ^ 2 - ε := Real.sq_sqrt (sub_pos.2 hερ).le
  -- The chart `ψ` followed by the rescaling `y ↦ (y 0 / a, y 1 / δ)` onto `ℝ × ℝ`.
  obtain ⟨φ, hφ_source, hφ_target, hφ_apply, hφ_symm_apply, hφ, hφ_symm⟩ :=
    exists_rescaled_chart ψ hψ hψ_symm ha.ne' hδ.ne'
  have hLsq {q : ℝ × ℝ} (hq : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
      !₂[a * q.1, δ * q.2] ∈ ψ.target := by
    refine hball ?_
    have h1 : q.1 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.1)
    have h2 : q.2 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, ha2]
    nlinarith
  -- A point of the rectangle in `S` has `f ≤ c - ε`, so it lies on one of the ends.
  have hSQ : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, φ.symm q ∈ S → q.1 = -1 ∨ q.1 = 1 := by
    intro q hq hqS
    rw [hφ_symm_apply] at hqS
    have hqt := hLsq hq
    have hf := hSf _ hqS (ψ.map_target hqt)
    rw [hfψ _ (ψ.map_target hqt), ψ.right_inv hqt] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, ha2] at hf
    have h1 : q.1 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.1)
    have h : (q.1 + 1) * (q.1 - 1) = 0 := by nlinarith [sq_nonneg (δ * q.2)]
    rcases mul_eq_zero.1 h with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  -- The image of an end lies in a ball of radius `r₁` or `r₂` around an end of the arc.
  have hends' : ∀ q ∈ ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, φ.symm q ∈ e.baseSet := by
    intro q hq
    have hd : dist !₂[a * q.1, δ * q.2] !₂[q.1 * a, 0] ≤ δ := by
      rw [dist_eq_norm, ← abs_norm, ← Real.sqrt_sq_eq_abs, hnorm]
      refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
      have h2 : q.2 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.2)
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg δ]
    rw [hφ_symm_apply]
    rcases (hq.1 : q.1 = -1 ∨ q.1 = 1) with h | h <;> rw [h] at hd ⊢
    exacts [(hr₁O (Metric.mem_ball.2 (hd.trans_lt hδr₁))).2,
      (hr₂O (Metric.mem_ball.2 (hd.trans_lt hδr₂))).2]
  obtain ⟨e', he'S, he', he'_symm, he'K⟩ := exists_trivialization_union_square hA hAK hKc hKp φ
    hφ hφ_symm (fun q hq ↦ (hφ_target q).2 (hLsq hq)) (hφ_source ▸ hψA) hSQ e hSe hends' he
    he_symm heK
  refine ⟨e', fun x hx ↦ he'S ?_, he', he'_symm, he'K⟩
  rcases hx with hx | ⟨hxs, hx0, hx1⟩
  · exact Or.inl hx
  · refine Or.inr ⟨φ x, ⟨?_, ?_⟩, φ.left_inv (hφ_source ▸ hxs)⟩
    · rw [hφ_apply, mem_Icc, ← abs_le, abs_div, abs_of_pos ha, div_le_one ha]
      exact Real.abs_le_sqrt (by rw [hnorm] at hx0; nlinarith)
    · simp [hφ_apply, hx1]

/-- **The index-`1` step.** Let `p` have a smooth atlas `A` with compact fibre `Z` and structure
group `K`, a path-connected clopen set of diffeomorphisms of `Z` for the weak Whitney topology,
such as `SymplecticGeometry.diffPlus` for an oriented $S^2$-bundle. Let `f : B → ℝ` be a
function, `D k` sets, and `ψ i`, for finitely many `i`, charts of `B` onto open sets of
the plane, smooth with smooth inverses, with disjoint sources each disjoint from every `D k`
and inside the base set of a chart of `A`. Suppose that `f = c - y₀² + y₁²` in each chart
`ψ i`, whose target contains the closed ball of radius `ρ`, with `0 < ρ` and `0 < ε < ρ²`.
Then a trivialization of `p` over a set containing `{f ≤ c - ε} \ ⋃ k, D k`, smooth with a
smooth inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set that also contains each descending arc `{‖y‖² ≤ ε, y₁ = 0}` of the
charts `ψ i`, the cell of `TauCeti.exists_inter_sublevel_union_cells_deformation` of index
`1` in dimension `2`. -/
theorem exists_trivialization_union_descendingArcs [T2Space B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ} {ι' : Type*}
    {D : ι' → Set B} {ι : Type*} [Finite ι]
    (ψ : ι → OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ∀ i, ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (ψ i) (ψ i).source)
    (hψ_symm : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ (ψ i).symm (ψ i).target)
    (hψd : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hDψ : ∀ k i, Disjoint (D k) (ψ i).source) {c ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hερ : ε < ρ ^ 2) (hρt : ∀ i, Metric.closedBall 0 ρ ⊆ (ψ i).target)
    (hfψ : ∀ i, ∀ x ∈ (ψ i).source, f x = c - ψ i x 0 ^ 2 + ψ i x 1 ^ 2) {b : ι → B}
    (hψA : ∀ i, (ψ i).source ⊆ (A.trivAt (b i)).baseSet) (e : Trivialization Z p)
    (hSe : f ⁻¹' Iic (c - ε) \ ⋃ k, D k ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : e.CoordChangeMem A K) :
    ∃ e' : Trivialization Z p, (f ⁻¹' Iic (c - ε) \ ⋃ k, D k) ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0} ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K := by
  classical
  have := Fintype.ofFinite ι
  set S := f ⁻¹' Iic (c - ε) \ ⋃ k, D k
  set arc : ι → Set B := fun i ↦ (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0}
  -- Add the arcs one at a time.
  suffices h : ∀ s : Finset ι, ∃ e' : Trivialization Z p, S ∪ ⋃ i ∈ s, arc i ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      e'.CoordChangeMem A K by
    obtain ⟨e', h₁, h₂⟩ := h Finset.univ
    exact ⟨e', fun x hx ↦ h₁ (by simpa using hx), h₂⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simpa using hSe, he, he_symm, heK⟩
  | @insert j s hj ih =>
    obtain ⟨e₁, h₁, he₁, he₁_symm, he₁K⟩ := ih
    -- A point of `S` or of an earlier arc in the source of `ψ j` lies in `S`.
    have hSf : ∀ x ∈ S ∪ ⋃ i ∈ s, arc i, x ∈ (ψ j).source → f x ≤ c - ε := by
      rintro x (hx | hx) hxj
      · exact hx.1
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact ((hψd fun h : i = j ↦ hj (h ▸ hi)).ne_of_mem hxi.1 hxj rfl).elim
    have hends : ∀ x ∈ (ψ j).source, ‖ψ j x‖ ^ 2 ≤ ε → ψ j x 1 = 0 → f x ≤ c - ε →
        x ∈ e₁.baseSet := fun x hxj _ _ hfx ↦
      h₁ (Or.inl ⟨hfx, by simpa using fun k hk ↦ (hDψ k j).ne_of_mem hk hxj rfl⟩)
    obtain ⟨e₂, h₂, he₂⟩ := exists_trivialization_union_descendingArc hA hAK hKc hKp (ψ j)
      (hψ j) (hψ_symm j) hε hρ hερ (hρt j) (hfψ j) hSf (hψA j) e₁ h₁ hends he₁ he₁_symm he₁K
    refine ⟨e₂, fun x hx ↦ h₂ ?_, he₂⟩
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx ⊢
    tauto

end Arc

end SymplecticGeometry

end
