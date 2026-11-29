/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Diffeomorphism.Topology
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Real
import SymplecticGeometry.Geometry.Diffeomorphism.SmoothFamily
import SymplecticGeometry.Geometry.Diffeomorphism.Smoothing
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Extending trivializations compatible with a structure group

Let `p : M → B` be a map with a smooth atlas `A` (`TauCeti.MapFiber.Atlas`) whose fibre is a
manifold `Z`, and `K` a subgroup of the diffeomorphisms of `Z` that is a structure group of `A`.
This file is about trivializations `e` of `p` over open subsets of `B` that are smooth on their
source, have a smooth inverse on their target, and whose coordinate changes with the charts of
`A` lie in `K` (`Bundle.Trivialization.CoordChangeMem`), which together are
`Bundle.Trivialization.IsContMDiffCoordChangeMem`. It changes such a trivialization over its base
set, and enlarges its base set, keeping the three properties.

* A family `g : B → K` that depends smoothly on the base point twists `e`: the fibre coordinate
  `v` of `e` over `x` becomes `g x v`. The twisted trivialization is
  `Bundle.Trivialization.transFiberwiseHomeomorph`, and its coordinate changes with `A` are
  those of `e` composed with `(g x)⁻¹`.
* If the base set contains a closed set `S`, it can be made to contain any finitely many more
  points as well. For a point `x ∉ S`, a closed neighbourhood `C` of `x` that misses `S` and lies
  in the base set of `A.trivAt x` lets one glue `e` over `Cᶜ` to the chart over `interior C`
  with `Bundle.Trivialization.glueOfEqOn`; the two sets are disjoint, so there is nothing to
  check on the overlap.
* If `K` is clopen and path connected for the weak Whitney topology, the base set can be made
  to contain the square `[-1, 1] × (-1, 1)` of a chart `φ` of `B` to `ℝ × ℝ` whose source lies in
  the base set of a chart `e₀` of `A`, as long as the set `S` already covered meets the square
  only in its two sides `{±1} × [-1, 1]`, which lie in the base set of `e`. Near the sides the
  coordinate change from `e₀` to `e` is a smooth family of elements of `K`;
  `Diffeomorph.exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends` extends it to the whole plane,
  and twisting `e₀` by that extension gives a trivialization that agrees with `e` near the sides,
  so the two glue.
* For any `K`, a chart `A.trivAt b` glues to `e` over a compact set `C` of its base set that
  meets a closed set `S ⊆ e.baseSet` in finitely many points, provided that for any two of these
  points `q, q'` the element `(g q')⁻¹ * g q` of `K`, `g` being the coordinate change from the
  chart to `e`, is the final map of a diffeotopy in `K`. Around each point `q` the coordinate
  change is cut down to a chart ball (`Diffeomorph.exists_contMDiff_family_eqOn_mul_inv_chartBall`),
  and the constants `g q` on disjoint closed neighbourhoods are joined into one smooth family
  through the diffeotopies
  (`TauCeti.Diffeotopy.exists_contMDiff_family_eqOn_final_of_pairwise_disjoint`). Twisting the
  chart by the product of these families gives a trivialization equal to `e` on a neighbourhood
  `N` of the finitely many points, and two trivializations that agree over such an `N` glue
  over open sets that meet only in `N`.

The first three are the steps of a handle induction at the cells of index `0` and, on a surface,
of index `1`, as in `SymplecticGeometry.exists_trivialization_union_descendingArcs`.

## Main results

* `SymplecticGeometry.exists_trivialization_twist`: twisting a trivialization by a smooth family
  of elements of the structure group.
* `SymplecticGeometry.exists_trivialization_insert`,
  `SymplecticGeometry.exists_trivialization_union_of_finite`: adding one point, or finitely many,
  to the base set of such a trivialization over a neighbourhood of a closed set.
* `SymplecticGeometry.exists_trivialization_union_square`: adding the square of a chart that
  meets the set only in two opposite sides.
* `SymplecticGeometry.exists_trivialization_union_of_eqOn`: gluing two such trivializations
  over a closed set and a compact set when they agree over an open set containing the
  intersection.
* `SymplecticGeometry.exists_trivialization_union_of_inter_finite`: gluing a chart of `A` to
  such a trivialization along a compact set that meets the covered closed set in finitely many
  points.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3.
* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §2 (coordinate
  bundles with a structure group).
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

/-- **Twisting a trivialization by a family in the structure group.** Let `e` be a trivialization
of `p` that is smooth on its source, with a smooth inverse on its target, and whose coordinate
changes with the charts of `A` lie in a subgroup `K` of the diffeomorphisms of `Z`. Let
`g : B → K` be a family such that `(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are smooth on
`e.baseSet ×ˢ univ`. Then the trivialization `y ↦ (p y, g (p y) (e y).2)`, over the base set of
`e`, has the same three properties. -/
theorem exists_trivialization_twist (e : Trivialization Z p)
    (he : e.IsContMDiffCoordChangeMem I J A K) (g : B → K)
    (hg : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2)
      (e.baseSet ×ˢ univ))
    (hg_inv : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ q.2)
      (e.baseSet ×ˢ univ)) :
    ∃ e' : Trivialization Z p, e'.baseSet = e.baseSet ∧
      (∀ y ∈ e'.source, e' y = (p y, (g (p y) : Z ≃ₘ⟮IZ, IZ⟯ Z) (e y).2)) ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  let U : TopologicalSpace.Opens B := e.baseSetOpens
  have hU : (U : Set B) ⊆ e.baseSet := e.coe_baseSetOpens.subset
  have hincl : ContMDiff (J.prod IZ) (J.prod IZ) ∞ fun q : U × Z ↦ ((q.1 : B), q.2) :=
    contMDiff_subtypeVal.prodMap contMDiff_id
  have hgU := hg.comp_contMDiff hincl fun q ↦ ⟨hU q.1.property, mem_univ _⟩
  have hgU' := hg_inv.comp_contMDiff hincl fun q ↦ ⟨hU q.1.property, mem_univ _⟩
  -- `Ψ (x, v) = (x, (g x)⁻¹ v)` on `U × Z`; the twisted trivialization is `e` followed by `Ψ⁻¹`.
  let Ψ : U × Z ≃ₜ U × Z :=
    { toEquiv := (Equiv.refl U).prodShear fun x ↦ ((g x : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹).toEquiv
      continuous_toFun := continuous_fst.prodMk hgU'.continuous
      continuous_invFun := continuous_fst.prodMk hgU.continuous }
  have hΨ (q : U × Z) : Ψ q = (q.1, (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ q.2) := rfl
  have hΨ_symm (q : U × Z) : Ψ.symm q = (q.1, (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2) := rfl
  refine ⟨e.transFiberwiseHomeomorph hU Ψ.symm (Homeomorph.fst_symm_apply_of_apply_eq_prodMk hΨ),
    (e.transFiberwiseHomeomorph_baseSet hU _ _).trans e.coe_baseSetOpens, fun y hy ↦ ?_,
    he.transFiberwiseHomeomorph hU (χ := fun x ↦ (g x)⁻¹) hΨ
      (contMDiff_fst.prodMk hgU' |>.congr fun q ↦ hΨ q)
      (contMDiff_fst.prodMk hgU |>.congr fun q ↦ hΨ_symm q)⟩
  rw [Trivialization.transFiberwiseHomeomorph_source] at hy
  rw [Trivialization.transFiberwiseHomeomorph_apply e hU _ _ hy, hΨ_symm]

section Points

/-- **Adding a point to the base set of a trivialization.** Let `p` have a smooth atlas `A` with
structure group `K`, over a regular space `B`, and let `e` be a trivialization of `p` over a set
containing a closed set `S`, smooth with a smooth inverse and with coordinate changes with the
charts of `A` in `K`. Then for every point `x` there is a trivialization with the same properties
over a set containing `S` and `x`. -/
theorem exists_trivialization_insert [RegularSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) {S : Set B} (hS : IsClosed S) (x : B) (e : Trivialization Z p)
    (hSe : S ⊆ e.baseSet) (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, insert x S ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  by_cases hx : x ∈ S
  · exact ⟨e, by rwa [insert_eq_of_mem hx], he⟩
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
    he.glueOfEqOn hU hU' inter_subset_left inter_subset_left heq
      (hA.isContMDiffCoordChangeMem_trivAt hAK x)⟩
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
    (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, S ∪ T ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨e, by rwa [union_empty], he⟩
  | @insert x T _ hT ih =>
    obtain ⟨e₁, h₁, he₁⟩ := ih
    -- In a regular space the closure of the finite set `T` stays in the open set `e₁.baseSet`.
    have h₁' : S ∪ closure T ⊆ e₁.baseSet := union_subset (subset_union_left.trans h₁)
      (hT.isCompact.closure_subset_of_isOpen e₁.open_baseSet (subset_union_right.trans h₁))
    obtain ⟨e₂, h₂, he₂⟩ :=
      exists_trivialization_insert hA hAK (hS.union isClosed_closure) x e₁ h₁' he₁
    refine ⟨e₂, ?_, he₂⟩
    rw [union_insert]
    exact (insert_subset_insert (union_subset_union_right S subset_closure)).trans h₂

end Points

section InterFinite

/-- **Gluing two trivializations that agree near the overlap.** Let `e` and `e₁` be
trivializations of `p` over a regular space `B`, smooth with smooth inverses and with coordinate
changes with the charts of `A` in `K`. Let `S ⊆ e.baseSet` be closed and `C ⊆ e₁.baseSet` compact,
and suppose that `e` and `e₁` agree over an open set `N` containing `S ∩ C`. Then some
trivialization with the same properties has a base set containing `S ∪ C`. -/
theorem exists_trivialization_union_of_eqOn [RegularSpace B] {S C N : Set B} (hS : IsClosed S)
    (hC : IsCompact C) (hN : IsOpen N) (hSCN : S ∩ C ⊆ N) {e e₁ : Trivialization Z p}
    (hSe : S ⊆ e.baseSet) (hCe₁ : C ⊆ e₁.baseSet) (heq : EqOn e e₁ (p ⁻¹' N))
    (he : e.IsContMDiffCoordChangeMem I J A K) (he₁ : e₁.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, S ∪ C ⊆ e'.baseSet ∧ e'.IsContMDiffCoordChangeMem I J A K := by
  -- Disjoint open sets `P ⊇ C` and `Q ⊇ S \ N`; the two base sets cut down to `Q ∪ N` and
  -- `P ∪ N` meet only in `N`.
  obtain ⟨P, Q, hP, hQ, hCP, hSQ, hPQ⟩ := SeparatedNhds.of_isCompact_isClosed hC (hS.sdiff hN)
    (disjoint_left.2 fun x hxC hxS ↦ hxS.2 (hSCN ⟨hxS.1, hxC⟩))
  have hU₁ : IsOpen (e.baseSet ∩ (Q ∪ N)) := e.open_baseSet.inter (hQ.union hN)
  have hU₂ : IsOpen (e₁.baseSet ∩ (P ∪ N)) := e₁.open_baseSet.inter (hP.union hN)
  have heq' : EqOn e e₁ (p ⁻¹' ((e.baseSet ∩ (Q ∪ N)) ∩ (e₁.baseSet ∩ (P ∪ N)))) := by
    rintro y ⟨⟨-, hyQ | hyN⟩, -, hyP | hyN'⟩
    · exact (disjoint_left.1 hPQ hyP hyQ).elim
    · exact heq hyN'
    · exact heq hyN
    · exact heq hyN
  refine ⟨e.glueOfEqOn e₁ hU₁ hU₂ inter_subset_left inter_subset_left heq', ?_,
    he.glueOfEqOn hU₁ hU₂ inter_subset_left inter_subset_left heq' he₁⟩
  rw [Trivialization.glueOfEqOn_baseSet]
  rintro x (hx | hx)
  · refine Or.inl ⟨hSe hx, ?_⟩
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl (hSQ ⟨hx, hxN⟩)
  · exact Or.inr ⟨hCe₁ hx, Or.inl (hCP hx)⟩

/-- **Gluing a chart to a trivialization along finitely many points.** Let `p` have a smooth atlas
`A` with structure group `K`, over a Hausdorff, σ-compact, finite-dimensional manifold `B` without
boundary. Let `e` be a trivialization of `p`, smooth with a smooth inverse and with coordinate
changes with the charts of `A` in `K`, whose base set contains a closed set `S`. Let `C` be a
compact set in the base set of the chart `A.trivAt b` with `S ∩ C` finite, and let `g : B → K`
agree on `S ∩ C` with the coordinate changes from `A.trivAt b` to `e`. Suppose that for all
`q, q' ∈ S ∩ C` the diffeomorphism `(g q')⁻¹ * g q` is the final map of a diffeotopy whose time
slices lie in `K`. Then some trivialization with the same three properties has a base set
containing `S ∪ C`. -/
theorem exists_trivialization_union_of_inter_finite [T2Space B] [FiniteDimensional ℝ F]
    [J.Boundaryless] [IsManifold J ∞ B] [SigmaCompactSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) {S C : Set B} (hS : IsClosed S) (hC : IsCompact C) {b : B}
    (hCb : C ⊆ (A.trivAt b).baseSet) (hSC : (S ∩ C).Finite) (e : Trivialization Z p)
    (hSe : S ⊆ e.baseSet) (he : e.IsContMDiffCoordChangeMem I J A K) (g : B → K)
    (hg : ∀ x ∈ S ∩ C, ⇑(g x : Z ≃ₘ⟮IZ, IZ⟯ Z) = (A.trivAt b).coordChange e x)
    (hΘ : ∀ q ∈ S ∩ C, ∀ q' ∈ S ∩ C, ∃ Θ : TauCeti.Diffeotopy IZ ∞ Z,
      (∀ t, Θ.timeSlice t ∈ K) ∧ Θ.final = ((g q')⁻¹ * g q : K)) :
    ∃ e' : Trivialization Z p, S ∪ C ⊆ e'.baseSet ∧ e'.IsContMDiffCoordChangeMem I J A K := by
  classical
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G B
  set e₀ := A.trivAt b
  have he₀ := hA.isContMDiffCoordChangeMem_trivAt hAK b
  set T := S ∩ C
  have := hSC.to_subtype
  rcases T.eq_empty_or_nonempty with hT | ⟨q₀, hq₀⟩
  · exact exists_trivialization_union_of_eqOn hS hC isOpen_empty hT.le hSe hCb
      (fun _ h ↦ h.elim) he he₀
  -- The coordinate change from `e₀` to `e`, a smooth family `k` in `K` equal to `g` on `T`.
  obtain ⟨k, hk, hks, hks'⟩ := he₀.exists_coe_eq_coordChange_contMDiffOn he
  have hTU : T ⊆ e₀.baseSet ∩ e.baseSet := fun x hx ↦ ⟨hCb hx.2, hSe hx.1⟩
  have hkg (x : B) (hx : x ∈ T) : k x = g x :=
    Subtype.ext <| DFunLike.coe_injective ((hk x (hTU hx)).1.trans (hg x hx).symm)
  -- Around each `q ∈ T`, a closed neighbourhood `D q` in both base sets, the `D q` pairwise
  -- disjoint, and a radius `r q` with `chartBall J q (2 * r q) ⊆ D q`.
  obtain ⟨U, hU, hUd⟩ := hSC.t2_separation
  have key (q : T) : ∃ D : Set B, IsClosed D ∧ D ⊆ U q ∩ (e₀.baseSet ∩ e.baseSet) ∧
      ∃ r > 0, Metric.ball (extChartAt J (q : B) q) (2 * r) ⊆ (extChartAt J (q : B)).target ∧
        (chartBall J (q : B) (2 * r) : Set B) ⊆ D := by
    obtain ⟨D, hDq, hD, hDU⟩ := exists_mem_nhds_isClosed_subset <|
      ((hU q).2.inter (e₀.open_baseSet.inter e.open_baseSet)).mem_nhds ⟨(hU q).1, hTU q.property⟩
    obtain ⟨r, hr, hrt, hrD⟩ := exists_chartBall_subset J hDq
    refine ⟨D, hD, hDU, r / 2, by positivity, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ two_ne_zero]
    · simpa [J.range_eq_univ] using hrt
    · exact hrD
  choose D hD hDU r hr h2r hrD using key
  have hDd : Pairwise fun q q' : T ↦ Disjoint (D q) (D q') := fun q q' hqq' ↦
    (hUd q.property q'.property (Subtype.coe_ne_coe.2 hqq')).mono ((hDU q).trans inter_subset_left)
      ((hDU q').trans inter_subset_left)
  have hrD' (q : T) : (chartBall J (q : B) (r q) : Set B) ⊆ D q := fun x hx ↦ hrD q <|
    (mem_chartBall_iff J).2 ⟨((mem_chartBall_iff J).1 hx).1,
      Metric.ball_subset_ball (by linarith [hr q]) ((mem_chartBall_iff J).1 hx).2⟩
  -- The families `c q`, equal to `k x * (k q)⁻¹` on `chartBall J q (r q)` and to `1` outside
  -- `chartBall J q (2 * r q)`.
  have cut (q : T) := Diffeomorph.exists_contMDiff_family_eqOn_mul_inv_chartBall k hks hks'
    (hr q) (h2r q) ((hrD q).trans ((hDU q).trans inter_subset_right))
  choose c hc hc' hcq hc1 using cut
  -- A family `ψ` equal to `(g q₀)⁻¹ * g q` on each `D q`.
  choose Θ hΘK hΘf using fun q : T ↦ hΘ q q.property q₀ hq₀
  obtain ⟨ψ, hψ, hψ', hψf⟩ :=
    TauCeti.Diffeotopy.exists_contMDiff_family_eqOn_final_of_pairwise_disjoint (IN := J) K Θ hΘK
      hD hDd
  -- The twisting family `G x = (∏ q, c q x) * (g q₀ * ψ x)`.
  have := Fintype.ofFinite T
  let l := (Finset.univ : Finset T).toList
  let G : B → K := fun x ↦ (l.map (c · x)).prod * (g q₀ * ψ x)
  -- `G` and its pointwise inverse, as products of jointly smooth families of diffeomorphisms.
  let P : B → Z ≃ₘ⟮IZ, IZ⟯ Z := fun x ↦ (l.map fun q ↦ (c q x : Z ≃ₘ⟮IZ, IZ⟯ Z)).prod
  let P' : B → Z ≃ₘ⟮IZ, IZ⟯ Z := fun x ↦ (l.map fun q ↦ (c q x : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹).reverse.prod
  let R : B → Z ≃ₘ⟮IZ, IZ⟯ Z := fun x ↦ (g q₀ : Z ≃ₘ⟮IZ, IZ⟯ Z) * ψ x
  let R' : B → Z ≃ₘ⟮IZ, IZ⟯ Z := fun x ↦ (ψ x : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ * (g q₀ : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹
  have hcoe (x : B) : (G x : Z ≃ₘ⟮IZ, IZ⟯ Z) = P x * R x := by
    simp [G, P, R, List.map_map, Function.comp_def]
  have hcoe' (x : B) : ((G x)⁻¹ : Z ≃ₘ⟮IZ, IZ⟯ Z) = R' x * P' x := by
    simp only [hcoe, P, P', R, R', mul_inv_rev, List.prod_inv_reverse, List.map_map,
      Function.comp_def]
  have hconst (h : Z ≃ₘ⟮IZ, IZ⟯ Z) :
      ContMDiff (J.prod IZ) IZ ∞ fun x : B × Z ↦ (fun _ : B ↦ h) x.1 x.2 :=
    h.contMDiff.comp contMDiff_snd
  have hP : ContMDiff (J.prod IZ) IZ ∞ fun x : B × Z ↦ P x.1 x.2 :=
    (Diffeomorph.contMDiff_list_prod_apply (l.map fun q x ↦ (c q x : Z ≃ₘ⟮IZ, IZ⟯ Z))
      fun _ hf ↦ by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf; exact hc q).congr fun x ↦ by
        simp [P, List.map_map, Function.comp_def]
  have hP' : ContMDiff (J.prod IZ) IZ ∞ fun x : B × Z ↦ P' x.1 x.2 :=
    (Diffeomorph.contMDiff_list_prod_apply (l.map fun q x ↦ (c q x : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹).reverse
      fun _ hf ↦ by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hf); exact hc' q).congr fun x ↦ by
        simp [P', List.map_map, List.map_reverse, Function.comp_def]
  have hG : ContMDiff (J.prod IZ) IZ ∞ fun x : B × Z ↦ (G x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) x.2 :=
    (Diffeomorph.contMDiff_mul_apply hP (Diffeomorph.contMDiff_mul_apply
      (f := fun _ ↦ (g q₀ : Z ≃ₘ⟮IZ, IZ⟯ Z)) (g := fun x ↦ (ψ x : Z ≃ₘ⟮IZ, IZ⟯ Z)) (hconst _)
      hψ)).congr fun x ↦ by rw [hcoe]
  have hG' : ContMDiff (J.prod IZ) IZ ∞ fun x : B × Z ↦ (G x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ x.2 :=
    (Diffeomorph.contMDiff_mul_apply (Diffeomorph.contMDiff_mul_apply
      (f := fun x ↦ (ψ x : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹) (g := fun _ ↦ (g q₀ : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹) hψ'
      (hconst _)) hP').congr fun x ↦ by rw [hcoe']
  -- On `chartBall J q (r q)` the twisting family is the coordinate change `k`.
  have hGk (q : T) (x : B) (hx : x ∈ chartBall J (q : B) (r q)) : G x = k x := by
    have hprod : (l.map (c · x)).prod = c q x ^ 1 := by
      refine (List.prod_map_eq_pow_single q _ fun q' hq' _ ↦ hc1 q' x fun hx' ↦ ?_).trans ?_
      · exact disjoint_left.1 (hDd hq'.symm) (hrD' q hx) (hrD q' hx')
      · exact congrArg _ (@List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _
          (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ q)))
    have hψx : ψ x = (g q₀)⁻¹ * g q :=
      Subtype.ext ((hψf q (hrD' q hx)).trans (hΘf q))
    simp only [G, hprod, pow_one, hcq q hx, hψx, ← hkg q q.property]
    group
  -- Twisting `e₀` by `G` gives a trivialization that agrees with `e` near `T`.
  obtain ⟨e₁, he₁base, he₁apply, he₁⟩ :=
    exists_trivialization_twist e₀ he₀ G hG.contMDiffOn hG'.contMDiffOn
  set N := ⋃ q : T, (chartBall J (q : B) (r q) : Set B)
  have hN : IsOpen N := isOpen_iUnion fun q ↦ (chartBall J (q : B) (r q)).isOpen
  have hTN : T ⊆ N := fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, mem_chartBall_self J q (hr _)⟩
  have heq : EqOn e e₁ (p ⁻¹' N) := by
    intro y hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 hy
    have hy' := (hDU q).trans inter_subset_right (hrD' q hq)
    have hy₁ : y ∈ e₁.source := e₁.mem_source.2 (he₁base ▸ hy'.1)
    rw [he₁apply y hy₁, hGk q _ hq, (hk _ hy').1, Trivialization.coordChange_apply_snd _ _ hy'.1]
    exact Prod.ext (e.coe_fst' hy'.2) rfl
  exact exists_trivialization_union_of_eqOn hS hC hN hTN hSe (he₁base ▸ hCb) heq he he₁

end InterFinite

section Square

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
    (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, S ∪ φ.symm '' (Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  classical
  set Q := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  set E := ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
  set e₀ := A.trivAt b₀
  have hEQ : E ⊆ Q := fun z hz ↦ ⟨by rcases hz.1 with h | h <;> rw [h] <;> norm_num, hz.2⟩
  -- The chart points over `e.baseSet`, where the coordinate change from `e₀` to `e` is defined.
  set V : Set (ℝ × ℝ) := φ.target ∩ φ.symm ⁻¹' e.baseSet
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm e.open_baseSet
  have hEV : E ⊆ V := fun z hz ↦ ⟨hQ (hEQ hz), hends z hz⟩
  -- The coordinate change from `e₀` to `e`, read in the chart `φ` as a smooth family in `K`.
  obtain ⟨k, hk, hks, -⟩ :=
    (hA.isContMDiffCoordChangeMem_trivAt hAK b₀).exists_coe_eq_coordChange_contMDiffOn he
  have hφV : MapsTo φ.symm V (e₀.baseSet ∩ e.baseSet) :=
    fun z hz ↦ ⟨hφA (φ.map_target hz.1), hz.2⟩
  set g : ℝ × ℝ → Z ≃ₘ⟮IZ, IZ⟯ Z := fun z ↦ k (φ.symm z)
  have hg (z : ℝ × ℝ) (hz : z ∈ V) : ⇑(g z) = e₀.coordChange e (φ.symm z) := (hk _ (hφV hz)).1
  have hgK : MapsTo g V K := fun z _ ↦ (k (φ.symm z)).property
  have hgs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod IZ) IZ ∞ (fun q : (ℝ × ℝ) × Z ↦ g q.1 q.2)
      (V ×ˢ univ) :=
    hks.comp (((hφ_symm.mono inter_subset_left).comp contMDiffOn_fst
      fun q (hq : q ∈ V ×ˢ univ) ↦ hq.1).prodMk contMDiffOn_snd)
      fun q hq ↦ ⟨hφV hq.1, mem_univ _⟩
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
  obtain ⟨e₂, he₂base, he₂apply, he₂⟩ := exists_trivialization_twist e₁
    ((hA.isContMDiffCoordChangeMem_trivAt hAK b₀).restrOpen _) G (hg'.comp_contMDiffOn hφ₁)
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
    he.glueOfEqOn hU₁ hU₂ sdiff_subset hU₂e₂ heq he₂⟩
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


end Square

end SymplecticGeometry

end
