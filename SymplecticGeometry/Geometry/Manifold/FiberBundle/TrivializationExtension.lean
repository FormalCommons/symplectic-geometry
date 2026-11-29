/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.IsManifold.ChartBall
public import TauCeti.Geometry.Diffeomorphism.Topology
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
* A family `g : B → K` that is smooth only over a set `U` can be cut down near a point `q`: if a
  chart ball about `q` of radius `2 * r` lies in `U`, composing `g` with the smooth map of `B`
  into that ball from `exists_contMDiff_eqOn_id_chartBall`, and multiplying by `(g q)⁻¹`, gives a
  family smooth on all of `B` that is `g x * (g q)⁻¹` on the ball of radius `r` and the identity
  outside the ball of radius `2 * r`.

These are the steps of a handle induction at the cells of index `0` and, on a surface, of
index `1`, as in `SymplecticGeometry.exists_trivialization_union_descendingArcs`.

## Main results

* `SymplecticGeometry.exists_trivialization_twist`: twisting a trivialization by a smooth family
  of elements of the structure group.
* `SymplecticGeometry.exists_trivialization_insert`,
  `SymplecticGeometry.exists_trivialization_union_of_finite`: adding one point, or finitely many,
  to the base set of such a trivialization over a neighbourhood of a closed set.
* `SymplecticGeometry.exists_trivialization_union_square`: adding the square of a chart that
  meets the set only in two opposite sides.
* `SymplecticGeometry.exists_contMDiff_family_eqOn_mul_inv_chartBall`: cutting a family in the
  structure group, smooth over a set containing a chart ball, down to that ball.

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

section ChartBall

variable [FiniteDimensional ℝ F] [T2Space B] [IsManifold J ∞ B]

/-- **Cutting a family in the structure group down to a chart ball.** Let `g : B → K` be a family
such that `(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are smooth on `U ×ˢ univ`, and let the ball of
radius `2 * r > 0` about the chart point of `q` lie in the target of `extChartAt J q`, with
`chartBall J q (2 * r) ⊆ U`. Then there is a family `g' : B → K` with `(x, v) ↦ g' x v` and
`(x, v) ↦ (g' x)⁻¹ v` smooth on all of `B × Z`, equal to `g x * (g q)⁻¹` on `chartBall J q r` and
to `1` outside `chartBall J q (2 * r)`. -/
theorem exists_contMDiff_family_eqOn_mul_inv_chartBall {U : Set B} (g : B → K)
    (hg : ContMDiffOn (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) x.2) (U ×ˢ univ))
    (hg_inv : ContMDiffOn (J.prod IZ) IZ ∞
      (fun x : B × Z ↦ (g x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ x.2) (U ×ˢ univ))
    {q : B} {r : ℝ} (hr : 0 < r)
    (h2r : Metric.ball (extChartAt J q q) (2 * r) ⊆ (extChartAt J q).target)
    (hU : (chartBall J q (2 * r) : Set B) ⊆ U) :
    ∃ g' : B → K,
      ContMDiff (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g' x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) x.2) ∧
      ContMDiff (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g' x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ x.2) ∧
      EqOn g' (fun x ↦ g x * (g q)⁻¹) (chartBall J q r) ∧
      ∀ x ∉ chartBall J q (2 * r), g' x = 1 := by
  obtain ⟨ρ, hρ, hρr, hρ2r, hρmem⟩ := exists_contMDiff_eqOn_id_chartBall (n := ⊤) hr h2r
  have hρU (x : B × Z) : (ρ x.1, x.2) ∈ U ×ˢ (univ : Set Z) := ⟨hU (hρmem x.1), mem_univ _⟩
  refine ⟨fun x ↦ g (ρ x) * (g q)⁻¹, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- `g' x v = g (ρ x) ((g q)⁻¹ v)`.
    exact hg.comp_contMDiff ((hρ.comp contMDiff_fst).prodMk
      (((g q : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹).contMDiff.comp contMDiff_snd)) fun x ↦ hρU _
  · -- `(g' x)⁻¹ v = g q ((g (ρ x))⁻¹ v)`.
    refine ((g q : Z ≃ₘ⟮IZ, IZ⟯ Z).contMDiff.comp (hg_inv.comp_contMDiff
      ((hρ.comp contMDiff_fst).prodMk contMDiff_snd) hρU)).congr fun x ↦ ?_
    simp [Diffeomorph.mul_apply, Diffeomorph.inv_apply]
  · simp [hρr hx]
  · simp [hρ2r x hx]

end ChartBall

end SymplecticGeometry

end
