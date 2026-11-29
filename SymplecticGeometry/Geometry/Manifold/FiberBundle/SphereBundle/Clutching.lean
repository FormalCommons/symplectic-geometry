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
old trivialization restricted to the complement of `C` and the chart restricted to the interior
of `C` have disjoint base sets, and `Bundle.Trivialization.disjointUnion` glues them. This is the
step of the handle induction at the local minima (Milnor's cell of index `0`): the sublevel set
`{f ≤ c - ε} \ ⋃ i, D i` is closed and does not contain the minima of `f` at level `c`.

## Main results

* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.
* `SymplecticGeometry.exists_trivialization_twist`: twisting a trivialization by a smooth family
  of elements of the structure group.
* `SymplecticGeometry.exists_trivialization_insert`,
  `SymplecticGeometry.exists_trivialization_union_of_finite`: adding one point, or finitely many,
  to the base set of such a trivialization over a neighbourhood of a closed set; the index-`0`
  step.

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
    (heK : ∀ y, ∀ x ∈ e.baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt y) x)
    (g : B → K)
    (hg : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2)
      (e.baseSet ×ˢ univ))
    (hg_inv : ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ q.2)
      (e.baseSet ×ˢ univ)) :
    ∃ e' : Trivialization Z p, e'.baseSet = e.baseSet ∧
      (∀ y ∈ e'.source, e' y = (p y, (g (p y) : Z ≃ₘ⟮IZ, IZ⟯ Z) (e y).2)) ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ y, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt y).baseSet →
        ∃ k ∈ K, ⇑k = e'.coordChange (A.trivAt y) x := by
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
    fun y x hx hy ↦ ?_⟩
  · rw [Trivialization.transFiberwiseHomeomorph_source] at hy
    rw [Trivialization.transFiberwiseHomeomorph_apply e hU Φ hΦ1 hy, hΦ]
  · rw [Trivialization.transFiberwiseHomeomorph_baseSet] at hx
    obtain ⟨k, hk, hk'⟩ := heK y x (hU hx) hy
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
  let e₁ := e.restrOpen Cᶜ hC.isOpen_compl
  let e₂ := (A.trivAt x).restrOpen (interior C) isOpen_interior
  have hdisj : Disjoint e₁.baseSet e₂.baseSet := by
    rw [Trivialization.restrOpen_baseSet, Trivialization.restrOpen_baseSet]
    exact (disjoint_compl_left.mono_right interior_subset).mono inter_subset_right
      inter_subset_right
  refine ⟨e₁.disjointUnion e₂ hdisj, ?_,
    e₁.contMDiffOn_disjointUnion e₂ hdisj (e.contMDiffOn_restrOpen _ he)
      ((A.trivAt x).contMDiffOn_restrOpen _ (hA.contMDiffOn_trivAt x)),
    e₁.contMDiffOn_disjointUnion_symm e₂ hdisj (e.contMDiffOn_restrOpen_symm _ he_symm)
      ((A.trivAt x).contMDiffOn_restrOpen_symm _ (hA.contMDiffOn_trivAt_symm x)),
    (heK.restrOpen _).disjointUnion hdisj ((hAK.coordChangeMem_trivAt x).restrOpen _)⟩
  rw [Trivialization.disjointUnion_baseSet, Trivialization.restrOpen_baseSet,
    Trivialization.restrOpen_baseSet]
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

end SymplecticGeometry

end
