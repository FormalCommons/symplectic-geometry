/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict

/-!
# Contracting nodes and restricting to a convex set of components

Let `d` be flag-pair data, `N` a set of its nodes and `T` a set of its components such that every
node of `N` has both ends in `T` or both outside `T`. Contracting the nodes of `N` then never
merges a component of `T` with one outside `T`: a component lies in `T` exactly when its class
is the class of a component of `T`
(`TauCeti.NodalGluing.FlagPairData.contractClass_preimage_image`).
This uses Tau Ceti's `TauCeti.SerreGraph.Path.mem_iff_mem_of_forall_mem_darts`.

When the Serre graph of `d` is a forest and `T` is convex, the classes of the components of `T`
form a convex set of the graph of classes
(`TauCeti.NodalGluing.isConvex_serreGraph_contractNodes_image`): a class between two classes of
components of `T` has a component between them, by
`TauCeti.NodalGluing.isBetween_serreGraph_contractNodes_iff`, and that component lies in `T`.

When `T` is convex, contracting the nodes of `N` inside `T` in the restriction `d.restrict T`
gives the same classes as contracting them in `d` and keeping the classes of components of `T`
(`TauCeti.NodalGluing.FlagPairData.restrictContractClassEquiv`), and the remaining nodes of the
restriction join the same classes as in `d.contractNodes N`
(`TauCeti.NodalGluing.FlagPairData.coe_restrictContractClassEquiv_fst_contractNodes`,
`TauCeti.NodalGluing.FlagPairData.coe_restrictContractClassEquiv_snd_contractNodes`). No tree is
needed: two components of `T` in the same class of `d` are joined by a reduced path of nodes of
`N` (`TauCeti.SerreGraph.exists_isReduced_path_of_collapseVertex_eq`), which stays in the convex
set `T` (`TauCeti.SerreGraph.IsConvex.exists_induce_path`) and so is a path of the restriction
(`TauCeti.NodalGluing.serreGraphRestrictIso`).

If moreover every node of `N` has both ends in `T` or both outside `T`, the remaining nodes of
the restriction are the nodes of `d.contractNodes N` with both ends among the classes of
components of `T` (`TauCeti.NodalGluing.FlagPairData.restrictContractNodesEquiv`). So the
Serre graph of the restriction with the nodes of `N` contracted is that of `d.contractNodes N`
restricted to these classes (`TauCeti.NodalGluing.serreGraphRestrictContractNodesIso`).

## Main definitions

* `TauCeti.NodalGluing.FlagPairData.restrictContractClassEquiv`: the classes of the restriction
  are the classes of `d` of the components of `T`.
* `TauCeti.NodalGluing.FlagPairData.restrictContractNodesEquiv`: the remaining nodes of the
  restriction are the remaining nodes of `d` between those classes.
* `TauCeti.NodalGluing.serreGraphRestrictContractNodesIso`: contracting and restricting commute
  on Serre graphs.

## Main results

* `TauCeti.NodalGluing.FlagPairData.contractClass_preimage_image`: `T` is a union of classes.
* `TauCeti.NodalGluing.isConvex_serreGraph_contractNodes_image`: the classes of the components
  of a convex set form a convex set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix C, §C.1][Pardon2016], for the
  smoothing of trees of curves in which these contractions appear.
* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {N : Set Flag} {T : Set ι}

namespace FlagPairData

/-- If every node of `N` has both ends in `T` or both outside `T`, two components in the same class
both lie in `T` or both lie outside `T`. -/
theorem mem_iff_mem_of_contractClass_eq (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T)) {i j : ι}
    (h : d.contractClass N i = d.contractClass N j) : i ∈ T ↔ j ∈ T := by
  rw [contractClass_def, contractClass_def] at h
  obtain ⟨p, hp⟩ := (collapseVertex_eq_iff (rev_mem_setOf_fst_mem d N)).1 h
  refine Path.mem_iff_mem_of_forall_mem_darts _ (rev_mem_setOf_fst_mem d N) ?_ p hp
  rintro ⟨f, _ | _⟩ hf
  · rw [serreGraph_src_false, serreGraph_tgt_false]
    exact (hN f hf).1
  · rw [serreGraph_src_true, serreGraph_tgt_true]
    exact (hN f hf).2

/-- **A union of classes.** If every node of `N` has both ends in `T` or both outside `T`, a
component lies in `T` exactly when its class is the class of a component of `T`. -/
theorem contractClass_preimage_image (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T)) :
    d.contractClass N ⁻¹' (d.contractClass N '' T) = T := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro i ⟨j, hj, h⟩
  exact (mem_iff_mem_of_contractClass_eq hN h).1 hj

end FlagPairData

/-- **The classes of a convex set are convex.** If the Serre graph of `d` is a forest and `T` is a
convex set of components, the classes of the components of `T` form a convex set of the Serre
graph of `d.contractNodes N`. -/
theorem isConvex_serreGraph_contractNodes_image (hd : (serreGraph d).IsAcyclic)
    (hT : (serreGraph d).IsConvex T) :
    (serreGraph (d.contractNodes N)).IsConvex (d.contractClass N '' T) := by
  have hA : (serreGraph (d.contractNodes N)).IsAcyclic :=
    (serreGraphContractNodesIso d N).isAcyclic_iff.1 (hd.collapse _ _)
  rw [hA.isConvex_iff_forall_isBetween]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ x hx
  obtain ⟨k, rfl⟩ := d.contractClass_surjective N x
  obtain ⟨k', hk', hb⟩ := (isBetween_serreGraph_contractNodes_iff hd).1 hx
  exact ⟨k', hT.mem_of_isBetween hi hj hb, hk'⟩

namespace FlagPairData

/-- In the restriction to `T`, the two ends of a node of `N` have the same class in `d`. -/
private theorem contractClass_src_eq_tgt_restrict (e : (serreGraph (d.restrict T)).E)
    (he : e ∈ {e : (serreGraph (d.restrict T)).E | e.1 ∈ {f | f.val ∈ N}}) :
    d.contractClass N ((serreGraph (d.restrict T)).src e).val =
      d.contractClass N ((serreGraph (d.restrict T)).tgt e).val := by
  obtain ⟨f, _ | _⟩ := e
  · rw [serreGraph_src_false, serreGraph_tgt_false, fst_restrict, snd_restrict]
    exact contractClass_fst_eq_snd he
  · rw [serreGraph_src_true, serreGraph_tgt_true, fst_restrict, snd_restrict]
    exact (contractClass_fst_eq_snd (d := d) he).symm

variable (d N T) in
/-- The map from the classes of the restriction to the classes of `d`, sending the class of a
component of `T` in the restriction to its class in `d`. -/
private noncomputable def restrictContractClassMap :
    (d.restrict T).ContractClass {f | f.val ∈ N} → d.contractClass N '' T :=
  collapseLift (rev_mem_setOf_fst_mem (d.restrict T) _)
    (fun u ↦ ⟨d.contractClass N u.val, Set.mem_image_of_mem _ u.property⟩)
    fun e he ↦ Subtype.ext (contractClass_src_eq_tgt_restrict e he)

private theorem restrictContractClassMap_contractClass (u : T) :
    restrictContractClassMap d N T ((d.restrict T).contractClass _ u) =
      ⟨d.contractClass N u.val, Set.mem_image_of_mem _ u.property⟩ := by
  rw [restrictContractClassMap, contractClass_def, collapseLift_collapseVertex]

private theorem restrictContractClassMap_bijective (hT : (serreGraph d).IsConvex T) :
    Function.Bijective (restrictContractClassMap d N T) := by
  refine ⟨fun x y h ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (d.restrict T).contractClass_surjective _ x
    obtain ⟨v, rfl⟩ := (d.restrict T).contractClass_surjective _ y
    rw [restrictContractClassMap_contractClass, restrictContractClassMap_contractClass] at h
    have h : d.contractClass N u.val = d.contractClass N v.val := congrArg Subtype.val h
    rw [contractClass_def, contractClass_def] at h
    obtain ⟨p, hpr, hp⟩ := exists_isReduced_path_of_collapseVertex_eq _ h
    obtain ⟨q, hq⟩ := hT.exists_induce_path (a := u) (b := v) p hpr
    rw [contractClass_def, contractClass_def, ← serreGraphRestrictIso_equivV d T u,
      ← serreGraphRestrictIso_equivV d T v, collapseVertex_eq_iff]
    refine ⟨(serreGraphRestrictIso d T).toHom.toPrefunctor.mapPath q, fun e he ↦ ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 ((Hom.darts_mapPath _ _ q) ▸ he)
    have := hp _ (hq ▸ (Hom.darts_mapPath _ _ q).symm ▸ List.mem_map_of_mem he')
    rw [subgraphInclusion_mapE] at this
    rw [Iso.toHom_mapE, serreGraphRestrictIso_equivE]
    exact this
  · rintro ⟨_, i, hi, rfl⟩
    exact ⟨(d.restrict T).contractClass _ ⟨i, hi⟩, restrictContractClassMap_contractClass _⟩

variable (d N T) in
/-- **The classes of the restriction.** If `T` is a convex set of components, the classes of
`d.restrict T` with the nodes of `N` inside `T` contracted are the classes of `d` of the components
of `T`: the class of a component `u` of `T` in the restriction corresponds to its class in `d`. -/
noncomputable def restrictContractClassEquiv (hT : (serreGraph d).IsConvex T) :
    (d.restrict T).ContractClass {f | f.val ∈ N} ≃ d.contractClass N '' T :=
  .ofBijective _ (restrictContractClassMap_bijective hT)

/-- The equivalence `restrictContractClassEquiv` sends the class of a component of `T` in the
restriction to its class in `d`. -/
@[simp]
theorem restrictContractClassEquiv_contractClass (hT : (serreGraph d).IsConvex T) (u : T) :
    restrictContractClassEquiv d N T hT ((d.restrict T).contractClass _ u) =
      ⟨d.contractClass N u.val, Set.mem_image_of_mem _ u.property⟩ :=
  restrictContractClassMap_contractClass u

/-- The inverse of `restrictContractClassEquiv` sends the class in `d` of a component `u` of `T`
to its class in the restriction. -/
@[simp]
theorem restrictContractClassEquiv_symm_mk (hT : (serreGraph d).IsConvex T) (u : T)
    (h : d.contractClass N u.val ∈ d.contractClass N '' T) :
    (restrictContractClassEquiv d N T hT).symm ⟨d.contractClass N u.val, h⟩ =
      (d.restrict T).contractClass _ u := by
  rw [Equiv.symm_apply_eq, restrictContractClassEquiv_contractClass]

/-- Under `restrictContractClassEquiv`, the first end of a remaining node of the restriction is
its first end in `d.contractNodes N`. -/
theorem coe_restrictContractClassEquiv_fst_contractNodes (hT : (serreGraph d).IsConvex T)
    (f : {f : {f : Flag // d.fst f ∈ T ∧ d.snd f ∈ T} // f ∉ {f | f.val ∈ N}}) :
    (restrictContractClassEquiv d N T hT (((d.restrict T).contractNodes _).fst f)).val =
      (d.contractNodes N).fst ⟨f.val.val, f.property⟩ := by
  rw [fst_contractNodes, fst_restrict, restrictContractClassEquiv_contractClass,
    fst_contractNodes]

/-- Under `restrictContractClassEquiv`, the second end of a remaining node of the restriction is
its second end in `d.contractNodes N`. -/
theorem coe_restrictContractClassEquiv_snd_contractNodes (hT : (serreGraph d).IsConvex T)
    (f : {f : {f : Flag // d.fst f ∈ T ∧ d.snd f ∈ T} // f ∉ {f | f.val ∈ N}}) :
    (restrictContractClassEquiv d N T hT (((d.restrict T).contractNodes _).snd f)).val =
      (d.contractNodes N).snd ⟨f.val.val, f.property⟩ := by
  rw [snd_contractNodes, snd_restrict, restrictContractClassEquiv_contractClass,
    snd_contractNodes]

variable (N T) in
/-- **The remaining nodes of the restriction.** If every node of `N` has both ends in `T` or both
outside `T`, the nodes of `d.restrict T` outside `N` are the nodes of `d.contractNodes N` with both
ends among the classes of components of `T`. -/
def restrictContractNodesEquiv (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T)) :
    {f : {f : Flag // d.fst f ∈ T ∧ d.snd f ∈ T} // f ∉ {f | f.val ∈ N}} ≃
      {g : {f : Flag // f ∉ N} // (d.contractNodes N).fst g ∈ d.contractClass N '' T ∧
        (d.contractNodes N).snd g ∈ d.contractClass N '' T} where
  toFun f := ⟨⟨f.val.val, f.property⟩, by
    rw [fst_contractNodes, snd_contractNodes]
    exact ⟨Set.mem_image_of_mem _ f.val.property.1, Set.mem_image_of_mem _ f.val.property.2⟩⟩
  invFun g := ⟨⟨g.val.val, by
    obtain ⟨h₁, h₂⟩ := g.property
    rw [fst_contractNodes] at h₁
    rw [snd_contractNodes] at h₂
    exact ⟨(contractClass_preimage_image hN).subset h₁,
      (contractClass_preimage_image hN).subset h₂⟩⟩, g.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `restrictContractNodesEquiv` keeps the node. -/
@[simp]
theorem coe_restrictContractNodesEquiv (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T))
    (f : {f : {f : Flag // d.fst f ∈ T ∧ d.snd f ∈ T} // f ∉ {f | f.val ∈ N}}) :
    (restrictContractNodesEquiv N T hN f).val = ⟨f.val.val, f.property⟩ :=
  (rfl)

/-- The inverse of `restrictContractNodesEquiv` keeps the node. -/
@[simp]
theorem coe_coe_restrictContractNodesEquiv_symm (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T))
    (g : {g : {f : Flag // f ∉ N} // (d.contractNodes N).fst g ∈ d.contractClass N '' T ∧
      (d.contractNodes N).snd g ∈ d.contractClass N '' T}) :
    ((restrictContractNodesEquiv N T hN).symm g).val.val = g.val.val :=
  (rfl)

end FlagPairData

variable (d N T) in
/-- **Contracting and restricting commute on Serre graphs.** If `T` is a convex set of components
and every node of `N` has both ends in `T` or both outside `T`, the Serre graph of the restriction
`d.restrict T` with the nodes of `N` inside `T` contracted is the Serre graph of
`d.contractNodes N` restricted to the classes of components of `T`: on classes the isomorphism is
`FlagPairData.restrictContractClassEquiv`, and on branches it keeps the node and the side. -/
noncomputable def serreGraphRestrictContractNodesIso (hT : (serreGraph d).IsConvex T)
    (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T)) :
    (serreGraph ((d.restrict T).contractNodes {f | f.val ∈ N})).Iso
      (serreGraph ((d.contractNodes N).restrict (d.contractClass N '' T))) where
  equivV := FlagPairData.restrictContractClassEquiv d N T hT
  equivE := (FlagPairData.restrictContractNodesEquiv N T hN).prodCongr (Equiv.refl Bool)
  map_src := by
    rintro ⟨f, _ | _⟩ <;> apply Subtype.ext <;>
      rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    · rw [serreGraph_src_false, serreGraph_src_false, FlagPairData.fst_restrict,
        FlagPairData.coe_restrictContractClassEquiv_fst_contractNodes]
      exact congrArg (d.contractNodes N).fst (FlagPairData.coe_restrictContractNodesEquiv hN f)
    · rw [serreGraph_src_true, serreGraph_src_true, FlagPairData.snd_restrict,
        FlagPairData.coe_restrictContractClassEquiv_snd_contractNodes]
      exact congrArg (d.contractNodes N).snd (FlagPairData.coe_restrictContractNodesEquiv hN f)
  map_rev := by
    rintro ⟨f, b⟩
    rw [serreGraph_rev, serreGraph_rev, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_apply,
      Equiv.refl_apply, Equiv.refl_apply]

/-- On classes, the isomorphism `serreGraphRestrictContractNodesIso` is
`FlagPairData.restrictContractClassEquiv`. -/
@[simp]
theorem serreGraphRestrictContractNodesIso_equivV (hT : (serreGraph d).IsConvex T)
    (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T))
    (x : (serreGraph ((d.restrict T).contractNodes {f | f.val ∈ N})).V) :
    (serreGraphRestrictContractNodesIso d N T hT hN).equivV x =
      FlagPairData.restrictContractClassEquiv d N T hT x :=
  (rfl)

/-- On branches, the isomorphism `serreGraphRestrictContractNodesIso` keeps the node and the
side. -/
@[simp]
theorem serreGraphRestrictContractNodesIso_equivE (hT : (serreGraph d).IsConvex T)
    (hN : ∀ f ∈ N, (d.fst f ∈ T ↔ d.snd f ∈ T))
    (p : (serreGraph ((d.restrict T).contractNodes {f | f.val ∈ N})).E) :
    (serreGraphRestrictContractNodesIso d N T hT hN).equivE p =
      (FlagPairData.restrictContractNodesEquiv N T hN p.1, p.2) :=
  (rfl)

end TauCeti.NodalGluing

end
