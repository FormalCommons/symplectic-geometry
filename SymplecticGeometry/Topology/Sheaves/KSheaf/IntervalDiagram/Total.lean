/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
public import SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.ExtendTotal
public import SymplecticGeometry.Topology.Sheaves.KPresheaf.Pushforward
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The truncation degree and the precomposition of the flag total of an interval diagram

Let `D` be an interval diagram, on a finite partially ordered set `S`, of K-presheaves of cochain
complexes on `X` (Pardon, Appendix A.7). Tau Ceti's flag total
`TopCat.KPresheaf.intervalDiagramTotal D N` is formed in the chain degrees `N - •`, for a degree
`N` that the construction takes as given. This file shows that the choice of `N` does not matter
once it bounds the values of `D`, and that the flag total commutes with precomposition with a
functor on compact sets, such as the pushforward along a proper map and the pullback along a
continuous map.

* **The truncation degree.** When every value of `D` is strictly supported in degrees `≤ N` and
  in degrees `≤ N'`, the flag totals formed at `N` and at `N'` are isomorphic:
  `TopCat.KPresheaf.intervalDiagramTotalTruncIso`. On each compact set it is
  `TauCeti.IntervalDiagram.totalExtendTruncIso`, through the total complex of the flipped flag
  bicomplex. It is natural in the diagram
  (`intervalDiagramTotalMap_comp_intervalDiagramTotalTruncIso_hom`) and commutes with the
  inclusions of the vertices `TopCat.KPresheaf.intervalDiagramTotalVertexι`
  (`intervalDiagramTotalVertexι_comp_intervalDiagramTotalTruncIso_hom`). The maps out of the flag
  total induced by a compatible family of maps, formed at `N` and at `N'`, agree through it
  (`intervalDiagramTotalTruncIso_hom_app_intervalDiagramTotalDesc`,
  `intervalDiagramTotalTruncIso_inv_app_intervalDiagramTotalDesc`).
* **Precomposition.** For a functor `F` from the compact sets of `Y` to those of `X`, the flag
  total of `D` precomposed with `F` is the precomposition of the flag total:
  `TopCat.KPresheaf.intervalDiagramTotalPrecompIso`, whose components are identities. It
  commutes with the inclusions of the vertices
  (`intervalDiagramTotalVertexι_comp_intervalDiagramTotalPrecompIso_hom`), is natural in the
  diagram (`intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPrecompIso_hom`) and
  in the functor: for `τ : F.op ⟶ G.op`, it carries the map of flag totals of `D` whiskered by
  the precomposition with `τ` to the component of that precomposition at the flag total of `D`
  (`intervalDiagramTotalMap_whiskerLeft_comp_intervalDiagramTotalPrecompIso_hom`). The map out
  of the flag total of the precomposed diagram induced by a compatible family of maps on `K` is
  that of `D` on `F(K)` (`intervalDiagramTotalDesc_precomp`).
* **The pushforward.** For a proper map `f : X ⟶ Y`, the flag total of the diagram pushed forward
  along `f` (Mathlib's `TopCat.KPresheaf.pushforward`) is the pushforward of the flag total:
  `TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`, whose components are identities. It is
  natural in the diagram
  (`intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom`), and a map
  of flag totals out of the pushed-forward diagram, on the pushforward of the inclusion of a
  vertex, is the component at that vertex (`pushforward_map_intervalDiagramTotalVertexι_comp`).
  The map out of the flag total of the pushed-forward diagram induced by a compatible family of
  maps on `K` is that of `D` on `f⁻¹(K)` (`intervalDiagramTotalDesc_pushforward`). These are
  the statements on precomposition, for the functor `K ↦ f⁻¹(K)`. For a map into the
  pushed-forward diagram, the inclusion of a vertex followed by the map of flag totals, a change
  of truncation degree and this identification is the component at that vertex followed by the
  pushforward of the inclusion
  (`intervalDiagramTotalVertexι_comp_totalMap_truncIso_pushforwardIso_hom`). A degree bound on
  the values of a diagram holds for the pushed-forward diagram
  (`TopCat.KPresheaf.isStrictlyLE_pushforward_obj_obj`).
* **Maps of flag totals between pushforwards.** For proper maps `f : X ⟶ Z` and `g : Y ⟶ Z` and
  a map `φ` from a diagram on `X` pushed forward along `f` to a diagram on `Y` pushed forward
  along `g`, `TopCat.KPresheaf.intervalDiagramTotalPushforwardMap N φ` is the map of flag totals
  of `φ` read between the pushforwards of the flag totals through
  `intervalDiagramTotalPushforwardIso`: the identification for `f` followed by it is the map of
  flag totals of `φ` followed by the identification for `g`
  (`intervalDiagramTotalPushforwardIso_hom_comp_intervalDiagramTotalPushforwardMap`), and after
  the pushforward of the inclusion of a vertex it is the component of `φ` there
  (`pushforward_map_intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardMap`). These
  maps compose
  (`intervalDiagramTotalPushforwardMap_comp`, `intervalDiagramTotalPushforwardMap_id`). The
  pushforward of a map of flag totals is such a map
  (`pushforward_map_intervalDiagramTotalMap`), and so are the components at a flag total of
  `TopCat.KPresheaf.pushforwardEq` and, up to the identification for the inner pushforward, of
  the inverse of `TopCat.KPresheaf.pushforwardComp` (`pushforwardEq_hom_app_intervalDiagramTotal`,
  `pushforwardComp_inv_app_intervalDiagramTotal`).
* **The pullback.** For a continuous map `f : Y ⟶ X`, the flag total of the diagram pulled back
  along `f` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the pullback of the flag total:
  `TopCat.KPresheaf.intervalDiagramTotalPullbackIso`, whose components are identities. It is
  natural in the diagram
  (`intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPullbackIso_hom`) and commutes
  with the inclusions of the vertices
  (`intervalDiagramTotalVertexι_comp_intervalDiagramTotalPullbackIso_hom`). These are the
  statements on precomposition, for the functor `K ↦ f(K)`. For a map into the pulled-back
  diagram, the inclusion of a vertex followed by the map of flag totals and this identification is
  the component at that vertex followed by the pullback of the inclusion
  (`intervalDiagramTotalVertexι_comp_totalMap_pullbackIso_hom`). For a homeomorphism `e`, the
  component at a flag total of `TopCat.KPresheaf.pushforwardIsoPullbackSymm e` is, through the
  identifications for the pushforward along `e` and the pullback along `e.symm`, the map of flag
  totals of the whiskered transformation
  (`pushforwardIsoPullbackSymm_hom_app_intervalDiagramTotal`).
* **Pushforward through a homeomorphism.** For a map `f = e ≫ g ≫ i` with `e` a homeomorphism,
  the component at a flag total of `TopCat.KPresheaf.pushforwardIsoPullbackSymmComp` is, through
  the identifications for the pushforward along `g` and the pullback along `e.symm`, the map of
  flag totals between pushforwards of the whiskered transformation
  (`pushforwardIsoPullbackSymmComp_hom_app_intervalDiagramTotal`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasFiniteCoproducts C] [HasCoproducts.{w'} C] {S : Type w'} [PartialOrder S]

/-! ### The truncation degree -/

section Truncation

variable [Finite S] (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N N' : ℤ)
  [∀ I K, ((D.obj I).obj K).IsStrictlyLE N]

variable [∀ I K, ((D.obj I).obj K).IsStrictlyLE N']

/-- **The flag total does not depend on the truncation degree.** When every value of `D` is
strictly supported in degrees `≤ N` and in degrees `≤ N'`, the flag totals of `D` formed at `N`
and at `N'` are isomorphic: on a compact set `K`, by
`TauCeti.IntervalDiagram.totalExtendTruncIso` for the diagram of the values of `D` on `K`. -/
def intervalDiagramTotalTruncIso : intervalDiagramTotal D N ≅ intervalDiagramTotal D N' :=
  NatIso.ofComponents
    (fun K ↦ IntervalDiagram.totalExtendTruncIso (D ⋙ (evaluation _ _).obj K) N N')
    (fun {K _} h ↦ IntervalDiagram.totalExtendTruncIso_hom_naturality
      (D ⋙ (evaluation _ _).obj K) N N' (Functor.whiskerLeft D ((evaluation _ _).map h)))

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x`, on `𝟙 _ ≫ x = x` and on `x ≫ y = 𝟙 _`, for the left sides `x`
-- of this lemma and `y` of `intervalDiagramTotalTruncIso_inv_app`, which it proves while this
-- lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
theorem intervalDiagramTotalTruncIso_hom_app (K : (Compacts X)ᵒᵖ) :
    Eq (α := (IntervalDiagram.total ((D ⋙ (evaluation _ _).obj K) ⋙
          (embeddingUpIntLE N).restrictionFunctor C)).extend (embeddingUpIntLE N) ⟶
        (IntervalDiagram.total ((D ⋙ (evaluation _ _).obj K) ⋙
          (embeddingUpIntLE N').restrictionFunctor C)).extend (embeddingUpIntLE N'))
      ((intervalDiagramTotalTruncIso D N N').hom.app K)
      (IntervalDiagram.totalExtendTruncIso (D ⋙ (evaluation _ _).obj K) N N').hom :=
  (rfl)

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalTruncIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalTruncIso_inv_app (K : (Compacts X)ᵒᵖ) :
    Eq (α := (IntervalDiagram.total ((D ⋙ (evaluation _ _).obj K) ⋙
          (embeddingUpIntLE N').restrictionFunctor C)).extend (embeddingUpIntLE N') ⟶
        (IntervalDiagram.total ((D ⋙ (evaluation _ _).obj K) ⋙
          (embeddingUpIntLE N).restrictionFunctor C)).extend (embeddingUpIntLE N))
      ((intervalDiagramTotalTruncIso D N N').inv.app K)
      (IntervalDiagram.totalExtendTruncIso (D ⋙ (evaluation _ _).obj K) N N').inv :=
  (rfl)

/-- The identification of the flag totals formed at `N` and at `N'` commutes with the inclusions
of a vertex `m`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_comp_intervalDiagramTotalTruncIso_hom (m : S) :
    intervalDiagramTotalVertexι D N m ≫ (intervalDiagramTotalTruncIso D N N').hom =
      intervalDiagramTotalVertexι D N' m := by
  ext K : 2
  rw [NatTrans.comp_app, intervalDiagramTotalVertexι_app, intervalDiagramTotalVertexι_app,
    intervalDiagramTotalTruncIso_hom_app]
  -- The two sides are typed through `stupidTrunc` and the restricted diagram, which agree with
  -- `extend` and the evaluated diagram only by unfolding, so they are matched by unification.
  exact (Category.assoc _ _ _).trans <|
    IntervalDiagram.πStupidTrunc_extendMap_vertexι_totalExtendTruncIso_hom
      (D ⋙ (evaluation _ _).obj K) N N' m

/-- The identification of the flag totals formed at `N` and at `N'` is natural in the diagram: it
commutes with the maps of flag totals `intervalDiagramTotalMap` induced by a map `φ : D ⟶ D'`. -/
@[reassoc]
theorem intervalDiagramTotalMap_comp_intervalDiagramTotalTruncIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
    [∀ I K, ((D'.obj I).obj K).IsStrictlyLE N] [∀ I K, ((D'.obj I).obj K).IsStrictlyLE N']
    (φ : D ⟶ D') :
    intervalDiagramTotalMap N φ ≫ (intervalDiagramTotalTruncIso D' N N').hom =
      (intervalDiagramTotalTruncIso D N N').hom ≫ intervalDiagramTotalMap N' φ := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, intervalDiagramTotalMap_app,
    intervalDiagramTotalMap_app,
    intervalDiagramRestrictionMap_app, intervalDiagramRestrictionMap_app,
    intervalDiagramTotalTruncIso_hom_app, intervalDiagramTotalTruncIso_hom_app]
  exact IntervalDiagram.totalExtendTruncIso_hom_naturality
    (D ⋙ (evaluation _ _).obj K) N N' (Functor.whiskerRight φ ((evaluation _ _).obj K))

/-- The map out of the flag total induced by a compatible family of maps does not depend on the
truncation degree: for a cochain complex `T` strictly supported in degrees `≤ N` and `≤ N'`, the
identification of the flag totals formed at `N` and at `N'`, followed by the map formed at `N'`,
is the map formed at `N`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalTruncIso_hom_app_intervalDiagramTotalDesc (K : (Compacts X)ᵒᵖ)
    {T : CochainComplex C ℤ} [T.IsStrictlyLE N] [T.IsStrictlyLE N']
    (f : ∀ x, (D.obj x).obj K ⟶ T) (hf : ∀ ⦃x y⦄ (g : x ⟶ y), (D.map g).app K ≫ f y = f x) :
    (intervalDiagramTotalTruncIso D N N').hom.app K ≫ intervalDiagramTotalDesc D N' K f hf =
      intervalDiagramTotalDesc D N K f hf := by
  rw [intervalDiagramTotalTruncIso_hom_app, intervalDiagramTotalDesc_def,
    intervalDiagramTotalDesc_def]
  exact IntervalDiagram.totalExtendTruncIso_hom_extendMap_totalDesc (N := N) (N' := N')
    (intervalDiagramCocone K f hf)

/-- The identification of the flag totals formed at `N'` and at `N` (the inverse of
`intervalDiagramTotalTruncIso`), followed by the map out of the flag total formed at `N` induced
by a compatible family of maps, is the map formed at `N'`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalTruncIso_inv_app_intervalDiagramTotalDesc (K : (Compacts X)ᵒᵖ)
    {T : CochainComplex C ℤ} [T.IsStrictlyLE N] [T.IsStrictlyLE N']
    (f : ∀ x, (D.obj x).obj K ⟶ T) (hf : ∀ ⦃x y⦄ (g : x ⟶ y), (D.map g).app K ≫ f y = f x) :
    (intervalDiagramTotalTruncIso D N N').inv.app K ≫ intervalDiagramTotalDesc D N K f hf =
      intervalDiagramTotalDesc D N' K f hf := by
  rw [← intervalDiagramTotalTruncIso_hom_app_intervalDiagramTotalDesc D N N' K f hf,
    Iso.inv_hom_id_app_assoc]

end Truncation

/-! ### Precomposition with a functor on compact sets -/

section Precomp

variable {Y : TopCat.{w}} (F : Compacts Y ⥤ Compacts X)
  (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)

/-- **The flag total commutes with precomposition** with a functor `F` from the compact sets of `Y`
to those of `X`: the flag total of the diagram obtained by precomposing each value of `D` with `F`
is the flag total of `D` precomposed with `F`. Both have the value of the flag total of `D` on
`F(K)` on a compact set `K` of `Y`, and the components are identities. -/
def intervalDiagramTotalPrecompIso :
    intervalDiagramTotal (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N ≅
      ((Functor.whiskeringLeft _ _ _).obj F.op).obj (intervalDiagramTotal D N) :=
  Iso.refl _

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `x ≫ y = 𝟙 _`, for the left sides `x` of this lemma
-- and `y` of `intervalDiagramTotalPrecompIso_inv_app`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPrecompIso_hom_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := (intervalDiagramTotal (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N).obj K ⟶
        (intervalDiagramTotal (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N).obj K)
      ((intervalDiagramTotalPrecompIso F D N).hom.app K) (𝟙 _) :=
  (rfl)

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalPrecompIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPrecompIso_inv_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := (((Functor.whiskeringLeft _ _ _).obj F.op).obj (intervalDiagramTotal D N)).obj K ⟶
        (((Functor.whiskeringLeft _ _ _).obj F.op).obj (intervalDiagramTotal D N)).obj K)
      ((intervalDiagramTotalPrecompIso F D N).inv.app K) (𝟙 _) :=
  (rfl)

/-- The identification of the flag total of the precomposed diagram with the precomposition of the
flag total commutes with the inclusions of a vertex `m`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_comp_intervalDiagramTotalPrecompIso_hom (m : S) :
    intervalDiagramTotalVertexι (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N m ≫
        (intervalDiagramTotalPrecompIso F D N).hom =
      ((Functor.whiskeringLeft _ _ _).obj F.op).map (intervalDiagramTotalVertexι D N m) := by
  ext K : 2
  rw [NatTrans.comp_app, intervalDiagramTotalPrecompIso_hom_app]
  -- The identity is typed across the two readings of the value at `K`, which agree by definition,
  -- so `rw` cannot remove it; the two vertex inclusions at `K` are then the same map.
  refine (Category.comp_id
    ((intervalDiagramTotalVertexι (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N m).app
      K)).trans ?_
  rw [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, intervalDiagramTotalVertexι_app,
    intervalDiagramTotalVertexι_app]
  -- Both sides are the vertex inclusion of `D` at `F(K)`, written for the precomposed diagram.
  rfl

/-- The identification of the flag total of the precomposed diagram with the precomposition of the
flag total is natural in the diagram: for a map `φ : D ⟶ D'` of interval diagrams on `X`, it
carries the map of flag totals of `φ` precomposed with `F` to the precomposition of the map of
flag totals of `φ`. -/
@[reassoc]
theorem intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPrecompIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramTotalMap N (Functor.whiskerRight φ ((Functor.whiskeringLeft _ _ _).obj F.op)) ≫
        (intervalDiagramTotalPrecompIso F D' N).hom =
      (intervalDiagramTotalPrecompIso F D N).hom ≫
        ((Functor.whiskeringLeft _ _ _).obj F.op).map (intervalDiagramTotalMap N φ) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, intervalDiagramTotalPrecompIso_hom_app,
    intervalDiagramTotalPrecompIso_hom_app]
  -- The identities are typed across the two readings of the values at `K`, which agree by
  -- definition, so `rw` cannot remove them.
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  rw [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, intervalDiagramTotalMap_app,
    intervalDiagramTotalMap_app]
  -- At `K`, the map in chain degrees of the precomposed `φ` is that of `φ` at `F(K)`: their
  -- components agree by `intervalDiagramRestrictionMap_app_app`.
  have h : (intervalDiagramRestrictionMap N
      (Functor.whiskerRight φ ((Functor.whiskeringLeft _ _ _).obj F.op))).app K =
      (intervalDiagramRestrictionMap N φ).app (op (F.obj K.unop)) :=
    NatTrans.ext (funext fun x ↦ (intervalDiagramRestrictionMap_app_app _ _ _ _).trans
      (intervalDiagramRestrictionMap_app_app N φ (op (F.obj K.unop)) x).symm)
  rw [h]
  -- The two sides are now the same map, typed through the totals of the precomposed diagram at
  -- `K` and of `D` at `F(K)`, which agree by definition.
  rfl

/-- The identification of the flag total of the precomposed diagram with the precomposition of the
flag total is natural in the functor on compact sets: for functors `F G` from the compact sets of
`Y` to those of `X` and a natural transformation `τ : F.op ⟶ G.op`, it carries the map of flag
totals of `D` whiskered by the precomposition with `τ` to the component at the flag total of `D`
of the precomposition with `τ`. On a compact set `K`, both are the restriction of the flag total
of `D` along `τ.app K`. -/
@[reassoc]
theorem intervalDiagramTotalMap_whiskerLeft_comp_intervalDiagramTotalPrecompIso_hom
    {G : Compacts Y ⥤ Compacts X} (τ : F.op ⟶ G.op) :
    intervalDiagramTotalMap N (Functor.whiskerLeft D ((Functor.whiskeringLeft _ _ _).map τ)) ≫
        (intervalDiagramTotalPrecompIso G D N).hom =
      (intervalDiagramTotalPrecompIso F D N).hom ≫
        ((Functor.whiskeringLeft _ _ _).map τ).app (intervalDiagramTotal D N) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, intervalDiagramTotalPrecompIso_hom_app,
    intervalDiagramTotalPrecompIso_hom_app]
  -- The identities are typed across the two readings of the values at `K`, which agree by
  -- definition, so `rw` cannot remove them.
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  rw [Functor.whiskeringLeft_map_app_app, intervalDiagramTotalMap_app, intervalDiagramTotal_map]
  -- At `K`, the map in chain degrees of the whiskered `τ` is the restriction of the diagram of `D`
  -- in chain degrees along `τ.app K`: their components agree.
  have h : (intervalDiagramRestrictionMap N
      (Functor.whiskerLeft D ((Functor.whiskeringLeft _ _ _).map τ))).app K =
      (intervalDiagramRestriction D N).map (τ.app K) :=
    NatTrans.ext (funext fun x ↦ (intervalDiagramRestrictionMap_app_app _ _ _ _).trans
      (intervalDiagramRestriction_map_app D N (τ.app K) x).symm)
  rw [h]
  -- The two sides are now the same map, typed through the totals of the precomposed diagrams at
  -- `K` and of `D` at `F(K)` and `G(K)`, which agree by definition.
  rfl

/-- The map out of the flag total of the diagram `D` precomposed with `F`, induced on a compact set
`K` of `Y` by a compatible family of maps, is the map out of the flag total of `D` induced on
`F(K)` by the same family: the values of the precomposed diagram on `K` are those of `D` on
`F(K)`. -/
theorem intervalDiagramTotalDesc_precomp (K : (Compacts Y)ᵒᵖ) {T : CochainComplex C ℤ}
    [T.IsStrictlyLE N]
    (g : ∀ x, ((D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op).obj x).obj K ⟶ T)
    (hg : ∀ ⦃x y⦄ (u : x ⟶ y),
      ((D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op).map u).app K ≫ g y = g x) :
    intervalDiagramTotalDesc (D ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) N K g hg =
      intervalDiagramTotalDesc D N (op (F.obj K.unop)) g hg := by
  -- Unfolded, the two sides are the same map out of the same total, typed through the values of
  -- the precomposed diagram on `K` and of `D` on `F(K)`, which agree by definition, so the
  -- rewrite closes the goal by `rfl`.
  rw [intervalDiagramTotalDesc_def, intervalDiagramTotalDesc_def]

end Precomp

/-! ### The pushforward -/

section Pushforward

variable {Y : TopCat.{w}} (f : X ⟶ Y) (pf : IsProperMap f)
  (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)

/-- **The flag total commutes with the pushforward** along a proper map `f : X ⟶ Y`: the flag total
of the diagram `D` pushed forward along `f` is the pushforward of the flag total of `D`. Both have
the value of the flag total of `D` on `f⁻¹(K)` on a compact set `K` of `Y`, and the components are
identities: this is `intervalDiagramTotalPrecompIso` for the functor `K ↦ f⁻¹(K)`. -/
def intervalDiagramTotalPushforwardIso :
    intervalDiagramTotal (D ⋙ pushforward f pf) N ≅
      (pushforward f pf).obj (intervalDiagramTotal D N) :=
  intervalDiagramTotalPrecompIso (Compacts.properPreimage_mono pf).functor D N

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalPrecompIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPushforwardIso_hom_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := (intervalDiagramTotal (D ⋙ pushforward f pf) N).obj K ⟶
        (intervalDiagramTotal (D ⋙ pushforward f pf) N).obj K)
      ((intervalDiagramTotalPushforwardIso f pf D N).hom.app K) (𝟙 _) :=
  intervalDiagramTotalPrecompIso_hom_app _ D N K

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalPrecompIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPushforwardIso_inv_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := ((pushforward f pf).obj (intervalDiagramTotal D N)).obj K ⟶
        ((pushforward f pf).obj (intervalDiagramTotal D N)).obj K)
      ((intervalDiagramTotalPushforwardIso f pf D N).inv.app K) (𝟙 _) :=
  intervalDiagramTotalPrecompIso_inv_app _ D N K

/-- The identification of the flag total of the pushed-forward diagram with the pushforward of the
flag total commutes with the inclusions of a vertex `m`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom (m : S) :
    intervalDiagramTotalVertexι (D ⋙ pushforward f pf) N m ≫
        (intervalDiagramTotalPushforwardIso f pf D N).hom =
      (pushforward f pf).map (intervalDiagramTotalVertexι D N m) :=
  intervalDiagramTotalVertexι_comp_intervalDiagramTotalPrecompIso_hom _ D N m

/-- For a map `φ` from the diagram `D` pushed forward along `f` to an interval diagram `D'` on `Y`,
the pushforward of the inclusion of a vertex `m` into the flag total of `D`, read as the inclusion
into the flag total of the pushed-forward diagram and followed by the map of flag totals of `φ`,
is the component of `φ` at `m` followed by the inclusion of `m` into the flag total of `D'`. -/
@[reassoc]
theorem pushforward_map_intervalDiagramTotalVertexι_comp
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)} (φ : D ⋙ pushforward f pf ⟶ D')
    (m : S) :
    (pushforward f pf).map (intervalDiagramTotalVertexι D N m) ≫
        (intervalDiagramTotalPushforwardIso f pf D N).inv ≫ intervalDiagramTotalMap N φ =
      φ.app (op (NonemptyInterval.pure m)) ≫ intervalDiagramTotalVertexι D' N m := by
  rw [← intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap]

/-- For a map `φ` from an interval diagram `D'` on `Y` to the diagram `D` pushed forward along `f`,
the inclusion of a vertex `m` into the flag total of `D'` formed at `N`, followed by the map of
flag totals of `φ`, the change of truncation degree from `N` to `N'` and the identification of the
flag total of the pushed-forward diagram with the pushforward of the flag total, is the component
of `φ` at `m` followed by the pushforward of the inclusion of `m` into the flag total of `D`
formed at `N'`. -/
@[reassoc]
theorem intervalDiagramTotalVertexι_comp_totalMap_truncIso_pushforwardIso_hom
    [Finite S] (N' : ℤ) [∀ I K, (((D ⋙ pushforward f pf).obj I).obj K).IsStrictlyLE N]
    [∀ I K, (((D ⋙ pushforward f pf).obj I).obj K).IsStrictlyLE N']
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)} (φ : D' ⟶ D ⋙ pushforward f pf)
    (m : S) :
    intervalDiagramTotalVertexι D' N m ≫ intervalDiagramTotalMap N φ ≫
        (intervalDiagramTotalTruncIso (D ⋙ pushforward f pf) N N').hom ≫
        (intervalDiagramTotalPushforwardIso f pf D N').hom =
      φ.app (op (NonemptyInterval.pure m)) ≫
        (pushforward f pf).map (intervalDiagramTotalVertexι D N' m) := by
  rw [intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap_assoc,
    intervalDiagramTotalVertexι_comp_intervalDiagramTotalTruncIso_hom_assoc,
    intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom]

/-- The identification of the flag total of the pushed-forward diagram with the pushforward of the
flag total is natural in the diagram: for a map `φ : D ⟶ D'` of interval diagrams on `X`, it
carries the map of flag totals of `φ` pushed forward along `f` to the pushforward of the map of
flag totals of `φ`. -/
@[reassoc]
theorem intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramTotalMap N (Functor.whiskerRight φ (pushforward f pf)) ≫
        (intervalDiagramTotalPushforwardIso f pf D' N).hom =
      (intervalDiagramTotalPushforwardIso f pf D N).hom ≫
        (pushforward f pf).map (intervalDiagramTotalMap N φ) :=
  intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPrecompIso_hom _ D N φ

/-- The map out of the flag total of the diagram `D` pushed forward along `f`, induced on a compact
set `K` of `Y` by a compatible family of maps, is the map out of the flag total of `D` induced on
`f⁻¹(K)` by the same family: the values of `D ⋙ pushforward f pf` on `K` are those of `D` on
`f⁻¹(K)`. -/
theorem intervalDiagramTotalDesc_pushforward (K : (Compacts Y)ᵒᵖ) {T : CochainComplex C ℤ}
    [T.IsStrictlyLE N] (g : ∀ x, ((D ⋙ pushforward f pf).obj x).obj K ⟶ T)
    (hg : ∀ ⦃x y⦄ (u : x ⟶ y), ((D ⋙ pushforward f pf).map u).app K ≫ g y = g x) :
    intervalDiagramTotalDesc (D ⋙ pushforward f pf) N K g hg =
      intervalDiagramTotalDesc D N (op (Compacts.properPreimage pf K.unop)) g hg :=
  intervalDiagramTotalDesc_precomp _ D N K g hg

/-- A degree bound on the values of a diagram `D` of K-presheaves of cochain complexes on `X`
holds for the values of `D` pushed forward along a proper map `f : X ⟶ Y`: the value of
`D ⋙ pushforward f pf` at `I` on a compact set `K` of `Y` is that of `D` on `f⁻¹(K)`. -/
-- The spaces are `TopCat.of` of types, not variables of `TopCat`: instance search indexes
-- `Compacts (TopCat.of Y')` with `Y'` a wildcard, which matches a concrete target such as `X/S¹`,
-- whereas the carrier of a variable of `TopCat` is not matched by the unfolded carrier of
-- `TopCat.of _`.
instance isStrictlyLE_pushforward_obj_obj {X' Y' : Type w} [TopologicalSpace X']
    [TopologicalSpace Y'] {J : Type*} [Category J] {C' : Type*} [Category C']
    [HasZeroMorphisms C'] (D : J ⥤ KPresheaf (CochainComplex C' ℤ) (TopCat.of X'))
    (f : TopCat.of X' ⟶ TopCat.of Y') (pf : IsProperMap f) (N : ℤ)
    [∀ I K, ((D.obj I).obj K).IsStrictlyLE N] (I : J) (K : (Compacts (TopCat.of Y'))ᵒᵖ) :
    (((D ⋙ pushforward f pf).obj I).obj K).IsStrictlyLE N :=
  inferInstanceAs (((D.obj I).obj _).IsStrictlyLE N)

end Pushforward

/-! ### Maps of flag totals between pushforwards -/

section PushforwardMap

variable {Y Z W : TopCat.{w}} {f : X ⟶ Z} {pf : IsProperMap f} {g : Y ⟶ Z} {pg : IsProperMap g}
  {h : W ⟶ Z} {ph : IsProperMap h} {D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
  {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)}
  {D'' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) W)} (N : ℤ)

/-- **The map of flag totals between pushforwards.** For proper maps `f : X ⟶ Z` and `g : Y ⟶ Z`
and a map `φ` from the interval diagram `D` on `X` pushed forward along `f` to the interval diagram
`D'` on `Y` pushed forward along `g`, the map from the pushforward along `f` of the flag total of
`D` to the pushforward along `g` of the flag total of `D'`: the map of flag totals of `φ`, read
between the flag totals of the pushed-forward diagrams and the pushforwards of the flag totals
(`intervalDiagramTotalPushforwardIso`). -/
def intervalDiagramTotalPushforwardMap (φ : D ⋙ pushforward f pf ⟶ D' ⋙ pushforward g pg) :
    (pushforward f pf).obj (intervalDiagramTotal D N) ⟶
      (pushforward g pg).obj (intervalDiagramTotal D' N) :=
  (intervalDiagramTotalPushforwardIso f pf D N).inv ≫ intervalDiagramTotalMap N φ ≫
    (intervalDiagramTotalPushforwardIso g pg D' N).hom

/-- `intervalDiagramTotalPushforwardMap N φ` is the inverse of the identification for `f`, then the
map of flag totals of `φ`, then the identification for `g`. -/
theorem intervalDiagramTotalPushforwardMap_def
    (φ : D ⋙ pushforward f pf ⟶ D' ⋙ pushforward g pg) :
    intervalDiagramTotalPushforwardMap N φ =
      (intervalDiagramTotalPushforwardIso f pf D N).inv ≫ intervalDiagramTotalMap N φ ≫
        (intervalDiagramTotalPushforwardIso g pg D' N).hom :=
  (rfl)

/-- **The square characterizing the map of flag totals between pushforwards.** The identification
for `f` followed by `intervalDiagramTotalPushforwardMap N φ` is the map of flag totals of `φ`
followed by the identification for `g`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalPushforwardIso_hom_comp_intervalDiagramTotalPushforwardMap
    (φ : D ⋙ pushforward f pf ⟶ D' ⋙ pushforward g pg) :
    (intervalDiagramTotalPushforwardIso f pf D N).hom ≫ intervalDiagramTotalPushforwardMap N φ =
      intervalDiagramTotalMap N φ ≫ (intervalDiagramTotalPushforwardIso g pg D' N).hom := by
  rw [intervalDiagramTotalPushforwardMap_def, Iso.hom_inv_id_assoc]

/-- The pushforward along `f` of the inclusion of a vertex `m` into the flag total of `D`, followed
by the map of flag totals between pushforwards of `φ`, is the component of `φ` at `m` followed by
the pushforward along `g` of the inclusion of `m` into the flag total of `D'`. -/
@[reassoc (attr := simp)]
theorem pushforward_map_intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardMap
    (φ : D ⋙ pushforward f pf ⟶ D' ⋙ pushforward g pg) (m : S) :
    (pushforward f pf).map (intervalDiagramTotalVertexι D N m) ≫
        intervalDiagramTotalPushforwardMap N φ =
      φ.app (op (NonemptyInterval.pure m)) ≫
        (pushforward g pg).map (intervalDiagramTotalVertexι D' N m) := by
  rw [← intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom, Category.assoc,
    intervalDiagramTotalPushforwardIso_hom_comp_intervalDiagramTotalPushforwardMap,
    intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap_assoc,
    intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom]

/-- The map of flag totals between pushforwards of the identity is the identity. -/
@[simp]
theorem intervalDiagramTotalPushforwardMap_id :
    intervalDiagramTotalPushforwardMap N (𝟙 (D ⋙ pushforward f pf)) = 𝟙 _ := by
  rw [intervalDiagramTotalPushforwardMap_def, intervalDiagramTotalMap_id, Category.id_comp,
    Iso.inv_hom_id]

/-- Maps of flag totals between pushforwards compose: the one of `φ` followed by the one of `ψ` is
the one of `φ ≫ ψ`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalPushforwardMap_comp
    (φ : D ⋙ pushforward f pf ⟶ D' ⋙ pushforward g pg)
    (ψ : D' ⋙ pushforward g pg ⟶ D'' ⋙ pushforward h ph) :
    intervalDiagramTotalPushforwardMap N φ ≫ intervalDiagramTotalPushforwardMap N ψ =
      intervalDiagramTotalPushforwardMap N (φ ≫ ψ) := by
  simp only [intervalDiagramTotalPushforwardMap_def, Category.assoc, Iso.hom_inv_id_assoc,
    intervalDiagramTotalMap_comp]

/-- The pushforward along `f` of the map of flag totals of a map `φ : D₁ ⟶ D₂` of interval diagrams
on `X` is the map of flag totals between pushforwards of `φ` whiskered by the pushforward. -/
@[reassoc]
theorem pushforward_map_intervalDiagramTotalMap
    {D₁ D₂ : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D₁ ⟶ D₂) :
    (pushforward f pf).map (intervalDiagramTotalMap N φ) =
      intervalDiagramTotalPushforwardMap N (Functor.whiskerRight φ (pushforward f pf)) := by
  rw [intervalDiagramTotalPushforwardMap_def, Iso.eq_inv_comp,
    intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom]

variable (D)

/-- The component at the flag total of `D` of `TopCat.KPresheaf.pushforwardEq`, which identifies
the pushforwards along equal proper maps `f₁ = f₂`, is the map of flag totals between pushforwards
of `D` whiskered by `pushforwardEq`. -/
theorem pushforwardEq_hom_app_intervalDiagramTotal {f₁ f₂ : X ⟶ Z} (e : f₁ = f₂)
    (pf₁ : IsProperMap f₁) (pf₂ : IsProperMap f₂) :
    (pushforwardEq e pf₁ pf₂).hom.app (intervalDiagramTotal D N) =
      intervalDiagramTotalPushforwardMap N
        (Functor.whiskerLeft D (pushforwardEq e pf₁ pf₂).hom) := by
  subst e
  simp [intervalDiagramTotalPushforwardMap_def]

/-- The component at the flag total of `D` of the inverse of `TopCat.KPresheaf.pushforwardComp`,
which identifies the pushforward along `f ≫ g` with the pushforward along `f` and then along `g`,
is the map of flag totals between pushforwards of `D` whiskered by that inverse, followed by the
pushforward along `g` of the identification of the flag total of `D` pushed forward along `f` with
the pushforward of the flag total. -/
theorem pushforwardComp_inv_app_intervalDiagramTotal {f : X ⟶ Y} (pf : IsProperMap f)
    (pg : IsProperMap g) :
    (pushforwardComp pf pg).inv.app (intervalDiagramTotal D N) =
      intervalDiagramTotalPushforwardMap (D' := D ⋙ pushforward f pf) N
          (Functor.whiskerLeft D (pushforwardComp pf pg).inv) ≫
        (pushforward g pg).map (intervalDiagramTotalPushforwardIso f pf D N).hom := by
  have hiso : (intervalDiagramTotalPushforwardIso g pg (D ⋙ pushforward f pf) N).hom ≫
      (pushforward g pg).map (intervalDiagramTotalPushforwardIso f pf D N).hom =
      (intervalDiagramTotalPushforwardIso (f ≫ g) (pg.comp pf) D N).hom := by
    ext K : 2
    rw [NatTrans.comp_app, pushforward_map_app, intervalDiagramTotalPushforwardIso_hom_app,
      intervalDiagramTotalPushforwardIso_hom_app, intervalDiagramTotalPushforwardIso_hom_app]
    -- The three identities are typed through the values at `K` of the flag totals of the diagrams
    -- pushed forward along `f` and `g` and along `f ≫ g`, which agree by definition.
    exact Category.comp_id _
  rw [intervalDiagramTotalPushforwardMap_def, Category.assoc, Category.assoc, hiso,
    pushforwardComp_eq, Functor.mapIso_inv, Iso.eq_inv_comp]
  exact (intervalDiagramTotalMap_whiskerLeft_comp_intervalDiagramTotalPrecompIso_hom _ D N _).symm

end PushforwardMap

/-! ### The pullback -/

section Pullback

variable {Y : TopCat.{w}} (f : Y ⟶ X) (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X))
  (N : ℤ)

/-- **The flag total commutes with the pullback** along a continuous map `f : Y ⟶ X`: the flag
total of the diagram `D` pulled back along `f` (`TopCat.KPresheaf.pullback`) is the pullback of
the flag total of `D`. Both have the value of the flag total of `D` on `f(K)` on a compact set `K`
of `Y`, and the components are identities: this is `intervalDiagramTotalPrecompIso` for the
functor `K ↦ f(K)`. -/
def intervalDiagramTotalPullbackIso :
    intervalDiagramTotal (D ⋙ pullback f) N ≅ (pullback f).obj (intervalDiagramTotal D N) :=
  intervalDiagramTotalPrecompIso (Compacts.map_mono f f.hom.continuous).functor D N

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalPrecompIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPullbackIso_hom_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := (intervalDiagramTotal (D ⋙ pullback f) N).obj K ⟶
        (intervalDiagramTotal (D ⋙ pullback f) N).obj K)
      ((intervalDiagramTotalPullbackIso f D N).hom.app K) (𝟙 _) :=
  intervalDiagramTotalPrecompIso_hom_app _ D N K

-- Not `@[simp]`, for the reason given at `intervalDiagramTotalPrecompIso_hom_app`.
-- Stated in the type of the right side, as `intervalDiagramTotalTruncIso_hom_app` is.
theorem intervalDiagramTotalPullbackIso_inv_app (K : (Compacts Y)ᵒᵖ) :
    Eq (α := ((pullback f).obj (intervalDiagramTotal D N)).obj K ⟶
        ((pullback f).obj (intervalDiagramTotal D N)).obj K)
      ((intervalDiagramTotalPullbackIso f D N).inv.app K) (𝟙 _) :=
  intervalDiagramTotalPrecompIso_inv_app _ D N K

/-- The identification of the flag total of the pulled-back diagram with the pullback of the flag
total commutes with the inclusions of a vertex `m`. -/
@[reassoc (attr := simp)]
theorem intervalDiagramTotalVertexι_comp_intervalDiagramTotalPullbackIso_hom (m : S) :
    intervalDiagramTotalVertexι (D ⋙ pullback f) N m ≫
        (intervalDiagramTotalPullbackIso f D N).hom =
      (pullback f).map (intervalDiagramTotalVertexι D N m) :=
  intervalDiagramTotalVertexι_comp_intervalDiagramTotalPrecompIso_hom _ D N m

/-- For a map `φ` from an interval diagram `D'` on `Y` to the diagram `D` pulled back along `f`,
the inclusion of a vertex `m` into the flag total of `D'`, followed by the map of flag totals of
`φ` and the identification of the flag total of the pulled-back diagram with the pullback of the
flag total, is the component of `φ` at `m` followed by the pullback of the inclusion of `m` into
the flag total of `D`. -/
@[reassoc]
theorem intervalDiagramTotalVertexι_comp_totalMap_pullbackIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)} (φ : D' ⟶ D ⋙ pullback f)
    (m : S) :
    intervalDiagramTotalVertexι D' N m ≫ intervalDiagramTotalMap N φ ≫
        (intervalDiagramTotalPullbackIso f D N).hom =
      φ.app (op (NonemptyInterval.pure m)) ≫
        (pullback f).map (intervalDiagramTotalVertexι D N m) := by
  rw [intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap_assoc,
    intervalDiagramTotalVertexι_comp_intervalDiagramTotalPullbackIso_hom]

/-- The identification of the flag total of the pulled-back diagram with the pullback of the flag
total is natural in the diagram: for a map `φ : D ⟶ D'` of interval diagrams on `X`, it carries
the map of flag totals of `φ` pulled back along `f` to the pullback of the map of flag totals of
`φ`. -/
@[reassoc]
theorem intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPullbackIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramTotalMap N (Functor.whiskerRight φ (pullback f)) ≫
        (intervalDiagramTotalPullbackIso f D' N).hom =
      (intervalDiagramTotalPullbackIso f D N).hom ≫
        (pullback f).map (intervalDiagramTotalMap N φ) :=
  intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPrecompIso_hom _ D N φ

/-- For a homeomorphism `e : X ≃ₜ Y`, the component at the flag total of `D` of
`TopCat.KPresheaf.pushforwardIsoPullbackSymm e`, which identifies the pushforward along `e` with
the pullback along `e.symm`, is, through the identifications of the pushforward and the pullback
of the flag total with the flag totals of the pushed-forward and pulled-back diagrams, the map of
flag totals of `D` whiskered by `pushforwardIsoPullbackSymm e`. -/
theorem pushforwardIsoPullbackSymm_hom_app_intervalDiagramTotal (e : X ≃ₜ Y) :
    (pushforwardIsoPullbackSymm e).hom.app (intervalDiagramTotal D N) =
      (intervalDiagramTotalPushforwardIso _ e.isProperMap D N).inv ≫
        intervalDiagramTotalMap N (Functor.whiskerLeft D (pushforwardIsoPullbackSymm e).hom) ≫
        (intervalDiagramTotalPullbackIso _ D N).hom := by
  rw [pushforwardIsoPullbackSymm_def, Functor.mapIso_hom, Iso.eq_inv_comp]
  exact (intervalDiagramTotalMap_whiskerLeft_comp_intervalDiagramTotalPrecompIso_hom _ D N _).symm

end Pullback

/-! ### Pushforward along a map that factors through a homeomorphism -/

section PushforwardPullbackComp

variable {Y Z W : TopCat.{w}} (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)

/-- For a homeomorphism `e : X ≃ₜ Y` and proper maps `g : Y ⟶ Z`, `i : Z ⟶ W` and `f : X ⟶ W` with
`f = e ≫ g ≫ i`, the component at the flag total of `D` of
`TopCat.KPresheaf.pushforwardIsoPullbackSymmComp e pg pi pf h` is the map of flag totals between
pushforwards of `D` whiskered by it, followed by the pushforward along `i` of the identifications
of the pushforward along `g` and the pullback along `e.symm` of a flag total with the flag totals of
the pushed-forward and pulled-back diagrams. -/
theorem pushforwardIsoPullbackSymmComp_hom_app_intervalDiagramTotal (e : X ≃ₜ Y) {g : Y ⟶ Z}
    (pg : IsProperMap g) {i : Z ⟶ W} (pi : IsProperMap i) {f : X ⟶ W} (pf : IsProperMap f)
    (h : f = ofHom e.toContinuousMap ≫ g ≫ i) :
    (pushforwardIsoPullbackSymmComp e pg pi pf h).hom.app (intervalDiagramTotal D N) =
      intervalDiagramTotalPushforwardMap
          (D' := D ⋙ pullback (ofHom e.symm.toContinuousMap) ⋙ pushforward g pg) N
          (Functor.whiskerLeft D (pushforwardIsoPullbackSymmComp e pg pi pf h).hom) ≫
        (pushforward i pi).map
          ((intervalDiagramTotalPushforwardIso g pg
              (D ⋙ pullback (ofHom e.symm.toContinuousMap)) N).hom ≫
            (pushforward g pg).map
              (intervalDiagramTotalPullbackIso (ofHom e.symm.toContinuousMap) D N).hom) := by
  rw [pushforwardIsoPullbackSymmComp_def, intervalDiagramTotalPushforwardMap_def]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_comp, intervalDiagramTotalMap_comp, Category.assoc]
  rw [pushforwardEq_hom_app_intervalDiagramTotal]
  simp only [intervalDiagramTotalPushforwardMap_def, Category.assoc]
  erw [pushforwardComp_inv_app_intervalDiagramTotal]
  simp only [intervalDiagramTotalPushforwardMap_def, Category.assoc, Iso.hom_inv_id_assoc]
  erw [pushforwardIsoPullbackSymm_hom_app_intervalDiagramTotal]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom_assoc]
  refine congrArg (_ ≫ ·) ?_
  erw [NatTrans.naturality, pushforwardComp_inv_app_intervalDiagramTotal]
  simp only [intervalDiagramTotalPushforwardMap_def, Category.assoc, Iso.hom_inv_id_assoc,
    Functor.comp_map]
  -- the two sides differ only in how the whiskerings by `D` and by the pullback, and the composites
  -- of functors, are grouped
  rfl

end PushforwardPullbackComp

end TopCat.KPresheaf
