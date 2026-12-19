/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Hocolim
public import SymplecticGeometry.Topology.Sheaves.IntervalDiagram
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import SymplecticGeometry.Order.SupClosed

/-!
# Gluing pure homotopy K-sheaves along a convex cover

Pardon's pure gluing (Lemma A.8.2) glues pure homotopy K-sheaves attached to the members `U s` of
a cover of `X` indexed by a finite join-semilattice `S`, such as the subsets of a finite set. The
cover has to be convex and closed under joins: `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, and
`U s ∩ U t ⊆ U (s ⊔ t)`. This file records these conditions as `SymplecticGeometry.IsConvexSupCover`
and shows that the homotopy colimit of the glued values is pure.

## Main definitions

* `SymplecticGeometry.IsConvexSupCover U`: the family of open sets `U : S → Opens X` covers `X`,
  is convex along the order of `S`, and is closed under joins. A monotone family with a member
  equal to `X` is one (`SymplecticGeometry.isConvexSupCover_of_monotone`).

## Main results

* `TopCat.KPresheaf.isPure_comp_hocolimFunctor_of_isGreatest`: the homotopy colimit is pure if the
  values are attached to subsets `U s` as in Pardon's gluing (acyclic stalks off `U s ∩ U t`,
  quasi-isomorphisms on stalks for the arrows shrinking an interval at its upper end), the family
  `U` is convex along `S`, and at each point the indices `s` with `x ∈ U s` have a greatest
  element if there are any.
* `TopCat.KPresheaf.isPure_comp_hocolimFunctor_of_inter_subset_sup`: the same for a join-semilattice
  `S` and `U s ∩ U t ⊆ U (s ⊔ t)`, where the greatest element is the join; the `U s` need not
  cover `X`. This is the purity in Pardon's Lemma A.8.2.
* `TopCat.KPresheaf.isPure_comp_hocolimFunctor`: the purity in Pardon's Lemma A.8.2 as he states
  it, for cochain complexes of `R`-modules: the values are pure, `U` is a convex sup-closed cover,
  and an isomorphism `e` of interval diagrams identifies the K-presheaves of the extensions by
  zero `TopCat.Sheaf.extendByZeroIntervalDiagram` of a sheaf `G` with the `H⁰` of the values. The
  stalks of `e` on the points `{x}` (`TopCat.Presheaf.stalkIsoToKPresheafObj`) give the
  hypotheses of the previous theorem.

The two theorems on purity are the `ℤ`-graded counterparts of Tau Ceti's
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest` and
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`
(`TauCeti/Topology/Sheaves/KSheaf/Pure/Gluing.lean`), for chain complexes indexed by `ℕ`, and
their proofs follow Tau Ceti's. Where every `U s` misses a point, the stalk of the homotopy colimit
is acyclic by `TauCeti.IntervalDiagram.acyclic_hocolim`, in place of Tau Ceti's
`TauCeti.IntervalDiagram.exactAt_extend_total`, and the stalk criterion
`TopCat.KPresheaf.isPure_comp_hocolimFunctor_iff` of `KSheaf/Hocolim.lean` plays the part of
Tau Ceti's `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendices A.5, A.7 and A.8.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.IntervalDiagram

universe w w' v u

namespace SymplecticGeometry

/-- A family of open sets `U : S → Opens X`, indexed by a join-semilattice, is a *convex sup-closed
cover* if the `U s` cover `X`, if `U s ∩ U u ⊆ U t` whenever `s ≤ t ≤ u`, and if
`U s ∩ U t ⊆ U (s ⊔ t)`. These are the covers along which Pardon's Lemma A.8.2 glues pure homotopy
K-sheaves, for `S` the subsets of a finite set. -/
structure IsConvexSupCover {X : Type*} [TopologicalSpace X] {S : Type*} [SemilatticeSup S]
    (U : S → Opens X) : Prop where
  /-- The open sets `U s` cover `X`. -/
  iSup_eq_top : ⨆ s, U s = ⊤
  /-- The family is convex along the order of `S`. -/
  inf_le_of_le_of_le ⦃s t u : S⦄ : s ≤ t → t ≤ u → U s ⊓ U u ≤ U t
  /-- The intersection of two members lies in the member of the join. -/
  inf_le_sup (s t : S) : U s ⊓ U t ≤ U (s ⊔ t)

/-- The constant family `⊤` over a nonempty join-semilattice is a convex sup-closed cover. -/
theorem isConvexSupCover_const_top {X : Type*} [TopologicalSpace X] {S : Type*}
    [SemilatticeSup S] [Nonempty S] : IsConvexSupCover fun _ : S ↦ (⊤ : Opens X) where
  iSup_eq_top := iSup_const
  inf_le_of_le_of_le _ _ _ _ _ := inf_le_left
  inf_le_sup _ _ := inf_le_left

/-- A monotone family of open sets with a member equal to `⊤` is a convex sup-closed cover. -/
theorem isConvexSupCover_of_monotone {X : Type*} [TopologicalSpace X] {S : Type*}
    [SemilatticeSup S] {U : S → Opens X} (hU : Monotone U) {s₀ : S} (hs₀ : U s₀ = ⊤) :
    IsConvexSupCover U where
  iSup_eq_top := top_unique (hs₀ ▸ le_iSup U s₀)
  inf_le_of_le_of_le _ _ _ hst _ := inf_le_left.trans (hU hst)
  inf_le_sup _ _ := inf_le_left.trans (hU le_sup_left)

end SymplecticGeometry

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]
  {S : Type w'} [Finite S] [HasCoproducts.{w'} C]

section PartialOrder

variable [PartialOrder S] (F : KPresheaf (IntervalDiagram S (CochainComplex C ℤ)) X)

/-- **The homotopy colimit of pure homotopy K-sheaves supported along an order-connected family is
pure.** Let `S` be a finite partially ordered set and `F` a K-presheaf of interval diagrams on `S`
of cochain complexes whose values `K ↦ F(K)[I]` are pure homotopy K-sheaves. Let `U : S → Set X`
satisfy `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, and suppose that at every point `x` lying in some
`U s` the indices `s` with `x ∈ U s` have a greatest element. If the stalk `F({x})[s, t]` is
acyclic whenever `x ∉ U s ∩ U t`, and every arrow `F({x})[s, t] ⟶ F({x})[s, t']` shrinking an
interval at its upper end is a quasi-isomorphism whenever `x ∈ U s ∩ U t`, then the homotopy
colimits `K ↦ hocolim F(K)` form a pure homotopy K-sheaf. -/
theorem isPure_comp_hocolimFunctor_of_isGreatest
    (hF : ∀ I : NonemptyInterval S, IsPure (F ⋙ (evaluation _ _).obj (op I)))
    (U : S → Set X) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
    (hm : ∀ x : X, {s | x ∈ U s}.Nonempty → ∃ m, IsGreatest {s | x ∈ U s} m)
    (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
      ((F.obj (op {x})).obj (op I)).Acyclic)
    (hA : ∀ (x : X) ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      x ∈ U J.fst ∩ U J.snd → QuasiIso ((F.obj (op {x})).map (homOfLE h).op)) :
    IsPure (F ⋙ hocolimFunctor S C) := by
  refine (isPure_comp_hocolimFunctor_iff F hF).2 fun x i hi ↦ ?_
  rw [Functor.comp_obj, hocolimFunctor_obj]
  by_cases hx : {s | x ∈ U s}.Nonempty
  swap
  · -- No `U s` contains `x`, so every value of the stalk diagram at `x` is acyclic, and so is its
    -- homotopy colimit.
    exact acyclic_hocolim _ (fun I ↦ hA₀ x I.unop fun h ↦ hx ⟨_, h.1⟩) i
  obtain ⟨m, hm⟩ := hm x hx
  -- The value at the greatest index `m` computes the stalk of the homotopy colimit.
  have := quasiIso_vertexHocolimι_singleton F U hU hm (hA₀ x) (hA x)
  exact (exactAt_iff_of_quasiIsoAt ((F.obj (op {x})).vertexHocolimι m) i).1
    ((hF (NonemptyInterval.pure m)).exactAt_singleton x hi)

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup S] (F : KPresheaf (IntervalDiagram S (CochainComplex C ℤ)) X)

/-- **The homotopy colimit of pure homotopy K-sheaves glued along a sup-closed family is pure**
(the purity in Pardon's Lemma A.8.2). Let `S` be a finite join-semilattice, such as the subsets of
a finite set, and `F` a K-presheaf of interval diagrams on `S` of cochain complexes whose values
`K ↦ F(K)[I]` are pure homotopy K-sheaves. Let `U : S → Set X` satisfy `U s ∩ U u ⊆ U t` for
`s ≤ t ≤ u` and `U s ∩ U t ⊆ U (s ⊔ t)`; the `U s` need not cover `X`. If the stalk
`F({x})[s, t]` is acyclic whenever `x ∉ U s ∩ U t`, and every arrow
`F({x})[s, t] ⟶ F({x})[s, t']` shrinking an interval at its upper end is a quasi-isomorphism
whenever `x ∈ U s ∩ U t`, then the homotopy colimits `K ↦ hocolim F(K)` form a pure homotopy
K-sheaf.

Pardon states the lemma for a cover of `X` by open sets and with the values given as sheaves
extended by zero; here the hypotheses are the conditions on stalks that his proof uses, for any
family of subsets. -/
theorem isPure_comp_hocolimFunctor_of_inter_subset_sup
    (hF : ∀ I : NonemptyInterval S, IsPure (F ⋙ (evaluation _ _).obj (op I)))
    (U : S → Set X) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
    (hsup : ∀ s t : S, U s ∩ U t ⊆ U (s ⊔ t))
    (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
      ((F.obj (op {x})).obj (op I)).Acyclic)
    (hA : ∀ (x : X) ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      x ∈ U J.fst ∩ U J.snd → QuasiIso ((F.obj (op {x})).map (homOfLE h).op)) :
    IsPure (F ⋙ hocolimFunctor S C) := by
  -- The indices `s` with `x ∈ U s` form a finite set closed under `⊔`, so if there are any,
  -- their supremum is the greatest of them.
  refine isPure_comp_hocolimFunctor_of_isGreatest F hF U hU (fun x ↦
    SupClosed.exists_isGreatest (fun s hs u hu ↦ hsup s u ⟨hs, hu⟩) (Set.toFinite _)) hA₀ hA

end SemilatticeSup

end TopCat.KPresheaf

namespace TopCat.KPresheaf

open SymplecticGeometry

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {S : Type w} [Finite S]
  [SemilatticeSup S] {R : Type w} [Ring R]
  (F : KPresheaf (IntervalDiagram S (CochainComplex (ModuleCat.{w} R) ℤ)) X)

/-- **Glued pure homotopy K-sheaves are pure** (the purity in Pardon's Lemma A.8.2). Let `S` be a
finite join-semilattice, such as the subsets of a finite set, `U : S → Opens X` a convex sup-closed
cover, and `G` a sheaf of `R`-modules on `X`. Let `F` be a K-presheaf of interval diagrams on `S`
of cochain complexes of `R`-modules whose values `K ↦ F(K)[I]` are pure homotopy K-sheaves, and
let `e` identify, compatibly with the maps of the diagrams, the K-presheaf of the extension by
zero of `G` along `U s ⊓ U t` with the K-presheaf `K ↦ H⁰(F(K)[s, t])`, for every interval
`[s, t]`. Then the homotopy colimits `K ↦ hocolim F(K)` form a pure homotopy K-sheaf.

Pardon states the lemma for sheaves; here `G` enters through its K-presheaf. The identification
of `G` with the `H⁰` of the homotopy colimit, the other half of the lemma, is not part of this
statement.

Milestone: *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`), the purity in the third
statement. -/
theorem isPure_comp_hocolimFunctor
    (hF : ∀ I : NonemptyInterval S, IsPure (F ⋙ (evaluation _ _).obj (op I)))
    (G : X.Sheaf (ModuleCat.{w} R)) {U : S → Opens X} (hU : IsConvexSupCover U)
    (e : TopCat.Sheaf.extendByZeroIntervalDiagram G hU.inf_le_of_le_of_le ⋙
        sheafToPresheaf _ _ ⋙ Presheaf.toKPresheafFunctor ≅
      (F ⋙ (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0)).flip) :
    IsPure (F ⋙ hocolimFunctor S (ModuleCat.{w} R)) := by
  refine isPure_comp_hocolimFunctor_of_inter_subset_sup F hF (fun s ↦ U s)
    (fun _ _ _ hst htu ↦ hU.inf_le_of_le_of_le hst htu) (fun s t ↦ hU.inf_le_sup s t)
    (fun x I hx i ↦ ?_) (fun x I J h _ hx ↦ ?_)
  · -- Off `U s ⊓ U t`, the `H⁰` of `F({x})[s, t]` is, through the value of `e` on `{x}`, the
    -- stalk at `x` of the extension by zero, which is zero; the other degrees vanish by purity.
    obtain rfl | hi := eq_or_ne i 0
    · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        ((TopCat.Sheaf.isZero_stalk_extendByZeroIntervalDiagram_obj G _ (op I) hx).of_iso
          (Presheaf.stalkIsoToKPresheafObj _ x ≪≫ (e.app (op I)).app (op {x})).symm)
    · exact (hF I).exactAt_singleton x hi
  · -- Both ends are concentrated in degree `0`, where the arrow is, through `e`, the arrow on
    -- stalks of the extensions by zero, an isomorphism at the points of `U J.fst ⊓ U J.snd`.
    refine (quasiIso_iff _).2 fun i ↦ ?_
    obtain rfl | hi := eq_or_ne i 0
    swap
    · exact (quasiIsoAt_iff_exactAt _ _
        ((hF J).exactAt_singleton x hi)).2 ((hF I).exactAt_singleton x hi)
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (Presheaf.toKPresheafFunctorMapApp
        ((G.extendByZeroIntervalDiagram hU.inf_le_of_le_of_le).map (homOfLE h).op).hom {x}) :=
      (Presheaf.isIso_toKPresheafFunctorMapApp_singleton_iff _ x).2
        (TopCat.Sheaf.isIso_stalkFunctor_map_extendByZeroIntervalDiagram_map G _ (homOfLE h).op hx)
    have hc := congr_app (e.hom.naturality (homOfLE h).op) (op {x})
    simp only [NatTrans.comp_app, Functor.flip_map_app, Functor.comp_obj,
      Functor.whiskeringRight_obj_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      ObjectProperty.ι_map, Presheaf.toKPresheafFunctor_map, Presheaf.toKPresheafFunctorMap_app]
      at hc this
    have : IsIso ((e.hom.app (op J)).app (op {x}) ≫
        HomologicalComplex.homologyMap ((F.obj (op {x})).map (homOfLE h).op) 0) := by
      rw [← hc]
      infer_instance
    exact IsIso.of_isIso_comp_left ((e.hom.app (op J)).app (op {x})) _

end TopCat.KPresheaf

end
