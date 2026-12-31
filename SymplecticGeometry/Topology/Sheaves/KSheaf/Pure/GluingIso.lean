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
import TauCeti.Topology.Sheaves.KSheaf.LocalHom
import TauCeti.Topology.Sets.Compacts
import SymplecticGeometry.Topology.Sheaves.KSheaf.OfPresheaf
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import TauCeti.Order.SupClosed
import TauCeti.Order.Interval.Basic

/-!
# Gluing pure homotopy K-sheaves along a convex cover

Pardon's pure gluing (Lemma A.8.2) glues pure homotopy K-sheaves attached to the members `U s` of
a cover of `X` indexed by a finite join-semilattice `S`, such as the subsets of a finite set. The
cover has to be convex and closed under joins: `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, and
`U s ∩ U t ⊆ U (s ⊔ t)`. This file records these conditions as `SymplecticGeometry.IsConvexSupCover`
and shows that the homotopy colimit of the glued values is pure, with `H⁰` the K-presheaf of the
sheaf `G` that the values glue.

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
  cover `X`. This is the form of the purity in Pardon's Lemma A.8.2 from which the next theorem
  is derived.
* `TopCat.KPresheaf.isPure_comp_hocolimFunctor`: the purity in Pardon's Lemma A.8.2 as he states
  it, for cochain complexes of `R`-modules: the values are pure, `U` is a convex sup-closed cover,
  and an isomorphism `e` of interval diagrams identifies the K-presheaves of the extensions by
  zero `TopCat.Sheaf.extendByZeroIntervalDiagram` of a sheaf `G` with the `H⁰` of the values. The
  stalks of `e` on the points `{x}` (`TopCat.Presheaf.stalkIsoToKPresheafObj`) give the
  hypotheses of the previous theorem.
* `TopCat.KPresheaf.hocolimHomologyZeroIso`: under the same hypotheses, the isomorphism of Pardon's
  Lemma A.8.2 between the K-presheaf of `G` and the `H⁰` of the homotopy colimit, characterized on
  the compact subsets of each `U s` by `TopCat.KPresheaf.hocolimHomologyZeroIso_hom_app_of_le`.

The theorems `TopCat.KPresheaf.isPure_comp_hocolimFunctor_of_isGreatest` and
`TopCat.KPresheaf.isPure_comp_hocolimFunctor_of_inter_subset_sup` are the `ℤ`-graded counterparts
of Tau Ceti's
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest` and
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`
(`TauCeti/Topology/Sheaves/KSheaf/Pure/Gluing.lean`), for chain complexes indexed by `ℕ`, and
their proofs follow Tau Ceti's. Where every `U s` misses a point, the stalk of the homotopy colimit
is acyclic by `TauCeti.IntervalDiagram.acyclic_hocolim`, in place of Tau Ceti's
`TauCeti.IntervalDiagram.exactAt_extend_total`, and the stalk criterion
`TopCat.KPresheaf.isPure_comp_hocolimFunctor_iff` of `KSheaf/Hocolim.lean` plays the part of
Tau Ceti's `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`.

The isomorphism `TopCat.KPresheaf.hocolimHomologyZeroIso` follows Pardon's construction, glued
from local pieces. On a compact set `K ⊆ U s`, the counit of extension by zero along `U s` is an
isomorphism
(`TopologicalSpace.Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app`),
and the local piece is its inverse, then `e` at `[s, s]`, then the map that the inclusion of
`F(K)[s, s]` in the homotopy colimit induces on `H⁰`. Along an edge `s ≤ t` the pieces agree, as the
two vertex inclusions agree on cohomology after restriction from `F(K)[s, t]`
(`TauCeti.IntervalDiagram.homologyMap_map_vertexHocolimι_eq`), and any two indices are joined
through `s ⊔ t`. The target is a K-sheaf by purity (Tau Ceti's
`TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`), so the pieces glue
(`TopCat.KPresheaf.IsKSheaf.glueHom`). The glued morphism is an isomorphism on every point `{x}`,
where `quasiIso_vertexHocolimι_singleton` applies at the greatest `m` with `x ∈ U m`, and hence an
isomorphism (`TopCat.KPresheaf.IsKSheaf.isIso_of_forall_isIso_app_singleton`).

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
  (hF : ∀ I : NonemptyInterval S, IsPure (F ⋙ (evaluation _ _).obj (op I)))
  (G : X.Sheaf (ModuleCat.{w} R)) {U : S → Opens X} (hU : IsConvexSupCover U)
  (e : TopCat.Sheaf.extendByZeroIntervalDiagram G hU.inf_le_of_le_of_le ⋙
      sheafToPresheaf _ _ ⋙ Presheaf.toKPresheafFunctor ≅
    (F ⋙ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0)).flip)

omit [WeaklyLocallyCompactSpace X] [Finite S] in
include hF e in
/-- Off `U s ⊓ U t`, the stalk `F({x})[s, t]` is acyclic: its `H⁰` is, through `e`, the stalk of
the extension by zero, which is zero there, and the other degrees vanish by purity. -/
private theorem acyclic_obj_singleton {x : X} {I : NonemptyInterval S}
    (hx : x ∉ U I.fst ⊓ U I.snd) : ((F.obj (op {x})).obj (op I)).Acyclic := fun i ↦ by
  obtain rfl | hi := eq_or_ne i 0
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((TopCat.Sheaf.isZero_stalk_extendByZeroIntervalDiagram_obj G _ (op I) hx).of_iso
        (Presheaf.stalkIsoToKPresheafObj _ x ≪≫ (e.app (op I)).app (op {x})).symm)
  · exact (hF I).exactAt_singleton x hi

omit [WeaklyLocallyCompactSpace X] [Finite S] in
include hF e in
/-- On `U s ⊓ U t`, the arrows of the diagram `F({x})` out of `[s, t]` are quasi-isomorphisms:
both ends are concentrated in degree `0`, where the arrow is, through `e`, the arrow on stalks of
the extensions by zero. -/
private theorem quasiIso_map_singleton {x : X} {I J : NonemptyInterval S} (h : I ≤ J)
    (hx : x ∈ U J.fst ⊓ U J.snd) : QuasiIso ((F.obj (op {x})).map (homOfLE h).op) := by
  refine (quasiIso_iff _).2 fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i 0
  swap
  · exact (quasiIsoAt_iff_exactAt _ _
      ((hF J).exactAt_singleton x hi)).2 ((hF I).exactAt_singleton x hi)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight e ((evaluation _ _).obj (op {x})))
      (homOfLE h).op).1
    ((Presheaf.isIso_toKPresheafFunctorMapApp_singleton_iff _ x).2
      (TopCat.Sheaf.isIso_stalkFunctor_map_extendByZeroIntervalDiagram_map G _ (homOfLE h).op
        hx))

include hF e in
/-- **Glued pure homotopy K-sheaves are pure** (the purity in Pardon's Lemma A.8.2). Let `S` be a
finite join-semilattice, such as the subsets of a finite set, `U : S → Opens X` a convex sup-closed
cover, and `G` a sheaf of `R`-modules on `X`. Let `F` be a K-presheaf of interval diagrams on `S`
of cochain complexes of `R`-modules whose values `K ↦ F(K)[I]` are pure homotopy K-sheaves, and
let `e` identify, compatibly with the maps of the diagrams, the K-presheaf of the extension by
zero of `G` along `U s ⊓ U t` with the K-presheaf `K ↦ H⁰(F(K)[s, t])`, for every interval
`[s, t]`. Then the homotopy colimits `K ↦ hocolim F(K)` form a pure homotopy K-sheaf.

Pardon states the lemma for sheaves; here `G` enters through its K-presheaf. The identification
of `G` with the `H⁰` of the homotopy colimit, the other half of the lemma, is
`TopCat.KPresheaf.hocolimHomologyZeroIso`.

Milestone: *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`), the purity in the third
statement. -/
theorem isPure_comp_hocolimFunctor : IsPure (F ⋙ hocolimFunctor S (ModuleCat.{w} R)) :=
  isPure_comp_hocolimFunctor_of_inter_subset_sup F hF (fun s ↦ U s)
    (fun _ _ _ hst htu ↦ hU.inf_le_of_le_of_le hst htu) (fun s t ↦ hU.inf_le_sup s t)
    (fun _ _ hx ↦ acyclic_obj_singleton F hF G hU e hx)
    (fun _ _ _ h _ hx ↦ quasiIso_map_singleton F hF G hU e h hx)

variable {G}

/-- The component on a compact set `K ⊆ U s` of `hocolimHomologyZeroIso`: the inverse of the counit
of extension by zero along `U s` on `K`, then `e` at `[s, s]`, then the map that the inclusion of
`F(K)[s, s]` in the homotopy colimit induces on `H⁰`. -/
private noncomputable def hocolimHomologyZeroApp (s : S) (K : Compacts X)
    (hK : (K : Set X) ⊆ U s) :
    G.presheaf.toKPresheaf.obj (op K) ⟶
      (F ⋙ hocolimFunctor S _ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).obj
        (op K) :=
  haveI := Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app
    (U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd) G (Set.subset_inter hK hK)
  inv (Presheaf.toKPresheafFunctorMapApp
      (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
        _).counit.app G).hom K) ≫
    (e.hom.app (op (NonemptyInterval.pure s))).app (op K) ≫
      HomologicalComplex.homologyMap ((F.obj (op K)).vertexHocolimι s) 0

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- The counit of extension by zero along `U s` on `K`, followed by `hocolimHomologyZeroApp`, is `e`
at `[s, s]` followed by the map induced on `H⁰` by the inclusion in the homotopy colimit. -/
private theorem counit_comp_hocolimHomologyZeroApp (s : S) (K : Compacts X)
    (hK : (K : Set X) ⊆ U s) :
    Presheaf.toKPresheafFunctorMapApp
        (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
          _).counit.app G).hom K ≫ hocolimHomologyZeroApp F hU e s K hK =
      (e.hom.app (op (NonemptyInterval.pure s))).app (op K) ≫
        HomologicalComplex.homologyMap ((F.obj (op K)).vertexHocolimι s) 0 := by
  have := Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app
    (U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd) G (Set.subset_inter hK hK)
  exact IsIso.hom_inv_id_assoc _ _

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- `counit_comp_hocolimHomologyZeroApp` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite on the right side
-- is spelled differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the right side as `(_ ≫ _) ≫ h`.
private theorem counit_comp_hocolimHomologyZeroApp_assoc (s : S) (K : Compacts X)
    (hK : (K : Set X) ⊆ U s) {Z : ModuleCat.{w} R}
    (h : (F ⋙ hocolimFunctor S _ ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).obj (op K) ⟶ Z) :
    Presheaf.toKPresheafFunctorMapApp
        (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
          _).counit.app G).hom K ≫ hocolimHomologyZeroApp F hU e s K hK ≫ h =
      (e.hom.app (op (NonemptyInterval.pure s))).app (op K) ≫
        HomologicalComplex.homologyMap ((F.obj (op K)).vertexHocolimι s) 0 ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (counit_comp_hocolimHomologyZeroApp F hU e s K hK) h).trans (Category.assoc _ _ _)

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- The components `hocolimHomologyZeroApp` commute with the restrictions between compact subsets of
`U s`. -/
private theorem map_comp_hocolimHomologyZeroApp (s : S) {K L : Compacts X}
    (hK : (K : Set X) ⊆ U s) (h : L ≤ K) :
    G.presheaf.toKPresheaf.map (opHomOfLE h) ≫
        hocolimHomologyZeroApp F hU e s L ((SetLike.coe_subset_coe.2 h).trans hK) =
      hocolimHomologyZeroApp F hU e s K hK ≫
        (F ⋙ hocolimFunctor S _ ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).map (opHomOfLE h) := by
  have := Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app
    (U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd) G (Set.subset_inter hK hK)
  have h₁ : Presheaf.toKPresheafFunctorMapApp
        (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
          _).counit.app G).hom K ≫ G.presheaf.toKPresheaf.map (opHomOfLE h) =
      (Presheaf.toKPresheaf _).map (opHomOfLE h) ≫ Presheaf.toKPresheafFunctorMapApp
        (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
          _).counit.app G).hom L :=
    ((Presheaf.toKPresheafFunctorMap (((U (NonemptyInterval.pure s).fst ⊓
      U (NonemptyInterval.pure s).snd).extendByZeroAdjunction _).counit.app G).hom).naturality
        (opHomOfLE h)).symm
  have h₂ : (Presheaf.toKPresheaf _).map (opHomOfLE h) ≫
        (e.hom.app (op (NonemptyInterval.pure s))).app (op L) =
      (e.hom.app (op (NonemptyInterval.pure s))).app (op K) ≫
        HomologicalComplex.homologyMap
          ((F.map (opHomOfLE h)).app (op (NonemptyInterval.pure s))) 0 :=
    (e.hom.app (op (NonemptyInterval.pure s))).naturality (opHomOfLE h)
  have h₃ : HomologicalComplex.homologyMap
        ((F.map (opHomOfLE h)).app (op (NonemptyInterval.pure s))) 0 ≫
          HomologicalComplex.homologyMap ((F.obj (op L)).vertexHocolimι s) 0 =
      HomologicalComplex.homologyMap ((F.obj (op K)).vertexHocolimι s) 0 ≫
        HomologicalComplex.homologyMap (hocolimMap (F.map (opHomOfLE h))) 0 := by
    rw [← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp,
      vertexHocolimι_hocolimMap]
  rw [← cancel_epi (Presheaf.toKPresheafFunctorMapApp
      (((U (NonemptyInterval.pure s).fst ⊓ U (NonemptyInterval.pure s).snd).extendByZeroAdjunction
        _).counit.app G).hom K)]
  rw [reassoc_of% h₁, counit_comp_hocolimHomologyZeroApp, counit_comp_hocolimHomologyZeroApp_assoc]
  -- `h₂` names the value of the diagram on `[s, s]` through `sheafToPresheaf`, so it is applied
  -- up to unfolding that functor
  refine (Category.assoc _ _ _).symm.trans ((h₂ =≫ _).trans ?_)
  simp only [Functor.comp_map, hocolimFunctor_map]
  exact (Category.assoc _ _ _).trans ((_ ≫= h₃).trans (Category.assoc _ _ _).symm)

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- For an interval `I ∋ s` and a compact set `K ⊆ U I.fst ⊓ U I.snd`, the counit of extension by
zero along `U I.fst ⊓ U I.snd` on `K`, followed by `hocolimHomologyZeroApp` at `s`, is `e` at `I`
followed by the map induced on `H⁰` by `F(K)[I] ⟶ F(K)[s, s] ⟶ hocolim F(K)`. -/
private theorem counit_comp_hocolimHomologyZeroApp_of_pure_le {s : S} {I : NonemptyInterval S}
    (hsI : NonemptyInterval.pure s ≤ I) {K : Compacts X} (hK : (K : Set X) ⊆ U I.fst ⊓ U I.snd) :
    Presheaf.toKPresheafFunctorMapApp
        (((U I.fst ⊓ U I.snd).extendByZeroAdjunction _).counit.app G).hom K ≫
        hocolimHomologyZeroApp F hU e s K (hK.trans (hU.inf_le_of_le_of_le
          (NonemptyInterval.le_def.1 hsI).1 (NonemptyInterval.le_def.1 hsI).2)) =
      (e.hom.app (op I)).app (op K) ≫ HomologicalComplex.homologyMap
        ((F.obj (op K)).map (homOfLE hsI).op ≫ (F.obj (op K)).vertexHocolimι s) 0 := by
  -- the counit on `I` is the map of the diagram to `[s, s]` followed by the counit on `[s, s]`
  have h₁ : Presheaf.toKPresheafFunctorMapApp
        ((TopCat.Sheaf.extendByZeroIntervalDiagram G hU.inf_le_of_le_of_le).map
          (homOfLE hsI).op).hom K ≫
        Presheaf.toKPresheafFunctorMapApp (((U (NonemptyInterval.pure s).fst ⊓
          U (NonemptyInterval.pure s).snd).extendByZeroAdjunction _).counit.app G).hom K =
      Presheaf.toKPresheafFunctorMapApp
        (((U I.fst ⊓ U I.snd).extendByZeroAdjunction _).counit.app G).hom K :=
    (Presheaf.toKPresheafFunctorMapApp_comp _ _ K).symm.trans
      (congr_arg (fun φ ↦ Presheaf.toKPresheafFunctorMapApp φ.hom K)
        (TopCat.Sheaf.extendByZeroIntervalDiagram_map_comp_counit G hU.inf_le_of_le_of_le
          (homOfLE hsI).op))
  have h₂ : Presheaf.toKPresheafFunctorMapApp
        ((TopCat.Sheaf.extendByZeroIntervalDiagram G hU.inf_le_of_le_of_le).map
          (homOfLE hsI).op).hom K ≫ (e.hom.app (op (NonemptyInterval.pure s))).app (op K) =
      (e.hom.app (op I)).app (op K) ≫
        HomologicalComplex.homologyMap ((F.obj (op K)).map (homOfLE hsI).op) 0 :=
    congr_app (e.hom.naturality (homOfLE hsI).op) (op K)
  rw [← h₁, Category.assoc, counit_comp_hocolimHomologyZeroApp]
  -- `h₂` names the map of the diagram through `TopCat.Sheaf.extendByZeroIntervalDiagram`, so it is
  -- applied up to unfolding that diagram
  exact ((Category.assoc _ _ _).symm.trans ((h₂ =≫ _).trans (Category.assoc _ _ _))).trans
    (_ ≫= (HomologicalComplex.homologyMap_comp _ _ 0).symm)

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- Along an edge `s ≤ t`, the components `hocolimHomologyZeroApp` at `s` and at `t` agree on the
compact subsets of `U s ⊓ U t`, as the two vertex inclusions agree on `H⁰` after restriction from
`F(K)[s, t]`. -/
private theorem hocolimHomologyZeroApp_eq_of_le {s t : S} (hst : s ≤ t) (K : Compacts X)
    (hs : (K : Set X) ⊆ U s) (ht : (K : Set X) ⊆ U t) :
    hocolimHomologyZeroApp F hU e s K hs = hocolimHomologyZeroApp F hU e t K ht := by
  have hK : (K : Set X) ⊆ U (⟨(s, t), hst⟩ : NonemptyInterval S).fst ⊓
      U (⟨(s, t), hst⟩ : NonemptyInterval S).snd := Set.subset_inter hs ht
  have := Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app
    (U (⟨(s, t), hst⟩ : NonemptyInterval S).fst ⊓
      U (⟨(s, t), hst⟩ : NonemptyInterval S).snd) G hK
  rw [← cancel_epi (Presheaf.toKPresheafFunctorMapApp
      (((U (⟨(s, t), hst⟩ : NonemptyInterval S).fst ⊓
        U (⟨(s, t), hst⟩ : NonemptyInterval S).snd).extendByZeroAdjunction _).counit.app G).hom K),
    counit_comp_hocolimHomologyZeroApp_of_pure_le F hU e (s := s) (I := ⟨(s, t), hst⟩)
      (NonemptyInterval.pure_fst_le _) hK,
    counit_comp_hocolimHomologyZeroApp_of_pure_le F hU e (s := t) (I := ⟨(s, t), hst⟩)
      (NonemptyInterval.pure_snd_le _) hK]
  exact _ ≫= homologyMap_map_vertexHocolimι_eq (F.obj (op K)) hst 0

omit [T2Space X] [WeaklyLocallyCompactSpace X] in
/-- The components `hocolimHomologyZeroApp` at `s` and at `t` agree on the compact subsets of
`U s ⊓ U t`, through the edges `s ≤ s ⊔ t` and `t ≤ s ⊔ t`. -/
private theorem hocolimHomologyZeroApp_congr (s t : S) (K : Compacts X) (hs : (K : Set X) ⊆ U s)
    (ht : (K : Set X) ⊆ U t) :
    hocolimHomologyZeroApp F hU e s K hs = hocolimHomologyZeroApp F hU e t K ht :=
  have hst : (K : Set X) ⊆ U (s ⊔ t) := (Set.subset_inter hs ht).trans (hU.inf_le_sup s t)
  (hocolimHomologyZeroApp_eq_of_le F hU e le_sup_left K hs hst).trans
    (hocolimHomologyZeroApp_eq_of_le F hU e le_sup_right K ht hst).symm

include hF in
/-- The morphism of K-presheaves from `G` to the `H⁰` of the homotopy colimit glued from the
components `hocolimHomologyZeroApp` on the compact subsets of the `U s`. -/
private noncomputable def hocolimHomologyZeroHom :
    G.presheaf.toKPresheaf ⟶
      F ⋙ hocolimFunctor S _ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0 :=
  (isPure_comp_hocolimFunctor F hF G hU e).isKSheaf_homology_zero.glueHom
    (P := fun K : Compacts X ↦ ∃ s, (K : Set X) ⊆ U s)
    (fun x ↦ Compacts.exists_mem_nhds_forall_exists_subset (U := fun s ↦ (U s : Set X)) <| by
      have hx : x ∈ ⨆ s, U s := by rw [hU.iSup_eq_top]; trivial
      obtain ⟨s, hs⟩ := Opens.mem_iSup.1 hx
      exact ⟨s, (U s).isOpen.mem_nhds hs⟩)
    (fun _ _ hLK hK ↦ ⟨hK.choose, (SetLike.coe_subset_coe.2 hLK).trans hK.choose_spec⟩)
    (fun K hK ↦ hocolimHomologyZeroApp F hU e hK.choose K hK.choose_spec)
    (fun _ L hLK hK ↦ by
      rw [hocolimHomologyZeroApp_congr F hU e _ hK.choose L _
        ((SetLike.coe_subset_coe.2 hLK).trans hK.choose_spec)]
      exact map_comp_hocolimHomologyZeroApp F hU e hK.choose hK.choose_spec hLK)

include hF in
private theorem hocolimHomologyZeroHom_app (s : S) (K : Compacts X) (hK : (K : Set X) ⊆ U s) :
    (hocolimHomologyZeroHom F hF hU e).app (op K) = hocolimHomologyZeroApp F hU e s K hK :=
  (IsKSheaf.glueHom_app _ _ _ _ _ ⟨s, hK⟩).trans (hocolimHomologyZeroApp_congr F hU e _ s K _ hK)

/-- The glued morphism is an isomorphism on every point `{x}`: at the greatest `m` with `x ∈ U m`,
each of its three factors is. -/
private theorem isIso_hocolimHomologyZeroHom : IsIso (hocolimHomologyZeroHom F hF hU e) := by
  refine IsKSheaf.isIso_of_forall_isIso_app_singleton
    (Presheaf.IsSheaf.isKSheaf_toKPresheaf G.property)
    (isPure_comp_hocolimFunctor F hF G hU e).isKSheaf_homology_zero _ fun x ↦ ?_
  have hx : x ∈ ⨆ s, U s := by rw [hU.iSup_eq_top]; trivial
  obtain ⟨m, hm⟩ := SupClosed.exists_isGreatest (s := {s | x ∈ U s})
    (fun s hs u hu ↦ hU.inf_le_sup s u ⟨hs, hu⟩) (Set.toFinite _) (Opens.mem_iSup.1 hx)
  have hxm : (({x} : Compacts X) : Set X) ⊆ U m := Set.singleton_subset_iff.2 hm.1
  have := quasiIso_vertexHocolimι_singleton F (fun s ↦ (U s : Set X))
    (fun _ _ _ hst htu ↦ hU.inf_le_of_le_of_le hst htu) hm
    (fun _ hI ↦ acyclic_obj_singleton F hF G hU e hI)
    (fun _ _ h _ hJ ↦ quasiIso_map_singleton F hF G hU e h hJ)
  have := Opens.isIso_toKPresheafFunctorMapApp_extendByZeroAdjunction_counit_app
    (U (NonemptyInterval.pure m).fst ⊓ U (NonemptyInterval.pure m).snd) G
    (Set.subset_inter hxm hxm)
  have : IsIso (HomologicalComplex.homologyMap ((F.obj (op {x})).vertexHocolimι m) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).1 inferInstance
  rw [hocolimHomologyZeroHom_app F hF hU e m _ hxm, hocolimHomologyZeroApp]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance this)

/-- **The `H⁰` of glued pure homotopy K-sheaves** (the isomorphism in Pardon's Lemma A.8.2). Let
`S` be a finite join-semilattice, such as the subsets of a finite set, `U : S → Opens X` a convex
sup-closed cover of a locally compact Hausdorff space, and `G` a sheaf of `R`-modules on `X`. Let
`F` be a K-presheaf of interval diagrams on `S` of cochain complexes of `R`-modules whose values
`K ↦ F(K)[I]` are pure homotopy K-sheaves, and let `e` identify, compatibly with the maps of the
diagrams, the K-presheaf of the extension by zero of `G` along `U s ⊓ U t` with the K-presheaf
`K ↦ H⁰(F(K)[s, t])`, for every interval `[s, t]`. Then the K-presheaf of `G` is isomorphic to
`K ↦ H⁰(hocolim F(K))`, by the isomorphism that on each compact `K ⊆ U s` is the identification of
`G` with its extension by zero along `U s`, then `e` at `[s, s]`, then the map induced on `H⁰` by
the inclusion of `F(K)[s, s]` in the homotopy colimit
(`TopCat.KPresheaf.hocolimHomologyZeroIso_hom_app_of_le`).

Pardon states the lemma for sheaves; here `G` enters through its K-presheaf, and the `H⁰` of the
homotopy colimit is a K-sheaf by `TopCat.KPresheaf.isPure_comp_hocolimFunctor`, the purity half
of the lemma.

Milestone: *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`), the isomorphism in the third
statement. -/
noncomputable def hocolimHomologyZeroIso :
    G.presheaf.toKPresheaf ≅
      F ⋙ hocolimFunctor S _ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0 :=
  haveI := isIso_hocolimHomologyZeroHom F hF hU e
  asIso (hocolimHomologyZeroHom F hF hU e)

/-- On a compact set `K ⊆ U s`, the counit of extension by zero along `U s ⊓ U s` (the value of the
diagram of extensions by zero on `[s, s]`) followed by the component of `hocolimHomologyZeroIso` on
`K` is the component of `e` at `[s, s]` on `K` followed by the map that the inclusion of
`F(K)[s, s]` in the homotopy colimit induces on `H⁰`. As the counit is an isomorphism on `K`, this
determines the component of `hocolimHomologyZeroIso` on `K`. -/
theorem hocolimHomologyZeroIso_hom_app_of_le {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    Presheaf.toKPresheafFunctorMapApp (((U s ⊓ U s).extendByZeroAdjunction _).counit.app G).hom K ≫
        (hocolimHomologyZeroIso F hF hU e).hom.app (op K) =
      (e.hom.app (op (NonemptyInterval.pure s))).app (op K) ≫
        HomologicalComplex.homologyMap ((F.obj (op K)).vertexHocolimι s) 0 := by
  rw [hocolimHomologyZeroIso, asIso_hom, hocolimHomologyZeroHom_app F hF hU e s K hK]
  exact counit_comp_hocolimHomologyZeroApp F hU e s K hK

end TopCat.KPresheaf

end
