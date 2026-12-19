/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
public import TauCeti.Topology.Sheaves.KSheaf.StalkwiseVanishing
import Mathlib.Data.Fintype.Order
import TauCeti.Topology.Sheaves.KSheaf.Total

/-!
# Homotopy colimits of K-presheaves of interval diagrams

Let `S` be a finite partially ordered set and `F` a K-presheaf on `X` of interval diagrams on `S`
of `ℤ`-graded cochain complexes: for each compact set `K` an interval diagram `F(K)`, restricting
functorially in `K`. Taking the homotopy colimit `TauCeti.IntervalDiagram.hocolim` of each `F(K)`
gives the K-presheaf of cochain complexes `F ⋙ TauCeti.IntervalDiagram.hocolimFunctor S C`, which
glues the values `K ↦ F(K)[s, t]`. This file shows that it inherits the homotopy axioms and the
local lower bound of purity from the values, without the truncation to bounded complexes that Tau
Ceti's `KSheaf/IntervalDiagram.lean` works with.

## Main results

* `TopCat.KPresheaf.isHomotopyKSheaf_comp_hocolimFunctor`: if every value `K ↦ F(K)[s, t]` is a
  homotopy K-sheaf, so is the homotopy colimit (Pardon, Lemma A.8.1, here for unbounded complexes).
  The homotopy colimit is the total complex of the flag bicomplexes, which have finitely many
  nonzero columns, the column `-p` being the coproduct of the values over the flags with `p + 1`
  vertices. Tau Ceti's `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex` (Lemma A.2.11) and
  `TopCat.KPresheaf.isHomotopyKSheaf_of_isColimit_cofan` conclude. The proof follows that of Tau
  Ceti's `TopCat.KPresheaf.isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor`,
  and the cofans of the columns follow its `flagRowCofan` and `isColimitFlagRowCofan`; with
  `ℤ`-graded values there is neither a flip of the bicomplex nor a shift of the reading degrees.
* `TopCat.KPresheaf.LocallyBoundedBelow.comp_hocolimFunctor`: if the cohomology of every value is
  locally bounded below, so is that of the homotopy colimit, with the bound lowered by
  `Nat.card S - 1` (`TauCeti.IntervalDiagram.isGE_hocolim`). The choice of a common neighbourhood
  and bound follows the proof of Tau Ceti's
  `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`.
* `TopCat.KPresheaf.quasiIso_vertexHocolimι_singleton`: at a point `x`, for subsets `U s` of `X`
  with `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, the stalk `F({x})[m, m]` at the greatest index `m` with
  `x ∈ U m` computes the stalk of the homotopy colimit, provided the stalks vanish off
  `U s ∩ U t` and the arrows shrinking an interval at its upper end are quasi-isomorphisms on
  stalks there. This is `TauCeti.IntervalDiagram.quasiIso_vertexHocolimι` (Pardon, Lemma A.7.3) for
  the order-connected set of indices `s` with `x ∈ U s`. It is the step of Pardon's Lemma A.8.2
  that the proof of Tau Ceti's
  `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest`
  takes, there for chain complexes indexed by `ℕ`, and it is stated as that proof uses it.
* `TopCat.KPresheaf.isPure_comp_hocolimFunctor_iff`: if the values are pure, the homotopy colimit
  is pure exactly when the cohomology of its stalks vanishes outside degree `0`: the other two
  conditions of purity come from `isHomotopyKSheaf_comp_hocolimFunctor` and
  `LocallyBoundedBelow.comp_hocolimFunctor`. It plays the part of Tau Ceti's
  `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`, with the
  condition in all nonzero degrees instead of the negative ones.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendices A.2, A.7 and A.8.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape Finset TauCeti
open TauCeti.IntervalDiagram

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]
  {S : Type w'} [PartialOrder S] [HasCoproducts.{w'} C]

section HomotopyKSheaf

variable (F : KPresheaf (IntervalDiagram S (CochainComplex C ℤ)) X)

/-- The degree `p` term of the flag complexes of `F`, as the cofan of the values
`K ↦ F(K)[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ`. -/
private noncomputable def flagColumnCofan (p : ℕ) :
    Cofan fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      F ⋙ (evaluation _ _).obj (op (flagInterval s.property.1)) :=
  Cofan.mk (F ⋙ flagComplexFunctor S (CochainComplex C ℤ) ⋙ HomologicalComplex.eval _ _ p)
    fun s ↦
      { app K := (F.obj K).flagComplexι s.property.1 s.property.2
        naturality _ _ h := (flagComplexι_flagComplexMap_f (F.map h) _ _).symm }

/-- The degree `p` term of the flag complexes of `F` is the coproduct of the values of `F` over the
flags with `p + 1` vertices, at every compact set, so as a K-presheaf. -/
private noncomputable def isColimitFlagColumnCofan (p : ℕ) :
    IsColimit (flagColumnCofan F p) :=
  evaluationJointlyReflectsColimits _ fun K ↦
    (isColimitMapCoconeCofanMkEquiv _ _ _).symm ((F.obj K).isColimitFlagComplexCofan p)

variable [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X]

/-- **The homotopy colimit of an interval diagram of homotopy K-sheaves is a homotopy K-sheaf**
(Pardon, Lemma A.8.1, for unbounded complexes). Let `S` be a finite partially ordered set and `F`
a K-presheaf of interval diagrams on `S` of cochain complexes. If for every interval `I` of `S`
the values `K ↦ F(K)[I]` form a homotopy K-sheaf, then the homotopy colimits
`K ↦ hocolim F(K)` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_comp_hocolimFunctor [Finite S]
    (hF : ∀ I : NonemptyInterval S, IsHomotopyKSheaf (F ⋙ (evaluation _ _).obj (op I))) :
    IsHomotopyKSheaf (F ⋙ hocolimFunctor S C) := by
  have := Fintype.ofFinite (LinearExtension S)
  let G : KPresheaf (HomologicalComplex₂ C (up ℤ) (up ℤ)) X :=
    F ⋙ flagComplexFunctor S (CochainComplex C ℤ) ⋙ (embeddingUpIntLE 0).extendFunctor _
  -- the values of `G` are the flag bicomplexes
  have (K : (Compacts X)ᵒᵖ) : (G.obj K).HasTotal (up ℤ) :=
    inferInstanceAs ((flagBicomplex (F.obj K)).HasTotal (up ℤ))
  -- `hocolimFunctor` is by definition the diagram of total complexes of the flag bicomplexes, so
  -- `F ⋙ hocolimFunctor S C` is `G.totalComplex (up ℤ)`
  refine isHomotopyKSheaf_totalComplex G (1 - Nat.card S) 0
    (fun K p hp ↦ isZero_flagBicomplex_X (F.obj K) hp) fun p hp _ ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨(-p).toNat, by omega⟩
  exact (isHomotopyKSheaf_of_isColimit_cofan (isColimitFlagColumnCofan F k) fun s ↦
    hF _).of_iso (Functor.isoWhiskerLeft (F ⋙ flagComplexFunctor S (CochainComplex C ℤ))
      ((embeddingUpIntLE 0).extendFunctorCompEvalIso _ (by simp))).symm

end HomotopyKSheaf

variable [Finite S] {F : KPresheaf (IntervalDiagram S (CochainComplex C ℤ)) X}

/-- **Locally bounded below values have a locally bounded below homotopy colimit.** Let `S` be a
finite partially ordered set and `F` a K-presheaf of interval diagrams on `S` of cochain complexes.
If the cohomology of the values `K ↦ F(K)[I]` is locally bounded below for every interval `I`, so
is that of the homotopy colimits `K ↦ hocolim F(K)`. -/
theorem LocallyBoundedBelow.comp_hocolimFunctor
    (hF : ∀ I : NonemptyInterval S, LocallyBoundedBelow (F ⋙ (evaluation _ _).obj (op I))) :
    LocallyBoundedBelow (F ⋙ hocolimFunctor S C) := by
  have : Finite (NonemptyInterval S) := Finite.of_injective _ NonemptyInterval.toProd_injective
  refine locallyBoundedBelow_iff.2 fun x ↦ ?_
  -- Near `x`, the cohomology of every value vanishes in the degrees `≤ M₀`, so that of the
  -- homotopy colimit vanishes in the degrees `≤ M₀ + 1 - Nat.card S`.
  choose U hU M hM using fun I ↦ (hF I).exists_mem_nhds x
  obtain ⟨M₀, hM₀⟩ := Finite.exists_ge M
  refine ⟨⋂ I, U I, Filter.iInter_mem.2 hU, M₀ + 1 - Nat.card S, fun K hK i hi ↦ ?_⟩
  have := isGE_hocolim (F.obj (op K)) (M₀ + 1) fun I ↦ (CochainComplex.isGE_iff _ _).2
    fun j hj ↦ hM I.unop K (hK.trans (Set.iInter_subset _ _)) j (by have := hM₀ I.unop; omega)
  rw [Functor.comp_obj, hocolimFunctor_obj]
  exact CochainComplex.exactAt_of_isGE _ (M₀ + 1 + 1 - Nat.card S) i

variable (F)

/-- **The stalk at the greatest index computes the stalk of the homotopy colimit** (Pardon,
Lemma A.7.3, at a point). Let `F` be a K-presheaf of interval diagrams of cochain complexes on a
finite partially ordered set `S`, and `U : S → Set X` with `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`. Let
`x` be a point and `m` the greatest index with `x ∈ U m`. If the stalk `F({x})[s, t]` is acyclic
whenever `x ∉ U s ∩ U t`, and every arrow `F({x})[s, t] ⟶ F({x})[s, t']` shrinking an interval at
its upper end is a quasi-isomorphism whenever `x ∈ U s ∩ U t`, then the inclusion
`F({x})[m, m] ⟶ hocolim F({x})` is a quasi-isomorphism. -/
theorem quasiIso_vertexHocolimι_singleton (U : S → Set X)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t) {x : X} {m : S}
    (hm : IsGreatest {s | x ∈ U s} m)
    (hA₀ : ∀ I : NonemptyInterval S, x ∉ U I.fst ∩ U I.snd →
      ((F.obj (op {x})).obj (op I)).Acyclic)
    (hA : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst → x ∈ U J.fst ∩ U J.snd →
      QuasiIso ((F.obj (op {x})).map (homOfLE h).op)) :
    QuasiIso ((F.obj (op {x})).vertexHocolimι m) :=
  (F.obj (op {x})).quasiIso_vertexHocolimι ⟨fun _ hs _ hu _ ht ↦ hU ht.1 ht.2 ⟨hs, hu⟩⟩ hm
    (fun I hI ↦ hA₀ I hI) fun _ _ h h' hs ht ↦ hA h h' ⟨hs, ht⟩

variable [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X]

/-- **The homotopy colimit of pure homotopy K-sheaves is pure exactly when its stalks are
concentrated in degree `0`.** Let `S` be a finite partially ordered set and `F` a K-presheaf of
interval diagrams on `S` of cochain complexes whose values `K ↦ F(K)[I]` are pure homotopy
K-sheaves. Then the homotopy colimits `K ↦ hocolim F(K)` form a pure homotopy K-sheaf if and only
if the cohomology of every stalk `hocolim F({x})` vanishes outside degree `0`. -/
theorem isPure_comp_hocolimFunctor_iff
    (hF : ∀ I : NonemptyInterval S, IsPure (F ⋙ (evaluation _ _).obj (op I))) :
    IsPure (F ⋙ hocolimFunctor S C) ↔
      ∀ (x : X) {i : ℤ}, i ≠ 0 → ((F ⋙ hocolimFunctor S C).obj (op {x})).ExactAt i :=
  ⟨fun h x _ hi ↦ h.exactAt_singleton x hi, fun h ↦
    { toIsHomotopyKSheaf :=
        isHomotopyKSheaf_comp_hocolimFunctor F fun I ↦ (hF I).toIsHomotopyKSheaf
      exactAt_singleton := h
      locallyBoundedBelow :=
        LocallyBoundedBelow.comp_hocolimFunctor fun I ↦ (hF I).locallyBoundedBelow }⟩

end TopCat.KPresheaf

end
