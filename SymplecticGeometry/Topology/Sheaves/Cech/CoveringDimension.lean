/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.Topology.Dimension.Covering
public import TauCeti.Topology.Sheaves.Cech.Colimit

/-!
# Čech cohomology vanishes above the covering dimension

Let `X` be a topological space of covering dimension at most `d`
(`TauCeti.HasCoveringDimensionLE X d`), and let `P` be a presheaf on `X`, with values in any
preadditive category with products and homology, such that `P(∅) = 0`. Then the Čech cohomology
`Ȟⁿ(X, P)` of Tau Ceti (`TauCeti.Topology.cechCohomology`) vanishes for every `n > d`. Every sheaf
has `P(∅) = 0`, so this holds for sheaves.

The argument runs through the ordered Čech complex. Let `W : κ → C` be a family in a thin
category indexed by a linearly ordered type. If `P` vanishes on every product
`W (a 0) × ⋯ × W (a n)` along a strictly increasing tuple `a`, then the degree `n` term of the
ordered Čech complex `Čₒ(W, P)` is zero, so, by Tau Ceti's homotopy equivalence
`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv` between `Čₒ(W, P)` and the Čech
complex `Č(W, P)`, the degree `n` cohomology of `Č(W, P)` is zero
(`TauCeti.CategoryTheory.isZero_homology_cechComplexFunctor_obj_of_forall_strictMono`).

Every point-neighbourhood cover `V` of `X` is refined by an open cover `𝒱`, regarded as a family
indexed by its own members, of order at most `d + 1`. This family is in turn refined by a
point-neighbourhood cover `V'`, which sends each point to a member of `𝒱` containing it
(`TauCeti.HasCoveringDimensionLE.exists_pointOpenCover_refinement`). The members of `𝒱` are
distinct, so for `n > d` any `n + 1` pairwise distinct members of `𝒱` have empty intersection.
Well-ordering the members of `𝒱` and using `P(∅) = 0`, the degree `n` cohomology of the Čech
complex of `𝒱` vanishes, so the map from the cohomology of `V` to that of `V'` factors through
zero. Every structure map of the colimit defining `Ȟⁿ(X, P)` is therefore zero.

## Main results

* `TauCeti.CategoryTheory.isZero_homology_cechComplexFunctor_obj_of_forall_strictMono`: the Čech
  complex of a linearly ordered family in a thin category has zero cohomology in degree `n` if
  the presheaf vanishes on the products along all strictly increasing tuples of length `n + 1`.
* `TauCeti.HasCoveringDimensionLE.exists_pointOpenCover_refinement`: on a space of covering
  dimension at most `d`, every point-neighbourhood cover is refined, through a family of opens of
  order at most `d + 1`, by another point-neighbourhood cover.
* `TauCeti.HasCoveringDimensionLE.isZero_cechCohomology_obj_of_isZero`: the Čech cohomology of a
  presheaf with `P(∅) = 0` vanishes above the covering dimension.
* `TauCeti.HasCoveringDimensionLE.isZero_cechCohomology_obj`: the same for sheaves.

## References

* R. Engelking, *Dimension Theory*, North-Holland, 1978, §3.1, for the covering dimension.
* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapter II, §5,
  for the alternating Čech complex.
* The Stacks Project, Cohomology of Sheaves, Section 20.23, for the ordered Čech
  complex.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [Quiver.IsThin C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A] [CategoryWithHomology A]
  {κ : Type w} [LinearOrder κ] (W : κ → C)

/-- The Čech complex `Č(W, P)` of a family `W` in a thin category, indexed by a linearly ordered
type, has zero cohomology in degree `n` if `P` vanishes on every product
`W (a 0) × ⋯ × W (a n)` along a strictly increasing tuple `a`: the degree `n` term of the ordered
Čech complex is then zero. -/
theorem isZero_homology_cechComplexFunctor_obj_of_forall_strictMono (P : Cᵒᵖ ⥤ A) {n : ℕ}
    (h : ∀ a : Fin (n + 1) → κ, StrictMono a → IsZero (P.obj (op (∏ᶜ fun j ↦ W (a j))))) :
    IsZero (((cechComplexFunctor W).obj P).homology n) := by
  have hX : IsZero (((strictMonoCechComplexFunctor W).obj P).X n) := by
    rw [IsZero.iff_id_eq_zero]
    exact strictMonoCechComplexFunctor_obj_X_hom_ext W P fun a ↦ (h a.val a.property).eq_of_tgt _ _
  exact (ShortComplex.isZero_homology_of_isZero_X₂ (S := ((strictMonoCechComplexFunctor W).obj
    P).sc n) hX).of_iso ((strictMonoCechComplexHomotopyEquiv W P).toHomologyIso n)

end TauCeti.CategoryTheory

namespace TauCeti

open TauCeti.Topology TauCeti.CategoryTheory

/-- **Refinement through a cover of finite order.** On a space of covering dimension at most `d`,
every point-neighbourhood cover `V` is refined by a family `W` of opens, which is refined by a
point-neighbourhood cover `V'`, such that any `n + 1` members of `W` with pairwise distinct
indices have empty intersection when `n > d`. -/
theorem HasCoveringDimensionLE.exists_pointOpenCover_refinement {X : Type u} [TopologicalSpace X]
    {d : ℕ} (h : HasCoveringDimensionLE X d) (V : PointOpenCover X) :
    ∃ (κ : Type u) (W : κ → Opens X) (V' : PointOpenCover X)
      (_ : V'.toFormalCoproduct ⟶ FormalCoproduct.mk κ W)
      (_ : FormalCoproduct.mk κ W ⟶ V.toFormalCoproduct),
      ∀ {n : ℕ} (a : Fin (n + 1) → κ), Function.Injective a → d < n → ⨅ j, W (a j) = ⊥ := by
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱r, h𝒱m⟩ := h.exists_refinement
    (𝒰 := Set.range fun x ↦ (V.opens x : Set X)) (by rintro _ ⟨x, rfl⟩; exact (V.opens x).isOpen)
    (Set.eq_univ_of_forall fun x ↦ ⟨_, ⟨x, rfl⟩, V.mem_opens x⟩)
  let W (s : 𝒱) : Opens X := ⟨s.val, h𝒱o s.val s.property⟩
  -- each member of `𝒱` lies in the neighbourhood of some point `r s`
  have hr₀ (s : 𝒱) : ∃ x, (s : Set X) ⊆ V.opens x := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h𝒱r s.val s.property
    exact ⟨x, hx⟩
  choose r hr using hr₀
  -- each point `y` lies in some member `p y` of `𝒱`
  have hp₀ (y : X) : ∃ s : 𝒱, y ∈ (s : Set X) := by
    obtain ⟨s, hs, hy⟩ := Set.mem_sUnion.1 (h𝒱c ▸ Set.mem_univ y)
    exact ⟨⟨s, hs⟩, hy⟩
  choose p hp using hp₀
  refine ⟨𝒱, W, ⟨fun y ↦ W (p y), hp⟩, ⟨p, fun y ↦ 𝟙 _⟩, ⟨r, fun s ↦ homOfLE (hr s)⟩, ?_⟩
  intro n a ha hdn
  refine eq_bot_iff.2 fun y hy ↦ absurd (h𝒱m y) (not_le.2 ?_)
  have hya (j : Fin (n + 1)) : y ∈ (a j : Set X) := (iInf_le (fun j ↦ W (a j)) j) hy
  -- the members `a 0, …, a n` are `n + 1` distinct members of `𝒱` containing `y`
  have hsub : Set.range (fun j ↦ (a j : Set X)) ⊆ {s | s ∈ 𝒱 ∧ y ∈ s} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(a j).property, hya j⟩
  refine lt_of_lt_of_le ?_ (Set.encard_le_encard hsub)
  have hinj : Function.Injective fun j ↦ (a j : Set X) := Subtype.val_injective.comp ha
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact_mod_cast Nat.succ_lt_succ hdn

variable {X : TopCat.{u}} {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A] {d : ℕ}

/-- **Čech cohomology vanishes above the covering dimension.** On a space of covering dimension
at most `d`, the degree `n` Čech cohomology of a presheaf `P` with `P(∅) = 0` vanishes for every
`n > d`. -/
theorem HasCoveringDimensionLE.isZero_cechCohomology_obj_of_isZero (h : HasCoveringDimensionLE X d)
    (P : (Opens X)ᵒᵖ ⥤ A) (hP : IsZero (P.obj (op ⊥))) {n : ℕ} (hn : d < n) :
    IsZero ((cechCohomology X A n).obj P) := by
  rw [IsZero.iff_id_eq_zero]
  refine cechCohomology_obj_hom_ext fun V ↦ ?_
  obtain ⟨κ, W, V', φ, ψ, hW⟩ := h.exists_pointOpenCover_refinement V
  let : LinearOrder κ := by classical exact linearOrderOfSTO WellOrderingRel
  -- the Čech complex of `W` has no cohomology in degree `n`
  have hz : IsZero (((cechComplexFunctor W).obj P).homology n) :=
    isZero_homology_cechComplexFunctor_obj_of_forall_strictMono W P fun a ha ↦ by
      rwa [eq_bot_iff.2 ((le_iInf fun j ↦ leOfHom (Pi.π (fun j ↦ W (a j)) j)).trans
        (hW a ha.injective hn).le)]
  -- so the structure map at `V` factors through zero
  have h0 : HomologicalComplex.homologyMap (cechComplexMap P (φ ≫ ψ)) n = 0 := by
    rw [cechComplexMap_comp, HomologicalComplex.homologyMap_comp,
      hz.eq_of_tgt (HomologicalComplex.homologyMap (cechComplexMap P ψ) n) 0, zero_comp]
  rw [Category.comp_id, comp_zero, ← homologyMap_cechComplexMap_comp_cechCohomologyι_app
    (E := PointOpenCover.toFormalCoproduct) (fun _ _ h ↦ h) n ⟨φ ≫ ψ⟩ (φ ≫ ψ) P, h0]
  -- the source of the structure map is the homology of the Čech complex of `V'` only after
  -- unfolding `cechCohomologyDiagram`, so `rw [zero_comp]` fails with a motive type mismatch
  exact zero_comp

/-- **Čech cohomology of a sheaf vanishes above the covering dimension.** On a space of covering
dimension at most `d`, the degree `n` Čech cohomology of a sheaf vanishes for every `n > d`. -/
theorem HasCoveringDimensionLE.isZero_cechCohomology_obj (h : HasCoveringDimensionLE X d)
    (F : TopCat.Sheaf A X) {n : ℕ} (hn : d < n) : IsZero ((cechCohomology X A n).obj F.obj) :=
  h.isZero_cechCohomology_obj_of_isZero F.obj F.isTerminalOfEmpty.isZero hn

end TauCeti
