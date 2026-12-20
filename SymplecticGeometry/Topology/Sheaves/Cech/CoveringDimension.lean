/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import Mathlib.Topology.Sheaves.SheafCondition.Sites
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Ordered
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Refinement
public import TauCeti.Topology.Dimension.Covering
public import TauCeti.Topology.Sheaves.Cech.Colimit

/-!
# Čech cohomology vanishes above the covering dimension

Let `X` be a topological space of covering dimension at most `d`
(`TauCeti.HasCoveringDimensionLE X d`), and let `P` be a presheaf on `X`, with values in any
preadditive category with products and homology that has colimits over point-neighbourhood
covers, such that `P(∅) = 0`. Then the Čech cohomology `Ȟⁿ(X, P)` of Tau Ceti
(`TauCeti.Topology.cechCohomology`) vanishes for every `n > d`. Every sheaf has `P(∅) = 0`, so
this holds for sheaves.

Given a point-neighbourhood cover `V`, Tau Ceti's `TauCeti.HasCoveringDimensionLE.exists_shrinking`
shrinks the family `x ↦ V x` to an open cover `W`, indexed by the points too, in which each point
lies in at most `d + 1` members. For `n > d`, any `n + 1` members of `W` with distinct indices then
have empty intersection. Well-ordering the points, the Čech complex of `W` has zero cohomology in
degree `n` (`TauCeti.CategoryTheory.isZero_homology_cechComplexFunctor_obj_of_forall_strictMono`).
A point-neighbourhood cover `V'` refining `W` (`TauCeti.Topology.PointOpenCover.exists_refinement`)
therefore refines `V` through a map that is zero on degree `n` cohomology, and the vanishing
criterion `isZero_cechCohomology_obj_of_forall_exists_homologyMap_cechComplexMap_eq_zero`, in the
namespace `TauCeti.CategoryTheory`, concludes.

## Main results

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

universe v' u u'

namespace TauCeti

open TauCeti.Topology TauCeti.CategoryTheory

variable {X : TopCat.{u}} {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A] {d : ℕ}

/-- **Čech cohomology vanishes above the covering dimension.** On a space of covering dimension
at most `d`, the degree `n` Čech cohomology of a presheaf `P` with `P(∅) = 0` vanishes for every
`n > d`. -/
theorem HasCoveringDimensionLE.isZero_cechCohomology_obj_of_isZero (h : HasCoveringDimensionLE X d)
    (P : (Opens X)ᵒᵖ ⥤ A) (hP : IsZero (P.obj (op ⊥))) {n : ℕ} (hn : d < n) :
    IsZero ((cechCohomology X A n).obj P) := by
  refine isZero_cechCohomology_obj_of_forall_exists_homologyMap_cechComplexMap_eq_zero _ _ n P
    fun V ↦ ?_
  obtain ⟨W, hWo, hWV, hWc, hWm⟩ := h.exists_shrinking (fun x ↦ (V.opens x).isOpen)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, V.mem_opens x⟩)
  let W' (x : X) : Opens X := ⟨W x, hWo x⟩
  obtain ⟨V', ⟨ψ⟩⟩ := PointOpenCover.exists_refinement W'
    (top_unique fun y _ ↦ Opens.mem_iSup.2 (Set.mem_iUnion.1 (hWc ▸ Set.mem_univ y)))
  let φ : FormalCoproduct.mk X W' ⟶ V.toFormalCoproduct := ⟨id, fun x ↦ homOfLE (hWV x)⟩
  let : LinearOrder X := by classical exact linearOrderOfSTO WellOrderingRel
  -- `n + 1` members of `W'` with distinct indices meet nowhere: no point lies in `n + 1` members
  have hbot (a : Fin (n + 1) → X) (ha : Function.Injective a) : ⨅ j, W' (a j) = ⊥ := by
    refine eq_bot_iff.2 fun y hy ↦ absurd (hWm y) (not_le.2 ?_)
    have hsub : Set.range a ⊆ {x | y ∈ W x} := by
      rintro _ ⟨j, rfl⟩
      exact (iInf_le (fun j ↦ W' (a j)) j) hy
    refine lt_of_lt_of_le ?_ (Set.encard_le_encard hsub)
    rw [ha.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast Nat.succ_lt_succ hn
  -- so the Čech complex of `W'` has no cohomology in degree `n`
  have hz : IsZero (((cechComplexFunctor W').obj P).homology n) :=
    isZero_homology_cechComplexFunctor_obj_of_forall_strictMono W' P fun a ha ↦ by
      rwa [eq_bot_iff.2 ((le_iInf fun j ↦ leOfHom (Pi.π (fun j ↦ W' (a j)) j)).trans
        (hbot a ha.injective).le)]
  refine ⟨V', ⟨ψ ≫ φ⟩, ψ ≫ φ, ?_⟩
  rw [cechComplexMap_comp, HomologicalComplex.homologyMap_comp,
    hz.eq_of_tgt (HomologicalComplex.homologyMap (cechComplexMap P φ) n) 0, zero_comp]

/-- **Čech cohomology of a sheaf vanishes above the covering dimension.** On a space of covering
dimension at most `d`, the degree `n` Čech cohomology of a sheaf vanishes for every `n > d`. -/
theorem HasCoveringDimensionLE.isZero_cechCohomology_obj (h : HasCoveringDimensionLE X d)
    (F : TopCat.Sheaf A X) {n : ℕ} (hn : d < n) : IsZero ((cechCohomology X A n).obj F.obj) :=
  h.isZero_cechCohomology_obj_of_isZero F.obj F.isTerminalOfEmpty.isZero hn

end TauCeti
