/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Functor.QuasiIso
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# Canonical truncations of a pure homotopy K-sheaf

Let `F` be a pure homotopy K-sheaf of complexes of modules on a locally compact Hausdorff space
(`TopCat.KPresheaf.IsPure`, Pardon, Definition A.5.1). This file compares `F` with its canonical
truncations `τ^{≥0} F = F ⋙ (embeddingUpIntGE 0).truncGEFunctor _` and
`τ^{≤0} τ^{≥0} F`, the second being concentrated in degree `0`:

* `TopCat.KPresheaf.IsPure.quasiIso_πTruncGE_app`: on each compact `K`, the projection
  `F(K) ⟶ τ^{≥0} F(K)` is a quasi-isomorphism, since `F(K)` has no cohomology in negative
  degrees (Pardon, Lemma A.5.3);
* `TopCat.KPresheaf.IsPure.isHomotopyKSheaf_comp_truncGEFunctor`: `τ^{≥0} F` is a homotopy
  K-sheaf, being the quotient of `F` by an acyclic K-presheaf;
* `TopCat.KPresheaf.quasiIso_ιTruncLE_app_of_isLE`: for a K-presheaf `F` of complexes over any
  abelian category, the inclusion `τ^{≤0} τ^{≥0} F ⟶ τ^{≥0} F` is a quasi-isomorphism on each
  compact where `F` has no cohomology in positive degrees; so, when `F` is pure, it is one at
  every point and at `⊥` (`TopCat.KPresheaf.IsPure.quasiIso_ιTruncLE_app_singleton` and
  `TopCat.KPresheaf.IsPure.quasiIso_ιTruncLE_app_bot`);
* `TopCat.KPresheaf.IsPure.exists_isColimit_quasiIso_desc_truncLE`: `τ^{≤0} τ^{≥0} F`, which is
  in general not a homotopy K-sheaf, satisfies the colimit axiom of homotopy K-sheaves.

These are the steps of Pardon's proof of Proposition A.5.4 that concern one pure homotopy K-sheaf,
stated here so that they can be applied to each column of a complex of pure homotopy K-sheaves.
Tau Ceti proves the same facts, as `private` steps, inside the proof of
`TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology` (Proposition A.5.4 for one
K-sheaf); the proofs here follow those steps, for a locally compact rather than a compact space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.5 (Definition A.5.1, Lemma A.5.3 and
  Proposition A.5.4)
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w

namespace TopCat.KPresheaf

section Abelian

variable {X : TopCat.{w}} {C : Type*} [Category* C] [Abelian C]
  {F : KPresheaf (CochainComplex C ℤ) X}

/-- If `F(K)` has no cohomology in positive degrees, the inclusion of `τ^{≤0} τ^{≥0} F(K)` into
`τ^{≥0} F(K)` is a quasi-isomorphism. -/
theorem quasiIso_ιTruncLE_app_of_isLE (K : (Compacts X)ᵒᵖ) [(F.obj K).IsLE 0] :
    QuasiIso (((F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _).obj K).ιTruncLE
      (ComplexShape.embeddingUpIntLE 0)) :=
  -- the values of `τ^{≥0} F` are, by definition of `truncGEFunctor`, the truncations of those of
  -- `F`, for which `CochainComplex.isLE_truncGE` applies
  (quasiIso_ιTruncLE_iff_isSupported _ _).2 (inferInstanceAs (((F.obj K).truncGE 0).IsLE 0))

namespace IsPure

variable [T2Space X]

/-- At every point `x`, the inclusion of `τ^{≤0} τ^{≥0} F({x})` into `τ^{≥0} F({x})` is a
quasi-isomorphism, since the stalks of a pure homotopy K-sheaf have cohomology only in
degree `0`. -/
theorem quasiIso_ιTruncLE_app_singleton (hF : F.IsPure) (x : X) :
    QuasiIso (((F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _).obj (op {x})).ιTruncLE
      (ComplexShape.embeddingUpIntLE 0)) :=
  have : (F.obj (op {x})).IsLE 0 :=
    ((F.obj _).isLE_iff 0).2 fun _ hi ↦ hF.exactAt_singleton x hi.ne'
  quasiIso_ιTruncLE_app_of_isLE _

/-- The inclusion of `τ^{≤0} τ^{≥0} F(⊥)` into `τ^{≥0} F(⊥)` is a quasi-isomorphism, since
`F(⊥)` is acyclic. -/
theorem quasiIso_ιTruncLE_app_bot (hF : F.IsPure) :
    QuasiIso (((F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _).obj (op ⊥)).ιTruncLE
      (ComplexShape.embeddingUpIntLE 0)) :=
  have : (F.obj (op ⊥)).IsLE 0 := ((F.obj _).isLE_iff 0).2 fun i _ ↦ hF.acyclic_bot i
  quasiIso_ιTruncLE_app_of_isLE _

end IsPure

end Abelian

variable {X : TopCat.{w}} {R : Type w} [Ring R]
  {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}

namespace IsPure

variable [T2Space X] [WeaklyLocallyCompactSpace X]

/-- On each compact `K`, the projection of `F(K)` onto its canonical truncation `τ^{≥0} F(K)` is a
quasi-isomorphism, since a pure homotopy K-sheaf has no cohomology in negative degrees. -/
theorem quasiIso_πTruncGE_app (hF : F.IsPure) (K : (Compacts X)ᵒᵖ) :
    QuasiIso (HomologicalComplex.πTruncGE (F.obj K) (ComplexShape.embeddingUpIntGE 0)) := by
  rw [quasiIso_πTruncGE_iff_isSupported]
  exact ((F.obj K).isGE_iff 0).2 fun _ hi ↦ hF.exactAt_of_neg K.unop hi

/-- The canonical truncation `τ^{≥0} F` of a pure homotopy K-sheaf is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_comp_truncGEFunctor (hF : F.IsPure) :
    IsHomotopyKSheaf (F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _) := by
  let π : F ⟶ F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _ :=
    Functor.whiskerLeft F ((ComplexShape.embeddingUpIntGE 0).πTruncGENatTrans _)
  have (K : (Compacts X)ᵒᵖ) : Epi (π.app K) :=
    inferInstanceAs (Epi (HomologicalComplex.πTruncGE (F.obj K) (ComplexShape.embeddingUpIntGE 0)))
  have : Epi π := NatTrans.epi_of_epi_app _
  have hS : (ShortComplex.kernelSequence π).ShortExact := ⟨ShortComplex.kernelSequence_exact _⟩
  refine hS.isHomotopyKSheaf_X₃ (isHomotopyKSheaf_of_acyclic fun K ↦ ?_) hF.toIsHomotopyKSheaf
  have := hF.quasiIso_πTruncGE_app (op K)
  exact (hS.map_of_exact ((evaluation _ _).obj (op K))).acyclic_X₁ this

/-- The colimit axiom of homotopy K-sheaves for `τ^{≤0} τ^{≥0} F`: the map to its value on `K`
from a colimit of its values on the compact neighbourhoods of `K` is a quasi-isomorphism. Its
cohomology vanishes outside degree `0`, and in degree `0` it is that of the homotopy K-sheaf
`τ^{≥0} F`. -/
theorem exists_isColimit_quasiIso_desc_truncLE (hF : F.IsPure) (K : Compacts X) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙
        F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _ ⋙
          (ComplexShape.embeddingUpIntLE 0).truncLEFunctor _))
      (hc : IsColimit c),
      QuasiIso (hc.desc (coconeOfCompacts (F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _ ⋙
        (ComplexShape.embeddingUpIntLE 0).truncLEFunctor _) K)) := by
  set G := F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)
  refine exists_isColimit_quasiIso_desc_of_nonempty_isColimit_homology _ K fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    -- in degree `0`, the inclusion `τ^{≤0} G ⟶ G` is an isomorphism on cohomology
    let ι : G ⋙ (ComplexShape.embeddingUpIntLE 0).truncLEFunctor _ ⟶ G :=
      Functor.whiskerLeft G ((ComplexShape.embeddingUpIntLE 0).ιTruncLENatTrans _)
    have := (ι.isIso_whiskerRight_homologyFunctor_iff 0).2 fun L ↦
      HomologicalComplex.quasiIsoAt_ιTruncLE (G.obj L) _ (j := 0) (j' := 0) (by simp)
    obtain ⟨c, hc, _⟩ := hF.isHomotopyKSheaf_comp_truncGEFunctor.exists_isColimit_quasiIso_desc K
    exact (nonempty_isColimit_coconeOfCompacts_iff_of_iso K
      (asIso (Functor.whiskerRight ι (homologyFunctor _ _ 0)))).2
      (nonempty_isColimit_coconeOfCompacts_homology _ K hc 0)
  · -- away from degree `0`, all the cohomology groups involved vanish
    have hz (L : Compacts X) : IsZero
        ((G ⋙ (ComplexShape.embeddingUpIntLE 0).truncLEFunctor _ ⋙ homologyFunctor _ _ n).obj
          (op L)) :=
      -- the values of `G` are the truncations `τ^{≥0}` of those of `F`, by definition of
      -- `truncGEFunctor`
      have : CochainComplex.IsStrictlyGE (G.obj (op L)) 0 :=
        inferInstanceAs (((F.obj (op L)).truncGE 0).IsStrictlyGE 0)
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (CochainComplex.isZero_truncLE_X_of_ne (G.obj (op L)) 0 n hn)
    exact ⟨{ desc s := (hz K).to_ s.pt
             fac s L := (hz _).eq_of_src _ _
             uniq s m _ := (hz K).eq_of_src _ _ }⟩

end IsPure

end TopCat.KPresheaf

end
