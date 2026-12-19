/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.TotalComplex.Functor
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex
import SymplecticGeometry.Topology.Sheaves.KSheaf.ColimitAxiom
import TauCeti.Algebra.Homology.TotalComplex.MappingCone
import TauCeti.Topology.Sheaves.KSheaf.Cech.GlobalSections
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Total
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Functor.QuasiIso
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import TauCeti.Topology.Sheaves.KSheaf.ShortExact
import SymplecticGeometry.Algebra.Homology.Embedding.TruncAdditive
import SymplecticGeometry.Algebra.Homology.TotalComplex.Concentrated

/-!
# Pure homotopy K-sheaves: truncations, and the cohomology of a complex of them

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

## A complex of pure homotopy K-sheaves

Let `G` be a K-presheaf of double complexes of modules on a compact Hausdorff space, whose columns
`F_p = (G -).X p` vanish for `p ∉ [a, b]` and are pure for `a ≤ p ≤ b`: a complex
`F_a ⟶ ⋯ ⟶ F_b` of pure homotopy K-sheaves.
`TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology` identifies the
cohomology of the total complex of `F_a(X) ⟶ ⋯ ⟶ F_b(X)` with the compact-cover Čech
hypercohomology of the complex `H⁰F_a ⟶ ⋯ ⟶ H⁰F_b`, and
`homologyTotalComplexIsoCompactCoverCechHypercohomology_naturality` shows that the isomorphism is
natural in `G`. The proof applies the truncations above to every column:

1. truncating every column to degrees `≥ 0` is a quasi-isomorphism on the total complexes
   (Tau Ceti's `HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals`), and the total
   complex of the truncated columns is a homotopy K-sheaf
   (`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`), so its global sections compute its
   hypercohomology (`TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`);
2. the inclusion of the columns truncated to degree `0` induces an isomorphism on hypercohomology,
   since it is a quasi-isomorphism on the total complexes at every point and at `⊥`, and both
   total complexes satisfy the colimit axiom
   (`TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`
   and `TopCat.KPresheaf.colimitAxiomProperty_totalComplex`);
3. the total complex of the columns truncated to degree `0` is their row `0`
   (`HomologicalComplex₂.shiftFlipXIsoTotalOfIsZero`), which is the complex of the `H⁰F_p`
   (`CochainComplex.truncLETruncGEXIsoHomology`).

This follows the proof of Tau Ceti's
`TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`,
the case of a single pure homotopy K-sheaf, column by column, as Pardon does in Proposition A.5.4.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.5 (Definition A.5.1, Lemma A.5.3 and
  Proposition A.5.4)
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TauCeti.Topology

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

noncomputable section Complex

open ComplexShape HomologicalComplex₂

variable {X : TopCat.{w}} {R : Type w} [Ring R]
  (G : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X)

/-- The columns of `G` truncated to degrees `≥ 0`. -/
private abbrev truncGECols : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X :=
  G ⋙ ((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)

/-- The columns of `G` truncated to degree `0`. -/
private abbrev truncLECols : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X :=
  truncGECols G ⋙ ((embeddingUpIntLE 0).truncLEFunctor (ModuleCat.{w} R)).mapHomologicalComplex
    (up ℤ)

/-- The projection of the columns of `G` onto their truncations to degrees `≥ 0`. -/
private abbrev πCols : G ⟶ truncGECols G :=
  Functor.whiskerLeft G
    (NatTrans.mapHomologicalComplex ((embeddingUpIntGE 0).πTruncGENatTrans _) (up ℤ))

/-- The inclusion of the columns truncated to degree `0` into those truncated to degrees `≥ 0`. -/
private abbrev ιCols : truncLECols G ⟶ truncGECols G :=
  Functor.whiskerLeft (truncGECols G)
    (NatTrans.mapHomologicalComplex ((embeddingUpIntLE 0).ιTruncLENatTrans _) (up ℤ))

variable {G}

private lemma isZero_truncGECols_X {K : (Compacts X)ᵒᵖ} {p : ℤ} (h : IsZero ((G.obj K).X p)) :
    IsZero (((truncGECols G).obj K).X p) :=
  IsZero.of_epi (((G.obj K).X p).πTruncGE (embeddingUpIntGE 0)) h

private lemma isZero_truncLECols_X {K : (Compacts X)ᵒᵖ} {p : ℤ} (h : IsZero ((G.obj K).X p)) :
    IsZero (((truncLECols G).obj K).X p) :=
  IsZero.of_mono ((((truncGECols G).obj K).X p).ιTruncLE (embeddingUpIntLE 0))
    (isZero_truncGECols_X h)

/-- A double complex with its columns truncated to degree `0`. -/
private abbrev truncCols (B : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) :
    HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ) :=
  (((embeddingUpIntLE 0).truncLEFunctor _).mapHomologicalComplex (up ℤ)).obj
    ((((embeddingUpIntGE 0).truncGEFunctor _).mapHomologicalComplex (up ℤ)).obj B)

/-- The terms of a double complex whose columns are truncated to degree `0` vanish outside the
row `0`. -/
private lemma isZero_flip_X_truncCols (B : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ))
    {q : ℤ} (hq : q ≠ 0) : IsZero ((truncCols B).flip.X q) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun p ↦ ?_)
  exact (CochainComplex.isZero_truncLE_X_of_ne (CochainComplex.truncGE (B.X p) 0) 0 q hq).eq_of_src
    _ _

/-- The total complex of a double complex whose columns are truncated to degree `0` is the
complex of the cohomology in degree `0` of its columns. -/
private def totalTruncColsIso (B : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) :
    (truncCols B).total (up ℤ) ≅
      ((homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ)).obj B :=
  (HomologicalComplex₂.shiftFlipXIsoTotalOfIsZero _ 0 fun _ ↦ isZero_flip_X_truncCols B).symm ≪≫
    (shiftFunctorZero' _ (-0 : ℤ) (by simp)).app _ ≪≫
    HomologicalComplex.Hom.isoOfComponents
      (fun p ↦ CochainComplex.truncLETruncGEXIsoHomology (B.X p) 0)
      (fun p p' _ ↦ (CochainComplex.truncLETruncGEXIsoHomology_hom_naturality (B.d p p') 0).symm)

private lemma totalTruncColsIso_hom_naturality
    {B B' : HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)} (f : B ⟶ B') :
    HomologicalComplex₂.total.map ((((embeddingUpIntLE 0).truncLEFunctor _).mapHomologicalComplex
        (up ℤ)).map ((((embeddingUpIntGE 0).truncGEFunctor _).mapHomologicalComplex
          (up ℤ)).map f)) (up ℤ) ≫ (totalTruncColsIso B').hom =
      (totalTruncColsIso B).hom ≫
        ((homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ)).map f := by
  rw [← cancel_epi (HomologicalComplex₂.shiftFlipXIsoTotalOfIsZero _ 0
    fun _ ↦ isZero_flip_X_truncCols B).hom]
  simp only [totalTruncColsIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← HomologicalComplex₂.shiftFlipXIsoTotalOfIsZero_hom_naturality_assoc _ _
    (fun _ ↦ isZero_flip_X_truncCols B'), Iso.hom_inv_id_assoc]
  -- `erw`: the source of the shifted map is `(flipFunctor _ _ _).obj _`, which is `flip` only
  -- up to unfolding
  erw [NatTrans.naturality_assoc]
  congr 1
  ext p : 1
  exact CochainComplex.truncLETruncGEXIsoHomology_hom_naturality (f.f p) 0

/-- The total complex of the columns of `G` truncated to degree `0` is the complex of
K-presheaves of the cohomology in degree `0` of the columns of `G`. -/
private def totalComplexTruncLEColsIso :
    (truncLECols G).totalComplex (up ℤ) ≅
      G ⋙ (homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ) :=
  NatIso.ofComponents (fun K ↦ totalTruncColsIso (G.obj K))
    fun f ↦ totalTruncColsIso_hom_naturality (G.map f)

/- In the two following proofs, `𝟭 _` mapped to double complexes acts on `α.app K` as the
identity functor does, by definition of `Functor.mapHomologicalComplex`. -/

private lemma πCols_naturality
    {G' : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X} (α : G ⟶ G') :
    α ≫ πCols G' = πCols G ≫
      Functor.whiskerRight α
        (((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)) := by
  ext K : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  exact (NatTrans.mapHomologicalComplex ((embeddingUpIntGE 0).πTruncGENatTrans _) (up ℤ)).naturality
    (α.app K)

private lemma ιCols_naturality
    {G' : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X} (α : G ⟶ G') :
    Functor.whiskerRight (Functor.whiskerRight α
        (((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)))
        (((embeddingUpIntLE 0).truncLEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)) ≫
      ιCols G' = ιCols G ≫
      Functor.whiskerRight α
        (((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)) := by
  ext K : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  exact (NatTrans.mapHomologicalComplex ((embeddingUpIntLE 0).ιTruncLENatTrans _) (up ℤ)).naturality
    ((((embeddingUpIntGE 0).truncGEFunctor _).mapHomologicalComplex (up ℤ)).map (α.app K))

private lemma totalComplexTruncLEColsIso_hom_naturality
    {G' : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X} (α : G ⟶ G') :
    NatTrans.totalComplex (up ℤ) (Functor.whiskerRight (Functor.whiskerRight α
        (((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ)))
        (((embeddingUpIntLE 0).truncLEFunctor (ModuleCat.{w} R)).mapHomologicalComplex (up ℤ))) ≫
      totalComplexTruncLEColsIso.hom =
      totalComplexTruncLEColsIso.hom ≫ Functor.whiskerRight α
        ((homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ)) := by
  ext K : 2
  exact totalTruncColsIso_hom_naturality (α.app K)

variable [CompactSpace X] [T2Space X] {a b : ℤ}
  (hG : ∀ K p, p < a ∨ b < p → IsZero ((G.obj K).X p))
  (hpure : ∀ p, a ≤ p → p ≤ b → IsPure (G ⋙ HomologicalComplex.eval _ _ p))
include hG

include hpure in
private lemma quasiIso_totalComplex_πCols_app (K : (Compacts X)ᵒᵖ) :
    QuasiIso ((NatTrans.totalComplex (up ℤ) (πCols G)).app K) := by
  rw [NatTrans.totalComplex_app]
  refine quasiIso_total_map_of_finite_antidiagonals _ (finite_antidiagonals_of_isZero_X (hG K))
    (finite_antidiagonals_of_isZero_X fun p hp ↦ isZero_truncGECols_X (hG K p hp))
    (Or.inl fun p ↦ ?_)
  by_cases hp : p < a ∨ b < p
  · exact quasiIso_of_acyclic _ (acyclic_of_isZero _ (hG K p hp))
      (acyclic_of_isZero _ (isZero_truncGECols_X (hG K p hp)))
  · exact (hpure p (by omega) (by omega)).quasiIso_πTruncGE_app K

include hpure in
private lemma isHomotopyKSheaf_totalComplex_truncGECols :
    IsHomotopyKSheaf ((truncGECols G).totalComplex (up ℤ)) :=
  isHomotopyKSheaf_totalComplex _ a b (fun K p hp ↦ isZero_truncGECols_X (hG K p hp))
    fun p hp hp' ↦ (hpure p hp hp').isHomotopyKSheaf_comp_truncGEFunctor

include hpure in
private lemma colimitAxiomProperty_totalComplex_truncLECols :
    colimitAxiomProperty X (ModuleCat.{w} R) ((truncLECols G).totalComplex (up ℤ)) :=
  colimitAxiomProperty_totalComplex _ a b (fun K p hp ↦ isZero_truncLECols_X (hG K p hp))
    fun p hp hp' ↦
      (colimitAxiomProperty_iff _).2 (hpure p hp hp').exists_isColimit_quasiIso_desc_truncLE

omit [CompactSpace X] [T2Space X] in
private lemma quasiIso_totalComplex_ιCols_app (K : (Compacts X)ᵒᵖ)
    (hK : ∀ p, a ≤ p → p ≤ b → QuasiIso
      ((((G ⋙ HomologicalComplex.eval _ _ p) ⋙
        (embeddingUpIntGE 0).truncGEFunctor _).obj K).ιTruncLE (embeddingUpIntLE 0))) :
    QuasiIso ((NatTrans.totalComplex (up ℤ) (ιCols G)).app K) := by
  rw [NatTrans.totalComplex_app]
  refine quasiIso_total_map_of_finite_antidiagonals _
    (finite_antidiagonals_of_isZero_X fun p hp ↦ isZero_truncLECols_X (hG K p hp))
    (finite_antidiagonals_of_isZero_X fun p hp ↦ isZero_truncGECols_X (hG K p hp))
    (Or.inl fun p ↦ ?_)
  by_cases hp : p < a ∨ b < p
  · exact quasiIso_of_acyclic _ (acyclic_of_isZero _ (isZero_truncLECols_X (hG K p hp)))
      (acyclic_of_isZero _ (isZero_truncGECols_X (hG K p hp)))
  · exact hK p (by omega) (by omega)

omit [CompactSpace X] [T2Space X] in
private lemma isZero_totalComplex_truncGECols_X (K : (Compacts X)ᵒᵖ) {m : ℤ} (hm : m < a) :
    IsZero ((((truncGECols G).totalComplex (up ℤ)).obj K).X m) :=
  HomologicalComplex₂.isZero_total_X _ _ fun p q h ↦ by
    simp only [ComplexShape.π_def] at h
    by_cases hp : p < a
    · exact (HomologicalComplex.eval _ _ q).map_isZero (isZero_truncGECols_X (hG K p (Or.inl hp)))
    · exact CochainComplex.isZero_of_isStrictlyGE
        (CochainComplex.truncGE ((G.obj K).X p) 0) 0 q (by omega)

omit [CompactSpace X] [T2Space X] in
private lemma isZero_totalComplex_truncLECols_X (K : (Compacts X)ᵒᵖ) {m : ℤ} (hm : m < a) :
    IsZero ((((truncLECols G).totalComplex (up ℤ)).obj K).X m) :=
  HomologicalComplex₂.isZero_total_X _ _ fun p q h ↦ by
    simp only [ComplexShape.π_def] at h
    by_cases hp : p < a
    · exact (HomologicalComplex.eval _ _ q).map_isZero (isZero_truncLECols_X (hG K p (Or.inl hp)))
    · exact CochainComplex.isZero_truncLE_X_of_ne
        (CochainComplex.truncGE ((G.obj K).X p) 0) 0 q (by omega)

include hpure in
private lemma isIso_map_totalComplex_ιCols (m : ℤ) :
    IsIso ((compactCoverCechHypercohomology X (ModuleCat.{w} R) m).map
      (NatTrans.totalComplex (up ℤ) (ιCols G))) :=
  isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton _ a
    (fun K _ hq ↦ isZero_totalComplex_truncLECols_X hG K hq)
    (fun K _ hq ↦ isZero_totalComplex_truncGECols_X hG K hq)
    ((colimitAxiomProperty_iff _).1 (colimitAxiomProperty_totalComplex_truncLECols hG hpure))
    (isHomotopyKSheaf_totalComplex_truncGECols hG hpure).exists_isColimit_quasiIso_desc
    (quasiIso_totalComplex_ιCols_app hG _ fun p hp hp' ↦ (hpure p hp hp').quasiIso_ιTruncLE_app_bot)
    (fun x ↦ quasiIso_totalComplex_ιCols_app hG _ fun p hp hp' ↦
      (hpure p hp hp').quasiIso_ιTruncLE_app_singleton x) m

include hpure in
/-- **Pardon, Proposition A.5.4, for a complex of pure homotopy K-sheaves.** Let `G` be a
K-presheaf of double complexes of modules on a compact Hausdorff space `X`, that is a complex
`⋯ ⟶ F_p ⟶ F_(p+1) ⟶ ⋯` of K-presheaves of cochain complexes `F_p = (G -).X p`, with `F_p = 0`
for `p ∉ [a, b]` and `F_p` pure for `a ≤ p ≤ b`. Then the cohomology of the total complex of the
global sections `F_a(X) ⟶ ⋯ ⟶ F_b(X)` is the compact-cover Čech hypercohomology of the complex of
K-sheaves `H⁰F_a ⟶ ⋯ ⟶ H⁰F_b`. Pardon states this over locally compact Hausdorff spaces and
for columns in `[0, n]`; here `X` is compact, and the columns lie in any interval.

Milestone: *Cohomology of a pure homotopy sheaf* (`4CXYN`, `JWDR3@1`), the third statement. -/
def homologyTotalComplexIsoCompactCoverCechHypercohomology (m : ℤ) :
    ((G.totalComplex (up ℤ)).obj (op ⊤)).homology m ≅
      (compactCoverCechHypercohomology X (ModuleCat.{w} R) m).obj
        (G ⋙ (homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ)) :=
  have hGe := isHomotopyKSheaf_totalComplex_truncGECols hG hpure
  have := quasiIso_totalComplex_πCols_app hG hpure (op ⊤)
  have := isIso_compactCoverCechHypercohomologyAugmentation _ hGe.acyclic_bot
    (fun _ _ _ _ h ↦ hGe.quasiIso_mayerVietorisDesc h) m
  have := isIso_map_totalComplex_ιCols hG hpure m
  asIso (homologyMap ((NatTrans.totalComplex (up ℤ) (πCols G)).app (op ⊤)) m) ≪≫
    asIso (compactCoverCechHypercohomologyAugmentation _ m) ≪≫
    (asIso ((compactCoverCechHypercohomology X (ModuleCat.{w} R) m).map
      (NatTrans.totalComplex (up ℤ) (ιCols G)))).symm ≪≫
    (compactCoverCechHypercohomology X (ModuleCat.{w} R) m).mapIso totalComplexTruncLEColsIso

include hpure in
/-- The isomorphism `homologyTotalComplexIsoCompactCoverCechHypercohomology` is natural in the
K-presheaf of double complexes `G`. -/
theorem homologyTotalComplexIsoCompactCoverCechHypercohomology_naturality
    {G' : KPresheaf (HomologicalComplex₂ (ModuleCat.{w} R) (up ℤ) (up ℤ)) X} {a' b' : ℤ}
    (hG' : ∀ K p, p < a' ∨ b' < p → IsZero ((G'.obj K).X p))
    (hpure' : ∀ p, a' ≤ p → p ≤ b' → IsPure (G' ⋙ HomologicalComplex.eval _ _ p))
    (α : G ⟶ G') (m : ℤ) :
    homologyMap ((NatTrans.totalComplex (up ℤ) α).app (op ⊤)) m ≫
        (homologyTotalComplexIsoCompactCoverCechHypercohomology hG' hpure' m).hom =
      (homologyTotalComplexIsoCompactCoverCechHypercohomology hG hpure m).hom ≫
        (compactCoverCechHypercohomology X (ModuleCat.{w} R) m).map
          (Functor.whiskerRight α
            ((homologyFunctor (ModuleCat.{w} R) (up ℤ) 0).mapHomologicalComplex (up ℤ))) := by
  have := isIso_map_totalComplex_ιCols hG hpure m
  have := isIso_map_totalComplex_ιCols hG' hpure' m
  simp only [homologyTotalComplexIsoCompactCoverCechHypercohomology, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [← homologyMap_comp_assoc, ← NatTrans.comp_app, ← NatTrans.totalComplex_comp,
    πCols_naturality, NatTrans.totalComplex_comp, NatTrans.comp_app, homologyMap_comp_assoc,
    ← compactCoverCechHypercohomologyAugmentation_naturality_assoc]
  congr 2
  rw [IsIso.eq_inv_comp, ← Functor.map_comp_assoc, ← NatTrans.totalComplex_comp,
    ← ιCols_naturality, NatTrans.totalComplex_comp, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp, totalComplexTruncLEColsIso_hom_naturality]

end Complex

end TopCat.KPresheaf

end
