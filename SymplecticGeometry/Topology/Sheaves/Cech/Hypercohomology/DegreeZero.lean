/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology
public import TauCeti.Topology.Sheaves.Cech.LocallyZero
import SymplecticGeometry.Algebra.Homology.Embedding.CochainComplex
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Total.ConcentratedNaturality
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves

/-!
# Čech hypercohomology of a complex with Čech-acyclic higher cohomology

Let `Q` be a presheaf of cochain complexes of modules on a space `X` whose values vanish in
negative degrees. Suppose that in every positive degree `q` the cohomology presheaf
`V ↦ H^q(Q(V))` has zero Čech cohomology in every degree. Then the cover-colimit Čech
hypercohomology of `Q` in degree `n` is the Čech cohomology in degree `n` of the presheaf
`V ↦ H^0(Q(V))`
(`TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero`). On a paracompact normal
space the hypothesis holds, for instance, when those cohomology presheaves vanish on the empty open
and their sections vanish near every point, by Tau Ceti's
`TauCeti.Topology.isZero_cechCohomology_obj_of_locally_eq_zero`.

The proof compares `Q` with its canonical truncations `τ^{≤0} Q(V)`. They form a presheaf of
complexes concentrated in degree `0`, where its value is `H^0(Q(V))`, and the inclusion
`τ^{≤0} Q ⟶ Q` is a monomorphism on every open, with cokernel `M`
(Tau Ceti's `ComplexShape.Embedding.shortComplexTruncLEFunctor`). The cohomology of `M(V)`
vanishes in degrees at most `0` and is that of `Q(V)` in positive degrees (Mathlib's
`HomologicalComplex.isIso_homologyMap_shortComplexTruncLE_g`), so the cohomology presheaves of `M`
have zero Čech cohomology, and `M` has no Čech hypercohomology
(`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`).
The long exact sequence of Čech hypercohomology then shows that the inclusion induces
isomorphisms (`TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero`), and Tau Ceti's
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` identifies the Čech hypercohomology of the
truncation with the Čech cohomology of its degree `0` term. This adapts the proof of Tau Ceti's
`TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso`, with a
presheaf of complexes in place of a complex of sheaves, and the comparison with the truncation
follows Tau Ceti's `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`. The truncation
argument also follows the proof of Tau Ceti's
`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`: the short
complex of truncations is its private `truncLEShortComplex` at `c = 0`; the identification in
degree `0` is the composite in its private
`isZero_cechHypercohomology_obj_truncLEShortComplex_X₁`; the vanishing of the cohomology
presheaves of the cokernel follows its private
`isZero_cechCohomology_obj_truncGE_truncLEShortComplex_X₃`; and the short exactness of the total
complexes is the step of its private `isZero_cechHypercohomology_obj_of_lt_add`.

## Main definitions

* `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero`: the isomorphism between
  the Čech hypercohomology of `Q` and the Čech cohomology of `V ↦ H^0(Q(V))`.
* `TauCeti.Topology.homologyZeroToEvalZero`: the inclusion `H^0(Q(V)) ⟶ Q(V)^0`, as a morphism
  of presheaves.
* `TauCeti.Topology.cechComplexHomologyZeroToCechTotalComplex`: for a family `U` of opens, the
  chain map from the Čech complex of `V ↦ H^0(Q(V))` on `U`, extended by zero to the integers,
  to the total Čech complex of `Q` on `U`. It is the inverse of
  `TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero` for the truncations `τ^{≤0} Q`, followed
  by the total Čech map of the inclusion `τ^{≤0} Q ⟶ Q`.

## Main results

* `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality`: the
  isomorphism is natural in `Q`. It rests on the naturality of Tau Ceti's
  `TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` in the presheaf, which
  `SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Total.ConcentratedNaturality`
  proves.
* `TauCeti.Topology.extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f`: in each
  Čech degree `p`, the chain map is the Čech map of the inclusion `H^0(Q(V)) ⟶ Q(V)^0`
  followed by the inclusion of the term of bidegree `(p, 0)` in the total complex.
* `TauCeti.Topology.cechComplexHomologyZeroToCechTotalComplex_naturality`: the chain map is
  natural in `Q`.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  (Q : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)

/-- The cokernel sequences `τ^{≤0} Q(V) ⟶ Q(V) ⟶ M(V)` of the inclusions of the canonical
truncations, as a short complex of presheaves of complexes. -/
private abbrev truncLESequence :
    ShortComplex ((Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :=
  (ShortComplex.functorEquivalence _ _).inverse.obj
    (Q ⋙ (ComplexShape.embeddingUpIntLE 0).shortComplexTruncLEFunctor _)

/-- On each open, `truncLESequence Q` is short exact. -/
private lemma shortExact_truncLESequence_map (V : (Opens X)ᵒᵖ) :
    ((truncLESequence Q).map ((evaluation _ _).obj V)).ShortExact :=
  (Q.obj V).shortComplexTruncLE_shortExact _

/-- The cokernel `M(V)` has no cohomology in degrees at most `0`. -/
private lemma isZero_homology_truncLESequence_X₃ (V : (Opens X)ᵒᵖ) {q : ℤ} (hq : q ≤ 0) :
    IsZero ((((truncLESequence Q).X₃).obj V).homology q) :=
  have : ((truncLESequence Q).X₃.obj V).IsGE (0 + 1) :=
    (Q.obj V).isGE_shortComplexTruncLE_X₃ 0
  (CochainComplex.exactAt_of_isGE _ (0 + 1) q (by omega)).isZero_homology

variable [∀ V, (Q.obj V).IsStrictlyGE 0]

/-- The truncations `τ^{≤0} Q(V)` are concentrated in degree `0`. -/
private lemma isZero_truncLESequence_X₁ (V : (Opens X)ᵒᵖ) {q : ℤ} (hq : q ≠ 0) :
    IsZero ((((truncLESequence Q).X₁).obj V).X q) :=
  (Q.obj V).isZero_truncLE_X_of_ne 0 q hq

/-- The cokernel `M` of the inclusion of the truncations has no Čech hypercohomology. -/
private lemma isZero_cechHypercohomology_truncLESequence_X₃
    (hH : ∀ q : ℤ, 0 < q → ∀ m : ℕ, IsZero ((cechCohomology X (ModuleCat.{u} R) m).obj
      (Q ⋙ homologyFunctor _ _ q))) (n : ℤ) :
    IsZero ((cechHypercohomology X (ModuleCat.{u} R) n).obj (truncLESequence Q).X₃) := by
  refine TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) (truncLESequence Q).X₃ 0 (fun V q hq ↦ ?_)
    (fun q m ↦ ?_) n
  · have : Epi (((truncLESequence Q).g.app V).f q) :=
      ((shortExact_iff_degreewise_shortExact _).1 (shortExact_truncLESequence_map Q V) q).epi_g
    exact (CochainComplex.isZero_of_isStrictlyGE (Q.obj V) 0 q hq).of_epi
      (((truncLESequence Q).g.app V).f q)
  by_cases hq : q ≤ 0
  · exact Functor.map_isZero _ (Functor.isZero _ fun V ↦ isZero_homology_truncLESequence_X₃ Q V hq)
  -- above degree `0`, the cokernel has the cohomology presheaves of `Q`
  let π := Functor.whiskerRight (truncLESequence Q).g (homologyFunctor (ModuleCat.{u} R) _ q)
  have (V : (Opens X)ᵒᵖ) : IsIso (π.app V) :=
    (Q.obj V).isIso_homologyMap_shortComplexTruncLE_g _ q
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff 0 q).2 (by omega))
  have := NatIso.isIso_of_isIso_app π
  exact (hH q (by omega) m).of_iso ((cechCohomology X (ModuleCat.{u} R) m).mapIso (asIso π).symm)

/-- The inclusion of the truncations induces isomorphisms on Čech hypercohomology. -/
private lemma isIso_cechHypercohomology_map_truncLESequence_f
    (hH : ∀ q : ℤ, 0 < q → ∀ m : ℕ, IsZero ((cechCohomology X (ModuleCat.{u} R) m).obj
      (Q ⋙ homologyFunctor _ _ q))) (n : ℤ) :
    IsIso ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q).f) :=
  TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor _ (truncLESequence Q)
      fun _ _ ↦ shortExact_truncLESequence_map Q _)
    (isZero_cechHypercohomology_truncLESequence_X₃ Q hH) n

/-- The degree `0` terms `τ^{≤0} Q(V)^0` of the truncations are the cohomology `H^0(Q(V))`,
naturally in `V`. -/
private def truncLESequenceX₁IsoHomologyZero :
    (truncLESequence Q).X₁ ⋙ HomologicalComplex.eval _ _ 0 ≅ Q ⋙ homologyFunctor _ _ 0 :=
  NatIso.ofComponents (fun V ↦ (Q.obj V).truncLEXIsoHomology 0)
    fun f ↦ CochainComplex.truncLEXIsoHomology_hom_naturality _ (Q.map f) 0

/-- **Čech hypercohomology of a complex with Čech-acyclic higher cohomology.** Let `Q` be a
presheaf of complexes of modules on `X` whose values vanish in negative degrees, and whose
cohomology presheaves `V ↦ H^q(Q(V))` in positive degrees have zero Čech cohomology in every
degree. Then the Čech hypercohomology of `Q` in degree `n` is the Čech cohomology in degree `n`
of the presheaf `V ↦ H^0(Q(V))`. -/
def cechHypercohomologyIsoCechCohomologyHomologyZero
    (hH : ∀ q : ℤ, 0 < q → ∀ m : ℕ, IsZero ((cechCohomology X (ModuleCat.{u} R) m).obj
      (Q ⋙ homologyFunctor _ _ q))) (n : ℕ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).obj Q ≅
      (cechCohomology X (ModuleCat.{u} R) n).obj (Q ⋙ homologyFunctor _ _ 0) :=
  have := isIso_cechHypercohomology_map_truncLESequence_f Q hH n
  (asIso ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q).f)).symm ≪≫
    TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero _ _ (truncLESequence Q).X₁ 0
      (fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq) n n (zero_add _) ≪≫
    (cechCohomology X (ModuleCat.{u} R) n).mapIso (truncLESequenceX₁IsoHomologyZero Q)

/-- The isomorphism `cechHypercohomologyIsoCechCohomologyHomologyZero` is natural in the presheaf
of complexes. -/
@[reassoc]
lemma cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality
    {Q' : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ} [∀ V, (Q'.obj V).IsStrictlyGE 0]
    (φ : Q ⟶ Q')
    (hH : ∀ q : ℤ, 0 < q → ∀ m : ℕ, IsZero ((cechCohomology X (ModuleCat.{u} R) m).obj
      (Q ⋙ homologyFunctor _ _ q)))
    (hH' : ∀ q : ℤ, 0 < q → ∀ m : ℕ, IsZero ((cechCohomology X (ModuleCat.{u} R) m).obj
      (Q' ⋙ homologyFunctor _ _ q))) (n : ℕ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).map φ ≫
        (cechHypercohomologyIsoCechCohomologyHomologyZero Q' hH' n).hom =
      (cechHypercohomologyIsoCechCohomologyHomologyZero Q hH n).hom ≫
        (cechCohomology X (ModuleCat.{u} R) n).map
          (Functor.whiskerRight φ (homologyFunctor _ _ 0)) := by
  -- the map of cokernel sequences induced by `φ`
  let ψ : truncLESequence Q ⟶ truncLESequence Q' :=
    (ShortComplex.functorEquivalence _ _).inverse.map
      (Functor.whiskerRight φ ((ComplexShape.embeddingUpIntLE 0).shortComplexTruncLEFunctor _))
  have hi := isIso_cechHypercohomology_map_truncLESequence_f Q hH n
  have hi' := isIso_cechHypercohomology_map_truncLESequence_f Q' hH' n
  have key : (cechHypercohomology X (ModuleCat.{u} R) n).map ψ.τ₂ ≫
      (@asIso _ _ _ _
        ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q').f) hi').inv =
      (@asIso _ _ _ _ ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q).f)
        hi).inv ≫
        (cechHypercohomology X (ModuleCat.{u} R) n).map ψ.τ₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, asIso_hom, asIso_hom,
      ← Functor.map_comp, ← Functor.map_comp, ψ.comm₁₂]
  simp only [cechHypercohomologyIsoCechCohomologyHomologyZero]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.trans_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  erw [reassoc_of% key]
  erw [TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero_hom_naturality_assoc]
  rotate_left
  · exact fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 3
  ext V : 2
  exact CochainComplex.truncLEXIsoHomology_hom_naturality _ (φ.app V) 0

/-- The inclusion `H^0(Q(V)) ⟶ Q(V)^0` of the degree `0` cohomology, which is the kernel of the
first differential since `Q(V)` vanishes in negative degrees, as a morphism of presheaves. -/
def homologyZeroToEvalZero : Q ⋙ homologyFunctor _ _ 0 ⟶ Q ⋙ HomologicalComplex.eval _ _ 0 where
  app V := ((Q.obj V).isoHomologyπ (-1) 0 (by simp)
    ((Q.obj V).isZero_of_isStrictlyGE 0 (-1) (by omega) |>.eq_of_src _ _)).inv ≫
      (Q.obj V).iCycles 0
  naturality V W f := by
    dsimp
    rw [isoHomologyπ_inv_naturality_assoc, cyclesMap_i, Category.assoc]

/-- On an open `V`, `homologyZeroToEvalZero` is the inverse of the identification of the
cycles in degree `0` with `H^0(Q(V))`, followed by the inclusion of the cycles. -/
lemma homologyZeroToEvalZero_app (V : (Opens X)ᵒᵖ) :
    (homologyZeroToEvalZero Q).app V =
      ((Q.obj V).isoHomologyπ (-1) 0 (by simp)
        ((Q.obj V).isZero_of_isStrictlyGE 0 (-1) (by omega) |>.eq_of_src _ _)).inv ≫
        (Q.obj V).iCycles 0 :=
  (rfl)

/-- The inclusion `H^0(Q(V)) ⟶ Q(V)^0` is the inverse of `truncLEXIsoHomology` followed by the
inclusion of the truncation `τ^{≤0} Q(V)` in degree `0`. -/
private lemma truncLESequenceX₁IsoHomologyZero_inv_comp :
    (truncLESequenceX₁IsoHomologyZero Q).inv ≫
        Functor.whiskerRight (truncLESequence Q).f (HomologicalComplex.eval _ _ 0) =
      homologyZeroToEvalZero Q := by
  ext V : 2
  exact (Q.obj V).truncLEXIsoHomology_inv_comp_ιTruncLE_f 0 (-1) (by simp)

variable {ι : Type u} (U : ι → Opens X)

/-- The chain map from the Čech complex of the presheaf `V ↦ H^0(Q(V))`, extended by zero to the
integers, to the total Čech complex of `Q`. In each Čech degree it is the Čech map of the
inclusion `H^0(Q(V)) ⟶ Q(V)^0`, followed by the inclusion of the row `0` of the Čech bicomplex
(`extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f`). -/
def cechComplexHomologyZeroToCechTotalComplex :
    ((cechComplexFunctor U).obj (Q ⋙ homologyFunctor _ _ 0)).extend ComplexShape.embeddingUpNat ⟶
      (TauCeti.CategoryTheory.cechTotalComplexFunctor U).obj Q :=
  HomologicalComplex.extendMap
      ((cechComplexFunctor U).map (truncLESequenceX₁IsoHomologyZero Q).inv)
      ComplexShape.embeddingUpNat ≫
    (CochainComplex.shiftFunctorZero' _ (-0) neg_zero).inv.app
      (((cechComplexFunctor U).obj ((truncLESequence Q).X₁ ⋙ HomologicalComplex.eval _ _ 0)).extend
        ComplexShape.embeddingUpNat) ≫
    (TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero U (truncLESequence Q).X₁ 0
      (fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq)).inv ≫
    (TauCeti.CategoryTheory.cechTotalComplexFunctor U).map (truncLESequence Q).f

/-- The definition of `cechComplexHomologyZeroToCechTotalComplex`. It is private, as the
truncations it passes through are. -/
private lemma cechComplexHomologyZeroToCechTotalComplex_def :
    cechComplexHomologyZeroToCechTotalComplex Q U =
      HomologicalComplex.extendMap
          ((cechComplexFunctor U).map (truncLESequenceX₁IsoHomologyZero Q).inv)
          ComplexShape.embeddingUpNat ≫
        (CochainComplex.shiftFunctorZero' _ (-0) neg_zero).inv.app
          (((cechComplexFunctor U).obj
            ((truncLESequence Q).X₁ ⋙ HomologicalComplex.eval _ _ 0)).extend
              ComplexShape.embeddingUpNat) ≫
        (TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero U (truncLESequence Q).X₁ 0
          (fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq)).inv ≫
        (TauCeti.CategoryTheory.cechTotalComplexFunctor U).map (truncLESequence Q).f :=
  (rfl)

/-- In Čech degree `p`, the chain map `cechComplexHomologyZeroToCechTotalComplex` is the Čech map
of the inclusion `H^0(Q(V)) ⟶ Q(V)^0`, followed by the inclusion of the bidegree `(p, 0)` term
into the total Čech complex. -/
lemma extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f (p : ℕ) :
    (((cechComplexFunctor U).obj (Q ⋙ homologyFunctor _ _ 0)).extendXIso
        ComplexShape.embeddingUpNat (i := p) rfl).inv ≫
        (cechComplexHomologyZeroToCechTotalComplex Q U).f p =
      ((cechComplexFunctor U).map (homologyZeroToEvalZero Q)).f p ≫
        ((TauCeti.CategoryTheory.cechComplexFunctorMapIso U
          (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0)).inv.app Q).f p ≫
        (((cechComplexFunctor U).obj Q).extendXIso ComplexShape.embeddingUpNat
          (i := p) rfl).inv.f 0 ≫
        HomologicalComplex₂.ιTotal
          (((cechComplexFunctor U).obj Q).extend ComplexShape.embeddingUpNat)
          (ComplexShape.up ℤ) p 0 p (by simp) := by
  -- the inclusion of `H^0` factors through the truncations
  have hφ := (TauCeti.CategoryTheory.cechComplexFunctorMapIso U
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0)).inv.naturality (truncLESequence Q).f
  have key := TauCeti.CategoryTheory.extendXIso_inv_comp_cechTotalComplexIsoOfIsZero_inv_f U
    (P := (truncLESequence Q).X₁) 0 (fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq) p p (by simp)
  simp only [CochainComplex.shiftFunctorObjXIso, mul_zero, Int.negOnePow_zero, one_smul] at key
  rw [cechComplexHomologyZeroToCechTotalComplex_def, ← truncLESequenceX₁IsoHomologyZero_inv_comp]
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero'_inv_app_f]
  rw [HomologicalComplex.extendMap_f _ _ (i := p) (i' := (p : ℤ)) rfl]
  simp only [Category.assoc, reassoc_of% key, TauCeti.CategoryTheory.cechTotalComplexFunctor_map,
    HomologicalComplex₂.ιTotal_map,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl,
    HomologicalComplex.comp_f]
  have hφp := congrArg (fun φ ↦ φ.f p) hφ
  simp only [HomologicalComplex.comp_f, Functor.comp_map, Functor.whiskeringRight_obj_map,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.eval_map] at hφp
  have hext := congrArg (fun φ ↦ φ.f 0) (((cechComplexFunctor U).obj
    (truncLESequence Q).X₁).extendXIso ComplexShape.embeddingUpNat (i := p) rfl).inv_hom_id
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hext
  have hc := (cechComplexFunctor U).map_comp (truncLESequenceX₁IsoHomologyZero Q).inv
    (Functor.whiskerRight (truncLESequence Q).f (HomologicalComplex.eval _ _ 0))
  erw [Iso.inv_hom_id_assoc]
  simp only [reassoc_of% hext, ← reassoc_of% hφp]
  erw [hc, HomologicalComplex.comp_f, Category.assoc]
  -- the middle term `(truncLESequence Q).X₂` of the cokernel sequences is `Q` by definition
  rfl

variable {Q} {Q' : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ}
  [∀ V, (Q'.obj V).IsStrictlyGE 0]

/-- The inclusion `H^0(Q(V)) ⟶ Q(V)^0` is natural in the presheaf of complexes `Q`. -/
@[reassoc]
lemma homologyZeroToEvalZero_naturality (φ : Q ⟶ Q') :
    Functor.whiskerRight φ (homologyFunctor _ _ 0) ≫ homologyZeroToEvalZero Q' =
      homologyZeroToEvalZero Q ≫ Functor.whiskerRight φ (HomologicalComplex.eval _ _ 0) := by
  ext V : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, homologyZeroToEvalZero_app,
    homologyFunctor_map, HomologicalComplex.eval_map]
  rw [isoHomologyπ_inv_naturality_assoc, cyclesMap_i, Category.assoc]

/-- The chain map `cechComplexHomologyZeroToCechTotalComplex` is natural in the presheaf of
complexes `Q`. -/
@[reassoc]
lemma cechComplexHomologyZeroToCechTotalComplex_naturality (φ : Q ⟶ Q') :
    HomologicalComplex.extendMap
        ((cechComplexFunctor U).map (Functor.whiskerRight φ (homologyFunctor _ _ 0)))
        ComplexShape.embeddingUpNat ≫ cechComplexHomologyZeroToCechTotalComplex Q' U =
      cechComplexHomologyZeroToCechTotalComplex Q U ≫
        (TauCeti.CategoryTheory.cechTotalComplexFunctor U).map φ := by
  ext i : 1
  by_cases hi : ∃ p : ℕ, (p : ℤ) = i
  · obtain ⟨p, rfl⟩ := hi
    rw [← cancel_epi (((cechComplexFunctor U).obj (Q ⋙ homologyFunctor _ _ 0)).extendXIso
      ComplexShape.embeddingUpNat (i := p) rfl).inv, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl,
      Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
      extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f,
      reassoc_of% extendXIso_inv_comp_cechComplexHomologyZeroToCechTotalComplex_f,
      TauCeti.CategoryTheory.cechTotalComplexFunctor_map, HomologicalComplex₂.ιTotal_map,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := p) (i' := (p : ℤ)) rfl]
    have hext := congrArg (fun φ ↦ φ.f 0) (((cechComplexFunctor U).obj Q).extendXIso
      ComplexShape.embeddingUpNat (i := p) rfl).inv_hom_id
    have hφ := congrArg (fun ψ ↦ ψ.f p) ((TauCeti.CategoryTheory.cechComplexFunctorMapIso U
      (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0)).inv.naturality φ)
    have hi := congrArg (fun ψ ↦ ψ.f p) ((cechComplexFunctor U).congr_map
      (homologyZeroToEvalZero_naturality φ))
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Functor.comp_map,
      Functor.whiskeringRight_obj_map, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.eval_map, Functor.map_comp] at hext hφ hi
    simp only [HomologicalComplex.comp_f, Category.assoc, reassoc_of% hext, ← reassoc_of% hφ,
      reassoc_of% hi]
  · apply IsZero.eq_of_src
    exact ((cechComplexFunctor U).obj (Q ⋙ homologyFunctor _ _ 0)).isZero_extend_X
      ComplexShape.embeddingUpNat i fun p hp ↦ hi ⟨p, hp⟩

end TauCeti.Topology
