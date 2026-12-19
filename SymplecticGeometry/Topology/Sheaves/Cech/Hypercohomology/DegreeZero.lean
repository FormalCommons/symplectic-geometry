/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology
public import TauCeti.Topology.Sheaves.Cech.LocallyZero
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
import SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Total.ConcentratedNaturality
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence

/-!
# Čech hypercohomology of a complex whose higher cohomology is locally zero

Let `Q` be a presheaf of cochain complexes of modules on a paracompact normal space `X`, for
instance a paracompact Hausdorff space, whose values vanish in negative degrees. Suppose that in
every positive degree `q` the cohomology presheaf `V ↦ H^q(Q(V))` vanishes on the empty open, and
that each of its sections vanishes near every point of its domain. Then the cover-colimit Čech
hypercohomology of `Q` in degree `n` is the Čech cohomology in degree `n` of the presheaf
`V ↦ H^0(Q(V))`
(`TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero`).

The proof compares `Q` with its canonical truncations `τ^{≤0} Q(V)`. They form a presheaf of
complexes concentrated in degree `0`, where its value is `H^0(Q(V))`, and the inclusion
`τ^{≤0} Q ⟶ Q` is a monomorphism on every open, with cokernel `M`
(Tau Ceti's `ComplexShape.Embedding.shortComplexTruncLEFunctor`). The cohomology of `M(V)`
vanishes in degrees at most `0` and is a quotient of that of `Q(V)` in positive degrees, so the
cohomology presheaves of `M` have zero Čech cohomology, by Tau Ceti's
`TauCeti.Topology.isZero_cechCohomology_obj_of_locally_eq_zero`; hence `M` has no Čech
hypercohomology (`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`).
The long exact sequence of Čech hypercohomology then shows that the inclusion induces
isomorphisms (`TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero`), and Tau Ceti's
`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` identifies the Čech hypercohomology of the
truncation with the Čech cohomology of its degree `0` term. This adapts the proof of Tau Ceti's
`TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso`, with a
presheaf of complexes in place of a complex of sheaves and the local vanishing of its cohomology
in place of a quasi-isomorphism of sheaves, and the comparison with the truncation follows Tau
Ceti's `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`.

## Main definitions

* `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero`: the isomorphism between
  the Čech hypercohomology of `Q` and the Čech cohomology of `V ↦ H^0(Q(V))`.

## Main results

* `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality`: the
  isomorphism is natural in `Q`. It rests on the naturality of Tau Ceti's
  `TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero` in the presheaf, which
  `SymplecticGeometry.CategoryTheory.Sites.SheafCohomology.Cech.Total.ConcentratedNaturality`
  proves.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves) and Lemma 20.16.2 (tag 09V2), whose shrinking argument gives the vanishing of
  Čech cohomology for presheaves whose sections are locally zero.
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

/-- In positive degrees, the cokernel `M(V)` has the cohomology of `Q(V)` as a quotient. -/
private lemma epi_homologyMap_truncLESequence_g (V : (Opens X)ᵒᵖ) (q : ℤ) :
    Epi (homologyMap ((truncLESequence Q).g.app V) q) :=
  (Q.obj V).epi_homologyMap_shortComplexTruncLE_g _ q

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

variable [ParacompactSpace X] [NormalSpace X]

include Q in
/-- The cokernel `M` of the inclusion of the truncations has no Čech hypercohomology. -/
private lemma isZero_cechHypercohomology_truncLESequence_X₃
    (h₀ : ∀ q : ℤ, 0 < q → IsZero ((Q.obj (op ⊥)).homology q))
    (hQ : ∀ q : ℤ, 0 < q → ∀ (W : Opens X) (s : (Q ⋙ homologyFunctor _ _ q).obj (op W))
      (x : X), x ∈ W → ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
        (Q ⋙ homologyFunctor _ _ q).map (homOfLE hVW).op s = 0) (n : ℤ) :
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
  refine isZero_cechCohomology_obj_of_locally_eq_zero _ ?_ (fun W s x hx ↦ ?_) m
  · have := epi_homologyMap_truncLESequence_g Q (op ⊥) q
    -- the instance is passed by hand: instance search does not see through the values of
    -- `truncLESequence Q`, which are those of `shortComplexTruncLEFunctor` only by unfolding
    exact @IsZero.of_epi _ _ _ _ _ (homologyMap ((truncLESequence Q).g.app (op ⊥)) q) this
      (h₀ q (by omega))
  obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (epi_homologyMap_truncLESequence_g Q (op W) q) s
  obtain ⟨V, hVW, hxV, ht⟩ := hQ q (by omega) W t x hx
  refine ⟨V, hVW, hxV, ?_⟩
  have h := congrArg (fun f ↦ homologyMap f q) ((truncLESequence Q).g.naturality (homOfLE hVW).op)
  simp only [homologyMap_comp] at h
  -- the restriction of the image of `t` in `H^q(M(W))`, as a composite of maps of cohomology
  change (homologyMap ((truncLESequence Q).g.app (op W)) q ≫
    homologyMap ((truncLESequence Q).X₃.map (homOfLE hVW).op) q) t = 0
  rw [← h, ModuleCat.comp_apply]
  exact (congrArg _ ht).trans (map_zero _)

include Q in
/-- The inclusion of the truncations induces isomorphisms on Čech hypercohomology. -/
private lemma isIso_cechHypercohomology_map_truncLESequence_f
    (h₀ : ∀ q : ℤ, 0 < q → IsZero ((Q.obj (op ⊥)).homology q))
    (hQ : ∀ q : ℤ, 0 < q → ∀ (W : Opens X) (s : (Q ⋙ homologyFunctor _ _ q).obj (op W))
      (x : X), x ∈ W → ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
        (Q ⋙ homologyFunctor _ _ q).map (homOfLE hVW).op s = 0) (n : ℤ) :
    IsIso ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q).f) :=
  TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor _ (truncLESequence Q)
      fun _ _ ↦ shortExact_truncLESequence_map Q _)
    (isZero_cechHypercohomology_truncLESequence_X₃ Q h₀ hQ) n

/-- **Čech hypercohomology of a complex whose higher cohomology is locally zero.** On a
paracompact normal space `X`, let `Q` be a presheaf of complexes of modules whose values vanish
in negative degrees, and whose cohomology presheaves `V ↦ H^q(Q(V))` in positive degrees vanish
on the empty open and have every section vanishing near each point of its domain. Then the Čech
hypercohomology of `Q` in degree `n` is the Čech cohomology in degree `n` of the presheaf
`V ↦ H^0(Q(V))`. -/
def cechHypercohomologyIsoCechCohomologyHomologyZero
    (h₀ : ∀ q : ℤ, 0 < q → IsZero ((Q.obj (op ⊥)).homology q))
    (hQ : ∀ q : ℤ, 0 < q → ∀ (W : Opens X) (s : (Q ⋙ homologyFunctor _ _ q).obj (op W))
      (x : X), x ∈ W → ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
        (Q ⋙ homologyFunctor _ _ q).map (homOfLE hVW).op s = 0) (n : ℕ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).obj Q ≅
      (cechCohomology X (ModuleCat.{u} R) n).obj (Q ⋙ homologyFunctor _ _ 0) :=
  have := isIso_cechHypercohomology_map_truncLESequence_f Q h₀ hQ n
  (asIso ((cechHypercohomology X (ModuleCat.{u} R) n).map (truncLESequence Q).f)).symm ≪≫
    TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero _ _ (truncLESequence Q).X₁ 0
      (fun V _ hq ↦ isZero_truncLESequence_X₁ Q V hq) n n (zero_add _) ≪≫
    (cechCohomology X (ModuleCat.{u} R) n).mapIso
      (NatIso.ofComponents (fun V ↦ (Q.obj V).truncLEXIsoHomology 0)
        fun f ↦ CochainComplex.truncLEXIsoHomology_hom_naturality _ (Q.map f) 0)

/-- The isomorphism `cechHypercohomologyIsoCechCohomologyHomologyZero` is natural in the presheaf
of complexes. -/
lemma cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality
    {Q' : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ} [∀ V, (Q'.obj V).IsStrictlyGE 0]
    (φ : Q ⟶ Q')
    (h₀ : ∀ q : ℤ, 0 < q → IsZero ((Q.obj (op ⊥)).homology q))
    (hQ : ∀ q : ℤ, 0 < q → ∀ (W : Opens X) (s : (Q ⋙ homologyFunctor _ _ q).obj (op W))
      (x : X), x ∈ W → ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
        (Q ⋙ homologyFunctor _ _ q).map (homOfLE hVW).op s = 0)
    (h₀' : ∀ q : ℤ, 0 < q → IsZero ((Q'.obj (op ⊥)).homology q))
    (hQ' : ∀ q : ℤ, 0 < q → ∀ (W : Opens X) (s : (Q' ⋙ homologyFunctor _ _ q).obj (op W))
      (x : X), x ∈ W → ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
        (Q' ⋙ homologyFunctor _ _ q).map (homOfLE hVW).op s = 0) (n : ℕ) :
    (cechHypercohomology X (ModuleCat.{u} R) n).map φ ≫
        (cechHypercohomologyIsoCechCohomologyHomologyZero Q' h₀' hQ' n).hom =
      (cechHypercohomologyIsoCechCohomologyHomologyZero Q h₀ hQ n).hom ≫
        (cechCohomology X (ModuleCat.{u} R) n).map
          (Functor.whiskerRight φ (homologyFunctor _ _ 0)) := by
  -- the map of cokernel sequences induced by `φ`
  let ψ : truncLESequence Q ⟶ truncLESequence Q' :=
    (ShortComplex.functorEquivalence _ _).inverse.map
      (Functor.whiskerRight φ ((ComplexShape.embeddingUpIntLE 0).shortComplexTruncLEFunctor _))
  have hi := isIso_cechHypercohomology_map_truncLESequence_f Q h₀ hQ n
  have hi' := isIso_cechHypercohomology_map_truncLESequence_f Q' h₀' hQ' n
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

end TauCeti.Topology
