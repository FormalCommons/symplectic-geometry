/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.ShortExact
public import TauCeti.Algebra.Homology.TotalComplex.ObjectProperty

/-!
# The colimit axiom for K-presheaves of cochain complexes

The third axiom of a homotopy K-sheaf (Pardon, Definition A.2.5,
`TopCat.KPresheaf.IsHomotopyKSheaf`) asks that, for every compact set `K`, the map to `F(K)` from
a colimit of the `F(K')` over the compact neighbourhoods `K'` of `K` be a quasi-isomorphism. This
file isolates that axiom as a property of K-presheaves of cochain complexes,
`TopCat.KPresheaf.colimitAxiomProperty`, and shows that it passes to finite total complexes.

Some K-presheaves that are not homotopy K-sheaves still satisfy the colimit axiom, and some results
of Tau Ceti ask for this axiom alone, such as
`TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`.
`TopCat.KPresheaf.colimitAxiomProperty_totalComplex` gives this axiom for a finite total complex
whose columns satisfy it, without asking the columns to be homotopy K-sheaves.

The property is closed under isomorphisms, under extensions (Tau Ceti's
`CategoryTheory.ShortComplex.ShortExact.exists_isColimit_quasiIso_desc_X₂`) and under the shifts
`K ↦ F(K)⟦n⟧`, and contains zero, so that Tau Ceti's
`CategoryTheory.ObjectProperty.prop_totalComplex` applies to it.

This file follows Tau Ceti's treatment of the Mayer–Vietoris and homotopy K-sheaf properties, in
`TauCeti/Topology/Sheaves/KSheaf/Homotopy.lean`, `KSheaf/ShortExact.lean` and `KSheaf/Total.lean`:
`colimitAxiomProperty` and `colimitAxiomProperty_iff` adapt
`TopCat.KPresheaf.mayerVietorisProperty` and `TopCat.KPresheaf.mayerVietorisProperty_iff`;
closure under isomorphisms adapts `TopCat.KPresheaf.IsHomotopyKSheaf.of_iso`; the `ContainsZero`
instance adapts that of `TopCat.KPresheaf.isHomotopyKSheafProperty`; the
`IsClosedUnderExtensions` instance adapts that of `TopCat.KPresheaf.mayerVietorisProperty`; and
`colimitAxiomProperty_totalComplex` adapts `TopCat.KPresheaf.mayerVietorisProperty_totalComplex`.
Closure under shifts is proved directly, since the shift is an equivalence.

## Main definitions

* `TopCat.KPresheaf.colimitAxiomProperty`: the K-presheaves of cochain complexes that satisfy the
  colimit axiom at every compact set.

## Main results

* `TopCat.KPresheaf.colimitAxiomProperty_comp_shiftFunctor`: the property is preserved by shifts.
* `TopCat.KPresheaf.colimitAxiomProperty_totalComplex`: the total complex of a K-presheaf of
  double complexes with finitely many nonzero columns, each satisfying the colimit axiom,
  satisfies the colimit axiom.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.2, Definition A.2.5 and Lemma A.2.11.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]

variable (X C) in
/-- The K-presheaves of cochain complexes satisfying the colimit axiom, the third homotopy
K-sheaf axiom of Pardon (Definition A.2.5): for every compact set `K`, the map to `F(K)` from some
colimit of the `F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism. -/
def colimitAxiomProperty : ObjectProperty (KPresheaf (CochainComplex C ℤ) X) :=
  fun F ↦ ∀ K : Compacts X,
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
      QuasiIso (hc.desc (F.coconeOfCompacts K))

@[simp]
lemma colimitAxiomProperty_iff (F : KPresheaf (CochainComplex C ℤ) X) :
    colimitAxiomProperty X C F ↔ ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
        QuasiIso (hc.desc (F.coconeOfCompacts K)) :=
  Iff.rfl

/-- A homotopy K-sheaf satisfies the colimit axiom. -/
theorem IsHomotopyKSheaf.colimitAxiomProperty [T2Space X] {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : F.IsHomotopyKSheaf) : colimitAxiomProperty X C F :=
  hF.exists_isColimit_quasiIso_desc

instance : (colimitAxiomProperty X C).IsClosedUnderIsomorphisms where
  of_iso {F G} e hF K := by
    obtain ⟨c, hc, _⟩ := hF K
    -- transport the colimit cocone of `F` along `e`
    let α := Functor.isoWhiskerLeft (Set.subtypeVal_monotone K.compactNhds).functor.op e
    let hc' := (IsColimit.precomposeInvEquiv α c).symm hc
    refine ⟨(Cocone.precompose α.inv).obj c, hc', ?_⟩
    have : hc'.desc (G.coconeOfCompacts K) = hc.desc (F.coconeOfCompacts K) ≫ e.hom.app (op K) :=
      hc'.hom_ext fun L ↦ by
        rw [IsColimit.fac, ← cancel_epi (α.hom.app L)]
        simp [α]
    rw [this]
    infer_instance

/-- The K-presheaf `K ↦ F(K)⟦n⟧` satisfies the colimit axiom when `F` does, for every `n : ℤ`:
the shift is an equivalence, so it carries a colimit cocone to a colimit cocone and the map to
`F(K)` to its shift, which is again a quasi-isomorphism. -/
theorem colimitAxiomProperty_comp_shiftFunctor {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : colimitAxiomProperty X C F) (n : ℤ) :
    colimitAxiomProperty X C (F ⋙ shiftFunctor (CochainComplex C ℤ) n) := by
  intro K
  obtain ⟨c, hc, _⟩ := hF K
  let S := shiftFunctor (CochainComplex C ℤ) n
  let hc' := isColimitOfPreserves S hc
  refine ⟨S.mapCocone c, hc', ?_⟩
  have : hc'.desc (coconeOfCompacts (F ⋙ S) K) = S.map (hc.desc (F.coconeOfCompacts K)) :=
    hc'.hom_ext fun L ↦ by
      rw [IsColimit.fac, Functor.mapCocone_ι_app, ← S.map_comp, IsColimit.fac,
        coconeOfCompacts_ι_app, coconeOfCompacts_ι_app, Functor.comp_map]
  rw [this]
  infer_instance

variable [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X]

/-- A K-presheaf of acyclic cochain complexes satisfies the colimit axiom. -/
theorem colimitAxiomProperty_of_acyclic {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : ∀ K : Compacts X, (F.obj (op K)).Acyclic) : colimitAxiomProperty X C F :=
  (isHomotopyKSheaf_of_acyclic hF).colimitAxiomProperty

open ZeroObject in
instance : (colimitAxiomProperty X C).ContainsZero :=
  ⟨⟨0, isZero_zero _, colimitAxiomProperty_of_acyclic fun K ↦
    HomologicalComplex.acyclic_of_isZero _ ((isZero_zero _).obj (op K))⟩⟩

instance : (colimitAxiomProperty X C).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ K ↦ hS.exists_isColimit_quasiIso_desc_X₂ K (h₁ K) (h₃ K)⟩

/-- **The colimit axiom for finite total complexes.** Let `F` be a K-presheaf of double complexes
indexed by `ℤ × ℤ` whose columns `F_p = (F -).X p` vanish for `p ∉ [a, b]`. If every `F_p` with
`a ≤ p ≤ b` satisfies the colimit axiom, then so does the total complex `K ↦ Tot (F K)`.

The columns need not be homotopy K-sheaves: for those, Tau Ceti's
`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex` gives all three homotopy K-sheaf axioms. -/
theorem colimitAxiomProperty_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b →
      colimitAxiomProperty X C (F ⋙ HomologicalComplex.eval _ _ p)) :
    colimitAxiomProperty X C (F.totalComplex (ComplexShape.up ℤ)) :=
  (colimitAxiomProperty X C).prop_totalComplex
    (fun _ n h ↦ colimitAxiomProperty_comp_shiftFunctor h n) F a b hF hcol

end TopCat.KPresheaf

end
