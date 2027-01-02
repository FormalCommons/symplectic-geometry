/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.Shift
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The flag total of an interval diagram and the shift

Let `D` be an interval diagram, on a partially ordered set `S`, of K-presheaves of cochain
complexes on `X` (Pardon, Appendix A.7), and let `N + n = N'`. Shifting every value of `D` by
`-n` and forming Tau Ceti's flag total `TopCat.KPresheaf.intervalDiagramTotal` in the chain
degrees `N' - •` gives the shift by `-n` of the flag total of `D` formed in the chain degrees
`N - •`: `TopCat.KPresheaf.intervalDiagramTotalShiftIso`. In chain degree `i` both sides have the
summands `D[s₀, sₚ]^(N - j)` over the flags `s₀ < ⋯ < sₚ` and the degrees `p + j = i`. The shift
changes the sign of the differential of each value when `n` is odd but not that of the flag
differential, so the isomorphism is the identity on the summand of a flag with `p + 1` vertices
up to the sign `(-1)^(n * p)`
(`TopCat.KPresheaf.flagComplexι_f_ιTotal_comp_intervalDiagramTotalShiftIso_hom_app_f`); on the
one-vertex flags it has no sign.

The isomorphism is assembled from two comparisons, as Tau Ceti's
`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso` is: the values of the shifted diagram, read
in the chain degrees `N' - •`, are those of `D` read in the degrees `N - •`, up to the sign
`(-1)^(n * j)` in chain degree `j` (`TopCat.KPresheaf.intervalDiagramRestrictionShiftIso`, by
`CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso`), and the extension of a
chain complex along `embeddingUpIntLE N'` is the shift by `-n` of its extension along
`embeddingUpIntLE N`, up to the sign `(-1)^(n * q)` in cochain degree `q` (Tau Ceti's
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`). The latter is multiplied by
`(-1)^(n * N')`, which leaves the sign `(-1)^(n * p)` on each summand.

The isomorphism is natural in the diagram
(`TopCat.KPresheaf.intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalShiftIso_hom`)
and commutes with the identification of the flag total of a diagram pushed forward along a proper
map with the pushforward of the flag total
(`intervalDiagramTotalShiftIso_hom_comp_whiskerRight_intervalDiagramTotalPushforwardIso_hom`).
Together with the naturality of that identification
(`intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom`), these give
`intervalDiagramTotalPushforwardIso_inv_comp_intervalDiagramTotalMap_comp_shiftIso_hom`: a map of
flag totals from the pushforward along a proper map to a flag total on its target, the inverse of
the identification followed by the map of flag totals, commutes with maps of flag totals into
shifted diagrams followed by the isomorphism, when the maps of diagrams commute. Its special case
in which the targets are pushforwards along a second proper map too is
`intervalDiagramTotalPushforwardMap_comp_map_intervalDiagramTotalShiftIso_hom`, for the maps of
flag totals between pushforwards (`intervalDiagramTotalPushforwardMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] {S : Type w'}
  [PartialOrder S] (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) {N N' : ℤ} (n : ℤ)
  (h : N + n = N')

/-- The diagram `D` with every value shifted by `-n`, read in the chain degrees `N' - •`, is
isomorphic to `D` read in the chain degrees `N - •`, when `N + n = N'`: on a compact set `K` and
an interval `I`, by `CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso`, which
multiplies chain degree `j` by `(-1)^(n * j)`. -/
def intervalDiagramRestrictionShiftIso :
    intervalDiagramRestriction
        (D ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))) N' ≅
      intervalDiagramRestriction D N :=
  (flipFunctor _ _ _).mapIso (Functor.isoWhiskerLeft D ((Functor.whiskeringRight _ _ _).mapIso
    (CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h)))

/-- The component of the comparison at a compact set `K` and an interval `I` is the comparison of
the restrictions of `D[I](K)⟦-n⟧` and of `D[I](K)`. -/
@[simp]
theorem intervalDiagramRestrictionShiftIso_hom_app_app (K : (Compacts X)ᵒᵖ)
    (x : (NonemptyInterval S)ᵒᵖ) :
    ((intervalDiagramRestrictionShiftIso D n h).hom.app K).app x =
      (CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).hom.app
        ((D.obj x).obj K) :=
  (rfl)

/-- The component of the inverse comparison at a compact set `K` and an interval `I` is the
inverse comparison of the restrictions of `D[I](K)⟦-n⟧` and of `D[I](K)`. -/
@[simp]
theorem intervalDiagramRestrictionShiftIso_inv_app_app (K : (Compacts X)ᵒᵖ)
    (x : (NonemptyInterval S)ᵒᵖ) :
    ((intervalDiagramRestrictionShiftIso D n h).inv.app K).app x =
      (CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).inv.app
        ((D.obj x).obj K) :=
  (rfl)

variable {D} in
/-- The comparison of the readings in chain degrees is natural in the diagram: for a map
`φ : D ⟶ D'`, it carries the reading in the degrees `N' - •` of `φ` shifted by `-n` to the reading
of `φ` in the degrees `N - •`. -/
@[reassoc]
theorem intervalDiagramRestrictionMap_whiskerRight_comp_intervalDiagramRestrictionShiftIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramRestrictionMap N' (Functor.whiskerRight φ
        ((Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n)))) ≫
        (intervalDiagramRestrictionShiftIso D' n h).hom =
      (intervalDiagramRestrictionShiftIso D n h).hom ≫ intervalDiagramRestrictionMap N φ := by
  ext K x : 4
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    intervalDiagramRestrictionMap_app_app, intervalDiagramRestrictionMap_app_app,
    intervalDiagramRestrictionShiftIso_hom_app_app, intervalDiagramRestrictionShiftIso_hom_app_app]
  exact (CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso C n h).hom.naturality
    ((φ.app x).app K)

variable [HasZeroObject C] [HasFiniteCoproducts C] [HasCoproducts.{w'} C]

/-- **The flag total commutes with the shift.** For `N + n = N'`, the flag total, formed in the
chain degrees `N' - •`, of the diagram `D` with every value shifted by `-n` is the shift by `-n`
of the flag total of `D` formed in the chain degrees `N - •`. It is the identity on the summand of
each flag with `p + 1` vertices up to the sign `(-1)^(n * p)`
(`flagComplexι_f_ιTotal_comp_intervalDiagramTotalShiftIso_hom_app_f`). -/
def intervalDiagramTotalShiftIso :
    intervalDiagramTotal
        (D ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))) N' ≅
      intervalDiagramTotal D N ⋙ shiftFunctor (CochainComplex C ℤ) (-n) :=
  Functor.isoWhiskerRight (intervalDiagramRestrictionShiftIso D n h)
      (IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N').extendFunctor C) ≪≫
    Functor.isoWhiskerLeft (intervalDiagramRestriction D N ⋙ IntervalDiagram.totalFunctor S C)
      ((n * N').negOnePow •
        CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n) (by omega))

/-- On a compact set `K`, the isomorphism is the extension along `embeddingUpIntLE N'` of the map
of flag totals induced by `intervalDiagramRestrictionShiftIso`, followed by `(-1)^(n * N')` times
the comparison `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift` of the readings of the flag
total of `D` on `K` in the cochain degrees `N' - •` and `N - •`. -/
theorem intervalDiagramTotalShiftIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalShiftIso D n h).hom.app K =
      HomologicalComplex.extendMap
          (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).hom.app K))
          (embeddingUpIntLE N') ≫
        ((n * N').negOnePow •
          (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n) (n := N) (n' := N')
            (by omega)).hom.app
            ((intervalDiagramRestriction D N).obj K).total) :=
  (rfl)

/-- On a compact set `K`, the inverse isomorphism is `(-1)^(n * N')` times the inverse of the
comparison `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`, followed by the extension along
`embeddingUpIntLE N'` of the map of flag totals induced by the inverse of
`intervalDiagramRestrictionShiftIso`. -/
theorem intervalDiagramTotalShiftIso_inv_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalShiftIso D n h).inv.app K =
      (n * N').negOnePow •
          (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n) (n := N) (n' := N')
            (by omega)).inv.app
            ((intervalDiagramRestriction D N).obj K).total ≫
        HomologicalComplex.extendMap
          (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).inv.app K))
          (embeddingUpIntLE N') := by
  have e : (HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).hom.app K))
        (embeddingUpIntLE N') ≫
      ((n * N').negOnePow •
        (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n) (n := N) (n' := N')
          (by omega)).hom.app ((intervalDiagramRestriction D N).obj K).total)) ≫
      ((n * N').negOnePow •
          (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n) (n := N) (n' := N')
            (by omega)).inv.app ((intervalDiagramRestriction D N).obj K).total ≫
        HomologicalComplex.extendMap
          (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).inv.app K))
          (embeddingUpIntLE N')) = 𝟙 _ := by
    simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp, smul_smul,
      Int.units_mul_self, one_smul, Iso.hom_inv_id_app_assoc, ← HomologicalComplex.extendMap_comp,
      ← IntervalDiagram.totalMap_comp, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      IntervalDiagram.totalMap_id, HomologicalComplex.extendMap_id]
  -- `e` is the identity `hom ≫ inv = 𝟙` on `K`, with `intervalDiagramTotalShiftIso_hom_app` for
  -- `hom`, stated between the unfolded objects so that `simp` can cancel; the folded objects of
  -- `intervalDiagramTotal` agree with them by definition.
  exact Iso.inv_ext (f := (intervalDiagramTotalShiftIso D n h).app K) e

/-- **The isomorphism in each degree.** In the cochain degree `q = N' - i`, the isomorphism on a
compact set `K` is `(-1)^(n * (q - N'))` times the composite of the identification of the term of
degree `q` with the term of chain degree `i` of the flag total of the shifted diagram, the map of
flag totals induced by `intervalDiagramRestrictionShiftIso` in chain degree `i`, the
identification with the term of degree `q - n` of the flag total of `D`, and the identification of
that term with the term of degree `q` of its shift by `-n`. -/
theorem intervalDiagramTotalShiftIso_hom_app_f (K : (Compacts X)ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (embeddingUpIntLE N').f i = q) (hq' : (embeddingUpIntLE N).f i = q + -n) :
    ((intervalDiagramTotalShiftIso D n h).hom.app K).f q =
      (n * (q - N')).negOnePow •
        ((((intervalDiagramRestriction (D ⋙ (Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex C ℤ) (-n))) N').obj K).total.extendXIso _ hq).hom ≫
          (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).hom.app K)).f i ≫
          (((intervalDiagramRestriction D N).obj K).total.extendXIso _ hq').inv ≫
          (CochainComplex.shiftFunctorObjXIso
            (((intervalDiagramRestriction D N).obj K).total.extend (embeddingUpIntLE N)) (-n) q _
              rfl).inv) := by
  have hsign : (n * (q - N')).negOnePow = (n * N').negOnePow * (q * -n).negOnePow :=
    (negOnePow_mul_negOnePow_of_even ⟨n * N' - n * q, by ring⟩).symm
  rw [intervalDiagramTotalShiftIso_hom_app, HomologicalComplex.comp_f,
    HomologicalComplex.units_smul_f_apply, HomologicalComplex.extendMap_f _ _ hq,
    CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f _ _ _ _ hq hq', hsign,
    mul_smul]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.comp_id, Linear.comp_units_smul, Category.assoc, Iso.inv_hom_id_assoc]
  -- Tau Ceti's `extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f` types its right side through the
  -- term of degree `q + -n` of the unshifted extension, which is by definition the term of degree
  -- `q` of its shift; the two sides are now equal up to that unfolding.
  rfl

/-- **The inverse isomorphism in each degree.** In the cochain degree `q = N' - i`, the inverse
isomorphism on a compact set `K` is `(-1)^(n * (q - N'))` times the composite of the inverses of the
identifications in `intervalDiagramTotalShiftIso_hom_app_f` and the map of flag totals induced by
the inverse of `intervalDiagramRestrictionShiftIso` in chain degree `i`. -/
theorem intervalDiagramTotalShiftIso_inv_app_f (K : (Compacts X)ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (embeddingUpIntLE N').f i = q) (hq' : (embeddingUpIntLE N).f i = q + -n) :
    ((intervalDiagramTotalShiftIso D n h).inv.app K).f q =
      (n * (q - N')).negOnePow •
        ((CochainComplex.shiftFunctorObjXIso
            (((intervalDiagramRestriction D N).obj K).total.extend (embeddingUpIntLE N)) (-n) q _
              rfl).hom ≫
          (((intervalDiagramRestriction D N).obj K).total.extendXIso _ hq').hom ≫
          (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).inv.app K)).f i ≫
          (((intervalDiagramRestriction (D ⋙ (Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex C ℤ) (-n))) N').obj K).total.extendXIso _ hq).inv) := by
  have hsign : (n * (q - N')).negOnePow = (n * N').negOnePow * (q * -n).negOnePow :=
    (negOnePow_mul_negOnePow_of_even ⟨n * N' - n * q, by ring⟩).symm
  rw [intervalDiagramTotalShiftIso_inv_app, HomologicalComplex.units_smul_f_apply,
    HomologicalComplex.comp_f, HomologicalComplex.extendMap_f _ _ hq,
    CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift_inv_app_f _ _ _ _ hq hq', hsign,
    mul_smul]
  simp only [Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  -- The two sides agree up to the unfolding of the term of degree `q` of the flag total of the
  -- shifted diagram, as in `intervalDiagramTotalShiftIso_hom_app_f`.
  rfl

/-- **The isomorphism on the summand of a flag.** For a flag `s` with `p + 1` vertices and
`p + j = i`, the isomorphism in the cochain degree `q = N' - i`, on the summand of `s` in chain
degree `j`, is `(-1)^(n * p)` times the identification of the term of `D[s](K)⟦-n⟧` in degree
`N' - j` with the term of `D[s](K)` in degree `N - j`, followed by the inclusion of the summand of
`s` in the flag total of `D` and the identification of the term of degree `q - n` of that total
with the term of degree `q` of its shift by `-n`. -/
@[reassoc]
theorem flagComplexι_f_ιTotal_comp_intervalDiagramTotalShiftIso_hom_app_f (K : (Compacts X)ᵒᵖ)
    {p j i : ℕ} {s : Finset (LinearExtension S)} (hs : IntervalDiagram.IsFlag s)
    (hp : s.card = p + 1) (hi : p + j = i) {q : ℤ} (hq : (embeddingUpIntLE N').f i = q)
    (hq' : (embeddingUpIntLE N).f i = q + -n) :
    (((intervalDiagramRestriction (D ⋙ (Functor.whiskeringRight _ _ _).obj
        (shiftFunctor (CochainComplex C ℤ) (-n))) N').obj K).flagComplexι hs hp).f j ≫
      HomologicalComplex₂.ιTotal _ (down ℕ) p j i hi ≫
      (((intervalDiagramRestriction (D ⋙ (Functor.whiskeringRight _ _ _).obj
        (shiftFunctor (CochainComplex C ℤ) (-n))) N').obj K).total.extendXIso _ hq).inv ≫
      ((intervalDiagramTotalShiftIso D n h).hom.app K).f q =
    (n * p).negOnePow •
      (((((D.obj (op (IntervalDiagram.flagInterval hs))).obj K)⟦-n⟧).restrictionXIso
          (embeddingUpIntLE N') (embeddingUpIntLE_f N' j)).hom ≫
        (((D.obj (op (IntervalDiagram.flagInterval hs))).obj K).shiftFunctorObjXIso (-n) _
          (N - j) (by omega)).hom ≫
        (((D.obj (op (IntervalDiagram.flagInterval hs))).obj K).restrictionXIso
          (embeddingUpIntLE N) (embeddingUpIntLE_f N j)).inv ≫
        (((intervalDiagramRestriction D N).obj K).flagComplexι hs hp).f j ≫
        HomologicalComplex₂.ιTotal _ (down ℕ) p j i hi ≫
        (((intervalDiagramRestriction D N).obj K).total.extendXIso _ hq').inv ≫
        (CochainComplex.shiftFunctorObjXIso
          (((intervalDiagramRestriction D N).obj K).total.extend (embeddingUpIntLE N)) (-n) q _
            rfl).inv) := by
  -- On the summand of `s`, the map of totals is the component of the comparison of the values.
  have key : (((intervalDiagramRestriction (D ⋙ (Functor.whiskeringRight _ _ _).obj
        (shiftFunctor (CochainComplex C ℤ) (-n))) N').obj K).flagComplexι hs hp).f j ≫
      HomologicalComplex₂.ιTotal _ (down ℕ) p j i hi ≫
      (IntervalDiagram.totalMap ((intervalDiagramRestrictionShiftIso D n h).hom.app K)).f i =
    (n * j).negOnePow •
      ((((((D.obj (op (IntervalDiagram.flagInterval hs))).obj K)⟦-n⟧).restrictionXIso
          (embeddingUpIntLE N') (embeddingUpIntLE_f N' j)).hom ≫
        (((D.obj (op (IntervalDiagram.flagInterval hs))).obj K).shiftFunctorObjXIso (-n) _
          (N - j) (by omega)).hom ≫
        (((D.obj (op (IntervalDiagram.flagInterval hs))).obj K).restrictionXIso
          (embeddingUpIntLE N) (embeddingUpIntLE_f N j)).inv) ≫
        (((intervalDiagramRestriction D N).obj K).flagComplexι hs hp).f j ≫
        HomologicalComplex₂.ιTotal _ (down ℕ) p j i hi) := by
    rw [IntervalDiagram.ιTotal_totalMap, ← HomologicalComplex.comp_f_assoc,
      IntervalDiagram.flagComplexι_flagComplexMap_f, HomologicalComplex.comp_f, Category.assoc,
      intervalDiagramRestrictionShiftIso_hom_app_app,
      CochainComplex.shiftFunctorCompRestrictionFunctorEmbeddingUpIntLEIso_hom_app_f]
    -- The composite starts at a value of the restricted shifted diagram, which is by definition
    -- the restriction of the shifted value, so `rw` does not match the sign there.
    exact Linear.units_smul_comp _ _ _
  -- The left side is typed through the folded objects of the flag totals, which agree with the
  -- unfolded objects of `key` and of the right side only by definition, so the signs are
  -- collected in a statement about arbitrary objects first.
  have gen : ∀ {P P₁ P₂ M M₂ M₃ T T' E E' Z : C} (a : P ⟶ M) (b : M ⟶ T') (c : E' ≅ T')
      (g : T' ⟶ T) (d : E ≅ T) (s : E ⟶ Z) (x₁ : P ⟶ P₁) (x₂ : P₁ ⟶ P₂) (x₃ : P₂ ⟶ M₂)
      (a' : M₂ ⟶ M₃) (b' : M₃ ⟶ T) (u v : ℤˣ),
      a ≫ b ≫ g = v • ((x₁ ≫ x₂ ≫ x₃) ≫ a' ≫ b') →
      a ≫ b ≫ c.inv ≫ (u • (c.hom ≫ g ≫ d.inv ≫ s)) =
        (u * v) • (x₁ ≫ x₂ ≫ x₃ ≫ a' ≫ b' ≫ d.inv ≫ s) := by
    intro P P₁ P₂ M M₂ M₃ T T' E E' Z a b c g d s x₁ x₂ x₃ a' b' u v hab
    simp only [Linear.comp_units_smul, Iso.inv_hom_id_assoc, reassoc_of% hab,
      Linear.units_smul_comp, Category.assoc, mul_smul]
  have hq₀ : q = N' - p - j := by
    rw [← hq, ← hi, embeddingUpIntLE_f]
    push_cast
    ring
  have hsign : (n * (q - N')).negOnePow * (n * j).negOnePow = (n * p).negOnePow :=
    negOnePow_mul_negOnePow_of_even ⟨-(n * p), by rw [hq₀]; ring⟩
  rw [intervalDiagramTotalShiftIso_hom_app_f D n h K hq hq', ← hsign]
  exact gen _ _ _ _ _ _ _ _ _ _ _ _ _ key

variable {D} in
/-- **Naturality in the diagram.** For a map `φ : D ⟶ D'`, the isomorphism carries the map of flag
totals of `φ` shifted by `-n` on each value, formed in the chain degrees `N' - •`, to the shift by
`-n` of the map of flag totals of `φ` formed in the chain degrees `N - •`. -/
@[reassoc]
theorem intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalShiftIso_hom
    {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (φ : D ⟶ D') :
    intervalDiagramTotalMap N' (Functor.whiskerRight φ
        ((Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n)))) ≫
        (intervalDiagramTotalShiftIso D' n h).hom =
      (intervalDiagramTotalShiftIso D n h).hom ≫
        Functor.whiskerRight (intervalDiagramTotalMap N φ)
          (shiftFunctor (CochainComplex C ℤ) (-n)) := by
  ext K : 2
  have e := congrArg (fun f ↦ HomologicalComplex.extendMap (IntervalDiagram.totalMap (f.app K))
    (embeddingUpIntLE N'))
    (intervalDiagramRestrictionMap_whiskerRight_comp_intervalDiagramRestrictionShiftIso_hom n h φ)
  simp only [NatTrans.comp_app, IntervalDiagram.totalMap_comp,
    HomologicalComplex.extendMap_comp] at e
  rw [NatTrans.comp_app, NatTrans.comp_app, intervalDiagramTotalShiftIso_hom_app,
    intervalDiagramTotalShiftIso_hom_app, Functor.whiskerRight_app, intervalDiagramTotalMap_app,
    intervalDiagramTotalMap_app]
  -- The composites are typed through the flag totals and their unfolded values on `K`, which
  -- agree by definition, so the naturality squares are pasted by unification.
  exact (Category.assoc _ _ _).symm.trans <| (e =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= ((n * N').negOnePow • CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (-n)
      (n := N) (n' := N') (by omega)).hom.naturality _).trans (Category.assoc _ _ _).symm

/-- **Compatibility with the pushforward.** For a proper map `f : X ⟶ Y`, the isomorphism for the
diagram `D` pushed forward along `f`, followed by the shift of the identification of the flag total
of the pushed-forward diagram with the pushforward of the flag total
(`intervalDiagramTotalPushforwardIso`), is that identification for the shifted diagram followed by
the pushforward of the isomorphism for `D`. -/
@[reassoc]
theorem intervalDiagramTotalShiftIso_hom_comp_whiskerRight_intervalDiagramTotalPushforwardIso_hom
    {Y : TopCat.{w}} (f : X ⟶ Y) (pf : IsProperMap f) :
    (intervalDiagramTotalShiftIso (D ⋙ pushforward f pf) n h).hom ≫
        Functor.whiskerRight (intervalDiagramTotalPushforwardIso f pf D N).hom
          (shiftFunctor (CochainComplex C ℤ) (-n)) =
      (intervalDiagramTotalPushforwardIso f pf
          (D ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n)))
          N').hom ≫
        (pushforward f pf).map (intervalDiagramTotalShiftIso D n h).hom := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    intervalDiagramTotalPushforwardIso_hom_app, intervalDiagramTotalPushforwardIso_hom_app]
  -- The identities are typed across two readings of the same objects, which agree by definition
  -- (the pushforward precomposes and the shift postcomposes), so `rw` cannot remove them; the two
  -- remaining components are the isomorphism for `D` on `f⁻¹(K)`.
  exact ((_ ≫= (shiftFunctor (CochainComplex C ℤ) (-n)).map_id _).trans
    (Category.comp_id _)).trans (Category.id_comp _).symm

/-- **Maps of flag totals out of a pushforward commute with maps into shifted diagrams.** Let
`D₁, D₁'` be interval diagrams on `X` and `D₂, D₂'` interval diagrams on `Y`, with maps
`ρ₁ : D₁' ⟶ D₁[-n]` and `ρ₂ : D₂' ⟶ D₂[-n]` into the diagrams shifted by `-n` on each value,
and let `φ'`, `φ` be maps from the pushforwards along `f : X ⟶ Y` of `D₁'`, `D₁` to `D₂'`, `D₂`
that `ρ₂` and the pushed-forward `ρ₁` carry to each other. Then the inverse of the identification
of the flag total of the pushed-forward `D₁'` with the pushforward of its flag total
(`intervalDiagramTotalPushforwardIso`), followed by the map of flag totals of `φ'` in the chain
degrees `N' - •`, by that of `ρ₂` and by `intervalDiagramTotalShiftIso`, is the pushforward of the
map of flag totals of `ρ₁` and of `intervalDiagramTotalShiftIso`, followed by the shift by `-n` of
the same composite for `φ` in the chain degrees `N - •`. The case in which `D₂` and `D₂'` are
pushforwards too is
`intervalDiagramTotalPushforwardMap_comp_map_intervalDiagramTotalShiftIso_hom`. -/
@[reassoc]
theorem intervalDiagramTotalPushforwardIso_inv_comp_intervalDiagramTotalMap_comp_shiftIso_hom
    {Y : TopCat.{w}} {f : X ⟶ Y} {pf : IsProperMap f}
    {D₁ D₁' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
    {D₂ D₂' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)}
    {ρ₁ : D₁' ⟶ D₁ ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))}
    {ρ₂ : D₂' ⟶ D₂ ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))}
    {φ : D₁ ⋙ pushforward f pf ⟶ D₂} {φ' : D₁' ⋙ pushforward f pf ⟶ D₂'}
    (hφ : φ' ≫ ρ₂ = Functor.whiskerRight ρ₁ (pushforward f pf) ≫
        Functor.whiskerRight φ
          ((Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n)))) :
    (intervalDiagramTotalPushforwardIso f pf D₁' N').inv ≫ intervalDiagramTotalMap N' φ' ≫
        intervalDiagramTotalMap N' ρ₂ ≫ (intervalDiagramTotalShiftIso D₂ n h).hom =
      (pushforward f pf).map
          (intervalDiagramTotalMap N' ρ₁ ≫ (intervalDiagramTotalShiftIso D₁ n h).hom) ≫
        Functor.whiskerRight
          ((intervalDiagramTotalPushforwardIso f pf D₁ N).inv ≫ intervalDiagramTotalMap N φ)
          (shiftFunctor (CochainComplex C ℤ) (-n)) := by
  have e :=
    intervalDiagramTotalShiftIso_hom_comp_whiskerRight_intervalDiagramTotalPushforwardIso_hom
      D₁ n h f pf
  rw [← intervalDiagramTotalMap_comp_assoc, hφ, intervalDiagramTotalMap_comp_assoc,
    intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalShiftIso_hom, Iso.inv_comp_eq,
    Functor.map_comp, Category.assoc,
    ← intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom_assoc,
    ← reassoc_of% e,
    Functor.whiskerRight_comp,
    ← Functor.whiskerRight_comp_assoc (intervalDiagramTotalPushforwardIso f pf D₁ N).hom,
    Iso.hom_inv_id, Functor.whiskerRight_id', Category.id_comp]

/-- **Maps of flag totals between pushforwards commute with maps into shifted diagrams.** Let
`D₁, D₁'` be interval diagrams on `X` and `D₂, D₂'` interval diagrams on `Y`, with maps
`ρ₁ : D₁' ⟶ D₁[-n]` and `ρ₂ : D₂' ⟶ D₂[-n]` into the diagrams shifted by `-n` on each value,
and let `φ'`, `φ` be maps from the pushforwards along `f : X ⟶ Z` of `D₁'`, `D₁` to those
along `g : Y ⟶ Z` of `D₂'`, `D₂` that the pushed-forward `ρ₁`, `ρ₂` carry to each other. Then
the map of flag totals between pushforwards of `φ'` (`intervalDiagramTotalPushforwardMap`), in
the chain degrees `N' - •`, followed by the pushforward of the map of
flag totals of `ρ₂` and of `intervalDiagramTotalShiftIso`, is the same composite for `ρ₁` followed
by the shift by `-n` of the map of flag totals between pushforwards of `φ`, in the chain degrees
`N - •`. It is the case of
`intervalDiagramTotalPushforwardIso_inv_comp_intervalDiagramTotalMap_comp_shiftIso_hom`
in which the targets are pushforwards too. -/
@[reassoc]
theorem intervalDiagramTotalPushforwardMap_comp_map_intervalDiagramTotalShiftIso_hom
    {Y Z : TopCat.{w}} {f : X ⟶ Z} {pf : IsProperMap f} {g : Y ⟶ Z} {pg : IsProperMap g}
    {D₁ D₁' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}
    {D₂ D₂' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) Y)}
    {ρ₁ : D₁' ⟶ D₁ ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))}
    {ρ₂ : D₂' ⟶ D₂ ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n))}
    {φ : D₁ ⋙ pushforward f pf ⟶ D₂ ⋙ pushforward g pg}
    {φ' : D₁' ⋙ pushforward f pf ⟶ D₂' ⋙ pushforward g pg}
    (hφ : φ' ≫ Functor.whiskerRight ρ₂ (pushforward g pg) =
      Functor.whiskerRight ρ₁ (pushforward f pf) ≫
        Functor.whiskerRight φ
          ((Functor.whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) (-n)))) :
    intervalDiagramTotalPushforwardMap N' φ' ≫
      (pushforward g pg).map
        (intervalDiagramTotalMap N' ρ₂ ≫ (intervalDiagramTotalShiftIso D₂ n h).hom) =
    (pushforward f pf).map
        (intervalDiagramTotalMap N' ρ₁ ≫ (intervalDiagramTotalShiftIso D₁ n h).hom) ≫
      Functor.whiskerRight (intervalDiagramTotalPushforwardMap N φ)
        (shiftFunctor (CochainComplex C ℤ) (-n)) := by
  have H :=
    intervalDiagramTotalPushforwardIso_inv_comp_intervalDiagramTotalMap_comp_shiftIso_hom
      (D₂ := D₂ ⋙ pushforward g pg) (ρ₂ := Functor.whiskerRight ρ₂ (pushforward g pg)) n h hφ
  have H' := H =≫ Functor.whiskerRight (intervalDiagramTotalPushforwardIso g pg D₂ N).hom
    (shiftFunctor (CochainComplex C ℤ) (-n))
  simp only [Category.assoc] at H'
  rw [intervalDiagramTotalShiftIso_hom_comp_whiskerRight_intervalDiagramTotalPushforwardIso_hom,
    intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom_assoc,
    ← Functor.map_comp, ← Functor.whiskerRight_comp] at H'
  simpa [intervalDiagramTotalPushforwardMap_def] using H'

end TopCat.KPresheaf
