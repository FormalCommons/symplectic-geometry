/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram

/-!
# Flag complexes of interval diagrams composed with a functor

Let `F : C ⥤ D` be an additive functor between preadditive categories that preserves the
coproducts over the flags of a partially ordered set `S`. For an interval diagram `A` on
`S` with values in `C`, the flag complex of `A ⋙ F` is the image under `F` of the flag complex of
`A` (`TauCeti.IntervalDiagram.flagComplexCompIso`): in degree `p` both are the coproduct of the
`F.obj A[s₀, sₚ]` over the flags with `p + 1` vertices, and the differentials agree since `F` is
additive. The isomorphism is the identity on the summand of each flag
(`TauCeti.IntervalDiagram.flagComplexι_flagComplexCompIso_hom_f`) and is natural in `A`
(`TauCeti.IntervalDiagram.flagComplexMap_flagComplexCompIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.7][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Finset Opposite

universe w v u v' u'

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D]
  (F : C ⥤ D)
  [∀ p : ℕ, PreservesColimitsOfShape
    (Discrete {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1}) F]

/-- The degree `p` term of the flag complex of `A ⋙ F` is the image under `F` of the degree `p`
term of the flag complex of `A`, both being the coproduct of the `F.obj A[s₀, sₚ]` over the flags
with `p + 1` vertices. -/
def flagComplexCompXIso (A : IntervalDiagram S C) (p : ℕ) :
    (flagComplex (A ⋙ F)).X p ≅ F.obj (A.flagComplex.X p) :=
  (isColimitFlagComplexCofan (A ⋙ F) p).coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit F _ _ (isColimitFlagComplexCofan A p))

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexCompXIso_hom (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ F) hs hp ≫ (flagComplexCompXIso F A p).hom =
      F.map (A.flagComplexι hs hp) :=
  (isColimitFlagComplexCofan (A ⋙ F) p).comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit F _ _ (isColimitFlagComplexCofan A p))
    ⟨⟨s, hs, hp⟩⟩

@[reassoc (attr := simp)]
lemma map_flagComplexι_flagComplexCompXIso_inv (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    F.map (A.flagComplexι hs hp) ≫ (flagComplexCompXIso F A p).inv =
      flagComplexι (A ⋙ F) hs hp :=
  (isColimitFlagComplexCofan (A ⋙ F) p).comp_coconePointUniqueUpToIso_inv
    (isColimitCofanMkObjOfIsColimit F _ _ (isColimitFlagComplexCofan A p))
    ⟨⟨s, hs, hp⟩⟩

variable [F.Additive]

/-- **The flag complex commutes with coproduct-preserving functors**: the flag complex of
`A ⋙ F` is isomorphic to the image under `F` of the flag complex of `A`, by the isomorphism that is
the identity on the summand of each flag (`flagComplexι_flagComplexCompIso_hom_f`). -/
def flagComplexCompIso (A : IntervalDiagram S C) :
    flagComplex (A ⋙ F) ≅ (F.mapHomologicalComplex _).obj A.flagComplex :=
  HomologicalComplex.Hom.isoOfComponents (flagComplexCompXIso F A) <| by
    rintro _ p rfl
    ext s hs hp
    simp [-Functor.map_comp, ← F.map_comp, flagComplexι_d, flagComplexι_d_assoc,
      Preadditive.sum_comp]

lemma flagComplexCompIso_hom_f (A : IntervalDiagram S C) (p : ℕ) :
    (flagComplexCompIso F A).hom.f p = (flagComplexCompXIso F A p).hom :=
  (rfl)

lemma flagComplexCompIso_inv_f (A : IntervalDiagram S C) (p : ℕ) :
    (flagComplexCompIso F A).inv.f p = (flagComplexCompXIso F A p).inv :=
  (rfl)

@[reassoc (attr := simp)]
lemma flagComplexι_flagComplexCompIso_hom_f (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ F) hs hp ≫ (flagComplexCompIso F A).hom.f p =
      F.map (A.flagComplexι hs hp) := by
  rw [flagComplexCompIso_hom_f, flagComplexι_flagComplexCompXIso_hom]

@[reassoc (attr := simp)]
lemma map_flagComplexι_flagComplexCompIso_inv_f (A : IntervalDiagram S C) {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    F.map (A.flagComplexι hs hp) ≫ (flagComplexCompIso F A).inv.f p =
      flagComplexι (A ⋙ F) hs hp := by
  rw [flagComplexCompIso_inv_f, map_flagComplexι_flagComplexCompXIso_inv]

/-- The isomorphism `flagComplexCompIso` is natural in the interval diagram. -/
@[reassoc]
lemma flagComplexMap_flagComplexCompIso_hom {A B : IntervalDiagram S C} (α : A ⟶ B) :
    flagComplexMap (Functor.whiskerRight α F) ≫ (flagComplexCompIso F B).hom =
      (flagComplexCompIso F A).hom ≫ (F.mapHomologicalComplex _).map (flagComplexMap α) := by
  ext p s hs hp
  simp [-Functor.map_comp, ← F.map_comp]

end IntervalDiagram

end TauCeti
