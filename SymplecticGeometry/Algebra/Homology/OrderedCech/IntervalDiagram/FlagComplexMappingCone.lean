/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.CategoryTheory.Exact.HomologicalComplex
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
public import SymplecticGeometry.Data.Finset.Card

/-!
# Flag complexes of pointwise mapping cones

Let `φ : A ⟶ B` be a map of interval diagrams of cochain complexes on a partially ordered set
`S` (Pardon, Definition A.7.1), with values in a preadditive category `C` with binary biproducts
and coproducts. The mapping cones `mappingCone (φ.app I)` form an interval diagram,
`CategoryTheory.NatTrans.mappingConeFunctor φ`. This file identifies its flag complex, flipped so
that the cochain degree is the outer index, with the mapping cone, taken in the cochain degree, of
the map of flipped flag complexes induced by `φ`:

`(mappingConeFunctor φ).flagComplex.flip ≅ mappingCone (flagComplexMap φ).flip`.

Both sides are built, in each flag degree `p`, from coproducts over the flags with `p + 1`
vertices and binary biproducts. In flag degree `p` the identification is the isomorphism of the
coproduct of the mapping cones of the `φ.app I` with the mapping cone of the induced map of
coproducts (`CochainComplex.mappingCone.coproductIso`), followed by Mathlib's identification
`CochainComplex.mappingCone.mapHomologicalComplexIso` of mapping cones after evaluation in flag
degree `p`; it commutes with the flag differentials because the latter is natural in the
additive functor (Tau Ceti's `CochainComplex.mappingCone.mapHomologicalComplexIso_hom_naturality`,
applied to `HomologicalComplex.dNatTrans`).

## Main definitions

* `TauCeti.IntervalDiagram.flagComplexMappingConeIso`: the isomorphism above.

## Main results

* `TauCeti.IntervalDiagram.inr_flagComplexMappingConeIso_inv`: the inclusion `mappingCone.inr`
  followed by the inverse of the isomorphism is the flipped map of flag complexes induced by the
  inclusions `mappingCone.inr (φ.app I)`, which form Tau Ceti's natural transformation
  `(CategoryTheory.NatTrans.mappingConeInrShortComplex φ).f`.
* `TauCeti.IntervalDiagram.flagComplexMappingConeIso_hom_naturality`: the isomorphism is natural
  for commutative squares of maps of interval diagrams, which induce maps of interval diagrams
  of mapping cones by `CategoryTheory.NatTrans.mappingConeFunctorMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset CochainComplex

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C] [HasCoproducts.{w} C] {A B : IntervalDiagram S (CochainComplex C ℤ)}
  (φ : A ⟶ B)

section Summands

/-- The inclusion of the summand `mappingCone (φ.app [s₀, sₚ])` of a flag `s` with `p + 1`
vertices in the degree `p` term of the flag complex of the interval diagram of mapping cones.
It is `IntervalDiagram.flagComplexι` of `mappingConeFunctor φ`, with its source written as a
mapping cone. -/
abbrev mappingConeFlagComplexι {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1) :
    mappingCone (φ.app (op (flagInterval hs))) ⟶
      (flagComplex (NatTrans.mappingConeFunctor φ)).X p :=
  flagComplexι (NatTrans.mappingConeFunctor φ) hs hp

/-- Morphisms out of a term of the flag complex of the interval diagram of mapping cones agree
when they agree on the summand of every flag. -/
lemma mappingConeFlagComplex_hom_ext {p : ℕ} {Y : CochainComplex C ℤ}
    {f g : (flagComplex (NatTrans.mappingConeFunctor φ)).X p ⟶ Y}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (hp : #s = p + 1),
      mappingConeFlagComplexι φ hs hp ≫ f = mappingConeFlagComplexι φ hs hp ≫ g) : f = g :=
  flagComplex_hom_ext _ h

/-- The flag differential of the interval diagram of mapping cones on the summand of a flag `s`:
the alternating sum of the maps of mapping cones induced by the arrows of `A` and `B` to the
flags `s ∖ {sₖ}`. -/
@[reassoc]
lemma mappingConeFlagComplexι_d {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1 + 1) :
    mappingConeFlagComplexι φ hs hp ≫ (flagComplex (NatTrans.mappingConeFunctor φ)).d (p + 1) p =
      ∑ i : s, ((-1 : ℤ) ^ #{j ∈ s | j < i.val}) •
        mappingCone.map _ _
          (A.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val)
            (erase_subset _ _))).op)
          (B.map (homOfLE (flagInterval_mono hs (hs.erase (by omega) i.val)
            (erase_subset _ _))).op) (φ.naturality _).symm ≫
          mappingConeFlagComplexι φ (hs.erase (by omega) i.val)
            (card_erase_of_mem_of_card_eq_add_one i.property hp) :=
  flagComplexι_d _ hs hp

/-- On the summand of a flag, the map of flag complexes induced by
`NatTrans.mappingConeFunctorMap α β comm` is the map of mapping cones induced by `α` and `β`. -/
@[reassoc]
lemma mappingConeFlagComplexι_flagComplexMap_f {A' B' : IntervalDiagram S (CochainComplex C ℤ)}
    {φ' : A' ⟶ B'} (α : A ⟶ A') (β : B ⟶ B') (comm : φ ≫ β = α ≫ φ') {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingConeFlagComplexι φ hs hp ≫
        (flagComplexMap (NatTrans.mappingConeFunctorMap α β comm)).f p =
      mappingCone.map _ _ (α.app (op (flagInterval hs))) (β.app (op (flagInterval hs)))
        (by simpa using NatTrans.congr_app comm (op (flagInterval hs))) ≫
        mappingConeFlagComplexι φ' hs hp :=
  -- After `mappingConeFunctorMap_app`, the two sides differ only in writing the middle object
  -- `(mappingConeFunctor φ').obj I` as `mappingCone (φ'.app I)`, which is how
  -- `mappingConeFlagComplexι` states its source (Tau Ceti's `rfl` lemma `mappingConeFunctor_obj`);
  -- no rewrite can change that object inside the composite, so `rfl` closes the goal.
  (flagComplexι_flagComplexMap_f _ hs hp).trans (by rw [NatTrans.mappingConeFunctorMap_app]; rfl)

end Summands

section XIso

/-- In flag degree `p`, the term of the flag complex of the interval diagram of mapping cones is
the mapping cone of the degree `p` component of the map of flag complexes induced by `φ`, read
as a map of cochain complexes by evaluating the flipped flag complexes in flag degree `p`. -/
def flagComplexMappingConeXIso (p : ℕ) :
    (flagComplex (NatTrans.mappingConeFunctor φ)).X p ≅
      mappingCone (((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
            (flagComplexMap φ))) :=
  mappingCone.coproductIso
    (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      φ.app (op (flagInterval s.property.1)))
    (fun s ↦ (flagComplexι_flagComplexMap_f φ s.property.1 s.property.2).symm)
    (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
    (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p)

/-- On the summand of a flag, `flagComplexMappingConeXIso` is the map of mapping cones induced by
the summand inclusions of the flag complexes of `A` and `B`. -/
@[reassoc (attr := simp)]
lemma mappingConeFlagComplexι_flagComplexMappingConeXIso_hom {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingConeFlagComplexι φ hs hp ≫ (flagComplexMappingConeXIso φ p).hom =
      mappingCone.map (φ.app (op (flagInterval hs)))
        (((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
              (flagComplexMap φ)))
        (A.flagComplexι hs hp) (B.flagComplexι hs hp)
        (flagComplexι_flagComplexMap_f φ hs hp).symm :=
  mappingCone.inj_coproductIso_hom
    (fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
      φ.app (op (flagInterval s.property.1)))
    (fun s ↦ (flagComplexι_flagComplexMap_f φ s.property.1 s.property.2).symm)
    (A.isColimitFlagComplexCofan p) (B.isColimitFlagComplexCofan p)
    (isColimitFlagComplexCofan (NatTrans.mappingConeFunctor φ) p) ⟨s, hs, hp⟩

/-- In flag degree `p`, the term of the flag complex of the interval diagram of mapping cones is
the evaluation in flag degree `p` of the mapping cone of the map of flipped flag complexes. -/
def flagComplexMappingConeEvalIso (p : ℕ) :
    (flagComplex (NatTrans.mappingConeFunctor φ)).X p ≅
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (mappingCone
          ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
            (flagComplexMap φ))) :=
  flagComplexMappingConeXIso φ p ≪≫
    (mappingCone.mapHomologicalComplexIso
      ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ))
      (HomologicalComplex.eval C (ComplexShape.down ℕ) p)).symm

/-- On the summand of a flag, `flagComplexMappingConeEvalIso` is the map of mapping cones induced
by the summand inclusions of the flag complexes of `A` and `B`, followed by the identification
of mapping cones after evaluation in flag degree `p`. -/
@[reassoc (attr := simp)]
lemma mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingConeFlagComplexι φ hs hp ≫ (flagComplexMappingConeEvalIso φ p).hom =
      mappingCone.map (φ.app (op (flagInterval hs)))
        (((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
              (flagComplexMap φ)))
        (A.flagComplexι hs hp) (B.flagComplexι hs hp)
        (flagComplexι_flagComplexMap_f φ hs hp).symm ≫
        (mappingCone.mapHomologicalComplexIso
          ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
            (flagComplexMap φ))
          (HomologicalComplex.eval C (ComplexShape.down ℕ) p)).inv := by
  simp [flagComplexMappingConeEvalIso]

/-- The isomorphisms `flagComplexMappingConeEvalIso` commute with the flag differentials. -/
lemma flagComplexMappingConeEvalIso_hom_comm (i j : ℕ) (h : j + 1 = i) :
    (flagComplexMappingConeEvalIso φ i).hom ≫
      (NatTrans.mapHomologicalComplex (HomologicalComplex.dNatTrans C _ i j) _).app
        (mappingCone ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
          (ComplexShape.up ℤ)).map (flagComplexMap φ))) =
    (flagComplex (NatTrans.mappingConeFunctor φ)).d i j ≫
      (flagComplexMappingConeEvalIso φ j).hom := by
  subst h
  have key := mappingCone.mapHomologicalComplexIso_hom_naturality
    ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
      (flagComplexMap φ)) (HomologicalComplex.dNatTrans C (ComplexShape.down ℕ) (j + 1) j)
  refine mappingConeFlagComplex_hom_ext _ fun s hs hp ↦ ?_
  rw [← cancel_mono (mappingCone.mapHomologicalComplexIso _
    (HomologicalComplex.eval C (ComplexShape.down ℕ) j)).hom]
  simp only [Category.assoc, key, mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom_assoc,
    Iso.inv_hom_id_assoc, mappingConeFlagComplexι_d_assoc, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Iso.inv_hom_id, Category.comp_id, ← mappingCone.map_comp]
  ext n : 1
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · have hA := congrArg (fun f ↦ HomologicalComplex.Hom.f f (n + 1)) (A.flagComplexι_d hs hp)
    simp at hA
    simp [hA, Preadditive.comp_sum, Preadditive.sum_comp]
  · have hB := congrArg (fun f ↦ HomologicalComplex.Hom.f f n) (B.flagComplexι_d hs hp)
    simp at hB
    simp [hB, Preadditive.comp_sum, Preadditive.sum_comp]

end XIso

/-- **The flag complex of the pointwise mapping cones is the mapping cone of the map of flag
complexes.** For a map `φ : A ⟶ B` of interval diagrams of cochain complexes, the flag complex
of the interval diagram of mapping cones `mappingCone (φ.app I)`, flipped so that the cochain
degree is the outer index, is isomorphic to the mapping cone, taken in the cochain degree, of the
map of flipped flag complexes induced by `φ`. -/
def flagComplexMappingConeIso :
    HomologicalComplex₂.flip (flagComplex (NatTrans.mappingConeFunctor φ)) ≅
      mappingCone ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
        (ComplexShape.up ℤ)).map (flagComplexMap φ)) :=
  -- The flip of the flip of a bicomplex is the bicomplex itself, definitionally
  -- (`HomologicalComplex₂.flip_flip`), and the evaluation of a cochain complex of chain complexes
  -- in flag degree `p` is definitionally the `p`-th row of its flip.
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).mapIso
    (HomologicalComplex.Hom.isoOfComponents (flagComplexMappingConeEvalIso φ)
      (fun i j h ↦ flagComplexMappingConeEvalIso_hom_comm φ i j h) :
        flagComplex (NatTrans.mappingConeFunctor φ) ≅
          HomologicalComplex₂.flip (mappingCone ((HomologicalComplex₂.flipFunctor C
            (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))))

/-- The components of `flagComplexMappingConeIso` are those of the isomorphisms
`flagComplexMappingConeEvalIso` in each flag degree. -/
@[simp]
lemma flagComplexMappingConeIso_hom_f_f (n : ℤ) (p : ℕ) :
    ((flagComplexMappingConeIso φ).hom.f n).f p = (flagComplexMappingConeEvalIso φ p).hom.f n :=
  (rfl)

/-- The components of the inverse of `flagComplexMappingConeIso` are those of the inverses of
the isomorphisms `flagComplexMappingConeEvalIso` in each flag degree. -/
@[simp]
lemma flagComplexMappingConeIso_inv_f_f (n : ℤ) (p : ℕ) :
    ((flagComplexMappingConeIso φ).inv.f n).f p = (flagComplexMappingConeEvalIso φ p).inv.f n :=
  (rfl)

section Inr

/-- On the summand of a flag, the inclusion `mappingCone.inr (φ.app [s₀, sₚ])` followed by
`flagComplexMappingConeEvalIso` is the summand inclusion of the flag complex of `B` followed by
the evaluation in flag degree `p` of the inclusion `mappingCone.inr`. -/
@[reassoc]
lemma inr_mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom {p : ℕ}
    {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    mappingCone.inr (φ.app (op (flagInterval hs))) ≫ mappingConeFlagComplexι φ hs hp ≫
        (flagComplexMappingConeEvalIso φ p).hom =
      B.flagComplexι hs hp ≫
        ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (mappingCone.inr ((HomologicalComplex₂.flipFunctor C
            (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))) := by
  rw [← cancel_mono (mappingCone.mapHomologicalComplexIso _
    (HomologicalComplex.eval C (ComplexShape.down ℕ) p)).hom]
  simp only [Category.assoc, mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom,
    Iso.inv_hom_id, Category.comp_id, mappingCone.map_inr]
  simpa using (mappingCone.triangleMap _ (((HomologicalComplex.eval C (ComplexShape.down ℕ) p)
    |>.mapHomologicalComplex (ComplexShape.up ℤ)).map ((HomologicalComplex₂.flipFunctor C
      (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))) _ _
    (flagComplexι_flagComplexMap_f φ hs hp).symm).comm₂

/-- In flag degree `p`, the map of flag complexes induced by the inclusions
`mappingCone.inr (φ.app I)`, followed by `flagComplexMappingConeEvalIso`, is the evaluation of
the inclusion `mappingCone.inr`. -/
lemma flagComplexMap_mappingConeInrShortComplex_f_f_comp (p : ℕ) :
    (flagComplexMap (NatTrans.mappingConeInrShortComplex φ).f).f p ≫
        (flagComplexMappingConeEvalIso φ p).hom =
      ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (mappingCone.inr ((HomologicalComplex₂.flipFunctor C
          (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map (flagComplexMap φ))) := by
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  -- The target of `(mappingConeInrShortComplex φ).f` is `mappingConeFunctor φ`, and its component
  -- at `I` is `mappingCone.inr (φ.app I)`, only after unfolding `mappingConeInrShortComplex`; the
  -- composite on the left is not even well typed without that unfolding, so no rewrite applies,
  -- and the summand lemma is applied up to definitional unfolding.
  exact (flagComplexι_flagComplexMap_f_assoc _ hs hp _).trans
    (inr_mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom φ hs hp)

/-- The inclusion `mappingCone.inr` of the flipped flag complex of `B` in the mapping cone,
followed by the inverse of `flagComplexMappingConeIso`, is the flipped map of flag complexes
induced by the inclusions `mappingCone.inr (φ.app I)`. -/
@[reassoc]
lemma inr_flagComplexMappingConeIso_inv :
    mappingCone.inr ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ)
        (ComplexShape.up ℤ)).map (flagComplexMap φ)) ≫ (flagComplexMappingConeIso φ).inv =
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap (NatTrans.mappingConeInrShortComplex φ).f) := by
  refine (Iso.comp_inv_eq _).2 ?_
  ext n p : 2
  -- The source of `(mappingConeInrShortComplex φ).f` is `mappingConeFunctor φ` only up to
  -- unfolding, so the components are compared definitionally: in cochain degree `n` and flag
  -- degree `p`, each side is the component in degree `n` of a side of the statement in flag
  -- degree `p`.
  exact congrArg (fun f ↦ f.f n) (flagComplexMap_mappingConeInrShortComplex_f_f_comp φ p).symm

end Inr

section Naturality

variable {A' B' : IntervalDiagram S (CochainComplex C ℤ)} {φ' : A' ⟶ B'} (α : A ⟶ A')
  (β : B ⟶ B')

omit [HasBinaryBiproducts C] in
/-- A commutative square of maps of interval diagrams induces a commutative square of flipped
flag complexes. -/
lemma flipFunctor_map_flagComplexMap_comm (comm : φ ≫ β = α ≫ φ') :
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ) ≫
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap β) =
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap α) ≫
      (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap φ') := by
  simp only [← Functor.map_comp, ← flagComplexMap_comp, comm]

/-- In flag degree `p`, the isomorphisms `flagComplexMappingConeEvalIso` are natural for
commutative squares of maps of interval diagrams. -/
lemma flagComplexMap_mappingConeFunctorMap_f_comp (comm : φ ≫ β = α ≫ φ') (p : ℕ) :
    (flagComplexMap (NatTrans.mappingConeFunctorMap α β comm)).f p ≫
        (flagComplexMappingConeEvalIso φ' p).hom =
      (flagComplexMappingConeEvalIso φ p).hom ≫
        ((HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            (mappingCone.map _ _ _ _ (flipFunctor_map_flagComplexMap_comm φ α β comm)) := by
  refine mappingConeFlagComplex_hom_ext φ fun s hs hp ↦ ?_
  simp only [mappingConeFlagComplexι_flagComplexMap_f_assoc,
    mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom_assoc,
    mappingConeFlagComplexι_flagComplexMappingConeEvalIso_hom, ← mappingCone.map_comp_assoc]
  ext n : 1
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · have h₁ := congrArg (fun f ↦ HomologicalComplex.Hom.f f p)
      (mappingCone.inl_v_map_f _ _ _ _ (flipFunctor_map_flagComplexMap_comm φ α β comm)
        (n + 1) n (by omega))
    have h₂ := congrArg (fun f ↦ HomologicalComplex.Hom.f f (n + 1))
      (flagComplexι_flagComplexMap_f α hs hp)
    simp only [HomologicalComplex.comp_f, HomologicalComplex₂.flipFunctor_map_f_f] at h₁ h₂
    simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, h₁, reassoc_of% h₂]
  · have h₁ := congrArg (fun f ↦ HomologicalComplex.Hom.f f p)
      (mappingCone.inr_f_map_f _ _ _ _ (flipFunctor_map_flagComplexMap_comm φ α β comm) n)
    have h₂ := congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
      (flagComplexι_flagComplexMap_f β hs hp)
    simp only [HomologicalComplex.comp_f, HomologicalComplex₂.flipFunctor_map_f_f] at h₁ h₂
    simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, h₁, reassoc_of% h₂]

/-- **Naturality of `flagComplexMappingConeIso`.** For a commutative square
`φ ≫ β = α ≫ φ'` of maps of interval diagrams, the flipped map of flag complexes induced by the
maps of mapping cones `mappingCone.map (φ.app I) (φ'.app I) (α.app I) (β.app I)` corresponds,
under `flagComplexMappingConeIso`, to the map of mapping cones induced by the flipped maps of
flag complexes of `α` and `β`. -/
@[reassoc]
lemma flagComplexMappingConeIso_hom_naturality (comm : φ ≫ β = α ≫ φ') :
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.up ℤ)).map
        (flagComplexMap (NatTrans.mappingConeFunctorMap α β comm)) ≫
      (flagComplexMappingConeIso φ').hom =
    (flagComplexMappingConeIso φ).hom ≫
      mappingCone.map _ _ _ _ (flipFunctor_map_flagComplexMap_comm φ α β comm) := by
  ext n p : 2
  simp only [HomologicalComplex.comp_f, HomologicalComplex₂.flipFunctor_map_f_f,
    flagComplexMappingConeIso_hom_f_f]
  rw [← HomologicalComplex.comp_f, flagComplexMap_mappingConeFunctorMap_f_comp]
  simp

end Naturality

end TauCeti.IntervalDiagram
