/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import SymplecticGeometry.CategoryTheory.Limits.Latching
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import SymplecticGeometry.Algebra.Homology.ShortComplex.LiftingProperties

/-!
# Colimits over finite posets with cofibrant latching maps are projective

Let `F : B ⥤ C` be a diagram indexed by a finite partial order `B`. For `b : B`, the latching
object `F.latchingObj b` of `F` at `b` is the colimit of `F.latchingDiagram b`, the restriction of
`F` to `Set.Iio b`, and the latching map `F.latchingMap b : F.latchingObj b ⟶ F.obj b` is the
morphism induced by the maps `F.obj i ⟶ F.obj b`; these are defined in
`SymplecticGeometry.CategoryTheory.Limits.Latching`.

This file shows that a morphism from a colimit of `F` lifts along any morphism `p` against
which every latching map has the left lifting property. Hence a colimit of `F` is projective
when each latching map has the left lifting property with respect to every epimorphism. In an
abelian category, this holds when each latching map is a monomorphism with projective cokernel.

The proof is the usual Reedy argument, with lifts in place of pushouts: a morphism from the
colimit to the target of `p` is a cocone on `F`, and it is lifted along `p` one
element of `B` at a time, by induction over the finite lower sets of `B`. At a maximal element
`m` of a lower set, the lifts already chosen below `m` form a cocone on the restriction of `F` to
`Set.Iio m`, hence a morphism out of the latching object, and the lifting property of the
latching map at `m` extends it to `F.obj m`.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_lift_of_hasLiftingProperty`: a morphism from a colimit
  of `F` to `X` lifts along `p : E ⟶ X` when every latching map has the left lifting property
  with respect to `p`.
* `CategoryTheory.projective_of_isColimit_of_hasLiftingProperty`: the colimit of `F` is
  projective when every latching map has the left lifting property with respect to every
  epimorphism.
* `CategoryTheory.projective_colimit_of_mono_of_projective_cokernel`: in an abelian category,
  the colimit of `F` is projective when every latching map is a monomorphism with projective
  cokernel.
* `CategoryTheory.mono_and_projective_cokernel_of_arrowIso`: being a monomorphism with projective
  cokernel is invariant under isomorphisms of arrows, so that the hypotheses of the previous
  result can be checked on any arrow isomorphic to a latching map.

## References

* [M. Hovey, *Model categories*, §5.1][Hovey1999]
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {B : Type*} [PartialOrder B] {F : B ⥤ C}

/-- The induction step of `Limits.IsColimit.exists_lift_of_hasLiftingProperty`: over every finite
lower set `S` of `B`, a cocone `c` on `F` followed by `f : c.pt ⟶ X` lifts along `p` to a
compatible family of morphisms `F.obj b ⟶ E`, `b ∈ S`. -/
private theorem exists_lift_of_isLowerSet
    [∀ b : B, HasColimit (F.latchingDiagram b)]
    {E X : C} (p : E ⟶ X)
    (h : ∀ b : B, HasLiftingProperty (F.latchingMap b) p)
    (c : Cocone F) (f : c.pt ⟶ X) (S : Finset B) (hS : IsLowerSet (S : Set B)) :
    ∃ l : ∀ b, b ∈ S → (F.obj b ⟶ E), (∀ b hb, l b hb ≫ p = c.ι.app b ≫ f) ∧
      ∀ b₁ b₂ (h₁₂ : b₁ ≤ b₂) hb₁ hb₂, F.map (homOfLE h₁₂) ≫ l b₂ hb₂ = l b₁ hb₁ := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun b hb ↦ absurd hb (Finset.notMem_empty b), fun _ hb ↦ absurd hb (by simp),
      fun _ _ _ hb ↦ absurd hb (by simp)⟩
  obtain ⟨m, hmax⟩ := S.exists_maximal hne
  have hmS : m ∈ S := hmax.prop
  -- the elements of `S` below `m` form the lower set `S.erase m`
  have hlt {b : B} (hb : b ∈ S.erase m) : ¬m ≤ b := fun hmb ↦
    (Finset.ne_of_mem_erase hb) (hmax.eq_of_ge (Finset.mem_of_mem_erase hb) hmb)
  have hS' : IsLowerSet (S.erase m : Set B) := by
    intro x y hyx hx
    have hxS := Finset.mem_of_mem_erase hx
    refine Finset.mem_erase.2 ⟨?_, hS hyx hxS⟩
    rintro rfl
    exact hlt hx hyx
  have hmem {b : B} (hb : b < m) : b ∈ S.erase m :=
    Finset.mem_erase.2 ⟨hb.ne, hS hb.le hmS⟩
  obtain ⟨l, hl, hlc⟩ := ih _ (Finset.erase_ssubset hmS) hS'
  -- the lifts below `m` form a cocone on the restriction of `F` to `Set.Iio m`
  let s : Cocone (F.latchingDiagram m) :=
    { pt := E
      ι :=
        { app b := l b.val (hmem b.property)
          naturality b₁ b₂ g := by
            dsimp; rw [Category.comp_id]
            exact hlc b₁.val b₂.val (leOfHom g) (hmem b₁.property) (hmem b₂.property) } }
  have sq : CommSq (colimit.desc _ s) (F.latchingMap m) p
      (c.ι.app m ≫ f) := ⟨colimit.hom_ext fun b ↦ by simp [s, hl]⟩
  have := h m
  have heq {b : B} (hb : b ∈ S) (hb' : b ∉ S.erase m) : m = b := by
    by_contra hne
    exact hb' (Finset.mem_erase.2 ⟨Ne.symm hne, hb⟩)
  refine ⟨fun b hb ↦ if hb' : b ∈ S.erase m then l b hb' else
    eqToHom (congrArg F.obj (heq hb hb').symm) ≫ sq.lift, fun b hb ↦ ?_,
    fun b₁ b₂ h₁₂ hb₁ hb₂ ↦ ?_⟩
  · dsimp only
    split_ifs with hb'
    · exact hl b hb'
    · obtain rfl := heq hb hb'
      simp
  · dsimp only
    by_cases hb₂' : b₂ ∈ S.erase m
    · simp only [hb₂', show b₁ ∈ S.erase m from hS' h₁₂ hb₂', ↓reduceDIte]
      exact hlc b₁ b₂ h₁₂ _ hb₂'
    obtain rfl := heq hb₂ hb₂'
    by_cases hb₁' : b₁ ∈ S.erase m
    · have hb : b₁ < m := lt_of_le_of_ne h₁₂ (Finset.ne_of_mem_erase hb₁')
      have hι := F.ι_latchingMap m ⟨b₁, hb⟩
      simp only [hb₂', hb₁', ↓reduceDIte, eqToHom_refl, Category.id_comp]
      rw [← hι, Category.assoc, sq.fac_left]
      exact colimit.ι_desc s ⟨b₁, hb⟩
    · obtain rfl := heq hb₁ hb₁'
      simp

/-- Let `F : B ⥤ C` be a diagram over a finite partial order, and let `p : E ⟶ X` be a morphism
such that, for each `b : B`, the latching map of `F` at `b`, from the colimit of `F` over
`Set.Iio b` to `F.obj b`, has the left lifting property with respect to `p`. Then every morphism
from a colimit of `F` to `X` factors through `p`. -/
theorem Limits.IsColimit.exists_lift_of_hasLiftingProperty [Finite B]
    [∀ b : B, HasColimit (F.latchingDiagram b)]
    {E X : C} (p : E ⟶ X)
    (h : ∀ b : B, HasLiftingProperty (F.latchingMap b) p)
    {c : Cocone F} (hc : IsColimit c) (f : c.pt ⟶ X) : ∃ g : c.pt ⟶ E, g ≫ p = f := by
  have := Fintype.ofFinite B
  obtain ⟨l, hl, hlc⟩ := exists_lift_of_isLowerSet p h c f Finset.univ
    (by simpa using isLowerSet_univ)
  let s : Cocone F :=
    { pt := E
      ι :=
        { app b := l b (Finset.mem_univ b)
          naturality b₁ b₂ g := by
            dsimp; rw [Category.comp_id]
            exact hlc b₁ b₂ (leOfHom g) (Finset.mem_univ _) (Finset.mem_univ _) } }
  exact ⟨hc.desc s, hc.hom_ext fun b ↦ by simp [s, hl]⟩

/-- Let `F : B ⥤ C` be a diagram over a finite partial order, and suppose that for each `b : B`
the latching map of `F` at `b`, from the colimit of `F` over `Set.Iio b` to `F.obj b`, has the
left lifting property with respect to every epimorphism. Then every colimit of `F` is
projective. -/
theorem projective_of_isColimit_of_hasLiftingProperty [Finite B]
    [∀ b : B, HasColimit (F.latchingDiagram b)]
    (h : ∀ (b : B) {X Y : C} (p : X ⟶ Y) [Epi p],
      HasLiftingProperty (F.latchingMap b) p)
    {c : Cocone F} (hc : IsColimit c) : Projective c.pt where
  factors f e _ := hc.exists_lift_of_hasLiftingProperty e (fun b ↦ h b e) f

/-- In an abelian category, let `F : B ⥤ C` be a diagram over a finite partial order such that,
for each `b : B`, the latching map of `F` at `b`, from the colimit of `F` over `Set.Iio b` to
`F.obj b`, is a monomorphism with projective cokernel. Then the colimit of `F` is projective.

The colimits involved exist, since `C` has finite colimits; they are taken as instance arguments
so that the statement can name them. -/
theorem projective_colimit_of_mono_of_projective_cokernel [Abelian C] [Finite B]
    [HasColimit F] [∀ b : B, HasColimit (F.latchingDiagram b)]
    [∀ b : B, Mono (F.latchingMap b)]
    [∀ b : B, Projective (cokernel (F.latchingMap b))] :
    Projective (colimit F) := by
  refine projective_of_isColimit_of_hasLiftingProperty (fun b _ _ p _ ↦ ?_) (colimit.isColimit F)
  let f := F.latchingMap b
  have hf : Mono f := ‹∀ b' : B, Mono (F.latchingMap b')› b
  have : Projective (ShortComplex.cokernelSequence f).X₃ := by
    rw [ShortComplex.cokernelSequence_X₃]; infer_instance
  exact (TauCeti.cokernelSequence_shortExact f).hasLiftingProperty_f p

/-- A morphism isomorphic, as an arrow, to a monomorphism with projective cokernel is a
monomorphism with projective cokernel. -/
theorem mono_and_projective_cokernel_of_arrowIso [HasZeroMorphisms C] {f g : Arrow C}
    [HasCokernel f.hom] [HasCokernel g.hom] (e : f ≅ g)
    (h : Mono f.hom ∧ Projective (cokernel f.hom)) :
    Mono g.hom ∧ Projective (cokernel g.hom) :=
  ⟨((MorphismProperty.monomorphisms C).arrow_iso_iff e).1 h.1,
    Projective.of_iso (cokernel.mapIso _ _ (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
      (Arrow.w e.hom).symm) h.2⟩

end CategoryTheory

end
