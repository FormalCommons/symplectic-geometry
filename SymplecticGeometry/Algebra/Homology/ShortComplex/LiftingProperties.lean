/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Lifting against epimorphisms along a monomorphism with projective cokernel

Let `S` be a short exact short complex in a balanced preadditive category whose third object
`S.X₃` is projective. Then `S.f` has the left lifting property with respect to every epimorphism
(`CategoryTheory.ShortComplex.ShortExact.hasLiftingProperty_f`). This is the property of a
cofibration in the projective model structure on complexes, taken one degree at a time.

The proof splits `S` (`ShortComplex.ShortExact.splittingOfProjective`): given a square from
`S.f` to an epimorphism `p`, the retraction of `S.f` gives the lift on the first summand, and the
projectivity of `S.X₃` the lift on the second.
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C]

/-- In a balanced preadditive category, the first map of a short exact short complex whose third
object is projective has the left lifting property with respect to every epimorphism. -/
theorem hasLiftingProperty_f {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₃]
    {X Y : C} (p : X ⟶ Y) [Epi p] : HasLiftingProperty S.f p where
  sq_hasLift {t b} sq := by
    let σ := hS.splittingOfProjective
    have hf := σ.f_r
    have hid := σ.id
    have hw := sq.w
    refine ⟨⟨{
      l := σ.r ≫ t + S.g ≫ Projective.factorThru (σ.s ≫ (b - σ.r ≫ t ≫ p)) p
      fac_left := by simp [reassoc_of% hf]
      fac_right := ?_ }⟩⟩
    have hgs : S.g ≫ σ.s = 𝟙 _ - σ.r ≫ S.f := eq_sub_of_add_eq' hid
    simp only [add_comp, Category.assoc, Projective.factorThru_comp]
    rw [reassoc_of% hgs]
    simp [reassoc_of% hf, hw]

end CategoryTheory.ShortComplex.ShortExact

end
