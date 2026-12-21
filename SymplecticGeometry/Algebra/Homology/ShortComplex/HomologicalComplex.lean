/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cycles of a homological complex

Facts about the cycles `HomologicalComplex.cycles` of a homological complex that complement
Mathlib's file of the same name.

## Main results

* `HomologicalComplex.liftCycles_comp_iCycles`: a morphism `a` into the cycles `K.cycles i` is
  the lift through `K.liftCycles` of its composite `a ≫ K.iCycles i` with the inclusion.
* `HomologicalComplex.liftCycles_iCycles`: lifting the inclusion `K.iCycles i` of the cycles
  back through `K.liftCycles` gives the identity of `K.cycles i`.
* `HomologicalComplex.liftCycles_sum`, `HomologicalComplex.liftCycles_zsmul`: in a preadditive
  category, the lift to the cycles of a finite sum of morphisms is the sum of their lifts, and the
  lift of an integer multiple is that multiple of the lift.
* `HomologicalComplex.mono_homologyMap_of_mono_of_d_eq_zero`: a morphism of complexes `K ⟶ L`
  that is a monomorphism in degree `j` is one on homology in degree `j` when the differential of
  `L` into degree `j` vanishes. Its proof adapts Mathlib's
  `HomologicalComplex.mono_homologyMap_of_mono_of_not_rel`, which assumes instead that no
  differential goes into degree `j`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- A morphism `a` into the cycles of a complex `K` in degree `i` is the lift, through
`K.liftCycles`, of its composite with the inclusion `K.iCycles i`. -/
@[simp]
theorem liftCycles_comp_iCycles {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape ι} (K : HomologicalComplex C c) {i : ι} [K.HasHomology i] {A : C}
    (a : A ⟶ K.cycles i) (j : ι) (hj : c.next i = j) (hz : (a ≫ K.iCycles i) ≫ K.d i j = 0) :
    K.liftCycles (a ≫ K.iCycles i) j hj hz = a := by
  rw [← cancel_mono (K.iCycles i), liftCycles_i]

/-- Lifting the inclusion `K.iCycles i` of the cycles of a complex `K` in degree `i` back to the
cycles gives the identity of `K.cycles i`. -/
@[simp]
theorem liftCycles_iCycles {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j : ι) [K.HasHomology i] (hj : c.next i = j) :
    K.liftCycles (K.iCycles i) j hj (K.iCycles_d i j) = 𝟙 _ := by
  simpa using K.liftCycles_comp_iCycles (𝟙 _) j hj (by simp)

/-- In a preadditive category, the lift to the cycles of a complex `K` of a finite sum of
morphisms `f k`, each of whose composites with the differential vanishes, is the sum of their
lifts. -/
theorem liftCycles_sum {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) {i : ι} [K.HasHomology i] {A : C} {α : Type*} (s : Finset α)
    (f : α → (A ⟶ K.X i)) (j : ι) (hj : c.next i = j) (hz : (∑ k ∈ s, f k) ≫ K.d i j = 0)
    (hf : ∀ k, f k ≫ K.d i j = 0) :
    K.liftCycles (∑ k ∈ s, f k) j hj hz = ∑ k ∈ s, K.liftCycles (f k) j hj (hf k) := by
  rw [← cancel_mono (K.iCycles i)]
  simp [Preadditive.sum_comp]

/-- In a preadditive category, the lift to the cycles of a complex `K` of an integer multiple
`m • f` of a morphism `f` whose composite with the differential vanishes is `m` times the lift
of `f`. -/
theorem liftCycles_zsmul {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) {i : ι} [K.HasHomology i] {A : C} (m : ℤ) (f : A ⟶ K.X i)
    (j : ι) (hj : c.next i = j) (hz : (m • f) ≫ K.d i j = 0) (hf : f ≫ K.d i j = 0) :
    K.liftCycles (m • f) j hj hz = m • K.liftCycles f j hj hf := by
  rw [← cancel_mono (K.iCycles i)]
  simp [Preadditive.zsmul_comp]

/-- A morphism of complexes `φ : K ⟶ L` that is a monomorphism in degree `j` is a monomorphism on
homology in degree `j` when the differential `L.d i j` into degree `j` vanishes: then so does
`K.d i j`, the homology of both complexes in degree `j` is their cycles, and `φ` is a monomorphism
on cycles. -/
theorem mono_homologyMap_of_mono_of_d_eq_zero {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j : ι) (hi : c.prev j = i)
    [K.HasHomology j] [L.HasHomology j] [Mono (φ.f j)] (hL : L.d i j = 0) :
    Mono (homologyMap φ j) := by
  have hK : K.d i j = 0 := (cancel_mono (φ.f j)).1 (by rw [← φ.comm, hL, comp_zero, zero_comp])
  refine ((MorphismProperty.monomorphisms C).arrow_mk_iso_iff ?_).1
    (.infer_property (cyclesMap φ j))
  exact Arrow.isoMk (K.isoHomologyπ i j hi hK) (L.isoHomologyπ i j hi hL) (by simp)

end HomologicalComplex

end
