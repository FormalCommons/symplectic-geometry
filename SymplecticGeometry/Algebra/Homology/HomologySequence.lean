/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The connecting morphism of the homology sequence and functors

Let `F : C ⥤ D` be an additive functor between abelian categories that preserves homology, and
let `S` be a short exact sequence of homological complexes in `C` whose image under `F` is short
exact. Through the comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso` of the
homology of a complex mapped along `F` with `F` applied to its homology, the connecting
morphism of the image of `S` is `F` applied to the connecting morphism of `S`
(`HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`).

Both connecting morphisms are evaluated by Mathlib's `ShortComplex.ShortExact.δ_eq` on a lift of
a cycle, taken over the pullback that makes the lift exist. The comparison sends the class of
the image of a cycle to the image of its class
(in the namespace `HomologicalComplex`,
`liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [CategoryWithHomology C] [CategoryWithHomology D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [F.PreservesHomology] {ι : Type*} {c : ComplexShape ι}

/-- The comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso` sends the class of the
cycle `F x` of the complex `K` mapped along `F` to `F` applied to the class of the cycle `x`
of `K`. -/
@[reassoc]
theorem liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    (K : HomologicalComplex C c) {A : C} {i : ι} (x : A ⟶ K.X i) (j : ι) (hj : c.next i = j)
    (hx : x ≫ K.d i j = 0) :
    ((F.mapHomologicalComplex c).obj K).liftCycles (F.map x) j hj
        (by simp [← F.map_comp, hx]) ≫
        ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
          (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app K =
      F.map (K.liftCycles x j hj hx ≫ K.homologyπ i) := by
  rw [Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app, F.map_comp,
    ← Category.assoc]
  congr 1
  rw [← Iso.eq_comp_inv, ← cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles i),
    liftCycles_i, Category.assoc, Functor.mapCyclesIso_inv_comp_iCycles, ← F.map_comp,
    liftCycles_i]

end HomologicalComplex

namespace HomologicalComplex.HomologySequence

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive] [F.PreservesHomology] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
  (hS' : (S.map (F.mapHomologicalComplex c)).ShortExact) (i j : ι) (hij : c.Rel i j)

/-- **An exact functor commutes with the connecting morphism of the homology sequence.** For an
additive functor `F` between abelian categories that preserves homology and a short exact
sequence `S` of complexes whose image under `F` is short exact, the connecting morphism of the
image, followed by the comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso` in the
target degree, is the comparison in the source degree followed by `F` applied to the connecting
morphism of `S`. The image of `S` is always short exact, since `F` is exact; the proof `hS'` of
this is an argument, so that the statement applies to whichever proof the connecting morphism of
the image was built with. -/
@[reassoc]
theorem δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app :
    hS'.δ i j hij ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c j).hom.app S.X₁ =
      (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃ ≫ F.map (hS.δ i j hij) := by
  -- the pullback over which a cycle of `S.X₃` in degree `i` lifts to a chain of `S.X₂`
  let P := pullback (S.g.f i) (S.X₃.iCycles i)
  have hSj := hS.map_of_exact (HomologicalComplex.eval C c j)
  have := hSj.mono_f
  have : Epi (S.g.f i) := (hS.map_of_exact (HomologicalComplex.eval C c i)).epi_g
  have := F.preservesFiniteColimits_of_preservesHomology
  let x₃ : P ⟶ S.X₃.X i := pullback.snd _ _ ≫ S.X₃.iCycles i
  have hx₃ : x₃ ≫ S.X₃.d i j = 0 := by simp [x₃]
  have hx₂ : pullback.fst _ _ ≫ S.g.f i = x₃ := pullback.condition
  let x₁ : P ⟶ S.X₁.X j := hSj.exact.lift (pullback.fst _ _ ≫ S.X₂.d i j) (by
    dsimp
    rw [Category.assoc, ← S.g.comm, reassoc_of% hx₂, hx₃])
  have hx₁ : x₁ ≫ S.f.f j = pullback.fst _ _ ≫ S.X₂.d i j := hSj.exact.lift_f _ _
  have h := hS.δ_eq i j hij x₃ hx₃ _ hx₂ x₁ hx₁ _ rfl
  have hFx₃ : F.map x₃ ≫ ((F.mapHomologicalComplex c).obj S.X₃).d i j = 0 := by
    simp [← F.map_comp, hx₃]
  have h' := hS'.δ_eq i j hij (F.map x₃) hFx₃ (F.map (pullback.fst _ _))
    (by simp [← F.map_comp, hx₂]) (F.map x₁)
    (by dsimp; rw [← F.map_comp, ← F.map_comp, hx₁]) _ rfl
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃] at h'
  -- the class of the cycle `F x₃`, which runs over all classes since `pullback.snd` is onto
  let e := ((F.mapHomologicalComplex c).obj S.X₃).liftCycles (F.map x₃) j (c.next_eq' hij) hFx₃ ≫
    ((F.mapHomologicalComplex c).obj S.X₃).homologyπ i
  have he : e ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃ =
      F.map (S.X₃.liftCycles x₃ j (c.next_eq' hij) hx₃ ≫ S.X₃.homologyπ i) := by
    rw [Category.assoc,
      liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  have : Epi e := by
    rw [← epi_comp_iff_of_isIso _ ((F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app
      S.X₃), he]
    have : S.X₃.liftCycles x₃ j (c.next_eq' hij) hx₃ = pullback.snd _ _ := by
      rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
    rw [this]
    exact F.map_epi _
  rw [← cancel_epi e, reassoc_of% he, ← F.map_comp, Category.assoc (h := hS.δ i j hij), h]
  dsimp only [e]
  rw [Category.assoc, reassoc_of% h',
    liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]

end HomologicalComplex.HomologySequence

end
