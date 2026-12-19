/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import SymplecticGeometry.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The connecting morphism of the homology sequence and functors

Let `F : C ⥤ D` be an additive functor between abelian categories that preserves homology, and
let `S` be a short exact sequence of homological complexes in `C` whose image under `F` is short
exact. Through the comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso` of the
homology of a complex mapped along `F` with `F` applied to its homology, the connecting
morphism of the image of `S` is `F` applied to the connecting morphism of `S`
(`HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`).
Combined with Mathlib's naturality of the connecting morphism,
`HomologicalComplex.HomologySequence.δ_naturality`, this gives the form used for homology with
coefficients: for a morphism `φ` from the image of `S` under `F` to a short exact sequence `T`,
`F` applied to the connecting morphism of `S` corresponds, through the maps that `φ` induces on
homology, to the connecting morphism of `T`
(`map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap`).

The proof takes, from Tau Ceti's `CategoryTheory.ShortComplex.ShortExact.exists_cycles_lift_δ`,
an epimorphism onto the cycles of `S.X₃` with the lifts on which the connecting morphism of `S` is
computed, pushes these lifts through `F`, and compares both sides on that epimorphism. This
follows the proof of Tau Ceti's `HomologicalComplex.homologyCross_comp_δ`, which does the same for
the cross product in place of `F`.
-/

public section

open CategoryTheory Limits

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
morphism of `S`. The image of `S` is always short exact: `hS'` is `hS.map_of_exact _` once
`Functor.preservesFiniteLimits_of_preservesHomology` and
`Functor.preservesFiniteColimits_of_preservesHomology` are local instances. It is taken as an
argument so that the statement needs only `[F.PreservesHomology]`. -/
@[reassoc]
theorem δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app :
    hS'.δ i j hij ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c j).hom.app S.X₁ =
      (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃ ≫ F.map (hS.δ i j hij) := by
  -- the data computing the connecting morphism of `S` on all cycles of `S.X₃` at once
  obtain ⟨_, a₃, a₂, a₁, h₂, h₁, ha₁, _, hδ⟩ := hS.exists_cycles_lift_δ hij
  have := F.preservesFiniteColimits_of_preservesHomology
  have hx₃ : (a₃ ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by simp
  have hFx₃ : F.map (a₃ ≫ S.X₃.iCycles i) ≫ ((F.mapHomologicalComplex c).obj S.X₃).d i j = 0 := by
    dsimp; rw [← F.map_comp, hx₃, F.map_zero]
  -- the connecting morphism of the image of `S` on the image of these data
  have h' := hS'.δ_eq i j hij (F.map (a₃ ≫ S.X₃.iCycles i)) hFx₃ (F.map a₂)
    (by dsimp; rw [← F.map_comp, h₂]) (F.map a₁)
    (by dsimp; rw [← F.map_comp, ← F.map_comp, h₁]) _ rfl
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃] at h'
  have e₃ : S.X₃.liftCycles (a₃ ≫ S.X₃.iCycles i) j (c.next_eq' hij) hx₃ = a₃ := by
    rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
  -- the class of the cycle `F (a₃ ≫ iCycles)`, which runs over all classes since `a₃` is onto
  let e := ((F.mapHomologicalComplex c).obj S.X₃).liftCycles (F.map (a₃ ≫ S.X₃.iCycles i)) j
    (c.next_eq' hij) hFx₃ ≫ ((F.mapHomologicalComplex c).obj S.X₃).homologyπ i
  have he : e ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃ =
      F.map (a₃ ≫ S.X₃.homologyπ i) := by
    rw [Category.assoc,
      liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
        F S.X₃ _ j _ hx₃, e₃]
  have : Epi e := by
    rw [← epi_comp_iff_of_isIso _ ((F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app
      S.X₃), he]
    exact F.map_epi _
  rw [← cancel_epi e, reassoc_of% he, ← F.map_comp, Category.assoc (h := hS.δ i j hij), hδ]
  dsimp only [e]
  rw [Category.assoc, reassoc_of% h',
    liftCycles_map_comp_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]

/-- **The connecting morphism of a short exact sequence mapped along an exact functor onto
another.** Let `F` be an additive functor between abelian categories that preserves homology,
let `S` and `T` be short exact sequences of complexes in the source and target, and let
`φ : S.map (F.mapHomologicalComplex c) ⟶ T`. Then `F` applied to the connecting morphism of `S`,
followed by the comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso` and the map
induced on homology by the first component of `φ`, is the comparison followed by the map induced
by the third component of `φ` and the connecting morphism of `T`. -/
@[reassoc]
theorem map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap
    {T : ShortComplex (HomologicalComplex D c)} (hT : T.ShortExact)
    (φ : S.map (F.mapHomologicalComplex c) ⟶ T) :
    F.map (hS.δ i j hij) ≫ (F.mapHomologicalComplexCompHomologyFunctorIso c j).inv.app S.X₁ ≫
        homologyMap φ.τ₁ j =
      (F.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app S.X₃ ≫
        homologyMap φ.τ₃ i ≫ hT.δ i j hij := by
  have := F.preservesFiniteLimits_of_preservesHomology
  have := F.preservesFiniteColimits_of_preservesHomology
  have hS' := hS.map_of_exact (F.mapHomologicalComplex c)
  rw [← cancel_epi ((F.mapHomologicalComplexCompHomologyFunctorIso c i).hom.app S.X₃),
    ← δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app_assoc F hS hS',
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  exact δ_naturality φ hS' hT i j hij

end HomologicalComplex.HomologySequence

end
