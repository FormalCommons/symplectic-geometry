/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# Maps out of a homotopy cofiber

Let `φ : F ⟶ G` be a morphism of homological complexes in a preadditive category. Mathlib's
`HomologicalComplex.homotopyCofiber.desc φ ψ H` is the map out of the mapping cone of `φ`
induced by a morphism `ψ : G ⟶ K` and a homotopy `H : φ ≫ ψ ∼ 0`. This file shows how it
behaves under composition on the right and under the maps of cones
`HomologicalComplex.homotopyCofiber.mapArrowHom` induced by morphisms of arrows.

* `HomologicalComplex.homotopyCofiber.desc_ofEq_comp`,
  `HomologicalComplex.homotopyCofiber.mapArrowHom_desc_ofEq`: for the homotopy
  `Homotopy.ofEq h` of an equality `h : φ ≫ ψ = 0`, composing `desc` with `k` on the right gives
  the map induced by `ψ ≫ k`, and composing it on the left with the map of cones of a morphism of
  arrows `α` gives the map induced by `α.right ≫ ψ`. Both follow from Tau Ceti's description of
  these maps by components, `HomologicalComplex.homotopyCofiber.desc_ofEq_f` and
  `HomologicalComplex.homotopyCofiber.mapArrowHom_f_sndX`.
* `HomologicalComplex.homotopyCofiber.desc_comp`,
  `HomologicalComplex.homotopyCofiber.mapArrowHom_desc`: the same for any homotopy `H`, which is
  composed with `k`, or with `α.left`, along the way. These follow from Mathlib's components
  `HomologicalComplex.homotopyCofiber.desc_f` and `HomologicalComplex.homotopyCofiber.desc_f'`.
* `HomologicalComplex.homotopyCofiber.desc_congr`: `desc φ ψ H` depends only on `ψ` and on the
  family of maps `H.hom`, not on the proofs that `H` carries. This compares the maps that the
  lemmas above give for homotopies built in different ways, and lets `ψ` be rewritten inside
  `desc`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex.homotopyCofiber


variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- The map out of the mapping cone of `φ : F ⟶ G` induced by `ψ` with `φ ≫ ψ = 0`, followed by
`k`, is the map induced by `ψ ≫ k`. -/
@[simp, reassoc]
theorem desc_ofEq_comp {K K' : HomologicalComplex C c} (ψ : G ⟶ K) (h : φ ≫ ψ = 0)
    (k : K ⟶ K') :
    desc φ ψ (Homotopy.ofEq h) ≫ k =
      desc φ (ψ ≫ k) (Homotopy.ofEq (by rw [← Category.assoc, h, zero_comp])) := by
  ext i
  simp

/-- Let `α` be a morphism of arrows from `φ : F ⟶ G` to `φ' : F' ⟶ G'`, and let `ψ : G' ⟶ K`
satisfy `φ' ≫ ψ = 0`. The map of cones `mapArrowHom φ φ' hc α`, followed by the map out of the
cone of `φ'` induced by `ψ`, is the map out of the cone of `φ` induced by `α.right ≫ ψ`. -/
@[simp, reassoc]
theorem mapArrowHom_desc_ofEq {F' G' K : HomologicalComplex C c} (φ' : F' ⟶ G')
    [HasHomotopyCofiber φ'] (hc : ∀ j, ∃ i, c.Rel i j) (α : Arrow.mk φ ⟶ Arrow.mk φ')
    (ψ : G' ⟶ K) (h : φ' ≫ ψ = 0) :
    mapArrowHom φ φ' hc α ≫ desc φ' ψ (Homotopy.ofEq h) =
      desc φ (α.right ≫ ψ) (Homotopy.ofEq (by
        rw [← Category.assoc, ← Arrow.w_mk α, Category.assoc, h, comp_zero])) := by
  ext i
  simp

/-- The map out of the mapping cone of `φ : F ⟶ G` induced by `ψ` and a homotopy
`H : φ ≫ ψ ∼ 0`, followed by `k`, is the map induced by `ψ ≫ k` and the homotopy `H` composed
with `k`. -/
@[reassoc]
theorem desc_comp {K K' : HomologicalComplex C c} (ψ : G ⟶ K) (H : Homotopy (φ ≫ ψ) 0)
    (k : K ⟶ K') :
    desc φ ψ H ≫ k =
      desc φ (ψ ≫ k) (((Homotopy.ofEq (Category.assoc _ _ _).symm).trans (H.compRight k)).trans
        (Homotopy.ofEq zero_comp)) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · simp [desc_f _ _ _ _ _ hi]
  · simp [desc_f' _ _ _ _ hi]

/-- Let `α` be a morphism of arrows from `φ : F ⟶ G` to `φ' : F' ⟶ G'`, and let `ψ : G' ⟶ K`
come with a homotopy `H : φ' ≫ ψ ∼ 0`. The map of cones `mapArrowHom φ φ' hc α`, followed by the
map out of the cone of `φ'` induced by `ψ` and `H`, is the map out of the cone of `φ` induced by
`α.right ≫ ψ` and the homotopy `H` composed on the left with `α.left`. -/
@[reassoc]
theorem mapArrowHom_desc {F' G' K : HomologicalComplex C c} (φ' : F' ⟶ G')
    [HasHomotopyCofiber φ'] (hc : ∀ j, ∃ i, c.Rel i j) (α : Arrow.mk φ ⟶ Arrow.mk φ')
    (ψ : G' ⟶ K) (H : Homotopy (φ' ≫ ψ) 0) :
    mapArrowHom φ φ' hc α ≫ desc φ' ψ H =
      desc φ (α.right ≫ ψ) ((Homotopy.ofEq (by
          rw [← Category.assoc, ← Arrow.w_mk α, Category.assoc])).trans
        ((H.compLeft α.left).trans (Homotopy.ofEq comp_zero))) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · refine ext_from_X φ _ i hi ?_ ?_
    · simp [desc_f _ _ _ _ _ hi]
    · simp [desc_f _ _ _ _ _ hi]
  · refine ext_from_X' φ i hi ?_
    simp [desc_f' _ _ _ _ hi]

/-- The map out of the mapping cone of `φ` induced by `ψ` and a homotopy `H : φ ≫ ψ ∼ 0` depends
only on `ψ` and on the maps `H.hom` of the homotopy: if `ψ = ψ'` and `H.hom = H'.hom`, then
`desc φ ψ H = desc φ ψ' H'`. -/
theorem desc_congr {K : HomologicalComplex C c} {ψ ψ' : G ⟶ K} (H : Homotopy (φ ≫ ψ) 0)
    (H' : Homotopy (φ ≫ ψ') 0) (hψ : ψ = ψ') (hH : H.hom = H'.hom) :
    desc φ ψ H = desc φ ψ' H' := by
  subst hψ
  obtain ⟨_, _, _⟩ := H
  obtain ⟨_, _, _⟩ := H'
  cases hH
  rfl

end HomologicalComplex.homotopyCofiber

end
