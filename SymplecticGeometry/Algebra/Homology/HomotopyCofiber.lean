/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Homology of a homotopy cofiber with acyclic target

Let `φ : F ⟶ G` be a morphism of homological complexes in an abelian category, over a complex
shape `c` in which every index is the target of a relation (as for `ComplexShape.down ℕ`). If
`G` is acyclic, the homology of Mathlib's `HomologicalComplex.homotopyCofiber φ` is that of `F`
shifted by one: for `c.Rel i j` it is isomorphic to `F.homology j` in degree `i`
(`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`), and it vanishes in a degree `i`
which is the source of no relation
(`HomologicalComplex.homotopyCofiber.isZero_homology_of_acyclic_of_not_rel`). For chain
complexes indexed by `ℕ`, this is the homology of `F` in degree `n` placed in degree `n + 1`, with
zero in degree `0`.

The proof uses Tau Ceti's degreewise split short exact sequence
`G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)`
(`HomologicalComplex.homotopyCofiber.coneShortComplex_shortExact`). Its second map is a
quasi-isomorphism when `G` is acyclic
(`CategoryTheory.ShortComplex.ShortExact.quasiIso_g_iff`). The homology of the cone of
`F ⟶ 0` is that of `F` shifted by one, through the connecting morphism of the same sequence for
`𝟙 F`, whose middle term is acyclic (`HomologicalComplex.homotopyCofiber.acyclic_id`); this is
`HomologicalComplex.homotopyCofiber.homologyZeroIso`.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]

section Zero

variable (F : HomologicalComplex C c)

/-- The homology of the cone of `F ⟶ 0` in degree `i` is that of `F` in degree `j`, for
`c.Rel i j`: it is the connecting morphism of the short exact sequence
`F ⟶ homotopyCofiber (𝟙 F) ⟶ homotopyCofiber (F ⟶ 0)`, whose middle term is acyclic. -/
def homologyZeroIso (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).homology i ≅ F.homology j :=
  (coneShortComplex_shortExact (𝟙 F) hc).δIso i j hij
    ((acyclic_id F hc i).isZero_homology) ((acyclic_id F hc j).isZero_homology)

theorem homologyZeroIso_hom (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hij : c.Rel i j) :
    (homologyZeroIso F hc i j hij).hom = (coneShortComplex_shortExact (𝟙 F) hc).δ i j hij :=
  (rfl)

/-- The homology of the cone of `F ⟶ 0` vanishes in a degree `i` which is the source of no
relation, since the cone itself is zero there. -/
theorem isZero_homology_zero_of_not_rel (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    IsZero ((homotopyCofiber (0 : F ⟶ 0)).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_X (0 : F ⟶ 0) i ((eval C c i).map_isZero (Limits.isZero_zero _))
      fun _ hij ↦ absurd (c.next_eq' hij ▸ hij) hi)

end Zero

variable {F G : HomologicalComplex C c} (φ : F ⟶ G)

/-- If `G` is acyclic, the projection `homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)`, which
forgets the summand `G`, is a quasi-isomorphism. -/
theorem quasiIso_coneShortComplex_g (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) :
    QuasiIso (coneShortComplex φ hc).g :=
  (coneShortComplex_shortExact φ hc).quasiIso_g_iff.2 hG

/-- **The homology of a homotopy cofiber with acyclic target.** If `G` is acyclic, the homology
of the cone of `φ : F ⟶ G` in degree `i` is isomorphic to that of `F` in degree `j`, for
`c.Rel i j`. -/
def homologyIsoOfAcyclic (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i j : ι)
    (hij : c.Rel i j) :
    (homotopyCofiber φ).homology i ≅ F.homology j :=
  have := quasiIso_coneShortComplex_g φ hc hG
  isoOfQuasiIsoAt (coneShortComplex φ hc).g i ≪≫ homologyZeroIso F hc i j hij

theorem homologyIsoOfAcyclic_hom (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i j : ι)
    (hij : c.Rel i j) :
    (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      homologyMap (coneShortComplex φ hc).g i ≫ (coneShortComplex_shortExact (𝟙 F) hc).δ i j hij :=
  (rfl)

/-- If `G` is acyclic, the homology of the cone of `φ : F ⟶ G` vanishes in a degree which is the
source of no relation. -/
theorem isZero_homology_of_acyclic_of_not_rel (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i : ι)
    (hi : ¬ c.Rel i (c.next i)) : IsZero ((homotopyCofiber φ).homology i) :=
  have := quasiIso_coneShortComplex_g φ hc hG
  (isZero_homology_zero_of_not_rel F i hi).of_iso (isoOfQuasiIsoAt (coneShortComplex φ hc).g i)

end HomologicalComplex.homotopyCofiber

end
