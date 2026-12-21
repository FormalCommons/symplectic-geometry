/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
import Mathlib.Algebra.Homology.QuasiIso
import SymplecticGeometry.Algebra.Homology.ShortComplex.HomologicalComplex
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
Tau Ceti's `HomologicalComplex.homotopyCofiber.homologyZeroIso`
(`HomologicalComplex.homotopyCofiber.homologyZeroIso_hom`).

On classes, the isomorphism sends the class of a cycle `z` of the cone to the class of its
first component `z ≫ fstX φ i j hij`, without a sign
(`HomologicalComplex.homotopyCofiber.liftCycles_homologyπ_homologyIsoOfAcyclic_hom`); this
component is a cycle of `F` (`HomologicalComplex.homotopyCofiber.comp_fstX_comp_d_eq_zero`).
It follows from Mathlib's description of the connecting morphism on cycles
(`CategoryTheory.ShortComplex.ShortExact.δ_eq`), applied to the lift of `z` through `inlX`.
For a chain map `ψ` into the cone, the map it induces in homology, followed by the isomorphism,
is therefore read on first components
(`HomologicalComplex.homotopyCofiber.homologyπ_homologyMap_comp_homologyIsoOfAcyclic_hom`). If
the first component of `ψ` is `a` times a chain map `ρ` into the extension of `F` along an
embedding `e` of the complex shape that sends `j` to `i`, where `c.Rel i j`, then that
composite is `a` times the map induced by `ρ`, read through Mathlib's
`HomologicalComplex.extendHomologyIso`
(`HomologicalComplex.homotopyCofiber.homologyMap_comp_homologyIsoOfAcyclic_hom_of_comp_fstX`).
Since Mathlib's map of cones `HomologicalComplex.homotopyCofiber.mapArrowHom` induced by a
morphism of arrows `α` keeps first components up to `α.left` (Tau Ceti's
`HomologicalComplex.homotopyCofiber.mapArrowHom_f_fstX`), the isomorphism is natural in the
arrow (`HomologicalComplex.homotopyCofiber.homologyMap_mapArrowHom_comp_homologyIsoOfAcyclic_hom`).

Finally, let `S` be a short exact sequence of complexes with acyclic middle term and
`g : F ⟶ S.X₁`. The map from the cone of `g ≫ S.f` to `S.X₃` induced by `S.g`, followed by the
connecting morphism of `S`, is `-1` times `homologyIsoOfAcyclic` followed by the map induced by
`g` (`HomologicalComplex.homotopyCofiber.homologyMap_desc_comp_δ`). The sign is that of the
first component in Mathlib's differential of the cone (`HomologicalComplex.homotopyCofiber.d`).
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex.homotopyCofiber

section Cycles

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]

/-- The first component of a cycle of the mapping cone of `φ : F ⟶ G` in degree `i` is a cycle
of `F` in degree `j`, for `c.Rel i j`. -/
theorem comp_fstX_comp_d_eq_zero {A : C} {i j : ι} (hij : c.Rel i j)
    (z : A ⟶ (homotopyCofiber φ).X i) (hz : z ≫ (homotopyCofiber φ).d i j = 0) (k : ι) :
    (z ≫ fstX φ i j hij) ≫ F.d j k = 0 := by
  by_cases hjk : c.Rel j k
  · rw [Category.assoc, ← neg_eq_zero, ← Preadditive.comp_neg, ← d_fstX φ i j k hij hjk,
      ← homotopyCofiber_d, reassoc_of% hz, zero_comp]
  · rw [F.shape j k hjk, comp_zero]

end Cycles

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]

section Zero

variable (F : HomologicalComplex C c)

/-- The connecting morphism of the short exact sequence
`F ⟶ homotopyCofiber (𝟙 F) ⟶ homotopyCofiber (F ⟶ 0)`, whose middle term is acyclic, sends the
class of a cycle `z` of the cone of `F ⟶ 0` in degree `i` to the class of its first component
`z ≫ fstX (0 : F ⟶ 0) i j hij` in `F.homology j`. -/
theorem liftCycles_homologyπ_δ_coneShortComplex_id (hc : ∀ j, ∃ i, c.Rel i j) {A : C} {i j : ι}
    (hij : c.Rel i j) (z : A ⟶ (homotopyCofiber (0 : F ⟶ 0)).X i)
    (hz : z ≫ (homotopyCofiber (0 : F ⟶ 0)).d i j = 0) (k : ι) (hk : c.next j = k) :
    (homotopyCofiber (0 : F ⟶ 0)).liftCycles z j (c.next_eq' hij) hz ≫
        (homotopyCofiber (0 : F ⟶ 0)).homologyπ i ≫
          (coneShortComplex_shortExact (𝟙 F) hc).δ i j hij =
      F.liftCycles (z ≫ fstX (0 : F ⟶ 0) i j hij) k hk
          (comp_fstX_comp_d_eq_zero (0 : F ⟶ 0) hij z hz k) ≫
        F.homologyπ j := by
  refine (coneShortComplex_shortExact (𝟙 F) hc).δ_eq i j hij z hz
    (z ≫ fstX (0 : F ⟶ 0) i j hij ≫ inlX (𝟙 F) j i hij) ?_ _ ?_ k hk
  · simp [fstX_inlX_zero]
  · by_cases hj : c.Rel j (c.next j)
    · simp [inlX_d (𝟙 F) i j _ hij hj, reassoc_of% comp_fstX_comp_d_eq_zero (0 : F ⟶ 0) hij z hz]
    · simp [inlX_d' (𝟙 F) i j hij hj]

/-- Tau Ceti's isomorphism `homologyZeroIso` between the homology of the cone of `F ⟶ 0` in
degree `i` and that of `F` in degree `j` is the connecting morphism of the short exact sequence
`F ⟶ homotopyCofiber (𝟙 F) ⟶ homotopyCofiber (F ⟶ 0)`, whose middle term is acyclic. -/
theorem homologyZeroIso_hom (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hij : c.Rel i j) :
    (homologyZeroIso F hc i j hij).hom = (coneShortComplex_shortExact (𝟙 F) hc).δ i j hij := by
  rw [← cancel_epi ((homotopyCofiber (0 : F ⟶ 0)).homologyπ i), homologyπ_homologyZeroIso_hom]
  have e : (homotopyCofiber (0 : F ⟶ 0)).liftCycles ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) j
      (c.next_eq' hij) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j) = 𝟙 _ := by
    rw [← cancel_mono ((homotopyCofiber (0 : F ⟶ 0)).iCycles i)]
    simp
  have h := liftCycles_homologyπ_δ_coneShortComplex_id F hc hij
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j)
    (c.next j) rfl
  rw [e, Category.id_comp] at h
  exact h.symm

/-- The isomorphism `homologyZeroIso` sends the class of a cycle `z` of the cone of `F ⟶ 0` in
degree `i` to the class of its first component `z ≫ fstX (0 : F ⟶ 0) i j hij` in `F.homology j`,
with sign `+1`. -/
@[reassoc]
theorem liftCycles_homologyπ_homologyZeroIso_hom (hc : ∀ j, ∃ i, c.Rel i j) {A : C} {i j : ι}
    (hij : c.Rel i j) (z : A ⟶ (homotopyCofiber (0 : F ⟶ 0)).X i)
    (hz : z ≫ (homotopyCofiber (0 : F ⟶ 0)).d i j = 0) (k : ι) (hk : c.next j = k) :
    (homotopyCofiber (0 : F ⟶ 0)).liftCycles z j (c.next_eq' hij) hz ≫
        (homotopyCofiber (0 : F ⟶ 0)).homologyπ i ≫ (homologyZeroIso F hc i j hij).hom =
      F.liftCycles (z ≫ fstX (0 : F ⟶ 0) i j hij) k hk
          (comp_fstX_comp_d_eq_zero (0 : F ⟶ 0) hij z hz k) ≫
        F.homologyπ j := by
  rw [homologyZeroIso_hom]
  exact liftCycles_homologyπ_δ_coneShortComplex_id F hc hij z hz k hk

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
      homologyMap (coneShortComplex φ hc).g i ≫
        (coneShortComplex_shortExact (𝟙 F) hc).δ i j hij := by
  rw [← homologyZeroIso_hom]
  rfl

/-- If `G` is acyclic, the isomorphism `homologyIsoOfAcyclic` sends the class of a cycle `z` of
the cone of `φ : F ⟶ G` in degree `i` to the class of its first component `z ≫ fstX φ i j hij`
in `F.homology j`, with sign `+1`. -/
@[reassoc]
theorem liftCycles_homologyπ_homologyIsoOfAcyclic_hom (hc : ∀ j, ∃ i, c.Rel i j)
    (hG : G.Acyclic) {A : C} {i j : ι} (hij : c.Rel i j) (z : A ⟶ (homotopyCofiber φ).X i)
    (hz : z ≫ (homotopyCofiber φ).d i j = 0) (k : ι) (hk : c.next j = k) :
    (homotopyCofiber φ).liftCycles z j (c.next_eq' hij) hz ≫
        (homotopyCofiber φ).homologyπ i ≫ (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      F.liftCycles (z ≫ fstX φ i j hij) k hk (comp_fstX_comp_d_eq_zero φ hij z hz k) ≫
        F.homologyπ j := by
  rw [homologyIsoOfAcyclic_hom, homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc,
    ← homologyZeroIso_hom]
  refine (liftCycles_homologyπ_homologyZeroIso_hom F hc hij _ _ k hk).trans ?_
  congr 2
  simp

/-- If `G` is acyclic, the isomorphism `homologyIsoOfAcyclic` sends the class of a cycle of the
cone of `φ : F ⟶ G` in degree `i` to the class of its first component in `F.homology j`: the
case of `liftCycles_homologyπ_homologyIsoOfAcyclic_hom` for the universal cycle `iCycles i`. -/
@[reassoc]
theorem homologyπ_homologyIsoOfAcyclic_hom (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic)
    {i j : ι} (hij : c.Rel i j) (k : ι) (hk : c.next j = k) :
    (homotopyCofiber φ).homologyπ i ≫ (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      F.liftCycles ((homotopyCofiber φ).iCycles i ≫ fstX φ i j hij) k hk
          (comp_fstX_comp_d_eq_zero φ hij _ ((homotopyCofiber φ).iCycles_d i j) k) ≫
        F.homologyπ j := by
  let K := homotopyCofiber φ
  have hz : K.iCycles i ≫ K.d i j = 0 := K.iCycles_d i j
  rw [← liftCycles_homologyπ_homologyIsoOfAcyclic_hom φ hc hG hij _ hz k hk,
    liftCycles_iCycles, Category.id_comp]

/-- If `G` is acyclic, a chain map `ψ : K ⟶ homotopyCofiber φ` followed in homology by
`homologyIsoOfAcyclic` sends the class of a cycle `z` of `K` in degree `i` to the class of the
first component of `ψ z` in `F.homology j`. It is stated for the universal cycle
`K.iCycles i`. -/
@[reassoc]
theorem homologyπ_homologyMap_comp_homologyIsoOfAcyclic_hom {K : HomologicalComplex C c}
    (ψ : K ⟶ homotopyCofiber φ) (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) {i j : ι}
    (hij : c.Rel i j) (k : ι) (hk : c.next j = k) :
    K.homologyπ i ≫ homologyMap ψ i ≫ (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      F.liftCycles ((K.iCycles i ≫ ψ.f i) ≫ fstX φ i j hij) k hk
          (comp_fstX_comp_d_eq_zero φ hij _
            (by rw [Category.assoc, ψ.comm, K.iCycles_d_assoc, zero_comp]) k) ≫
        F.homologyπ j := by
  rw [homologyπ_naturality_assoc, homologyπ_homologyIsoOfAcyclic_hom φ hc hG hij k hk,
    comp_liftCycles_assoc]
  simp

/-- **Reading a map into a homotopy cofiber with acyclic target in homology.** Let `G` be
acyclic, `ψ : K ⟶ homotopyCofiber φ` a chain map, `e` an embedding of `c` into itself with
`e.f j = i` for `c.Rel i j` (such as `ComplexShape.embeddingDownNatAdd 1`), and
`ρ : K ⟶ F.extend e` a chain map. If in degree `i` the first component of `ψ` is `a • ρ`, read in
`F.X j` through `extendXIso`, then the map that `ψ` induces in homology in degree `i`, followed by
`homologyIsoOfAcyclic`, is `a` times the map that `ρ` induces, followed by
`extendHomologyIso`. -/
@[reassoc]
theorem homologyMap_comp_homologyIsoOfAcyclic_hom_of_comp_fstX {K : HomologicalComplex C c}
    (ψ : K ⟶ homotopyCofiber φ) (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (e : c.Embedding c)
    (ρ : K ⟶ F.extend e) (a : ℤ) {i j : ι} (hij : c.Rel i j) (hj : e.f j = i)
    (hψ : ψ.f i ≫ fstX φ i j hij = a • (ρ.f i ≫ (F.extendXIso e hj).hom)) :
    homologyMap ψ i ≫ (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      a • (homologyMap ρ i ≫ (F.extendHomologyIso e hj).hom) := by
  rw [← cancel_epi (K.homologyπ i), homologyπ_homologyMap_comp_homologyIsoOfAcyclic_hom φ ψ hc hG
    hij _ rfl, Preadditive.comp_zsmul, homologyπ_naturality_assoc,
    homologyπ_extendHomologyIso_hom, ← Category.assoc, ← Preadditive.zsmul_comp]
  refine congrArg (· ≫ F.homologyπ j) ?_
  rw [← cancel_mono (F.iCycles j)]
  simp [hψ]

/-- The isomorphism `homologyIsoOfAcyclic` is natural in the arrow: for a morphism of arrows
`α` from `φ : F ⟶ G` to `φ' : F' ⟶ G'` with `G` and `G'` acyclic, the map induced in homology
by the map of cones `mapArrowHom φ φ' hc α`, followed by `homologyIsoOfAcyclic φ'`, is
`homologyIsoOfAcyclic φ` followed by the map induced by `α.left`. -/
@[reassoc]
theorem homologyMap_mapArrowHom_comp_homologyIsoOfAcyclic_hom {F' G' : HomologicalComplex C c}
    (φ' : F' ⟶ G') (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (hG' : G'.Acyclic)
    (α : Arrow.mk φ ⟶ Arrow.mk φ') (i j : ι) (hij : c.Rel i j) :
    homologyMap (mapArrowHom φ φ' hc α) i ≫ (homologyIsoOfAcyclic φ' hc hG' i j hij).hom =
      (homologyIsoOfAcyclic φ hc hG i j hij).hom ≫ homologyMap α.left j := by
  rw [← cancel_epi ((homotopyCofiber φ).homologyπ i), homologyπ_naturality_assoc,
    homologyπ_homologyIsoOfAcyclic_hom _ hc hG' hij _ rfl,
    homologyπ_homologyIsoOfAcyclic_hom_assoc _ hc hG hij _ rfl, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (F'.iCycles j)]
  simp

/-- If `G` is acyclic, the homology of the cone of `φ : F ⟶ G` vanishes in a degree which is the
source of no relation. -/
theorem isZero_homology_of_acyclic_of_not_rel (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i : ι)
    (hi : ¬ c.Rel i (c.next i)) : IsZero ((homotopyCofiber φ).homology i) :=
  have := quasiIso_coneShortComplex_g φ hc hG
  (isZero_homology_zero_of_not_rel F i hi).of_iso (isoOfQuasiIsoAt (coneShortComplex φ hc).g i)

/-- Let `S` be a short exact sequence of complexes with acyclic middle term, and `g : F ⟶ S.X₁`.
Since `(g ≫ S.f) ≫ S.g = 0`, the map `S.g` induces a map `desc (g ≫ S.f) S.g _` from the cone of
`g ≫ S.f` to `S.X₃`, which sends a cycle `(x, y)` to `S.g y`. Its composite in homology with
the connecting morphism of `S` is `-1` times the isomorphism `homologyIsoOfAcyclic` followed by
the map induced by `g`.

The sign comes from the differential of the cone: a cycle `(x, y)` in degree `i` satisfies
`d y = -(g ≫ S.f) x`, so `S.f` sends `-g x` to `d y`, and the connecting morphism takes the class
of `S.g y` to the class of `-g x`. -/
@[reassoc]
theorem homologyMap_desc_comp_δ {F : HomologicalComplex C c}
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (g : F ⟶ S.X₁)
    (hc : ∀ j, ∃ i, c.Rel i j) (hG : S.X₂.Acyclic) (i j : ι) (hij : c.Rel i j) :
    homologyMap (desc (g ≫ S.f) S.g (Homotopy.ofEq (by simp))) i ≫ hS.δ i j hij =
      -((homologyIsoOfAcyclic (g ≫ S.f) hc hG i j hij).hom ≫ homologyMap g j) := by
  let K := homotopyCofiber (g ≫ S.f)
  have hz : K.iCycles i ≫ K.d i j = 0 := K.iCycles_d i j
  have e : K.homologyπ i = K.liftCycles (K.iCycles i) j (c.next_eq' hij) hz ≫ K.homologyπ i := by
    rw [liftCycles_iCycles, Category.id_comp]
  -- the component of the boundary of a cycle in `S.X₂` vanishes
  have hx₁ : (-(K.iCycles i ≫ fstX (g ≫ S.f) i j hij ≫ g.f j)) ≫ S.f.f j =
      (K.iCycles i ≫ sndX (g ≫ S.f) i) ≫ S.X₂.d i j := by
    have := hz =≫ sndX (g ≫ S.f) j
    rw [Category.assoc, zero_comp, homotopyCofiber_d, d_sndX _ _ _ hij] at this
    simp only [Preadditive.comp_add, comp_f] at this
    simp only [Preadditive.neg_comp, Category.assoc]
    exact neg_eq_of_add_eq_zero_right this
  rw [← cancel_epi (K.homologyπ i), Preadditive.comp_neg, e]
  simp only [Category.assoc]
  rw [liftCycles_homologyπ_homologyIsoOfAcyclic_hom_assoc _ hc hG hij _ hz _ rfl,
    homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc,
    hS.δ_eq i j hij _ _ (K.iCycles i ≫ sndX (g ≫ S.f) i) (by simp) _ hx₁ _ rfl,
    ← Preadditive.neg_comp _ (S.X₁.homologyπ j)]
  congr 1
  rw [← cancel_mono (S.X₁.iCycles j)]
  simp

end HomologicalComplex.homotopyCofiber

end
