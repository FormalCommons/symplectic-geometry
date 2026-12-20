/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomotopyCofiber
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
`HomologicalComplex.homotopyCofiber.homologyZeroIso`.

On classes, the isomorphism sends the class of a cycle `z` of the cone to the class of its
first component `z ≫ fstX φ i j hij`, without a sign
(`HomologicalComplex.homotopyCofiber.liftCycles_homologyπ_homologyIsoOfAcyclic_hom`); this
component is a cycle of `F` (`HomologicalComplex.homotopyCofiber.comp_fstX_comp_d_eq_zero`).
It follows from Mathlib's description of the connecting morphism on cycles
(`CategoryTheory.ShortComplex.ShortExact.δ_eq`), applied to the lift of `z` through `inlX`.
Since Mathlib's map of cones `HomologicalComplex.homotopyCofiber.mapArrowHom` induced by a
morphism of arrows `α` keeps first components up to `α.left` (Tau Ceti's
`HomologicalComplex.homotopyCofiber.mapArrowHom_f_fstX`), the isomorphism is natural in the
arrow (`HomologicalComplex.homotopyCofiber.homologyMap_mapArrowHom_comp_homologyIsoOfAcyclic_hom`).

Finally, let `S` be a short exact sequence of complexes with acyclic middle term and
`g : F ⟶ S.X₁`. The map from the cone of `g ≫ S.f` to `S.X₃` induced by `S.g`, followed by the
connecting morphism of `S`, is `-1` times `homologyIsoOfAcyclic` followed by the map induced by
`g` (`HomologicalComplex.homotopyCofiber.homologyMap_desc_comp_δ`). The sign is that of the
first component in Mathlib's differential of the cone (`HomologicalComplex.homotopyCofiber.d`).

For maps out of the cone, `homotopyCofiber.desc` with the homotopy `Homotopy.ofEq` commutes with
composition on the right (`HomologicalComplex.homotopyCofiber.desc_ofEq_comp`) and with the map
of cones of a morphism of arrows `α`, which turns the map induced by `ψ` into the map induced by
`α.right ≫ ψ` (`HomologicalComplex.homotopyCofiber.mapArrowHom_desc_ofEq`). Both follow from
Tau Ceti's description of such maps by components,
`HomologicalComplex.homotopyCofiber.desc_ofEq_f` and
`HomologicalComplex.homotopyCofiber.mapArrowHom_f_sndX`. The same holds for `desc` with any
homotopy `H : φ ≫ ψ ∼ 0`, which is carried along by composition
(`HomologicalComplex.homotopyCofiber.desc_comp`,
`HomologicalComplex.homotopyCofiber.mapArrowHom_desc`); these follow from Mathlib's components
`HomologicalComplex.homotopyCofiber.desc_f` and `HomologicalComplex.homotopyCofiber.desc_f'`.
With `Homotopy.ofEq`, the map `desc` depends only on `ψ`
(`HomologicalComplex.homotopyCofiber.desc_ofEq_congr`), so that `ψ` can be rewritten inside it.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex.homotopyCofiber

section Desc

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

/-- The map out of the mapping cone of `φ` induced by `ψ` with `φ ≫ ψ = 0` depends only on `ψ`:
an equality `ψ = ψ'` gives the same map for `ψ'`. This lets `ψ` be rewritten inside `desc`. -/
theorem desc_ofEq_congr {K : HomologicalComplex C c} {ψ ψ' : G ⟶ K} (h : φ ≫ ψ = 0)
    (hψ : ψ = ψ') : desc φ ψ (Homotopy.ofEq h) = desc φ ψ' (Homotopy.ofEq (hψ ▸ h)) := by
  subst hψ
  rfl

end Desc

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
  refine (coneShortComplex_shortExact (𝟙 F) hc).δ_eq i j hij z hz
    (z ≫ fstX (0 : F ⟶ 0) i j hij ≫ inlX (𝟙 F) j i hij) ?_ _ ?_ k hk
  · simp [fstX_inlX_zero]
  · by_cases hj : c.Rel j (c.next j)
    · simp [inlX_d (𝟙 F) i j _ hij hj, reassoc_of% comp_fstX_comp_d_eq_zero (0 : F ⟶ 0) hij z hz]
    · simp [inlX_d' (𝟙 F) i j hij hj]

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
