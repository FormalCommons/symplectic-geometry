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
(`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`). For chain complexes indexed by `ℕ`,
this is the homology of `F` in degree `n` placed in degree `n + 1`; in degree `0` the homology
of the cone vanishes, by Tau Ceti's `HomologicalComplex.homotopyCofiber.isZero_homology_of_epi`.

The isomorphism is Tau Ceti's connecting map `HomologicalComplex.homotopyCofiber.homologyδ` of
the homology sequence of the cone, which is an isomorphism when the homology of `G` vanishes in
the two degrees that it joins
(`HomologicalComplex.homotopyCofiber.isIso_homologyδ_of_isZero`), by the exactness of that
sequence on both sides of it (Tau Ceti's
`HomologicalComplex.homotopyCofiber.exact_homologyMap_inr_homologyδ` and
`HomologicalComplex.homotopyCofiber.exact_homologyδ_homologyMap`). Two other lemmas are stated
before it: the projection `homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` of Tau Ceti's short exact
sequence `HomologicalComplex.homotopyCofiber.coneShortComplex_shortExact` is a quasi-isomorphism
when `G` is acyclic (`HomologicalComplex.homotopyCofiber.quasiIso_coneShortComplex_g`, by
`CategoryTheory.ShortComplex.ShortExact.quasiIso_g_iff`), and the first component of a cycle of
the cone, for any source, is a cycle of `F`
(`HomologicalComplex.homotopyCofiber.comp_fstX_comp_d_eq_zero`).

On classes, the isomorphism sends the class of a cycle `z` of the cone to the class of its
first component `z ≫ fstX φ i j hij`, without a sign
(`HomologicalComplex.homotopyCofiber.liftCycles_homologyπ_homologyIsoOfAcyclic_hom`), by Tau
Ceti's `HomologicalComplex.homotopyCofiber.homologyπ_homologyδ`.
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

variable {F G : HomologicalComplex C c} (φ : F ⟶ G)

/-- If `G` is acyclic, the projection `homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)`, which
forgets the summand `G`, is a quasi-isomorphism. -/
theorem quasiIso_coneShortComplex_g (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) :
    QuasiIso (coneShortComplex φ hc).g :=
  (coneShortComplex_shortExact φ hc).quasiIso_g_iff.2 hG

/-- If the homology of `G` vanishes in degrees `i` and `j`, Tau Ceti's connecting map
`homologyδ φ hc i j hij` of the homology sequence of the cone of `φ : F ⟶ G`, from its homology in
degree `i` to that of `F` in degree `j`, is an isomorphism. -/
theorem isIso_homologyδ_of_isZero (hc : ∀ j, ∃ i, c.Rel i j) {i j : ι} (hij : c.Rel i j)
    (hi : IsZero (G.homology i)) (hj : IsZero (G.homology j)) :
    IsIso (homologyδ φ hc i j hij) := by
  have := (exact_homologyMap_inr_homologyδ φ hc i j hij).mono_g (hi.eq_of_src _ _)
  have := (exact_homologyδ_homologyMap φ hc i j hij).epi_f (hj.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **The homology of a homotopy cofiber with acyclic target.** If `G` is acyclic, the homology
of the cone of `φ : F ⟶ G` in degree `i` is isomorphic to that of `F` in degree `j`, for
`c.Rel i j`, by Tau Ceti's connecting map `homologyδ`. -/
def homologyIsoOfAcyclic (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i j : ι)
    (hij : c.Rel i j) :
    (homotopyCofiber φ).homology i ≅ F.homology j :=
  have := isIso_homologyδ_of_isZero φ hc hij (hG i).isZero_homology (hG j).isZero_homology
  asIso (homologyδ φ hc i j hij)

theorem homologyIsoOfAcyclic_hom (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic) (i j : ι)
    (hij : c.Rel i j) :
    (homologyIsoOfAcyclic φ hc hG i j hij).hom = homologyδ φ hc i j hij :=
  (rfl)

/-- If `G` is acyclic, the isomorphism `homologyIsoOfAcyclic` sends the class of a cycle of the
cone of `φ : F ⟶ G` in degree `i` to the class of its first component in `F.homology j`. This
is Tau Ceti's `homologyπ_homologyδ`, with any `k` such that `c.next j = k` in place of
`c.next j`. -/
@[reassoc]
theorem homologyπ_homologyIsoOfAcyclic_hom (hc : ∀ j, ∃ i, c.Rel i j) (hG : G.Acyclic)
    {i j : ι} (hij : c.Rel i j) (k : ι) (hk : c.next j = k) :
    (homotopyCofiber φ).homologyπ i ≫ (homologyIsoOfAcyclic φ hc hG i j hij).hom =
      F.liftCycles ((homotopyCofiber φ).iCycles i ≫ fstX φ i j hij) k hk
          (comp_fstX_comp_d_eq_zero φ hij _ ((homotopyCofiber φ).iCycles_d i j) k) ≫
        F.homologyπ j := by
  subst hk
  rw [homologyIsoOfAcyclic_hom, homologyπ_homologyδ]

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
  rw [homologyπ_homologyIsoOfAcyclic_hom φ hc hG hij k hk, comp_liftCycles_assoc]
  congr 2
  simp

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
