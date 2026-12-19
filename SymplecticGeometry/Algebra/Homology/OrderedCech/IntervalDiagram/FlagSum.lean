/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.StaircaseSum

/-!
# Maps into the homotopy colimit from `ℤ`-valued functions on flags

Let `E` be an interval diagram of cochain complexes on a finite partially ordered set `S`, and `I`
an interval of `S`. A finitely supported function `f : Finset (LinearExtension S) →₀ ℤ` gives a
morphism `TauCeti.IntervalDiagram.hocolimFlagSum E I p n q h f` from the degree `q` term of
`E[I]` to the degree `n` term of the homotopy colimit, where `n + p = q`: the sum, over the flags
`s` with `p + 1` vertices whose interval lies in `I`, of `f s` times the restriction of `E[I]` to
`E[s₀, sₚ]` followed by the inclusion `TauCeti.IntervalDiagram.hocolimι` of the summand of `s`.
The other sets in the support of `f` contribute nothing.

This turns identities of such functions, such as the boundary formula
`TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum`, into identities of maps into
the homotopy colimit: the differential of the homotopy colimit after `hocolimFlagSum` is
`hocolimFlagSum` of the faces `TauCeti.IntervalDiagram.flagFaceSum f`, plus the signed internal
differential of `E[I]` (`TauCeti.IntervalDiagram.hocolimFlagSum_d`), by
`TauCeti.IntervalDiagram.hocolimι_d` and the naturality of the arrows of `E`.

## Main definitions

* `TauCeti.IntervalDiagram.hocolimFlagSum`: the additive map from `ℤ`-valued functions on flags to
  morphisms into the homotopy colimit.

## Main results

* `TauCeti.IntervalDiagram.hocolimFlagSum_single`,
  `TauCeti.IntervalDiagram.hocolimFlagSum_single_eq_zero`: its value on `Finsupp.single s k`;
  in particular `TauCeti.IntervalDiagram.hocolimι_eq_hocolimFlagSum_single`, the inclusion of a
  summand.
* `TauCeti.IntervalDiagram.hocolimFlagSum_congr`: `hocolimFlagSum` on equal intervals, with equal
  numbers of vertices and in equal degrees.
* `TauCeti.IntervalDiagram.map_f_hocolimFlagSum`: precomposition with the arrow `E[J] ⟶ E[I]` of
  `E`, for `I ≤ J`, turns `hocolimFlagSum E I` into `hocolimFlagSum E J` on functions such that
  each flag with `p + 1` vertices in their support has its interval in `I`.
* `TauCeti.IntervalDiagram.hocolimFlagSum_hocolimMap_f`: a map `α : E ⟶ E'` of interval diagrams
  commutes with `hocolimFlagSum`, through its component at `I` and the induced map
  `TauCeti.IntervalDiagram.hocolimMap α` of homotopy colimits.
* `TauCeti.IntervalDiagram.hocolimFlagSum_d`,
  `TauCeti.IntervalDiagram.hocolimFlagSum_d_of_card_eq_one`: the differential of the homotopy
  colimit after `hocolimFlagSum`, on functions supported on flags with `p + 2` vertices, and with
  one vertex, whose interval lies in `I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w} [PartialOrder S] [Finite S] {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{w} D]

-- The order on `S` need not be decidable, so neither is being a flag.
open Classical in
/-- For an interval diagram `E` of cochain complexes, an interval `I` and `n + p = q`, the additive
map that sends `Finsupp.single s k`, for a flag `s` with `p + 1` vertices whose interval lies in
`I`, to `k` times the restriction `E[I]^q ⟶ E[s₀, sₚ]^q` followed by the inclusion `hocolimι` of
the summand of `s` in the degree `n` term of the homotopy colimit, and every other
`Finsupp.single s k` to `0`. -/
def hocolimFlagSum (E : IntervalDiagram S (CochainComplex D ℤ)) (I : NonemptyInterval S) (p : ℕ)
    (n q : ℤ) (h : n + p = q) :
    (Finset (LinearExtension S) →₀ ℤ) →+ ((E.obj (op I)).X q ⟶ (hocolim E).X n) :=
  Finsupp.liftAddHom fun s ↦
    if hs : IsFlag s then
      if hsI : #s = p + 1 ∧ flagInterval hs ≤ I then
        zmultiplesHom _ ((E.map (homOfLE hsI.2).op).f q ≫ E.hocolimι hs hsI.1 n q h)
      else 0
    else 0

variable (E : IntervalDiagram S (CochainComplex D ℤ)) (I : NonemptyInterval S)

/-- The value of `hocolimFlagSum` on `Finsupp.single s k` for a flag `s` with `p + 1` vertices
whose interval lies in `I`. -/
lemma hocolimFlagSum_single {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (hsI : flagInterval hs ≤ I) (n q : ℤ) (h : n + p = q) (k : ℤ) :
    hocolimFlagSum E I p n q h (Finsupp.single s k) =
      k • ((E.map (homOfLE hsI).op).f q ≫ E.hocolimι hs hp n q h) := by
  simp [hocolimFlagSum, hs, hp, hsI]

/-- The inclusion of the summand of a flag `s` with `p + 1` vertices is the value of
`hocolimFlagSum` on `Finsupp.single s 1`, on the interval of `s`. -/
lemma hocolimι_eq_hocolimFlagSum_single {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ}
    (hp : #s = p + 1) (n q : ℤ) (h : n + p = q) :
    E.hocolimι hs hp n q h = hocolimFlagSum E (flagInterval hs) p n q h (Finsupp.single s 1) := by
  rw [hocolimFlagSum_single E _ hs hp le_rfl, one_smul]
  simp

/-- `hocolimFlagSum` vanishes on `Finsupp.single s k` unless `s` is a flag with `p + 1` vertices
whose interval lies in `I`. -/
lemma hocolimFlagSum_single_eq_zero {s : Finset (LinearExtension S)} {p : ℕ}
    (hs : ∀ hs : IsFlag s, #s = p + 1 → ¬ flagInterval hs ≤ I) (n q : ℤ) (h : n + p = q) (k : ℤ) :
    hocolimFlagSum E I p n q h (Finsupp.single s k) = 0 := by
  simp only [hocolimFlagSum, Finsupp.liftAddHom_apply_single]
  split_ifs with h₁ h₂
  · exact absurd h₂.2 (hs h₁ h₂.1)
  all_goals exact AddMonoidHom.zero_apply k

/-- Precomposition with the arrow `E[J] ⟶ E[I]` of `E`, for intervals `I ≤ J`, turns
`hocolimFlagSum E I` into `hocolimFlagSum E J`, on a function such that each flag with `p + 1`
vertices in its support has its interval in `I`. -/
@[reassoc]
lemma map_f_hocolimFlagSum {I J : NonemptyInterval S} (hIJ : I ≤ J) {p : ℕ} (n q : ℤ)
    (h : n + p = q) (f : Finset (LinearExtension S) →₀ ℤ)
    (hf : ∀ s ∈ f.support, ∀ hs : IsFlag s, #s = p + 1 → flagInterval hs ≤ I) :
    (E.map (homOfLE hIJ).op).f q ≫ hocolimFlagSum E I p n q h f = hocolimFlagSum E J p n q h f := by
  rw [← f.sum_single, Finsupp.sum, map_sum, map_sum, Preadditive.comp_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  by_cases hflag : IsFlag s ∧ #s = p + 1
  · obtain ⟨hs', hp⟩ := hflag
    rw [hocolimFlagSum_single E I hs' hp (hf s hs hs' hp),
      hocolimFlagSum_single E J hs' hp ((hf s hs hs' hp).trans hIJ), Preadditive.comp_zsmul,
      ← HomologicalComplex.comp_f_assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · rw [hocolimFlagSum_single_eq_zero E I (fun hs' hp _ ↦ hflag ⟨hs', hp⟩),
      hocolimFlagSum_single_eq_zero E J (fun hs' hp _ ↦ hflag ⟨hs', hp⟩), comp_zero]

/-- A map of interval diagrams `α : E ⟶ E'` commutes with `hocolimFlagSum`: `hocolimFlagSum E I`
followed by the map of homotopy colimits induced by `α` is the component of `α` at `I` followed by
`hocolimFlagSum E' I`. -/
@[reassoc]
lemma hocolimFlagSum_hocolimMap_f {E' : IntervalDiagram S (CochainComplex D ℤ)} (α : E ⟶ E')
    {p : ℕ} (n q : ℤ) (h : n + p = q) (f : Finset (LinearExtension S) →₀ ℤ) :
    hocolimFlagSum E I p n q h f ≫ (hocolimMap α).f n =
      (α.app (op I)).f q ≫ hocolimFlagSum E' I p n q h f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, Preadditive.add_comp, hf, hg, Preadditive.comp_add]
  | single s k =>
    by_cases hflag : ∃ hs : IsFlag s, #s = p + 1 ∧ flagInterval hs ≤ I
    · obtain ⟨hs, hp, hsI⟩ := hflag
      rw [hocolimFlagSum_single E I hs hp hsI, hocolimFlagSum_single E' I hs hp hsI,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, hocolimι_hocolimMap,
        ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f_assoc, α.naturality]
    · rw [hocolimFlagSum_single_eq_zero E I (fun hs hp hsI ↦ hflag ⟨hs, hp, hsI⟩),
        hocolimFlagSum_single_eq_zero E' I (fun hs hp hsI ↦ hflag ⟨hs, hp, hsI⟩), zero_comp,
        comp_zero]

/-- `hocolimFlagSum` on equal intervals, with equal numbers of vertices and in equal degrees, agree
up to the identification of the values of the diagram. -/
lemma hocolimFlagSum_congr {J J' : NonemptyInterval S} (hJ : J = J') {p p' : ℕ} (hp : p = p')
    (n : ℤ) {q q' : ℤ} (hq : q = q') (h : n + p = q) (h' : n + p' = q')
    (f : Finset (LinearExtension S) →₀ ℤ) :
    hocolimFlagSum E J p n q h f =
      (eqToHom (congrArg (fun K ↦ E.obj (op K)) hJ)).f q ≫ ((E.obj (op J')).XIsoOfEq hq).hom ≫
        hocolimFlagSum E J' p' n q' h' f := by
  subst hJ hp hq
  simp

/-- The differential of the homotopy colimit after `hocolimFlagSum`, on a function `f` supported
on flags with `p + 2` vertices whose interval lies in `I`: it is `hocolimFlagSum` of the faces
`flagFaceSum f`, plus `(-1) ^ (p + 1)` times the differential of `E[I]` followed by
`hocolimFlagSum` of `f`. -/
@[reassoc]
theorem hocolimFlagSum_d {p : ℕ} (n q : ℤ) (h : n + (p + 1 : ℕ) = q)
    (f : Finset (LinearExtension S) →₀ ℤ)
    (hf : ∀ s ∈ f.support, ∃ hs : IsFlag s, #s = p + 1 + 1 ∧ flagInterval hs ≤ I) :
    hocolimFlagSum E I (p + 1) n q h f ≫ (hocolim E).d n (n + 1) =
      hocolimFlagSum E I p (n + 1) q (by omega) (flagFaceSum f) +
        ((-1 : ℤ) ^ (p + 1)) • ((E.obj (op I)).d q (q + 1) ≫
          hocolimFlagSum E I (p + 1) (n + 1) (q + 1) (by omega) f) := by
  rw [← f.sum_single, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs', hp, hsI⟩ := hf s hs
  rw [hocolimFlagSum_single E I hs' hp hsI, hocolimFlagSum_single E I hs' hp hsI,
    flagFaceSum_single_of_two_le (by omega), map_zsmul, map_sum, Preadditive.zsmul_comp,
    Category.assoc, hocolimι_d, Preadditive.comp_zsmul ((E.obj (op I)).d q (q + 1)),
    smul_comm ((-1 : ℤ) ^ (p + 1)) (f s), ← smul_add]
  congr 1
  rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc,
    HomologicalComplex.Hom.comm, Category.assoc]
  congr 1
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : flagInterval (hs'.erase (by omega) i.val) ≤ I :=
    (flagInterval_mono hs' (hs'.erase (by omega) i.val) (erase_subset _ _)).trans hsI
  rw [map_zsmul, hocolimFlagSum_single E I (hs'.erase (by omega) i.val)
      (card_erase_of_mem_of_card_eq_add_one i.property hp) hi, one_smul,
    Preadditive.comp_zsmul, ← HomologicalComplex.comp_f_assoc,
    ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- The differential of the homotopy colimit after `hocolimFlagSum`, on a function `f` supported
on one-vertex flags whose interval lies in `I`: it is the differential of `E[I]` followed by
`hocolimFlagSum` of `f`. The faces `flagFaceSum f` vanish there
(`flagFaceSum_single_of_card_le_one`). -/
@[reassoc]
theorem hocolimFlagSum_d_of_card_eq_one (n q : ℤ) (h : n + (0 : ℕ) = q)
    (f : Finset (LinearExtension S) →₀ ℤ)
    (hf : ∀ s ∈ f.support, ∃ hs : IsFlag s, #s = 0 + 1 ∧ flagInterval hs ≤ I) :
    hocolimFlagSum E I 0 n q h f ≫ (hocolim E).d n (n + 1) =
      (E.obj (op I)).d q (q + 1) ≫ hocolimFlagSum E I 0 (n + 1) (q + 1) (by omega) f := by
  rw [← f.sum_single, Finsupp.sum, map_sum, map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs', hp, hsI⟩ := hf s hs
  rw [hocolimFlagSum_single E I hs' hp hsI, hocolimFlagSum_single E I hs' hp hsI,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, hocolimι_d_of_card_eq_one,
    ← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc]

end IntervalDiagram

end TauCeti

end
