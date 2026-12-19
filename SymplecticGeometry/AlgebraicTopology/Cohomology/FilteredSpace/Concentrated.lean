/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# Cohomology of a filtration whose steps have cohomology in one degree

Let `X : ℤ → Set Y` be an increasing family of subsets of a space `Y`. Its cochain complex
(`TauCeti.filteredSpaceCochainComplex`) has in degree `n` the relative singular cohomology
`Hⁿ(X n, X (n - 1))`, and its differential `Hⁿ(X n, X (n - 1)) ⟶ Hⁿ⁺¹(X (n + 1), X n)` is the
connecting map of the triple `(X (n + 1), X n, X (n - 1))`. It is the row `q = 0` of the first page
of the cohomology spectral sequence of the filtration,
`TauCeti.filteredSpaceCohomologySpectralSequence`.

If `X (-1) = ∅`, some `X b` is all of `Y`, and each step `(X j, X (j - 1))` has relative cohomology
only in degree `j`, as the skeleta of a CW complex do, then that first page is concentrated on the
row `q = 0`, the spectral sequence degenerates from the second page on, and the cohomology of the
complex is the singular cohomology of `Y`
(`TauCeti.filteredSpaceCochainComplexHomologyIso`). This is the argument by which cellular
cohomology computes singular cohomology, for any such filtration.

## Main definitions

* `TauCeti.filteredSpaceCochainComplex`: the cochain complex of the relative cohomology of the
  steps of a filtration, with the connecting maps of triples as differentials.
* `TauCeti.filteredSpaceCohomologySpectralSequenceSecondPageXIsoSingularCohomology`: the object
  `E₂^{n,0}` of the second page is `Hⁿ(Y)`, when the steps have cohomology in one degree.
* `TauCeti.filteredSpaceCochainComplexHomologyIso`: its cohomology is that of `Y`, when the steps
  have cohomology in one degree.

The identification of the second page with the cohomology of `Y` adapts Tau Ceti's
`TauCeti.TopCat.serreCohomologySpectralSequenceIdSecondPageXIsoSingularCohomology`, with its steps
`TauCeti.TopCat.isZero_serreCohomologySpectralSequence_id_page_two_X_of_rel` and
`TauCeti.TopCat.cokernelSerreCohomologySpectralObjectIdAbutmentFiltrationMapIso`, from the skeletal
filtration of a CW complex to any filtration whose steps have cohomology in one degree.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1, Theorem 3.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C) {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X)

/-! ### The cochain complex of a filtration -/

/-- The pair `(X (n + 1), X n)` reached by the connecting map from degree `n` is the step of the
filtration in degree `n + 1`. -/
lemma filteredSpace_ofInclusion_succ (n : ℕ) :
    TopPair.ofInclusion (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ))) =
      TopPair.ofInclusion (hX (by lia : ((n + 1 : ℕ) : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ))) :=
  TopPair.ofInclusion_congr _ _ (congrArg X (by lia)) rfl

/-- The connecting map `Hⁿ(X n, X (n - 1)) ⟶ Hⁿ⁺¹(X (n + 1), X n)` of the triple
`(X (n + 1), X n, X (n - 1))`, the differential of `TauCeti.filteredSpaceCochainComplex`. -/
def filteredSpaceCochainComplexD (n : ℕ) :
    (TopPair.ofInclusion (hX (by lia : (n : ℤ) - 1 ≤ n))).singularCohomology R k M n ⟶
      (TopPair.ofInclusion (hX (by lia : ((n + 1 : ℕ) : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ)))
        ).singularCohomology R k M (n + 1) :=
  (TopTriple.ofInclusions (hX (by lia : (n : ℤ) - 1 ≤ n))
      (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularCohomologyδ R k M n (n + 1) ≫
    eqToHom (congrArg (fun P : TopPair ↦ P.singularCohomology R k M (n + 1))
      (filteredSpace_ofInclusion_succ hX n))

/-- The differential of `TauCeti.filteredSpaceCochainComplex` is the connecting map of the triple,
followed by the identification of the pair `(X (n + 1), X n)` with the step in degree `n + 1`. -/
lemma filteredSpaceCochainComplexD_def (n : ℕ) :
    filteredSpaceCochainComplexD R k M hX n =
      (TopTriple.ofInclusions (hX (by lia : (n : ℤ) - 1 ≤ n))
          (hX (by lia : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)))).singularCohomologyδ R k M n (n + 1) ≫
        eqToHom (congrArg (fun P : TopPair ↦ P.singularCohomology R k M (n + 1))
          (filteredSpace_ofInclusion_succ hX n)) :=
  (rfl)

/-- The identification of the object at `(p, q)` of the first page with `Hⁿ(X p, X a)` does not
depend on the way the index `a = p - 1` is written. -/
private lemma eqToHom_comp_filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv
    (p q a a' b : ℤ) (ha : a = p - 1) (ha' : a' = p - 1) (hb : b = p) (n : ℕ) (hn : p + q = n)
    (h : (TopPair.ofInclusion (hX (by lia : a ≤ b))).singularCohomology R k M n =
      (TopPair.ofInclusion (hX (by lia : a' ≤ b))).singularCohomology R k M n) :
    eqToHom h ≫
        (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p q a' b ha' hb n hn).inv =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p q a b ha hb n hn).inv := by
  subst ha ha'
  simp

/-- The first differential `d₁ : E₁^{p,q} ⟶ E₁^{p',q}` for `p' = p + 1`, as the connecting map of
the triple `(X p', X p, X (p - 1))`. -/
private lemma filteredSpaceCohomologySpectralSequence_first_page_d_eq_of_eq (p p' q : ℤ)
    (hp : p + 1 = p') (n : ℕ) (hn : p + q = n) :
    ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).d (p, q) (p', q) =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p q (p - 1) p rfl rfl n
          hn).hom ≫
        (TopTriple.ofInclusions (hX (by lia : p - 1 ≤ p))
          (hX (by lia : p ≤ p'))).singularCohomologyδ R k M n (n + 1) ≫
        (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p' q p p'
          (by lia) rfl (n + 1) (by push_cast; lia)).inv := by
  subst hp
  exact filteredSpaceCohomologySpectralSequence_first_page_d_eq R k M hX p q n hn

/-- The object `Hⁿ(X n, X (n - 1))` is the object at `(n, 0)` of the first page of the cohomology
spectral sequence of the filtration. -/
abbrev filteredSpaceCochainComplexXIso (n : ℕ) :=
  filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX n 0 (n - 1) n rfl rfl n
    (add_zero _)

/-- Under the identifications with the first page, the differential of
`TauCeti.filteredSpaceCochainComplex` is the first differential of the spectral sequence. -/
lemma filteredSpaceCochainComplexD_comp_inv (n : ℕ) :
    filteredSpaceCochainComplexD R k M hX n ≫
        (filteredSpaceCochainComplexXIso R k M hX (n + 1)).inv =
      (filteredSpaceCochainComplexXIso R k M hX n).inv ≫
        ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).d (n, 0) ((n + 1 : ℕ), 0) := by
  rw [filteredSpaceCohomologySpectralSequence_first_page_d_eq_of_eq R k M hX n ((n + 1 : ℕ) : ℤ)
    0 (by lia) n (add_zero _), Iso.inv_hom_id_assoc, filteredSpaceCochainComplexD_def,
    Category.assoc]
  exact congrArg (_ ≫ ·) (eqToHom_comp_filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv
    R k M hX _ 0 n _ _ (by lia) (by lia) rfl (n + 1) (by lia) _)

/-- **The cochain complex of a filtered space.** For an increasing family `X : ℤ → Set Y` of
subsets of `Y`, the cochain complex whose object in degree `n` is `Hⁿ(X n, X (n - 1))` and whose
differential is the connecting map `Hⁿ(X n, X (n - 1)) ⟶ Hⁿ⁺¹(X (n + 1), X n)` of the triple
`(X (n + 1), X n, X (n - 1))`. It is the row `q = 0` of the first page of
`TauCeti.filteredSpaceCohomologySpectralSequence`. -/
@[expose] def filteredSpaceCochainComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  CochainComplex.of
    (fun n ↦ (TopPair.ofInclusion (hX (by lia : (n : ℤ) - 1 ≤ n))).singularCohomology R k M n)
    (filteredSpaceCochainComplexD R k M hX) fun n ↦ by
      rw [← cancel_mono (filteredSpaceCochainComplexXIso R k M hX (n + 1 + 1)).inv,
        Category.assoc, filteredSpaceCochainComplexD_comp_inv,
        reassoc_of% filteredSpaceCochainComplexD_comp_inv]
      simp

/-- The object of `TauCeti.filteredSpaceCochainComplex` in degree `n` is `Hⁿ(X n, X (n - 1))`. -/
lemma filteredSpaceCochainComplex_X (n : ℕ) :
    (filteredSpaceCochainComplex R k M hX).X n =
      (TopPair.ofInclusion (hX (by lia : (n : ℤ) - 1 ≤ n))).singularCohomology R k M n :=
  (rfl)

/-- The differential of `TauCeti.filteredSpaceCochainComplex` from degree `n` is the connecting
map of the triple `(X (n + 1), X n, X (n - 1))`. -/
@[simp]
lemma filteredSpaceCochainComplex_d (n : ℕ) :
    (filteredSpaceCochainComplex R k M hX).d n (n + 1) = filteredSpaceCochainComplexD R k M hX n :=
  by simp [filteredSpaceCochainComplex]

/-! ### Comparison with the first page -/

section Comparison

/-- The morphism from the short complex of `TauCeti.filteredSpaceCochainComplex` at `n` to that of
the row `q = 0` of the first page at `(n, 0)`, given a choice `i` of the previous degree and a map
`τ` in that degree. -/
private def filteredSpaceCochainComplexScMap (n i : ℕ)
    (τ : (filteredSpaceCochainComplex R k M hX).X i ⟶
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X ((n : ℤ) - 1, 0))
    (hτ : (filteredSpaceCochainComplex R k M hX).d i n ≫
        (filteredSpaceCochainComplexXIso R k M hX n).inv =
      τ ≫ ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).d ((n : ℤ) - 1, 0)
        (n, 0)) :
    (filteredSpaceCochainComplex R k M hX).sc' i n (n + 1) ⟶
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).sc' ((n : ℤ) - 1, 0) (n, 0)
        ((n + 1 : ℕ), 0) where
  τ₁ := τ
  τ₂ := (filteredSpaceCochainComplexXIso R k M hX n).inv
  τ₃ := (filteredSpaceCochainComplexXIso R k M hX (n + 1)).inv
  comm₁₂ := hτ.symm
  comm₂₃ := by
    -- The differential of `sc'` is `d n (n + 1)` only up to unfolding `sc'`; a rewrite with
    -- `HomologicalComplex.shortComplexFunctor'_obj_g` fails on a dependent-type mismatch.
    change _ = (filteredSpaceCochainComplex R k M hX).d n (n + 1) ≫ _
    rw [filteredSpaceCochainComplex_d]
    exact (filteredSpaceCochainComplexD_comp_inv R k M hX n).symm

/-- The cohomology of `TauCeti.filteredSpaceCochainComplex` in degree `n` is the cohomology of the
row `q = 0` of the first page at `(n, 0)`, given a choice `i` of the previous degree and an
epimorphism `τ` in that degree compatible with the differentials. -/
private def filteredSpaceCochainComplexHomologyIsoOfEpi (n i : ℕ)
    (hi : (ComplexShape.up ℕ).prev n = i)
    (τ : (filteredSpaceCochainComplex R k M hX).X i ⟶
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X ((n : ℤ) - 1, 0)) (hτe : Epi τ)
    (hτ : (filteredSpaceCochainComplex R k M hX).d i n ≫
        (filteredSpaceCochainComplexXIso R k M hX n).inv =
      τ ≫ ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).d ((n : ℤ) - 1, 0)
        (n, 0)) :
    (filteredSpaceCochainComplex R k M hX).homology n ≅
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).homology ((n : ℤ), 0) :=
  have := ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
    (filteredSpaceCochainComplexScMap R k M hX n i τ hτ) hτe
    (inferInstanceAs (IsIso (filteredSpaceCochainComplexXIso R k M hX n).inv))
    (inferInstanceAs (Mono (filteredSpaceCochainComplexXIso R k M hX (n + 1)).inv))
  (filteredSpaceCochainComplex R k M hX).homologyIsoSc' i n (n + 1) hi
      (ComplexShape.next_eq' _ rfl) ≪≫
    asIso (ShortComplex.homologyMap (filteredSpaceCochainComplexScMap R k M hX n i τ hτ)) ≪≫
    (((filteredSpaceCohomologySpectralSequence R k M hX).page 1).homologyIsoSc' _ _ _
      (ComplexShape.prev_eq' _ (by simp [ComplexShape.up'])) (ComplexShape.next_eq' _
        (by simp [ComplexShape.up']))).symm

/-- **The cochain complex of a filtered space is the row `q = 0` of the first page.** The
cohomology of `TauCeti.filteredSpaceCochainComplex` in degree `n` is the cohomology of the first
page of `TauCeti.filteredSpaceCohomologySpectralSequence` at `(n, 0)`. -/
def filteredSpaceCochainComplexHomologyIsoPageOne : (n : ℕ) →
    (filteredSpaceCochainComplex R k M hX).homology n ≅
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).homology ((n : ℤ), 0)
  | 0 =>
    filteredSpaceCochainComplexHomologyIsoOfEpi R k M hX 0 0 (by simp) 0
      ((isZero_filteredSpaceCohomologySpectralSequence_page_one_X R k M hX ((0 : ℕ) - 1) 0
        (by simp)).epi _) (by
      rw [(filteredSpaceCochainComplex R k M hX).shape 0 0 (by simp)]
      exact zero_comp.trans zero_comp.symm)
  | m + 1 =>
    let e : ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X ((m : ℤ), 0) ≅
        ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X (((m + 1 : ℕ) : ℤ) - 1, 0) :=
      ((filteredSpaceCohomologySpectralSequence R k M hX).page 1).XIsoOfEq (by push_cast; simp)
    filteredSpaceCochainComplexHomologyIsoOfEpi R k M hX (m + 1) m (by simp)
      ((filteredSpaceCochainComplexXIso R k M hX m).symm ≪≫ e).hom
      (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) (by
      rw [filteredSpaceCochainComplex_d, Iso.trans_hom, Iso.symm_hom]
      exact (filteredSpaceCochainComplexD_comp_inv R k M hX m).trans ((congrArg (_ ≫ ·)
        (HomologicalComplex.XIsoOfEq_hom_comp_d _ _ _).symm).trans (Category.assoc _ _ _).symm))

end Comparison

/-! ### Steps with cohomology in one degree -/

section Concentrated

variable {R k M}
variable (hvan : ∀ (j : ℤ) (n : ℕ), (n : ℤ) ≠ j →
  IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology R k M n))
include hvan

/-- **The first page is concentrated on the row `q = 0`** when each step `(X j, X (j - 1))` of the
filtration has relative cohomology only in degree `j`. -/
lemma isZero_filteredSpaceCohomologySpectralSequence_page_one_X_of_snd_ne_zero (pq : ℤ × ℤ)
    (hq : pq.2 ≠ 0) :
    IsZero (((filteredSpaceCohomologySpectralSequence R k M hX).page 1).X pq) := by
  obtain ⟨p, q⟩ := pq
  rcases lt_or_ge (p + q) 0 with h | h
  · exact isZero_filteredSpaceCohomologySpectralSequence_page_one_X R k M hX p q h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p + q = n := ⟨(p + q).toNat, by lia⟩
  exact (hvan p n (by dsimp at hq; lia)).of_iso
    (filteredSpaceCohomologySpectralSequenceFirstPageXIso R k M hX p q (p - 1) p rfl rfl n hn)

/-- From the second page on, the differentials at a position on the row `q = 0` leave that row,
so their other ends vanish already on the second page. -/
lemma isZero_filteredSpaceCohomologySpectralSequence_page_two_X_of_rel {pq : ℤ × ℤ}
    (hq : pq.2 = 0) (r : ℤ) (hr : 2 ≤ r) (pq' : ℤ × ℤ)
    (hpq' : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq' pq) :
    IsZero (((filteredSpaceCohomologySpectralSequence R k M hX).page 2).X pq') :=
  (filteredSpaceCohomologySpectralSequence R k M hX).isZero_page_X_of_le (r := 1) le_rfl
    (isZero_filteredSpaceCohomologySpectralSequence_page_one_X_of_snd_ne_zero hX hvan pq' (by
      rcases ComplexShape.snd_eq_of_up'_rel hpq' with h | h <;> lia)) 2 (by norm_num)

variable (h₀ : X (-1) = ∅) {b : ℤ} (hb : X b = Set.univ)
include h₀ hb

/-- The filtration of `Hⁿ(Y)` induced by `X` starts at `n`: every piece `F^j Hⁿ(Y)` with `j ≤ n`,
which sits at the index `a = -j`, is all of `Hⁿ(Y)`. Its graded pieces between `j` and `0` are
objects of a late page off the row `q = 0`, which vanish. -/
private lemma isIso_filteredSpaceCohomologySpectralObject_abutmentFiltrationι (n : ℕ) {a : ℤ}
    (ha : -(n : ℤ) ≤ a) :
    IsIso ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationι a n) := by
  -- The pieces `F^j` with `j ≤ 0` are everything: the cochains vanishing on the empty set.
  have htop (c : ℤ) (hc : 0 ≤ c) :
      IsIso ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationι c n) :=
    CochainComplex.isIso_filtrationAbutmentFiltrationι _ _ (b := c) (by
      exact singularCochainFiltration_eq_top _ _ _
        (Set.subset_empty_iff.1 (h₀ ▸ hX (by lia : -c - 1 ≤ -1)))) _
  rcases le_or_gt 0 a with h | h
  · exact htop a h
  refine (filteredSpaceCohomologySpectralObject R k M hX).isIso_abutmentFiltrationι_of_isZero_EInfty
    h.le (htop 0 le_rfl) fun j hj₁ hj₂ ↦ ?_
  -- The graded piece `F^i / F^{i+1}` with `j = -i - 1` is the object at `(i, n - i)` of a late
  -- page, on the row `q = n - i > 0`, where already the first page vanishes.
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -(i : ℤ) - 1 := ⟨(-j - 1).toNat, by lia⟩
  have e := filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite R k M hX h₀ hb
    (n + max b 0 + 2) (by lia) i (n - i) (by lia) (by lia)
  rw [show (i : ℤ) + ((n : ℤ) - i) = n by ring] at e
  exact ((filteredSpaceCohomologySpectralSequence R k M hX).isZero_page_X_of_le le_rfl
    (isZero_filteredSpaceCohomologySpectralSequence_page_one_X_of_snd_ne_zero hX hvan _
      (by dsimp; lia)) _ (by lia)).of_iso e.symm |>.of_iso
    ((filteredSpaceCohomologySpectralObject R k M hX).EInftyIsoCokernel _ _)

/-- The graded piece `F^n Hⁿ / F^{n+1} Hⁿ` of the filtration of `Hⁿ(Y)` induced by `X` is all of
`Hⁿ(Y)`. The piece `F^n` sits at the index `-n` and `F^{n+1}` at `a = -n - 1`. -/
def cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso (n : ℕ)
    (a n' : ℤ) (ha : a = -n - 1) (hn : n' = n) :
    cokernel ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationMap a n') ≅
      Y.singularCohomology R k M n := by
  subst ha hn
  -- The piece `F^{n+1} Hⁿ` vanishes, since the filtration vanishes above the degree.
  have hz : IsZero ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltration
      (-(n : ℤ) - 1) n) := by
    simpa only [neg_add'] using isZero_filteredSpaceCohomologySpectralObject_abutmentFiltration hX
      (fun K _ ↦ ⟨b, hb ▸ Set.subset_univ K⟩) (fun j m h ↦ hvan j m h.ne) (p := (n : ℤ) + 1)
      (n := n) (by lia)
  have := cokernel.π_of_zero (hz.eq_of_src
    ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationMap (-(n : ℤ) - 1) n) 0)
  have := isIso_filteredSpaceCohomologySpectralObject_abutmentFiltrationι hX hvan h₀ hb n
    (a := -(n : ℤ) - 1 + 1) (by lia)
  exact (asIso (cokernel.π _)).symm ≪≫
    asIso ((filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationι _ _) ≪≫
    filteredSpaceCohomologyAbutmentIso R k M hX n

/-- The identification of the graded piece `F^n Hⁿ / F^{n+1} Hⁿ` with `Hⁿ(Y)` is induced by the
inclusion of `F^n Hⁿ` into the abutment, followed by the identification of the abutment with
`Hⁿ(Y)`. -/
@[reassoc (attr := simp)]
lemma π_cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso_hom (n : ℕ)
    (a n' : ℤ) (ha : a = -n - 1) (hn : n' = n) :
    cokernel.π _ ≫ (cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso hX hvan
        h₀ hb n a n' ha hn).hom =
      (filteredSpaceCohomologySpectralObject R k M hX).abutmentFiltrationι (a + 1) n' ≫
        eqToHom (congrArg (filteredSpaceCohomologySpectralObject R k M hX).abutment hn) ≫
        (filteredSpaceCohomologyAbutmentIso R k M hX n).hom := by
  subst ha hn
  simp only [cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- **The row `q = 0` of the second page.** When `X (-1) = ∅`, some `X b` is all of `Y`, and each
step `(X j, X (j - 1))` has relative cohomology only in degree `j`, the object `E₂^{n,0}` of the
second page of the cohomology spectral sequence of the filtration is `Hⁿ(Y)`. The first page is
concentrated on the row `q = 0`, so this object survives to a late page, where it is the graded
piece `F^n Hⁿ / F^{n+1} Hⁿ = Hⁿ(Y)` of the filtration of the abutment. -/
def filteredSpaceCohomologySpectralSequenceSecondPageXIsoSingularCohomology (n : ℕ)
    (pq : ℤ × ℤ) (hp : pq.1 = n) (hq : pq.2 = 0) :
    ((filteredSpaceCohomologySpectralSequence R k M hX).page 2).X pq ≅
      Y.singularCohomology R k M n :=
  (filteredSpaceCohomologySpectralSequence R k M hX).pageXIsoOfStabilises pq 2 (by norm_num)
      ((filteredSpaceCohomologySpectralSequence R k M hX).stabilisesAt_of_forall_isZero
        (by norm_num) (isZero_filteredSpaceCohomologySpectralSequence_page_two_X_of_rel hX hvan hq))
      (n + max b 0 + 2) (by lia) ≪≫
    filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite R k M hX h₀ hb
      (n + max b 0 + 2) (by lia) pq.1 pq.2 (by lia) (by lia) ≪≫
    cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso hX hvan h₀ hb n _ _
      (by lia) (by lia)

/-- The identification of the row `q = 0` of the second page with `Hⁿ(Y)` is the passage to a late
page, where the object is the graded piece `F^n Hⁿ / F^{n+1} Hⁿ` of the filtration of the
abutment, followed by the identification of that graded piece with `Hⁿ(Y)`
(`TauCeti.π_cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso_hom`). -/
lemma filteredSpaceCohomologySpectralSequenceSecondPageXIsoSingularCohomology_hom (n : ℕ)
    (pq : ℤ × ℤ) (hp : pq.1 = n) (hq : pq.2 = 0) :
    (filteredSpaceCohomologySpectralSequenceSecondPageXIsoSingularCohomology hX hvan h₀ hb n pq hp
        hq).hom =
      ((filteredSpaceCohomologySpectralSequence R k M hX).pageXIsoOfStabilises pq 2 (by norm_num)
        ((filteredSpaceCohomologySpectralSequence R k M hX).stabilisesAt_of_forall_isZero
          (by norm_num)
          (isZero_filteredSpaceCohomologySpectralSequence_page_two_X_of_rel hX hvan hq))
        (n + max b 0 + 2) (by lia)).hom ≫
        (filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite R k M hX h₀ hb
          (n + max b 0 + 2) (by lia) pq.1 pq.2 (by lia) (by lia)).hom ≫
        (cokernelFilteredSpaceCohomologySpectralObjectAbutmentFiltrationMapIso hX hvan h₀ hb n _ _
          (by lia) (by lia)).hom :=
  (rfl)

/-- **The cochain complex of a filtration whose steps have cohomology in one degree computes the
cohomology of the space.** Let `X : ℤ → Set Y` be an increasing family of subsets of `Y` with
`X (-1) = ∅` and `X b = Y` for some `b`, such that each step `(X j, X (j - 1))` has relative
cohomology only in degree `j`. Then the cohomology of `TauCeti.filteredSpaceCochainComplex`, the
complex of the groups `Hⁿ(X n, X (n - 1))` with the connecting maps of triples as differentials,
is `Hⁿ(Y)` in every degree `n`. The first page of the cohomology spectral sequence of the
filtration is concentrated on its row `q = 0`, which is this complex, so the spectral sequence
degenerates from the second page on, where the object at `(n, 0)` is the only graded piece of the
induced filtration of `Hⁿ(Y)`. -/
def filteredSpaceCochainComplexHomologyIso (n : ℕ) :
    (filteredSpaceCochainComplex R k M hX).homology n ≅ Y.singularCohomology R k M n :=
  filteredSpaceCochainComplexHomologyIsoPageOne R k M hX n ≪≫
    (filteredSpaceCohomologySpectralSequence R k M hX).iso 1 2 ((n : ℤ), 0) ≪≫
    filteredSpaceCohomologySpectralSequenceSecondPageXIsoSingularCohomology hX hvan h₀ hb n _ rfl
      rfl

end Concentrated

end TauCeti
