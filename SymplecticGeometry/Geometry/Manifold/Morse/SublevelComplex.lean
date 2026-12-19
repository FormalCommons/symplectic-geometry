/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Band
public import TauCeti.Geometry.Manifold.Morse.TopHomology
public import TauCeti.AlgebraicTopology.Singular.Sublevel
public import SymplecticGeometry.AlgebraicTopology.Singular.FilteredSpace.Concentrated

/-!
# Relative (co)homology of consecutive sublevels of a Morse function ordered by index

Let `f` be a Morse function on a boundaryless manifold `M` and write `M_t = {f ≤ t}`. If the
critical points of `f` are ordered by index, that is, they are separated by values
`… < a (k - 1) < a k < …` such that every critical point in the band `f⁻¹[a (k - 1), a k]` has
index `k`, then the relative homology of the pair `(M_{a k}, M_{a (k - 1)})` is concentrated in
degree `k`, where it is free on the critical points of the band (proved here when the band has a
single critical value, which covers self-indexing functions). These groups are the chain
groups of the sublevel complex of `f`, the analogue of the cellular chain complex with the skeleta
replaced by sublevels.

The vanishing of relative homology outside degree `k` is Tau Ceti's
`TauCeti.IsMorse.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_ne`. This file adds:

* `TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_le_manifoldMorseIndex`: if every
  critical point in a compact band between regular values has index at least `d`, the relative
  cohomology of the band vanishes below degree `d`, with any projective coefficient object. It
  follows from the vanishing of homology in all degrees below `d`, Tau Ceti's
  `TauCeti.IsMorse.isZero_singularHomology_sublevelPair_of_le_manifoldMorseIndex`.
* `TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_eq`: if every
  critical point in a compact band between regular values has index `k`, the relative cohomology
  of the band vanishes outside degree `k`, over a hereditary ring such as `ℤ`. Below degree `k` it
  is the previous result; above it, Tau Ceti's
  `TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_le`.
* `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma_of_manifoldMorseIndex_eq`:
  if a compact band has a single critical value and all its critical points have index `k`, its
  relative homology in degree `k` is the coproduct of one copy of the coefficients for each
  critical point of the band. This reindexes Tau Ceti's
  `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma`.
* For a self-indexing Morse function on a compact manifold, one whose value at each critical point
  is its index, the cut values `a k = k + 1/2` are regular and each band has the single critical
  value `k` (`TauCeti.isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex`,
  `TauCeti.apply_eq_of_apply_eq_manifoldMorseIndex`). So `Hₙ(M_{k+1/2}, M_{k-1/2})` vanishes for
  `n ≠ k` (`TauCeti.IsMorse.isZero_singularHomology_sublevelPair_of_apply_eq_manifoldMorseIndex`)
  and is free on the critical points of index `k` for `n = k`, by
  `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma_of_apply_eq_manifoldMorseIndex`;
  the relative cohomology vanishes for `n ≠ k`
  (`TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_apply_eq_manifoldMorseIndex`).

The chain groups assemble into the **sublevel complex** `TauCeti.sublevelChainComplex`, the step
complex `TauCeti.filtrationChainComplex` of the filtration of `M` by the sublevels `{f ≤ a n}`:
in degree `n` it is `Hₙ({f ≤ a (n + 1)}, {f ≤ a n})`, with the connecting morphisms of triples of
consecutive sublevels as differentials.

* `TauCeti.IsMorse.isZero_singularHomology_sublevelPair_succ`: on a compact manifold, if the values
  `a n` are regular and every critical point in `f⁻¹[a n, a (n + 1)]` has index `n`, the `n`th
  step carries homology only in degree `n`.
* `TauCeti.IsMorse.sublevelHomologyIso`: under these hypotheses, if moreover `a 0 < f ≤ a N`, the
  homology of the sublevel complex in degree `n ≤ N - 2` is the singular homology `Hₙ(M)`. This
  is `TauCeti.filtrationHomologyIsoOfLE` for the sublevels, followed by Tau Ceti's
  `TauCeti.singularHomologyIsoSublevelPair`.
* `TauCeti.IsMorse.nonempty_homology_sublevelChainComplex_iso_of_apply_eq_manifoldMorseIndex`: for a
  self-indexing Morse function on a compact manifold, cut at the values `n - 1/2`, the homology of
  the sublevel complex is `Hₙ(M)` in every degree, with any coefficients (for instance `ℤ` in
  `ModuleCat ℤ`). The least value of `f` is taken at a critical point, so it is nonnegative, and
  `{f ≤ -1/2}` is empty.

The case of a band with several critical values, all of index `k`, in degree `k` is not treated
here.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], Section 7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, Lemma 2.34 and Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {a b c : ℝ}

/-! ### Critical values of a self-indexing function -/

section SelfIndexingValues

variable (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
include hself

/-- If the value of `f` at each critical point is its Morse index, every real number that is not a
natural number is a regular value of `f`. -/
theorem isRegularValue_of_apply_eq_manifoldMorseIndex {t : ℝ} (ht : ∀ m : ℕ, (m : ℝ) ≠ t) :
    IsRegularValue I 𝓘(ℝ) f t :=
  isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨p, hp, hpt⟩ ↦
    ht _ ((hself p hp).symm.trans hpt)

/-- If the value of `f` at each critical point is its Morse index, `k - 1/2` is a regular value
of `f`. -/
theorem isRegularValue_natCast_sub_half_of_apply_eq_manifoldMorseIndex (k : ℕ) :
    IsRegularValue I 𝓘(ℝ) f ((k : ℝ) - 1 / 2) :=
  isRegularValue_of_apply_eq_manifoldMorseIndex hself fun m hm ↦ by
    have : ((2 * m + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega

/-- If the value of `f` at each critical point is its Morse index, `k + 1/2` is a regular value
of `f`. -/
theorem isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex (k : ℕ) :
    IsRegularValue I 𝓘(ℝ) f ((k : ℝ) + 1 / 2) :=
  isRegularValue_of_apply_eq_manifoldMorseIndex hself fun m hm ↦ by
    have : ((2 * m : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega

/-- If the value of `f` at each critical point is its Morse index, the critical points of `f` with
value in `[k - 1/2, k + 1/2]` are those of index `k`. -/
theorem manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex (k : ℕ) {x : M}
    (hx : x ∈ criticalPoints I f) :
    manifoldMorseIndex I f x = k ↔ f x ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2) := by
  rw [hself x hx]
  refine ⟨fun h ↦ by rw [h]; constructor <;> linarith, fun hfx ↦ ?_⟩
  have h₁ : manifoldMorseIndex I f x < k + 1 := by exact_mod_cast (by linarith [hfx.2] :
    (manifoldMorseIndex I f x : ℝ) < k + 1)
  have h₂ : k < manifoldMorseIndex I f x + 1 := by exact_mod_cast (by linarith [hfx.1] :
    (k : ℝ) < manifoldMorseIndex I f x + 1)
  omega

/-- If the value of `f` at each critical point is its Morse index, the only critical value of `f`
in `[k - 1/2, k + 1/2]` is `k`. -/
theorem apply_eq_of_apply_eq_manifoldMorseIndex (k : ℕ) :
    ∀ x ∈ criticalPoints I f, f x ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2) → f x = k := fun x hx hfx ↦ by
  rw [hself x hx, (manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k hx).2 hfx]

end SelfIndexingValues

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **The relative cohomology of a band vanishes below the least index of its critical points.**
Let `f` be a Morse function, let `a ≤ b` be regular values of `f` with compact band `f⁻¹[a, b]`,
and suppose every critical point in the band has Morse index at least `d`. Then
`Hⁿ({f ≤ b}, {f ≤ a}; R, N) = 0` for every `n < d`, every projective object `R` of an abelian
category with coproducts, every ring `k` over which the category is linear, and every object `N`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_of_le_manifoldMorseIndex (hf : IsMorse I f)
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, d ≤ manifoldMorseIndex I f p)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) [Projective R]
    (k : Type*) [Ring k] [Linear k C] (N : C) {n : ℕ} (hn : n < d) :
    IsZero ((sublevelPair f hab).singularCohomology R k N n) :=
  TopPair.isZero_singularCohomology_of_isZero_singularHomology (sublevelPair f hab) R N n
    fun _ hj ↦ hf.isZero_singularHomology_sublevelPair_of_le_manifoldMorseIndex hab hcompact
      ha hb hd R (hj.trans_lt hn)

/-- **The relative cohomology of a band whose critical points all have index `k` is concentrated
in degree `k`.** Let `f` be a Morse function, let `a ≤ b` be regular values of `f` with compact
band `f⁻¹[a, b]`, and suppose every critical point in the band has Morse index `k`. Then
`Hⁿ({f ≤ b}, {f ≤ a}; V, N) = 0` for every `n ≠ k`, every projective module `V` over a hereditary
commutative ring (such as `ℤ`) and every module `N`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_eq (hf : IsMorse I f)
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) {k : ℕ}
    (hk : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, manifoldMorseIndex I f p = k)
    {R : Type*} [CommRing R] [∀ W : ModuleCat.{u} R, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} R) [Module.Projective R V] {n : ℕ} (hn : n ≠ k) :
    IsZero ((sublevelPair f hab).singularCohomology V R N n) := by
  rcases hn.lt_or_gt with hn | hn
  · exact hf.isZero_singularCohomology_sublevelPair_of_le_manifoldMorseIndex hab hcompact ha hb
      (fun p hp ↦ (hk p hp).ge) V R N hn
  · exact hf.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact ha hb
      (fun p hp ↦ (hk p hp).le) V N hn

/-- **The relative homology of a band with one critical value, whose critical points all have
index `k`, is free on them in degree `k`.** Let `f` be a Morse function and `a < c < b`, such that
the band `f⁻¹[a, b]` is compact, `c` is the only critical value of `f` in `[a, b]`, and every
critical point in the band has Morse index `k`. Then `H_k({f ≤ b}, {f ≤ a}; R)`, with coefficients
in an object `R` of an abelian category with coproducts, is the coproduct of one copy of `R` for
each critical point in the band. -/
theorem IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma_of_manifoldMorseIndex_eq
    (hf : IsMorse I f) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) {k : ℕ}
    (hk : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, manifoldMorseIndex I f p = k)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) :
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology R k ≅
      ∐ fun _ : ↥(criticalPoints I f ∩ f ⁻¹' Icc a b) ↦ R) := by
  obtain ⟨e⟩ := hf.nonempty_singularHomology_sublevelPair_iso_sigma hac hcb hcompact hcrit R k
  -- The critical points of index `k` on the level `c` are all the critical points of the band.
  let σ : {q : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f q = k} ≃
      ↥(criticalPoints I f ∩ f ⁻¹' Icc a b) :=
    { toFun q := ⟨q.val.val, q.val.property.1, by
        rw [mem_preimage, show f q.val.val = c from q.val.property.2]; exact ⟨hac.le, hcb.le⟩⟩
      invFun p := ⟨⟨p.val, p.property.1, hcrit p.val p.property.1 p.property.2⟩,
        hk p.val p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨e ≪≫ Sigma.whiskerEquiv σ fun _ ↦ Iso.refl R⟩

/-! ### Self-indexing Morse functions -/

section SelfIndexing
variable [CompactSpace M]

/-- **The sublevel pairs of a self-indexing Morse function carry homology in one degree.** Let `f`
be a Morse function on a compact manifold whose value at each critical point is its Morse index.
Then `Hₙ({f ≤ k + 1/2}, {f ≤ k - 1/2}; R) = 0` for every `n ≠ k` and every coefficient object `R`
of an abelian category with coproducts. -/
theorem IsMorse.isZero_singularHomology_sublevelPair_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (k : ℕ) {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) {n : ℕ}
    (hn : n ≠ k) :
    IsZero ((sublevelPair f (a := (k : ℝ) - 1 / 2) (b := k + 1 / 2) (by linarith)
      ).singularHomology R n) :=
  hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_ne (by linarith)
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (isRegularValue_natCast_sub_half_of_apply_eq_manifoldMorseIndex hself k)
    (isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex hself k)
    (fun p hp h ↦ hn <| h.symm.trans
      ((manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k hp.1).2 hp.2)) R

/-- **The sublevel pairs of a self-indexing Morse function are free on the critical points.** Let
`f` be a Morse function on a compact manifold whose value at each critical point is its Morse
index. Then `H_k({f ≤ k + 1/2}, {f ≤ k - 1/2}; R)`, with coefficients in an object `R` of an
abelian category with coproducts, is the coproduct of one copy of `R` for each critical point of
index `k`. -/
theorem IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (k : ℕ) {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) :
    Nonempty ((sublevelPair f (a := (k : ℝ) - 1 / 2) (b := k + 1 / 2) (by linarith)
      ).singularHomology R k ≅
        ∐ fun _ : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = k}) ↦ R) := by
  have hiff : ∀ {x}, x ∈ criticalPoints I f →
      (manifoldMorseIndex I f x = k ↔ f x ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)) :=
    manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k
  obtain ⟨e⟩ := hf.nonempty_singularHomology_sublevelPair_iso_sigma_of_manifoldMorseIndex_eq
    (by linarith : (k : ℝ) - 1 / 2 < k) (by linarith : (k : ℝ) < k + 1 / 2)
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (apply_eq_of_apply_eq_manifoldMorseIndex hself k) (fun p hp ↦ (hiff hp.1).2 hp.2) R
  -- A critical point lies in the band exactly when its index is `k`.
  exact ⟨e ≪≫ Sigma.whiskerEquiv (Equiv.subtypeEquivRight fun p ↦ and_congr_right fun hp ↦
    (hiff hp).symm) fun _ ↦ Iso.refl R⟩

/-- **The sublevel pairs of a self-indexing Morse function carry cohomology in one degree.** Let
`f` be a Morse function on a compact manifold whose value at each critical point is its Morse
index. Then `Hⁿ({f ≤ k + 1/2}, {f ≤ k - 1/2}; V, N) = 0` for every `n ≠ k`, every projective
module `V` over a hereditary commutative ring (such as `ℤ`) and every module `N`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (k : ℕ) {R : Type*} [CommRing R] [∀ W : ModuleCat.{u} R, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} R) [Module.Projective R V] {n : ℕ} (hn : n ≠ k) :
    IsZero ((sublevelPair f (a := (k : ℝ) - 1 / 2) (b := k + 1 / 2) (by linarith)
      ).singularCohomology V R N n) :=
  hf.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_eq (by linarith)
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (isRegularValue_natCast_sub_half_of_apply_eq_manifoldMorseIndex hself k)
    (isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex hself k)
    (fun p hp ↦ (manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k hp.1).2 hp.2)
    V N hn

/-! ### The sublevel complex -/

/-- The **sublevel complex** of a function `f` cut at the values `a 0 ≤ a 1 ≤ ⋯`: the step complex
(`TauCeti.filtrationChainComplex`) of the filtration of `M` by the sublevels `{f ≤ a n}`. In
degree `n` it is `Hₙ({f ≤ a (n + 1)}, {f ≤ a n}; R)`, and its differential is the connecting
morphism of the triple `({f ≤ a (n + 2)}, {f ≤ a (n + 1)}, {f ≤ a n})`. -/
abbrev sublevelChainComplex (f : M → ℝ) {a : ℕ → ℝ} (ha : Monotone a) {A : Type v}
    [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) : ChainComplex A ℕ :=
  filtrationChainComplex R (Y := TopCat.of M) (X := fun n ↦ {x | f x ≤ a n})
    fun _ _ h ↦ sublevel_mono f (ha h)

/-- **The steps of the sublevel complex carry homology in one degree.** If `f` is a Morse function
on a compact manifold, the values `a n` are regular and every critical point in the band
`f⁻¹[a n, a (n + 1)]` has index `n`, then `Hₖ({f ≤ a (n + 1)}, {f ≤ a n}; R) = 0` for `k ≠ n`. -/
theorem IsMorse.isZero_singularHomology_sublevelPair_succ (hf : IsMorse I f) {a : ℕ → ℝ}
    (ha : Monotone a) (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) f (a n))
    (hidx : ∀ n, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a n) (a (n + 1)),
      manifoldMorseIndex I f p = n)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n k : ℕ)
    (hk : k ≠ n) : IsZero ((sublevelPair f (ha n.le_succ)).singularHomology R k) :=
  hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_ne (ha n.le_succ)
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact (hreg n) (hreg (n + 1))
    (fun p hp ↦ (hidx n p hp).trans_ne hk.symm) R

/-- **The sublevel complex of a Morse function ordered by index computes singular homology.** Let
`f` be a Morse function on a compact manifold `M` and `a 0 ≤ a 1 ≤ ⋯` regular values of `f` such
that every critical point in the band `f⁻¹[a n, a (n + 1)]` has index `n`, with `a 0 < f` and
`f ≤ a N`. Then for `n + 2 ≤ N` the homology of the sublevel complex in degree `n` is `Hₙ(M; R)`.
This is the computation of cellular homology (Hatcher, Theorem 2.35) with the skeleta replaced by
sublevels, as in Milnor's Section 7. -/
def IsMorse.sublevelHomologyIso (hf : IsMorse I f) {a : ℕ → ℝ} (ha : Monotone a)
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) f (a n))
    (hidx : ∀ n, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a n) (a (n + 1)),
      manifoldMorseIndex I f p = n)
    (hbot : ∀ x, a 0 < f x) {N : ℕ} (htop : ∀ x, f x ≤ a N)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ)
    (hN : n + 2 ≤ N) :
    (sublevelChainComplex f ha R).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj (TopCat.of M) :=
  filtrationHomologyIsoOfLE R (Y := TopCat.of M) (X := fun n ↦ {x | f x ≤ a n})
      (fun _ _ h ↦ sublevel_mono f (ha h))
      (hf.isZero_singularHomology_sublevelPair_succ ha hreg hidx R) n hN ≪≫
    (singularHomologyIsoSublevelPair (ha (Nat.zero_le N)) hbot htop R n).symm

/-- Under `TauCeti.filtrationCyclesIso` and `TauCeti.IsMorse.sublevelHomologyIso`, the projection
from the cycles to the homology of the sublevel complex is the map
`Hₙ({f ≤ a (n + 1)}, {f ≤ a 0}) ⟶ Hₙ({f ≤ a N}, {f ≤ a 0})` induced by the inclusion, followed by
the inverse of `TauCeti.singularHomologyIsoSublevelPair`. -/
@[reassoc (attr := simp)]
lemma IsMorse.homologyπ_comp_sublevelHomologyIso_hom (hf : IsMorse I f) {a : ℕ → ℝ}
    (ha : Monotone a) (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) f (a n))
    (hidx : ∀ n, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a n) (a (n + 1)),
      manifoldMorseIndex I f p = n)
    (hbot : ∀ x, a 0 < f x) {N : ℕ} (htop : ∀ x, f x ≤ a N)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ)
    (hN : n + 2 ≤ N) :
    (sublevelChainComplex f ha R).homologyπ n ≫
        (hf.sublevelHomologyIso ha hreg hidx hbot htop R n hN).hom =
      (filtrationCyclesIso R (Y := TopCat.of M) (X := fun n ↦ {x | f x ≤ a n})
          (fun _ _ h ↦ sublevel_mono f (ha h))
          (hf.isZero_singularHomology_sublevelPair_succ ha hreg hidx R) n).hom ≫
        TopPair.singularHomologyMap (TopTriple.innerToTotal.app
          (TopTriple.ofInclusions (sublevel_mono f (ha (Nat.zero_le (n + 1))))
            (sublevel_mono f (ha (by lia : n + 1 ≤ N))))) R n ≫
        (singularHomologyIsoSublevelPair (ha (Nat.zero_le N)) hbot htop R n).inv := by
  rw [IsMorse.sublevelHomologyIso, Iso.trans_hom, Iso.symm_hom,
    homologyπ_comp_filtrationHomologyIsoOfLE_hom_assoc]
  exact Category.assoc _ _ _

/-- The cut values `n - 1/2` of a self-indexing function increase with `n`. -/
theorem monotone_natCast_sub_half : Monotone fun n : ℕ ↦ (n : ℝ) - 1 / 2 :=
  fun _ _ h ↦ sub_le_sub_right (Nat.cast_le.2 h) _

/-- **The sublevel complex of a self-indexing Morse function computes singular homology.** Let `f`
be a Morse function on a compact manifold `M` whose value at each critical point is its Morse
index. The sublevel complex of `f` cut at the values `n - 1/2`, which in degree `n` is
`Hₙ({f ≤ n + 1/2}, {f ≤ n - 1/2}; R)`, has homology `Hₙ(M; R)` in every degree `n`. -/
theorem IsMorse.nonempty_homology_sublevelChainComplex_iso_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    Nonempty ((sublevelChainComplex f monotone_natCast_sub_half R).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj (TopCat.of M)) := by
  obtain ⟨B, hB⟩ := (isCompact_range hf.contMDiff.continuous).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge (max (B + 1) ((n : ℝ) + 2))
  have hidx : ∀ k : ℕ, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc ((k : ℝ) - 1 / 2)
      (((k + 1 : ℕ) : ℝ) - 1 / 2), manifoldMorseIndex I f p = k := fun k p hp ↦
    (manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k hp.1).2
      ⟨hp.2.1, by have := hp.2.2; push_cast at this; linarith⟩
  -- The least value of `f` is taken at a critical point, so it is an index, hence nonnegative.
  have hbot : ∀ x, ((0 : ℕ) : ℝ) - 1 / 2 < f x := fun x ↦ by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
      hf.contMDiff.continuous.continuousOn
    have hcrit := IsLocalMin.mem_criticalPoints (hp.isLocalMin Filter.univ_mem)
      (BoundarylessManifold.isInteriorPoint (I := I))
    have : f p ≤ f x := hp (mem_univ x)
    have : (0 : ℝ) ≤ f p := hself p hcrit ▸ Nat.cast_nonneg _
    push_cast
    linarith
  have htop : ∀ x, f x ≤ (N : ℝ) - 1 / 2 := fun x ↦ by
    have := hB ⟨x, rfl⟩
    linarith [le_max_left (B + 1) ((n : ℝ) + 2)]
  exact ⟨hf.sublevelHomologyIso monotone_natCast_sub_half
    (isRegularValue_natCast_sub_half_of_apply_eq_manifoldMorseIndex hself) hidx hbot htop R n
    (by exact_mod_cast (le_max_right _ _).trans hN)⟩

end SelfIndexing

end TauCeti

end
