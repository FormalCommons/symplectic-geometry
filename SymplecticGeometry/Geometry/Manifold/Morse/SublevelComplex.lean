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
public import SymplecticGeometry.AlgebraicTopology.Cohomology.FilteredSpace.Concentrated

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
* `TauCeti.levelIndexFinsuppEquiv`: if every critical point of index `m` lies on the level `c`,
  the finitely supported `N`-valued functions on the critical points of index `m` on that level
  are those on all critical points of index `m`. Cell bases are indexed by the former, Morse
  complexes by the latter.
* For a self-indexing Morse function on a compact manifold, one whose value at each critical point
  is its index, the cut values `a k = k + 1/2` are regular and each band has the single critical
  value `k` (`TauCeti.isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex`,
  `TauCeti.apply_eq_of_apply_eq_manifoldMorseIndex`). So `Hₙ(M_{k+1/2}, M_{k-1/2})` vanishes for
  `n ≠ k` (`TauCeti.IsMorse.isZero_singularHomology_sublevelPair_of_apply_eq_manifoldMorseIndex`)
  and is free on the critical points of index `k` for `n = k`, by
  `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma_of_apply_eq_manifoldMorseIndex`;
  for the pairs `(M_{j+1/2}, M_{(j-1)+1/2})` indexed by all integers `j`, the homology vanishes
  outside degree `j`
  (`TauCeti.IsMorse.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex`);
  the relative cohomology vanishes for `n ≠ k`
  (`TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_apply_eq_manifoldMorseIndex`, and
  for the pairs `(M_{j+1/2}, M_{(j-1)+1/2})` indexed by all integers `j`,
  `TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex`).
* `TauCeti.IsMorse.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex`: for such a
  function, the sublevel chain complex, with `Hₙ(M_{n+1/2}, M_{n-1/2})` in degree `n` and the
  connecting morphisms of the triples `(M_{n+3/2}, M_{n+1/2}, M_{n-1/2})` as differentials, has
  homology `Hₙ(M)` in degree `n`, with any coefficients (for instance `ℤ` in `ModuleCat ℤ`). The
  least value of `f` is taken at a critical point, so it is nonnegative and `M_{-1/2}` is empty
  (`TauCeti.IsMorse.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex`), and
  `M_{⌈sup f⌉ + 1/2}` is all of `M` (`TauCeti.setOfPred_le_ceil_iSup_add_half_eq_univ`); so this
  is `TauCeti.filteredSpaceChainComplexHomologyIsoSingularHomology`
  (`SymplecticGeometry.AlgebraicTopology.Singular.FilteredSpace.Concentrated`), and
  `IsMorse.homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex_hom`
  describes it on the cycles.
* `TauCeti.IsMorse.filteredSpaceCochainComplexHomologyIsoOfApplyEqManifoldMorseIndex`: for such a
  function, the sublevel cochain complex, with `Hⁿ(M_{n+1/2}, M_{n-1/2})` in degree `n` and the
  connecting maps of the triples `(M_{n+3/2}, M_{n+1/2}, M_{n-1/2})` as differentials, has
  cohomology `Hⁿ(M)` in degree `n`, over `ℤ` and any hereditary ring, with the linear structure
  `ModuleCat.instLinear`. The sublevels `M_{q+1/2}`, `q : ℤ`, form a filtration of `M` that starts
  empty at `q = -1` and ends at `M`, whose steps have cohomology in one degree, so this is
  `TauCeti.filteredSpaceCochainComplexHomologyIso`
  (`SymplecticGeometry.AlgebraicTopology.Cohomology.FilteredSpace.Concentrated`), the argument by
  which cellular cohomology computes singular cohomology.

For any cut values `a : ℤ → ℝ`, the chain groups assemble into the **sublevel complex**
`TauCeti.sublevelChainComplex`, the step complex `TauCeti.filteredSpaceChainComplex` of the
filtration of `M` by the sublevels `{f ≤ a j}`, `j : ℤ`: in degree `n` it is
`Hₙ({f ≤ a n}, {f ≤ a (n - 1)})`, with the connecting morphisms of triples of consecutive sublevels
as differentials.

* `TauCeti.IsMorse.isZero_singularHomology_sublevelPair_succ`: on a compact manifold, if the values
  `a j` are regular and every critical point in `f⁻¹[a (j - 1), a j]` has index `j`, the step
  `({f ≤ a j}, {f ≤ a (j - 1)})` carries homology only in degree `j`.
* `TauCeti.IsMorse.sublevelHomologyIso`: under these hypotheses, if moreover `a (-1) < f ≤ a N`,
  the homology of the sublevel complex in degree `n ≤ N - 1` is the singular homology `Hₙ(M)`.
  This is `TauCeti.filteredSpaceChainComplexHomologyIsoOfLE` for the sublevels, followed by Tau
  Ceti's `TauCeti.singularHomologyIsoSublevelPair`.

The case of a band with several critical values, all of index `k`, in degree `k` is not treated
here.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], Section 7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, Lemma 2.34 and
  Theorem 2.35, and Section 3.1, Theorem 3.5.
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

/-- If the value of `f` at each critical point is its Morse index, `z + 1/2` is a regular value
of `f` for every integer `z`. -/
theorem isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex (z : ℤ) :
    IsRegularValue I 𝓘(ℝ) f ((z : ℝ) + 1 / 2) :=
  isRegularValue_of_apply_eq_manifoldMorseIndex hself fun m hm ↦ by
    have : ((2 * m : ℤ) : ℝ) = ((2 * z + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega

/-- If the value of `f` at each critical point is its Morse index, `k + 1/2` is a regular value
of `f`. -/
theorem isRegularValue_natCast_add_half_of_apply_eq_manifoldMorseIndex (k : ℕ) :
    IsRegularValue I 𝓘(ℝ) f ((k : ℝ) + 1 / 2) := by
  simpa using isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex hself (k : ℤ)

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

/-- If the value of `f` at each critical point is its Morse index, the only critical value of `f`
in `[(k - 1) + 1/2, k + 1/2]`, with the cut values written as casts of integers, is `k`. -/
theorem apply_eq_of_apply_eq_manifoldMorseIndex_intCast (k : ℕ) :
    ∀ x ∈ criticalPoints I f,
      f x ∈ Icc ((((k : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((k : ℤ) : ℝ) + 1 / 2) → f x = k :=
  fun x hx hfx ↦ apply_eq_of_apply_eq_manifoldMorseIndex hself k x hx
    (by push_cast at hfx ⊢; constructor <;> linarith [hfx.1, hfx.2])

/-- If the value of `f` at each critical point is its Morse index, every critical point of index
`k` lies on the level `k`. -/
theorem apply_eq_of_manifoldMorseIndex_eq (k : ℕ) :
    ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x = k → f x = k := fun x hx hk ↦ by
  rw [hself x hx, hk]

end SelfIndexingValues

/-! ### Critical points of one index on one level -/

section LevelIndex

variable (R N : Type*) [Semiring R] [AddCommMonoid N] [Module R N] {m : ℕ}
  (h : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x = m → f x = c)

/-- If every critical point of `f` of index `m` lies on the level `c`, the finitely supported
`N`-valued functions on the critical points of index `m` on the level `c` are, as an `R`-module,
those on all critical points of index `m`: the two index sets are matched by
`Equiv.subtypeSubtypeEquivSubtype`. For a self-indexing
function, `h` is `TauCeti.apply_eq_of_manifoldMorseIndex_eq`. -/
def levelIndexFinsuppEquiv :
    ({x : {x : criticalPoints I f // f x = c} // manifoldMorseIndex I f (x : M) = m} →₀ N) ≃ₗ[R]
      ({x : criticalPoints I f // manifoldMorseIndex I f (x : M) = m} →₀ N) :=
  Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype (p := fun x : criticalPoints I f ↦ f x = c)
    (q := fun x ↦ manifoldMorseIndex I f (x : M) = m) fun {x} hx ↦ h x x.property hx)

/-- The coefficient of `TauCeti.levelIndexFinsuppEquiv` at a critical point of index `m` is that
of the same point, on the level `c`. -/
@[simp]
theorem levelIndexFinsuppEquiv_apply
    (y : {x : {x : criticalPoints I f // f x = c} // manifoldMorseIndex I f (x : M) = m} →₀ N)
    (p : {x : criticalPoints I f // manifoldMorseIndex I f (x : M) = m}) :
    levelIndexFinsuppEquiv R N h y p = y ⟨⟨p.val, h _ p.val.property p.property⟩, p.property⟩ :=
  (rfl)

/-- The coefficient of the inverse of `TauCeti.levelIndexFinsuppEquiv` at a critical point of
index `m` on the level `c` is that of the same point. -/
@[simp]
theorem levelIndexFinsuppEquiv_symm_apply
    (y : {x : criticalPoints I f // manifoldMorseIndex I f (x : M) = m} →₀ N)
    (p : {x : {x : criticalPoints I f // f x = c} // manifoldMorseIndex I f (x : M) = m}) :
    (levelIndexFinsuppEquiv R N h).symm y p = y ⟨p.val.val, p.property⟩ :=
  (rfl)

/-- `TauCeti.levelIndexFinsuppEquiv` sends the basis vector of a critical point to the basis
vector of the same point. -/
@[simp]
theorem levelIndexFinsuppEquiv_single
    (p : {x : {x : criticalPoints I f // f x = c} // manifoldMorseIndex I f (x : M) = m}) (a : N) :
    levelIndexFinsuppEquiv R N h (Finsupp.single p a) =
      Finsupp.single ⟨p.val.val, p.property⟩ a :=
  Finsupp.domLCongr_single _ _ _

/-- The inverse of `TauCeti.levelIndexFinsuppEquiv` sends the basis vector of a critical point to
the basis vector of the same point. -/
@[simp]
theorem levelIndexFinsuppEquiv_symm_single
    (p : {x : criticalPoints I f // manifoldMorseIndex I f (x : M) = m}) (a : N) :
    (levelIndexFinsuppEquiv R N h).symm (Finsupp.single p a) =
      Finsupp.single ⟨⟨p.val, h _ p.val.property p.property⟩, p.property⟩ a :=
  Finsupp.domLCongr_single _ _ _

end LevelIndex

/-- The sublevels `{f ≤ q + 1/2}`, `q : ℤ`, of a real function form an increasing family of
subsets. -/
theorem monotone_setOfPred_le_intCast_add_half (f : M → ℝ) :
    Monotone fun q : ℤ ↦ ({x | f x ≤ (q : ℝ) + 1 / 2} : Set (TopCat.of M)) :=
  fun _ _ h ↦ sublevel_mono f (by gcongr)

/-- On a compact space, the sublevel `{f ≤ ⌈sup f⌉ + 1/2}` of a continuous function `f` is the
whole space. -/
theorem setOfPred_le_ceil_iSup_add_half_eq_univ [CompactSpace M] (hf : Continuous f) :
    ({x | f x ≤ ((⌈⨆ x, f x⌉ : ℤ) : ℝ) + 1 / 2} : Set (TopCat.of M)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ by
    have := le_ciSup (isCompact_range hf).bddAbove x
    have := Int.le_ceil (⨆ x, f x)
    -- Membership in the sublevel is, by definition, the inequality on the value.
    change f x ≤ _
    linarith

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- **A self-indexing Morse function is nonnegative.** A Morse function on a compact manifold
whose value at each critical point is its Morse index takes no negative value: it attains its
minimum at a critical point. -/
theorem IsMorse.nonneg_of_apply_eq_manifoldMorseIndex (hf : IsMorse I f)
    (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p) (x : M) : 0 ≤ f x := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn ⟨x, Set.mem_univ x⟩
    hf.contMDiff.continuous.continuousOn
  have hcrit : y ∈ criticalPoints I f := hy.mem_criticalPoints BoundarylessManifold.isInteriorPoint
  have h₁ : f y ≤ f x := hy (Set.mem_univ x)
  exact (hself y hcrit ▸ Nat.cast_nonneg _ : (0 : ℝ) ≤ f y).trans h₁

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The sublevel `{f ≤ -1/2}` of a self-indexing Morse function on a compact manifold is empty,
since the function is nonnegative. -/
theorem IsMorse.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p) :
    ({x | f x ≤ ((-1 : ℤ) : ℝ) + 1 / 2} : Set (TopCat.of M)) = ∅ :=
  -- Membership in a sublevel is, by definition, the inequality on the value.
  Set.eq_empty_of_forall_notMem fun x (hx : f x ≤ ((-1 : ℤ) : ℝ) + 1 / 2) ↦ by
    have := hf.nonneg_of_apply_eq_manifoldMorseIndex hself x
    push_cast at hx
    linarith

/-- **The sublevel pairs of a self-indexing Morse function carry homology in one degree.** Let `f`
be a Morse function on a compact manifold whose value at each critical point is its Morse index.
Then `Hₙ({f ≤ j + 1/2}, {f ≤ (j - 1) + 1/2}; R) = 0` for every integer `j`, every `n ≠ j` and
every coefficient object `R` of an abelian category with coproducts. -/
theorem IsMorse.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (j : ℤ) {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) {n : ℕ}
    (hn : (n : ℤ) ≠ j) :
    IsZero ((sublevelPair f (a := ((j - 1 : ℤ) : ℝ) + 1 / 2) (b := j + 1 / 2)
      (by push_cast; linarith)).singularHomology R n) :=
  hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_ne (by push_cast; linarith)
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex hself (j - 1))
    (isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex hself j)
    (fun p ⟨hp, h₁, h₂⟩ h ↦ hn <| by
      -- The value of `f` at `p` is its index `n`, which lies within `1/2` of `j`.
      have hv : f p = n := by rw [hself p hp, h]
      rw [hv] at h₁ h₂
      push_cast at h₁ h₂
      have h₃ : (n : ℤ) < j + 1 := by exact_mod_cast (by linarith : (n : ℝ) < j + 1)
      have h₄ : j - 1 < (n : ℤ) := by exact_mod_cast (by linarith : (j : ℝ) - 1 < n)
      lia) R

/-- **The sublevel pairs of a self-indexing Morse function carry homology in one degree.** Let `f`
be a Morse function on a compact manifold whose value at each critical point is its Morse index.
Then `Hₙ({f ≤ k + 1/2}, {f ≤ k - 1/2}; R) = 0` for every `n ≠ k` and every coefficient object `R`
of an abelian category with coproducts. -/
theorem IsMorse.isZero_singularHomology_sublevelPair_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (k : ℕ) {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) {n : ℕ}
    (hn : n ≠ k) :
    IsZero ((sublevelPair f (a := (k : ℝ) - 1 / 2) (b := k + 1 / 2) (by linarith)
      ).singularHomology R n) := by
  convert hf.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex hself k R
    (n := n) (by exact_mod_cast hn) using 4
  push_cast; ring

/-- **The sublevel complex of a self-indexing Morse function computes the homology of the
manifold.** Let `f` be a Morse function on a compact boundaryless manifold `M` whose value at each
critical point is its Morse index. The step complex `TauCeti.filteredSpaceChainComplex` of the
sublevels `M_{q + 1/2} = {f ≤ q + 1/2}`, `q : ℤ`, has in degree `n` the relative homology
`Hₙ(M_{n + 1/2}, M_{n - 1/2}; R)`, and its differential is the connecting morphism of the triple
`(M_{n + 3/2}, M_{n + 1/2}, M_{n - 1/2})`. Its homology in degree `n` is `Hₙ(M; R)`, for every
coefficient object `R` of an abelian category with coproducts (for instance `ℤ` in
`ModuleCat ℤ`). The sublevels start empty at `q = -1`, since `f` is nonnegative, and end at `M`,
so this is `TauCeti.filteredSpaceChainComplexHomologyIsoSingularHomology`. -/
def IsMorse.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex (hf : IsMorse I f)
    (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    (filteredSpaceChainComplex R (monotone_setOfPred_le_intCast_add_half f)).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj (TopCat.of M) :=
  filteredSpaceChainComplexHomologyIsoSingularHomology (R := R)
    (hX := monotone_setOfPred_le_intCast_add_half f)
    (fun j _ hn ↦ hf.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex
      hself j R hn)
    (hf.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex hself)
    (setOfPred_le_ceil_iSup_add_half_eq_univ hf.contMDiff.continuous)
    n

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and
`TauCeti.IsMorse.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex`, the projection
from the cycles `Hₙ(M_{n + 1/2}, M_{-1/2})` to the homology of the sublevel chain complex, followed
by the map `Hₙ(M) ⟶ Hₙ(Set.univ, ∅)`, is the map induced by the inclusion of `M_{n + 1/2}` into
`M_{m + 1/2} = M`, `m = max ⌈sup f⌉ (n + 1)`, followed by the transport along
`(M_{m + 1/2}, M_{-1/2}) = (Set.univ, ∅)`. -/
lemma IsMorse.homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex_hom
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    (filteredSpaceChainComplex R (monotone_setOfPred_le_intCast_add_half f)).homologyπ n ≫
        (hf.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex hself R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map
          (TopCat.isoOfHomeo (Homeomorph.Set.univ (TopCat.of M))).inv ≫
        (TopPair.ofInclusion (Set.empty_subset (Set.univ : Set (TopCat.of M)))).singularHomologyπ
          R n =
      (filteredSpaceChainComplexCyclesIso (R := R) (hX := monotone_setOfPred_le_intCast_add_half f)
        (fun j _ hn ↦
          hf.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex hself j R
            hn) n).hom ≫
        filteredSpaceBaseMap R (monotone_setOfPred_le_intCast_add_half f) (by lia)
          (by lia : (n : ℤ) ≤ max ⌈⨆ x, f x⌉ (n + 1)) n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (TopPair.ofInclusion_congr _ _
          (hf.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex hself)
          (Set.eq_univ_of_univ_subset
            (setOfPred_le_ceil_iSup_add_half_eq_univ hf.contMDiff.continuous ▸
              monotone_setOfPred_le_intCast_add_half f (le_max_left _ ((n : ℤ) + 1)))))) := by
  rw [IsMorse.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex]
  exact homologyπ_comp_filteredSpaceChainComplexHomologyIsoSingularHomology_hom _ _ _ n

namespace IsMorse

/-- `IsMorse.homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex_hom`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ h` on the left side.
lemma homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex_hom_assoc
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) {Z : A}
    (h : _ ⟶ Z) :
    (filteredSpaceChainComplex R (monotone_setOfPred_le_intCast_add_half f)).homologyπ n ≫
        (hf.filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex hself R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map
          (TopCat.isoOfHomeo (Homeomorph.Set.univ (TopCat.of M))).inv ≫
        (TopPair.ofInclusion (Set.empty_subset (Set.univ : Set (TopCat.of M)))).singularHomologyπ
          R n ≫ h =
      (filteredSpaceChainComplexCyclesIso (R := R) (hX := monotone_setOfPred_le_intCast_add_half f)
        (fun j _ hn ↦
          hf.isZero_singularHomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex hself j R
            hn) n).hom ≫
        filteredSpaceBaseMap R (monotone_setOfPred_le_intCast_add_half f) (by lia)
          (by lia : (n : ℤ) ≤ max ⌈⨆ x, f x⌉ (n + 1)) n ≫
        eqToHom (congrArg (TopPair.singularHomology · R n) (TopPair.ofInclusion_congr _ _
          (hf.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex hself)
          (Set.eq_univ_of_univ_subset
            (setOfPred_le_ceil_iSup_add_half_eq_univ hf.contMDiff.continuous ▸
              monotone_setOfPred_le_intCast_add_half f (le_max_left _ ((n : ℤ) + 1)))))) ≫ h :=
  (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _).symm)).trans <|
    (whisker_eq _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans <|
      (eq_whisker
        (hf.homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfApplyEqManifoldMorseIndex_hom
          hself R n) h).trans <|
        (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

end IsMorse

/-- **The sublevel pairs of a self-indexing Morse function carry cohomology in one degree.** Let
`f` be a Morse function on a compact manifold whose value at each critical point is its Morse
index. Then `Hⁿ({f ≤ j + 1/2}, {f ≤ (j - 1) + 1/2}; V, N) = 0` for every integer `j`, every
`n ≠ j`, every projective module `V` over a hereditary commutative ring (such as `ℤ`) and every
module `N`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (j : ℤ) {R : Type*} [CommRing R] [∀ W : ModuleCat.{u} R, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} R) [Module.Projective R V] {n : ℕ} (hn : (n : ℤ) ≠ j) :
    IsZero ((sublevelPair f (a := ((j - 1 : ℤ) : ℝ) + 1 / 2) (b := j + 1 / 2)
      (by push_cast; linarith)).singularCohomology V R N n) := by
  have hcompact : IsCompact (f ⁻¹' Icc (((j - 1 : ℤ) : ℝ) + 1 / 2) ((j : ℝ) + 1 / 2)) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  have ha := isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex hself (j - 1)
  have hb := isRegularValue_intCast_add_half_of_apply_eq_manifoldMorseIndex hself j
  rcases lt_or_ge j 0 with hj | hj
  · -- The band lies below `0`, and `f` has no negative critical value: the band has no critical
    -- point, so any index will do.
    refine hf.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_eq _ hcompact ha hb
      (k := n + 1) (fun p ⟨hp, _, h⟩ ↦ absurd h ?_) V N (by lia)
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (by lia : j ≤ -1)
    rw [hself p hp, not_le]
    linarith [Nat.cast_nonneg (α := ℝ) (manifoldMorseIndex I f p)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by lia⟩
    refine hf.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_eq _ hcompact ha hb
      (k := k) (fun p ⟨hp, h₁, h₂⟩ ↦
        (manifoldMorseIndex_eq_iff_of_apply_eq_manifoldMorseIndex hself k hp).2 ?_) V N (by lia)
    push_cast at h₁ h₂
    constructor <;> linarith

/-- **The sublevel pairs of a self-indexing Morse function carry cohomology in one degree.** Let
`f` be a Morse function on a compact manifold whose value at each critical point is its Morse
index. Then `Hⁿ({f ≤ k + 1/2}, {f ≤ k - 1/2}; V, N) = 0` for every `n ≠ k`, every projective
module `V` over a hereditary commutative ring (such as `ℤ`) and every module `N`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_of_apply_eq_manifoldMorseIndex
    (hf : IsMorse I f) (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    (k : ℕ) {R : Type*} [CommRing R] [∀ W : ModuleCat.{u} R, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} R) [Module.Projective R V] {n : ℕ} (hn : n ≠ k) :
    IsZero ((sublevelPair f (a := (k : ℝ) - 1 / 2) (b := k + 1 / 2) (by linarith)
      ).singularCohomology V R N n) := by
  convert hf.isZero_singularCohomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex hself k
    V N (n := n) (by exact_mod_cast hn) using 4
  push_cast; ring

/-- **The sublevel cochain complex of a self-indexing Morse function computes the cohomology of the
manifold.** Let `f` be a Morse function on a compact boundaryless manifold `M` whose value at each
critical point is its Morse index. The cochain complex `TauCeti.filteredSpaceCochainComplex` of the
sublevels `M_{q + 1/2} = {f ≤ q + 1/2}` has in degree `n` the relative cohomology
`Hⁿ(M_{n + 1/2}, M_{n - 1/2}; V, N)`, whose differential is the connecting map of the triple
`(M_{n + 3/2}, M_{n + 1/2}, M_{n - 1/2})`. Its cohomology in degree `n` is `Hⁿ(M; V, N)`, for every
projective module `V` over a hereditary commutative ring (such as `ℤ`) and every module `N`, the
cohomology being taken `R`-linearly with the structure `ModuleCat.instLinear`. At `R = ℤ` this is
not the default instance `Linear.preadditiveIntLinear` of `ModuleCat ℤ`: the two agree
(`CategoryTheory.Linear.subsingletonInt`), but they are slow to unify, so name
`ModuleCat.instLinear` when applying this to integral cohomology. -/
def IsMorse.filteredSpaceCochainComplexHomologyIsoOfApplyEqManifoldMorseIndex (hf : IsMorse I f)
    (hself : ∀ p ∈ criticalPoints I f, f p = manifoldMorseIndex I f p)
    {R : Type*} [CommRing R] [∀ W : ModuleCat.{u} R, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} R) [Module.Projective R V] (n : ℕ) :
    (filteredSpaceCochainComplex V R N (monotone_setOfPred_le_intCast_add_half f)).homology n ≅
      (TopCat.of M).singularCohomology V R N n :=
  filteredSpaceCochainComplexHomologyIso (monotone_setOfPred_le_intCast_add_half f)
    (fun j _ hn ↦ hf.isZero_singularCohomology_sublevelPair_intCast_of_apply_eq_manifoldMorseIndex
      hself j V N hn)
    (hf.setOfPred_le_neg_one_add_half_eq_empty_of_apply_eq_manifoldMorseIndex hself)
    (setOfPred_le_ceil_iSup_add_half_eq_univ hf.contMDiff.continuous)
    n

/-! ### The sublevel complex -/

/-- The **sublevel complex** of a function `f` cut at the values `⋯ ≤ a (-1) ≤ a 0 ≤ a 1 ≤ ⋯`: the
step complex (`TauCeti.filteredSpaceChainComplex`) of the filtration of `M` by the sublevels
`{f ≤ a j}`, `j : ℤ`. In degree `n` it is `Hₙ({f ≤ a n}, {f ≤ a (n - 1)}; R)`, and its differential
is the connecting morphism of the triple `({f ≤ a (n + 1)}, {f ≤ a n}, {f ≤ a (n - 1)})`. -/
abbrev sublevelChainComplex (f : M → ℝ) {a : ℤ → ℝ} (ha : Monotone a) {A : Type v}
    [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) : ChainComplex A ℕ :=
  filteredSpaceChainComplex R (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
    fun _ _ h ↦ sublevel_mono f (ha h)

omit [T2Space M] [CompactSpace M] in
/-- The differential of the sublevel complex from degree `n + 1` to degree `n` is the connecting
morphism of the triple `({f ≤ a (n + 1)}, {f ≤ a n}, {f ≤ a (n - 1)})`, after the identification
of the chain group in degree `n + 1` with `Hₙ₊₁({f ≤ a (n + 1)}, {f ≤ a n}; R)`. -/
lemma sublevelChainComplex_d (f : M → ℝ) {a : ℤ → ℝ} (ha : Monotone a) {A : Type v}
    [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    (sublevelChainComplex f ha R).d (n + 1) n =
      eqToHom (filteredSpaceChainComplex_X R (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
          (fun _ _ h ↦ sublevel_mono f (ha h)) (n + 1)) ≫
        (filteredSpaceChainGroupSuccIso R (fun _ _ h ↦ sublevel_mono f (ha h)) n).hom ≫
        (filteredSpaceTriple (Y := TopCat.of M) (fun _ _ h ↦ sublevel_mono f (ha h)) n
          ).singularHomologyδ R (n + 1) n ≫
        eqToHom (filteredSpaceChainComplex_X R (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
          (fun _ _ h ↦ sublevel_mono f (ha h)) n).symm := by
  rw [filteredSpaceChainComplex_d R (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
    (fun _ _ h ↦ sublevel_mono f (ha h)) n, filteredSpaceChainComplexD_def R (Y := TopCat.of M)
    (X := fun j ↦ {x | f x ≤ a j}) (fun _ _ h ↦ sublevel_mono f (ha h)) n, Category.assoc]

/-- **The steps of the sublevel complex carry homology in one degree.** If `f` is a Morse function
on a compact manifold, the values `a j` are regular and every critical point in the band
`f⁻¹[a (j - 1), a j]` has index `j`, then `Hₖ({f ≤ a j}, {f ≤ a (j - 1)}; R) = 0` for `k ≠ j`. -/
theorem IsMorse.isZero_singularHomology_sublevelPair_succ (hf : IsMorse I f) {a : ℤ → ℝ}
    (ha : Monotone a) (hreg : ∀ j, IsRegularValue I 𝓘(ℝ) f (a j))
    (hidx : ∀ j : ℤ, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a (j - 1)) (a j),
      (manifoldMorseIndex I f p : ℤ) = j)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (j : ℤ) (k : ℕ)
    (hk : (k : ℤ) ≠ j) :
    IsZero ((sublevelPair f (ha (by lia : j - 1 ≤ j))).singularHomology R k) :=
  hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_ne (ha (by lia))
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact (hreg (j - 1)) (hreg j)
    (fun p hp h ↦ hk (by rw [← h]; exact hidx j p hp)) R

/-- **The sublevel complex of a Morse function ordered by index computes singular homology.** Let
`f` be a Morse function on a compact manifold `M` and `⋯ ≤ a (-1) ≤ a 0 ≤ ⋯` regular values of `f`
such that every critical point in the band `f⁻¹[a (j - 1), a j]` has index `j`, with `a (-1) < f`
and `f ≤ a N`. Then for `n + 1 ≤ N` the homology of the sublevel complex in degree `n` is
`Hₙ(M; R)`. This is the computation of cellular homology (Hatcher, Theorem 2.35) with the skeleta
replaced by sublevels, as in Milnor's Section 7. -/
def IsMorse.sublevelHomologyIso (hf : IsMorse I f) {a : ℤ → ℝ} (ha : Monotone a)
    (hreg : ∀ j, IsRegularValue I 𝓘(ℝ) f (a j))
    (hidx : ∀ j : ℤ, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a (j - 1)) (a j),
      (manifoldMorseIndex I f p : ℤ) = j)
    (hbot : ∀ x, a (-1) < f x) {N : ℤ} (htop : ∀ x, f x ≤ a N)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ)
    (hN : (n : ℤ) + 1 ≤ N) :
    (sublevelChainComplex f ha R).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj (TopCat.of M) :=
  filteredSpaceChainComplexHomologyIsoOfLE (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
      (hX := fun _ _ h ↦ sublevel_mono f (ha h))
      (hf.isZero_singularHomology_sublevelPair_succ ha hreg hidx R) n hN ≪≫
    (singularHomologyIsoSublevelPair (ha (by lia : (-1 : ℤ) ≤ N)) hbot htop R n).symm

/-- Under `TauCeti.filteredSpaceChainComplexCyclesIso` and `TauCeti.IsMorse.sublevelHomologyIso`,
the projection from the cycles to the homology of the sublevel complex is the map
`Hₙ({f ≤ a n}, {f ≤ a (-1)}) ⟶ Hₙ({f ≤ a N}, {f ≤ a (-1)})` induced by the inclusion, followed by
the inverse of `TauCeti.singularHomologyIsoSublevelPair`. -/
@[reassoc (attr := simp)]
lemma IsMorse.homologyπ_comp_sublevelHomologyIso_hom (hf : IsMorse I f) {a : ℤ → ℝ}
    (ha : Monotone a) (hreg : ∀ j, IsRegularValue I 𝓘(ℝ) f (a j))
    (hidx : ∀ j : ℤ, ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc (a (j - 1)) (a j),
      (manifoldMorseIndex I f p : ℤ) = j)
    (hbot : ∀ x, a (-1) < f x) {N : ℤ} (htop : ∀ x, f x ≤ a N)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ)
    (hN : (n : ℤ) + 1 ≤ N) :
    (sublevelChainComplex f ha R).homologyπ n ≫
        (hf.sublevelHomologyIso ha hreg hidx hbot htop R n hN).hom =
      (filteredSpaceChainComplexCyclesIso (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
          (hX := fun _ _ h ↦ sublevel_mono f (ha h))
          (hf.isZero_singularHomology_sublevelPair_succ ha hreg hidx R) n).hom ≫
        filteredSpaceBaseMap R (Y := TopCat.of M) (X := fun j ↦ {x | f x ≤ a j})
          (fun _ _ h ↦ sublevel_mono f (ha h)) (by lia) (by lia : (n : ℤ) ≤ N) n ≫
        (singularHomologyIsoSublevelPair (ha (by lia : (-1 : ℤ) ≤ N)) hbot htop R n).inv := by
  rw [IsMorse.sublevelHomologyIso, Iso.trans_hom, Iso.symm_hom]
  exact homologyπ_comp_filteredSpaceChainComplexHomologyIsoOfLE_hom_assoc _ n hN _

end SelfIndexing

end TauCeti

end
