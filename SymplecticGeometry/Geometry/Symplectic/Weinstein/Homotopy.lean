/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Pullback
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Data.Set.Pairwise.Index
import SymplecticGeometry.Topology.Compactness.Paracompact
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Topology.Instances.Real

/-!
# Weinstein homotopies

A *Weinstein homotopy* on a boundaryless manifold `M` is a family `t ↦ (ω t, X t, f t)` of
Weinstein structures (`SymplecticGeometry.IsWeinsteinStructure`) indexed by `t : unitInterval`,
smooth in `(t, x)` on `unitInterval × M`, whose functions satisfy a condition at infinity: there
are smooth functions `c₀ < c₁ < c₂ < ⋯` on `[0, 1]`, tending to infinity uniformly, such that
`c k t` is a regular value of `f t` for all `k` and `t`. Such a sequence is a *regular barrier*
of the functions. The condition keeps critical points of `f t` from escaping to infinity as `t`
moves; on a compact manifold it always holds.

Two Weinstein homotopies, the second starting where the first ends, concatenate to a Weinstein
homotopy when they have regular barriers that agree at the seam. Without that hypothesis the
concatenation can fail to have any regular barrier: a pair of critical points born in the first
homotopy, or dying in the second, blocks the values between its critical values at the seam, and
such pairs can block every regular value there. Two Weinstein structures are *Weinstein
homotopic* when one Weinstein homotopy joins them; this relation is reflexive and symmetric, and
it is not claimed here to be transitive. Cieliebak–Eliashberg's Theorem 1.1 uses the relation of
their Definition 11.19, which differs in two ways: a Weinstein homotopy on a manifold may be a
composition of finitely many families with a barrier each, so their relation is transitive; and
each member satisfies the gradient-like condition (9.9) with a constant `δ`, while
`SymplecticGeometry.IsGradientLike` lets `δ` be a positive continuous function (see the entry
*Cieliebak–Eliashberg's gradient-like condition with a constant* in `ERRATA.md`).

## Main declarations

* `SymplecticGeometry.IsRegularBarrier E f c`: `c` is a regular barrier of the family `f`, with
  `SymplecticGeometry.IsRegularBarrier.comp`, `.symm`, `.trans`, `.comp_diffeomorph`,
  `.add_const` and `.prepend`, the last putting finitely many levels, constant in time, below it.
* `SymplecticGeometry.isRegularBarrier_const`: a strictly increasing sequence of values, tending
  to infinity and regular for every function of the family, is a time-independent regular barrier.
  With `SymplecticGeometry.IsGeneralizedMorse.exists_strictMono_isRegularValue_gt`, the function
  of a Weinstein structure has such a sequence of regular values above any given bound.
* `SymplecticGeometry.isRegularBarrier_one_sub_mul_add_mul`: levels `(1 - t) * b k + t * b' k`
  that move linearly in time between two such sequences, and are regular for `f t` at each time,
  form a regular barrier.
* `SymplecticGeometry.isRegularBarrier_slide`: its case where the levels in a window `(r, u)` of
  regular values move inside the window, and the others stay where they are.
* `SymplecticGeometry.IsWeinsteinHomotopy`: the predicate on a family `(ω, X, f)`, with
  `SymplecticGeometry.isWeinsteinHomotopy_iff`, and
  `SymplecticGeometry.isWeinsteinHomotopy_add_const_iff` and
  `SymplecticGeometry.isWeinsteinHomotopy_sub_const_iff`: adding a constant to the functions, or
  subtracting one, with the barrier shifted by the same constant.
* `SymplecticGeometry.IsWeinsteinHomotopy.inv_smul`: dividing the forms by a smooth, nowhere
  zero family of constants `κ t`, with the fields, functions and barriers unchanged.
* `SymplecticGeometry.IsWeinsteinHomotopy.fieldSection`: the field at each time, as a smooth
  section of the tangent bundle, jointly smooth in the time and the point
  (`SymplecticGeometry.IsWeinsteinHomotopy.contMDiff_fieldSection`).
* `SymplecticGeometry.IsWeinsteinHomotopy.exists_isRegularBarrier`: the functions of a Weinstein
  homotopy have a regular barrier.
* `SymplecticGeometry.IsWeinsteinHomotopy.refl`: the constant family of a Weinstein structure.
* `SymplecticGeometry.IsWeinsteinHomotopy.comp`: a Weinstein homotopy reparametrized by a smooth
  map `[0, 1] → [0, 1]`.
* `SymplecticGeometry.IsWeinsteinHomotopy.symm`: a Weinstein homotopy run backwards, by
  `unitInterval.symm`.
* `SymplecticGeometry.IsWeinsteinHomotopy.trans`: the concatenation
  `SymplecticGeometry.collaredConcat` of two Weinstein homotopies with regular barriers that agree
  at the seam.
* `SymplecticGeometry.IsWeinsteinHomotopy.pullback`: the pull-back of a Weinstein homotopy along a
  diffeomorphism.
* `SymplecticGeometry.IsWeinsteinHomotopy.pullback_diffeotopy`: the pull-back of a Weinstein
  homotopy along the time slices of a diffeotopy, and its case
  `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_diffeotopy` for a single Weinstein
  structure. On an open set that the diffeotopy fixes at every time, each time slice is the
  identity near each point (`TauCeti.Diffeotopy.timeSlice_eventuallyEq_id`), so there the
  pulled-back form and field agree with the original ones by
  `SmoothForm.mpullback_apply_eq_self_of_eventuallyEq_id` and
  `VectorField.mpullback_apply_eq_self_of_eventuallyEq_id`, as
  `TauCeti.Diffeotopy.mpullback_timeSlice_apply_of_mem` and
  `TauCeti.Diffeotopy.vectorField_mpullback_timeSlice_apply_of_mem` state.
* `SymplecticGeometry.IsWeinsteinHomotopy.trans_pullback_diffeotopy`: the concatenation of a
  Weinstein homotopy with the pull-back of its end along the time slices of the inverse of a
  diffeotopy, as in the last step of Cieliebak–Eliashberg's proof of Proposition 12.14, is a
  Weinstein homotopy; it stays fixed where the homotopy and the diffeotopy are, and keeps the
  regular values that every function of the homotopy has.
* `SymplecticGeometry.IsWeinsteinHomotopy.of_isCompact`: on a compact manifold, every smooth
  family of Weinstein structures is a Weinstein homotopy.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl`: a smooth family of
  Weinstein structures with the form fixed, whose functions change only on a closed
  set where their values stay bounded above, is a Weinstein homotopy; a time-independent barrier
  of regular values of the fixed function above that bound is one for the family.
* `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`: two Weinstein homotopies whose
  functions keep every regular value of a fixed proper generalized Morse function outside a set
  bounded above concatenate without given barriers, and keep that property; its barrier is the
  time-independent one above that set.
  `SymplecticGeometry.IsWeinsteinHomotopy.exists_fin_of_isRegularValue` glues finitely many such
  homotopies, by induction on their number, into one whose time slices are time slices of the
  pieces. `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem` is the case
  of two homotopies, each fixed off a set that its functions map into `S`, and keeps track of
  where the concatenation is fixed and of the values of its functions.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite`: Weinstein
  homotopies of `(ω, X, f)`, with the form fixed, each changing `(X, f)` only on one set of a
  locally finite family of compact sets `K i`, and changing `f` by at most a fixed constant, glue
  into one Weinstein homotopy, provided that the flow of `X` keeps each `K i` inside one of pairwise
  disjoint open sets `U i` for a unit of time. A fixed sequence of common regular values is
  its barrier.
  `SymplecticGeometry.IsWeinsteinStructure.exists_isOpen_pairwise_disjoint_window` gives such
  open sets around a set of critical points of `f₀`, inside windows of values that miss a given
  sequence of regular values tending to infinity.
* `SymplecticGeometry.AreWeinsteinHomotopic`: two Weinstein structures joined by a Weinstein
  homotopy, with `SymplecticGeometry.AreWeinsteinHomotopic.refl`, `.symm` and `.pullback` (along a
  diffeomorphism), and
  `SymplecticGeometry.IsWeinsteinHomotopy.areWeinsteinHomotopic_trans`: the start of one Weinstein
  homotopy and the end of the next are joined by their concatenation.
* `SymplecticGeometry.WeinsteinHomotopyFrom ω₀ X₀ f₀`: a Weinstein homotopy `(ωt, Xt, ft)` that
  starts at `(ω₀, X₀, f₀)`, the block of data that structures bundling such a homotopy extend,
  with the constant one `SymplecticGeometry.WeinsteinHomotopyFrom.refl`.

## Implementation notes

The gluing of infinitely many local Weinstein homotopies picks at each point the homotopy whose set
`K i` contains it, or the constant one. Since the `K i` are locally finite and pairwise disjoint,
each point has a neighbourhood that meets at most one of them, and there the glued family is one
of the given homotopies (`LocallyFinite.eventually_eq_or_exists_eventually_eq`). So smoothness,
the Liouville condition, the generalized Morse condition, the gradient-like condition and
regular values pass to the glued family, by
`SymplecticGeometry.IsWeinsteinStructure.of_forall_eventuallyEq` for each time and by germ
invariance. Completeness is not local; it is
`TauCeti.IsCompleteVectorField.of_eqOn_compl_iUnion`, which is why the integral curves of `X`
must stay in the `U i`. Properness and the lower bound follow from the uniform bound on the
changes of the functions.

The forms are a smooth family in the sense of `SymplecticGeometry.IsSmoothFamily`, over
`unitInterval` with the model `𝓡∂ 1`. The fields are jointly smooth as sections of the tangent
bundle along the projection `unitInterval × M → M`, in the form of the hypothesis of
`SymplecticGeometry.isSmoothFamily_interiorₗ`. The functions are jointly smooth on
`unitInterval × M`.

The functions `c k` are smooth on `[0, 1]`, with the model `𝓡∂ 1`, as Cieliebak and Eliashberg
ask, so that a statement that a Weinstein homotopy exists says as much as theirs. They ask for
`c k t → ∞` at each `t`; since the `c k` are continuous and increasing in `k`, the convergence
is then uniform, as `[0, 1]` is compact, and the predicate asks for the uniform form.

For a single Weinstein structure, there are regular values in each interval `(B + k, B + k + 1)`,
because a proper generalized Morse function has finitely many critical values in each compact
interval
(`SymplecticGeometry.IsGeneralizedMorse.exists_isRegularValue_mem_Ioo`). On a compact manifold the
functions `f t` are bounded above, uniformly in `t`, by some `B`, and the constants `B + k + 1` are
values outside their ranges, so they are regular values (`TauCeti.isRegularValue_of_notMem_range`).
The field pulled back along a diffeomorphism `Φ` is the image of `X t` under the tangent map of
`Φ⁻¹` (`Diffeomorph.tangentMap_symm_mk`), so it stays jointly smooth. Along a diffeotopy `Φ`, the
field at time `t` is the image of `X t` under the tangent map of the time slice of the inverse
diffeotopy, and these tangent maps are jointly smooth in `t` by Tau Ceti's
`ContMDiff.contMDiff_tangentMap_family`.

The concatenation `SymplecticGeometry.collaredConcat` follows Tau Ceti's
`TauCeti.Diffeotopy.IsHomotopy.trans`: each piece is reparametrized by `TauCeti.collaredFirstHalf`
or `TauCeti.collaredSecondHalf`, which are stationary near the seam, and the pieces glue smoothly
by `ContMDiff.glue_collaredHalves_left` (for the fields and the functions),
`ContMDiff.collaredConcat` (for the barriers) and
`SymplecticGeometry.IsSmoothFamily.glue_collaredHalves` (for the forms). Its values at `t = 0` and
`t = 1` are `SymplecticGeometry.collaredConcat_zero` and `collaredConcat_one`, so the glued barrier
can be glued again at the next seam.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.6, Definition 11.19 and the definition of Morse homotopies after it, Theorem 1.1, and the
  proof of Proposition 12.14
-/

public section

open Bundle Filter Set TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- A **regular barrier** of a family `f t`, `t ∈ [0, 1]`, of functions on `M` is a sequence of
smooth functions `c₀ < c₁ < ⋯` on `[0, 1]`, tending to infinity uniformly, with `c k t` a regular
value of `f t` for all `k` and `t`. The model `E` is explicit, since `f` does not determine it. -/
structure IsRegularBarrier (f : unitInterval → M → ℝ) (c : ℕ → unitInterval → ℝ) : Prop where
  /-- Each `c k` is smooth on `[0, 1]`. -/
  contMDiff (k : ℕ) : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) (c k)
  /-- At each time, the `c k` increase strictly with `k`. -/
  strictMono (t : unitInterval) : StrictMono fun k ↦ c k t
  /-- The `c k` tend to infinity, uniformly in time. -/
  eventually_le (C : ℝ) : ∀ᶠ k in atTop, ∀ t, C ≤ c k t
  /-- Each `c k t` is a regular value of `f t`. -/
  isRegularValue (k : ℕ) (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (c k t)

variable {f : unitInterval → M → ℝ}

/-- **A time-independent regular barrier.** A strictly increasing sequence `b` tending to
infinity, each of whose terms is a regular value of every `f t`, is a regular barrier
`fun k _ ↦ b k` of `f`. -/
theorem isRegularBarrier_const {b : ℕ → ℝ} (hb : StrictMono b)
    (hb' : Tendsto b atTop atTop) (hf : ∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (b k)) :
    IsRegularBarrier E f fun k _ ↦ b k where
  contMDiff _ := contMDiff_const
  strictMono _ := hb
  eventually_le C := (hb'.eventually_ge_atTop C).mono fun _ hk _ ↦ hk
  isRegularValue := hf

/-- **A regular barrier that moves linearly.** For strictly increasing sequences `b` and `b'`
tending to infinity, the levels `(1 - t) * b k + t * b' k`, moving at constant speed from `b k`
at time `0` to `b' k` at time `1`, form a regular barrier of `f` when each of them is a regular
value of `f t`. -/
theorem isRegularBarrier_one_sub_mul_add_mul {b b' : ℕ → ℝ} (hb : StrictMono b)
    (hb' : StrictMono b') (hbt : Tendsto b atTop atTop) (hbt' : Tendsto b' atTop atTop)
    (hf : ∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) ((1 - t) * b k + t * b' k)) :
    IsRegularBarrier E f fun k t ↦ (1 - t) * b k + t * b' k where
  contMDiff k := by
    have : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ ↦ (1 - s) * b k + s * b' k := by fun_prop
    exact this.comp_contMDiff contMDiff_subtypeVal_Icc
  strictMono t i j hij := by
    have ht₀ : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have ht₁ : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
    rcases ht₀.eq_or_lt with ht | ht
    · simpa [← ht] using hb hij
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hb hij).le ht₁)
        (mul_lt_mul_of_pos_left (hb' hij) ht)
  eventually_le C := by
    filter_upwards [hbt.eventually_ge_atTop C, hbt'.eventually_ge_atTop C] with k hk hk' t
    nlinarith [mul_le_mul_of_nonneg_left hk (unitInterval.one_sub_nonneg t),
      mul_le_mul_of_nonneg_left hk' (unitInterval.nonneg t)]
  isRegularValue := hf

/-- **Sliding barrier levels inside a window.** Let `v` be a strictly increasing sequence
tending to infinity, and `v'` a strictly increasing sequence such that `v' j = v j` when
`v j ∉ (r, u)`, and `v' j ∈ (r, u)` when `v j ∈ (r, u)`. If every value in `(r, u)` is a
regular value of every `f t`, and so is every `v j ∉ (r, u)`, then the levels
`(1 - t) * v j + t * v' j`, moving linearly from `v j` to `v' j`, form a regular barrier
of `f`. -/
theorem isRegularBarrier_slide {v v' : ℕ → ℝ} {r u : ℝ} (hv : StrictMono v)
    (hv' : StrictMono v') (hvt : Tendsto v atTop atTop)
    (hfix : ∀ j, v j ∉ Ioo r u → v' j = v j) (hmove : ∀ j, v j ∈ Ioo r u → v' j ∈ Ioo r u)
    (hf : ∀ t, ∀ y ∈ Ioo r u, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) y)
    (hfv : ∀ j t, v j ∉ Ioo r u → IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (v j)) :
    IsRegularBarrier E f fun j t ↦ (1 - t) * v j + t * v' j := by
  have hvt' : Tendsto v' atTop atTop := hvt.congr' <| by
    filter_upwards [hvt.eventually_ge_atTop u] with j hj
    exact (hfix j fun h ↦ (not_lt.2 hj) h.2).symm
  refine isRegularBarrier_one_sub_mul_add_mul hv hv' hvt hvt' fun j t ↦ ?_
  by_cases hj : v j ∈ Ioo r u
  · refine hf t _ ?_
    simpa only [smul_eq_mul] using convex_Ioo r u hj (hmove j hj) (unitInterval.one_sub_nonneg t)
      (unitInterval.nonneg t) (sub_add_cancel 1 (t : ℝ))
  · rw [hfix j hj, ← add_mul, sub_add_cancel, one_mul]
    exact hfv j t hj

namespace IsRegularBarrier

variable {c : ℕ → unitInterval → ℝ}

/-- **Reparametrizing a regular barrier.** Composing with a smooth map `φ : [0, 1] → [0, 1]`
turns a regular barrier of `f` into one of `t ↦ f (φ t)`. -/
protected theorem comp (hc : IsRegularBarrier E f c) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) (⊤ : ℕ∞) φ) :
    IsRegularBarrier E (fun t ↦ f (φ t)) fun k t ↦ c k (φ t) where
  contMDiff k := (hc.contMDiff k).comp hφ
  strictMono t := hc.strictMono (φ t)
  eventually_le C := by filter_upwards [hc.eventually_le C] with k hk t using hk _
  isRegularValue k t := hc.isRegularValue k (φ t)

/-- A regular barrier run backwards, by `unitInterval.symm`, is a regular barrier of the family
run backwards. -/
protected theorem symm (hc : IsRegularBarrier E f c) :
    IsRegularBarrier E (fun t ↦ f (unitInterval.symm t)) fun k t ↦ c k (unitInterval.symm t) :=
  hc.comp _ unitInterval.contMDiff_symm

/-- **Concatenation of regular barriers.** Regular barriers `c` of `f` and `c'` of `f'` that agree
at the seam, `c k 1 = c' k 0` for every `k`, concatenate to a regular barrier
`k ↦ collaredConcat (c k) (c' k)` of the concatenated family `collaredConcat f f'`. -/
protected theorem trans {f' : unitInterval → M → ℝ} {c' : ℕ → unitInterval → ℝ}
    (hc : IsRegularBarrier E f c) (hc' : IsRegularBarrier E f' c')
    (hcc' : ∀ k, c k 1 = c' k 0) :
    IsRegularBarrier E (collaredConcat f f') fun k ↦ collaredConcat (c k) (c' k) where
  contMDiff k := (hc.contMDiff k).collaredConcat (hc'.contMDiff k) (hcc' k) le_rfl
  strictMono t := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [hc.strictMono _, hc'.strictMono _]
  eventually_le C := by
    filter_upwards [hc.eventually_le C, hc'.eventually_le C] with k hk hk' t using
      collaredConcat_mem (s := Set.Ici C) hk hk' t
  isRegularValue k t := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [hc.isRegularValue k _, hc'.isRegularValue k _]

/-- **Pulling a regular barrier back along diffeomorphisms.** If `c` is a regular barrier of `f`
and `Ψ t : M' → M` is a `C^n` diffeomorphism for each `t`, with `n ≠ 0`, then `c` is a regular
barrier of `t ↦ f t ∘ Ψ t`. -/
protected theorem comp_diffeomorph (hc : IsRegularBarrier E f c) {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace E M'] {n : WithTop ℕ∞}
    (Ψ : unitInterval → M' ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hn : n ≠ 0) :
    IsRegularBarrier E (fun t ↦ f t ∘ Ψ t) c where
  contMDiff := hc.contMDiff
  strictMono := hc.strictMono
  eventually_le := hc.eventually_le
  isRegularValue k t := ((Ψ t).isRegularValue_comp_iff hn).2 (hc.isRegularValue k t)

/-- **Shifting a regular barrier.** If `c` is a regular barrier of `f`, then `c + a` is a regular
barrier of `f + a`, for a real constant `a`. -/
protected theorem add_const (hc : IsRegularBarrier E f c) (a : ℝ) :
    IsRegularBarrier E (fun t x ↦ f t x + a) fun k t ↦ c k t + a where
  contMDiff k := (hc.contMDiff k).add contMDiff_const
  strictMono t := (hc.strictMono t).add_const a
  eventually_le C := by
    filter_upwards [hc.eventually_le (C - a)] with k hk t using by linarith [hk t]
  isRegularValue k t := (isRegularValue_add_const_iff a).2 (by simpa using hc.isRegularValue k t)


/-- **Prepending levels to a regular barrier.** Let `c` be a regular barrier of `f`, and let
`v 0 < ⋯ < v (m - 1)` be levels below every `c 0 t`, each a regular value of every `f t`. Then
the levels `v 0, …, v (m - 1)`, constant in time, followed by `c 0, c 1, …`, form a regular
barrier of `f`. -/
protected theorem prepend (hc : IsRegularBarrier E f c) {v : ℕ → ℝ} {m : ℕ}
    (hv : StrictMonoOn v (Iio m)) (hvc : ∀ j < m, ∀ t, v j < c 0 t)
    (hf : ∀ j < m, ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (v j)) :
    IsRegularBarrier E f fun j t ↦ if j < m then v j else c (j - m) t where
  contMDiff j := by
    by_cases hj : j < m
    · simpa only [hj, ite_true] using contMDiff_const
    · simpa only [hj, ite_false] using hc.contMDiff (j - m)
  strictMono t := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    by_cases hj : j + 1 < m
    · simpa only [hj, show j < m by omega, ite_true] using hv (show j < m by omega) hj
        j.lt_succ_self
    · by_cases hj' : j < m
      · simpa only [hj, hj', ite_true, ite_false, show j + 1 - m = 0 by omega] using hvc j hj' t
      · simpa only [hj, hj', ite_false, show j + 1 - m = j - m + 1 by omega] using
          hc.strictMono t (j - m).lt_succ_self
  eventually_le C := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_le C)
    refine eventually_atTop.2 ⟨N + m, fun j hj t ↦ ?_⟩
    simpa only [show ¬j < m by omega, ite_false] using hN (j - m) (by omega) t
  isRegularValue j t := by
    by_cases hj : j < m
    · simpa only [hj, ite_true] using hf j hj t
    · simpa only [hj, ite_false] using hc.isRegularValue (j - m) t
end IsRegularBarrier

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

/-- A **Weinstein homotopy** on `M` is a family `t ↦ (ω t, X t, f t)`, `t ∈ [0, 1]`, of Weinstein
structures that depends smoothly on `(t, x) ∈ [0, 1] × M`, together with smooth functions
`c₀ < c₁ < ⋯` on `[0, 1]`, tending to infinity uniformly, with `c k t` a regular value of `f t`
for all `k` and `t` (a `SymplecticGeometry.IsRegularBarrier` of the functions). -/
structure IsWeinsteinHomotopy (ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
    (X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : unitInterval → M → ℝ) :
    Prop where
  /-- The forms are a smooth family. -/
  isSmoothFamily : IsSmoothFamily (𝓡∂ 1) ω
  /-- The fields are jointly smooth in the parameter and the point. -/
  contMDiff_field : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
    fun p : unitInterval × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M)
  /-- The functions are jointly smooth in the parameter and the point. -/
  contMDiff_function : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
    fun p : unitInterval × M ↦ f p.1 p.2
  /-- Each member of the family is a Weinstein structure. -/
  isWeinsteinStructure (t : unitInterval) : IsWeinsteinStructure (ω t) (X t) (f t)
  /-- The condition at infinity: the functions have a regular barrier. -/
  exists_isRegularBarrier : ∃ c : ℕ → unitInterval → ℝ, IsRegularBarrier E f c

variable {ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
  {X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The conditions of `SymplecticGeometry.IsWeinsteinHomotopy`, as a conjunction. -/
theorem isWeinsteinHomotopy_iff :
    IsWeinsteinHomotopy ω X f ↔
      IsSmoothFamily (𝓡∂ 1) ω ∧
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
        (fun p : unitInterval × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) (fun p : unitInterval × M ↦ f p.1 p.2) ∧
      (∀ t, IsWeinsteinStructure (ω t) (X t) (f t)) ∧
      ∃ c : ℕ → unitInterval → ℝ, IsRegularBarrier E f c :=
  ⟨fun h ↦ ⟨h.isSmoothFamily, h.contMDiff_field, h.contMDiff_function, h.isWeinsteinStructure,
      h.exists_isRegularBarrier⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- **Adding a constant to the functions.** For a real constant `c`,
`t ↦ (ω t, X t, f t + c)` is a Weinstein homotopy exactly when `t ↦ (ω t, X t, f t)` is one. A
regular barrier `b` of `f` gives the regular barrier `b + c` of `f + c`
(`SymplecticGeometry.IsRegularBarrier.add_const`). -/
@[simp]
theorem isWeinsteinHomotopy_add_const_iff (c : ℝ) :
    IsWeinsteinHomotopy ω X (fun t x ↦ f t x + c) ↔ IsWeinsteinHomotopy ω X f := by
  have key {g : unitInterval → M → ℝ} (a : ℝ) (h : IsWeinsteinHomotopy ω X g) :
      IsWeinsteinHomotopy ω X (fun t x ↦ g t x + a) := by
    obtain ⟨b, hb⟩ := h.exists_isRegularBarrier
    exact ⟨h.isSmoothFamily, h.contMDiff_field, h.contMDiff_function.add contMDiff_const,
      fun t ↦ (isWeinsteinStructure_add_const_iff a).2 (h.isWeinsteinStructure t),
      ⟨_, hb.add_const a⟩⟩
  exact ⟨fun h ↦ by simpa using key (-c) h, key c⟩

/-- For a real constant `c`, `t ↦ (ω t, X t, f t - c)` is a Weinstein homotopy exactly when
`t ↦ (ω t, X t, f t)` is one. -/
@[simp]
theorem isWeinsteinHomotopy_sub_const_iff (c : ℝ) :
    IsWeinsteinHomotopy ω X (fun t x ↦ f t x - c) ↔ IsWeinsteinHomotopy ω X f := by
  simp only [sub_eq_add_neg, isWeinsteinHomotopy_add_const_iff]

/-- **Dividing the forms by a family of constants.** If `t ↦ (ω t, X t, f t)` is a Weinstein
homotopy and `κ : [0, 1] → ℝ` is smooth and nowhere zero, then `t ↦ ((κ t)⁻¹ • ω t, X t, f t)`
is a Weinstein homotopy, with the same fields and functions, and so with the same regular
barriers. Each member is a Weinstein structure by
`SymplecticGeometry.IsWeinsteinStructure.smul`. -/
theorem IsWeinsteinHomotopy.inv_smul (h : IsWeinsteinHomotopy ω X f) {κ : unitInterval → ℝ}
    (hκ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ) (hκ₀ : ∀ t, κ t ≠ 0) :
    IsWeinsteinHomotopy (fun t ↦ (κ t)⁻¹ • ω t) X f :=
  ⟨h.isSmoothFamily.fun_smul (hκ.inv₀ hκ₀), h.contMDiff_field, h.contMDiff_function,
    fun t ↦ (h.isWeinsteinStructure t).smul (inv_ne_zero (hκ₀ t)), h.exists_isRegularBarrier⟩

namespace IsWeinsteinHomotopy

/-- The field `X t` at time `t` of a Weinstein homotopy `(ω, X, f)`, as a smooth section of the
tangent bundle. -/
def fieldSection (hH : IsWeinsteinHomotopy ω X f) (t : unitInterval) :
    Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
  (hH.isWeinsteinStructure t).fieldSection

@[simp]
theorem coe_fieldSection (hH : IsWeinsteinHomotopy ω X f) (t : unitInterval) :
    ⇑(hH.fieldSection t) = X t := by
  rw [fieldSection, IsWeinsteinStructure.coe_fieldSection]

/-- At each time `t`, the interior product `ι_{X t} ω t` of a Weinstein homotopy `(ω, X, f)`,
a smooth one-form, is a primitive of `ω t`. -/
theorem mextDerivₗ_interiorₗ_fieldSection (hH : IsWeinsteinHomotopy ω X f) (t : unitInterval) :
    mextDerivₗ 𝓘(ℝ, E) 1 ((ω t).interiorₗ (hH.fieldSection t)) = ω t := by
  rw [fieldSection]
  exact (hH.isWeinsteinStructure t).mextDerivₗ_interiorₗ_fieldSection

/-- The fields of a Weinstein homotopy, as smooth sections, are jointly smooth in the time and
the point. -/
theorem contMDiff_fieldSection (hH : IsWeinsteinHomotopy ω X f) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (⟨p.2, hH.fieldSection p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  simpa only [coe_fieldSection] using hH.contMDiff_field

/-- **The constant Weinstein homotopy.** The constant family of a Weinstein structure is a
Weinstein homotopy. -/
protected theorem refl {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure ω X f) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X) (fun _ ↦ f) := by
  obtain ⟨b, hb, hb', -, hreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_gt hW.isProperMap 0
  exact ⟨isSmoothFamily_const ω, hW.contMDiff_field.comp contMDiff_snd,
    hW.isGeneralizedMorse.contMDiff.comp contMDiff_snd, fun _ ↦ hW,
    ⟨_, isRegularBarrier_const hb hb' fun k _ ↦ hreg k⟩⟩

/-- **Reparametrizing a Weinstein homotopy.** Composing the parameter of a Weinstein homotopy with
a smooth map `φ : [0, 1] → [0, 1]` gives a Weinstein homotopy. -/
protected theorem comp (h : IsWeinsteinHomotopy ω X f) (φ : unitInterval → unitInterval)
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) (⊤ : ℕ∞) φ) :
    IsWeinsteinHomotopy (fun t ↦ ω (φ t)) (fun t ↦ X (φ t)) (fun t ↦ f (φ t)) := by
  obtain ⟨c, hc⟩ := h.exists_isRegularBarrier
  have hσ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (φ p.1, p.2) :=
    (hφ.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨h.isSmoothFamily.comp φ hφ, h.contMDiff_field.comp hσ,
    h.contMDiff_function.comp hσ, fun t ↦ h.isWeinsteinStructure _, ⟨_, hc.comp φ hφ⟩⟩

/-- **A Weinstein homotopy run backwards** is a Weinstein homotopy: reparametrize the family by
`t ↦ 1 - t`. -/
protected theorem symm (h : IsWeinsteinHomotopy ω X f) :
    IsWeinsteinHomotopy (fun t ↦ ω (unitInterval.symm t)) (fun t ↦ X (unitInterval.symm t))
      (fun t ↦ f (unitInterval.symm t)) :=
  h.comp _ unitInterval.contMDiff_symm

/-- **Concatenation of Weinstein homotopies.** Two Weinstein homotopies, the second starting where
the first ends, concatenate to a Weinstein homotopy `t ↦ (collaredConcat ω ω' t,
collaredConcat X X' t, collaredConcat f f' t)`, provided that the two families have regular
barriers `c` and `c'` that agree at the seam, `c k 1 = c' k 0` for every `k`. The concatenated
barrier is `SymplecticGeometry.IsRegularBarrier.trans`. -/
protected theorem trans {ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f' : unitInterval → M → ℝ}
    (h : IsWeinsteinHomotopy ω X f) (h' : IsWeinsteinHomotopy ω' X' f')
    (hω : ω 1 = ω' 0) (hX : X 1 = X' 0) (hf : f 1 = f' 0) {c c' : ℕ → unitInterval → ℝ}
    (hc : IsRegularBarrier E f c) (hc' : IsRegularBarrier E f' c')
    (hcc' : ∀ k, c k 1 = c' k 0) :
    IsWeinsteinHomotopy (collaredConcat ω ω') (collaredConcat X X') (collaredConcat f f') where
  isSmoothFamily := h.isSmoothFamily.glue_collaredHalves h'.isSmoothFamily hω
  contMDiff_field := by
    refine (h.contMDiff_field.glue_collaredHalves_left h'.contMDiff_field
      (fun x ↦ by rw [hX]) le_rfl).congr fun p ↦ ?_
    exact apply_collaredConcat (fun Y ↦ (⟨p.2, Y p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) X X'
      p.1
  contMDiff_function := by
    refine (h.contMDiff_function.glue_collaredHalves_left h'.contMDiff_function
      (fun x ↦ by rw [hf]) le_rfl).congr fun p ↦ ?_
    exact apply_collaredConcat (fun g ↦ g p.2) f f' p.1
  isWeinsteinStructure t := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [h.isWeinsteinStructure _, h'.isWeinsteinStructure _]
  exists_isRegularBarrier := ⟨_, hc.trans hc' hcc'⟩

/-- **Weinstein homotopies pull back along diffeomorphisms.** If `t ↦ (ω t, X t, f t)` is a
Weinstein homotopy on `M` and `Φ : M' → M` is a diffeomorphism, then the family of pulled-back
Weinstein structures `t ↦ (Φ^* ω t, Φ^* X t, f t ∘ Φ)` is a Weinstein homotopy on `M'`. -/
theorem pullback (h : IsWeinsteinHomotopy ω X f) {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M']
    (Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M' M (⊤ : ℕ∞)) :
    IsWeinsteinHomotopy (fun t ↦ SmoothForm.mpullback Φ Φ.contMDiff (ω t))
      (fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (X t)) (fun t ↦ f t ∘ Φ) := by
  obtain ⟨c, hc⟩ := h.exists_isRegularBarrier
  have hΦ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
      fun p : unitInterval × M' ↦ (p.1, Φ p.2) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  -- The pulled-back field is the image of `X t` under the tangent map of `Φ⁻¹`.
  have hfield : (fun p : unitInterval × M' ↦ (⟨p.2, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ
      (X p.1) p.2⟩ : TangentBundle 𝓘(ℝ, E) M')) =
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm ∘
        fun p : unitInterval × M' ↦ (⟨Φ p.2, X p.1 (Φ p.2)⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    funext fun p ↦ by
      rw [Function.comp_apply,Φ.tangentMap_symm_mk (by simp), VectorField.mpullback_apply]
  refine ⟨h.isSmoothFamily.mpullback Φ Φ.contMDiff, ?_, h.contMDiff_function.comp hΦ,
    fun t ↦ (h.isWeinsteinStructure t).pullback Φ, ⟨c, hc.comp_diffeomorph (fun _ ↦ Φ) (by simp)⟩⟩
  rw [hfield]
  exact (Φ.symm.contMDiff.contMDiff_tangentMap le_rfl).comp (h.contMDiff_field.comp hΦ)

/-- **Weinstein homotopies pull back along diffeotopies.** If `t ↦ (ω t, X t, f t)` is a
Weinstein homotopy on `M` and `Φ` is a smooth diffeotopy of `M`, with time slices `Φ_t`, then
`t ↦ (Φ_t^* ω t, Φ_t^* X t, f t ∘ Φ_t)` is a Weinstein homotopy. A regular barrier of `f` is one
of `t ↦ f t ∘ Φ_t` by `SymplecticGeometry.IsRegularBarrier.comp_diffeomorph`. -/
theorem pullback_diffeotopy (h : IsWeinsteinHomotopy ω X f)
    (Φ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M) :
    IsWeinsteinHomotopy
      (fun t ↦ SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff (ω t))
      (fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) (X t))
      (fun t ↦ f t ∘ Φ.timeSlice t) := by
  obtain ⟨c, hc⟩ := h.exists_isRegularBarrier
  have hΦ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (p.1, Φ p) :=
    contMDiff_fst.prodMk Φ.contMDiff
  -- The forms: pull the family back along the jointly smooth map `Φ`.
  have hω : IsSmoothFamily (𝓡∂ 1)
      fun t ↦ SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff (ω t) := by
    convert h.isSmoothFamily.mpullback_family Φ.contMDiff using 2 with t
    exact SmoothForm.mpullback_congr _ _ (funext (Φ.timeSlice_apply t)) (ω t)
  -- The field at time `t` is the image of `X t` under the tangent map of `Φ_t⁻¹`, a slice of the
  -- jointly smooth inverse diffeotopy.
  have hfield : (fun p : unitInterval × M ↦ (⟨p.2, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Φ.timeSlice p.1) (X p.1) p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) =
      (fun q : unitInterval × TangentBundle 𝓘(ℝ, E) M ↦
        tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.symm.timeSlice q.1) q.2) ∘
        fun p : unitInterval × M ↦ (p.1, (⟨Φ p, X p.1 (Φ p)⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    funext fun p ↦ by
      rw [Function.comp_apply, Φ.timeSlice_symm, ← Φ.timeSlice_apply,
        (Φ.timeSlice p.1).tangentMap_symm_mk (by simp), VectorField.mpullback_apply]
  refine ⟨hω, ?_, (h.contMDiff_function.comp hΦ).congr fun p ↦ by simp,
    fun t ↦ (h.isWeinsteinStructure t).pullback (Φ.timeSlice t),
    ⟨c, hc.comp_diffeomorph Φ.timeSlice (by simp)⟩⟩
  rw [hfield]
  have hsymm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (Function.uncurry fun t ↦ Φ.symm.timeSlice t) :=
    Φ.symm.contMDiff.congr fun p ↦ Φ.symm.timeSlice_apply p.1 p.2
  exact (hsymm.contMDiff_tangentMap_family (by simp)).comp
    (contMDiff_fst.prodMk (h.contMDiff_field.comp hΦ))

end IsWeinsteinHomotopy

/-- **Pulling a Weinstein structure back along a diffeotopy.** If `(ω, X, f)` is a Weinstein
structure on `M` and `Φ` is a smooth diffeotopy of `M`, with time slices `Φ_t`, then the family
`t ↦ (Φ_t^* ω, Φ_t^* X, f ∘ Φ_t)` is a Weinstein homotopy: the case of the constant homotopy in
`SymplecticGeometry.IsWeinsteinHomotopy.pullback_diffeotopy`. -/
theorem IsWeinsteinStructure.isWeinsteinHomotopy_diffeotopy {ω : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} (hW : IsWeinsteinStructure ω X f)
    (Φ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M) :
    IsWeinsteinHomotopy
      (fun t ↦ SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff ω)
      (fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X)
      (fun t ↦ f ∘ Φ.timeSlice t) :=
  (IsWeinsteinHomotopy.refl hW).pullback_diffeotopy Φ

/-- **Continuing a Weinstein homotopy by a diffeotopy.** Let `t ↦ (ω t, X t, f t)` be a Weinstein
homotopy and `χ` a smooth diffeotopy of `M` that fixes every point of an open set `W` at every
time. Then the concatenation (`SymplecticGeometry.collaredConcat`) of `(ω, X, f)` with the family
`t ↦ (χ_t⁻¹^* ω 1, χ_t⁻¹^* X 1, f 1 ∘ χ_t⁻¹)`, the pull-back of its end along the time slices of
the inverse diffeotopy, is a Weinstein homotopy. Moreover:
* at each point of `W` at which `(ω, X, f)` keeps its value at every time, the concatenation keeps
  that value at every time;
* a value that is regular for every `f s` is regular for every function of the concatenation. -/
theorem IsWeinsteinHomotopy.trans_pullback_diffeotopy (h : IsWeinsteinHomotopy ω X f)
    (χ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M) {W : Set M} (hW : IsOpen W)
    (hχW : ∀ t, ∀ x ∈ W, χ (t, x) = x) :
    IsWeinsteinHomotopy
        (collaredConcat ω fun t ↦
          SmoothForm.mpullback (χ.symm.timeSlice t) (χ.symm.timeSlice t).contMDiff (ω 1))
        (collaredConcat X fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.symm.timeSlice t) (X 1))
        (collaredConcat f fun t ↦ f 1 ∘ χ.symm.timeSlice t) ∧
      (∀ x ∈ W, (∀ s, (ω s).val x = (ω 0).val x ∧ X s x = X 0 x ∧ f s x = f 0 x) →
        ∀ t, (collaredConcat ω (fun t ↦
              SmoothForm.mpullback (χ.symm.timeSlice t) (χ.symm.timeSlice t).contMDiff (ω 1))
              t).val x = (ω 0).val x ∧
          collaredConcat X (fun t ↦
              VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.symm.timeSlice t) (X 1)) t x = X 0 x ∧
          collaredConcat f (fun t ↦ f 1 ∘ χ.symm.timeSlice t) t x = f 0 x) ∧
      ∀ c, (∀ s, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f s) c) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (collaredConcat f (fun t ↦ f 1 ∘ χ.symm.timeSlice t) t)
          c := by
  obtain ⟨c, hc⟩ := h.exists_isRegularBarrier
  -- The inverse diffeotopy also fixes `W`.
  have hχW' : ∀ t, ∀ y ∈ W, χ.symm (t, y) = y :=
    fun t y hy ↦ (χ.symm_apply_eq_self_iff).2 (hχW t y hy)
  refine ⟨h.trans ((h.isWeinsteinStructure 1).isWeinsteinHomotopy_diffeotopy χ.symm)
    (by simp) (by simp) (by simp) hc
    ((hc.comp (fun _ ↦ 1) contMDiff_const).comp_diffeomorph χ.symm.timeSlice (by simp))
    fun _ ↦ rfl, fun x hx hfix t ↦ ?_, fun a ha t ↦ ?_⟩
  · simp only [collaredConcat_def]
    split_ifs
    · exact hfix _
    · rw [Diffeotopy.mpullback_timeSlice_apply_of_mem hW hχW' _ _ hx,
        Diffeotopy.vectorField_mpullback_timeSlice_apply_of_mem hW hχW' _ _ hx,
        Function.comp_apply, (Diffeotopy.timeSlice_eventuallyEq_id hW (hχW' _) hx).eq_of_nhds]
      exact hfix 1
  · exact collaredConcat_mem (s := {g | IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g a}) ha
      (fun s ↦ ((χ.symm.timeSlice s).isRegularValue_comp_iff (by simp)).2 (ha 1)) t

namespace IsWeinsteinHomotopy

/-- **Weinstein homotopies on a compact manifold.** On a compact manifold, a family of Weinstein
structures whose forms, fields and functions depend smoothly on the parameter and the point is a
Weinstein homotopy: the condition at infinity holds automatically. -/
theorem of_isCompact [CompactSpace M] (hω : IsSmoothFamily (𝓡∂ 1) ω)
    (hX : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hf : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦ f p.1 p.2)
    (hW : ∀ t, IsWeinsteinStructure (ω t) (X t) (f t)) : IsWeinsteinHomotopy ω X f := by
  -- A bound `B` for all the functions; the levels `B + k + 1` are empty.
  obtain ⟨B, hB⟩ := (isCompact_range hf.continuous).bddAbove
  have hlt (k : ℕ) (t : unitInterval) (x : M) : f t x < B + k + 1 := by
    have := hB (mem_range_self (t, x))
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    dsimp only at *
    linarith
  exact ⟨hω, hX, hf, hW, ⟨_, isRegularBarrier_const (b := fun k : ℕ ↦ B + k + 1)
    (strictMono_nat_of_lt_succ fun k ↦ by push_cast; linarith)
    (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ B tendsto_natCast_atTop_atTop))
    fun k t ↦ isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hlt k t x).ne hx⟩⟩

end IsWeinsteinHomotopy

/-- **Changing the field, and the function on a closed set, of a Weinstein structure.** Let
`(ω, X, f)` be a Weinstein structure, and `Y t` and `G t`, `t ∈ [0, 1]`, families of fields and of
functions, each jointly smooth in `t` and the point, such that each `(ω, Y t, G t)` is a Weinstein
structure and each `G t` equals `f` off a closed set `C`. If the values of every `G t` on `C` lie
in a set `S` that is bounded above, then `(ω, Y t, G t)` is a Weinstein homotopy with the form
fixed, and every regular value of `f` outside `S` is a regular value of every `G t`. -/
theorem IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl {ω : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} (hW : IsWeinsteinStructure ω X f)
    {Y : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {G : unitInterval → M → ℝ}
    (hY : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hG : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦ G p.1 p.2)
    (hWG : ∀ t, IsWeinsteinStructure ω (Y t) (G t)) {C : Set M} (hC : IsClosed C)
    (hGC : ∀ t, EqOn (G t) f Cᶜ) {S : Set ℝ} (hS : BddAbove S) (hGS : ∀ t, G t '' C ⊆ S) :
    IsWeinsteinHomotopy (fun _ ↦ ω) Y G ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ S →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G t) c := by
  have hreg (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) (hcS : c ∉ S) (t : unitInterval) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G t) c :=
    hc.of_eqOn_compl hC (hGC t) fun h ↦ hcS (hGS t h)
  -- A time-independent barrier of regular values of `f` above `S`.
  obtain ⟨b, hb, hb', hbS, hbreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_notMem hW.isProperMap hS
  exact ⟨⟨isSmoothFamily_const ω, hY, hG, hWG,
    ⟨_, isRegularBarrier_const hb hb' fun k ↦ hreg _ (hbreg k) (hbS k)⟩⟩, hreg⟩

section FixedBarrier

variable {f₀ : M → ℝ} {S : Set ℝ}

/-- **Concatenation at the barriers of a fixed function.** Let `f₀` be a proper generalized
Morse function and `S ⊆ ℝ` a set bounded above. Two Weinstein homotopies, the second starting
where the first ends, such that every regular value of `f₀` outside `S` is a regular value of each
of their functions, concatenate to a Weinstein homotopy
`t ↦ (collaredConcat ω ω' t, collaredConcat X X' t, collaredConcat f f' t)`, and every regular
value of `f₀` outside `S` is a regular value of each of its functions. -/
theorem IsWeinsteinHomotopy.trans_of_isRegularValue
    {ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f' : unitInterval → M → ℝ}
    (h : IsWeinsteinHomotopy ω X f) (h' : IsWeinsteinHomotopy ω' X' f')
    (hω : ω 1 = ω' 0) (hX : X 1 = X' 0) (hf : f 1 = f' 0) (hf₀ : IsGeneralizedMorse E f₀)
    (hp : IsProperMap f₀) (hS : BddAbove S)
    (hreg : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ c → c ∉ S →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) c)
    (hreg' : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ c → c ∉ S →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f' t) c) :
    IsWeinsteinHomotopy (collaredConcat ω ω') (collaredConcat X X') (collaredConcat f f') ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ c → c ∉ S →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (collaredConcat f f' t) c := by
  -- A time-independent barrier of regular values of `f₀` above `S` serves both halves.
  obtain ⟨b, hb, hb', hbS, hbreg⟩ := hf₀.exists_strictMono_isRegularValue_notMem hp hS
  refine ⟨h.trans h' hω hX hf (isRegularBarrier_const hb hb' fun k ↦ hreg _ (hbreg k) (hbS k))
    (isRegularBarrier_const hb hb' fun k ↦ hreg' _ (hbreg k) (hbS k)) fun _ ↦ rfl,
    fun c hc hcS t ↦ ?_⟩
  exact collaredConcat_mem (s := {g | IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g c}) (hreg c hc hcS)
    (hreg' c hc hcS) t

/-- **Concatenation of two Weinstein homotopies fixed off given sets.** Let `t ↦ (ω t, X t, f t)`
and `t ↦ (ω' t, X' t, f' t)` be Weinstein homotopies, the second starting where the first ends,
the first equal to its start off a set `C` and the second off a set `K`. Let `S ⊆ ℝ` be bounded
above, with every `f t` mapping `C`, and every `f' t` mapping `K`, into `S`, and every regular
value of `f 0` outside `S` a regular value of every `f t` and every `f' t`.

Then the concatenation
`t ↦ (collaredConcat ω ω' t, collaredConcat X X' t, collaredConcat f f' t)` is a Weinstein
homotopy; each of its time slices is `(ω s, X s, f s)` or `(ω' s, X' s, f' s)` for some `s`; at
every time it equals `(ω 0, X 0, f 0)` off `C ∪ K`; each of its functions maps `C ∪ K` into `S`;
and every regular value of `f 0` outside `S` is a regular value of each of its functions. -/
theorem IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem
    {ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f' : unitInterval → M → ℝ}
    {C K : Set M} (h : IsWeinsteinHomotopy ω X f) (h' : IsWeinsteinHomotopy ω' X' f')
    (hω : ω 1 = ω' 0) (hX : X 1 = X' 0) (hf : f 1 = f' 0) (hS : BddAbove S)
    (hC : ∀ t, ∀ x ∉ C, (ω t).val x = (ω 0).val x ∧ X t x = X 0 x ∧ f t x = f 0 x)
    (hK : ∀ t, ∀ x ∉ K, (ω' t).val x = (ω' 0).val x ∧ X' t x = X' 0 x ∧ f' t x = f' 0 x)
    (hCS : ∀ t, f t '' C ⊆ S) (hKS : ∀ t, f' t '' K ⊆ S)
    (hreg : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f 0) c → c ∉ S →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) c)
    (hreg' : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f 0) c → c ∉ S →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f' t) c) :
    IsWeinsteinHomotopy (collaredConcat ω ω') (collaredConcat X X') (collaredConcat f f') ∧
      (∀ t, (∃ s, collaredConcat ω ω' t = ω s ∧ collaredConcat X X' t = X s ∧
          collaredConcat f f' t = f s) ∨
        ∃ s, collaredConcat ω ω' t = ω' s ∧ collaredConcat X X' t = X' s ∧
          collaredConcat f f' t = f' s) ∧
      (∀ t, ∀ x ∉ C ∪ K, (collaredConcat ω ω' t).val x = (ω 0).val x ∧
        collaredConcat X X' t x = X 0 x ∧ collaredConcat f f' t x = f 0 x) ∧
      (∀ t, collaredConcat f f' t '' (C ∪ K) ⊆ S) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f 0) c → c ∉ S →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (collaredConcat f f' t) c := by
  have hW := h.isWeinsteinStructure 0
  obtain ⟨hH, hHreg⟩ := h.trans_of_isRegularValue h' hω hX hf hW.isGeneralizedMorse
    hW.isProperMap hS hreg hreg'
  -- Each time slice of the concatenation is one of the first or of the second homotopy.
  have hsl (t : unitInterval) : (∃ s, collaredConcat ω ω' t = ω s ∧
      collaredConcat X X' t = X s ∧ collaredConcat f f' t = f s) ∨
      ∃ s, collaredConcat ω ω' t = ω' s ∧ collaredConcat X X' t = X' s ∧
        collaredConcat f f' t = f' s := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [.inl ⟨_, rfl, rfl, rfl⟩, .inr ⟨_, rfl, rfl, rfl⟩]
  refine ⟨hH, hsl, fun t x hx ↦ ?_, fun t ↦ ?_, hHreg⟩
  · rw [mem_union, not_or] at hx
    obtain ⟨s, h₁, h₂, h₃⟩ | ⟨s, h₁, h₂, h₃⟩ := hsl t <;> rw [h₁, h₂, h₃]
    · exact hC s x hx.1
    · obtain ⟨hKω, hKX, hKf⟩ := hK s x hx.2
      rw [hKω, hKX, hKf, ← hω, ← hX, ← hf]
      exact hC 1 x hx.1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, -, -, h₃⟩ | ⟨s, -, -, h₃⟩ := hsl t <;> rw [h₃]
    · by_cases hxC : x ∈ C
      · exact hCS s ⟨x, hxC, rfl⟩
      · rw [(hC s x hxC).2.2, ← (hC 1 x hxC).2.2, hf]
        exact hKS 0 ⟨x, hx.resolve_left hxC, rfl⟩
    · by_cases hxK : x ∈ K
      · exact hKS s ⟨x, hxK, rfl⟩
      · rw [(hK s x hxK).2.2, ← hf]
        exact hCS 1 ⟨x, hx.resolve_right hxK, rfl⟩

/-- **Gluing finitely many Weinstein homotopies at the barriers of a fixed function.** Let
`f₀` be a proper generalized Morse function and `S ⊆ ℝ` a set bounded above. Let
`(ω i, X i, f i)`, `i = 0, …, N`, be Weinstein homotopies, each starting where the previous one
ends, such that every regular value of `f₀` outside `S` is a regular value of each of their
functions. Then there is a Weinstein homotopy `(ω', X', f')` starting at the start of the first and
ending at the end of the last, such that every regular value of `f₀` outside `S` is a regular value
of each `f' t`, and each of whose time slices is a time slice of one of the given homotopies: for
each `t` there are `i` and `s` with `(ω' t, X' t, f' t) = (ω i s, X i s, f i s)`. -/
theorem IsWeinsteinHomotopy.exists_fin_of_isRegularValue {N : ℕ}
    {ω : Fin (N + 1) → unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X : Fin (N + 1) → unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : Fin (N + 1) → unitInterval → M → ℝ} (h : ∀ i, IsWeinsteinHomotopy (ω i) (X i) (f i))
    (hω : ∀ i : Fin N, ω i.castSucc 1 = ω i.succ 0) (hX : ∀ i : Fin N, X i.castSucc 1 = X i.succ 0)
    (hf : ∀ i : Fin N, f i.castSucc 1 = f i.succ 0) (hf₀ : IsGeneralizedMorse E f₀)
    (hp : IsProperMap f₀) (hS : BddAbove S)
    (hreg : ∀ i c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ c → c ∉ S →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f i t) c) :
    ∃ (ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (f' : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ω' X' f' ∧ ω' 0 = ω 0 0 ∧ X' 0 = X 0 0 ∧ f' 0 = f 0 0 ∧
        ω' 1 = ω (Fin.last N) 1 ∧ X' 1 = X (Fin.last N) 1 ∧ f' 1 = f (Fin.last N) 1 ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ c → c ∉ S →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f' t) c) ∧
        ∀ t, ∃ i s, ω' t = ω i s ∧ X' t = X i s ∧ f' t = f i s := by
  induction N with
  | zero =>
    exact ⟨ω 0, X 0, f 0, h 0, rfl, rfl, rfl, rfl, rfl, rfl, hreg 0,
      fun t ↦ ⟨0, t, rfl, rfl, rfl⟩⟩
  | succ N ih =>
    -- Glue the first `N + 1` homotopies, then the last one.
    obtain ⟨ω', X', f', h', h0ω, h0X, h0f, h1ω, h1X, h1f, hreg', hsl⟩ :=
      ih (ω := fun i ↦ ω i.castSucc) (X := fun i ↦ X i.castSucc) (f := fun i ↦ f i.castSucc)
        (fun i ↦ h _) (fun i ↦ by simpa only [Fin.succ_castSucc] using hω i.castSucc)
        (fun i ↦ by simpa only [Fin.succ_castSucc] using hX i.castSucc)
        (fun i ↦ by simpa only [Fin.succ_castSucc] using hf i.castSucc) (fun i ↦ hreg _)
    obtain ⟨hH, hHreg⟩ := h'.trans_of_isRegularValue (h (Fin.last (N + 1)))
      (h1ω.trans (Fin.succ_last N ▸ hω (Fin.last N)))
      (h1X.trans (Fin.succ_last N ▸ hX (Fin.last N)))
      (h1f.trans (Fin.succ_last N ▸ hf (Fin.last N))) hf₀ hp hS hreg' (hreg _)
    refine ⟨_, _, _, hH, ?_, ?_, ?_, collaredConcat_one _ _, collaredConcat_one _ _,
      collaredConcat_one _ _, hHreg, fun t ↦ ?_⟩
    · rw [collaredConcat_zero, h0ω, Fin.castSucc_zero]
    · rw [collaredConcat_zero, h0X, Fin.castSucc_zero]
    · rw [collaredConcat_zero, h0f, Fin.castSucc_zero]
    · simp only [collaredConcat_def]
      split_ifs
      · obtain ⟨i, s, hi⟩ := hsl (collaredFirstHalf le_rfl t)
        exact ⟨i.castSucc, s, hi⟩
      · exact ⟨Fin.last _, _, rfl, rfl, rfl⟩

end FixedBarrier

/-- Two Weinstein structures `(ω₀, X₀, f₀)` and `(ω₁, X₁, f₁)` on `M` are **Weinstein homotopic**
when one Weinstein homotopy `t ↦ (ω t, X t, f t)` joins them: it is `(ω₀, X₀, f₀)` at `t = 0` and
`(ω₁, X₁, f₁)` at `t = 1`. -/
def AreWeinsteinHomotopic (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (f₀ : M → ℝ) (ω₁ : SmoothTwoForm 𝓘(ℝ, E) M) (X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (f₁ : M → ℝ) : Prop :=
  ∃ (ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
    (X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : unitInterval → M → ℝ),
    IsWeinsteinHomotopy ω X f ∧ ω 0 = ω₀ ∧ X 0 = X₀ ∧ f 0 = f₀ ∧ ω 1 = ω₁ ∧ X 1 = X₁ ∧ f 1 = f₁

section AreWeinsteinHomotopic

variable {ω₀ ω₁ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ f₁ : M → ℝ}

/-- The defining property of `SymplecticGeometry.AreWeinsteinHomotopic`. -/
theorem areWeinsteinHomotopic_def :
    AreWeinsteinHomotopic ω₀ X₀ f₀ ω₁ X₁ f₁ ↔
      ∃ (ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : unitInterval → M → ℝ),
        IsWeinsteinHomotopy ω X f ∧ ω 0 = ω₀ ∧ X 0 = X₀ ∧ f 0 = f₀ ∧ ω 1 = ω₁ ∧ X 1 = X₁ ∧
          f 1 = f₁ :=
  Iff.rfl

/-- A Weinstein homotopy joins its structures at `t = 0` and at `t = 1`. -/
theorem IsWeinsteinHomotopy.areWeinsteinHomotopic (h : IsWeinsteinHomotopy ω X f) :
    AreWeinsteinHomotopic (ω 0) (X 0) (f 0) (ω 1) (X 1) (f 1) :=
  ⟨ω, X, f, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A Weinstein structure is Weinstein homotopic to itself, by the constant homotopy. -/
protected theorem AreWeinsteinHomotopic.refl (hW : IsWeinsteinStructure ω₀ X₀ f₀) :
    AreWeinsteinHomotopic ω₀ X₀ f₀ ω₀ X₀ f₀ :=
  (IsWeinsteinHomotopy.refl hW).areWeinsteinHomotopic

/-- Being Weinstein homotopic is symmetric: run the homotopy backwards. -/
protected theorem AreWeinsteinHomotopic.symm (h : AreWeinsteinHomotopic ω₀ X₀ f₀ ω₁ X₁ f₁) :
    AreWeinsteinHomotopic ω₁ X₁ f₁ ω₀ X₀ f₀ := by
  obtain ⟨ω, X, f, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simpa only [unitInterval.symm_zero, unitInterval.symm_one] using h.symm.areWeinsteinHomotopic

/-- Being Weinstein homotopic is preserved by pull-back along a diffeomorphism `Φ : M' → M`: if
`(ω₀, X₀, f₀)` and `(ω₁, X₁, f₁)` are Weinstein homotopic on `M`, then so are
`(Φ^* ω₀, Φ^* X₀, f₀ ∘ Φ)` and `(Φ^* ω₁, Φ^* X₁, f₁ ∘ Φ)` on `M'`. -/
theorem AreWeinsteinHomotopic.pullback (h : AreWeinsteinHomotopic ω₀ X₀ f₀ ω₁ X₁ f₁)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M']
    (Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M' M (⊤ : ℕ∞)) :
    AreWeinsteinHomotopic (SmoothForm.mpullback Φ Φ.contMDiff ω₀)
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ X₀) (f₀ ∘ Φ)
      (SmoothForm.mpullback Φ Φ.contMDiff ω₁)
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ X₁) (f₁ ∘ Φ) := by
  obtain ⟨ω, X, f, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact (h.pullback Φ).areWeinsteinHomotopic

/-- Two Weinstein homotopies, the second starting where the first ends, with regular barriers that
agree at the seam, join the start of the first to the end of the second, by their concatenation
`SymplecticGeometry.IsWeinsteinHomotopy.trans`. -/
theorem IsWeinsteinHomotopy.areWeinsteinHomotopic_trans
    {ω' : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X' : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f' : unitInterval → M → ℝ}
    (h : IsWeinsteinHomotopy ω X f) (h' : IsWeinsteinHomotopy ω' X' f')
    (hω : ω 1 = ω' 0) (hX : X 1 = X' 0) (hf : f 1 = f' 0) {c c' : ℕ → unitInterval → ℝ}
    (hc : IsRegularBarrier E f c) (hc' : IsRegularBarrier E f' c')
    (hcc' : ∀ k, c k 1 = c' k 0) :
    AreWeinsteinHomotopic (ω 0) (X 0) (f 0) (ω' 1) (X' 1) (f' 1) := by
  simpa only [collaredConcat_zero, collaredConcat_one] using
    (h.trans h' hω hX hf hc hc' hcc').areWeinsteinHomotopic

end AreWeinsteinHomotopic

/-- A **Weinstein homotopy starting at `(ω₀, X₀, f₀)`**: a family `t ↦ (ωt t, Xt t, ft t)` that is
a Weinstein homotopy (`SymplecticGeometry.IsWeinsteinHomotopy`) and is `(ω₀, X₀, f₀)` at `t = 0`.
Structures that bundle such a homotopy with further data extend this one. -/
@[ext]
structure WeinsteinHomotopyFrom (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f₀ : M → ℝ) where
  /-- The forms of the homotopy. -/
  ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M
  /-- The vector fields of the homotopy. -/
  Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The functions of the homotopy. -/
  ft : unitInterval → M → ℝ
  /-- The family is a Weinstein homotopy. -/
  isWeinsteinHomotopy : IsWeinsteinHomotopy ωt Xt ft
  /-- The homotopy starts at the form `ω₀`. -/
  ωt_zero : ωt 0 = ω₀
  /-- The homotopy starts at the field `X₀`. -/
  Xt_zero : Xt 0 = X₀
  /-- The homotopy starts at the function `f₀`. -/
  ft_zero : ft 0 = f₀

namespace WeinsteinHomotopyFrom

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  (H : WeinsteinHomotopyFrom ω₀ X₀ f₀)

/-- The structure `(ωt t, Xt t, ft t)` at each time `t` is a Weinstein structure. -/
theorem isWeinsteinStructure (t : unitInterval) :
    IsWeinsteinStructure (H.ωt t) (H.Xt t) (H.ft t) :=
  H.isWeinsteinHomotopy.isWeinsteinStructure t

/-- The structure `(ω₀, X₀, f₀)` at which a Weinstein homotopy starts is a Weinstein structure. -/
theorem isWeinsteinStructure_start (H : WeinsteinHomotopyFrom ω₀ X₀ f₀) :
    IsWeinsteinStructure ω₀ X₀ f₀ := by
  simpa only [H.ωt_zero, H.Xt_zero, H.ft_zero] using H.isWeinsteinStructure 0

/-- The structure `(ωt 1, Xt 1, ft 1)` at which the homotopy ends is a Weinstein structure. -/
theorem isWeinsteinStructure_one : IsWeinsteinStructure (H.ωt 1) (H.Xt 1) (H.ft 1) :=
  H.isWeinsteinStructure 1

/-- The homotopy joins `(ω₀, X₀, f₀)` to its end `(ωt 1, Xt 1, ft 1)`. -/
theorem areWeinsteinHomotopic : AreWeinsteinHomotopic ω₀ X₀ f₀ (H.ωt 1) (H.Xt 1) (H.ft 1) :=
  ⟨H.ωt, H.Xt, H.ft, H.isWeinsteinHomotopy, H.ωt_zero, H.Xt_zero, H.ft_zero, rfl, rfl, rfl⟩

/-- The constant Weinstein homotopy at a Weinstein structure `(ω₀, X₀, f₀)`. -/
protected def refl (hW : IsWeinsteinStructure ω₀ X₀ f₀) : WeinsteinHomotopyFrom ω₀ X₀ f₀ :=
  ⟨fun _ ↦ ω₀, fun _ ↦ X₀, fun _ ↦ f₀, IsWeinsteinHomotopy.refl hW, rfl, rfl, rfl⟩

/-- The forms of the constant homotopy are the form `ω₀`. -/
@[simp]
theorem refl_ωt (hW : IsWeinsteinStructure ω₀ X₀ f₀) (t : unitInterval) :
    (WeinsteinHomotopyFrom.refl hW).ωt t = ω₀ :=
  (rfl)

/-- The fields of the constant homotopy are the field `X₀`. -/
@[simp]
theorem refl_Xt (hW : IsWeinsteinStructure ω₀ X₀ f₀) (t : unitInterval) :
    (WeinsteinHomotopyFrom.refl hW).Xt t = X₀ :=
  (rfl)

/-- The functions of the constant homotopy are the function `f₀`. -/
@[simp]
theorem refl_ft (hW : IsWeinsteinStructure ω₀ X₀ f₀) (t : unitInterval) :
    (WeinsteinHomotopyFrom.refl hW).ft t = f₀ :=
  (rfl)

end WeinsteinHomotopyFrom

section Glue

open Function
open scoped Topology

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ}

/-- **Gluing Weinstein homotopies with disjoint supports.** Let `(ω₀, X₀, f₀)` be a Weinstein
structure on a Hausdorff manifold, `U i` pairwise disjoint open sets and `K i` a locally finite
family of compact sets such that every integral curve of `X₀` that starts in `K i` stays in `U i`
for times in `[0, 1]`.
For each `i`, let `(ω₀, Xi i t, Fi i t)` be a Weinstein homotopy, with the form fixed, equal to
`(X₀, f₀)` off `K i`, with `|Fi i t - f₀| ≤ C`. Let `b` be strictly increasing and tend to
infinity, with each `b k` a regular value of `f₀` and of every `Fi i t`. Then the family
`(X t, f t)` equal to `(Xi i t, Fi i t)` on each `K i` and to `(X₀, f₀)` off `⋃ i, K i` is a
Weinstein homotopy with the form `ω₀` fixed. Moreover `f t` agrees with `Fi i t` near each point of
`K i` and with `f₀` near each point off `⋃ i, K i`; `X t = X₀` when every `Xi i t` is `X₀`, and
`f t = f₀` when every `Fi i t` is `f₀`; `|f t - f₀| ≤ max C 0`; and each `b k` is a regular value
of every `f t`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite
    (hW : IsWeinsteinStructure ω₀ X₀ f₀) {ι : Type*} {U K : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U)) (hK : ∀ i, IsCompact (K i))
    (hKlf : LocallyFinite K)
    (hXU : ∀ i, ∀ δ : ℝ → M, IsMIntegralCurve δ X₀ → δ 0 ∈ K i → ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ U i)
    {Xi : ι → unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {Fi : ι → unitInterval → M → ℝ}
    (hi : ∀ i, IsWeinsteinHomotopy (fun _ ↦ ω₀) (Xi i) (Fi i))
    (hXi : ∀ i t, ∀ x ∉ K i, Xi i t x = X₀ x) (hFi : ∀ i t, ∀ x ∉ K i, Fi i t x = f₀ x)
    {C : ℝ} (hFf : ∀ i t x, |Fi i t x - f₀ x| ≤ C) {b : ℕ → ℝ} (hb : StrictMono b)
    (hb' : Tendsto b atTop atTop) (hbf : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (b k))
    (hbi : ∀ i k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (Fi i t) (b k)) :
    ∃ (X : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : unitInterval → M → ℝ),
      IsWeinsteinHomotopy (fun _ ↦ ω₀) X f ∧
      (∀ i t, ∀ x ∈ K i, X t x = Xi i t x ∧ f t x = Fi i t x) ∧
      (∀ t, ∀ x ∉ ⋃ i, K i, X t x = X₀ x ∧ f t x = f₀ x) ∧
      (∀ i t, ∀ x ∈ K i, f t =ᶠ[𝓝 x] Fi i t) ∧ (∀ t, ∀ x ∉ ⋃ i, K i, f t =ᶠ[𝓝 x] f₀) ∧
      (∀ t, (∀ i, Xi i t = X₀) → X t = X₀) ∧ (∀ t, (∀ i, Fi i t = f₀) → f t = f₀) ∧
      (∀ t x, |f t x - f₀ x| ≤ max C 0) ∧
      ∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (f t) (b k) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- The local models: `none` is the constant homotopy, `some i` the `i`-th one.
  set Y : Option ι → unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    fun o ↦ o.elim (fun _ ↦ X₀) Xi with hY
  set G : Option ι → unitInterval → M → ℝ := fun o ↦ o.elim (fun _ ↦ f₀) Fi with hG
  have hYG (o : Option ι) : IsWeinsteinHomotopy (fun _ ↦ ω₀) (Y o) (G o) := by
    cases o
    exacts [IsWeinsteinHomotopy.refl hW, hi _]
  -- The sets `K i` are pairwise disjoint, since `K i ⊆ U i`.
  have hKd : Pairwise (Disjoint on K) := fun i j hij ↦ (hUd hij).mono
    (hW.isCompleteVectorField.subset_of_forall_isMIntegralCurve
      (hW.contMDiff_field.of_le (by simp)) zero_le_one (hXU i))
    (hW.isCompleteVectorField.subset_of_forall_isMIntegralCurve
      (hW.contMDiff_field.of_le (by simp)) zero_le_one (hXU j))
  -- The index of the model at each point.
  set c : M → Option ι := PEquiv.ofRelFun fun x i ↦ x ∈ K i
  have hc_of_mem {i : ι} {x : M} (hx : x ∈ K i) : c x = some i :=
    (PEquiv.ofRelFun_mem_eq_some_iff hKd).2 hx
  have hc_of_notMem {x : M} (hx : x ∉ ⋃ i, K i) : c x = none :=
    PEquiv.ofRelFun_eq_none_iff.2 fun i hi ↦ hx (mem_iUnion.2 ⟨i, hi⟩)
  -- Near each point, the glued family is one of the models, since `K` is locally finite.
  have hloc (x : M) : ∃ o, ∀ᶠ y in 𝓝 x, ∀ t,
      Y (c y) t y = Y o t y ∧ G (c y) t y = G o t y := by
    rcases hKlf.eventually_eq_or_exists_eventually_eq (fun i ↦ (hK i).isClosed) hKd
      (β := fun y ↦ unitInterval → TangentSpace 𝓘(ℝ, E) y × ℝ)
      (f₀ := fun y t ↦ (Y none t y, G none t y))
      (f := fun i y t ↦ (Y (some i) t y, G (some i) t y))
      (g := fun y t ↦ (Y (c y) t y, G (c y) t y))
      (fun i y hy ↦ funext fun t ↦ Prod.ext (hXi i t y hy) (hFi i t y hy))
      (fun i y hy ↦ by simp only [hc_of_mem hy])
      (fun y hy ↦ by simp only [hc_of_notMem hy]) x with h | ⟨i, h⟩
    · exact ⟨none, h.mono fun y hy t ↦ Prod.ext_iff.1 (congrFun hy t)⟩
    · exact ⟨some i, h.mono fun y hy t ↦ Prod.ext_iff.1 (congrFun hy t)⟩
  have hXj : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      fun p : unitInterval × M ↦ (⟨p.2, Y (c p.2) p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    fun p ↦ by
    obtain ⟨o, ho⟩ := hloc p.2
    exact ((hYG o).contMDiff_field p).congr_of_eventuallyEq
      ((continuous_snd.tendsto p).eventually ho |>.mono fun q hq ↦ by dsimp only; rw [(hq q.1).1])
  have hbd (t : unitInterval) (x : M) : |G (c x) t x - f₀ x| ≤ max C 0 := by
    cases c x with
    | none => simp [hG]
    | some i => exact le_max_of_le_left (hFf i t x)
  have hWt (t : unitInterval) :
      IsWeinsteinStructure ω₀ (fun x ↦ Y (c x) t x) (fun x ↦ G (c x) t x) := by
    refine hW.of_forall_eventuallyEq (fun x ↦ ?_) ?_ (hbd t)
    · obtain ⟨o, ho⟩ := hloc x
      exact ⟨Y o t, G o t, (hYG o).isWeinsteinStructure t, ho.mono fun y hy ↦ (hy t).1,
        ho.mono fun y hy ↦ (hy t).2⟩
    · exact hW.isCompleteVectorField.of_eqOn_compl_iUnion (hW.contMDiff_field.of_le (by simp))
        ((hXj.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)) hU hUd hK hXU
        fun x hx ↦ by rw [hc_of_notMem hx]; rfl
  have hreg (k : ℕ) (t : unitInterval) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ G (c x) t x) (b k) := by
    refine isRegularValue_iff.2 fun x hx ↦ ?_
    obtain ⟨o, ho⟩ := hloc x
    have hfe : (fun y ↦ G (c y) t y) =ᶠ[𝓝 x] G o t := ho.mono fun y hy ↦ (hy t).2
    have hGb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (G o t) (b k) := by
      cases o
      exacts [hbf k, hbi _ k t]
    exact (isRegularValue_iff.1 hGb x (hfe.self_of_nhds.symm.trans hx)).congr_of_eventuallyEq hfe
  have hon (i : ι) (t : unitInterval) (x : M) (hx : x ∈ K i) :
      Y (c x) t x = Xi i t x ∧ G (c x) t x = Fi i t x := by
    simp only [hc_of_mem hx, hY, hG, Option.elim_some, and_self]
  have hoff (t : unitInterval) (x : M) (hx : x ∉ ⋃ i, K i) :
      Y (c x) t x = X₀ x ∧ G (c x) t x = f₀ x := by
    simp [hc_of_notMem hx, hY, hG]
  refine ⟨fun t x ↦ Y (c x) t x, fun t x ↦ G (c x) t x, ⟨isSmoothFamily_const ω₀, hXj,
    fun p ↦ ?_, hWt, ⟨_, isRegularBarrier_const hb hb' hreg⟩⟩, hon, hoff,
    fun i t x hx ↦ hKlf.eventually_eq_of_mem (fun i ↦ (hK i).isClosed) hKd (hFi · t)
      (fun i y hy ↦ (hon i t y hy).2) (fun y hy ↦ (hoff t y hy).2) hx,
    fun t x hx ↦ ?_, fun t h ↦ funext fun x ↦ ?_, fun t h ↦ funext fun x ↦ ?_, hbd, hreg⟩
  · obtain ⟨o, ho⟩ := hloc p.2
    exact ((hYG o).contMDiff_function p).congr_of_eventuallyEq
      ((continuous_snd.tendsto p).eventually ho |>.mono fun q hq ↦ (hq q.1).2)
  · exact hKlf.eventually_eq_of_notMem_iUnion (fun i ↦ (hK i).isClosed)
      (fun y hy ↦ (hoff t y hy).2) hx
  · rcases hcx : c x with _ | i <;> simp [hcx, hY, h]
  · rcases hcx : c x with _ | i <;> simp [hcx, hG, h]

/-- **Disjoint windows around critical points.** Let `(ω₀, X₀, f₀)` be a Weinstein structure on
a Hausdorff manifold, `b` a sequence of regular values of `f₀` tending to infinity, `ε > 0`, and
`P` a set of critical points of `f₀` inside an open set `U`. Then there are widths `w i ∈ (0, ε]`
and open sets `V i ∋ i`, for `i ∈ P`, pairwise disjoint and locally finite, such that `V i` lies
in `U` and in the preimage under `f₀` of `(f₀ i - w i, f₀ i + w i)`, this interval contains no
`b k`, and every integral curve of `X₀` that starts near `i` stays in `V i` for times in
`[0, 1]`. -/
theorem IsWeinsteinStructure.exists_isOpen_pairwise_disjoint_window
    (hW : IsWeinsteinStructure ω₀ X₀ f₀) {b : ℕ → ℝ} (hb' : Tendsto b atTop atTop)
    (hbf : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (b k)) {ε : ℝ} (hε : 0 < ε) {U : Set M}
    (hU : IsOpen U) {P : Set M} (hPc : P ⊆ criticalPoints 𝓘(ℝ, E) f₀) (hPU : P ⊆ U) :
    ∃ (w : P → ℝ) (V : P → Set M), (∀ i, IsOpen (V i)) ∧ Pairwise (Disjoint on V) ∧
      LocallyFinite V ∧ (∀ i, (i : M) ∈ V i) ∧
      (∀ i : P, V i ⊆ U ∩ f₀ ⁻¹' Ioo (f₀ i - w i) (f₀ i + w i)) ∧ (∀ i, 0 < w i ∧ w i ≤ ε) ∧
      (∀ (i : P) k, b k ∉ Ioo (f₀ i - w i) (f₀ i + w i)) ∧
      ∀ i, ∀ᶠ y in 𝓝 (i : M), ∀ γ : ℝ → M, IsMIntegralCurve γ X₀ → γ 0 = y →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V i := by
  have := hW.isProperMap.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hfc := hW.isGeneralizedMorse.contMDiff.continuous
  -- No term of the barrier is a critical value, so a window around each value misses it.
  have hwin (i : P) : ∃ w > 0, w ≤ ε ∧ ∀ k, b k ∉ Ioo (f₀ i - w) (f₀ i + w) :=
    hb'.exists_pos_forall_notMem_Ioo (fun ⟨k, hk⟩ ↦
      isRegularValue_iff_notMem_image_criticalPoints.1 (hbf k) ⟨i, hPc i.property, hk.symm⟩) hε
  choose w hw hwε hbw using hwin
  -- Pairwise disjoint, locally finite open sets around the points, inside `U` and the windows.
  have hlf : LocallyFinite fun i : P ↦ ({(i : M)} : Set M) :=
    hW.isGeneralizedMorse.locallyFinite_singleton_criticalPoints.comp_injective
      (inclusion_injective hPc)
  obtain ⟨O, hOo, hOp, hOd, -, hOlf⟩ := hlf.exists_isOpen_superset_pairwise_disjoint
    (fun _ ↦ isClosed_singleton)
    (fun i j hij ↦ disjoint_singleton.2 (Subtype.coe_injective.ne hij)) isClosed_empty
    (fun _ ↦ disjoint_empty _)
  set V : P → Set M := fun i ↦ (U ∩ f₀ ⁻¹' Ioo (f₀ i - w i) (f₀ i + w i)) ∩ O i
  have hVo (i : P) : IsOpen (V i) := (hU.inter (isOpen_Ioo.preimage hfc)).inter (hOo i)
  have hpV (i : P) : (i : M) ∈ V i := ⟨⟨hPU i.property, by simpa using hw i⟩, hOp i rfl⟩
  refine ⟨w, V, hVo, fun i j hij ↦ (hOd hij).mono inter_subset_right inter_subset_right,
    hOlf.subset fun i ↦ inter_subset_right, hpV, fun i ↦ inter_subset_left,
    fun i ↦ ⟨hw i, hwε i⟩, hbw, fun i ↦ ?_⟩
  -- Near each point, the integral curves of `X₀` stay in its open set for a unit of time.
  exact eventually_forall_mem_of_eq_zero (hW.contMDiff_field.of_le (by simp))
    (hW.isGradientLike.eq_zero_iff.2 (hPc i.property)) ((hVo i).mem_nhds (hpV i)) isCompact_Icc

end Glue

end SymplecticGeometry

end
