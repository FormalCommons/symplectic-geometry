/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Stage
import Mathlib.Data.Finset.DenselyOrdered
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.End
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
import SymplecticGeometry.Order.Filter.AtTopBot.Archimedean

/-!
# The induction over sublevels

Cieliebak–Eliashberg turn a Weinstein structure `(ω₀, X₀, f₀)` into a Stein one by crossing its
critical levels one after the other. This file holds the outcome of that induction, as a
sequence of Weinstein homotopies glued end to end, each ending in a structure that is Stein on a
larger open set, the later ones fixing what the earlier ones built.

## Main declarations

* `SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b`: the record of the induction. It holds Weinstein
  homotopies `(ω k, X k, f k)`, `k : ℕ`, starting at `(ω₀, X₀, f₀)` and glued at the seams, whose
  fields are smooth sections; regular barriers `c k` of the pieces, starting at `b`, glued at the
  seams, eventually constant in `k` at each index, and uniformly large for large indices; almost
  complex structures `J k` and an exhausting increasing sequence of open sets `G k`, with piece
  `k` ending in a Stein structure for `J k` on `G k`, every later piece and `J n` agreeing with
  them on `G k`; and levels `e k`, tending to infinity, whose sublevels of the end of piece `k`
  lie in `G k` and below which no later piece goes off `G k`.
* `SymplecticGeometry.SteinInduction.isWeinsteinStructure`,
  `SymplecticGeometry.SteinInduction.exists_mem_G` and
  `SymplecticGeometry.SteinInduction.f_apply_of_le`: consequences of the fields.
* `SymplecticGeometry.IsWeinsteinStructure.nonempty_steinInduction_of_isEmpty`: on an empty
  manifold, every Weinstein structure has such a record, with constant pieces
  (`SymplecticGeometry.IsWeinsteinHomotopy.refl`) and the constant barrier `b`.
* `SymplecticGeometry.SteinInductionState ω₀ X₀ f₀ b β`: the state between two rounds of the
  recursion, a stage with positions of the barrier, each a regular value of its function, below
  its level `a` or equal to a level `b j ≥ β`.
* `SymplecticGeometry.SteinInductionState.CanStep` and
  `SymplecticGeometry.SteinInductionState.IsRound`: the hypotheses and the conclusion of one
  round of the recursion. The conclusion relates a state, a step across the next critical point
  with the constant barrier of the positions, the state after it, and a bound: the slide of the
  positions down into the margin above the step is a barrier of the constant family at the end
  of the step.
* `SymplecticGeometry.SteinInductionState.exists_steinSublevelStep`: one round of the recursion.
  From a state and the hypotheses of a round it gives a step and a next state that meet the
  conclusion of the round.
* `SymplecticGeometry.SteinInductionState.exists_init`: the first state, whose stage is
  `SymplecticGeometry.SteinStage.init` and whose positions are the barrier levels `b j`.
* `SymplecticGeometry.SteinInductionState.step` and `SymplecticGeometry.SteinInductionState.next`:
  the step and the next state that a round chooses, with
  `SymplecticGeometry.SteinInductionState.isRound_step_next` and a lemma for each field of its
  conclusion.
* `SymplecticGeometry.SteinInductionState.iterate`: the recursion, the sequence of states, each
  bundled with its level, obtained by taking the rounds one after the other.
  `SymplecticGeometry.SteinInductionState.iterate_spec` shows that, for critical points `p k`
  and levels `β k`, `k < N`, and bounds and next levels that meet the hypotheses of each round,
  every round `k < N` can be taken, with state `k` at level `β k` and its level `c''` above the
  earlier critical values and below `f₀ (p k)`.
* `SymplecticGeometry.SteinInductionState.roundHomotopy`: the homotopy of a round, the step
  when the round can be taken and the constant family at the stage otherwise.
* `SymplecticGeometry.SteinInductionState.pieceω`, `SymplecticGeometry.SteinInductionState.pieceX`
  and `SymplecticGeometry.SteinInductionState.piecef`: the pieces of the recursion, piece `2 k`
  the homotopy of round `k` and piece `2 k + 1` the constant family at its end, with the fields
  as smooth sections. Each is a Weinstein homotopy
  (`SymplecticGeometry.SteinInductionState.isWeinsteinHomotopy_piece`), the first starts at the
  first state, and each starts where the previous one ends.
* `SymplecticGeometry.SteinInductionState.piecec`: the barriers of the pieces, constant at the
  positions of state `k` on piece `2 k` and moving linearly to those of state `k + 1` on piece
  `2 k + 1`. Each is a regular barrier of its piece
  (`SymplecticGeometry.SteinInductionState.isRegularBarrier_piecec`), the first starts at the
  positions of the first state, each starts where the previous one ends, and at each index they
  are eventually constant (`SymplecticGeometry.SteinInductionState.exists_piecec_eq`), since a
  position moves at most once (`SymplecticGeometry.SteinInductionState.iterate_v_eq_or`). When the
  bounds of the rounds are at most the next critical values,
  `SymplecticGeometry.SteinInductionState.min_le_piecec` bounds the barriers at an index below by
  the smaller of its first position and the critical value of its gap, gap `0` taking in every
  position below the second critical value, and
  `SymplecticGeometry.SteinInductionState.eventually_le_piecec` makes them uniformly large at
  large indices when the critical values tend to infinity.
* `SymplecticGeometry.SteinInductionState.roundBound` and
  `SymplecticGeometry.SteinInductionState.roundLevel`: the bounds and next levels of the rounds,
  the next critical value and the next level when there is a next round.
  `SymplecticGeometry.SteinInductionState.iterate_roundBound_spec` is
  `SymplecticGeometry.SteinInductionState.iterate_spec` for them, with the hypotheses that
  `TauCeti.IsMorse.exists_criticalPoints_levels` gives.
* `SymplecticGeometry.SteinInductionState.exists_isWeinsteinHomotopy_isSteinStructureOn_top`:
  the end step, once the function of the stage has no critical point at or above its level `l`.
  It applies
  `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top`
  to the stage, with the positions from the first one at or above `a` on as its barrier levels,
  and keeps the positions below `a` fixed in time.
  `SymplecticGeometry.SteinInductionState.criticalPoints_next_subset_preimage_Iio_l` and
  `SymplecticGeometry.SteinInductionState.l_lt_v_of_a_le` give its hypotheses for the state after
  a round across the last critical point, at a next level at least the bound of the round.
* `TauCeti.IsMorse.exists_criticalPoints_levels`: the data that the rounds of the recursion take,
  fixed in advance. For a proper Morse function bounded below and injective on its critical
  points, and levels `b`, it lists the critical points `p k`, `k < N`, by increasing value, and
  gives for each a regular level `β k` above `f (p k)` and below the next critical value, with
  no `b j` in between, such that the hypotheses
  `SymplecticGeometry.SteinInductionState.CanStep` of a round hold at `p k` and `β k`.
  The list of critical points is `TauCeti.IsMorse.exists_strictMono_criticalPoints`; only the
  levels `β k` are built here.

The fields are bundled smooth sections, as
`SymplecticGeometry.IsWeinsteinHomotopy.rescale_exp_comp` takes them, and the barriers satisfy
the hypotheses of `SymplecticGeometry.IsWeinsteinHomotopy.infiniteConcat`, so that the pieces
can be rescaled and glued into one homotopy.

The plan of the induction, by stages that are glued and whose limit is complete, follows the
maintainer's addendum to the proposal on issue #14209 of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>,
which reads the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step
for a point as the parameter space.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold Topology

namespace SymplecticGeometry

open Set Filter TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

/-- **The record of the induction over sublevels** that starts from a triple `(ω₀, X₀, f₀)` with
barrier levels `b`. It consists of
* Weinstein homotopies `(ω k, X k, f k)`, `k : ℕ`, with smooth sections as fields, such that
  `(ω 0 0, X 0 0, f 0 0) = (ω₀, X₀, f₀)` and piece `k + 1` starts where piece `k` ends;
* regular barriers `c k` of the functions `f k`, with `c 0 j 0 = b j`, `c (k + 1) j 0 = c k j 1`,
  each `c k j` equal to a constant `c' j` for all large `k`, and, for every `C`, all `c k j t`
  at least `C` once `j` is large;
* almost complex structures `J k` and open sets `G k`, increasing with union `M`, such that the
  end of piece `k` is a Stein structure for `J k` on `G k`, and, for `k < n`, piece `n` at every
  time and `J n` agree on `G k` with the end of piece `k` and with `J k`;
* levels `e k` tending to infinity, with `{f k 1 ≤ e k} ⊆ G k` and `e k < f n t x` whenever
  `k < n` and `x ∉ G k`. -/
@[ext]
structure SteinInduction (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f₀ : M → ℝ) (b : ℕ → ℝ) where
  /-- The forms of the pieces. -/
  ω : ℕ → unitInterval → SmoothTwoForm 𝓘(ℝ, E) M
  /-- The vector fields of the pieces, as smooth sections. -/
  X : ℕ → unitInterval → Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯
  /-- The functions of the pieces. -/
  f : ℕ → unitInterval → M → ℝ
  /-- Each piece is a Weinstein homotopy. -/
  isWeinsteinHomotopy (k : ℕ) : IsWeinsteinHomotopy (ω k) (fun t ↦ X k t) (f k)
  /-- The first piece starts at the form `ω₀`. -/
  ω_zero_zero : ω 0 0 = ω₀
  /-- The first piece starts at the field `X₀`. -/
  X_zero_zero : ⇑(X 0 0) = X₀
  /-- The first piece starts at the function `f₀`. -/
  f_zero_zero : f 0 0 = f₀
  /-- Each piece starts at the form where the previous one ends. -/
  ω_succ_zero (k : ℕ) : ω (k + 1) 0 = ω k 1
  /-- Each piece starts at the field where the previous one ends. -/
  X_succ_zero (k : ℕ) : X (k + 1) 0 = X k 1
  /-- Each piece starts at the function where the previous one ends. -/
  f_succ_zero (k : ℕ) : f (k + 1) 0 = f k 1
  /-- The barriers of the pieces. -/
  c : ℕ → ℕ → unitInterval → ℝ
  /-- Each `c k` is a regular barrier of the functions of piece `k`. -/
  isRegularBarrier_c (k : ℕ) : IsRegularBarrier E (f k) (c k)
  /-- The barrier of the first piece starts at `b`. -/
  c_zero_zero (j : ℕ) : c 0 j 0 = b j
  /-- Each barrier starts where the previous one ends. -/
  c_succ_zero (k j : ℕ) : c (k + 1) j 0 = c k j 1
  /-- The limit levels of the barriers. -/
  c' : ℕ → ℝ
  /-- At each index, the barriers are eventually constant, at the limit level. -/
  eventually_c_eq (j : ℕ) : ∃ n, ∀ k ≥ n, ∀ t, c k j t = c' j
  /-- For large indices, every barrier is above any given bound. -/
  eventually_le_c (C : ℝ) : ∀ᶠ j in atTop, ∀ k t, C ≤ c k j t
  /-- The almost complex structures. -/
  J : ℕ → SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open sets on which the ends of the pieces are Stein. -/
  G : ℕ → Opens M
  /-- The open sets increase. -/
  monotone_G : Monotone G
  /-- The open sets cover `M`. -/
  iSup_G : ⨆ k, G k = ⊤
  /-- The end of piece `k` is a Stein structure for `J k` on `G k`. -/
  isSteinStructureOn (k : ℕ) : IsSteinStructureOn (J k) (ω k 1) (X k 1) (f k 1) (G k)
  /-- Later pieces keep the form of the end of piece `k` on `G k`. -/
  ω_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M} (hx : x ∈ G k) :
    (ω n t).val x = (ω k 1).val x
  /-- Later pieces keep the field of the end of piece `k` on `G k`. -/
  X_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M} (hx : x ∈ G k) :
    X n t x = X k 1 x
  /-- Later pieces keep the function of the end of piece `k` on `G k`. -/
  f_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M} (hx : x ∈ G k) :
    f n t x = f k 1 x
  /-- Later almost complex structures keep `J k` on `G k`. -/
  J_apply_of_lt {k n : ℕ} (hkn : k < n) {x : M} (hx : x ∈ G k) :
    (J n).toEndomorphism x = (J k).toEndomorphism x
  /-- The levels. -/
  e : ℕ → ℝ
  /-- The levels tend to infinity. -/
  tendsto_e : Tendsto e atTop atTop
  /-- The sublevel `{f k 1 ≤ e k}` of the end of piece `k` lies in `G k`. -/
  preimage_Iic_e_subset (k : ℕ) : f k 1 ⁻¹' Iic (e k) ⊆ G k
  /-- Off `G k`, every later piece stays above `e k`. -/
  e_lt_apply {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M} (hx : x ∉ G k) :
    e k < f n t x

namespace SteinInduction

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  {b : ℕ → ℝ} (S : SteinInduction ω₀ X₀ f₀ b)

/-- Each member of each piece, the end of a piece included, is a Weinstein structure. -/
theorem isWeinsteinStructure (k : ℕ) (t : unitInterval) :
    IsWeinsteinStructure (S.ω k t) (S.X k t) (S.f k t) :=
  (S.isWeinsteinHomotopy k).isWeinsteinStructure t

/-- Every point lies in some `G k`. -/
theorem exists_mem_G (x : M) : ∃ k, x ∈ S.G k := by
  have hx : x ∈ (⨆ k, S.G k : Opens M) := by rw [S.iSup_G]; trivial
  simpa [Opens.mem_iSup] using hx

/-- For `k ≤ n`, the end of piece `n` has on `G k` the function of the end of piece `k`. -/
theorem f_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M} (hx : x ∈ S.G k) :
    S.f n 1 x = S.f k 1 x := by
  rcases hkn.lt_or_eq with h | rfl
  · exact S.f_apply_of_lt h 1 hx
  · rfl

/-- For `k ≤ n`, the end of piece `n` has on `G k` the form of the end of piece `k`. -/
theorem ω_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M} (hx : x ∈ S.G k) :
    (S.ω n 1).val x = (S.ω k 1).val x := by
  rcases hkn.lt_or_eq with h | rfl
  · exact S.ω_apply_of_lt h 1 hx
  · rfl

/-- For `k ≤ n`, the end of piece `n` has on `G k` the field of the end of piece `k`. -/
theorem X_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M} (hx : x ∈ S.G k) :
    S.X n 1 x = S.X k 1 x := by
  rcases hkn.lt_or_eq with h | rfl
  · exact S.X_apply_of_lt h 1 hx
  · rfl

/-- For `k ≤ n`, the almost complex structure `J n` agrees with `J k` on `G k`. -/
theorem J_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M} (hx : x ∈ S.G k) :
    (S.J n).toEndomorphism x = (S.J k).toEndomorphism x := by
  rcases hkn.lt_or_eq with h | rfl
  · exact S.J_apply_of_lt h hx
  · rfl

end SteinInduction

namespace IsWeinsteinStructure

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  {b : ℕ → ℝ}

/-- **The induction on an empty manifold.** On an empty manifold, a Weinstein structure
`(ω₀, X₀, f₀)` and strictly increasing levels `b` tending to infinity have a record of the
induction over sublevels. -/
theorem nonempty_steinInduction_of_isEmpty [IsEmpty M] (hW₀ : IsWeinsteinStructure ω₀ X₀ f₀)
    (hb : StrictMono b) (hb' : Tendsto b atTop atTop) :
    Nonempty (SteinInduction ω₀ X₀ f₀ b) := by
  let X' : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
    ⟨X₀, fun x ↦ isEmptyElim x⟩
  let J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M := ⟨0, fun x ↦ isEmptyElim x⟩
  have hG : (⊤ : Opens M) = ⊥ := Subsingleton.elim _ _
  exact ⟨{
    ω := fun _ _ ↦ ω₀
    X := fun _ _ ↦ X'
    f := fun _ _ ↦ f₀
    isWeinsteinHomotopy := fun _ ↦ IsWeinsteinHomotopy.refl hW₀
    ω_zero_zero := rfl
    X_zero_zero := rfl
    f_zero_zero := rfl
    ω_succ_zero := fun _ ↦ rfl
    X_succ_zero := fun _ ↦ rfl
    f_succ_zero := fun _ ↦ rfl
    c := fun _ j _ ↦ b j
    isRegularBarrier_c := fun _ ↦ isRegularBarrier_const hb hb' fun _ _ ↦
      isRegularValue_of_notMem_range fun ⟨x, _⟩ ↦ isEmptyElim x
    c_zero_zero := fun _ ↦ rfl
    c_succ_zero := fun _ _ ↦ rfl
    c' := b
    eventually_c_eq := fun _ ↦ ⟨0, fun _ _ _ ↦ rfl⟩
    eventually_le_c := fun C ↦ (hb'.eventually_ge_atTop C).mono fun _ hj _ _ ↦ hj
    J := fun _ ↦ J₀
    G := fun _ ↦ ⊤
    monotone_G := monotone_const
    iSup_G := iSup_const
    isSteinStructureOn := fun _ ↦ hG ▸ isSteinStructureOn_bot
    ω_apply_of_lt := fun _ _ _ _ ↦ rfl
    X_apply_of_lt := fun _ _ _ _ ↦ rfl
    f_apply_of_lt := fun _ _ _ _ ↦ rfl
    J_apply_of_lt := fun _ _ _ ↦ rfl
    e := fun k ↦ k
    tendsto_e := tendsto_natCast_atTop_atTop
    preimage_Iic_e_subset := fun _ x _ ↦ isEmptyElim x
    e_lt_apply := fun _ _ x _ ↦ isEmptyElim x }⟩

end IsWeinsteinStructure

/-- **A state of the recursion over the critical points**, for the data `(ω₀, X₀, f₀)` the
induction starts from, barrier levels `b`, and a level `β`. It is a stage `S` of the induction
with positions `v` of the barrier: strictly increasing, tending to infinity, each a regular
value of the function of `S`, and each either below the level `a` of `S`, or equal to `b j` with
`β ≤ b j`. -/
@[ext]
structure SteinInductionState (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f₀ : M → ℝ) (b : ℕ → ℝ) (β : ℝ) where
  /-- The stage. -/
  S : SteinStage ω₀ X₀ f₀
  /-- The positions of the barrier. -/
  v : ℕ → ℝ
  /-- The positions increase strictly. -/
  strictMono_v : StrictMono v
  /-- The positions tend to infinity. -/
  tendsto_v : Tendsto v atTop atTop
  /-- Each position is a regular value of the function of the stage. -/
  isRegularValue_v (j : ℕ) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f (v j)
  /-- Each position lies below `a`, or is the barrier level `b j`, at least `β`. -/
  v_lt_or_eq (j : ℕ) : v j < S.a ∨ v j = b j ∧ β ≤ b j

namespace SteinInductionState

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  {b : ℕ → ℝ} {β : ℝ} (st : SteinInductionState ω₀ X₀ f₀ b β)

/-- For a step out of the stage of a state whose band ends below `β`, the positions of the
state are regular values of every function of the step. -/
theorem isRegularValue_ft {p : M} (s : SteinSublevelStep st.S.J st.S.σ st.S.X st.S.f st.S.a β p)
    (j : ℕ) (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) (st.v j) := by
  refine s.isRegularValue_ft (st.isRegularValue_v j) (fun h ↦ ?_) t
  rcases st.v_lt_or_eq j with hj | ⟨hj, hβ⟩
  · exact hj.not_gt h.1
  · exact (h.2.trans_lt s.c''_lt).not_ge (hj ▸ hβ)

/-- In a state at a level above its level `l`, every position not below `a` lies above `l`,
since it is a barrier level at least the level of the state. -/
theorem l_lt_v_of_a_le (hl : st.S.l < β) {j : ℕ} (hj : st.S.a ≤ st.v j) : st.S.l < st.v j := by
  rcases st.v_lt_or_eq j with h | ⟨h, hβ⟩
  · exact absurd hj h.not_ge
  · exact h ▸ hl.trans_le hβ

/-- **The hypotheses of a round** of the recursion at a state `st` at level `β`, across a point
`q`, with a bound `u` and a next level `β'`. The point `q` is a nondegenerate critical point of
`f₀` above the level `c''` of the stage of `st`, the only one with value in `(c'', β]`; `β` is a
regular value of `f₀`; `u > β` is at most every critical value of `f₀` above `β`; and `β'` is at
most every `b j ≥ u`. When `f₀` has no critical point above `β`, every `u > β` qualifies. -/
structure CanStep (st : SteinInductionState ω₀ X₀ f₀ b β) (q : M) (u β' : ℝ) : Prop where
  /-- The point `q` is a nondegenerate critical point of `f₀`. -/
  isManifoldNondegenerateCriticalPoint : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ q
  /-- The point `q` lies above the level `c''` of the stage. -/
  c''_lt : st.S.c'' < f₀ q
  /-- The level `β` is a regular value of `f₀`. -/
  isRegularValue : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ β
  /-- The point `q` is the only critical point of `f₀` with value in `(c'', β]`. -/
  criticalPoints_inter_preimage_Ioc : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc st.S.c'' β = {q}
  /-- The bound `u` lies above `β`. -/
  lt_u : β < u
  /-- The bound `u` is at most every critical value of `f₀` above `β`. -/
  u_le_apply : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, β < f₀ x → u ≤ f₀ x
  /-- The next level `β'` is at most every `b j ≥ u`. -/
  le_b : ∀ j, u ≤ b j → β' ≤ b j

/-- **The conclusion of a round** of the recursion out of a state `st` at level `β`, with a step
`s` across a point `q` out of the stage of `st`, a state `st'` at level `β'` and a bound `u`:
* the positions `v` of `st` are a constant regular barrier of the step;
* the slide of the positions `v` of `st` to the positions `v'` of `st'`, moving linearly at the
  end of the step, is a regular barrier of the constant family;
* the stage of `st'` is the end `(s.ωt 1, s.Xt 1, s.ft 1)` of the step, with almost complex
  structure `s.J'`, open set `s.O'` and level `c''` those of the step;
* the level `a` of `st'` lies above `s.ρ 1`, itself above the level `a` of `st`, and the level
  `l` of `st'` lies below `u`;
* `v' j = v j` when `v j ∉ (s.ρ 1, u)`, and otherwise `v' j` lies in `(s.ρ 1, a')`, at most
  `v j`, for the level `a'` of `st'`. -/
structure IsRound (st : SteinInductionState ω₀ X₀ f₀ b β) {q : M}
    (s : SteinSublevelStep st.S.J st.S.σ st.S.X st.S.f st.S.a β q) {β' : ℝ}
    (st' : SteinInductionState ω₀ X₀ f₀ b β') (u : ℝ) : Prop where
  /-- The positions of `st` are a constant regular barrier of the step. -/
  isRegularBarrier_step : IsRegularBarrier E s.ft (fun j _ ↦ st.v j)
  /-- The slide, linear in time, of the positions of `st` to those of `st'` is a regular barrier
  of the constant family at the end of the step. -/
  isRegularBarrier_slide :
    IsRegularBarrier E (fun _ ↦ s.ft 1) (fun j t ↦ (1 - t) * st.v j + t * st'.v j)
  /-- The form of `st'` is the end of the step. -/
  S_σ : st'.S.σ = s.ωt 1
  /-- The field of `st'` is the end of the step. -/
  S_X : st'.S.X = s.Xt 1
  /-- The function of `st'` is the end of the step. -/
  S_f : st'.S.f = s.ft 1
  /-- The almost complex structure of `st'` is that of the step. -/
  S_J : st'.S.J = s.J'
  /-- The open set of `st'` is that of the step. -/
  S_O : st'.S.O = s.O'
  /-- The level `c''` of `st'` is that of the step. -/
  S_c'' : st'.S.c'' = s.c''
  /-- The marked level at the end of the step lies above the level `a` of `st`. -/
  a_lt_ρ : st.S.a < s.ρ 1
  /-- The level `a` of `st'` lies above the marked level at the end of the step. -/
  ρ_lt_a : s.ρ 1 < st'.S.a
  /-- The level `l` of `st'` lies below the bound `u`. -/
  l_lt : st'.S.l < u
  /-- A position of `st` outside `(ρ 1, u)` is a position of `st'`. -/
  v_of_notMem (j : ℕ) : st.v j ∉ Ioo (s.ρ 1) u → st'.v j = st.v j
  /-- A position of `st` in `(ρ 1, u)` moves into `(ρ 1, a')`, for the level `a'` of `st'`. -/
  v_mem_Ioo (j : ℕ) : st.v j ∈ Ioo (s.ρ 1) u → st'.v j ∈ Ioo (s.ρ 1) st'.S.a
  /-- A position of `st` in `(ρ 1, u)` does not rise. -/
  v_le_of_mem_Ioo (j : ℕ) : st.v j ∈ Ioo (s.ρ 1) u → st'.v j ≤ st.v j

/-- **One round of the recursion over the critical points.** Let `st` be a state at level `β`
on a Hausdorff manifold, and `p`, `u` and `β'` a point, a bound and a next level that meet the
hypotheses `SymplecticGeometry.SteinInductionState.CanStep` of a round. Then there are a step `s`
across `p` out of the stage of `st` and a state `st'` at level `β'` that meet its conclusion
`SymplecticGeometry.SteinInductionState.IsRound`. -/
theorem exists_steinSublevelStep [T2Space M] {p : M} {u β' : ℝ} (h : st.CanStep p u β') :
    ∃ s : SteinSublevelStep st.S.J st.S.σ st.S.X st.S.f st.S.a β p,
      ∃ st' : SteinInductionState ω₀ X₀ f₀ b β', st.IsRound s st' u := by
  obtain ⟨hp, hpc, hβ, hcrit, hβu, hu, hβ'⟩ := h
  obtain ⟨s, δ, hδ, hδc, hδl⟩ := st.S.exists_steinSublevelStep hp hpc hβ hcrit
  have hfp : st.S.f p = f₀ p := st.S.f_apply_of_le hpc.le
  have hpβ : f₀ p ≤ β := (show p ∈ criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc st.S.c'' β from
    hcrit ▸ rfl).2.2
  have haρ : st.S.a < s.ρ 1 := by
    linarith [st.S.a_lt_l, st.S.l_le_c'', s.apply_lt_ρ 1]
  have hρu : s.ρ 1 + δ < u := by linarith [s.c''_lt]
  -- Every level in `(s.ρ 1, u)` is a regular value of the end of the step.
  have hreg : ∀ y ∈ Ioo (s.ρ 1) u, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) y := by
    refine fun y hy ↦ isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨x, hx, hxy⟩
    set l' := min y (s.ρ 1 + δ / 2)
    have hl' : l' ∈ Ioo (s.ρ 1) (s.ρ 1 + δ) :=
      ⟨lt_min hy.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    have hxβ : β < f₀ x := (hδl l' hl').2.2 ⟨hx, show l' ≤ s.ft 1 x from hxy ▸ min_le_left _ _⟩
    have hxc : st.S.c'' < f₀ x := by linarith
    have hSx : st.S.f x = f₀ x := st.S.f_apply_of_le hxc.le
    have hfx : s.ft 1 x = f₀ x := by
      rw [s.ft_apply_of_le 1 (by rw [hSx]; linarith [s.c''_lt]), hSx]
    have hx₀ : x ∈ criticalPoints 𝓘(ℝ, E) f₀ :=
      (st.S.mem_criticalPoints_iff_of_lt hxc).1 (s.criticalPoints_subset 1 hx)
    linarith [hu x hx₀ hxβ, hy.2]
  -- The positions slide down into `(s.ρ 1, s.ρ 1 + δ / 4)`.
  obtain ⟨v', hv', hv't, hfix, hmove⟩ :=
    st.strictMono_v.exists_strictMono_tendsto_atTop_mem_Ioo_of_mem_Ioo st.tendsto_v
      (r := s.ρ 1) (r' := s.ρ 1 + δ / 4) (u := u) (by linarith) (by linarith)
  have hl' : s.ρ 1 + δ / 2 ∈ Ioo (s.ρ 1) (s.ρ 1 + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨hl'O, hl'reg, hl'crit⟩ := hδl _ hl'
  let S' := st.S.next hpc s (a' := s.ρ 1 + δ / 4) (by linarith) (by linarith) hl'O hl'reg
    hl'crit
  refine ⟨s, ⟨S', v', hv', hv't, fun j ↦ ?_, fun j ↦ ?_⟩,
    isRegularBarrier_const st.strictMono_v st.tendsto_v fun j t ↦ st.isRegularValue_ft s j t,
    isRegularBarrier_slide st.strictMono_v hv' st.tendsto_v hfix
      (fun j hj ↦ ⟨(hmove j hj).1.1, (hmove j hj).1.2.trans (by linarith)⟩)
      (fun _ ↦ hreg) fun j _ _ ↦ st.isRegularValue_ft s j 1,
    by simp [S'], by simp [S'], by simp [S'], by simp [S'], by simp [S'], by simp [S'],
    haρ,
    by simp only [S', SteinStage.next_a]; linarith, by simp only [S', SteinStage.next_l]; linarith,
    hfix, fun j hj ↦ by simpa [S'] using (hmove j hj).1, fun j hj ↦ (hmove j hj).2⟩
  · -- Regularity of the new positions.
    simp only [S', SteinStage.next_f]
    by_cases hj : st.v j ∈ Ioo (s.ρ 1) u
    · exact hreg _ ⟨(hmove j hj).1.1, by linarith [(hmove j hj).1.2]⟩
    · rw [hfix j hj]
      exact st.isRegularValue_ft s j 1
  · -- Each new position lies below `a'`, or is a barrier level at least `u`.
    simp only [S', SteinStage.next_a]
    by_cases hj : st.v j ∈ Ioo (s.ρ 1) u
    · exact Or.inl (hmove j hj).1.2
    · rw [hfix j hj]
      rcases le_or_gt (st.v j) (s.ρ 1) with h | h
      · exact Or.inl (by linarith)
      · have hu' : u ≤ st.v j := not_lt.1 fun h' ↦ hj ⟨h, h'⟩
        rcases st.v_lt_or_eq j with h'' | ⟨h'', -⟩
        · exact absurd (h''.trans haρ) (by linarith)
        · exact Or.inr ⟨h'', hβ' j (h'' ▸ hu')⟩

/-- **The end step of the recursion over the critical points.** Let `st` be a state on a
Hausdorff manifold whose stage `S` has every critical point of its function below its level
`l`, and whose positions `v j` not below its level `a` all lie above `l`. Then there is a
Weinstein homotopy `ft` from `S.f`, with the form `S.σ` and the field `S.X` fixed, such that
* every `ft t` equals `S.f` on a neighbourhood of `{S.f ≤ S.a}` that does not depend on `t`;
* every `ft t` maps `{S.f > S.a}` into `(S.a, ∞)`;
* `ft` has a regular barrier `c` with `c j 0 = v j`, constant in time at each `v j < S.a`, and
  above `S.a` at every time for each `v j ≥ S.a`;
* `(J', S.σ, S.X, ft 1)` is a Stein structure on all of `M` for an almost complex structure `J'`
  that agrees with `S.J` on an open set containing `{S.f ≤ S.a}`. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_top [T2Space M]
    (hcrit : criticalPoints 𝓘(ℝ, E) st.S.f ⊆ st.S.f ⁻¹' Iio st.S.l)
    (hv : ∀ j, st.S.a ≤ st.v j → st.S.l < st.v j) :
    ∃ ft : unitInterval → M → ℝ,
      IsWeinsteinHomotopy (fun _ ↦ st.S.σ) (fun _ ↦ st.S.X) ft ∧ ft 0 = st.S.f ∧
      (∃ U ∈ 𝓝ˢ (st.S.f ⁻¹' Iic st.S.a), ∀ t, ∀ x ∈ U, ft t x = st.S.f x) ∧
      (∀ t, MapsTo (ft t) (st.S.f ⁻¹' Ioi st.S.a) (Ioi st.S.a)) ∧
      (∃ c : ℕ → unitInterval → ℝ, IsRegularBarrier E ft c ∧ (∀ j, c j 0 = st.v j) ∧
        (∀ j t, st.v j < st.S.a → c j t = st.v j) ∧
        ∀ j t, st.S.a ≤ st.v j → st.S.a < c j t) ∧
      ∃ J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M,
        IsSteinStructureOn J' st.S.σ st.S.X (ft 1) ⊤ ∧ ∃ G : Opens M,
          st.S.f ⁻¹' Iic st.S.a ⊆ G ∧ ∀ x ∈ G, J'.toEndomorphism x = st.S.J.toEndomorphism x := by
  classical
  -- The positions below `a` are those of index below `m`.
  have hex : ∃ m, st.S.a ≤ st.v m := (st.tendsto_v.eventually_ge_atTop st.S.a).exists
  set m := Nat.find hex
  have hlt : ∀ j, j < m → st.v j < st.S.a := fun j hj ↦ not_le.1 (Nat.find_min hex hj)
  have hge : ∀ j, m ≤ j → st.S.a ≤ st.v j := fun j hj ↦
    (Nat.find_spec hex).trans (st.strictMono_v.monotone hj)
  -- The end of row 20h, with the positions from index `m` on as its barrier levels.
  obtain ⟨ft, hH, hft0, ⟨U, hU, hUf⟩, hmaps, ⟨c₂, hc₂, hc₂0, hc₂a⟩, J', hJ', G, hG, hGJ⟩ :=
    st.S.isWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top
      st.S.isSteinStructureOn st.S.preimage_Iic_l_subset hcrit st.S.a_lt_l
      (b := fun i ↦ st.v (i + m)) (fun _ _ h ↦ st.strictMono_v (by omega))
      ((tendsto_add_atTop_iff_nat m).2 st.tendsto_v) (hv _ (hge _ (by omega)))
  let c : ℕ → unitInterval → ℝ := fun j t ↦ if j < m then st.v j else c₂ (j - m) t
  have hc_lt : ∀ j, j < m → ∀ t, c j t = st.v j := fun j hj _ ↦ by simp [c, hj]
  have hc_ge : ∀ j, m ≤ j → ∀ t, c j t = c₂ (j - m) t := fun j hj _ ↦ by simp [c, not_lt.2 hj]
  refine ⟨ft, hH, hft0, ⟨U, hU, hUf⟩, hmaps, ⟨c, hc₂.prepend (st.strictMono_v.strictMonoOn _)
    (fun j hj t ↦ (hlt j hj).trans (hc₂a 0 t)) fun j hj t ↦
      (st.isRegularValue_v j).of_eqOn_nhdsSet_of_lt (hlt j hj).le hU (fun x hx ↦ hUf t x hx)
        fun x hx ↦ hmaps t hx, fun j ↦ ?_,
    fun j t hj ↦ hc_lt j (not_le.1 fun h ↦ (hge j h).not_gt hj) t, fun j t hj ↦ ?_⟩,
    J', hJ', G, hG, hGJ⟩
  · rcases lt_or_ge j m with hj | hj
    · exact hc_lt j hj 0
    · rw [hc_ge j hj, hc₂0, Nat.sub_add_cancel hj]
  · have hj' : m ≤ j := not_lt.1 fun h ↦ (hlt j h).not_ge hj
    rw [hc_ge j hj' t]
    exact hc₂a _ t

/-- **The first state of the recursion.** Let `(ω₀, X₀, f₀)` be a Weinstein structure with
`f₀ ≥ m` everywhere, `b` strictly increasing levels tending to infinity, each a regular value of
`f₀`, and `β` a level at most every `b j ≥ m`. Then for every almost complex structure `J` there
is a state at level `β` whose stage is `(ω₀, X₀, f₀)` itself, Stein for `J` on the empty open
set, with `c'' < m`, and whose positions are the `b j`, every `b j < m` lying below its level
`a`. -/
theorem exists_init (hW₀ : IsWeinsteinStructure ω₀ X₀ f₀)
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (hb : StrictMono b)
    (hb' : Tendsto b atTop atTop) (hbreg : ∀ j, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (b j)) {m : ℝ}
    (hm : ∀ x, m ≤ f₀ x) (hmb : ∀ j, m ≤ b j → β ≤ b j) :
    ∃ st : SteinInductionState ω₀ X₀ f₀ b β, st.S.σ = ω₀ ∧ st.S.X = X₀ ∧ st.S.f = f₀ ∧
      st.S.J = J ∧ st.S.O = ⊥ ∧ st.S.c'' < m ∧ st.v = b ∧ ∀ j, b j < m → b j < st.S.a := by
  -- A level `a < m` above the finitely many `b j < m`.
  have hfin : (b '' {j | b j < m}).Finite :=
    ((Filter.eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ hb'.eventually_ge_atTop m)).subset
      fun _ hj ↦ not_le.2 hj).image b
  obtain ⟨a, hba', ham'⟩ := hfin.exists_between' (finite_singleton m)
    fun _ ⟨_, hj, hx⟩ _ hy ↦ hx ▸ (mem_singleton_iff.1 hy) ▸ hj
  have ham : a < m := ham' m rfl
  have hba (j : ℕ) (hj : b j < m) : b j < a := hba' _ ⟨j, hj, rfl⟩
  have hal : a < (a + m) / 2 := by linarith
  have hl : ∀ x, (a + m) / 2 < f₀ x := fun x ↦ by linarith [hm x]
  refine ⟨⟨SteinStage.init hW₀ J hal hl, b, hb, hb', by simpa using hbreg, fun j ↦ ?_⟩,
    by simp, by simp, by simp, by simp, by simp, by simp only [SteinStage.init_c'']; linarith,
    rfl, by simpa using hba⟩
  rcases lt_or_ge (b j) m with h | h
  · exact Or.inl (by simpa using hba j h)
  · exact Or.inr ⟨rfl, hmb j h⟩

section Round

variable [T2Space M] {q : M} {u β' : ℝ} (h : st.CanStep q u β')
include h

/-- **The step of a round**: a step across `q` out of the stage of `st`, as
`SymplecticGeometry.SteinInductionState.exists_steinSublevelStep` gives it. -/
noncomputable def step : SteinSublevelStep st.S.J st.S.σ st.S.X st.S.f st.S.a β q :=
  (st.exists_steinSublevelStep h).choose

/-- **The state after a round**, at level `β'`: its stage is the end of
`SymplecticGeometry.SteinInductionState.step`, and its positions are those of `st` slid down
into the margin above the step. -/
noncomputable def next : SteinInductionState ω₀ X₀ f₀ b β' :=
  (st.exists_steinSublevelStep h).choose_spec.choose

/-- The step and the next state that a round chooses meet the conclusion
`SymplecticGeometry.SteinInductionState.IsRound` of the round. -/
theorem isRound_step_next : st.IsRound (st.step h) (st.next h) u :=
  (st.exists_steinSublevelStep h).choose_spec.choose_spec

/-- The positions of `st` are a constant regular barrier of the step of a round. -/
theorem isRegularBarrier_step : IsRegularBarrier E (st.step h).ft (fun j _ ↦ st.v j) :=
  (st.isRound_step_next h).isRegularBarrier_step

/-- The slide, linear in time, of the positions of `st` to those of the next state is a regular
barrier of the constant family at the end of the step of a round. -/
theorem isRegularBarrier_slide :
    IsRegularBarrier E (fun _ ↦ (st.step h).ft 1)
      (fun j t ↦ (1 - t) * st.v j + t * (st.next h).v j) :=
  (st.isRound_step_next h).isRegularBarrier_slide

/-- The form of the next state is the end of the step. -/
@[simp] theorem next_S_σ : (st.next h).S.σ = (st.step h).ωt 1 :=
  (st.isRound_step_next h).S_σ

/-- The field of the next state is the end of the step. -/
@[simp] theorem next_S_X : (st.next h).S.X = (st.step h).Xt 1 :=
  (st.isRound_step_next h).S_X

/-- The function of the next state is the end of the step. -/
@[simp] theorem next_S_f : (st.next h).S.f = (st.step h).ft 1 :=
  (st.isRound_step_next h).S_f

/-- The almost complex structure of the next state is that of the step. -/
@[simp] theorem next_S_J : (st.next h).S.J = (st.step h).J' :=
  (st.isRound_step_next h).S_J

/-- The open set of the next state is that of the step. -/
@[simp] theorem next_S_O : (st.next h).S.O = (st.step h).O' :=
  (st.isRound_step_next h).S_O

/-- The level `c''` of the next state is that of the step. -/
@[simp] theorem next_S_c'' : (st.next h).S.c'' = (st.step h).c'' :=
  (st.isRound_step_next h).S_c''

/-- The marked level at the end of the step lies above the level `a` of `st`. -/
theorem a_lt_step_ρ : st.S.a < (st.step h).ρ 1 :=
  (st.isRound_step_next h).a_lt_ρ

/-- The level `a` of the next state lies above the marked level at the end of the step. -/
theorem step_ρ_lt_next_a : (st.step h).ρ 1 < (st.next h).S.a :=
  (st.isRound_step_next h).ρ_lt_a

/-- The level `l` of the next state lies below the bound `u`. -/
theorem next_l_lt : (st.next h).S.l < u :=
  (st.isRound_step_next h).l_lt

/-- A position of `st` outside `(ρ 1, u)`, for the marked level `ρ 1` at the end of the step,
is a position of the next state. -/
theorem next_v_of_notMem {j : ℕ} (hj : st.v j ∉ Ioo ((st.step h).ρ 1) u) :
    (st.next h).v j = st.v j :=
  (st.isRound_step_next h).v_of_notMem j hj

/-- A position of `st` in `(ρ 1, u)`, for the marked level `ρ 1` at the end of the step, moves
into `(ρ 1, a')`, for the level `a'` of the next state. -/
theorem next_v_mem_Ioo {j : ℕ} (hj : st.v j ∈ Ioo ((st.step h).ρ 1) u) :
    (st.next h).v j ∈ Ioo ((st.step h).ρ 1) (st.next h).S.a :=
  (st.isRound_step_next h).v_mem_Ioo j hj

/-- No position rises in a round. -/
theorem next_v_le (j : ℕ) : (st.next h).v j ≤ st.v j := by
  by_cases hj : st.v j ∈ Ioo ((st.step h).ρ 1) u
  · exact (st.isRound_step_next h).v_le_of_mem_Ioo j hj
  · exact (st.next_v_of_notMem h hj).le

/-- The level `c''` of the next state lies above the critical value `f₀ q` and below `β`. -/
theorem next_S_c''_mem_Ioo : (st.next h).S.c'' ∈ Ioo (f₀ q) β := by
  rw [next_S_c'']
  exact ⟨st.S.apply_lt_c''_of_steinSublevelStep h.c''_lt _, (st.step h).c''_lt⟩

/-- The marked level at the end of the step lies above the critical value `f₀ q`. -/
theorem apply_lt_step_ρ : f₀ q < (st.step h).ρ 1 :=
  st.S.f_apply_of_le h.c''_lt.le ▸ (st.step h).apply_lt_ρ 1

/-- **No critical level is left after the last round.** If every critical point of `f₀` has
value at most `f₀ q`, then after the round across `q`, every critical point of the function of
the next state lies below its level `l`. -/
theorem criticalPoints_next_subset_preimage_Iio_l
    (hq : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x ≤ f₀ q) :
    criticalPoints 𝓘(ℝ, E) (st.next h).S.f ⊆ (st.next h).S.f ⁻¹' Iio (st.next h).S.l := by
  refine (st.next h).S.criticalPoints_subset_preimage_Iio_l (eq_empty_of_forall_notMem ?_)
  rintro x ⟨hx, hxc⟩
  exact (hq x hx).not_gt ((st.next_S_c''_mem_Ioo h).1.trans hxc)

end Round

section RoundHomotopy

variable [T2Space M] {q : M} {u β' : ℝ}

/-- **The homotopy of a round** out of a state `st`, across `q`, with bound `u` and next level
`β'`: the step `SymplecticGeometry.SteinInductionState.step` when the hypotheses
`SymplecticGeometry.SteinInductionState.CanStep` of the round hold, and the constant family at
the stage of `st` otherwise. -/
noncomputable def roundHomotopy (q : M) (u β' : ℝ) :
    WeinsteinHomotopyFrom st.S.σ st.S.X st.S.f :=
  haveI := Classical.propDecidable
  if h : st.CanStep q u β' then (st.step h).toWeinsteinHomotopyFrom
  else .refl st.S.isWeinsteinStructure

/-- When the round can be taken, its homotopy is the step. -/
theorem roundHomotopy_of_canStep (h : st.CanStep q u β') :
    st.roundHomotopy q u β' = (st.step h).toWeinsteinHomotopyFrom := by
  simp [roundHomotopy, h]

/-- When the round cannot be taken, the forms of its homotopy are the form of the stage. -/
theorem roundHomotopy_ωt_of_not (h : ¬ st.CanStep q u β') (t : unitInterval) :
    (st.roundHomotopy q u β').ωt t = st.S.σ := by
  simp [roundHomotopy, h]

/-- When the round cannot be taken, the fields of its homotopy are the field of the stage. -/
theorem roundHomotopy_Xt_of_not (h : ¬ st.CanStep q u β') (t : unitInterval) :
    (st.roundHomotopy q u β').Xt t = st.S.X := by
  simp [roundHomotopy, h]

/-- When the round cannot be taken, the functions of its homotopy are the function of the
stage. -/
theorem roundHomotopy_ft_of_not (h : ¬ st.CanStep q u β') (t : unitInterval) :
    (st.roundHomotopy q u β').ft t = st.S.f := by
  simp [roundHomotopy, h]

end RoundHomotopy

/-- **The bounds of the rounds** of the recursion, for critical values `c k`, `k < N`, and levels
`β k`: the bound of round `k` is the next critical value `c (k + 1)` when `k + 1 < N`, and
`β k + 1` otherwise. -/
noncomputable def roundBound (c β : ℕ → ℝ) (N : ℕ∞) (k : ℕ) : ℝ :=
  haveI := Classical.propDecidable
  if ((k + 1 : ℕ) : ℕ∞) < N then c (k + 1) else β k + 1

/-- **The next levels of the rounds** of the recursion, for critical values `c k`, `k < N`, and
levels `β k`: the next level of round `k` is `β (k + 1)` when `k + 1 < N`, and the bound
`SymplecticGeometry.SteinInductionState.roundBound c β N k` otherwise. -/
noncomputable def roundLevel (c β : ℕ → ℝ) (N : ℕ∞) (k : ℕ) : ℝ :=
  haveI := Classical.propDecidable
  if ((k + 1 : ℕ) : ℕ∞) < N then β (k + 1) else roundBound c β N k

section RoundBound

variable {c β : ℕ → ℝ} {N : ℕ∞} {k : ℕ}

/-- When there is a next round, the bound of round `k` is the next critical value. -/
theorem roundBound_of_lt (hk : ((k + 1 : ℕ) : ℕ∞) < N) : roundBound c β N k = c (k + 1) := by
  rw [roundBound, ite_eq_left hk]

/-- In the last round, the bound is `β k + 1`. -/
theorem roundBound_of_not_lt (hk : ¬ ((k + 1 : ℕ) : ℕ∞) < N) :
    roundBound c β N k = β k + 1 := by
  rw [roundBound, ite_eq_right hk]

/-- When there is a next round, the next level of round `k` is `β (k + 1)`. -/
theorem roundLevel_of_lt (hk : ((k + 1 : ℕ) : ℕ∞) < N) : roundLevel c β N k = β (k + 1) := by
  rw [roundLevel, ite_eq_left hk]

/-- In the last round, the next level is the bound. -/
theorem roundLevel_of_not_lt (hk : ¬ ((k + 1 : ℕ) : ℕ∞) < N) :
    roundLevel c β N k = roundBound c β N k := by
  rw [roundLevel, ite_eq_right hk]

end RoundBound

end SteinInductionState

/-- **The states of the recursion over the critical points**, from a state `x₀` at level
`x₀.1`, across points `p k`, with bounds `u k` and levels `β' k`. A state is bundled with its
level. State `k + 1` is the state after the round across `p k` out of state `k`, at level
`β' k`, when the hypotheses `SymplecticGeometry.SteinInductionState.CanStep` of that round hold,
and state `k` otherwise. -/
noncomputable def SteinInductionState.iterate [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ} {b : ℕ → ℝ}
    (x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β) (p : ℕ → M) (u β' : ℕ → ℝ) :
    ℕ → Σ β, SteinInductionState ω₀ X₀ f₀ b β
  | 0 => x₀
  | k + 1 =>
    haveI := Classical.propDecidable
    if h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k) then
      ⟨β' k, (iterate x₀ p u β' k).2.next h⟩
    else iterate x₀ p u β' k

namespace SteinInductionState

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ} {b : ℕ → ℝ} {x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β} {p : ℕ → M}
  {u β' : ℕ → ℝ} {k : ℕ}

@[simp] theorem iterate_zero : iterate x₀ p u β' 0 = x₀ := by
  simp [iterate]

/-- When the round across `p k` can be taken, state `k + 1` is the state after it. -/
theorem iterate_succ (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    iterate x₀ p u β' (k + 1) = ⟨β' k, (iterate x₀ p u β' k).2.next h⟩ := by
  simp [iterate, h]

/-- When the round across `p k` can be taken, state `k + 1` is at level `β' k`. -/
theorem iterate_succ_fst (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    (iterate x₀ p u β' (k + 1)).1 = β' k := by
  rw [iterate_succ h]

/-- When the round across `p k` can be taken, the stage of state `k + 1` is that of the state
after it. -/
theorem iterate_succ_S (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    (iterate x₀ p u β' (k + 1)).2.S = ((iterate x₀ p u β' k).2.next h).S := by
  rw [iterate_succ h]

/-- When the round across `p k` can be taken, the positions of state `k + 1` are those of the
state after it. -/
theorem iterate_succ_v (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    (iterate x₀ p u β' (k + 1)).2.v = ((iterate x₀ p u β' k).2.next h).v := by
  rw [iterate_succ h]

/-- When the round across `p k` cannot be taken, state `k + 1` is state `k`. -/
theorem iterate_succ_of_not (h : ¬ (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    iterate x₀ p u β' (k + 1) = iterate x₀ p u β' k := by
  simp [iterate, h]

/-- **The rounds of the recursion can be taken.** Let `p k`, `k < N`, be nondegenerate critical
points of `f₀`, and `β k` regular values of `f₀`, such that `β k < f₀ (p (k + 1))` when
`k + 1 < N`, and `p k` is the only critical point of `f₀` with value in `(c, β k]` for every
`c` below `f₀ (p k)` and above the earlier critical values `f₀ (p i)`. Let the bounds `u k` lie
above `β k` and be at most every critical value above `β k`, and the levels `β' k` be at most
every `b j ≥ u k`, and equal to `β (k + 1)` when `k + 1 < N`. If the first state `x₀` is at level
`β 0` with `c''` below `f₀ (p 0)`, then for every `k < N` the state `k` of the recursion is at
level `β k`, its `c''` lies above every `f₀ (p i)`, `i < k`, and below `f₀ (p k)`, and the round
across `p k` out of it can be taken. -/
theorem iterate_spec {N : ℕ∞} {β : ℕ → ℝ} (hx₀ : x₀.1 = β 0) (hx₀c : x₀.2.S.c'' < f₀ (p 0))
    (hp : ∀ k : ℕ, (k : ℕ∞) < N → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ (p k))
    (hβ : ∀ k : ℕ, (k : ℕ∞) < N → IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (β k))
    (hβp : ∀ k : ℕ, (k : ℕ∞) < N → ((k + 1 : ℕ) : ℕ∞) < N → β k < f₀ (p (k + 1)))
    (hcrit : ∀ k : ℕ, (k : ℕ∞) < N → ∀ c, (∀ i < k, f₀ (p i) < c) → c < f₀ (p k) →
      criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc c (β k) = {p k})
    (hβu : ∀ k : ℕ, (k : ℕ∞) < N → β k < u k)
    (hu : ∀ k : ℕ, (k : ℕ∞) < N → ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, β k < f₀ x → u k ≤ f₀ x)
    (hβ' : ∀ k : ℕ, (k : ℕ∞) < N → ∀ j, u k ≤ b j → β' k ≤ b j)
    (hβ'β : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < N → β' k = β (k + 1)) (k : ℕ) (hk : (k : ℕ∞) < N) :
    (iterate x₀ p u β' k).1 = β k ∧
      (∀ i < k, f₀ (p i) < (iterate x₀ p u β' k).2.S.c'') ∧
      (iterate x₀ p u β' k).2.S.c'' < f₀ (p k) ∧
      (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k) := by
  -- The hypotheses of the round, for a state at level `β k` with `c''` in the gap before `p k`.
  have hcan (k : ℕ) (hk : (k : ℕ∞) < N) (x : Σ β, SteinInductionState ω₀ X₀ f₀ b β)
      (hx : x.1 = β k) (hlt : ∀ i < k, f₀ (p i) < x.2.S.c'') (hgt : x.2.S.c'' < f₀ (p k)) :
      x.2.CanStep (p k) (u k) (β' k) := by
    obtain ⟨γ, st⟩ := x
    obtain rfl : γ = β k := hx
    exact ⟨hp k hk, hgt, hβ k hk, hcrit k hk _ hlt hgt, hβu k hk, hu k hk, hβ' k hk⟩
  induction k with
  | zero =>
    exact ⟨hx₀, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hx₀c,
      hcan 0 hk x₀ hx₀ (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hx₀c⟩
  | succ k ih =>
    have hk' : (k : ℕ∞) < N := lt_of_le_of_lt (by exact_mod_cast k.le_succ) hk
    obtain ⟨-, hlt, hgt, h⟩ := ih hk'
    have hfst : (iterate x₀ p u β' (k + 1)).1 = β (k + 1) := by
      rw [iterate_succ_fst h, hβ'β k hk]
    have hc : (iterate x₀ p u β' (k + 1)).2.S.c'' = ((iterate x₀ p u β' k).2.step h).c'' := by
      rw [iterate_succ_S h, next_S_c'']
    have hmem := (iterate x₀ p u β' k).2.next_S_c''_mem_Ioo h
    rw [next_S_c''] at hmem
    have hβk : (iterate x₀ p u β' k).1 = β k := (ih hk').1
    have hc' : ((iterate x₀ p u β' k).2.step h).c'' < β k := hβk ▸ hmem.2
    have hlt' : ∀ i < k + 1, f₀ (p i) < (iterate x₀ p u β' (k + 1)).2.S.c'' := by
      intro i hi
      rw [hc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hlt i hi).trans (hgt.trans hmem.1)
      · exact hmem.1
    have hgt' : (iterate x₀ p u β' (k + 1)).2.S.c'' < f₀ (p (k + 1)) := by
      rw [hc]
      exact hc'.trans (hβp k hk' hk)
    exact ⟨hfst, hlt', hgt', hcan _ hk _ hfst hlt' hgt'⟩

/-- **The rounds of the recursion over the critical points can be taken**, with the bounds
`SymplecticGeometry.SteinInductionState.roundBound` and the next levels
`SymplecticGeometry.SteinInductionState.roundLevel`. Let `p k`, `k < N`, be nondegenerate
critical points of `f₀`, and `β k` regular values of `f₀`, as
`TauCeti.IsMorse.exists_criticalPoints_levels` gives them: `β k < f₀ (p (k + 1))` when
`k + 1 < N`; `p k` is the only critical point of `f₀` with value in `(c, β k]` for every `c`
below `f₀ (p k)` and above the earlier critical values; every `u` that is at most
`f₀ (p (k + 1))` when `k + 1 < N` is at most every critical value above `β k`; and
`β (k + 1)` is at most every `b j ≥ f₀ (p (k + 1))` when `k + 1 < N`. If the first state `x₀`
is at level `β 0` with `c''` below `f₀ (p 0)`, then for every `k < N` the state `k` of the
recursion is at level `β k`, its `c''` lies above every `f₀ (p i)`, `i < k`, and below
`f₀ (p k)`, and the round across `p k` out of it can be taken. -/
theorem iterate_roundBound_spec {N : ℕ∞} {β : ℕ → ℝ} (hx₀ : x₀.1 = β 0)
    (hx₀c : x₀.2.S.c'' < f₀ (p 0))
    (hp : ∀ k : ℕ, (k : ℕ∞) < N → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ (p k))
    (hβ : ∀ k : ℕ, (k : ℕ∞) < N → IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ (β k))
    (hβp : ∀ k : ℕ, (k : ℕ∞) < N → ((k + 1 : ℕ) : ℕ∞) < N → β k < f₀ (p (k + 1)))
    (hcrit : ∀ k : ℕ, (k : ℕ∞) < N → ∀ c, (∀ i < k, f₀ (p i) < c) → c < f₀ (p k) →
      criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc c (β k) = {p k})
    (hu : ∀ k : ℕ, (k : ℕ∞) < N → ∀ u, (((k + 1 : ℕ) : ℕ∞) < N → u ≤ f₀ (p (k + 1))) →
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, β k < f₀ x → u ≤ f₀ x)
    (hβb : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < N → ∀ j, f₀ (p (k + 1)) ≤ b j → β (k + 1) ≤ b j)
    (k : ℕ) (hk : (k : ℕ∞) < N) :
    let u := roundBound (fun i ↦ f₀ (p i)) β N
    let β' := roundLevel (fun i ↦ f₀ (p i)) β N
    (iterate x₀ p u β' k).1 = β k ∧
      (∀ i < k, f₀ (p i) < (iterate x₀ p u β' k).2.S.c'') ∧
      (iterate x₀ p u β' k).2.S.c'' < f₀ (p k) ∧
      (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k) := by
  intro u _
  refine iterate_spec hx₀ hx₀c hp hβ hβp hcrit (fun k hk ↦ ?_) (fun k hk ↦ hu k hk _ fun h ↦ ?_)
    (fun k _ j hj ↦ ?_) (fun k hk ↦ roundLevel_of_lt hk) k hk
  · by_cases h : ((k + 1 : ℕ) : ℕ∞) < N
    · simpa [u, roundBound_of_lt h] using hβp k hk h
    · simp [u, roundBound_of_not_lt h]
  · simp [u, roundBound_of_lt h]
  · by_cases h : ((k + 1 : ℕ) : ℕ∞) < N
    · rw [roundLevel_of_lt h]
      exact hβb k h j (by simpa [u, roundBound_of_lt h] using hj)
    · rwa [roundLevel_of_not_lt h]

/-- The form of state `k + 1` is the end of the homotopy of round `k`, whether or not the round
can be taken. -/
theorem iterate_succ_S_σ (k : ℕ) :
    (iterate x₀ p u β' (k + 1)).2.S.σ =
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ωt 1 := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_S h, next_S_σ, (iterate x₀ p u β' k).2.roundHomotopy_of_canStep h]
  · rw [iterate_succ_of_not h, (iterate x₀ p u β' k).2.roundHomotopy_ωt_of_not h]

/-- The field of state `k + 1` is the end of the homotopy of round `k`. -/
theorem iterate_succ_S_X (k : ℕ) :
    (iterate x₀ p u β' (k + 1)).2.S.X =
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).Xt 1 := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_S h, next_S_X, (iterate x₀ p u β' k).2.roundHomotopy_of_canStep h]
  · rw [iterate_succ_of_not h, (iterate x₀ p u β' k).2.roundHomotopy_Xt_of_not h]

/-- The function of state `k + 1` is the end of the homotopy of round `k`. -/
theorem iterate_succ_S_f (k : ℕ) :
    (iterate x₀ p u β' (k + 1)).2.S.f =
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ft 1 := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_S h, next_S_f, (iterate x₀ p u β' k).2.roundHomotopy_of_canStep h]
  · rw [iterate_succ_of_not h, (iterate x₀ p u β' k).2.roundHomotopy_ft_of_not h]

section Pieces

variable (x₀ p u β')

/-- **The pieces of the rounds of the recursion**, the forms. Piece `2 k` is the homotopy
`SymplecticGeometry.SteinInductionState.roundHomotopy` of round `k`, out of state `k` across
`p k`, and piece `2 k + 1` is the constant family at its end. -/
noncomputable def pieceω (n : ℕ) (t : unitInterval) : SmoothTwoForm 𝓘(ℝ, E) M :=
  ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2))).ωt
    (if Even n then t else 1)

/-- The forms of a piece, for any `n`. -/
theorem pieceω_def (n : ℕ) (t : unitInterval) :
    pieceω x₀ p u β' n t =
      ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2))).ωt
        (if Even n then t else 1) :=
  (rfl)

/-- **The pieces of the rounds of the recursion**, the fields, as smooth sections: piece `2 k` is
the homotopy of round `k`, and piece `2 k + 1` the constant family at its end. -/
noncomputable def pieceX (n : ℕ) (t : unitInterval) :
    Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
  ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2)))
    |>.isWeinsteinHomotopy.fieldSection (if Even n then t else 1)

/-- The field of a piece, as a function. -/
theorem coe_pieceX (n : ℕ) (t : unitInterval) :
    ⇑(pieceX x₀ p u β' n t) =
      ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2))).Xt
        (if Even n then t else 1) := by
  rw [pieceX, IsWeinsteinHomotopy.coe_fieldSection]

/-- **The pieces of the rounds of the recursion**, the functions: piece `2 k` is the homotopy of
round `k`, and piece `2 k + 1` the constant family at its end. -/
noncomputable def piecef (n : ℕ) (t : unitInterval) : M → ℝ :=
  ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2))).ft
    (if Even n then t else 1)

/-- The functions of a piece, for any `n`. -/
theorem piecef_def (n : ℕ) (t : unitInterval) :
    piecef x₀ p u β' n t =
      ((iterate x₀ p u β' (n / 2)).2.roundHomotopy (p (n / 2)) (u (n / 2)) (β' (n / 2))).ft
        (if Even n then t else 1) :=
  (rfl)

/-- Piece `2 k` has the forms of the homotopy of round `k`. -/
theorem pieceω_two_mul (k : ℕ) :
    pieceω x₀ p u β' (2 * k) = ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ωt := by
  ext1 t
  rw [pieceω_def, show 2 * k / 2 = k by omega]
  simp

/-- Piece `2 k + 1` is constant, at the form at the end of round `k`. -/
theorem pieceω_two_mul_add_one (k : ℕ) :
    pieceω x₀ p u β' (2 * k + 1) =
      fun _ ↦ ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ωt 1 := by
  ext1 t
  rw [pieceω_def, show (2 * k + 1) / 2 = k by omega]
  simp

/-- Piece `2 k` has the fields of the homotopy of round `k`. -/
theorem coe_pieceX_two_mul (k : ℕ) (t : unitInterval) :
    ⇑(pieceX x₀ p u β' (2 * k) t) =
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).Xt t := by
  rw [coe_pieceX, show 2 * k / 2 = k by omega]
  simp

/-- Piece `2 k + 1` is constant, at the field at the end of round `k`. -/
theorem coe_pieceX_two_mul_add_one (k : ℕ) (t : unitInterval) :
    ⇑(pieceX x₀ p u β' (2 * k + 1) t) =
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).Xt 1 := by
  rw [coe_pieceX, show (2 * k + 1) / 2 = k by omega]
  simp

/-- Piece `2 k` has the functions of the homotopy of round `k`. -/
theorem piecef_two_mul (k : ℕ) :
    piecef x₀ p u β' (2 * k) = ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ft := by
  ext1 t
  rw [piecef_def, show 2 * k / 2 = k by omega]
  simp

/-- Piece `2 k + 1` is constant, at the function at the end of round `k`. -/
theorem piecef_two_mul_add_one (k : ℕ) :
    piecef x₀ p u β' (2 * k + 1) =
      fun _ ↦ ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).ft 1 := by
  ext1 t
  rw [piecef_def, show (2 * k + 1) / 2 = k by omega]
  simp

/-- **Each piece of the rounds of the recursion is a Weinstein homotopy.** -/
theorem isWeinsteinHomotopy_piece (n : ℕ) :
    IsWeinsteinHomotopy (pieceω x₀ p u β' n) (fun t ↦ pieceX x₀ p u β' n t)
      (piecef x₀ p u β' n) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa only [pieceω_two_mul, coe_pieceX_two_mul, piecef_two_mul] using
      ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).isWeinsteinHomotopy
  · simpa only [pieceω_two_mul_add_one, coe_pieceX_two_mul_add_one, piecef_two_mul_add_one] using
      IsWeinsteinHomotopy.refl
        ((iterate x₀ p u β' k).2.roundHomotopy (p k) (u k) (β' k)).isWeinsteinStructure_one

/-- The first piece starts at the form of the first state. -/
theorem pieceω_zero_zero : pieceω x₀ p u β' 0 0 = x₀.2.S.σ := by
  have h := congrFun (pieceω_two_mul x₀ p u β' 0) 0
  rw [WeinsteinHomotopyFrom.ωt_zero, iterate_zero] at h
  simpa using h

/-- The first piece starts at the field of the first state. -/
theorem coe_pieceX_zero_zero : ⇑(pieceX x₀ p u β' 0 0) = x₀.2.S.X := by
  have h := coe_pieceX_two_mul x₀ p u β' 0 0
  rw [WeinsteinHomotopyFrom.Xt_zero, iterate_zero] at h
  simpa using h

/-- The first piece starts at the function of the first state. -/
theorem piecef_zero_zero : piecef x₀ p u β' 0 0 = x₀.2.S.f := by
  have h := congrFun (piecef_two_mul x₀ p u β' 0) 0
  rw [WeinsteinHomotopyFrom.ft_zero, iterate_zero] at h
  simpa using h

/-- Each piece starts at the form where the previous one ends. -/
theorem pieceω_succ_zero (n : ℕ) : pieceω x₀ p u β' (n + 1) 0 = pieceω x₀ p u β' n 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [pieceω_two_mul_add_one, pieceω_two_mul]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pieceω_two_mul, pieceω_two_mul_add_one,
      WeinsteinHomotopyFrom.ωt_zero, iterate_succ_S_σ]

/-- Each piece starts at the field where the previous one ends. -/
theorem pieceX_succ_zero (n : ℕ) : pieceX x₀ p u β' (n + 1) 0 = pieceX x₀ p u β' n 1 := by
  refine DFunLike.coe_injective ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coe_pieceX_two_mul_add_one, coe_pieceX_two_mul]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coe_pieceX_two_mul, coe_pieceX_two_mul_add_one,
      WeinsteinHomotopyFrom.Xt_zero, iterate_succ_S_X]

/-- Each piece starts at the function where the previous one ends. -/
theorem piecef_succ_zero (n : ℕ) : piecef x₀ p u β' (n + 1) 0 = piecef x₀ p u β' n 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [piecef_two_mul_add_one, piecef_two_mul]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, piecef_two_mul, piecef_two_mul_add_one,
      WeinsteinHomotopyFrom.ft_zero, iterate_succ_S_f]

end Pieces

section Barriers

/-- A position of state `k` below the level `a` of state `k` is a position of state `k + 1`,
below the level `a` of state `k + 1`. -/
theorem iterate_succ_v_of_lt_a {j : ℕ}
    (hj : (iterate x₀ p u β' k).2.v j < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' (k + 1)).2.v j = (iterate x₀ p u β' k).2.v j ∧
      (iterate x₀ p u β' (k + 1)).2.v j < (iterate x₀ p u β' (k + 1)).2.S.a := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · have hρ := (iterate x₀ p u β' k).2.a_lt_step_ρ h
    have ha := (iterate x₀ p u β' k).2.step_ρ_lt_next_a h
    have hv := (iterate x₀ p u β' k).2.next_v_of_notMem h (j := j) fun h' ↦ by linarith [h'.1]
    rw [iterate_succ_v h, iterate_succ_S h, hv]
    exact ⟨rfl, by linarith⟩
  · rw [iterate_succ_of_not h]
    exact ⟨rfl, hj⟩

/-- A position of state `k` below the level `a` of state `k` stays put in every later state. -/
theorem iterate_v_of_lt_a {j : ℕ}
    (hj : (iterate x₀ p u β' k).2.v j < (iterate x₀ p u β' k).2.S.a) {n : ℕ} (hn : k ≤ n) :
    (iterate x₀ p u β' n).2.v j = (iterate x₀ p u β' k).2.v j := by
  suffices (iterate x₀ p u β' n).2.v j = (iterate x₀ p u β' k).2.v j ∧
      (iterate x₀ p u β' n).2.v j < (iterate x₀ p u β' n).2.S.a from this.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, hj⟩
  | succ n _ ih =>
    obtain ⟨h₁, h₂⟩ := iterate_succ_v_of_lt_a ih.2
    exact ⟨h₁.trans ih.1, h₂⟩

/-- **Where the positions of the recursion lie.** In state `n`, position `j` is either still the
position `j` of the first state `x₀`, or lies below the level `a` of state `n` and above `f₀ (p k)`
for some round `k` with `f₀ (p k) < x₀.2.v j < u k`. So each position moves at most once. -/
theorem iterate_v_eq_or (j n : ℕ) :
    (iterate x₀ p u β' n).2.v j = x₀.2.v j ∨
      ((iterate x₀ p u β' n).2.v j < (iterate x₀ p u β' n).2.S.a ∧
        ∃ k, f₀ (p k) < x₀.2.v j ∧ x₀.2.v j < u k ∧ f₀ (p k) < (iterate x₀ p u β' n).2.v j) := by
  induction n with
  | zero => exact Or.inl (by rw [iterate_zero])
  | succ n ih =>
    by_cases h : (iterate x₀ p u β' n).2.CanStep (p n) (u n) (β' n)
    · rcases ih with hv | ⟨hlt, hk⟩
      · rw [iterate_succ_v h, iterate_succ_S h]
        by_cases hj : (iterate x₀ p u β' n).2.v j ∈
            Ioo (((iterate x₀ p u β' n).2.step h).ρ 1) (u n)
        · have hm := (iterate x₀ p u β' n).2.next_v_mem_Ioo h hj
          have hpn := (iterate x₀ p u β' n).2.apply_lt_step_ρ h
          exact Or.inr ⟨hm.2, n, by linarith [hj.1], hv ▸ hj.2, by linarith [hm.1]⟩
        · exact Or.inl (((iterate x₀ p u β' n).2.next_v_of_notMem h hj).trans hv)
      · obtain ⟨h₁, h₂⟩ := iterate_succ_v_of_lt_a hlt
        exact Or.inr ⟨h₂, h₁ ▸ hk⟩
    · rwa [iterate_succ_of_not h]

/-- **Each position of the recursion is eventually fixed.** -/
theorem exists_iterate_v_eq (j : ℕ) :
    ∃ n, ∀ m ≥ n, (iterate x₀ p u β' m).2.v j = (iterate x₀ p u β' n).2.v j := by
  by_cases h : ∃ n, (iterate x₀ p u β' n).2.v j < (iterate x₀ p u β' n).2.S.a
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, fun m hm ↦ iterate_v_of_lt_a hn hm⟩
  · simp only [not_exists, not_lt] at h
    refine ⟨0, fun m _ ↦ ?_⟩
    rcases iterate_v_eq_or (x₀ := x₀) (p := p) (u := u) (β' := β') j m with hm | ⟨hm, -⟩
    · rw [hm, iterate_zero]
    · exact absurd hm (not_lt.2 (h m))

/-- The positions of state `k + 1` are at most those of state `k`. -/
theorem iterate_succ_v_le (k j : ℕ) :
    (iterate x₀ p u β' (k + 1)).2.v j ≤ (iterate x₀ p u β' k).2.v j := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_v h]
    exact (iterate x₀ p u β' k).2.next_v_le h j
  · rw [iterate_succ_of_not h]

/-- The positions of the states do not rise. -/
theorem antitone_iterate_v (j : ℕ) : Antitone fun k ↦ (iterate x₀ p u β' k).2.v j :=
  antitone_nat_of_succ_le fun k ↦ iterate_succ_v_le k j

variable (x₀ p u β')

/-- **The barriers of the pieces of the rounds of the recursion.** On piece `2 k`, the homotopy of
round `k`, the barrier is constant at the positions of state `k`; on piece `2 k + 1`, the constant
family at its end, it moves linearly from the positions of state `k` to those of state `k + 1`. -/
noncomputable def piecec (n j : ℕ) (t : unitInterval) : ℝ :=
  if Even n then (iterate x₀ p u β' (n / 2)).2.v j
  else (1 - t) * (iterate x₀ p u β' (n / 2)).2.v j + t * (iterate x₀ p u β' (n / 2 + 1)).2.v j

/-- The barrier of a piece, for any `n`. -/
theorem piecec_def (n j : ℕ) (t : unitInterval) :
    piecec x₀ p u β' n j t =
      if Even n then (iterate x₀ p u β' (n / 2)).2.v j
      else (1 - t) * (iterate x₀ p u β' (n / 2)).2.v j +
        t * (iterate x₀ p u β' (n / 2 + 1)).2.v j :=
  (rfl)

/-- The barrier of piece `2 k` is constant, at the positions of state `k`. -/
theorem piecec_two_mul (k : ℕ) :
    piecec x₀ p u β' (2 * k) = fun j _ ↦ (iterate x₀ p u β' k).2.v j := by
  ext j t
  rw [piecec_def, show 2 * k / 2 = k by omega]
  simp

/-- The barrier of piece `2 k + 1` moves linearly from the positions of state `k` to those of
state `k + 1`. -/
theorem piecec_two_mul_add_one (k : ℕ) :
    piecec x₀ p u β' (2 * k + 1) = fun j (t : unitInterval) ↦
      (1 - t) * (iterate x₀ p u β' k).2.v j + t * (iterate x₀ p u β' (k + 1)).2.v j := by
  ext j t
  rw [piecec_def, show (2 * k + 1) / 2 = k by omega]
  simp

/-- **The barrier of each piece of the rounds of the recursion is a regular barrier of it.** -/
theorem isRegularBarrier_piecec (n : ℕ) :
    IsRegularBarrier E (piecef x₀ p u β' n) (piecec x₀ p u β' n) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [piecef_two_mul, piecec_two_mul]
    by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
    · rw [roundHomotopy_of_canStep _ h]
      exact isRegularBarrier_step _ h
    · rw [funext ((iterate x₀ p u β' k).2.roundHomotopy_ft_of_not h)]
      exact isRegularBarrier_const (iterate x₀ p u β' k).2.strictMono_v
        (iterate x₀ p u β' k).2.tendsto_v fun j _ ↦ (iterate x₀ p u β' k).2.isRegularValue_v j
  · rw [piecef_two_mul_add_one, piecec_two_mul_add_one]
    by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
    · rw [roundHomotopy_of_canStep _ h, iterate_succ_v h]
      exact isRegularBarrier_slide _ h
    · have hc : (fun j (t : unitInterval) ↦ (1 - (t : ℝ)) * (iterate x₀ p u β' k).2.v j +
          t * (iterate x₀ p u β' k).2.v j) = fun j _ ↦ (iterate x₀ p u β' k).2.v j := by
        ext j t
        ring
      rw [(iterate x₀ p u β' k).2.roundHomotopy_ft_of_not h, iterate_succ_of_not h, hc]
      exact isRegularBarrier_const (iterate x₀ p u β' k).2.strictMono_v
        (iterate x₀ p u β' k).2.tendsto_v fun j _ ↦ (iterate x₀ p u β' k).2.isRegularValue_v j

/-- The barrier of the first piece starts at the positions of the first state. -/
theorem piecec_zero_zero (j : ℕ) : piecec x₀ p u β' 0 j 0 = x₀.2.v j := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, piecec_two_mul, iterate_zero]

/-- The barrier of each piece starts where the barrier of the previous piece ends. -/
theorem piecec_succ_zero (n j : ℕ) : piecec x₀ p u β' (n + 1) j 0 = piecec x₀ p u β' n j 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [piecec_two_mul_add_one, piecec_two_mul]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, piecec_two_mul, piecec_two_mul_add_one]
    simp

/-- **The barriers are eventually constant at each index.** -/
theorem exists_piecec_eq (j : ℕ) : ∃ y n, ∀ m ≥ n, ∀ t, piecec x₀ p u β' m j t = y := by
  obtain ⟨n, hn⟩ := exists_iterate_v_eq (x₀ := x₀) (p := p) (u := u) (β' := β') j
  refine ⟨(iterate x₀ p u β' n).2.v j, 2 * n, fun m hm t ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [piecec_two_mul]
    exact hn k (by omega)
  · rw [piecec_two_mul_add_one]
    dsimp only
    rw [hn k (by omega), hn (k + 1) (by omega)]
    ring

/-- A lower bound for position `j` in the states `0, …, m` is a lower bound for the barriers at
`j` of the pieces `n < 2 m`. -/
theorem le_piecec_of_lt {m j : ℕ} {y : ℝ} (hy : ∀ k ≤ m, y ≤ (iterate x₀ p u β' k).2.v j)
    {n : ℕ} (hn : n < 2 * m) (t : unitInterval) : y ≤ piecec x₀ p u β' n j t := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [piecec_two_mul]
    exact hy k (by omega)
  · rw [piecec_two_mul_add_one]
    dsimp only
    nlinarith [mul_nonneg (unitInterval.one_sub_nonneg t) (sub_nonneg.2 (hy k (by omega))),
      mul_nonneg (unitInterval.nonneg t) (sub_nonneg.2 (hy (k + 1) (by omega)))]

/-- A lower bound for position `j` in every state is a lower bound for the barriers at `j`. -/
theorem le_piecec {j : ℕ} {y : ℝ} (hy : ∀ k, y ≤ (iterate x₀ p u β' k).2.v j) (n : ℕ)
    (t : unitInterval) : y ≤ piecec x₀ p u β' n j t :=
  le_piecec_of_lt x₀ p u β' (m := n + 1) (fun k _ ↦ hy k) (by omega) t

/-- **A lower bound for the barriers.** Let the bounds `u k` be at most `f₀ (p (k + 1))`, and the
critical values `f₀ (p k)` increase. If the first position `j` lies below `f₀ (p (k + 1))`, and
at or above `f₀ (p k)` unless `k = 0`, then the barriers at `j` stay at or above the smaller of
that position and `f₀ (p k)`. -/
theorem min_le_piecec (hu : ∀ k, u k ≤ f₀ (p (k + 1))) (hp : Monotone fun k ↦ f₀ (p k))
    {j k : ℕ} (hk : k = 0 ∨ f₀ (p k) ≤ x₀.2.v j) (hk' : x₀.2.v j < f₀ (p (k + 1))) (n : ℕ)
    (t : unitInterval) : min (x₀.2.v j) (f₀ (p k)) ≤ piecec x₀ p u β' n j t := by
  refine le_piecec x₀ p u β' (fun m ↦ ?_) n t
  rcases iterate_v_eq_or (x₀ := x₀) (p := p) (u := u) (β' := β') j m with hm | ⟨-, i, hi, hi', hm⟩
  · exact hm ▸ min_le_left _ _
  · obtain rfl : i = k := by
      rcases lt_trichotomy i k with h | rfl | h
      · rcases hk with rfl | hk
        · omega
        · linarith [hu i, hp (show i + 1 ≤ k by omega)]
      · rfl
      · linarith [hp (show k + 1 ≤ i by omega)]
    exact (min_le_right _ _).trans hm.le

/-- **The barriers are large at large indices.** Let the bounds `u k` be at most `f₀ (p (k + 1))`,
and the critical values `f₀ (p k)` increase and tend to infinity. Then for every `C`, the barriers
at all large indices stay at or above `C` in every piece and at every time. -/
theorem eventually_le_piecec (hu : ∀ k, u k ≤ f₀ (p (k + 1))) (hp : Monotone fun k ↦ f₀ (p k))
    (hpt : Tendsto (fun k ↦ f₀ (p k)) atTop atTop) (C : ℝ) :
    ∀ᶠ j in atTop, ∀ n t, C ≤ piecec x₀ p u β' n j t := by
  obtain ⟨K, hK⟩ := (hpt.eventually_ge_atTop C).exists
  filter_upwards [x₀.2.tendsto_v.eventually_ge_atTop (max C (f₀ (p K)))] with j hj n t
  refine le_piecec x₀ p u β' (fun m ↦ ?_) n t
  rcases iterate_v_eq_or (x₀ := x₀) (p := p) (u := u) (β' := β') j m with hm | ⟨-, i, -, hi', hm⟩
  · exact hm ▸ (le_max_left _ _).trans hj
  · refine le_trans (not_lt.1 fun hiC ↦ ?_) hm.le
    have hiK : i < K := lt_of_not_ge fun h ↦ (hK.trans (hp h)).not_gt hiC
    linarith [hu i, hp (show i + 1 ≤ K by omega), le_max_right C (f₀ (p K))]

end Barriers
end SteinInductionState

end SymplecticGeometry

open Set Filter

namespace TauCeti.IsMorse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {f : M → ℝ}
  {b : ℕ → ℝ}

/-- **The critical points and the levels of the recursion over the critical points.** Let `f` be
a proper Morse function, bounded below, on a nonempty manifold modelled on `E`, injective on its
critical points, and `b` a monotone sequence of regular values of `f` tending to
infinity. Then there are `N : ℕ∞` with `0 < N`, points `p k` and levels `β k` such that
* the `p k` with `k < N` are the critical points of `f`, listed by strictly increasing value,
  each nondegenerate, and `f (p 0)` is the minimum of `f`;
* for `k < N`, `β k` is a regular value of `f` above `f (p k)`, below `f (p (k + 1))` when
  `k + 1 < N`, no `b j` lies in `(f (p k), β k)`, and `β k` is one of the `b j` as soon as some
  `b j` lies above `f (p k)` and below the next critical value;
* for `k < N`, `p k` is the only critical point with value in `(c, β k]` for every `c` below
  `f (p k)` and above the earlier critical values, and every critical value above `β k` is at
  least `f (p (k + 1))` when `k + 1 < N`, while there is none when `k + 1 = N`;
* for `k + 1 < N`, `β (k + 1)` is at most every `b j ≥ f (p (k + 1))`. -/
theorem exists_criticalPoints_levels [Nonempty M] (hf : IsMorse 𝓘(ℝ, E) f)
    (hp : IsProperMap f) (hbdd : BddBelow (range f)) (hinj : InjOn f (criticalPoints 𝓘(ℝ, E) f))
    (hb : Monotone b) (hb' : Tendsto b atTop atTop)
    (hbreg : ∀ j, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (b j)) :
    ∃ (N : ℕ∞) (p : ℕ → M) (β : ℕ → ℝ), 0 < N ∧
      (∀ k : ℕ, (k : ℕ∞) < N → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (p k)) ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, ∃ k : ℕ, (k : ℕ∞) < N ∧ p k = x) ∧
      (∀ i j : ℕ, i < j → (j : ℕ∞) < N → f (p i) < f (p j)) ∧
      (∀ x, f (p 0) ≤ f x) ∧
      (∀ k : ℕ, (k : ℕ∞) < N →
        IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (β k) ∧ f (p k) < β k ∧
        (((k + 1 : ℕ) : ℕ∞) < N → β k < f (p (k + 1))) ∧
        (∀ j, b j ∉ Ioo (f (p k)) (β k)) ∧
        (∀ j, f (p k) < b j → (((k + 1 : ℕ) : ℕ∞) < N → b j < f (p (k + 1))) → β k ∈ range b) ∧
        (∀ c, (∀ i < k, f (p i) < c) → c < f (p k) →
          criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioc c (β k) = {p k}) ∧
        (∀ u, (((k + 1 : ℕ) : ℕ∞) < N → u ≤ f (p (k + 1))) →
          ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, β k < f x → u ≤ f x)) ∧
      ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < N → ∀ j, f (p (k + 1)) ≤ b j → β (k + 1) ≤ b j := by
  classical
  set C := criticalPoints 𝓘(ℝ, E) f
  obtain ⟨N, p, hN, hnd, hsurj, hlt', hmin, hnext'⟩ :=
    hf.exists_strictMono_criticalPoints hp hbdd hinj
  have hpC {k : ℕ} (h : (k : ℕ∞) < N) : p k ∈ C := (hnd k h).mem_criticalPoints
  have hlt {i j : ℕ} (hij : i < j) (hj : (j : ℕ∞) < N) : f (p i) < f (p j) := hlt' i j hij hj
  have hnext {k : ℕ} (hk : (k : ℕ∞) < N) {x : M} (hx : x ∈ C) (hkx : f (p k) < f x) :
      ((k + 1 : ℕ) : ℕ∞) < N ∧ f (p (k + 1)) ≤ f x := hnext' k hk x hx hkx
  -- The levels: the first `b j` above `f (p k)`, or the middle of the gap when that `b j` is not
  -- below the next critical value.
  have hex (k : ℕ) : ∃ j, f (p k) < b j := (hb'.eventually_gt_atTop (f (p k))).exists
  let m : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  let β : ℕ → ℝ := fun k ↦ if ((k + 1 : ℕ) : ℕ∞) < N ∧ f (p (k + 1)) ≤ b (m k) then
    (f (p k) + f (p (k + 1))) / 2 else b (m k)
  have hm (k : ℕ) : f (p k) < b (m k) := Nat.find_spec (hex k)
  have hm_le {k j : ℕ} (h : f (p k) < b j) : b (m k) ≤ b j := hb (Nat.find_min' _ h)
  have hβm (k : ℕ) : β k ≤ b (m k) := by
    simp only [β]
    split_ifs with h
    · linarith [hlt k.lt_succ_self h.1, h.2]
    · rfl
  have hβgt {k : ℕ} : f (p k) < β k := by
    simp only [β]
    split_ifs with h
    · linarith [hlt k.lt_succ_self h.1]
    · exact hm k
  have hβlt {k : ℕ} (h : ((k + 1 : ℕ) : ℕ∞) < N) : β k < f (p (k + 1)) := by
    simp only [β]
    split_ifs with h'
    · linarith [hlt k.lt_succ_self h]
    · exact not_le.1 fun h'' ↦ h' ⟨h, h''⟩
  have hβb {k : ℕ} (j : ℕ) : b j ∉ Ioo (f (p k)) (β k) := fun hj ↦
    (hj.2.trans_le (hβm k)).not_ge (hm_le hj.1)
  refine ⟨N, p, β, hN, hnd, hsurj, hlt', hmin, fun k hk ↦ ⟨?_, hβgt, hβlt, hβb, ?_, ?_, ?_⟩, ?_⟩
  · -- `β k` is regular: it is a `b j`, or a level inside the gap, which holds no critical value.
    simp only [β]
    split_ifs with h
    · refine isRegularValue_iff_notMem_image_criticalPoints.2 ?_
      rintro ⟨x, hx, hxv⟩
      have h₁ := hlt k.lt_succ_self h.1
      have h₂ := (hnext hk hx (by linarith)).2
      linarith
    · exact hbreg _
  · intro j hj hjn
    refine ⟨m k, ?_⟩
    simp only [β]
    split_ifs with h
    · exact absurd (hjn h.1) (h.2.trans (hm_le hj)).not_gt
    · rfl
  · intro c hc hck
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_singleton_iff]
    refine ⟨fun ⟨hx, hcx, hxβ⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hpC hk, hck, hβgt.le⟩⟩
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    rcases lt_trichotomy i k with h | rfl | h
    · exact absurd hcx (hc i h).not_gt
    · rfl
    · obtain ⟨hk', h'⟩ := hnext hk hx (hlt h hi)
      exact absurd (hβlt hk') (not_lt.2 (h'.trans hxβ))
  · intro u hun x hx hxβ
    obtain ⟨hk', h'⟩ := hnext hk hx (hβgt.trans hxβ)
    exact (hun hk').trans h'
  · -- A `b j` is a regular value, so it is not the critical value `f (p (k + 1))`.
    intro k hk j hj
    have hne : b j ≠ f (p (k + 1)) := fun h ↦
      isRegularValue_iff_notMem_image_criticalPoints.1 (hbreg j) ⟨_, hpC hk, h.symm⟩
    exact not_lt.1 fun h ↦ hβb (k := k + 1) j ⟨lt_of_le_of_ne hj hne.symm, h⟩

end TauCeti.IsMorse

end
