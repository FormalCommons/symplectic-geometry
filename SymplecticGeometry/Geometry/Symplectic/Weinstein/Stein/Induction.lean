/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Stage
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.End
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
import SymplecticGeometry.Order.Filter.AtTopBot.Archimedean
import SymplecticGeometry.Order.SuccPred.LinearLocallyFinite
import SymplecticGeometry.Topology.Maps.Proper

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
* `SymplecticGeometry.SteinInductionState.exists_steinSublevelStep`: one round of the recursion.
  From a state it gives a step across the next critical point with the constant barrier of the
  positions, then a slide of the positions down into the margin above the step, as a barrier of
  the constant family at the end of the step, and the state after both.
* `SymplecticGeometry.SteinInductionState.exists_isWeinsteinHomotopy_isSteinStructureOn_top`:
  the end step, once the function of the stage has no critical point at or above its level `l`.
  It applies
  `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top`
  to the stage, with the positions from the first one at or above `a` on as its barrier levels,
  and keeps the positions below `a` fixed in time.
* `TauCeti.IsMorse.exists_criticalPoints_levels`: the data that the rounds of the recursion take,
  fixed in advance. For a proper Morse function bounded below and injective on its critical
  points, and levels `b`, it lists the critical points `p k`, `k < N`, by increasing value, and
  gives for each a regular level `β k` above `f (p k)` and below the next critical value, with
  no `b j` in between, such that the hypotheses of
  `SymplecticGeometry.SteinInductionState.exists_steinSublevelStep` hold at `p k` and `β k`.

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

/-- **One round of the recursion over the critical points.** Let `st` be a state at level `β`
on a Hausdorff manifold, `p` a nondegenerate critical point of `f₀` above the level `c''` of
its stage, with `p` the only critical point of `f₀` with value in `(c'', β]`, and `β` a regular
value of `f₀`. Let `u > β` be at most every critical value of `f₀` above `β`, and `β'` a level at
most every `b j ≥ u`. Then there are
* a step `s` across `p` out of the stage of `st`, with the constant regular barrier `v`;
* a state `st'` at level `β'`, whose stage is the end `(s.ωt 1, s.Xt 1, s.ft 1)` of the step,
  with almost complex structure `s.J'`, open set `s.O'` and level `c''` those of the step, and
  whose level `a` lies above `s.ρ 1`, itself above the level `a` of `st`, and whose level `l`
  lies below `u`;
* the slide of the positions `v` of `st` to the positions `v'` of `st'`, moving linearly at
  the end of the step, as a regular barrier of the constant family: `v' j = v j` when
  `v j ∉ (s.ρ 1, u)`, and otherwise `v' j` lies in `(s.ρ 1, a')`, at most `v j`, for the
  level `a'` of `st'`.

When `f₀` has no critical point above `β`, every `u > β` qualifies. -/
theorem exists_steinSublevelStep [T2Space M] {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ p) (hpc : st.S.c'' < f₀ p)
    (hβ : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ β)
    (hcrit : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc st.S.c'' β = {p}) {u β' : ℝ}
    (hβu : β < u) (hu : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, β < f₀ x → u ≤ f₀ x)
    (hβ' : ∀ j, u ≤ b j → β' ≤ b j) :
    ∃ s : SteinSublevelStep st.S.J st.S.σ st.S.X st.S.f st.S.a β p,
      ∃ st' : SteinInductionState ω₀ X₀ f₀ b β',
        IsRegularBarrier E s.ft (fun j _ ↦ st.v j) ∧
        IsRegularBarrier E (fun _ ↦ s.ft 1) (fun j t ↦ (1 - t) * st.v j + t * st'.v j) ∧
        st'.S.σ = s.ωt 1 ∧ st'.S.X = s.Xt 1 ∧ st'.S.f = s.ft 1 ∧ st'.S.J = s.J' ∧
        st'.S.O = s.O' ∧ st'.S.c'' = s.c'' ∧ st.S.a < s.ρ 1 ∧ s.ρ 1 < st'.S.a ∧ st'.S.l < u ∧
        (∀ j, st.v j ∉ Ioo (s.ρ 1) u → st'.v j = st.v j) ∧
        ∀ j, st.v j ∈ Ioo (s.ρ 1) u → st'.v j ∈ Ioo (s.ρ 1) st'.S.a ∧ st'.v j ≤ st.v j := by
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
    hfix, fun j hj ↦ by simpa [S'] using hmove j hj⟩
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

end SteinInductionState

end SymplecticGeometry

namespace TauCeti.IsMorse

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {f : M → ℝ}
  {b : ℕ → ℝ}

/-- **The critical points and the levels of the recursion over the critical points.** Let `f` be
a proper Morse function, bounded below, on a nonempty manifold modelled on `E`, injective on its
critical points, and `b` a strictly increasing sequence of regular values of `f` tending to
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
    (hb : StrictMono b) (hb' : Tendsto b atTop atTop)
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
  -- The enumeration of the critical points by value, extended to `ℕ` by a minimum point.
  obtain ⟨N, e, he⟩ := hinj.exists_equiv_strictMono_of_finite_inter_preimage_Iic
    (hf.finite_criticalPoints_inter_preimage_Iic hp hbdd)
  obtain ⟨x₀, hx₀⟩ := hp.exists_isMinOn_of_bddBelow hbdd
  have hx₀C : x₀ ∈ C := hx₀.mem_criticalPoints BoundarylessManifold.isInteriorPoint
  let p : ℕ → M := fun k ↦ if h : (k : ℕ∞) < N then (e ⟨k, h⟩ : M) else x₀
  have hpe {k : ℕ} (h : (k : ℕ∞) < N) : p k = e ⟨k, h⟩ := by simp [p, h]
  have hpC {k : ℕ} (h : (k : ℕ∞) < N) : p k ∈ C := hpe h ▸ (e ⟨k, h⟩).property
  have hlt {i j : ℕ} (hij : i < j) (hj : (j : ℕ∞) < N) : f (p i) < f (p j) := by
    have hi : (i : ℕ∞) < N := (Nat.cast_lt.2 hij).trans hj
    rw [hpe hi, hpe hj]
    exact he (Subtype.mk_lt_mk.2 hij)
  have hsurj : ∀ x ∈ C, ∃ k : ℕ, (k : ℕ∞) < N ∧ p k = x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    exact ⟨k, k.property, by rw [hpe k.property, hk]⟩
  -- A critical value above `f (p k)` is at least the next one.
  have hnext {k : ℕ} (hk : (k : ℕ∞) < N) {x : M} (hx : x ∈ C) (hkx : f (p k) < f x) :
      ((k + 1 : ℕ) : ℕ∞) < N ∧ f (p (k + 1)) ≤ f x := by
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    have hki : k < i := not_le.1 fun h ↦ by
      rcases h.lt_or_eq with h | rfl
      · exact (hlt h hk).not_gt hkx
      · exact hkx.false
    refine ⟨(Nat.cast_le.2 hki).trans_lt hi, ?_⟩
    rcases (Nat.succ_le_of_lt hki).lt_or_eq with h | h
    · exact (hlt h hi).le
    · subst h; exact le_rfl
  have hmin : ∀ x, f (p 0) ≤ f x := fun x ↦ by
    obtain ⟨i, hi, hix⟩ := hsurj x₀ hx₀C
    refine le_trans ?_ (hix ▸ hx₀ (mem_univ x))
    rcases i.eq_zero_or_pos with rfl | h
    · rfl
    · exact (hlt h hi).le
  -- The levels: the first `b j` above `f (p k)`, or the middle of the gap when that `b j` is not
  -- below the next critical value.
  have hex (k : ℕ) : ∃ j, f (p k) < b j := (hb'.eventually_gt_atTop (f (p k))).exists
  let m : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  let β : ℕ → ℝ := fun k ↦ if ((k + 1 : ℕ) : ℕ∞) < N ∧ f (p (k + 1)) ≤ b (m k) then
    (f (p k) + f (p (k + 1))) / 2 else b (m k)
  have hm (k : ℕ) : f (p k) < b (m k) := Nat.find_spec (hex k)
  have hm_le {k j : ℕ} (h : f (p k) < b j) : b (m k) ≤ b j := hb.monotone (Nat.find_min' _ h)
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
  refine ⟨N, p, β, zero_le.trans_lt (hsurj x₀ hx₀C).choose_spec.1,
    fun k hk ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hpC hk), hsurj,
    fun i j hij hj ↦ hlt hij hj, hmin, fun k hk ↦ ⟨?_, hβgt, hβlt, hβb, ?_, ?_, ?_⟩, ?_⟩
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
