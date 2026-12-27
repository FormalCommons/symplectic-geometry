/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine

/-!
# The glued flow lines on the simplex

Let `ℓ₁` and `ℓ₂` be flow lines on the simplex (`Floer.SimplexFlowLine n`) with
`ℓ₁.endVertex = ℓ₂.startVertex = b`, the flow lines of two consecutive cylinders of a broken
trajectory. Along a flow line each `tan (π x_k / 2)` is multiplied by `exp (-π² s)` in time `s`
(`Floer.SimplexFlowLine.tan_pi_mul_apply_div_two`), so each coordinate evolves by itself. The line
`ℓ₁` moves only the coordinates `k < n - b`, which tend to `0` at `+∞`, and `ℓ₂` only the
coordinates `k ≥ n - b`, which tend to `1` at `-∞`. The glued line with neck length `R`,
`Floer.SimplexFlowLine.glue ℓ₁ ℓ₂ R`, is the line through the point
`Floer.SimplexFlowLine.gluePoint ℓ₁ ℓ₂ R` whose coordinates `k < n - b` are those of `ℓ₁ R` and
the others those of `ℓ₂ (-R)`. In the coordinates `tan (π x_k / 2)`, its point at time `0` is that
of `ℓ₁` at time `0` times `exp (-π² R)` on the coordinates that `ℓ₁` moves, and that of `ℓ₂` at
time `0` times `exp (π² R)` on those that `ℓ₂` moves
(`Floer.SimplexFlowLine.tan_pi_mul_glue_apply_zero_div_two_of_lt`,
`Floer.SimplexFlowLine.tan_pi_mul_glue_apply_zero_div_two_of_le`). This point lies in
the simplex once `R` is large (`Floer.SimplexFlowLine.eventually_gluePoint_mem_orderPolytope`),
and for such `R`

* the glued line runs from the start vertex of `ℓ₁` to the end vertex of `ℓ₂`
  (`Floer.SimplexFlowLine.startVertex_glue`, `Floer.SimplexFlowLine.endVertex_glue`);
* its coordinates `k < n - b` at time `s` are those of `ℓ₁` at `s + R`, and the others those of
  `ℓ₂` at `s - R` (`Floer.SimplexFlowLine.glue_apply_of_lt`,
  `Floer.SimplexFlowLine.glue_apply_of_le`), so that translated by `-R` it tends to `ℓ₁` and
  translated by `R` it tends to `ℓ₂` as `R → ∞` (`Floer.SimplexFlowLine.tendsto_glue_sub`,
  `Floer.SimplexFlowLine.tendsto_glue_add`);
* on the neck, at the times `s` with `R + s` and `R - s` large, it is near the common vertex `b`
  (`Floer.SimplexFlowLine.tendsto_glue_neck`), so that the almost complex structures and the
  Hamiltonians of a family `σ : JHSimplex ω n` along it are eventually those of the vertex `b`
  (`Floer.SimplexFlowLine.eventually_J_glue_eq_vertexJ`,
  `Floer.SimplexFlowLine.eventually_H_glue_eq_vertexH`, from
  `Floer.JHSimplex.eventually_J_eq_vertexJ_of_tendsto`). There the Floer equation along the glued
  line is the cylindrical equation of the vertex.

A flow line is moved off its face by barycentric coordinates `c : Fin (n + 1) → ℝ`, nonnegative
with sum at most `1`: `Floer.SimplexFlowLine.moveOff ℓ c` is the line through the point of
barycentric coordinates `(1 - ∑ c) • λ + c`, with `λ` those of `ℓ 0`
(`Floer.SimplexFlowLine.simplexCoordsToBary_moveOff_apply_zero`). At a vertex `v` that the
barycentric coordinates of `ℓ 0` miss, the moved line has the coordinate `c v`
(`Floer.SimplexFlowLine.simplexCoordsToBary_moveOff_apply_zero_of_eq_zero`); `c = 0` keeps the
line (`Floer.SimplexFlowLine.moveOff_zero`). The statements on the neck above are about the glued
line itself: a coordinate that the moved line makes positive at time `0` is multiplied by
`exp (π² R)` in `tan (π x / 2)` at time `-R`, so for `moveOff (glue ℓ₁ ℓ₂ R) c` they need a bound
on `c` in terms of `exp (-π² R)`, which this file does not treat.

## Main definitions

* `Floer.SimplexFlowLine.glue ℓ₁ ℓ₂ R`: the line glued from `ℓ₁` and `ℓ₂` with neck length `R`.
* `Floer.SimplexFlowLine.moveOff ℓ c`: the line `ℓ` moved off its face by `c`.

## Main results

* `Floer.SimplexFlowLine.tendsto_glue_neck`: on the neck, the glued line tends to the common
  vertex.
* `Floer.SimplexFlowLine.eventually_J_glue_eq_vertexJ`: on the neck, the almost complex
  structure along the glued line is that of the common vertex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C (the glued flow lines `ℓ_{α,w}`)
-/

public section

open Filter Finset Set TauCeti
open scoped Topology

namespace SymplecticGeometry

namespace Floer

namespace SimplexFlowLine

variable {n : ℕ}

/-! ### The glued line -/

section Glue

variable (ℓ₁ ℓ₂ : SimplexFlowLine n)

/-- The point at time `0` of the line glued from `ℓ₁` and `ℓ₂` with neck length `R`: its
coordinates `k < n - ℓ₁.endVertex` are those of `ℓ₁ R`, the others those of `ℓ₂ (-R)`. -/
noncomputable def gluePoint (R : ℝ) : Fin n → ℝ :=
  fun k ↦ if n ≤ (ℓ₁.endVertex : ℕ) + k then ℓ₂ (-R) k else ℓ₁ R k

theorem gluePoint_apply (R : ℝ) (k : Fin n) :
    gluePoint ℓ₁ ℓ₂ R k = if n ≤ (ℓ₁.endVertex : ℕ) + k then ℓ₂ (-R) k else ℓ₁ R k :=
  (rfl)

variable {ℓ₁ ℓ₂}

/-- For a large neck length, the glued point lies in the simplex: the coordinates that `ℓ₁`
moves are then near `0`, and those that `ℓ₂` moves near `1`. -/
theorem eventually_gluePoint_mem_orderPolytope (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ R in atTop, gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n) := by
  have h₁ : ∀ᶠ R in atTop, ∀ k : Fin n, ¬n ≤ (ℓ₁.endVertex : ℕ) + k → ℓ₁ R k < 1 / 2 :=
    eventually_all.2 fun k ↦ by
      by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
      · exact Eventually.of_forall fun _ h ↦ (h hk).elim
      have := tendsto_pi_nhds.1 ℓ₁.tendsto_atTop k
      rw [simplexVertex_apply, ite_eq_right hk] at this
      exact (this.eventually (gt_mem_nhds (by norm_num))).mono fun _ h _ ↦ h
  have h₂ : ∀ᶠ R in atTop, ∀ k : Fin n, n ≤ (ℓ₁.endVertex : ℕ) + k → 1 / 2 < ℓ₂ (-R) k :=
    eventually_all.2 fun k ↦ by
      by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
      · have := (tendsto_pi_nhds.1 (SimplexFlowLine.tendsto_atBot ℓ₂) k).comp
          tendsto_neg_atTop_atBot
        rw [simplexVertex_apply, ite_eq_left (hb ▸ hk)] at this
        exact (this.eventually (lt_mem_nhds (by norm_num))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [h₁, h₂] with R h₁ h₂
  refine mem_orderPolytope.2 ⟨fun k ↦ ?_, fun k k' hkk' ↦ ?_⟩
  · rw [gluePoint_apply]
    split_ifs
    exacts [ℓ₂.apply_mem_Icc _ k, ℓ₁.apply_mem_Icc _ k]
  have : (k : ℕ) ≤ k' := hkk'
  simp only [gluePoint_apply]
  split_ifs with hk hk'
  · exact monotone_of_mem_orderPolytope (ℓ₂.apply_mem_orderPolytope _) hkk'
  · omega
  · linarith [h₁ k hk, h₂ k' (by assumption)]
  · exact monotone_of_mem_orderPolytope (ℓ₁.apply_mem_orderPolytope _) hkk'

variable (ℓ₁ ℓ₂) in
open Classical in
/-- The **glued flow line** of `ℓ₁` and `ℓ₂` with neck length `R`: the flow line through
`gluePoint ℓ₁ ℓ₂ R`, when that point lies in the simplex, as it does for large `R` if
`ℓ₁.endVertex = ℓ₂.startVertex` (`eventually_gluePoint_mem_orderPolytope`); otherwise the
constant line at the end vertex of `ℓ₁`. -/
noncomputable def glue (R : ℝ) : SimplexFlowLine n :=
  if h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n) then through _ h
  else through _ (simplexVertex_mem n ℓ₁.endVertex)

theorem glue_of_mem {R : ℝ} (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) :
    glue ℓ₁ ℓ₂ R = through _ h := by
  rw [glue, dite_eq_left h]

/-- The coordinates `k < n - b` of the glued line at time `s` are those of `ℓ₁` at `s + R`. -/
theorem glue_apply_of_lt {R : ℝ} (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) (s : ℝ)
    {k : Fin n} (hk : ¬n ≤ (ℓ₁.endVertex : ℕ) + k) : glue ℓ₁ ℓ₂ R s k = ℓ₁ (s + R) k := by
  rw [glue_of_mem h, through_apply, simplexFlow_apply, gluePoint_apply, ite_eq_right hk,
    ← vadd_apply_zero R ℓ₁, ← vadd_apply R ℓ₁ s, (R +ᵥ ℓ₁).apply_eq_simplexFlow s,
    simplexFlow_apply]

/-- The coordinates `k ≥ n - b` of the glued line at time `s` are those of `ℓ₂` at `s - R`. -/
theorem glue_apply_of_le {R : ℝ} (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) (s : ℝ)
    {k : Fin n} (hk : n ≤ (ℓ₁.endVertex : ℕ) + k) : glue ℓ₁ ℓ₂ R s k = ℓ₂ (s - R) k := by
  rw [glue_of_mem h, through_apply, simplexFlow_apply, gluePoint_apply, ite_eq_left hk,
    sub_eq_add_neg, ← vadd_apply_zero (-R) ℓ₂, ← vadd_apply (-R) ℓ₂ s,
    (-R +ᵥ ℓ₂).apply_eq_simplexFlow s, simplexFlow_apply]

/-- At time `0`, on the coordinates `k < n - b`, `tan (π x_k / 2)` of the glued line is that of
`ℓ₁` times `exp (-π² R)`. -/
theorem tan_pi_mul_glue_apply_zero_div_two_of_lt {R : ℝ}
    (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) {k : Fin n}
    (hk : ¬n ≤ (ℓ₁.endVertex : ℕ) + k) :
    Real.tan (Real.pi * glue ℓ₁ ℓ₂ R 0 k / 2) =
      Real.exp (-Real.pi ^ 2 * R) * Real.tan (Real.pi * ℓ₁ 0 k / 2) := by
  rw [glue_apply_of_lt h 0 hk, zero_add, tan_pi_mul_apply_div_two]

/-- At time `0`, on the coordinates `k ≥ n - b`, `tan (π x_k / 2)` of the glued line is that of
`ℓ₂` times `exp (π² R)`. -/
theorem tan_pi_mul_glue_apply_zero_div_two_of_le {R : ℝ}
    (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) {k : Fin n}
    (hk : n ≤ (ℓ₁.endVertex : ℕ) + k) :
    Real.tan (Real.pi * glue ℓ₁ ℓ₂ R 0 k / 2) =
      Real.exp (Real.pi ^ 2 * R) * Real.tan (Real.pi * ℓ₂ 0 k / 2) := by
  rw [glue_apply_of_le h 0 hk, tan_pi_mul_apply_div_two, zero_sub, mul_neg, neg_mul, neg_neg]

/-- The glued line starts at the start vertex of `ℓ₁`. -/
theorem startVertex_glue (hb : ℓ₁.endVertex = ℓ₂.startVertex) {R : ℝ}
    (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) :
    (glue ℓ₁ ℓ₂ R).startVertex = ℓ₁.startVertex := by
  refine startVertex_eq_startVertex_iff.2 fun k ↦ ?_
  have hba : (ℓ₁.endVertex : ℕ) ≤ ℓ₁.startVertex := ℓ₁.endVertex_le_startVertex
  rw [ℓ₁.apply_pos_iff_le_startVertex_add]
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · rw [glue_apply_of_le h 0 hk, ℓ₂.apply_pos_iff_le_startVertex_add, ← hb]
    omega
  · rw [glue_apply_of_lt h 0 hk, ℓ₁.apply_pos_iff_le_startVertex_add]

/-- The glued line ends at the end vertex of `ℓ₂`. -/
theorem endVertex_glue (hb : ℓ₁.endVertex = ℓ₂.startVertex) {R : ℝ}
    (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) :
    (glue ℓ₁ ℓ₂ R).endVertex = ℓ₂.endVertex := by
  refine endVertex_eq_endVertex_iff.2 fun k ↦ ?_
  have hcb : (ℓ₂.endVertex : ℕ) ≤ ℓ₂.startVertex := ℓ₂.endVertex_le_startVertex
  rw [ℓ₂.apply_eq_one_iff_le_endVertex_add]
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · rw [glue_apply_of_le h 0 hk, ℓ₂.apply_eq_one_iff_le_endVertex_add]
  · rw [glue_apply_of_lt h 0 hk, ℓ₁.apply_eq_one_iff_le_endVertex_add]
    rw [hb] at hk
    omega

/-- Translated by `-R`, the glued line tends to `ℓ₁` as the neck length `R` tends to `∞`. -/
theorem tendsto_glue_sub (hb : ℓ₁.endVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun R ↦ glue ℓ₁ ℓ₂ R (s - R)) atTop (𝓝 (ℓ₁ s)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  have hmem := eventually_gluePoint_mem_orderPolytope hb
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · have hlim : Tendsto (fun R ↦ s - R - R) atTop atBot :=
      Filter.tendsto_atBot.2 fun c ↦ (eventually_ge_atTop ((s - c) / 2)).mono fun R hR ↦ by linarith
    have := (tendsto_pi_nhds.1 (SimplexFlowLine.tendsto_atBot ℓ₂) k).comp hlim
    rw [simplexVertex_apply, ite_eq_left (hb ▸ hk),
      ← (ℓ₁.apply_eq_one_iff_le_endVertex_add s k).2 hk]
      at this
    exact this.congr' (hmem.mono fun R h ↦ (glue_apply_of_le h _ hk).symm)
  · exact tendsto_const_nhds.congr' (hmem.mono fun R h ↦
      (by rw [glue_apply_of_lt h _ hk, sub_add_cancel] : glue ℓ₁ ℓ₂ R (s - R) k = ℓ₁ s k).symm)

/-- Translated by `R`, the glued line tends to `ℓ₂` as the neck length `R` tends to `∞`. -/
theorem tendsto_glue_add (hb : ℓ₁.endVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun R ↦ glue ℓ₁ ℓ₂ R (s + R)) atTop (𝓝 (ℓ₂ s)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  have hmem := eventually_gluePoint_mem_orderPolytope hb
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · exact tendsto_const_nhds.congr' (hmem.mono fun R h ↦
      (by rw [glue_apply_of_le h _ hk, add_sub_cancel_right] :
        glue ℓ₁ ℓ₂ R (s + R) k = ℓ₂ s k).symm)
  · have hlim : Tendsto (fun R ↦ s + R + R) atTop atTop :=
      Filter.tendsto_atTop.2 fun c ↦ (eventually_ge_atTop ((c - s) / 2)).mono fun R hR ↦ by linarith
    have := (tendsto_pi_nhds.1 ℓ₁.tendsto_atTop k).comp hlim
    have h0 : ℓ₂ s k = 0 := le_antisymm
      (not_lt.1 (mt (ℓ₂.apply_pos_iff_le_startVertex_add s k).1 (hb ▸ hk)))
      (ℓ₂.apply_mem_Icc s k).1
    rw [simplexVertex_apply, ite_eq_right hk, ← h0] at this
    exact this.congr' (hmem.mono fun R h ↦ (glue_apply_of_lt h _ hk).symm)

/-- **The glued line on the neck.** At the times `s` of the line glued with neck length `R`, as
`R + s` and `R - s` both tend to `∞`, the glued line tends to the common vertex of `ℓ₁` and `ℓ₂`.
The filter is that of the pairs `(R, s)`. -/
theorem tendsto_glue_neck (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun p : ℝ × ℝ ↦ glue ℓ₁ ℓ₂ p.1 p.2)
      (comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertex n ℓ₁.endVertex)) := by
  set F := comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop)
  have hplus : Tendsto (fun p : ℝ × ℝ ↦ p.1 + p.2) F atTop := tendsto_fst.comp tendsto_comap
  have hminus : Tendsto (fun p : ℝ × ℝ ↦ p.1 - p.2) F atTop := tendsto_snd.comp tendsto_comap
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_gluePoint_mem_orderPolytope hb)
  have hmem : ∀ᶠ p in F, gluePoint ℓ₁ ℓ₂ p.1 ∈ orderPolytope (Fin n) :=
    ((hplus.eventually (eventually_ge_atTop R₀)).and
      (hminus.eventually (eventually_ge_atTop R₀))).mono fun p hp ↦ hR₀ _ (by linarith [hp.1, hp.2])
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [simplexVertex_apply]
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · have hlim : Tendsto (fun p : ℝ × ℝ ↦ p.2 - p.1) F atBot :=
      (tendsto_neg_atTop_atBot.comp hminus).congr fun p ↦ by simp
    have := (tendsto_pi_nhds.1 (SimplexFlowLine.tendsto_atBot ℓ₂) k).comp hlim
    rw [simplexVertex_apply, ite_eq_left (hb ▸ hk)] at this
    rw [ite_eq_left hk]
    exact this.congr' (hmem.mono fun p h ↦ (glue_apply_of_le h _ hk).symm)
  · have hlim : Tendsto (fun p : ℝ × ℝ ↦ p.2 + p.1) F atTop :=
      hplus.congr fun p ↦ add_comm _ _
    have := (tendsto_pi_nhds.1 ℓ₁.tendsto_atTop k).comp hlim
    rw [simplexVertex_apply, ite_eq_right hk] at this
    rw [ite_eq_right hk]
    exact this.congr' (hmem.mono fun p h ↦ (glue_apply_of_lt h _ hk).symm)

/-- On the neck, the glued line as a curve in the simplex tends to the common vertex. -/
theorem tendsto_curve_glue_neck (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun p : ℝ × ℝ ↦ (glue ℓ₁ ℓ₂ p.1).curve p.2)
      (comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertexPt n ℓ₁.endVertex)) :=
  tendsto_subtype_rng.2 (by simpa only [coe_curve_apply] using tendsto_glue_neck hb)

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The almost complex structure on the neck.** Along the glued line, at the times `s` of the
line glued with neck length `R`, as `R + s` and `R - s` both tend to `∞`, the almost complex
structure of a family `σ` over the simplex is eventually that of the common vertex of `ℓ₁` and
`ℓ₂`. -/
theorem eventually_J_glue_eq_vertexJ (σ : JHSimplex ω n) (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ p in comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.J ((glue ℓ₁ ℓ₂ p.1).curve p.2) = σ.vertexJ ℓ₁.endVertex :=
  σ.eventually_J_eq_vertexJ_of_tendsto (tendsto_curve_glue_neck hb)

/-- **The Hamiltonian on the neck.** Along the glued line, at the times `s` of the line glued with
neck length `R`, as `R + s` and `R - s` both tend to `∞`, the Hamiltonian of a family `σ` over the
simplex is eventually that of the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem eventually_H_glue_eq_vertexH (σ : JHSimplex ω n) (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ p in comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.H ((glue ℓ₁ ℓ₂ p.1).curve p.2) = σ.vertexH ℓ₁.endVertex :=
  σ.eventually_H_eq_vertexH_of_tendsto (tendsto_curve_glue_neck hb)

end Glue

/-! ### Moving a line off its face -/

section MoveOff

/-- The point of the simplex with barycentric coordinates `(1 - ∑ c) • λ + c`, where `λ` are the
barycentric coordinates of `x`. -/
noncomputable def moveOffPoint (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  baryToSimplexCoords n ((1 - ∑ i, c i) • simplexCoordsToBary n x + c)

theorem moveOffPoint_def (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    moveOffPoint x c = baryToSimplexCoords n ((1 - ∑ i, c i) • simplexCoordsToBary n x + c) :=
  (rfl)

/-- In the coordinates of the simplex, the moved point is `(1 - ∑ c) • x` plus the point with
barycentric coordinates `c` in the linear extension `baryToSimplexCoords`. -/
theorem moveOffPoint_eq (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    moveOffPoint x c = (1 - ∑ i, c i) • x + baryToSimplexCoords n c := by
  rw [moveOffPoint_def, map_add, map_smul, baryToSimplexCoords_simplexCoordsToBary]

@[simp]
theorem moveOffPoint_zero (x : Fin n → ℝ) : moveOffPoint x 0 = x := by
  simp [moveOffPoint_eq]

/-- The barycentric coordinates of the moved point are `(1 - ∑ c) • λ + c`. -/
theorem simplexCoordsToBary_moveOffPoint (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ) :
    simplexCoordsToBary n (moveOffPoint x c) = (1 - ∑ i, c i) • simplexCoordsToBary n x + c := by
  rw [moveOffPoint_def, simplexCoordsToBary_baryToSimplexCoords]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_simplexCoordsToBary]

/-- A point of the simplex moved by nonnegative barycentric coordinates `c` with sum at most `1`
stays in the simplex. -/
theorem moveOffPoint_mem_orderPolytope {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i ≤ 1) :
    moveOffPoint x c ∈ orderPolytope (Fin n) := by
  refine baryToSimplexCoords_mem_orderPolytope (fun i ↦ ?_) ?_
  · have := simplexCoordsToBary_nonneg hx i
    have := hc₀ i
    have : 0 ≤ 1 - ∑ i, c i := sub_nonneg.2 hc₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_simplexCoordsToBary]

open Classical in
/-- The flow line `ℓ` **moved off its face** by barycentric coordinates `c`: the line through
`moveOffPoint (ℓ 0) c`, whose barycentric coordinates are `(1 - ∑ c) • λ + c` with `λ` those of
`ℓ 0`, when that point lies in the simplex, as it does for `c` nonnegative with sum at most `1`
(`moveOffPoint_mem_orderPolytope`); otherwise `ℓ` itself. -/
noncomputable def moveOff (ℓ : SimplexFlowLine n) (c : Fin (n + 1) → ℝ) : SimplexFlowLine n :=
  if h : moveOffPoint (ℓ 0) c ∈ orderPolytope (Fin n) then through _ h else ℓ

theorem moveOff_of_mem (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ}
    (h : moveOffPoint (ℓ 0) c ∈ orderPolytope (Fin n)) : ℓ.moveOff c = through _ h := by
  rw [moveOff, dite_eq_left h]

theorem moveOff_apply_zero (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hc₁ : ∑ i, c i ≤ 1) : ℓ.moveOff c 0 = moveOffPoint (ℓ 0) c := by
  rw [ℓ.moveOff_of_mem (moveOffPoint_mem_orderPolytope (ℓ.apply_mem_orderPolytope 0) hc₀ hc₁),
    through_apply_zero]

/-- Moving off by `c = 0` keeps the line. -/
@[simp]
theorem moveOff_zero (ℓ : SimplexFlowLine n) : ℓ.moveOff 0 = ℓ :=
  ext_apply_zero (by simpa using ℓ.moveOff_apply_zero (c := 0) (fun _ ↦ le_rfl) (by simp))

/-- The barycentric coordinates of the moved line at time `0` are `(1 - ∑ c) • λ + c`, with `λ`
those of `ℓ 0`. -/
theorem simplexCoordsToBary_moveOff_apply_zero (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i ≤ 1) :
    simplexCoordsToBary n (ℓ.moveOff c 0) =
      (1 - ∑ i, c i) • simplexCoordsToBary n (ℓ 0) + c := by
  rw [ℓ.moveOff_apply_zero hc₀ hc₁, simplexCoordsToBary_moveOffPoint]

/-- At a vertex that the barycentric coordinates of `ℓ 0` miss, the barycentric coordinate of the
moved line at time `0` is `c v`. -/
theorem simplexCoordsToBary_moveOff_apply_zero_of_eq_zero (ℓ : SimplexFlowLine n)
    {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i ≤ 1) {v : Fin (n + 1)}
    (hv : simplexCoordsToBary n (ℓ 0) v = 0) :
    simplexCoordsToBary n (ℓ.moveOff c 0) v = c v := by
  rw [ℓ.simplexCoordsToBary_moveOff_apply_zero hc₀ hc₁]
  simp [hv]

end MoveOff

end SimplexFlowLine

end Floer

end SymplecticGeometry

end
