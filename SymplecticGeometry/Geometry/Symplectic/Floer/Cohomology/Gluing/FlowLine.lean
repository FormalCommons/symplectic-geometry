/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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
line (`Floer.SimplexFlowLine.moveOff_zero`). For `c` of sum less than `1`, weights at vertices at
or above the end vertex keep the end vertex (`Floer.SimplexFlowLine.endVertex_moveOff`), and
weights at vertices at or below the start vertex keep the start vertex
(`Floer.SimplexFlowLine.startVertex_moveOff`).

The glued line moved off its face, `Floer.SimplexFlowLine.moveOffGlue ℓ₁ ℓ₂ c R`, therefore moves
before it glues: the weights of `c` at the vertices `≥ b` move `ℓ₁`, the others move `ℓ₂`, and
the two moved lines, which still meet at `b`, are glued with neck length `R`. The statements on the
neck then hold for every `c` (`Floer.SimplexFlowLine.tendsto_moveOffGlue_neck`,
`Floer.SimplexFlowLine.eventually_J_moveOffGlue_eq_vertexJ`,
`Floer.SimplexFlowLine.eventually_H_moveOffGlue_eq_vertexH`). Moving the glued line
`glue ℓ₁ ℓ₂ R` itself would not do: a coordinate that the move makes positive at time `0` is
multiplied by `exp (π² R)` in `tan (π x / 2)` at time `-R`, so the neck statements would need a
bound on `c` in terms of `exp (-π² R)`.

These statements also hold jointly in `c` and the neck length, as `c → 0` within the nonnegative
vectors. They follow from the statements on the glued lines of families of pairs of flow lines
whose points at time `0` converge and which keep their common vertex
(`Floer.SimplexFlowLine.tendsto_glue_neck_of_tendsto`,
`Floer.SimplexFlowLine.tendsto_glue_sub_of_tendsto`,
`Floer.SimplexFlowLine.tendsto_glue_add_of_tendsto`): the two moved lines tend to `ℓ₁` and `ℓ₂`
at time `0` and keep the common vertex for `c` small
(`Floer.SimplexFlowLine.tendsto_moveOff_ite_apply_zero`,
`Floer.SimplexFlowLine.eventually_endVertex_moveOff_ite`,
`Floer.SimplexFlowLine.eventually_startVertex_moveOff_ite`). On the neck the moved glued line
tends to the common vertex (`Floer.SimplexFlowLine.tendsto_moveOffGlue_neck_nhdsWithin`), and
translated by `-R` and by `R` it tends to `ℓ₁` and to `ℓ₂`
(`Floer.SimplexFlowLine.tendsto_moveOffGlue_sub_nhdsWithin`,
`Floer.SimplexFlowLine.tendsto_moveOffGlue_add_nhdsWithin`), uniformly on compact sets of times
(`Floer.SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_sub`,
`Floer.SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_add`).

## Main definitions

* `Floer.SimplexFlowLine.glue ℓ₁ ℓ₂ R`: the line glued from `ℓ₁` and `ℓ₂` with neck length `R`.
* `Floer.SimplexFlowLine.moveOff ℓ c`: the line `ℓ` moved off its face by `c`.
* `Floer.SimplexFlowLine.moveOffGlue ℓ₁ ℓ₂ c R`: the glued line moved off its face by `c`.

## Main results

* `Floer.SimplexFlowLine.tendsto_glue_neck`: on the neck, the glued line tends to the common
  vertex.
* `Floer.SimplexFlowLine.eventually_J_glue_eq_vertexJ`: on the neck, the almost complex
  structure along the glued line is that of the common vertex.
* `Floer.SimplexFlowLine.eventually_J_moveOffGlue_eq_vertexJ`: the same for the glued line moved
  off its face.
* `Floer.SimplexFlowLine.tendsto_moveOffGlue_neck_nhdsWithin`,
  `Floer.SimplexFlowLine.eventually_J_moveOffGlue_eq_vertexJ_nhdsWithin`: the same jointly in `c`
  and the neck, as `c → 0`.
* `Floer.SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_sub`,
  `Floer.SimplexFlowLine.tendstoUniformlyOn_moveOffGlue_add`: translated by `-R` and by `R`, the
  moved glued line tends to `ℓ₁` and to `ℓ₂`, uniformly on compact sets of times, as `c → 0` and
  `R → ∞`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C (the glued flow lines `ℓ_{α,w}`)
-/

public section

open Filter Finset Set TauCeti
open scoped Topology

namespace SymplecticGeometry

/-- Near `0`, the sum of the coordinates of a vector of `ι → ℝ` is less than any given positive
number. -/
theorem eventually_sum_lt_of_pos {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∑ i, c i < r :=
  ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).tendsto' 0 0 (by simp)).eventually
    (gt_mem_nhds hr)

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

variable (ℓ₁ ℓ₂) in
open Classical in
/-- The **glued flow line** of `ℓ₁` and `ℓ₂` with neck length `R`: the flow line through
`gluePoint ℓ₁ ℓ₂ R`, when that point lies in the simplex, as it does for large `R` if
`ℓ₁.endVertex = ℓ₂.startVertex` (`eventually_gluePoint_mem_orderPolytope`); otherwise the
constant line at the end vertex of `ℓ₁`. -/
noncomputable def glue (R : ℝ) : SimplexFlowLine n :=
  if h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n) then through _ h
  else through _ (simplexVertex_mem n ℓ₁.endVertex)

open Classical in
theorem glue_def (R : ℝ) :
    glue ℓ₁ ℓ₂ R =
      if h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n) then through _ h
      else through _ (simplexVertex_mem n ℓ₁.endVertex) :=
  (rfl)

theorem glue_of_mem {R : ℝ} (h : gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n)) :
    glue ℓ₁ ℓ₂ R = through _ h := by
  rw [glue_def, dite_eq_left h]

/-- Off the neck lengths where the glued point lies in the simplex, the glued line is the
constant line at the end vertex of `ℓ₁`. -/
theorem glue_of_notMem {R : ℝ} (h : gluePoint ℓ₁ ℓ₂ R ∉ orderPolytope (Fin n)) :
    glue ℓ₁ ℓ₂ R = through _ (simplexVertex_mem n ℓ₁.endVertex) := by
  rw [glue_def, dite_eq_right h]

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

/-! #### Glued lines of families of flow lines

The statements on the glued line hold jointly for families of pairs of flow lines `ℓ₁' i`,
`ℓ₂' i` whose points at time `0` tend to those of `ℓ₁` and `ℓ₂`, and which eventually keep their
end and start vertex. For the constant families they give `eventually_gluePoint_mem_orderPolytope`,
`tendsto_glue_sub`, `tendsto_glue_add` and `tendsto_glue_neck` below. -/

section Family

variable {ι : Type*} {l : Filter ι} {ℓ₁' ℓ₂' : ι → SimplexFlowLine n}

/-- For families of flow lines that tend to `ℓ₁` and `ℓ₂` and keep their common vertex, the glued
point lies in the simplex jointly for the parameters near `l` and large neck lengths. -/
theorem eventually_gluePoint_mem_orderPolytope_of_tendsto (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (h₁ : Tendsto (fun i ↦ ℓ₁' i 0) l (𝓝 (ℓ₁ 0))) (h₂ : Tendsto (fun i ↦ ℓ₂' i 0) l (𝓝 (ℓ₂ 0)))
    (he₁ : ∀ᶠ i in l, (ℓ₁' i).endVertex = ℓ₁.endVertex)
    (hs₂ : ∀ᶠ i in l, (ℓ₂' i).startVertex = ℓ₂.startVertex) :
    ∀ᶠ p in l ×ˢ atTop, gluePoint (ℓ₁' p.1) (ℓ₂' p.1) p.2 ∈ orderPolytope (Fin n) := by
  have hA := tendsto_apply_of_tendsto_atTop (ℓ' := fun p : ι × ℝ ↦ ℓ₁' p.1) (t := Prod.snd)
    (h₁.comp tendsto_fst) (tendsto_fst.eventually he₁) tendsto_snd
  have hB := tendsto_apply_of_tendsto_atBot (ℓ' := fun p : ι × ℝ ↦ ℓ₂' p.1) (t := fun p ↦ -p.2)
    (h₂.comp tendsto_fst) (tendsto_fst.eventually hs₂) (tendsto_neg_atTop_atBot.comp tendsto_snd)
  have h₁' : ∀ᶠ p in l ×ˢ atTop, ∀ k : Fin n,
      ¬n ≤ (ℓ₁.endVertex : ℕ) + k → ℓ₁' p.1 p.2 k < 1 / 2 :=
    eventually_all.2 fun k ↦ by
      by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
      · exact Eventually.of_forall fun _ h ↦ (h hk).elim
      have := tendsto_pi_nhds.1 hA k
      rw [simplexVertex_apply, ite_eq_right hk] at this
      exact (this.eventually (gt_mem_nhds (by norm_num))).mono fun _ h _ ↦ h
  have h₂' : ∀ᶠ p in l ×ˢ atTop, ∀ k : Fin n,
      n ≤ (ℓ₁.endVertex : ℕ) + k → 1 / 2 < ℓ₂' p.1 (-p.2) k :=
    eventually_all.2 fun k ↦ by
      by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
      · have := tendsto_pi_nhds.1 hB k
        rw [simplexVertex_apply, ite_eq_left (hb ▸ hk)] at this
        exact (this.eventually (lt_mem_nhds (by norm_num))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [h₁', h₂', tendsto_fst.eventually he₁] with p h₁ h₂ he
  refine mem_orderPolytope.2 ⟨fun k ↦ ?_, fun k k' hkk' ↦ ?_⟩
  · rw [gluePoint_apply]
    split_ifs
    exacts [(ℓ₂' p.1).apply_mem_Icc _ k, (ℓ₁' p.1).apply_mem_Icc _ k]
  have : (k : ℕ) ≤ k' := hkk'
  simp only [gluePoint_apply, he]
  split_ifs with hk hk'
  · exact monotone_of_mem_orderPolytope ((ℓ₂' p.1).apply_mem_orderPolytope _) hkk'
  · omega
  · linarith [h₁ k hk, h₂ k' (by assumption)]
  · exact monotone_of_mem_orderPolytope ((ℓ₁' p.1).apply_mem_orderPolytope _) hkk'

/-- **The glued lines of families on the neck.** For families of flow lines that tend to `ℓ₁` and
`ℓ₂` and keep their common vertex, the glued line at time `s` with neck length `R` tends to the
common vertex jointly as the parameter tends along `l` and `R + s`, `R - s` tend to `∞`. -/
theorem tendsto_glue_neck_of_tendsto (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (h₁ : Tendsto (fun i ↦ ℓ₁' i 0) l (𝓝 (ℓ₁ 0))) (h₂ : Tendsto (fun i ↦ ℓ₂' i 0) l (𝓝 (ℓ₂ 0)))
    (he₁ : ∀ᶠ i in l, (ℓ₁' i).endVertex = ℓ₁.endVertex)
    (hs₂ : ∀ᶠ i in l, (ℓ₂' i).startVertex = ℓ₂.startVertex) :
    Tendsto (fun p : ι × ℝ × ℝ ↦ glue (ℓ₁' p.1) (ℓ₂' p.1) p.2.1 p.2.2)
      (l ×ˢ comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertex n ℓ₁.endVertex)) := by
  set F := l ×ˢ comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop)
  have hplus : Tendsto (fun p : ι × ℝ × ℝ ↦ p.2.1 + p.2.2) F atTop :=
    (tendsto_fst.comp tendsto_comap).comp tendsto_snd
  have hminus : Tendsto (fun p : ι × ℝ × ℝ ↦ p.2.1 - p.2.2) F atTop :=
    (tendsto_snd.comp tendsto_comap).comp tendsto_snd
  have hR : Tendsto (fun p : ι × ℝ × ℝ ↦ p.2.1) F atTop :=
    ((hplus.atTop_add_atTop hminus).atTop_div_const two_pos).congr fun p ↦ by ring
  have hmem : ∀ᶠ p in F, gluePoint (ℓ₁' p.1) (ℓ₂' p.1) p.2.1 ∈ orderPolytope (Fin n) :=
    (tendsto_fst.prodMk hR).eventually
      (eventually_gluePoint_mem_orderPolytope_of_tendsto hb h₁ h₂ he₁ hs₂)
  have he : ∀ᶠ p in F, (ℓ₁' p.1).endVertex = ℓ₁.endVertex := tendsto_fst.eventually he₁
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [simplexVertex_apply]
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · have hlim : Tendsto (fun p : ι × ℝ × ℝ ↦ p.2.2 - p.2.1) F atBot :=
      (tendsto_neg_atTop_atBot.comp hminus).congr fun p ↦ by simp
    have := tendsto_pi_nhds.1 (tendsto_apply_of_tendsto_atBot (ℓ' := fun p : ι × ℝ × ℝ ↦ ℓ₂' p.1)
      (h₂.comp tendsto_fst) (tendsto_fst.eventually hs₂) hlim) k
    rw [simplexVertex_apply, ite_eq_left (hb ▸ hk)] at this
    rw [ite_eq_left hk]
    exact this.congr' ((hmem.and he).mono fun p h ↦
      (glue_apply_of_le h.1 _ (by rwa [h.2])).symm)
  · have hlim : Tendsto (fun p : ι × ℝ × ℝ ↦ p.2.2 + p.2.1) F atTop :=
      hplus.congr fun p ↦ add_comm _ _
    have := tendsto_pi_nhds.1 (tendsto_apply_of_tendsto_atTop (ℓ' := fun p : ι × ℝ × ℝ ↦ ℓ₁' p.1)
      (h₁.comp tendsto_fst) (tendsto_fst.eventually he₁) hlim) k
    rw [simplexVertex_apply, ite_eq_right hk] at this
    rw [ite_eq_right hk]
    exact this.congr' ((hmem.and he).mono fun p h ↦
      (glue_apply_of_lt h.1 _ (by rwa [h.2])).symm)

/-- For families of flow lines that tend to `ℓ₁` and `ℓ₂` and keep their common vertex, the glued
line with neck length `R`, translated by `-R`, tends at the times near `s` to `ℓ₁ s`, jointly as
the parameter tends along `l` and `R` tends to `∞`. -/
theorem tendsto_glue_sub_of_tendsto (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (h₁ : Tendsto (fun i ↦ ℓ₁' i 0) l (𝓝 (ℓ₁ 0))) (h₂ : Tendsto (fun i ↦ ℓ₂' i 0) l (𝓝 (ℓ₂ 0)))
    (he₁ : ∀ᶠ i in l, (ℓ₁' i).endVertex = ℓ₁.endVertex)
    (hs₂ : ∀ᶠ i in l, (ℓ₂' i).startVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun p : (ι × ℝ) × ℝ ↦ glue (ℓ₁' p.1.1) (ℓ₂' p.1.1) p.1.2 (p.2 - p.1.2))
      ((l ×ˢ atTop) ×ˢ 𝓝 s) (𝓝 (ℓ₁ s)) := by
  set F : Filter ((ι × ℝ) × ℝ) := (l ×ˢ atTop) ×ˢ 𝓝 s
  have hl : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.1.1) F l := tendsto_fst.comp tendsto_fst
  have hR : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.1.2) F atTop := tendsto_snd.comp tendsto_fst
  have hs : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.2) F (𝓝 s) := tendsto_snd
  have hmem : ∀ᶠ p in F, gluePoint (ℓ₁' p.1.1) (ℓ₂' p.1.1) p.1.2 ∈ orderPolytope (Fin n) :=
    tendsto_fst.eventually (eventually_gluePoint_mem_orderPolytope_of_tendsto hb h₁ h₂ he₁ hs₂)
  have he : ∀ᶠ p in F, (ℓ₁' p.1.1).endVertex = ℓ₁.endVertex := hl.eventually he₁
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · have hlim : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.2 - p.1.2 - p.1.2) F atBot :=
      Filter.tendsto_atBot.2 fun b ↦ by
        filter_upwards [hs.eventually (eventually_le_nhds (lt_add_one s)),
          hR.eventually (eventually_ge_atTop ((s + 1 - b) / 2))] with p h₁ h₂
        linarith
    have := tendsto_pi_nhds.1 (tendsto_apply_of_tendsto_atBot
      (ℓ' := fun p : (ι × ℝ) × ℝ ↦ ℓ₂' p.1.1) (h₂.comp hl) (hl.eventually hs₂) hlim) k
    rw [simplexVertex_apply, ite_eq_left (hb ▸ hk),
      ← (ℓ₁.apply_eq_one_iff_le_endVertex_add s k).2 hk] at this
    exact this.congr' ((hmem.and he).mono fun p h ↦
      (glue_apply_of_le h.1 _ (by rwa [h.2])).symm)
  · have := tendsto_pi_nhds.1 (tendsto_apply_add (ℓ' := fun p : (ι × ℝ) × ℝ ↦ ℓ₁' p.1.1)
      (c := fun _ ↦ 0) (h₁.comp hl) tendsto_snd) k
    refine this.congr' ((hmem.and he).mono fun p h ↦ ?_)
    dsimp only
    rw [glue_apply_of_lt h.1 _ (by rwa [h.2]), sub_add_cancel, zero_add]

/-- For families of flow lines that tend to `ℓ₁` and `ℓ₂` and keep their common vertex, the glued
line with neck length `R`, translated by `R`, tends at the times near `s` to `ℓ₂ s`, jointly as
the parameter tends along `l` and `R` tends to `∞`. -/
theorem tendsto_glue_add_of_tendsto (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (h₁ : Tendsto (fun i ↦ ℓ₁' i 0) l (𝓝 (ℓ₁ 0))) (h₂ : Tendsto (fun i ↦ ℓ₂' i 0) l (𝓝 (ℓ₂ 0)))
    (he₁ : ∀ᶠ i in l, (ℓ₁' i).endVertex = ℓ₁.endVertex)
    (hs₂ : ∀ᶠ i in l, (ℓ₂' i).startVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun p : (ι × ℝ) × ℝ ↦ glue (ℓ₁' p.1.1) (ℓ₂' p.1.1) p.1.2 (p.2 + p.1.2))
      ((l ×ˢ atTop) ×ˢ 𝓝 s) (𝓝 (ℓ₂ s)) := by
  set F : Filter ((ι × ℝ) × ℝ) := (l ×ˢ atTop) ×ˢ 𝓝 s
  have hl : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.1.1) F l := tendsto_fst.comp tendsto_fst
  have hR : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.1.2) F atTop := tendsto_snd.comp tendsto_fst
  have hs : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.2) F (𝓝 s) := tendsto_snd
  have hmem : ∀ᶠ p in F, gluePoint (ℓ₁' p.1.1) (ℓ₂' p.1.1) p.1.2 ∈ orderPolytope (Fin n) :=
    tendsto_fst.eventually (eventually_gluePoint_mem_orderPolytope_of_tendsto hb h₁ h₂ he₁ hs₂)
  have he : ∀ᶠ p in F, (ℓ₁' p.1.1).endVertex = ℓ₁.endVertex := hl.eventually he₁
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  by_cases hk : n ≤ (ℓ₁.endVertex : ℕ) + k
  · have := tendsto_pi_nhds.1 (tendsto_apply_add (ℓ' := fun p : (ι × ℝ) × ℝ ↦ ℓ₂' p.1.1)
      (c := fun _ ↦ 0) (h₂.comp hl) tendsto_snd) k
    refine this.congr' ((hmem.and he).mono fun p h ↦ ?_)
    dsimp only
    rw [glue_apply_of_le h.1 _ (by rwa [h.2]), add_sub_cancel_right, zero_add]
  · have hlim : Tendsto (fun p : (ι × ℝ) × ℝ ↦ p.2 + p.1.2 + p.1.2) F atTop :=
      Filter.tendsto_atTop.2 fun b ↦ by
        filter_upwards [hs.eventually (eventually_ge_nhds (sub_one_lt s)),
          hR.eventually (eventually_ge_atTop ((b - s + 1) / 2))] with p h₁ h₂
        linarith
    have := tendsto_pi_nhds.1 (tendsto_apply_of_tendsto_atTop
      (ℓ' := fun p : (ι × ℝ) × ℝ ↦ ℓ₁' p.1.1) (h₁.comp hl) he hlim) k
    have h0 : ℓ₂ s k = 0 := le_antisymm
      (not_lt.1 (mt (ℓ₂.apply_pos_iff_le_startVertex_add s k).1 (hb ▸ hk)))
      (ℓ₂.apply_mem_Icc s k).1
    rw [simplexVertex_apply, ite_eq_right hk, ← h0] at this
    exact this.congr' ((hmem.and he).mono fun p h ↦
      (glue_apply_of_lt h.1 _ (by rwa [h.2])).symm)

end Family

/-- For a large neck length, the glued point lies in the simplex: the coordinates that `ℓ₁`
moves are then near `0`, and those that `ℓ₂` moves near `1`. -/
theorem eventually_gluePoint_mem_orderPolytope (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ R in atTop, gluePoint ℓ₁ ℓ₂ R ∈ orderPolytope (Fin n) := by
  have := eventually_gluePoint_mem_orderPolytope_of_tendsto (l := pure ()) (ℓ₁' := fun _ ↦ ℓ₁)
    (ℓ₂' := fun _ ↦ ℓ₂) hb tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl)
  rwa [pure_prod, eventually_map] at this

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
    Tendsto (fun R ↦ glue ℓ₁ ℓ₂ R (s - R)) atTop (𝓝 (ℓ₁ s)) :=
  (tendsto_glue_sub_of_tendsto (l := pure ()) (ℓ₁' := fun _ ↦ ℓ₁) (ℓ₂' := fun _ ↦ ℓ₂) hb
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) s).comp
    ((tendsto_const_pure.prodMk tendsto_id).prodMk tendsto_const_nhds)

/-- Translated by `R`, the glued line tends to `ℓ₂` as the neck length `R` tends to `∞`. -/
theorem tendsto_glue_add (hb : ℓ₁.endVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun R ↦ glue ℓ₁ ℓ₂ R (s + R)) atTop (𝓝 (ℓ₂ s)) :=
  (tendsto_glue_add_of_tendsto (l := pure ()) (ℓ₁' := fun _ ↦ ℓ₁) (ℓ₂' := fun _ ↦ ℓ₂) hb
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) s).comp
    ((tendsto_const_pure.prodMk tendsto_id).prodMk tendsto_const_nhds)

/-- **The glued line on the neck.** At the times `s` of the line glued with neck length `R`, as
`R + s` and `R - s` both tend to `∞`, the glued line tends to the common vertex of `ℓ₁` and `ℓ₂`.
The filter is that of the pairs `(R, s)`. -/
theorem tendsto_glue_neck (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun p : ℝ × ℝ ↦ glue ℓ₁ ℓ₂ p.1 p.2)
      (comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertex n ℓ₁.endVertex)) := by
  have := tendsto_glue_neck_of_tendsto (l := pure ()) (ℓ₁' := fun _ ↦ ℓ₁) (ℓ₂' := fun _ ↦ ℓ₂) hb
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rwa [pure_prod, tendsto_map'_iff] at this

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

open Classical in
/-- The flow line `ℓ` **moved off its face** by barycentric coordinates `c`: the line through
`moveOffPoint (ℓ 0) c`, whose barycentric coordinates are `(1 - ∑ c) • λ + c` with `λ` those of
`ℓ 0`, when that point lies in the simplex, as it does for `c` nonnegative with sum at most `1`
(`moveOffPoint_mem_orderPolytope`); otherwise `ℓ` itself. -/
noncomputable def moveOff (ℓ : SimplexFlowLine n) (c : Fin (n + 1) → ℝ) : SimplexFlowLine n :=
  if h : moveOffPoint (ℓ 0) c ∈ orderPolytope (Fin n) then through _ h else ℓ

open Classical in
theorem moveOff_def (ℓ : SimplexFlowLine n) (c : Fin (n + 1) → ℝ) :
    ℓ.moveOff c = if h : moveOffPoint (ℓ 0) c ∈ orderPolytope (Fin n) then through _ h else ℓ :=
  (rfl)

theorem moveOff_of_mem (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ}
    (h : moveOffPoint (ℓ 0) c ∈ orderPolytope (Fin n)) : ℓ.moveOff c = through _ h := by
  rw [moveOff_def, dite_eq_left h]

theorem moveOff_of_notMem (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ}
    (h : moveOffPoint (ℓ 0) c ∉ orderPolytope (Fin n)) : ℓ.moveOff c = ℓ := by
  rw [moveOff_def, dite_eq_right h]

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

/-- The coordinate `k` of the moved line at time `0` is `(1 - ∑ c) x_k` plus the sum of the
`c i` with `n ≤ i + k`, where `x = ℓ 0`. -/
theorem moveOff_apply_zero_apply (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i ≤ 1) (k : Fin n) :
    ℓ.moveOff c 0 k =
      (1 - ∑ i, c i) * ℓ 0 k + ∑ i : Fin (n + 1) with n ≤ i.val + k.val, c i := by
  rw [ℓ.moveOff_apply_zero hc₀ hc₁, moveOffPoint_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    baryToSimplexCoords_apply]

/-- Moving a line by weights of sum less than `1` at the vertices at or above its end vertex
keeps its end vertex. -/
theorem endVertex_moveOff (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hc₁ : ∑ i, c i < 1) (hc : ∀ i, i < ℓ.endVertex → c i = 0) :
    (ℓ.moveOff c).endVertex = ℓ.endVertex := by
  refine endVertex_eq_endVertex_iff.2 fun k ↦ ?_
  rw [ℓ.moveOff_apply_zero_apply hc₀ hc₁.le, ← sum_filter_add_sum_filter_not univ
    (fun i : Fin (n + 1) ↦ n ≤ i.val + k.val) c]
  have hT : 0 ≤ ∑ i : Fin (n + 1) with ¬n ≤ i.val + k.val, c i := sum_nonneg fun i _ ↦ hc₀ i
  have hx := ℓ.apply_mem_Icc 0 k
  refine ⟨fun h ↦ le_antisymm hx.2 (not_lt.1 fun hlt ↦ ?_), fun h ↦ ?_⟩
  · rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (n + 1) ↦ n ≤ i.val + k.val) c] at hc₁
    nlinarith [mul_pos (sub_pos.2 hc₁) (sub_pos.2 hlt)]
  · have hk := (ℓ.apply_eq_one_iff_le_endVertex_add 0 k).1 h
    rw [sum_eq_zero (s := filter (fun i : Fin (n + 1) ↦ ¬n ≤ i.val + k.val) univ)
      fun i hi ↦ hc i (Fin.lt_def.2 (by rw [mem_filter] at hi; omega)), h]
    ring

/-- Moving a line by weights of sum less than `1` at the vertices at or below its start vertex
keeps its start vertex. -/
theorem startVertex_moveOff (ℓ : SimplexFlowLine n) {c : Fin (n + 1) → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hc₁ : ∑ i, c i < 1) (hc : ∀ i, ℓ.startVertex < i → c i = 0) :
    (ℓ.moveOff c).startVertex = ℓ.startVertex := by
  refine startVertex_eq_startVertex_iff.2 fun k ↦ ?_
  rw [ℓ.moveOff_apply_zero_apply hc₀ hc₁.le]
  have hS : 0 ≤ ∑ i : Fin (n + 1) with n ≤ i.val + k.val, c i := sum_nonneg fun i _ ↦ hc₀ i
  have hx := ℓ.apply_mem_Icc 0 k
  refine ⟨fun h ↦ lt_of_le_of_ne hx.1 fun h0 ↦ ?_, fun h ↦ ?_⟩
  · have hk : ¬n ≤ ℓ.startVertex + k := by
      rw [← ℓ.apply_pos_iff_le_startVertex_add 0 k, ← h0]
      exact lt_irrefl 0
    rw [← h0, mul_zero, zero_add, sum_eq_zero fun i hi ↦
      hc i (Fin.lt_def.2 (by rw [mem_filter] at hi; omega))] at h
    exact lt_irrefl 0 h
  · nlinarith [mul_pos (sub_pos.2 hc₁) h]

/-- As `c → 0` within the nonnegative vectors, the moved line `ℓ.moveOff c` tends to `ℓ` at
time `0`. -/
theorem tendsto_moveOff_apply_zero (ℓ : SimplexFlowLine n) :
    Tendsto (fun c ↦ ℓ.moveOff c 0) (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0) (𝓝 (ℓ 0)) := by
  have hcont : Continuous fun c ↦ moveOffPoint (ℓ 0) c := by
    simp_rw [moveOffPoint_eq]
    exact ((continuous_const.sub (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).smul
      continuous_const).add (baryToSimplexCoords n).continuous_of_finiteDimensional
  refine ((hcont.tendsto' 0 _ (moveOffPoint_zero _)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_sum_lt_of_pos one_pos)]
    with c h₀ h₁
  exact (ℓ.moveOff_apply_zero h₀ h₁.le).symm

/-- As `c → 0` within the nonnegative vectors, the line `ℓ` moved by the weights of `c` at the
vertices `i` with `p i` tends to `ℓ` at time `0`. -/
theorem tendsto_moveOff_ite_apply_zero (ℓ : SimplexFlowLine n) (p : Fin (n + 1) → Prop)
    [DecidablePred p] :
    Tendsto (fun c ↦ (ℓ.moveOff fun i ↦ if p i then c i else 0) 0)
      (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0) (𝓝 (ℓ 0)) := by
  refine ℓ.tendsto_moveOff_apply_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun c hc i ↦ ?_⟩)
  · have : Continuous fun (c : Fin (n + 1) → ℝ) i ↦ if p i then c i else 0 :=
      continuous_pi fun i ↦ by split_ifs; exacts [continuous_apply i, continuous_const]
    exact (this.tendsto' 0 0 (funext fun i ↦ by simp)).mono_left nhdsWithin_le_nhds
  · simp only
    split_ifs
    exacts [hc i, le_rfl]

end MoveOff

/-! ### The glued line moved off its face -/

section MoveOffGlue

variable (ℓ₁ ℓ₂ : SimplexFlowLine n)

/-- The glued line with neck length `R` **moved off its face** by barycentric coordinates `c`:
the weights of `c` at the vertices at or above the common vertex `b = ℓ₁.endVertex` move `ℓ₁`,
the others move `ℓ₂`, and the two moved lines are glued. For `c` nonnegative with sum less than
`1`, the moved lines still meet at `b` (`endVertex_moveOff_eq_startVertex_moveOff`), so the
statements on the neck hold for every such `c` (`tendsto_moveOffGlue_neck`). -/
noncomputable def moveOffGlue (c : Fin (n + 1) → ℝ) (R : ℝ) : SimplexFlowLine n :=
  glue (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0)
    (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i) R

theorem moveOffGlue_def (c : Fin (n + 1) → ℝ) (R : ℝ) :
    moveOffGlue ℓ₁ ℓ₂ c R =
      glue (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0)
        (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i) R :=
  (rfl)

/-- Moving the glued line by `c = 0` gives the glued line. -/
@[simp]
theorem moveOffGlue_zero (R : ℝ) : moveOffGlue ℓ₁ ℓ₂ 0 R = glue ℓ₁ ℓ₂ R := by
  simp [moveOffGlue_def, ← Pi.zero_def]

variable {ℓ₁ ℓ₂} {c : Fin (n + 1) → ℝ}

/-- For `c` nonnegative with sum less than `1`, the line `ℓ₁` moved by the weights of `c` at
the vertices at or above `b = ℓ₁.endVertex` still ends at `b`. -/
theorem endVertex_moveOff_ite (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i < 1) :
    (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0).endVertex = ℓ₁.endVertex :=
  ℓ₁.endVertex_moveOff (fun i ↦ by split_ifs <;> simp [hc₀ i])
    ((sum_le_sum fun i _ ↦ by split_ifs <;> simp [hc₀ i]).trans_lt hc₁)
    fun i hi ↦ ite_eq_right (not_le.2 hi)

/-- For `c` nonnegative with sum less than `1`, the two lines that `moveOffGlue` glues still meet
at the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem endVertex_moveOff_eq_startVertex_moveOff (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i < 1) :
    (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0).endVertex =
      (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i).startVertex := by
  rw [endVertex_moveOff_ite hc₀ hc₁, ℓ₂.startVertex_moveOff
    (fun i ↦ by split_ifs <;> simp [hc₀ i])
    ((sum_le_sum fun i _ ↦ by split_ifs <;> simp [hc₀ i]).trans_lt hc₁)
    fun i hi ↦ ite_eq_left (hb ▸ hi.le), hb]

/-- **The moved glued line on the neck.** For `c` nonnegative with sum less than `1`, at the
times `s` of the moved glued line with neck length `R`, as `R + s` and `R - s` both tend to
`∞`, the line tends to the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem tendsto_moveOffGlue_neck (hb : ℓ₁.endVertex = ℓ₂.startVertex) (hc₀ : ∀ i, 0 ≤ c i)
    (hc₁ : ∑ i, c i < 1) :
    Tendsto (fun p : ℝ × ℝ ↦ moveOffGlue ℓ₁ ℓ₂ c p.1 p.2)
      (comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertex n ℓ₁.endVertex)) := by
  have := tendsto_glue_neck (endVertex_moveOff_eq_startVertex_moveOff hb hc₀ hc₁)
  simp_rw [endVertex_moveOff_ite hc₀ hc₁] at this
  simp_rw [moveOffGlue_def]
  exact this

/-- On the neck, the moved glued line as a curve in the simplex tends to the common vertex. -/
theorem tendsto_curve_moveOffGlue_neck (hb : ℓ₁.endVertex = ℓ₂.startVertex)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i < 1) :
    Tendsto (fun p : ℝ × ℝ ↦ (moveOffGlue ℓ₁ ℓ₂ c p.1).curve p.2)
      (comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertexPt n ℓ₁.endVertex)) :=
  tendsto_subtype_rng.2 (by simpa only [coe_curve_apply] using tendsto_moveOffGlue_neck hb hc₀ hc₁)

/-! #### Jointly in the face coordinates

As `c → 0` within the nonnegative vectors, the two lines that `moveOffGlue` glues tend at time `0`
to `ℓ₁ 0` and `ℓ₂ 0` and keep the common vertex, so the statements on the neck and on the
translated pieces hold jointly in `c` and the neck length. -/

/-- As `c → 0` within the nonnegative vectors, the line `ℓ₁` moved by the weights of `c` at the
vertices at or above `ℓ₁.endVertex` eventually ends at `ℓ₁.endVertex`. -/
theorem eventually_endVertex_moveOff_ite :
    ∀ᶠ c in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0,
      (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0).endVertex = ℓ₁.endVertex :=
  (Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_sum_lt_of_pos one_pos))).mono
    fun _ h ↦ endVertex_moveOff_ite h.1 h.2

/-- As `c → 0` within the nonnegative vectors, the line `ℓ₂` moved by the weights of `c` at the
vertices below `ℓ₁.endVertex = ℓ₂.startVertex` eventually starts at `ℓ₂.startVertex`. -/
theorem eventually_startVertex_moveOff_ite (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ c in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0,
      (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i).startVertex = ℓ₂.startVertex :=
  (Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_sum_lt_of_pos one_pos))).mono
    fun _ h ↦ by
    rw [← endVertex_moveOff_eq_startVertex_moveOff hb h.1 h.2, endVertex_moveOff_ite h.1 h.2, hb]

/-- The two lines that `moveOffGlue` glues, as families in `c`, satisfy the hypotheses of
`tendsto_glue_neck_of_tendsto`, `tendsto_glue_sub_of_tendsto` and `tendsto_glue_add_of_tendsto`
as `c → 0` within the nonnegative vectors. -/
private theorem moveOffGlue_hyps (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun c ↦ (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0) 0)
      (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0) (𝓝 (ℓ₁ 0)) ∧
    Tendsto (fun c ↦ (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i) 0)
      (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0) (𝓝 (ℓ₂ 0)) ∧
    (∀ᶠ c in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0,
      (ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0).endVertex = ℓ₁.endVertex) ∧
    ∀ᶠ c in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0,
      (ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i).startVertex = ℓ₂.startVertex :=
  ⟨ℓ₁.tendsto_moveOff_ite_apply_zero (ℓ₁.endVertex ≤ ·),
    by simpa only [ite_not] using ℓ₂.tendsto_moveOff_ite_apply_zero fun i ↦ ¬ℓ₁.endVertex ≤ i,
    eventually_endVertex_moveOff_ite, eventually_startVertex_moveOff_ite hb⟩

/-- **The moved glued line on the neck, jointly in `c`.** As `c → 0` within the nonnegative
vectors and `R + s`, `R - s` tend to `∞`, the moved glued line with neck length `R` at time `s`
tends to the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem tendsto_moveOffGlue_neck_nhdsWithin (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun p : (Fin (n + 1) → ℝ) × ℝ × ℝ ↦ moveOffGlue ℓ₁ ℓ₂ p.1 p.2.1 p.2.2)
      (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ
        comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertex n ℓ₁.endVertex)) := by
  obtain ⟨h₁, h₂, he₁, hs₂⟩ := moveOffGlue_hyps hb
  simp only [moveOffGlue_def]
  exact tendsto_glue_neck_of_tendsto
    (ℓ₁' := fun c : Fin (n + 1) → ℝ ↦ ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0)
    (ℓ₂' := fun c : Fin (n + 1) → ℝ ↦ ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i)
    hb h₁ h₂ he₁ hs₂

/-- On the neck, jointly in `c`, the moved glued line as a curve in the simplex tends to the
common vertex. -/
theorem tendsto_curve_moveOffGlue_neck_nhdsWithin (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    Tendsto (fun p : (Fin (n + 1) → ℝ) × ℝ × ℝ ↦ (moveOffGlue ℓ₁ ℓ₂ p.1 p.2.1).curve p.2.2)
      (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ
        comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop))
      (𝓝 (simplexVertexPt n ℓ₁.endVertex)) :=
  tendsto_subtype_rng.2 (by
    simpa only [coe_curve_apply] using tendsto_moveOffGlue_neck_nhdsWithin hb)

/-- As `c → 0` within the nonnegative vectors and `R → ∞`, the moved glued line with neck
length `R`, translated by `-R`, tends at the times near `s` to `ℓ₁ s`. -/
theorem tendsto_moveOffGlue_sub_nhdsWithin (hb : ℓ₁.endVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun p : ((Fin (n + 1) → ℝ) × ℝ) × ℝ ↦ moveOffGlue ℓ₁ ℓ₂ p.1.1 p.1.2 (p.2 - p.1.2))
      ((𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ atTop) ×ˢ 𝓝 s) (𝓝 (ℓ₁ s)) := by
  obtain ⟨h₁, h₂, he₁, hs₂⟩ := moveOffGlue_hyps hb
  simp only [moveOffGlue_def]
  exact tendsto_glue_sub_of_tendsto
    (ℓ₁' := fun c : Fin (n + 1) → ℝ ↦ ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0)
    (ℓ₂' := fun c : Fin (n + 1) → ℝ ↦ ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i)
    hb h₁ h₂ he₁ hs₂ s

/-- As `c → 0` within the nonnegative vectors and `R → ∞`, the moved glued line with neck
length `R`, translated by `R`, tends at the times near `s` to `ℓ₂ s`. -/
theorem tendsto_moveOffGlue_add_nhdsWithin (hb : ℓ₁.endVertex = ℓ₂.startVertex) (s : ℝ) :
    Tendsto (fun p : ((Fin (n + 1) → ℝ) × ℝ) × ℝ ↦ moveOffGlue ℓ₁ ℓ₂ p.1.1 p.1.2 (p.2 + p.1.2))
      ((𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ atTop) ×ˢ 𝓝 s) (𝓝 (ℓ₂ s)) := by
  obtain ⟨h₁, h₂, he₁, hs₂⟩ := moveOffGlue_hyps hb
  simp only [moveOffGlue_def]
  exact tendsto_glue_add_of_tendsto
    (ℓ₁' := fun c : Fin (n + 1) → ℝ ↦ ℓ₁.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then c i else 0)
    (ℓ₂' := fun c : Fin (n + 1) → ℝ ↦ ℓ₂.moveOff fun i ↦ if ℓ₁.endVertex ≤ i then 0 else c i)
    hb h₁ h₂ he₁ hs₂ s

/-- **The moved glued line near `ℓ₁`, jointly in `c`.** As `c → 0` within the nonnegative vectors
and `R → ∞`, the moved glued line with neck length `R`, translated by `-R`, tends to `ℓ₁`
uniformly on each compact set of times. -/
theorem tendstoUniformlyOn_moveOffGlue_sub (hb : ℓ₁.endVertex = ℓ₂.startVertex) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (p : (Fin (n + 1) → ℝ) × ℝ) s ↦ moveOffGlue ℓ₁ ℓ₂ p.1 p.2 (s - p.2))
      ℓ₁ (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ atTop) K := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.1 ?_ K hK
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      ℓ₁.continuous.continuousOn]
  exact fun s _ ↦ tendsto_moveOffGlue_sub_nhdsWithin hb s

/-- **The moved glued line near `ℓ₂`, jointly in `c`.** As `c → 0` within the nonnegative vectors
and `R → ∞`, the moved glued line with neck length `R`, translated by `R`, tends to `ℓ₂`
uniformly on each compact set of times. -/
theorem tendstoUniformlyOn_moveOffGlue_add (hb : ℓ₁.endVertex = ℓ₂.startVertex) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (p : (Fin (n + 1) → ℝ) × ℝ) s ↦ moveOffGlue ℓ₁ ℓ₂ p.1 p.2 (s + p.2))
      ℓ₂ (𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ atTop) K := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.1 ?_ K hK
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      ℓ₂.continuous.continuousOn]
  exact fun s _ ↦ tendsto_moveOffGlue_add_nhdsWithin hb s


variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The almost complex structure on the neck of the moved glued line.** For `c` nonnegative with
sum less than `1`, as `R + s` and `R - s` both tend to `∞`, the almost complex structure of a
family `σ` over the simplex at time `s` of the moved glued line with neck length `R` is eventually
that of the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem eventually_J_moveOffGlue_eq_vertexJ (σ : JHSimplex ω n)
    (hb : ℓ₁.endVertex = ℓ₂.startVertex) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i < 1) :
    ∀ᶠ p in comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.J ((moveOffGlue ℓ₁ ℓ₂ c p.1).curve p.2) = σ.vertexJ ℓ₁.endVertex :=
  σ.eventually_J_eq_vertexJ_of_tendsto (tendsto_curve_moveOffGlue_neck hb hc₀ hc₁)

/-- **The Hamiltonian on the neck of the moved glued line.** For `c` nonnegative with sum less
than `1`, as `R + s` and `R - s` both tend to `∞`, the Hamiltonian of a family `σ` over the
simplex at time `s` of the moved glued line with neck length `R` is eventually that of the common
vertex of `ℓ₁` and `ℓ₂`. -/
theorem eventually_H_moveOffGlue_eq_vertexH (σ : JHSimplex ω n)
    (hb : ℓ₁.endVertex = ℓ₂.startVertex) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∑ i, c i < 1) :
    ∀ᶠ p in comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.H ((moveOffGlue ℓ₁ ℓ₂ c p.1).curve p.2) = σ.vertexH ℓ₁.endVertex :=
  σ.eventually_H_eq_vertexH_of_tendsto (tendsto_curve_moveOffGlue_neck hb hc₀ hc₁)

/-- **The almost complex structure on the neck of the moved glued line, jointly in `c`.** As
`c → 0` within the nonnegative vectors and `R + s`, `R - s` tend to `∞`, the almost complex
structure of a family `σ` over the simplex at time `s` of the moved glued line with neck length
`R` is eventually that of the common vertex of `ℓ₁` and `ℓ₂`. -/
theorem eventually_J_moveOffGlue_eq_vertexJ_nhdsWithin (σ : JHSimplex ω n)
    (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ p in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ
        comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.J ((moveOffGlue ℓ₁ ℓ₂ p.1 p.2.1).curve p.2.2) = σ.vertexJ ℓ₁.endVertex :=
  σ.eventually_J_eq_vertexJ_of_tendsto (tendsto_curve_moveOffGlue_neck_nhdsWithin hb)

/-- **The Hamiltonian on the neck of the moved glued line, jointly in `c`.** As `c → 0` within the
nonnegative vectors and `R + s`, `R - s` tend to `∞`, the Hamiltonian of a family `σ` over the
simplex at time `s` of the moved glued line with neck length `R` is eventually that of the common
vertex of `ℓ₁` and `ℓ₂`. -/
theorem eventually_H_moveOffGlue_eq_vertexH_nhdsWithin (σ : JHSimplex ω n)
    (hb : ℓ₁.endVertex = ℓ₂.startVertex) :
    ∀ᶠ p in 𝓝[{c : Fin (n + 1) → ℝ | ∀ i, 0 ≤ c i}] 0 ×ˢ
        comap (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) (atTop ×ˢ atTop),
      σ.H ((moveOffGlue ℓ₁ ℓ₂ p.1 p.2.1).curve p.2.2) = σ.vertexH ℓ₁.endVertex :=
  σ.eventually_H_eq_vertexH_of_tendsto (tendsto_curve_moveOffGlue_neck_nhdsWithin hb)

end MoveOffGlue

end SimplexFlowLine

end Floer

end SymplecticGeometry

end
