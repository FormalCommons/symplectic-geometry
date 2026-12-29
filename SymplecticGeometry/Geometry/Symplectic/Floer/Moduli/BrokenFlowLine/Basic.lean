/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.UnitInterval
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Path.Extend.Real

/-!
# Broken flow lines on a simplex

The flow lines of `Floer.simplexFlowField n` on the simplex `orderPolytope (Fin n)` are the
`Floer.SimplexFlowLine n` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine`. This file counts the
non-constant ones up to translation of time, chains them into broken lines that run from the
top vertex `n` down to `0`, and shows that these chains are in bijection with the cube `[0, 1]ⁿ⁻¹`.

The non-constant flow lines, those whose two end vertices differ, form a sub-action
`Floer.SimplexFlowLine.nonconst n` of the action of `ℝ` by translations, and
`Floer.SimplexFlowLineClass n` is its quotient. A map on non-constant lines that does not change
under translation descends to the quotient (`Floer.SimplexFlowLineClass.lift`). The end vertices
and the ratios of a line are such maps, and a class is determined by them
(`Floer.SimplexFlowLineClass.ext`), as `Floer.SimplexFlowLine.exists_vadd_eq_iff` shows for the
lines.

A broken flow line `Floer.BrokenSimplexFlowLine n` is a list of classes, the first starting at
the vertex `n`, each ending where the next starts, and the last ending at the vertex `0`
(`Floer.SimplexFlowLineClass.IsChainFrom`). Every level is a class of a non-constant line: for
`n = 1` the line from `1` to `0`, followed by the constant line at `0`, would otherwise be a
second broken flow line besides the line alone, while the cube `Fin 0 → unitInterval` has one
point.

The coordinate of a broken flow line at the place `j`, between the coordinates `j` and `j + 1`
of the simplex, is the sum of the ratios at `j` of its levels. A ratio of a level is positive
exactly at the places strictly inside the block of coordinates that move along it
(`Floer.SimplexFlowLine.ratio_pos_iff`), and these blocks are disjoint for different levels, so
at most one summand is nonzero: the coordinate is the ratio at `j` of the level in which both
coordinates `j` and `j + 1` move, and `0` at a place where one level ends and the next starts.
Conversely the places with coordinate `0` give the vertices at which the line breaks, and the
other coordinates give the ratios of the levels between them, which any values in `(0, 1]` can be
(`Floer.SimplexFlowLine.exists_startVertex_eq_endVertex_eq_ratio_eq`). This gives the bijection
`Floer.brokenSimplexFlowLineEquivCube n`.

The closure of the range of a non-constant flow line adds its two end vertices to it
(`Floer.SimplexFlowLine.closure_range`) and is compact, since it is the range of a path
(Tau Ceti's `Path.range_ofTendstoAtBotAtTop`); it does not
change under translation, so it is defined on classes (`Floer.SimplexFlowLineClass.closedRange`).
The image of a broken flow line, `Floer.BrokenSimplexFlowLine.toNonemptyCompacts`, is the union
of these sets over its levels, with the vertices `n` and `0` added so that it is nonempty also
for `n = 0`. It is connected, since each level meets the next at a vertex
(`Floer.BrokenSimplexFlowLine.isConnected_toNonemptyCompacts`). A point of it that is not a
vertex lies on the line of a single class, as two flow lines through one point differ by a
translation, and the levels of a chain start at strictly decreasing vertices; so a broken flow
line is determined by its image (`Floer.BrokenSimplexFlowLine.toNonemptyCompacts_injective`).
Broken flow lines carry the topology induced from the Hausdorff topology of
`TopologicalSpace.NonemptyCompacts`, which is therefore Hausdorff.

## Main definitions

* `Floer.SimplexFlowLine.nonconst n`, the non-constant flow lines on the simplex;
* `Floer.SimplexFlowLineClass n`, the non-constant flow lines up to translation, with the descent
  of invariant maps `Floer.SimplexFlowLineClass.lift`, and `Floer.SimplexFlowLineClass.startVertex`,
  `Floer.SimplexFlowLineClass.endVertex` and `Floer.SimplexFlowLineClass.ratio`;
* `Floer.BrokenSimplexFlowLine n`, the chains of classes that run from the top vertex `n` down
  to `0`;
* `Floer.SimplexFlowLineClass.closedRange`, the closure of the range of the lines of a class, and
  `Floer.BrokenSimplexFlowLine.toNonemptyCompacts`, the image of a broken flow line, which gives
  `Floer.BrokenSimplexFlowLine n` its topology.

## Main results

* `Floer.SimplexFlowLineClass.ext`: a class is determined by its end vertices and its ratios.
* `Floer.brokenSimplexFlowLineEquivCube n`, the bijection of `Floer.BrokenSimplexFlowLine n`
  with `Fin (n - 1) → unitInterval`.
* `Floer.BrokenSimplexFlowLine.mem_levels_iff` and
  `Floer.mem_levels_brokenSimplexFlowLineEquivCube_symm_iff`: the levels of a broken flow line,
  and of the one with given coordinates in the cube, read off its coordinates.
* `Floer.BrokenSimplexFlowLine.toNonemptyCompacts_injective`: a broken flow line is determined by
  its image, so that `Floer.BrokenSimplexFlowLine n` is a Hausdorff space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer trajectories have broken flow lines
  on a simplex as parameters.
-/

public section

open Set

namespace SymplecticGeometry

namespace Floer

variable {n : ℕ}

namespace SimplexFlowLine

/-- The **non-constant flow lines** on the simplex, those whose end vertices differ, as a
sub-action of the action of `ℝ` by translations. -/
def nonconst (n : ℕ) : SubAddAction ℝ (SimplexFlowLine n) where
  carrier := {ℓ | ℓ.startVertex ≠ ℓ.endVertex}
  vadd_mem' a ℓ h := by simpa using h

@[simp]
theorem mem_nonconst {ℓ : SimplexFlowLine n} : ℓ ∈ nonconst n ↔ ℓ.startVertex ≠ ℓ.endVertex :=
  Iff.rfl

end SimplexFlowLine

/-- A **flow line class** on the simplex: a non-constant flow line on `orderPolytope (Fin n)` up
to translation of time. -/
def SimplexFlowLineClass (n : ℕ) : Type :=
  AddAction.orbitRel.Quotient ℝ (SimplexFlowLine.nonconst n)

namespace SimplexFlowLineClass

/-- The class of a non-constant flow line. -/
def mk (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) : SimplexFlowLineClass n :=
  Quotient.mk (AddAction.orbitRel ℝ (SimplexFlowLine.nonconst n)) ⟨ℓ, h⟩

@[elab_as_elim]
theorem ind {motive : SimplexFlowLineClass n → Prop} (h : ∀ ℓ hℓ, motive (mk ℓ hℓ))
    (c : SimplexFlowLineClass n) : motive c :=
  Quotient.ind (fun ℓ ↦ h ℓ.val ℓ.property) c

theorem exists_mk_eq (c : SimplexFlowLineClass n) : ∃ ℓ hℓ, mk ℓ hℓ = c :=
  ind (fun ℓ hℓ ↦ ⟨ℓ, hℓ, rfl⟩) c

/-- Two non-constant flow lines have the same class exactly when they differ by a
translation. -/
theorem mk_eq_mk_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} {h₁ : ℓ₁.startVertex ≠ ℓ₁.endVertex}
    {h₂ : ℓ₂.startVertex ≠ ℓ₂.endVertex} : mk ℓ₁ h₁ = mk ℓ₂ h₂ ↔ ∃ t : ℝ, t +ᵥ ℓ₁ = ℓ₂ :=
  TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_vadd_eq.trans (by simp [Subtype.ext_iff])

/-- A map `f` on the non-constant flow lines that does not change under translation of time
descends to their classes: the class of `ℓ` goes to `f ℓ`. -/
def lift {α : Type*} (f : ∀ ℓ : SimplexFlowLine n, ℓ.startVertex ≠ ℓ.endVertex → α)
    (hf : ∀ (t : ℝ) (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex)
      (h' : (t +ᵥ ℓ).startVertex ≠ (t +ᵥ ℓ).endVertex), f (t +ᵥ ℓ) h' = f ℓ h) :
    SimplexFlowLineClass n → α :=
  TauCeti.AddAction.orbitRelQuotientLift (fun ℓ ↦ f ℓ.val ℓ.property) fun t ℓ ↦
    hf t ℓ.val ℓ.property _

@[simp]
theorem lift_mk {α : Type*} (f : ∀ ℓ : SimplexFlowLine n, ℓ.startVertex ≠ ℓ.endVertex → α)
    (hf : ∀ (t : ℝ) (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex)
      (h' : (t +ᵥ ℓ).startVertex ≠ (t +ᵥ ℓ).endVertex), f (t +ᵥ ℓ) h' = f ℓ h)
    (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) : lift f hf (mk ℓ h) = f ℓ h :=
  TauCeti.AddAction.orbitRelQuotientLift_mk _

/-- The start vertex of a flow line class, that of any of its lines. -/
noncomputable def startVertex : SimplexFlowLineClass n → Fin (n + 1) :=
  lift (fun ℓ _ ↦ ℓ.startVertex) fun t ℓ _ _ ↦ SimplexFlowLine.startVertex_vadd t ℓ

/-- The end vertex of a flow line class, that of any of its lines. -/
noncomputable def endVertex : SimplexFlowLineClass n → Fin (n + 1) :=
  lift (fun ℓ _ ↦ ℓ.endVertex) fun t ℓ _ _ ↦ SimplexFlowLine.endVertex_vadd t ℓ

/-- The ratios of a flow line class, those of any of its lines. -/
noncomputable def ratio : SimplexFlowLineClass n → Fin (n - 1) → ℝ :=
  lift (fun ℓ _ ↦ ℓ.ratio) fun t ℓ _ _ ↦ SimplexFlowLine.ratio_vadd t ℓ

@[simp]
theorem startVertex_mk (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) :
    (mk ℓ h).startVertex = ℓ.startVertex :=
  lift_mk _ _ ℓ h

@[simp]
theorem endVertex_mk (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) :
    (mk ℓ h).endVertex = ℓ.endVertex :=
  lift_mk _ _ ℓ h

@[simp]
theorem ratio_mk (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) :
    (mk ℓ h).ratio = ℓ.ratio :=
  lift_mk _ _ ℓ h

/-- A flow line class ends at a vertex below the one it starts from. -/
theorem endVertex_lt_startVertex (c : SimplexFlowLineClass n) : c.endVertex < c.startVertex :=
  ind (fun ℓ h ↦ by simpa using lt_of_le_of_ne ℓ.endVertex_le_startVertex (Ne.symm h)) c

theorem ratio_nonneg (c : SimplexFlowLineClass n) (j : Fin (n - 1)) : 0 ≤ c.ratio j :=
  ind (fun ℓ _ ↦ by simpa using ℓ.ratio_nonneg j) c

theorem ratio_le_one (c : SimplexFlowLineClass n) (j : Fin (n - 1)) : c.ratio j ≤ 1 :=
  ind (fun ℓ _ ↦ by simpa using ℓ.ratio_le_one j) c

/-- The ratio of a flow line class at the place `j` is positive exactly when both coordinates `j`
and `j + 1` move along its lines. -/
theorem ratio_pos_iff (c : SimplexFlowLineClass n) (j : Fin (n - 1)) :
    0 < c.ratio j ↔ n ≤ (c.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + c.endVertex ≤ n :=
  ind (fun ℓ _ ↦ by simpa using ℓ.ratio_pos_iff j) c

/-- The ratio of a flow line class is `0` at a place where not both coordinates move. -/
theorem ratio_eq_zero (c : SimplexFlowLineClass n) {j : Fin (n - 1)}
    (h : ¬(n ≤ (c.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + c.endVertex ≤ n)) : c.ratio j = 0 :=
  le_antisymm (not_lt.1 (mt (c.ratio_pos_iff j).1 h)) (c.ratio_nonneg j)

/-- A flow line class is determined by its end vertices and its ratios. -/
@[ext]
theorem ext {c₁ c₂ : SimplexFlowLineClass n} (hs : c₁.startVertex = c₂.startVertex)
    (he : c₁.endVertex = c₂.endVertex) (hr : c₁.ratio = c₂.ratio) : c₁ = c₂ := by
  obtain ⟨ℓ₁, h₁, rfl⟩ := c₁.exists_mk_eq
  obtain ⟨ℓ₂, h₂, rfl⟩ := c₂.exists_mk_eq
  simp only [startVertex_mk, endVertex_mk, ratio_mk] at hs he hr
  exact mk_eq_mk_iff.2 (SimplexFlowLine.exists_vadd_eq_iff.2 ⟨hs, he, hr⟩)

/-- For `b < a`, any ratios in `(0, 1]` at the places strictly between the coordinates that move
from the vertex `a` to the vertex `b` are those of a flow line class from `a` to `b`. -/
theorem exists_startVertex_eq_endVertex_eq_ratio_eq {a b : Fin (n + 1)} (hab : b < a)
    (r : Fin (n - 1) → ℝ)
    (hr : ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → r j ∈ Ioc 0 1) :
    ∃ c : SimplexFlowLineClass n, c.startVertex = a ∧ c.endVertex = b ∧
      ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → c.ratio j = r j := by
  obtain ⟨ℓ, hs, he, h⟩ := SimplexFlowLine.exists_startVertex_eq_endVertex_eq_ratio_eq hab r hr
  exact ⟨mk ℓ (by rw [hs, he]; exact hab.ne'), by simpa using hs, by simpa using he,
    by simpa using h⟩

/-! ### Chains of flow line classes -/

/-- `IsChainFrom a l`: the list `l` of flow line classes is a chain from the vertex `a` to the
vertex `0`, its first class starting at `a`, each ending where the next starts, and the last
ending at `0`; the empty list is a chain from `0` alone. -/
def IsChainFrom : Fin (n + 1) → List (SimplexFlowLineClass n) → Prop
  | a, [] => a = 0
  | a, c :: l => c.startVertex = a ∧ IsChainFrom c.endVertex l

@[simp]
theorem isChainFrom_nil {a : Fin (n + 1)} : IsChainFrom a [] ↔ a = 0 := by
  rw [IsChainFrom]

@[simp]
theorem isChainFrom_cons {a : Fin (n + 1)} {c : SimplexFlowLineClass n}
    {l : List (SimplexFlowLineClass n)} :
    IsChainFrom a (c :: l) ↔ c.startVertex = a ∧ IsChainFrom c.endVertex l := by
  rw [IsChainFrom]

/-- The classes of a chain from `a` start at most at `a`. -/
theorem IsChainFrom.startVertex_le {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) {c : SimplexFlowLineClass n} (hc : c ∈ l) : c.startVertex ≤ a := by
  induction l generalizing a with
  | nil => simp at hc
  | cons d l ih =>
    obtain ⟨hs, hl⟩ := isChainFrom_cons.1 h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hs.le
    · exact (ih hl hc).trans (hs ▸ d.endVertex_lt_startVertex.le)

/-- Two classes of a chain are equal, or one of them starts no higher than where the other
ends. -/
theorem IsChainFrom.eq_or_startVertex_le_or_startVertex_le {a : Fin (n + 1)}
    {l : List (SimplexFlowLineClass n)} (h : IsChainFrom a l) {c d : SimplexFlowLineClass n}
    (hc : c ∈ l) (hd : d ∈ l) :
    c = d ∨ c.startVertex ≤ d.endVertex ∨ d.startVertex ≤ c.endVertex := by
  induction l generalizing a with
  | nil => simp at hc
  | cons e l ih =>
    obtain ⟨-, hl⟩ := isChainFrom_cons.1 h
    rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hl.startVertex_le hd'))
    · exact Or.inr (Or.inl (hl.startVertex_le hc'))
    · exact ih hl hc' hd'

/-- A vertex `v` with `0 < v ≤ a` lies on a class of a chain from `a`: below its start vertex or
at it, and above its end vertex. -/
theorem IsChainFrom.exists_mem_endVertex_lt_le {a : Fin (n + 1)}
    {l : List (SimplexFlowLineClass n)} (h : IsChainFrom a l) {v : Fin (n + 1)} (h0 : 0 < v)
    (hv : v ≤ a) : ∃ d ∈ l, d.endVertex < v ∧ v ≤ d.startVertex := by
  induction l generalizing a with
  | nil => exact absurd (hv.trans_eq (isChainFrom_nil.1 h)) (not_le.2 h0)
  | cons e l ih =>
    obtain ⟨hs, hl⟩ := isChainFrom_cons.1 h
    rcases lt_or_ge e.endVertex v with he | he
    · exact ⟨e, List.mem_cons_self, he, hs ▸ hv⟩
    · obtain ⟨d, hd, hd'⟩ := ih hl he
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

/-- The sum of the ratios at a place of the classes of a chain from `a` lies in `[0, 1]`, and it
is `0` unless the coordinate `j` of the vertex `a` is `1`. -/
private theorem sum_ratio_mem_Icc_and {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) (j : Fin (n - 1)) :
    (l.map (·.ratio j)).sum ∈ Icc (0 : ℝ) 1 ∧
      (0 < (l.map (·.ratio j)).sum → n ≤ (a : ℕ) + j) := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    obtain ⟨rfl, hl⟩ := isChainFrom_cons.1 h
    have hl' := ih hl
    have hlt := Fin.lt_def.1 c.endVertex_lt_startVertex
    simp only [List.map_cons, List.sum_cons]
    rcases (c.ratio_nonneg j).eq_or_lt with h0 | hpos
    · rw [← h0, zero_add]
      exact ⟨hl'.1, fun hp ↦ by have := hl'.2 hp; omega⟩
    · obtain ⟨h1, h2⟩ := (c.ratio_pos_iff j).1 hpos
      have : (l.map (·.ratio j)).sum = 0 :=
        le_antisymm (not_lt.1 fun hp ↦ by have := hl'.2 hp; omega) hl'.1.1
      rw [this, add_zero]
      exact ⟨⟨c.ratio_nonneg j, c.ratio_le_one j⟩, fun _ ↦ h1⟩

/-- The sum of the ratios at the place `j` of the classes of a chain from `a` is `0` when the
coordinate `j` of the vertex `a` is `0`. -/
theorem IsChainFrom.sum_ratio_eq_zero {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) {j : Fin (n - 1)} (hj : ¬n ≤ (a : ℕ) + j) :
    (l.map (·.ratio j)).sum = 0 :=
  le_antisymm (not_lt.1 (mt (sum_ratio_mem_Icc_and h j).2 hj)) (sum_ratio_mem_Icc_and h j).1.1

/-- The sums of the ratios at a place of the classes of a chain lie in `[0, 1]`. -/
theorem IsChainFrom.sum_ratio_mem_Icc {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) (j : Fin (n - 1)) : (l.map (·.ratio j)).sum ∈ Icc (0 : ℝ) 1 :=
  (sum_ratio_mem_Icc_and h j).1

/-- Two chains from `a` whose first classes end at different vertices have different sums of
ratios: at the place just below the higher of the two end vertices, the chain whose first
class ends there breaks, and the other does not. -/
private theorem exists_sum_ratio_ne {a : Fin (n + 1)} {c₁ c₂ : SimplexFlowLineClass n}
    {l₁ l₂ : List (SimplexFlowLineClass n)} (h₁ : IsChainFrom a (c₁ :: l₁))
    (h₂ : IsChainFrom a (c₂ :: l₂)) (h : c₁.endVertex < c₂.endVertex) :
    ∃ j : Fin (n - 1), ((c₁ :: l₁).map (·.ratio j)).sum ≠ ((c₂ :: l₂).map (·.ratio j)).sum := by
  obtain ⟨hs₁, hl₁⟩ := isChainFrom_cons.1 h₁
  obtain ⟨hs₂, hl₂⟩ := isChainFrom_cons.1 h₂
  have := Fin.lt_def.1 h
  have hlt := Fin.lt_def.1 c₂.endVertex_lt_startVertex
  have ha := a.isLt
  rw [hs₂] at hlt
  refine ⟨⟨n - c₂.endVertex - 1, by omega⟩, ne_of_gt ?_⟩
  simp only [List.map_cons, List.sum_cons]
  rw [c₂.ratio_eq_zero (by simp only; omega), hl₂.sum_ratio_eq_zero (by simp only; omega),
    add_zero]
  exact add_pos_of_pos_of_nonneg ((c₁.ratio_pos_iff _).2 ⟨by simp only [hs₁]; omega,
    by simp only; omega⟩) (hl₁.sum_ratio_mem_Icc _).1

/-- A chain from `a` is determined by the sums of the ratios of its classes. -/
theorem IsChainFrom.eq_of_sum_ratio_eq {a : Fin (n + 1)}
    {l₁ l₂ : List (SimplexFlowLineClass n)} (h₁ : IsChainFrom a l₁) (h₂ : IsChainFrom a l₂)
    (h : ∀ j, (l₁.map (·.ratio j)).sum = (l₂.map (·.ratio j)).sum) : l₁ = l₂ := by
  induction l₁ generalizing a l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons c l₂ =>
      obtain ⟨hs, -⟩ := isChainFrom_cons.1 h₂
      exact absurd (hs.trans (isChainFrom_nil.1 h₁) ▸ c.endVertex_lt_startVertex)
        (Fin.not_lt_zero _)
  | cons c₁ l₁ ih =>
    cases l₂ with
    | nil =>
      obtain ⟨hs, -⟩ := isChainFrom_cons.1 h₁
      exact absurd (hs.trans (isChainFrom_nil.1 h₂) ▸ c₁.endVertex_lt_startVertex)
        (Fin.not_lt_zero _)
    | cons c₂ l₂ =>
      have hb : c₁.endVertex = c₂.endVertex := by
        rcases lt_trichotomy c₁.endVertex c₂.endVertex with hlt | heq | hlt
        · obtain ⟨j, hj⟩ := exists_sum_ratio_ne h₁ h₂ hlt
          exact absurd (h j) hj
        · exact heq
        · obtain ⟨j, hj⟩ := exists_sum_ratio_ne h₂ h₁ hlt
          exact absurd (h j).symm hj
      obtain ⟨hs₁, hl₁⟩ := isChainFrom_cons.1 h₁
      obtain ⟨hs₂, hl₂⟩ := isChainFrom_cons.1 h₂
      rw [← hb] at hl₂
      -- the first classes have the sums as ratios before the break, and `0` after it
      have hr : c₁.ratio = c₂.ratio := funext fun j ↦ by
        by_cases hj : (j : ℕ) + 2 + c₁.endVertex ≤ n
        · have e := h j
          simp only [List.map_cons, List.sum_cons] at e
          rwa [hl₁.sum_ratio_eq_zero (by omega), hl₂.sum_ratio_eq_zero (by omega), add_zero,
            add_zero] at e
        · rw [c₁.ratio_eq_zero (by omega), c₂.ratio_eq_zero (by rw [← hb]; omega)]
      obtain rfl := ext (hs₁.trans hs₂.symm) hb hr
      rw [ih hl₁ hl₂ fun j ↦ by simpa using h j]

/-- For `x` in the cube that is `0` at the places `j` where the coordinate `j` is `0` at the
vertex `a`, some chain from `a` has the sums of ratios `x`. -/
theorem exists_isChainFrom_sum_ratio_eq (a : Fin (n + 1)) (x : Fin (n - 1) → ℝ)
    (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) (hz : ∀ j : Fin (n - 1), ¬n ≤ (a : ℕ) + j → x j = 0) :
    ∃ l, IsChainFrom a l ∧ ∀ j, (l.map (·.ratio j)).sum = x j := by
  induction a using WellFoundedLT.induction generalizing x with
  | ind a ih =>
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ⟨[], isChainFrom_nil.2 rfl, fun j ↦ (hz j (by simp only [Fin.val_zero]; omega)).symm⟩
  -- the first class ends at the highest vertex below `a` at which `x` vanishes, or at `0`;
  -- these are the vertices below `a` at which the line may break
  set B : Finset (Fin (n + 1)) := Finset.univ.filter fun b ↦
    b < a ∧ (b = 0 ∨ ∀ j : Fin (n - 1), (j : ℕ) + b + 1 = n → x j = 0)
  have hB : B.Nonempty := ⟨0, by simp [B, Fin.pos_iff_ne_zero.2 ha0]⟩
  set b := B.max' hB
  have hbB : b < a ∧ (b = 0 ∨ ∀ j : Fin (n - 1), (j : ℕ) + b + 1 = n → x j = 0) :=
    (Finset.mem_filter.1 (B.max'_mem hB)).2
  have := a.isLt
  have := Fin.lt_def.1 hbB.1
  -- strictly between `b` and `a` the line does not break
  have hin (j : Fin (n - 1)) (h0 : n ≤ (a : ℕ) + j) (h1 : (j : ℕ) + 2 + b ≤ n) :
      x j ∈ Ioc 0 1 := by
    refine ⟨lt_of_le_of_ne (hx j).1 fun hj ↦ ?_, (hx j).2⟩
    have hmem : (⟨n - 1 - j, by omega⟩ : Fin (n + 1)) ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Fin.lt_def.2 (by simp only; omega), Or.inr fun j' hj' ↦ ?_⟩
      obtain rfl : j' = j := Fin.ext (by omega)
      exact hj.symm
    have : n - 1 - (j : ℕ) ≤ b := B.le_max' _ hmem
    omega
  obtain ⟨c, hcs, hce, hcr⟩ := exists_startVertex_eq_endVertex_eq_ratio_eq hbB.1 x hin
  -- the rest of the chain runs from `b` and has the coordinates of `x` from the break on
  set x' : Fin (n - 1) → ℝ := fun j ↦ if (j : ℕ) + 2 + b ≤ n then 0 else x j
  have hx' (j : Fin (n - 1)) : x' j ∈ Icc (0 : ℝ) 1 := by
    simp only [x']
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hx j
  have hz' (j : Fin (n - 1)) (hj : ¬n ≤ (b : ℕ) + j) : x' j = 0 := by
    simp only [x']
    split_ifs with h
    · rfl
    rcases hbB.2 with hb0 | hb
    · rw [hb0, Fin.val_zero] at hj h
      omega
    · exact hb j (by omega)
  obtain ⟨l, hl, hS⟩ := ih b hbB.1 x' hx' hz'
  refine ⟨c :: l, isChainFrom_cons.2 ⟨hcs, hce ▸ hl⟩, fun j ↦ ?_⟩
  simp only [List.map_cons, List.sum_cons, hS, x']
  split_ifs with hj
  · rw [add_zero]
    by_cases h0 : n ≤ (a : ℕ) + j
    · exact hcr j h0 hj
    · rw [c.ratio_eq_zero (by rw [hcs]; omega), hz j h0]
  · rw [c.ratio_eq_zero (by rw [hce]; omega), zero_add]

/-- Every point of the cube is the sums of ratios of a chain from the vertex `n`. -/
private theorem exists_isChainFrom_last_sum_ratio_eq (x : Fin (n - 1) → unitInterval) :
    ∃ l, IsChainFrom (Fin.last n) l ∧ ∀ j, (l.map (·.ratio j)).sum = x j :=
  exists_isChainFrom_sum_ratio_eq (Fin.last n) (fun j ↦ x j) (fun j ↦ (x j).property)
    fun j hj ↦ absurd (by simp only [Fin.val_last]; omega) hj

end SimplexFlowLineClass

/-! ### Broken flow lines -/

open SimplexFlowLineClass in
/-- A **broken flow line** on the simplex from the vertex `n` to the vertex `0`: a finite chain
of classes of non-constant flow lines up to translation, its levels, the first starting at the
vertex `n`, each ending where the next starts, and the last ending at the vertex `0`. -/
@[ext]
structure BrokenSimplexFlowLine (n : ℕ) where
  /-- The levels of the broken flow line, in their order. -/
  levels : List (SimplexFlowLineClass n)
  isChainFrom_levels : IsChainFrom (Fin.last n) levels

namespace BrokenSimplexFlowLine

open SimplexFlowLineClass

/-- The ratio at the place `j` of a level of a broken flow line is the sum of the ratios at `j`
of all its levels if both coordinates `j` and `j + 1` move along that level, and `0` otherwise. -/
theorem ratio_eq_ite_of_mem_levels (γ : BrokenSimplexFlowLine n) {c : SimplexFlowLineClass n}
    (hc : c ∈ γ.levels) (j : Fin (n - 1)) :
    c.ratio j = if n ≤ (c.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + c.endVertex ≤ n then
      (γ.levels.map (·.ratio j)).sum else 0 := by
  split_ifs with h
  swap
  · exact c.ratio_eq_zero h
  -- every other level lies in the part of the chain before `c` or after it
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.1 hc
  have key : ∀ (a : Fin (n + 1)) (l₁ : List (SimplexFlowLineClass n)),
      IsChainFrom a (l₁ ++ c :: l₂) → n ≤ (c.startVertex : ℕ) + j → c.startVertex ≤ a →
      ((l₁ ++ c :: l₂).map (·.ratio j)).sum = c.ratio j := by
    intro a l₁
    induction l₁ generalizing a with
    | nil =>
      intro hch _ _
      obtain ⟨-, hl₂⟩ := isChainFrom_cons.1 hch
      simp only [List.nil_append, List.map_cons, List.sum_cons]
      rw [hl₂.sum_ratio_eq_zero (by omega), add_zero]
    | cons d l₁ ih =>
      intro hch h0 _
      obtain ⟨-, hl⟩ := isChainFrom_cons.1 hch
      have hc_le : c.startVertex ≤ d.endVertex :=
        hl.startVertex_le (List.mem_append_right _ List.mem_cons_self)
      simp only [List.cons_append, List.map_cons, List.sum_cons]
      rw [ih _ hl h0 hc_le, d.ratio_eq_zero, zero_add]
      have := Fin.le_iff_val_le_val.1 hc_le
      omega
  rw [hl, key _ l₁ (hl ▸ γ.isChainFrom_levels) h.1 (Fin.le_last _)]

/-- The coordinate of a broken flow line is `0` at the place just below a vertex that no level
passes strictly. -/
private theorem sum_ratio_eq_zero_of_forall (γ : BrokenSimplexFlowLine n) {v : Fin (n + 1)}
    (hv : ∀ d ∈ γ.levels, ¬(d.endVertex < v ∧ v < d.startVertex)) {j : Fin (n - 1)}
    (hj : (j : ℕ) + v + 1 = n) : (γ.levels.map (·.ratio j)).sum = 0 := by
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  refine d.ratio_eq_zero fun h ↦ hv d hd ⟨Fin.lt_def.2 ?_, Fin.lt_def.2 ?_⟩ <;> omega

/-- The coordinate of a broken flow line is `0` at the place just below the end vertex of a
level, and just below its start vertex. -/
theorem sum_ratio_eq_zero_of_mem_levels (γ : BrokenSimplexFlowLine n)
    {c : SimplexFlowLineClass n} (hc : c ∈ γ.levels) {j : Fin (n - 1)}
    (hj : (j : ℕ) + c.endVertex + 1 = n ∨ (j : ℕ) + c.startVertex + 1 = n) :
    (γ.levels.map (·.ratio j)).sum = 0 := by
  have ord (d) (hd : d ∈ γ.levels) :=
    γ.isChainFrom_levels.eq_or_startVertex_le_or_startVertex_le hc hd
  have hlt (d : SimplexFlowLineClass n) := Fin.lt_def.1 d.endVertex_lt_startVertex
  rcases hj with hj | hj <;> refine γ.sum_ratio_eq_zero_of_forall (fun d hd ⟨h₁, h₂⟩ ↦ ?_) hj <;>
  · have := hlt c
    have := hlt d
    rw [Fin.lt_def] at h₁ h₂
    rcases ord d hd with rfl | h | h <;> (try rw [Fin.le_def] at h) <;> omega

/-- A flow line class is a level of a broken flow line exactly when the coordinates of the broken
line are `0` at the places just below its two end vertices, other than the vertices `n` and `0`,
and are its ratios at the places strictly between the coordinates that move along it. -/
theorem mem_levels_iff (γ : BrokenSimplexFlowLine n) (c : SimplexFlowLineClass n) :
    c ∈ γ.levels ↔
      (c.startVertex = Fin.last n ∨ ∀ j : Fin (n - 1), (j : ℕ) + c.startVertex + 1 = n →
        (γ.levels.map (·.ratio j)).sum = 0) ∧
      (c.endVertex = 0 ∨ ∀ j : Fin (n - 1), (j : ℕ) + c.endVertex + 1 = n →
        (γ.levels.map (·.ratio j)).sum = 0) ∧
      ∀ j : Fin (n - 1), n ≤ (c.startVertex : ℕ) + j → (j : ℕ) + 2 + c.endVertex ≤ n →
        c.ratio j = (γ.levels.map (·.ratio j)).sum := by
  refine ⟨fun hc ↦ ⟨Or.inr fun j hj ↦ γ.sum_ratio_eq_zero_of_mem_levels hc (Or.inr hj),
    Or.inr fun j hj ↦ γ.sum_ratio_eq_zero_of_mem_levels hc (Or.inl hj),
    fun j h0 h1 ↦ by
      rw [γ.ratio_eq_ite_of_mem_levels hc, ite_eq_left_iff.2 fun h ↦ absurd ⟨h0, h1⟩ h]⟩, ?_⟩
  rintro ⟨hs, he, hr⟩
  have hlt (d : SimplexFlowLineClass n) := Fin.lt_def.1 d.endVertex_lt_startVertex
  have hcs : c.startVertex ≤ Fin.last n := Fin.le_last _
  rw [Fin.le_def, Fin.val_last] at hcs
  -- the coordinate is positive at the places strictly inside a level
  have hpos {d} (hd : d ∈ γ.levels) (j : Fin (n - 1)) (h0 : n ≤ (d.startVertex : ℕ) + j)
      (h1 : (j : ℕ) + 2 + d.endVertex ≤ n) : 0 < (γ.levels.map (·.ratio j)).sum := by
    have := γ.ratio_eq_ite_of_mem_levels hd j
    rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨h0, h1⟩ h] at this
    rw [← this]
    exact (d.ratio_pos_iff j).2 ⟨h0, h1⟩
  -- the level `d` on which the start vertex of `c` lies starts there
  obtain ⟨d, hd, hde, hds⟩ := γ.isChainFrom_levels.exists_mem_endVertex_lt_le
    ((Fin.zero_le _).trans_lt c.endVertex_lt_startVertex) (Fin.le_last c.startVertex)
  rw [Fin.lt_def] at hde
  rw [Fin.le_def] at hds
  have hds' : d.startVertex = c.startVertex := by
    refine Fin.ext (le_antisymm ?_ hds)
    by_contra! h
    have := Fin.le_def.1 (Fin.le_last d.startVertex)
    rw [Fin.val_last] at this
    rcases hs with hs | hs
    · rw [hs, Fin.val_last] at h
      omega
    · exact (hpos hd ⟨n - c.startVertex - 1, by omega⟩ (by simp only; omega)
        (by simp only; omega)).ne' (hs _ (by simp only; omega))
  -- and it ends where `c` does
  have hde' : d.endVertex = c.endVertex := by
    have := hlt c
    have := hlt d
    rcases lt_trichotomy (d.endVertex : ℕ) c.endVertex with h | h | h
    · rcases he with he | he
      · rw [he, Fin.val_zero] at h
        omega
      · exact absurd (he ⟨n - c.endVertex - 1, by omega⟩ (by simp only; omega))
          (hpos hd _ (by simp only; omega) (by simp only; omega)).ne'
    · exact Fin.ext h
    · have hj : n ≤ (c.startVertex : ℕ) + (n - d.endVertex - 1) := by omega
      have h0 := (c.ratio_pos_iff ⟨n - d.endVertex - 1, by omega⟩).2 ⟨hj, by simp only; omega⟩
      rw [hr _ hj (by simp only; omega),
        γ.sum_ratio_eq_zero_of_mem_levels hd (Or.inl (by simp only; omega))] at h0
      exact h0.false.elim
  -- so `c` is the level `d`
  convert hd
  refine ext hds'.symm hde'.symm (funext fun j ↦ ?_)
  by_cases h : n ≤ (c.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + c.endVertex ≤ n
  · rw [hr j h.1 h.2, γ.ratio_eq_ite_of_mem_levels hd, hds', hde',
      ite_eq_left_iff.2 fun h' ↦ absurd h h']
  · rw [c.ratio_eq_zero h, d.ratio_eq_zero (by rwa [hds', hde'])]

end BrokenSimplexFlowLine

open SimplexFlowLineClass in
/-- The **broken flow lines** on the simplex from the vertex `n` to the vertex `0` are in
bijection with the cube `[0, 1]ⁿ⁻¹`: the coordinate at the place `j`, between the coordinates `j`
and `j + 1` of the simplex, is the ratio at `j` of the level along which both coordinates move,
and `0` where one level ends and the next starts. It is written as the sum of the ratios at `j`
of all levels, of which at most one is nonzero. For `n = 0` both sides have one point. -/
noncomputable def brokenSimplexFlowLineEquivCube (n : ℕ) :
    BrokenSimplexFlowLine n ≃ (Fin (n - 1) → unitInterval) where
  toFun γ j := ⟨(γ.levels.map (·.ratio j)).sum, γ.isChainFrom_levels.sum_ratio_mem_Icc j⟩
  invFun x := ⟨(exists_isChainFrom_last_sum_ratio_eq x).choose,
    (exists_isChainFrom_last_sum_ratio_eq x).choose_spec.1⟩
  left_inv γ := BrokenSimplexFlowLine.ext <| IsChainFrom.eq_of_sum_ratio_eq
    (exists_isChainFrom_last_sum_ratio_eq _).choose_spec.1 γ.isChainFrom_levels
    (exists_isChainFrom_last_sum_ratio_eq _).choose_spec.2
  right_inv x := funext fun j ↦ Subtype.ext
    ((exists_isChainFrom_last_sum_ratio_eq x).choose_spec.2 j)

@[simp]
theorem coe_brokenSimplexFlowLineEquivCube_apply (γ : BrokenSimplexFlowLine n)
    (j : Fin (n - 1)) :
    (brokenSimplexFlowLineEquivCube n γ j : ℝ) = (γ.levels.map (·.ratio j)).sum :=
  (rfl)

/-- The levels of the broken flow line with cube coordinates `x`: the flow line classes such that
`x` is `0` at the places just below their two end vertices, other than the vertices `n` and `0`,
and `x` is their ratio at the places strictly between the coordinates that move along them. -/
@[simp]
theorem mem_levels_brokenSimplexFlowLineEquivCube_symm_iff (x : Fin (n - 1) → unitInterval)
    (c : SimplexFlowLineClass n) :
    c ∈ ((brokenSimplexFlowLineEquivCube n).symm x).levels ↔
      (c.startVertex = Fin.last n ∨ ∀ j : Fin (n - 1), (j : ℕ) + c.startVertex + 1 = n →
        (x j : ℝ) = 0) ∧
      (c.endVertex = 0 ∨ ∀ j : Fin (n - 1), (j : ℕ) + c.endVertex + 1 = n → (x j : ℝ) = 0) ∧
      ∀ j : Fin (n - 1), n ≤ (c.startVertex : ℕ) + j → (j : ℕ) + 2 + c.endVertex ≤ n →
        c.ratio j = x j := by
  simp only [BrokenSimplexFlowLine.mem_levels_iff, ← coe_brokenSimplexFlowLineEquivCube_apply,
    Equiv.apply_symm_apply]

/-! ### The topology of broken flow lines -/

namespace SimplexFlowLine

/-- Translation of time does not change the range of a flow line. -/
@[simp]
theorem range_vadd (a : ℝ) (ℓ : SimplexFlowLine n) : range ⇑(a +ᵥ ℓ) = range ℓ := by
  have : ⇑(a +ᵥ ℓ) = ℓ ∘ (· + a) := funext (vadd_apply a ℓ)
  rw [this]
  exact (Equiv.addRight a).surjective.range_comp _

/-- The closure of the range of a flow line is the range together with its start vertex and its
end vertex. -/
theorem closure_range (ℓ : SimplexFlowLine n) :
    closure (range ℓ) =
      insert (simplexVertex n ℓ.startVertex) (insert (simplexVertex n ℓ.endVertex) (range ℓ)) :=
  -- the right side is the range of a path, so it is compact and hence closed
  have h := Path.range_ofTendstoAtBotAtTop ℓ.continuous ℓ.tendsto_atBot ℓ.tendsto_atTop
  Subset.antisymm
    (closure_minimal ((subset_insert _ _).trans (subset_insert _ _))
      (h ▸ isCompact_range (map_continuous _)).isClosed)
    (insert_subset (mem_closure_of_tendsto ℓ.tendsto_atBot (.of_forall mem_range_self))
      (insert_subset (mem_closure_of_tendsto ℓ.tendsto_atTop (.of_forall mem_range_self))
        subset_closure))

/-- The closure of the range of a flow line lies in the simplex. -/
theorem closure_range_subset_orderPolytope (ℓ : SimplexFlowLine n) :
    closure (range ℓ) ⊆ TauCeti.orderPolytope (Fin n) :=
  closure_minimal (range_subset_iff.2 ℓ.apply_mem_orderPolytope)
    TauCeti.isCompact_orderPolytope.isClosed

/-- The closure of the range of a flow line is compact. -/
theorem isCompact_closure_range (ℓ : SimplexFlowLine n) : IsCompact (closure (range ℓ)) := by
  rw [ℓ.closure_range,
    ← Path.range_ofTendstoAtBotAtTop ℓ.continuous ℓ.tendsto_atBot ℓ.tendsto_atTop]
  exact isCompact_range (map_continuous _)

/-- No point of a non-constant flow line is a vertex of the simplex. -/
theorem apply_ne_simplexVertex {ℓ : SimplexFlowLine n} (h : ℓ.startVertex ≠ ℓ.endVertex)
    (s : ℝ) (i : Fin (n + 1)) : ℓ s ≠ simplexVertex n i := fun hi ↦
  h ((ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq s).2 ⟨i, hi.symm⟩)

end SimplexFlowLine

namespace SimplexFlowLineClass

/-- The **closed range** of a flow line class: the closure in `Fin n → ℝ` of the range of any of
its lines, which is the range together with the two end vertices
(`SimplexFlowLineClass.closedRange_mk_eq_insert`). -/
noncomputable def closedRange : SimplexFlowLineClass n → Set (Fin n → ℝ) :=
  lift (fun ℓ _ ↦ closure (range ℓ)) fun t ℓ _ _ ↦ by rw [SimplexFlowLine.range_vadd]

@[simp]
theorem closedRange_mk (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) :
    (mk ℓ h).closedRange = closure (range ℓ) :=
  lift_mk _ _ ℓ h

/-- The closed range of the class of a line is the range of the line together with the start
vertex and the end vertex. -/
theorem closedRange_mk_eq_insert (ℓ : SimplexFlowLine n) (h : ℓ.startVertex ≠ ℓ.endVertex) :
    (mk ℓ h).closedRange =
      insert (simplexVertex n ℓ.startVertex) (insert (simplexVertex n ℓ.endVertex) (range ℓ)) :=
  (closedRange_mk ℓ h).trans ℓ.closure_range

theorem isCompact_closedRange (c : SimplexFlowLineClass n) : IsCompact c.closedRange :=
  c.ind fun ℓ h ↦ (closedRange_mk ℓ h).symm ▸ ℓ.isCompact_closure_range

theorem isConnected_closedRange (c : SimplexFlowLineClass n) : IsConnected c.closedRange :=
  c.ind fun ℓ h ↦ (closedRange_mk ℓ h).symm ▸ (isConnected_range ℓ.continuous).closure

theorem simplexVertex_startVertex_mem_closedRange (c : SimplexFlowLineClass n) :
    simplexVertex n c.startVertex ∈ c.closedRange :=
  c.ind fun ℓ h ↦ by
    rw [closedRange_mk_eq_insert, startVertex_mk]
    exact mem_insert _ _

theorem simplexVertex_endVertex_mem_closedRange (c : SimplexFlowLineClass n) :
    simplexVertex n c.endVertex ∈ c.closedRange :=
  c.ind fun ℓ h ↦ by
    rw [closedRange_mk_eq_insert, endVertex_mk]
    exact mem_insert_of_mem _ (mem_insert _ _)

/-- A point of a non-constant flow line `ℓ` lies in the closed range of only one class, that of
`ℓ`: two flow lines through one point differ by a translation. -/
theorem eq_mk_of_apply_mem_closedRange {c : SimplexFlowLineClass n} {ℓ : SimplexFlowLine n}
    (h : ℓ.startVertex ≠ ℓ.endVertex) {s : ℝ} (hs : ℓ s ∈ c.closedRange) : c = mk ℓ h := by
  induction c using ind with
  | h ℓ' h' =>
    rw [closedRange_mk_eq_insert] at hs
    rcases hs with hs | hs | ⟨t, ht⟩
    · exact (SimplexFlowLine.apply_ne_simplexVertex h s _ hs).elim
    · exact (SimplexFlowLine.apply_ne_simplexVertex h s _ hs).elim
    refine mk_eq_mk_iff.2 ⟨t - s, AddAction.injective s
      (SimplexFlowLine.ext_apply_zero ?_)⟩
    rw [SimplexFlowLine.vadd_apply_zero, SimplexFlowLine.vadd_apply_zero,
      SimplexFlowLine.vadd_apply, add_sub_cancel, ht]

/-- The levels of a chain start at strictly decreasing vertices. -/
theorem IsChainFrom.pairwise {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) : l.Pairwise fun c d ↦ d.startVertex < c.startVertex := by
  induction l generalizing a with
  | nil => exact List.Pairwise.nil
  | cons c l ih =>
    obtain ⟨-, hl⟩ := isChainFrom_cons.1 h
    exact List.pairwise_cons.2
      ⟨fun d hd ↦ (hl.startVertex_le hd).trans_lt c.endVertex_lt_startVertex, ih hl⟩

/-- Two chains with the same levels, as sets, are equal. -/
theorem IsChainFrom.eq_of_forall_mem_iff {a b : Fin (n + 1)}
    {l₁ l₂ : List (SimplexFlowLineClass n)} (h₁ : IsChainFrom a l₁) (h₂ : IsChainFrom b l₂)
    (h : ∀ c, c ∈ l₁ ↔ c ∈ l₂) : l₁ = l₂ := by
  let r : SimplexFlowLineClass n → SimplexFlowLineClass n → Prop :=
    fun c d ↦ d.startVertex < c.startVertex
  have : Std.Antisymm r := ⟨fun _ _ h h' ↦ (lt_asymm h h').elim⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  exact h₁.pairwise.eq_of_mem_iff h₂.pairwise h

/-- The closed ranges of the classes of a chain from `a`, together with the vertices `a` and `0`,
form a connected set: each class meets the next at a vertex. -/
theorem IsChainFrom.isConnected {a : Fin (n + 1)} {l : List (SimplexFlowLineClass n)}
    (h : IsChainFrom a l) :
    IsConnected (insert (simplexVertex n a) (insert (simplexVertex n 0)
      (⋃ c ∈ l, c.closedRange))) := by
  induction l generalizing a with
  | nil =>
    rw [isChainFrom_nil.1 h]
    simpa using isConnected_singleton
  | cons c l ih =>
    obtain ⟨rfl, hl⟩ := isChainFrom_cons.1 h
    have hs := c.simplexVertex_startVertex_mem_closedRange
    have he := c.simplexVertex_endVertex_mem_closedRange
    convert c.isConnected_closedRange.union ⟨_, he, mem_insert _ _⟩ (ih hl) using 1
    ext y
    simp only [mem_insert_iff, mem_union, List.mem_cons, iUnion_iUnion_eq_or_left]
    grind

end SimplexFlowLineClass

namespace BrokenSimplexFlowLine

open SimplexFlowLineClass TopologicalSpace

/-- The **image** of a broken flow line, as a nonempty compact subset of `Fin n → ℝ`: the union
of the closed ranges of its levels, together with the vertices `n` and `0`. For `n ≥ 1` these two
vertices lie on the first and on the last level; for `n = 0` there is no level, and the image is
the one point of the simplex. -/
noncomputable def toNonemptyCompacts (γ : BrokenSimplexFlowLine n) :
    NonemptyCompacts (Fin n → ℝ) where
  carrier := insert (simplexVertex n (Fin.last n))
    (insert (simplexVertex n 0) (⋃ c ∈ γ.levels, c.closedRange))
  isCompact' := (((γ.levels.finite_toSet.isCompact_biUnion fun c _ ↦
    c.isCompact_closedRange).insert _).insert _)
  nonempty' := insert_nonempty _ _

@[simp]
theorem coe_toNonemptyCompacts (γ : BrokenSimplexFlowLine n) :
    (γ.toNonemptyCompacts : Set (Fin n → ℝ)) = insert (simplexVertex n (Fin.last n))
      (insert (simplexVertex n 0) (⋃ c ∈ γ.levels, c.closedRange)) :=
  (rfl)

@[simp]
theorem mem_toNonemptyCompacts_iff (γ : BrokenSimplexFlowLine n) (x : Fin n → ℝ) :
    x ∈ γ.toNonemptyCompacts ↔ x = simplexVertex n (Fin.last n) ∨ x = simplexVertex n 0 ∨
      ∃ c ∈ γ.levels, x ∈ c.closedRange := by
  rw [← SetLike.mem_coe, coe_toNonemptyCompacts]
  simp only [mem_insert_iff, mem_iUnion, exists_prop]

theorem closedRange_subset_toNonemptyCompacts (γ : BrokenSimplexFlowLine n)
    {c : SimplexFlowLineClass n} (hc : c ∈ γ.levels) :
    c.closedRange ⊆ γ.toNonemptyCompacts := fun x hx ↦
  (γ.mem_toNonemptyCompacts_iff x).2 (Or.inr (Or.inr ⟨c, hc, hx⟩))

/-- The image of a broken flow line is connected. -/
theorem isConnected_toNonemptyCompacts (γ : BrokenSimplexFlowLine n) :
    IsConnected (γ.toNonemptyCompacts : Set (Fin n → ℝ)) := by
  rw [coe_toNonemptyCompacts]
  exact γ.isChainFrom_levels.isConnected

/-- If the image of a broken flow line lies in that of another, each of its levels is a level of
the other: a point of a level that is not a vertex lies on one level only. -/
theorem levels_subset_of_toNonemptyCompacts_le {γ₁ γ₂ : BrokenSimplexFlowLine n}
    (h : γ₁.toNonemptyCompacts ≤ γ₂.toNonemptyCompacts) : γ₁.levels ⊆ γ₂.levels := by
  intro c hc
  obtain ⟨ℓ, hℓ, rfl⟩ := c.exists_mk_eq
  have hmem : ℓ 0 ∈ (SimplexFlowLineClass.mk ℓ hℓ).closedRange := by
    rw [closedRange_mk]
    exact subset_closure (mem_range_self 0)
  rcases (γ₂.mem_toNonemptyCompacts_iff _).1 (h (γ₁.closedRange_subset_toNonemptyCompacts hc hmem))
    with h0 | h0 | ⟨d, hd, hd'⟩
  · exact (SimplexFlowLine.apply_ne_simplexVertex hℓ 0 _ h0).elim
  · exact (SimplexFlowLine.apply_ne_simplexVertex hℓ 0 _ h0).elim
  · rwa [← eq_mk_of_apply_mem_closedRange hℓ hd']

/-- A broken flow line is determined by its image. -/
theorem toNonemptyCompacts_injective :
    Function.Injective (toNonemptyCompacts : BrokenSimplexFlowLine n → _) := fun γ₁ γ₂ h ↦
  BrokenSimplexFlowLine.ext <| γ₁.isChainFrom_levels.eq_of_forall_mem_iff γ₂.isChainFrom_levels
    fun _ ↦ ⟨fun hc ↦ levels_subset_of_toNonemptyCompacts_le h.le hc,
      fun hc ↦ levels_subset_of_toNonemptyCompacts_le h.ge hc⟩

@[simp]
theorem toNonemptyCompacts_inj {γ₁ γ₂ : BrokenSimplexFlowLine n} :
    γ₁.toNonemptyCompacts = γ₂.toNonemptyCompacts ↔ γ₁ = γ₂ :=
  toNonemptyCompacts_injective.eq_iff

/-- The **topology of broken flow lines** on the simplex: the topology induced by their images in
`NonemptyCompacts (Fin n → ℝ)`, whose topology is that of the Hausdorff distance
(`IsCompact.nhds_hausdorff_eq_nhds_vietoris`).

This is the topology of convergence of chains. The images of a sequence converge to the image of
`γ` when every point of the image of `γ` is a limit of points of the images of the sequence, and
every limit of such points lies in the image of `γ`. Near a point of a level of `γ` that is not a
vertex, the flow lines through nearby points stay close to the line of that level on any bounded
interval of time, as the flow depends continuously on its initial point; so, after translating
time, each level of `γ` is a limit of pieces of the lines of the sequence, and these pieces
cover the sequence's images up to small neighbourhoods of the vertices at which the levels of `γ`
meet. Translation of time is not seen at all, since only images enter. -/
noncomputable instance : TopologicalSpace (BrokenSimplexFlowLine n) :=
  .induced toNonemptyCompacts inferInstance

theorem isInducing_toNonemptyCompacts :
    Topology.IsInducing (toNonemptyCompacts : BrokenSimplexFlowLine n → _) :=
  ⟨rfl⟩

theorem isEmbedding_toNonemptyCompacts :
    Topology.IsEmbedding (toNonemptyCompacts : BrokenSimplexFlowLine n → _) :=
  ⟨isInducing_toNonemptyCompacts, toNonemptyCompacts_injective⟩

@[fun_prop]
theorem continuous_toNonemptyCompacts :
    Continuous (toNonemptyCompacts : BrokenSimplexFlowLine n → _) :=
  isInducing_toNonemptyCompacts.continuous

instance : T2Space (BrokenSimplexFlowLine n) :=
  isEmbedding_toNonemptyCompacts.t2Space

end BrokenSimplexFlowLine

end Floer

end SymplecticGeometry

end
