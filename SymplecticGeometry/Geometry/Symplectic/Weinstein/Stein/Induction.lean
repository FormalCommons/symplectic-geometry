/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union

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

open scoped Manifold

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

end SymplecticGeometry

end
