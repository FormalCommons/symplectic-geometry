/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupPencil
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.LiftNormalization

/-!
# Normalized base data of a pencil, and the blowup at one base point

Let `π` be a map to `ℙ¹` on the complement of a finite set `B` in a four-manifold `M` modelled
on `Fin 2 → ℂ`, with a two-form `σ` and an almost complex structure `J`. *Normalized base data*
for `(σ, J, B, π)` consists of a radius `δ > 0`, maps `ψ b : StdSpace (Fin 2) → M` and matrices
`g b : GL (Fin 2) ℂ` such that `J` is compatible with `σ`, the images under the `ψ b` of the
closed ball of radius `δ` are pairwise disjoint, and at each `b ∈ B` the map `ψ b` is a symplectic
embedding of that ball, centred at `b`, pseudoholomorphic on the open ball, and along which `π` is
`z ↦ g b • [z]` off the centre. This is the form in which
`SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` provides Donaldson's pencils,
with `E = Fin 2 → ℂ`.

At each base point `b`, such data give a normalization `ψ b` of `(σ, J)` at `b` in the sense of
`SymplecticGeometry.IsNormalizedAt`, the pencil equation in its blowup chart, and normalized ball
embeddings: `ψ b` itself, for every weight `l` and width `ε < 1` with `l + ε < δ`. These are the
hypotheses of `SymplecticGeometry.IsLefschetzPencil.blowup`, so a Lefschetz pencil with normalized
base data can be blown up at any of its base points (McDuff–Salamon, §7.1 and the sketch of proof
after Theorem 7.4.12).

## Main definitions

* `SymplecticGeometry.IsNormalizedBaseData σ J B π δ ψ g`: the maps `ψ b` and the matrices `g b`
  are normalized base data of radius `δ` for `(σ, J, B, π)`.

## Main results

* `SymplecticGeometry.IsNormalizedBaseData.isNormalizedAt`: at a base point `b`, the map `ψ b`
  normalizes `(σ, J)` at `b`.
* `SymplecticGeometry.IsNormalizedBaseData.isNormalizedBallEmbedding`: it is a normalized ball
  embedding for that normalization, pseudoholomorphic on the closed ball of radius `l + ε`
  (`IsNormalizedBaseData.isPseudoholomorphicAt`).
* `SymplecticGeometry.IsNormalizedBaseData.pencil_eq_smul_mk_blowupChart`: the pencil is
  `x ↦ g b • [c x]` in the blowup chart `c` of that normalization.
* `SymplecticGeometry.IsNormalizedBaseData.isLefschetzPencil_blowup`: the blowup of a Lefschetz
  pencil with normalized base data at one of its base points carries a Lefschetz pencil.
* `SymplecticGeometry.IsNormalizedBaseData.blowup`: on that blowup, the lifts of the maps at the
  other base points are normalized base data of the same radius.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
-/

public section

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T1Space M]

/-- The maps `ψ b` and the matrices `g b` are *normalized base data* of radius `δ` for the
form `σ`, the almost complex structure `J` and the map `π` on the complement of `B`: `J` is
compatible with `σ`, `δ > 0`, the images under the `ψ b` of the closed ball of radius `δ` are
pairwise disjoint over `B`, and for each `b ∈ B` the map `ψ b` is a symplectic embedding of that
ball with `ψ b 0 = b`, pseudoholomorphic on the open ball from the standard structure `J₀` to `J`,
and at each `z ≠ 0` of the open ball, `ψ b z` lies off `B` and `π` there is `g b • [w]`, for `w`
the point `z` read in `Fin 2 → ℂ`. -/
def IsNormalizedBaseData (σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M)
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M) (B : Finset M)
    (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (δ : ℝ) (ψ : M → StdSpace (Fin 2) → M)
    (g : M → GL (Fin 2) ℂ) : Prop :=
  σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
    ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
      IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
        ∃ y : B.complOpens, (y : M) = ψ b z ∧ π y =
          g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz)

variable {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

theorem isNormalizedBaseData_def :
    IsNormalizedBaseData σ J B π δ ψ g ↔
      σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
          ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
            ∃ y : B.complOpens, (y : M) = ψ b z ∧ π y =
              g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz) :=
  Iff.rfl

namespace IsNormalizedBaseData

variable (hD : IsNormalizedBaseData σ J B π δ ψ g)
include hD

/-- The almost complex structure of normalized base data is compatible with the form. -/
theorem compatible : σ.Compatible J := hD.1

/-- The radius of normalized base data is positive. -/
theorem pos : 0 < δ := hD.2.1

/-- The images of the closed balls of radius `δ` under the maps of normalized base data are
pairwise disjoint over the base locus. -/
theorem pairwiseDisjoint : (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) :=
  hD.2.2.1

/-- At a base point `b`, the map `ψ b` of normalized base data normalizes `(σ, J)` at `b` on the
ball of radius `δ`. -/
theorem isNormalizedAt {b : M} (hb : b ∈ B) : IsNormalizedAt σ J b δ (ψ b) :=
  isNormalizedAt_def.2 ⟨hD.compatible, hD.pos, (hD.2.2.2 b hb).1, (hD.2.2.2 b hb).2.1,
    (hD.2.2.2 b hb).2.2.1⟩

/-- At a base point `b`, the map `ψ b` of normalized base data sends no nonzero point of the open
ball of radius `δ` into `B`. -/
theorem apply_notMem {b : M} (hb : b ∈ B) {z : StdSpace (Fin 2)} (hz : z ∈ ball 0 δ)
    (h0 : z ≠ 0) : ψ b z ∉ B := by
  obtain ⟨y, hy, -⟩ := (hD.2.2.2 b hb).2.2.2 z hz h0
  exact hy ▸ Finset.mem_complOpens.1 y.property

/-- Along the map `ψ b` of normalized base data at a base point `b`, the map `π` is `g b • [w]`
at `ψ b z` for `z ≠ 0` in the open ball of radius `δ`, with `w` the point `z` read in
`Fin 2 → ℂ`. -/
theorem apply_eq_smul_mk {b : M} (hb : b ∈ B) {z : StdSpace (Fin 2)} (hz : z ∈ ball 0 δ)
    (h0 : z ≠ 0) :
    π ⟨ψ b z, Finset.mem_complOpens.2 (hD.apply_notMem hb hz h0)⟩ =
      g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
        ((LinearEquiv.map_ne_zero_iff _).2 h0) := by
  obtain ⟨y, hy, hπ⟩ := (hD.2.2.2 b hb).2.2.2 z hz h0
  rw [← hπ]
  congr 1
  exact Subtype.ext hy.symm

/-- At a base point `b`, the map `π` of normalized base data is `x ↦ g b • [c x]` on the source
of the blowup chart `c` of the normalization `ψ b`, off the centre. -/
theorem pencil_eq_smul_mk_blowupChart {b : M} (hb : b ∈ B) (x : B.complOpens)
    (hx : (x : M) ∈ (hD.isNormalizedAt hb).blowupChart.source)
    (hx0 : (hD.isNormalizedAt hb).blowupChart x ≠ 0) :
    π x = g b • Projectivization.mk ℂ ((hD.isNormalizedAt hb).blowupChart x) hx0 :=
  (hD.isNormalizedAt hb).pencil_eq_smul_mk_blowupChart (fun _ hz h0 ↦ hD.apply_notMem hb hz h0)
    (fun _ hz h0 ↦ hD.apply_eq_smul_mk hb hz h0) x hx hx0

/-- At a base point `b`, the map `ψ b` of normalized base data is a normalized ball embedding of
radius `δ` for the normalization `ψ b`, for every positive weight `l` and every width
`0 < ε < 1` with `l + ε < δ`. -/
theorem isNormalizedBallEmbedding {b : M} (hb : b ∈ B) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hε₁ : ε < 1) (hlε : l + ε < δ) :
    IsNormalizedBallEmbedding (hD.isNormalizedAt hb) (ψ b) δ l ε :=
  (hD.isNormalizedAt hb).isNormalizedBallEmbedding hl hε hε₁ hlε

/-- At a base point `b`, the map `ψ b` of normalized base data is pseudoholomorphic, from the
standard structure `J₀` to `J`, at every point of the closed ball of radius `s < δ`. -/
theorem isPseudoholomorphicAt {b : M} (hb : b ∈ B) {s : ℝ} (hs : s < δ)
    {z : StdSpace (Fin 2)} (hz : z ∈ closedBall 0 s) :
    IsPseudoholomorphicAt (stdComplexStructure (Fin 2)).constSmooth J (ψ b) z :=
  (hD.isNormalizedAt hb).isPseudoholomorphicAt (closedBall_subset_ball hs hz)

/-- **Blowing up one base point of a pencil with normalized base data.** Let `π` be a Lefschetz
pencil for `(σ, J)` with base locus `B` and normalized base data `(δ, ψ, g)`, and let `b ∈ B`.
For every positive weight `l` and width `0 < ε < 1` with `l + ε < δ`, and every blowup profile `h`
of weight `l` and collar `ε`, the pencil map `Blowup.pencilMap c π (g b)` of the blowup at the
blowup chart `c` of `ψ b`, on the complement of `Blowup.blowdownPreimage c B`, is a Lefschetz
pencil for the blowup form of the normalized ball embedding `ψ b` and the almost complex blowup
of `J`. -/
theorem isLefschetzPencil_blowup [T2Space M] (hP : IsLefschetzPencil σ J B π) {b : M}
    (hb : b ∈ B) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (hε₁ : ε < 1) (hlε : l + ε < δ)
    {h : ℝ → ℝ} (hh : BlowupModel.IsBlowupProfile l ε h) :
    IsLefschetzPencil ((hD.isNormalizedBallEmbedding hb hl hε hε₁ hlε).normalizedBlowupForm h)
      (Blowup.almostComplexStructure (hD.isNormalizedAt hb).blowupChart J
        (hD.isNormalizedAt hb).blowupChart_isHolomorphic)
      (Blowup.blowdownPreimage (hD.isNormalizedAt hb).blowupChart B)
      (fun x ↦ Blowup.pencilMap (hD.isNormalizedAt hb).blowupChart π (g b) x) :=
  hP.blowup (hD.pencil_eq_smul_mk_blowupChart hb) _ hh
    (fun _ hz ↦ hD.isPseudoholomorphicAt hb hlε hz)
    (image_mono (closedBall_subset_ball hlε))

/-- **Normalized base data on the blowup at one base point.** Let `(δ, ψ, g)` be normalized base
data for `(σ, J, B, π)` and `b₀ ∈ B`, with blowup chart `c` of the normalization `ψ b₀`. Let `ψ'`
be a normalized ball embedding for that normalization, of weight `l` and width `ε`,
pseudoholomorphic on the closed ball of radius `l + ε`, which it maps into `ψ b₀ '' ball 0 δ`,
and let `h` be a blowup profile. Then on the blowup, for the blowup form of `ψ'`, the almost
complex blowup of `J` and the pencil map `Blowup.pencilMap c π (g b₀)`, the lifts
`Blowup.ofPunctured c ∘ ψ (blowdown c x)` and the matrices `g (blowdown c x)` are normalized base
data of the same radius `δ`, with base locus `Blowup.blowdownPreimage c B`. -/
theorem blowup [T2Space M] {b₀ : M} (hb₀ : b₀ ∈ B) {ψ' : StdSpace (Fin 2) → M} {r l ε : ℝ}
    (hψ : IsNormalizedBallEmbedding (hD.isNormalizedAt hb₀) ψ' r l ε) {h : ℝ → ℝ}
    (hh : BlowupModel.IsBlowupProfile l ε h)
    (hJψ : ∀ z ∈ closedBall (0 : StdSpace (Fin 2)) (l + ε),
      IsPseudoholomorphicAt (stdComplexStructure (Fin 2)).constSmooth J ψ' z)
    (hsub : ψ' '' closedBall 0 (l + ε) ⊆ ψ b₀ '' ball 0 δ) :
    IsNormalizedBaseData (hψ.normalizedBlowupForm h)
      (Blowup.almostComplexStructure (hD.isNormalizedAt hb₀).blowupChart J
        (hD.isNormalizedAt hb₀).blowupChart_isHolomorphic)
      (Blowup.blowdownPreimage (hD.isNormalizedAt hb₀).blowupChart B)
      (fun x ↦ Blowup.pencilMap (hD.isNormalizedAt hb₀).blowupChart π (g b₀) x) δ
      (fun x ↦ Blowup.ofPunctured (hD.isNormalizedAt hb₀).blowupChart ∘
        ψ (Blowup.blowdown (hD.isNormalizedAt hb₀).blowupChart x))
      (fun x ↦ g (Blowup.blowdown (hD.isNormalizedAt hb₀).blowupChart x)) := by
  set c := (hD.isNormalizedAt hb₀).blowupChart
  have hlift {x : Blowup c} (hx : x ∈ Blowup.blowdownPreimage c B) :
      Blowup.ofPunctured c (Blowup.blowdown c x) = x :=
    Blowup.ofPunctured_blowdown (Blowup.notMem_exceptionalDivisor_of_mem_blowdownPreimage hx)
  refine ⟨hψ.compatible_normalizedBlowupForm hh hJψ, hD.pos, fun x hx y hy hxy ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hne : Blowup.blowdown c x ≠ Blowup.blowdown c y := fun h ↦
      hxy (by rw [← hlift hx, ← hlift hy, h])
    exact Blowup.disjoint_ofPunctured_comp_image_iff.2 (hD.pairwiseDisjoint
      (Blowup.mem_blowdownPreimage.1 hx).1 (Blowup.mem_blowdownPreimage.1 hy).1 hne)
  obtain ⟨hb, hne⟩ := Blowup.mem_blowdownPreimage.1 hx
  -- The closed ball of `ψ b` at the other base point avoids `ψ' '' closedBall 0 (l + ε)`.
  have hN' := hψ.isNormalizedAt_ofPunctured_comp hh hJψ (hD.isNormalizedAt hb)
    ((hD.pairwiseDisjoint hb hb₀ hne).mono_right (hsub.trans (image_mono ball_subset_closedBall)))
  rw [hlift hx] at hN'
  refine ⟨hN'.isSymplecticBallEmbedding, hN'.map_zero, hN'.isPseudoholomorphicOn,
    fun z hz h0 ↦ ⟨⟨_, Finset.mem_complOpens.2 fun hmem ↦
      hD.apply_notMem hb hz h0 (Blowup.ofPunctured_mem_blowdownPreimage_iff.1 hmem).1⟩, rfl,
      Blowup.pencilMap_ofPunctured_comp_eq_smul_mk hb₀ (fun _ hz h0 ↦ hD.apply_notMem hb hz h0)
        (fun _ hz h0 ↦ hD.apply_eq_smul_mk hb hz h0) hz h0⟩⟩

end IsNormalizedBaseData

end SymplecticGeometry

end
