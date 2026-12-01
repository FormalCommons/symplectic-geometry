/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupPencil
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.NormalizedBaseData

/-!
# The blowup of a pencil with normalized base data at one base point

Let `M` be a four-manifold modelled on `Fin 2 → ℂ`, and let `(δ, ψ, g)` be normalized base
data for `(σ, J, B, π)` (`SymplecticGeometry.IsNormalizedBaseData`, in
`Lefschetz/NormalizedBaseData.lean`), as
`SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` provides them for Donaldson's
pencils, with `E = Fin 2 → ℂ`.

At each base point `b`, such data give a normalization `ψ b` of `(σ, J)` at `b` in the sense of
`SymplecticGeometry.IsNormalizedAt`, the pencil equation in its blowup chart, and normalized ball
embeddings: `ψ b` itself, for every weight `l` and width `ε < 1` with `l + ε < δ`. These are the
hypotheses of `SymplecticGeometry.IsLefschetzPencil.blowup`, so a Lefschetz pencil with normalized
base data can be blown up at any of its base points (McDuff–Salamon, §7.1 and the sketch of proof
after Theorem 7.4.12).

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

variable {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

namespace IsNormalizedBaseData

variable (hD : IsNormalizedBaseData σ J B π δ ψ g)
include hD

/-- At a base point `b`, the map `ψ b` of normalized base data normalizes `(σ, J)` at `b` on the
ball of radius `δ`. -/
theorem isNormalizedAt {b : M} (hb : b ∈ B) : IsNormalizedAt σ J b δ (ψ b) :=
  isNormalizedAt_def.2 ⟨hD.compatible, hD.pos, hD.isSymplecticBallEmbedding hb, hD.apply_zero hb,
    hD.isPseudoholomorphicOn hb⟩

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

end IsNormalizedBaseData

end SymplecticGeometry

end
