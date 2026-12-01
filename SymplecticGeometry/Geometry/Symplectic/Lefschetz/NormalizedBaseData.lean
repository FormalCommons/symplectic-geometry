/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Basic
public import SymplecticGeometry.Topology.Sets.Opens.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Normalized base data of a map to `ℙ¹`

Let `π` be a map to `ℙ¹` on the complement of a finite set `B` in a manifold `M` with a two-form
`σ` and an almost complex structure `J`. *Normalized base data* for `(σ, J, B, π)` consist of a
radius `δ > 0`, maps `ψ b : StdSpace (Fin 2) → M` and matrices `g b : GL (Fin 2) ℂ` such that
`J` is compatible with `σ`, the images under the `ψ b` of the closed ball of radius `δ` are
pairwise disjoint, and at each `b ∈ B` the map `ψ b` is a symplectic embedding of that ball,
centred at `b`, pseudoholomorphic on the open ball, and along which `π` is `z ↦ g b • [z]` off
the centre.

Donaldson's pencils come with such data
(`SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap`), and, on a four-manifold
modelled on `Fin 2 → ℂ`, they are what blowing up a Lefschetz pencil at its base points needs
(`Lefschetz/Pencil/NormalizedBaseData.lean`). The model of `M` is arbitrary here; only the
existence of a symplectic ball embedding of `StdSpace (Fin 2)` ties it to dimension four.

## Main definitions

* `SymplecticGeometry.IsNormalizedBaseData σ J B π δ ψ g`: the maps `ψ b` and the matrices `g b`
  are normalized base data of radius `δ` for `(σ, J, B, π)`.

## Main results

* `SymplecticGeometry.isNormalizedBaseData_restrict_iff`: for a map `f` on all of `M`, normalized
  base data for its restriction to the complement of `B`, read at the points `ψ b z` themselves.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
-/

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T1Space M]

/-- The maps `ψ b` and the matrices `g b` are *normalized base data* of radius `δ` for the
form `σ`, the almost complex structure `J` and the map `π` on the complement of `B`: `J` is
compatible with `σ`, `δ > 0`, the images under the `ψ b` of the closed ball of radius `δ` are
pairwise disjoint over `B`, and for each `b ∈ B` the map `ψ b` is a symplectic embedding of that
ball with `ψ b 0 = b`, pseudoholomorphic on the open ball from the standard structure `J₀` to `J`,
and at each `z ≠ 0` of the open ball, `ψ b z` lies off `B` and `π` there is `g b • [w]`, for `w`
the point `z` read in `Fin 2 → ℂ`. -/
def IsNormalizedBaseData (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (B : Finset M) (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (δ : ℝ) (ψ : M → StdSpace (Fin 2) → M)
    (g : M → GL (Fin 2) ℂ) : Prop :=
  σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
    ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
      IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
        ∃ y : B.complOpens, (y : M) = ψ b z ∧ π y =
          g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz)

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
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

/-- For a map `f` defined on all of `M`, the condition of normalized base data on its
restriction to the complement of `B` reads at the points `ψ b z` themselves: they lie off `B`,
and `f` there is `g b • [w]`. -/
theorem isNormalizedBaseData_restrict_iff {f : M → ℙ ℂ (Fin 2 → ℂ)} :
    IsNormalizedBaseData σ J B (fun y : B.complOpens ↦ f y) δ ψ g ↔
      σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
          ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0, ψ b z ∉ B ∧
            f (ψ b z) = g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
              ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  refine isNormalizedBaseData_def.trans (and_congr_right' (and_congr_right' (and_congr_right'
    (forall₂_congr fun b _ ↦ and_congr_right' (and_congr_right' (and_congr_right'
      (forall₂_congr fun z _ ↦ forall_congr' fun hz ↦ ⟨?_, ?_⟩)))))))
  · rintro ⟨y, hy, hf⟩
    exact ⟨hy ▸ Finset.mem_complOpens.1 y.property, hy ▸ hf⟩
  · rintro ⟨hB, hf⟩
    exact ⟨⟨ψ b z, Finset.mem_complOpens.2 hB⟩, rfl, hf⟩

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

/-- At a base point `b`, the map `ψ b` of normalized base data is a symplectic embedding of the
closed ball of radius `δ`. -/
theorem isSymplecticBallEmbedding {b : M} (hb : b ∈ B) : IsSymplecticBallEmbedding σ δ (ψ b) :=
  (hD.2.2.2 b hb).1

/-- At a base point `b`, the map `ψ b` of normalized base data sends `0` to `b`. -/
theorem apply_zero {b : M} (hb : b ∈ B) : ψ b 0 = b :=
  (hD.2.2.2 b hb).2.1

/-- At a base point `b`, the map `ψ b` of normalized base data is pseudoholomorphic on the open
ball of radius `δ`, from the standard structure `J₀` to `J`. -/
theorem isPseudoholomorphicOn {b : M} (hb : b ∈ B) :
    IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) :=
  (hD.2.2.2 b hb).2.2.1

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

end IsNormalizedBaseData

end SymplecticGeometry

end
