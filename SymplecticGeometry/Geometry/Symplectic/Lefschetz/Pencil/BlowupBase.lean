/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Charts of the blowup pencil at its base points

Let `π` be a Lefschetz pencil on `M` with base locus `B`, for `σ` and `J`, and let `c` be a
blowup chart at `p₀` that is pseudoholomorphic from `J` to the standard structure of `ℂ²`. The
base locus of the pencil map `Blowup.pencilMap c π g` of the blowup `Blowup c` is
`Blowup.blowdownPreimage c B`, the points off the exceptional divisor whose blowdown is a point of
`B` other than `p₀`.

At each such point `b`, the pencil map has a chart as the base-point condition of a Lefschetz
pencil asks, for the almost complex blowup `Blowup.almostComplexStructure c J hJ`
(`SymplecticGeometry.IsLefschetzPencil.exists_chart_blowup`). It is the chart of `π` at the
blowdown of `b` (`IsLefschetzPencil.exists_chart`), read through a partial diffeomorphism that
agrees with the blowdown and whose source avoids the exceptional divisor. The blowdown is a local
diffeomorphism off the divisor (`Blowup.isLocalDiffeomorphAt_blowdown_real`) and is
pseudoholomorphic everywhere (`Blowup.isPseudoholomorphicAt_blowdown`), so
`IsLocalDiffeomorphAt.exists_partialDiffeomorph_isPseudoholomorphicAt` gives that partial
diffeomorphism. On its source the pencil map is `π ∘ blowdown` (`Blowup.pencilMap_of_notMem`).
This is the hypothesis `hbase` of `IsLefschetzPencil.of_isLefschetzChart` for the pencil map of
the blowup.

## Main results

* `SymplecticGeometry.IsLefschetzPencil.exists_chart_blowup`: at each point of
  `Blowup.blowdownPreimage c B`, a chart into `ℂ²`, pseudoholomorphic for the almost complex
  blowup and vanishing at the point, in which the pencil map of the blowup is `x ↦ [φ x]` off the
  base locus.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Topology Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

namespace IsLefschetzPencil

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T1Space M] {p₀ : M} {c : BlowupChart (n := 1) M p₀}
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}

/-- **Charts of the blowup pencil at its base points.** Let `π` be a Lefschetz pencil on `M` with
base locus `B`, and let `c` be a blowup chart at `p₀` that is pseudoholomorphic from `J` to the
standard structure of `ℂ²`. At each point `b` of `Blowup.blowdownPreimage c B`, there is a
partial diffeomorphism `φ` from the blowup to `ℂ²`, defined at `b` with `φ b = 0` and
pseudoholomorphic from the almost complex blowup of `J` at each point of its source, such that the
pencil map `Blowup.pencilMap c π g` is `x ↦ [φ x]` at the points `x` of the source off
`Blowup.blowdownPreimage c B` with `φ x ≠ 0`. -/
theorem exists_chart_blowup (h : IsLefschetzPencil σ J B π)
    (hJ : IsPseudoholomorphicOn J (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) c c.source)
    (g : GL (Fin 2) ℂ) {b : Blowup c} (hb : b ∈ Blowup.blowdownPreimage c B) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (Blowup c) (Fin 2 → ℂ) (⊤ : ℕ∞),
      b ∈ φ.source ∧ φ b = 0 ∧
      (∀ y ∈ φ.source, IsPseudoholomorphicAt (Blowup.almostComplexStructure c J hJ)
        (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y) ∧
      ∀ x ∈ φ.source, x ∉ Blowup.blowdownPreimage c B → ∀ hx : φ x ≠ 0,
        Blowup.pencilMap c π g x = Projectivization.mk ℂ (φ x) hx := by
  have hD := Blowup.notMem_exceptionalDivisor_of_mem_blowdownPreimage hb
  obtain ⟨ψ, hψb, hψ0, hψJ, hψπ⟩ := h.exists_chart _ (Blowup.mem_blowdownPreimage.1 hb).1
  -- A partial diffeomorphism that agrees with the blowdown, off the exceptional divisor.
  obtain ⟨Φ, hbΦ, hΦD, hΦ, hΦJ⟩ :=
    (Blowup.isLocalDiffeomorphAt_blowdown_real c hD).exists_partialDiffeomorph_isPseudoholomorphicAt
      (Filter.Eventually.of_forall (Blowup.isPseudoholomorphicAt_blowdown c J hJ))
      ((Blowup.isClosed_exceptionalDivisor c).isOpen_compl.mem_nhds hD)
  refine ⟨Φ.trans ψ, ?_, ?_, fun y hy ↦ ?_, fun x hx hxB hx0 ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    exact ⟨hbΦ, by rw [mem_preimage, ← hΦ hbΦ]; exact hψb⟩
  · rw [PartialDiffeomorph.coe_trans, comp_apply, ← hΦ hbΦ, hψ0]
  · rw [PartialDiffeomorph.trans_source] at hy
    rw [PartialDiffeomorph.coe_trans]
    exact (hψJ _ hy.2).comp (hΦJ y hy.1)
  · rw [PartialDiffeomorph.trans_source] at hx
    have hxD : x ∉ Blowup.exceptionalDivisor c := hΦD hx.1
    -- Off the divisor, a point off the base locus of the blowup has its blowdown off `B`.
    have hxB' : Blowup.blowdown c x ∈ B.complOpens := Finset.mem_complOpens.2 fun h ↦
      hxB (Blowup.mem_blowdownPreimage.2 ⟨h, by rwa [Ne, Blowup.blowdown_eq_center_iff]⟩)
    simp only [PartialDiffeomorph.coe_trans, comp_apply] at hx0 ⊢
    rw [Blowup.pencilMap_of_notMem hxD hxB']
    have hx2 : Blowup.blowdown c x ∈ ψ.source := by
      rw [hΦ hx.1]
      exact hx.2
    have hx0' : ψ (Blowup.blowdown c x) ≠ 0 := by rwa [hΦ hx.1]
    rw [hψπ ⟨_, hxB'⟩ hx2 hx0']
    simp_rw [hΦ hx.1]

end IsLefschetzPencil

end SymplecticGeometry

end
