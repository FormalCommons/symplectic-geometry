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
diffeomorphism. On its source the pencil map is `π ∘ blowdown` (`Blowup.pencilMap_of_notMem`,
`Blowup.blowdown_mem_complOpens_iff`), so `SymplecticGeometry.pencilChart_trans` composes it with
the chart of `π`.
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
  -- `pencilChart_trans` reads the base locus of the blowup as a `Finset.complOpens`.
  have := ChartedSpace.t1Space (Fin 2 → ℂ) (Blowup c)
  -- Off the divisor, a point off the base locus of the blowup has its blowdown off `B`.
  have hf (x : (Blowup.blowdownPreimage c B).complOpens) (hx : (x : Blowup c) ∈ Φ.source) :
      ∃ hx' : Φ x ∈ B.complOpens, Blowup.pencilMap c π g x = π ⟨Φ x, hx'⟩ := by
    have hB' := (Blowup.blowdown_mem_complOpens_iff (hΦD hx)).2
      (Finset.mem_complOpens.1 x.property)
    refine ⟨hΦ hx ▸ hB', ?_⟩
    rw [Blowup.pencilMap_of_notMem (hΦD hx) hB']
    exact congrArg π (Subtype.ext (hΦ hx))
  obtain ⟨h0, h1, h2, h3⟩ := pencilChart_trans Φ hbΦ hΦJ hf (by rwa [← hΦ hbΦ])
    (by rw [← hΦ hbΦ, hψ0]) hψJ hψπ
  exact ⟨Φ.trans ψ, h0, h1, h2, fun x hx hxB hx0 ↦ h3 ⟨x, Finset.mem_complOpens.2 hxB⟩ hx hx0⟩

end IsLefschetzPencil

end SymplecticGeometry

end
