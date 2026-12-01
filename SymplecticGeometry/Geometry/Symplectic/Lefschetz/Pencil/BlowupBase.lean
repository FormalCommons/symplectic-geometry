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

When `M` is Hausdorff, so is the blowup, and at each such point `b` the restriction of
the pencil map to the complement of its base locus has a pencil chart
(`SymplecticGeometry.IsPencilChart`) for the almost complex blowup
`Blowup.almostComplexStructure c J hJ`
(`SymplecticGeometry.IsLefschetzPencil.exists_chart_blowup`). It is the pencil chart of `π` at
the blowdown of `b` (`IsLefschetzPencil.exists_chart`), read through a partial diffeomorphism
that agrees with the blowdown and whose source avoids the exceptional divisor
(`SymplecticGeometry.IsPencilChart.trans`). The blowdown is a local
diffeomorphism off the divisor (`Blowup.isLocalDiffeomorphAt_blowdown_real`) and is
pseudoholomorphic everywhere (`Blowup.isPseudoholomorphicAt_blowdown`), so
`IsLocalDiffeomorphAt.exists_partialDiffeomorph_isPseudoholomorphicAt` gives that partial
diffeomorphism. On its source the pencil map is `π ∘ blowdown` (`Blowup.pencilMap_of_notMem`).
This is the hypothesis `hbase` of `IsLefschetzPencil.of_isLefschetzChart` for the pencil map of
the blowup.

## Main results

* `SymplecticGeometry.IsLefschetzPencil.exists_chart_blowup`: at each point of
  `Blowup.blowdownPreimage c B`, the pencil map of the blowup, restricted to the complement of
  that set, has a pencil chart for the almost complex blowup.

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
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T2Space M] {p₀ : M} {c : BlowupChart (n := 1) M p₀}
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}

/-- **Charts of the blowup pencil at its base points.** Let `π` be a Lefschetz pencil on the
Hausdorff manifold `M` with base locus `B`, and let `c` be a blowup chart at `p₀` that is
pseudoholomorphic from `J` to the standard structure of `ℂ²`. At each point `b` of `Blowup.blowdownPreimage c B`, the restriction
of the pencil map `Blowup.pencilMap c π g` to the complement of `Blowup.blowdownPreimage c B` has
a pencil chart at `b`, for the almost complex blowup of `J`. -/
theorem exists_chart_blowup (h : IsLefschetzPencil σ J B π)
    (hJ : IsPseudoholomorphicOn J (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) c c.source)
    (g : GL (Fin 2) ℂ) {b : Blowup c} (hb : b ∈ Blowup.blowdownPreimage c B) :
    ∃ φ, IsPencilChart (Blowup.almostComplexStructure c J hJ) (Blowup.blowdownPreimage c B)
      (fun x : (Blowup.blowdownPreimage c B).complOpens ↦ Blowup.pencilMap c π g x) b φ := by
  have hD := Blowup.notMem_exceptionalDivisor_of_mem_blowdownPreimage hb
  obtain ⟨ψ, hψ⟩ := h.exists_chart _ (Blowup.mem_blowdownPreimage.1 hb).1
  -- A partial diffeomorphism that agrees with the blowdown, off the exceptional divisor.
  obtain ⟨Φ, hbΦ, hΦD, hΦ, hΦJ⟩ :=
    (Blowup.isLocalDiffeomorphAt_blowdown_real c hD).exists_partialDiffeomorph_isPseudoholomorphicAt
      (Filter.Eventually.of_forall (Blowup.isPseudoholomorphicAt_blowdown c J hJ))
      ((Blowup.isClosed_exceptionalDivisor c).isOpen_compl.mem_nhds hD)
  refine ⟨Φ.trans ψ, .trans Φ (by rwa [← hΦ hbΦ]) hbΦ hΦJ fun x hx ↦ ?_⟩
  have hxD : (x : Blowup c) ∉ Blowup.exceptionalDivisor c := hΦD hx
  -- Off the divisor, a point off the base locus of the blowup has its blowdown off `B`.
  have hxB : Blowup.blowdown c x ∈ B.complOpens := Finset.mem_complOpens.2 fun h ↦
    Finset.mem_complOpens.1 x.property
      (Blowup.mem_blowdownPreimage.2 ⟨h, by rwa [Ne, Blowup.blowdown_eq_center_iff]⟩)
  refine ⟨hΦ hx ▸ hxB, ?_⟩
  rw [Blowup.pencilMap_of_notMem hxD hxB]
  exact congrArg π (Subtype.ext (hΦ hx))

end IsLefschetzPencil

end SymplecticGeometry

end
