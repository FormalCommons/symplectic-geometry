/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Critical points and Lefschetz charts of the pencil on the blowup, off the exceptional divisor

Let `c` be a blowup chart of `M` at `p₀`, `B` a finite set of points of `M` and
`π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)`. The pencil map `Blowup.pencilMap c π g` of the blowup is
`π ∘ blowdown` at the points off the exceptional divisor whose blowdown is not in `B`, and the
blowdown is a local diffeomorphism there. So at such a point `x` the pencil map of the blowup has
the same local behaviour as `π` at the blowdown of `x`: `x` is a critical point exactly when its
blowdown is one of `π`, and a Lefschetz chart of `π` there, read through the blowdown, is one of
the pencil map of the blowup for the almost complex blowup of `J`, since the blowdown is
pseudoholomorphic.

## Main results

* `SymplecticGeometry.Blowup.mem_criticalSet_pencilMap_iff`: a point off the exceptional divisor
  whose blowdown is not in `B` is a critical point of the pencil map of the blowup exactly when
  its blowdown is one of `π`.
* `SymplecticGeometry.Blowup.exists_isLefschetzChart_pencilMap`: if `π` is a Lefschetz fibration
  for the restriction of `J`, the pencil map of the blowup has a Lefschetz chart, for the almost
  complex blowup of `J`, at each such critical point, whose source avoids the exceptional divisor
  and `blowdownPreimage c B`. It is the chart of `π` pulled back along the blowdown
  (`SymplecticGeometry.IsLefschetzChart.exists_trans_of_isLocalDiffeomorphAt`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 (Theorem 7.1.21) and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] [T1Space M] {p₀ : M}
  {c : BlowupChart (n := 1) M p₀} {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
  {g : GL (Fin 2) ℂ}
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M]
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]

/-- **Critical points of the pencil map of the blowup off the exceptional divisor.** A point off
the exceptional divisor whose blowdown is not in `B` is a critical point of the pencil map of the
blowup exactly when its blowdown is a critical point of `π`. -/
theorem mem_criticalSet_pencilMap_iff {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) :
    x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g) ↔
      (⟨blowdown c x, hB⟩ : B.complOpens) ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π := by
  obtain ⟨f, hfl, hf, hfx⟩ := exists_isLocalDiffeomorphAt_lift_blowdown c hD hB
  have he := pencilMap_eventuallyEq_comp (π := π) (g := g) hD hB hf
  rw [mem_criticalSet_iff, mem_criticalSet_iff, ← hfx, ← hfl.isRegularPoint_comp_iff (by simp)]
  exact not_congr ⟨fun h ↦ h.congr_of_eventuallyEq he.symm, fun h ↦ h.congr_of_eventuallyEq he⟩

/-- **Lefschetz charts of the pencil map of the blowup off the exceptional divisor.** If `π` is a
Lefschetz fibration for the restriction of `J` to the complement of `B`, then at each critical
point of the pencil map of the blowup that is off the exceptional divisor and whose blowdown is
not in `B`, the pencil map has a Lefschetz chart for the almost complex blowup of `J`, whose
source avoids the exceptional divisor and the points whose blowdown is in `B`. -/
theorem exists_isLefschetzChart_pencilMap (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M)
    (hJ : IsPseudoholomorphicOn J
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) c c.source)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) B.complOpens}
    (hπ : IsLefschetzFibration σ (J.restrictOpen B.complOpens) π) {x : Blowup c}
    (hD : x ∉ exceptionalDivisor c) (hB : blowdown c x ∈ B.complOpens)
    (hx : x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g)) :
    ∃ φ i, IsLefschetzChart (almostComplexStructure c J hJ) (pencilMap c π g) x φ i ∧
      φ.source ⊆ (exceptionalDivisor c)ᶜ ∩ blowdown c ⁻¹' (B.complOpens : Set M) := by
  obtain ⟨f, hfl, hf, hfx⟩ := exists_isLocalDiffeomorphAt_lift_blowdown c hD hB
  have hcrit : f x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π :=
    hfx ▸ (mem_criticalSet_pencilMap_iff hD hB).1 hx
  obtain ⟨ψ, i, hψ⟩ := hπ.exists_model (f x) hcrit
  have hU := (isOpen_compl_exceptionalDivisor_inter_preimage (c := c)).mem_nhds ⟨hD, hB⟩
  -- Near `x`, `f` is pseudoholomorphic into the restriction of `J`, as the blowdown is into `J`.
  have hJf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt (almostComplexStructure c J hJ)
      (J.restrictOpen B.complOpens) f y := by
    filter_upwards [hU, hf.eventuallyEq_nhds] with y hy hfy
    have hfly : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ f y :=
      IsLocalDiffeomorphAt.subtypeVal_comp_iff.1
        ((isLocalDiffeomorphAt_blowdown_real c hy.1).congr_of_eventuallyEq hfy)
    exact IsPseudoholomorphicAt.of_comp
      ((isPseudoholomorphicAt_blowdown c J hJ y).congr_of_eventuallyEq hfy)
      (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val B.complOpens) (f y))
      (Manifold.mfderiv_subtype_val_injective (f y))
      (hfly.mdifferentiableAt (by simp))
  obtain ⟨Φ, hΦU, -, hΦ⟩ := hψ.exists_trans_of_isLocalDiffeomorphAt hfl hJf
    (pencilMap_eventuallyEq_comp hD hB hf) hU
  refine ⟨Φ.trans ψ, i, hΦ, fun y hy ↦ hΦU ?_⟩
  rw [PartialDiffeomorph.trans_source] at hy
  exact hy.1

end Blowup

end SymplecticGeometry

end
