/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap

/-!
# Fibre closures under the blowup at one base point

Let `c` be a blowup chart of `M` at a point `p₀` of a finite set `B`, `π` a map on the
complement of `B` to `ℙ ℂ (Fin 2 → ℂ)`, and `g : GL (Fin 2) ℂ`. On the blowup `Blowup c`, the
map `Blowup.pencilMap c π g`, restricted to the complement of `B' = Blowup.blowdownPreimage c B`,
is the pencil map of the blowup (`Lefschetz/Pencil/BlowupMap.lean`). This file compares its fibre
closures with those of `π`.

The fibre closure of the blowup over `t` meets the exceptional divisor in the single point over
the line `g⁻¹ • t`, since the pencil map sends the point over `ℓ` to `g • ℓ`. Off the divisor
the blowdown is injective and the pencil map is `π ∘ blowdown`, and the divisor is sent to
`p₀ ∈ B`. So the blowdown maps the fibre closure of the blowup over `t` bijectively onto that of
`π` over `t`, and, when `M` is compact and Hausdorff, homeomorphically.

## Main results

* `SymplecticGeometry.Blowup.fiberClosure_pencilMap_inter_exceptionalDivisor`: the fibre closure
  over `t` meets the exceptional divisor exactly in `ofDirection c (g⁻¹ • t)`.
* `SymplecticGeometry.Blowup.injOn_blowdown_fiberClosure_pencilMap`: the blowdown is injective
  on each fibre closure of the blowup.
* `SymplecticGeometry.Blowup.bijOn_blowdown_fiberClosure_pencilMap`: it maps the fibre closure
  over `t` bijectively onto the fibre closure of `π` over `t`.
* `SymplecticGeometry.Blowup.fiberClosureHomeomorph`: for `M` compact and Hausdorff and `π`
  smooth of the form `g • [c x]` near `p₀`, the blowdown as a homeomorphism between the two fibre
  closures.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  the sketch of proof after Theorem 7.4.12.
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, AMS (1999), §8.2.
-/

public section

noncomputable section

open Set Function Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open GluedAlong

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] [T2Space M] {p₀ : M}
  {c : BlowupChart (n := 1) M p₀} {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
  {g : GL (Fin 2) ℂ} {t : ℙ ℂ (Fin 2 → ℂ)}

/-- The point of the exceptional divisor over the line `g⁻¹ • t` lies in the fibre closure of the
pencil map of the blowup over `t`. -/
theorem ofDirection_mem_fiberClosure_pencilMap :
    ofDirection c (g⁻¹ • t) ∈ fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t := by
  refine mem_fiberClosure_comp_val_iff.2 (.inr ⟨fun h ↦ ?_, ?_⟩)
  · exact notMem_exceptionalDivisor_of_mem_blowdownPreimage h
      (ofDirection_mem_exceptionalDivisor c _)
  · rw [pencilMap_ofDirection, smul_inv_smul]

/-- **The fibre closure at the exceptional divisor.** The fibre closure of the pencil map of the
blowup over `t` meets the exceptional divisor in exactly one point, the point over the line
`g⁻¹ • t`. -/
theorem fiberClosure_pencilMap_inter_exceptionalDivisor :
    fiberClosure (blowdownPreimage c B)
        (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t ∩
      exceptionalDivisor c = {ofDirection c (g⁻¹ • t)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨ofDirection_mem_fiberClosure_pencilMap, ofDirection_mem_exceptionalDivisor c _⟩)
  rintro x ⟨hx, hD⟩
  obtain ⟨ℓ, rfl⟩ := (exceptionalDivisor_def c ▸ hD : x ∈ range (ofDirection c))
  rcases mem_fiberClosure_comp_val_iff.1 hx with h | ⟨-, h⟩
  · exact absurd (ofDirection_mem_exceptionalDivisor c ℓ)
      (notMem_exceptionalDivisor_of_mem_blowdownPreimage h)
  · rw [pencilMap_ofDirection] at h
    rw [mem_singleton_iff, ← h, inv_smul_smul]

/-- **The blowdown maps fibre closures into fibre closures.** When the centre `p₀` is a point of
`B`, the blowdown maps the fibre closure of the pencil map of the blowup over `t` into the fibre
closure of `π` over `t`. -/
theorem mapsTo_blowdown_fiberClosure_pencilMap (hp₀ : p₀ ∈ B) :
    MapsTo (blowdown c) (fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t)
      (fiberClosure B π t) := by
  intro x hx
  rw [mem_fiberClosure_iff]
  rcases mem_fiberClosure_comp_val_iff.1 hx with h | ⟨h, ht⟩
  · exact .inl (mem_blowdownPreimage.1 h).1
  by_cases hD : x ∈ exceptionalDivisor c
  · exact .inl (((blowdown_eq_center_iff c).2 hD).symm ▸ hp₀)
  by_cases hB : blowdown c x ∈ B
  · exact absurd (mem_blowdownPreimage.2 ⟨hB, by rwa [Ne, blowdown_eq_center_iff]⟩) h
  · exact .inr ⟨Finset.mem_complOpens.2 hB, by rwa [← pencilMap_of_notMem (π := π) (g := g) hD]⟩

/-- **The blowdown maps fibre closures onto fibre closures.** Every point of the fibre closure of
`π` over `t` is the blowdown of a point of the fibre closure of the pencil map of the blowup over
`t`: the centre is the blowdown of the point over the line `g⁻¹ • t`. -/
theorem surjOn_blowdown_fiberClosure_pencilMap :
    SurjOn (blowdown c) (fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t)
      (fiberClosure B π t) := by
  intro y hy
  by_cases hy₀ : y = p₀
  · exact ⟨_, ofDirection_mem_fiberClosure_pencilMap, by rw [blowdown_ofDirection, hy₀]⟩
  obtain ⟨x, hxD, rfl⟩ : ∃ x ∉ exceptionalDivisor c, blowdown c x = y :=
    ⟨_, inl_notMem_exceptionalDivisor c ⟨y, (mem_puncturedOpens c).2 hy₀⟩, blowdown_inl c _⟩
  refine ⟨x, mem_fiberClosure_comp_val_iff.2 ?_, rfl⟩
  rcases mem_fiberClosure_iff.1 hy with h | ⟨hB, ht⟩
  · exact .inl (mem_blowdownPreimage.2 ⟨h, hy₀⟩)
  · refine .inr ⟨fun h ↦ Finset.mem_complOpens.1 hB (mem_blowdownPreimage.1 h).1, ?_⟩
    rwa [pencilMap_of_notMem hxD hB]

/-- **The blowdown is injective on fibre closures.** The blowdown is injective on each fibre
closure of the pencil map of the blowup: off the exceptional divisor it is injective, and the
fibre closure meets the divisor, the preimage of the centre, in one point. -/
theorem injOn_blowdown_fiberClosure_pencilMap :
    InjOn (blowdown c) (fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t) := by
  have key : ∀ {x y}, x ∈ fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t →
      y ∈ fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t →
      blowdown c x = blowdown c y → x ∈ exceptionalDivisor c → x = y := by
    intro x y hx hy hxy hD
    have hDy : y ∈ exceptionalDivisor c := by
      rw [← blowdown_eq_center_iff, ← hxy, blowdown_eq_center_iff]
      exact hD
    have h := fiberClosure_pencilMap_inter_exceptionalDivisor (c := c) (B := B) (π := π)
      (g := g) (t := t)
    have hx' : x ∈ ({ofDirection c (g⁻¹ • t)} : Set (Blowup c)) := h ▸ ⟨hx, hD⟩
    have hy' : y ∈ ({ofDirection c (g⁻¹ • t)} : Set (Blowup c)) := h ▸ ⟨hy, hDy⟩
    exact hx'.trans hy'.symm
  intro x hx y hy hxy
  by_cases hD : x ∈ exceptionalDivisor c
  · exact key hx hy hxy hD
  by_cases hDy : y ∈ exceptionalDivisor c
  · exact (key hy hx hxy.symm hDy).symm
  · exact injOn_blowdown c hD hDy hxy

/-- **The blowdown is a bijection of fibre closures.** When the centre `p₀` is a point of `B`, the
blowdown maps the fibre closure of the pencil map of the blowup over `t` bijectively onto the
fibre closure of `π` over `t`. -/
theorem bijOn_blowdown_fiberClosure_pencilMap (hp₀ : p₀ ∈ B) :
    BijOn (blowdown c) (fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t)
      (fiberClosure B π t) :=
  ⟨mapsTo_blowdown_fiberClosure_pencilMap hp₀, injOn_blowdown_fiberClosure_pencilMap,
    surjOn_blowdown_fiberClosure_pencilMap⟩

/-! ### The homeomorphism of fibre closures -/

variable [CompactSpace M] [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M]
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]

variable (c π g t) in
/-- **The fibre closures are homeomorphic.** Let `M` be compact and Hausdorff, `p₀ ∈ B`, and `π`
smooth and equal to `x ↦ g • [c x]` on the source of `c` off `p₀`. Then the blowdown is a
homeomorphism from the fibre closure over `t` of the pencil map of the blowup onto the fibre
closure of `π` over `t`. -/
def fiberClosureHomeomorph (hp₀ : p₀ ∈ B)
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx) :
    fiberClosure (blowdownPreimage c B)
        (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t ≃ₜ
      fiberClosure B π t :=
  haveI : CompactSpace (fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t) :=
    isCompact_iff_compactSpace.1
      (isClosed_fiberClosure (contMDiff_pencilMap_restrict hπs hπ).continuous t).isCompact
  Continuous.homeoOfEquivCompactToT2 (f := (bijOn_blowdown_fiberClosure_pencilMap hp₀).equiv _)
    ((blowdown c).continuous.restrict (mapsTo_blowdown_fiberClosure_pencilMap hp₀))

/-- The homeomorphism `fiberClosureHomeomorph` of fibre closures is the blowdown. -/
@[simp]
theorem coe_fiberClosureHomeomorph_apply (hp₀ : p₀ ∈ B)
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    (x : fiberClosure (blowdownPreimage c B)
      (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y) t) :
    (fiberClosureHomeomorph c π g t hp₀ hπs hπ x : M) = blowdown c x :=
  (rfl)

/-- The inverse of `fiberClosureHomeomorph` is a section of the blowdown. -/
@[simp]
theorem blowdown_fiberClosureHomeomorph_symm_apply (hp₀ : p₀ ∈ B)
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    (y : fiberClosure B π t) :
    blowdown c ((fiberClosureHomeomorph c π g t hp₀ hπs hπ).symm y) = y := by
  rw [← coe_fiberClosureHomeomorph_apply hp₀ hπs hπ, Homeomorph.apply_symm_apply]

/-- The inverse of `fiberClosureHomeomorph` sends the centre `p₀` to the point of the exceptional
divisor over the line `g⁻¹ • t`. -/
theorem fiberClosureHomeomorph_symm_center (hp₀ : p₀ ∈ B)
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx) :
    (fiberClosureHomeomorph c π g t hp₀ hπs hπ).symm
        ⟨p₀, mem_fiberClosure_iff.2 (.inl hp₀)⟩ =
      ⟨ofDirection c (g⁻¹ • t), ofDirection_mem_fiberClosure_pencilMap⟩ := by
  rw [Homeomorph.symm_apply_eq]
  ext
  rw [coe_fiberClosureHomeomorph_apply, blowdown_ofDirection]

end Blowup

end SymplecticGeometry

end
