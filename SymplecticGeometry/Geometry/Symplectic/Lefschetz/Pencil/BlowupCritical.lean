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
* `SymplecticGeometry.Blowup.notMem_exceptionalDivisor_of_mem_criticalSet_pencilMap`: the
  critical points of the pencil map of the blowup are off the exceptional divisor, since the map
  is regular on the part of the blowup that comes from the model
  (`SymplecticGeometry.Blowup.isRegularPoint_pencilMap`).
* `SymplecticGeometry.Blowup.bijOn_blowdown_criticalSet_pencilMap`: when the centre is in `B`, the
  blowdown is a bijection from the critical points of the pencil map of the blowup, off
  `blowdownPreimage c B`, onto those of `π`.
* `SymplecticGeometry.Blowup.injOn_pencilMap_criticalSet`: so the pencil map of the blowup is
  injective on its critical points when `π` is injective on its own.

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

/-- If `π` is `x ↦ g • [c x]` on the source of `c` off the centre, the critical points of the
pencil map of the blowup are off the exceptional divisor. -/
theorem notMem_exceptionalDivisor_of_mem_criticalSet_pencilMap
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0,
      π x = g • Projectivization.mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∈ criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g)) :
    x ∉ exceptionalDivisor c := fun hxD ↦ by
  obtain ⟨y, -, rfl⟩ := (mem_exceptionalDivisor_iff c).1 hxD
  exact mem_criticalSet_iff.1 hx (isRegularPoint_pencilMap hπ (mem_range_self y))

/-- **The blowdown on critical points.** If `π` is `x ↦ g • [c x]` on the source of `c` off the
centre `p₀`, and `p₀ ∈ B`, then the blowdown maps the critical points of the pencil map of the
blowup, on the complement of `blowdownPreimage c B`, bijectively onto the critical points of
`π`, both seen as sets of points of the ambient manifolds. -/
theorem bijOn_blowdown_criticalSet_pencilMap [T2Space M]
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0,
      π x = g • Projectivization.mk ℂ (c x) hx)
    (hp₀ : p₀ ∈ B) :
    BijOn (blowdown c)
      (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y))
      (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π) := by
  rw [image_val_criticalSet_comp_val]
  have hD {x} := notMem_exceptionalDivisor_of_mem_criticalSet_pencilMap (g := g) (x := x) hπ
  refine ⟨fun x ⟨hx, hxB⟩ ↦ ?_, (injOn_blowdown c).mono fun x hx ↦ hD hx.1, ?_⟩
  · have hB := (blowdown_mem_complOpens_iff (hD hx)).2 (Finset.mem_complOpens.1 hxB)
    exact ⟨_, (mem_criticalSet_pencilMap_iff (hD hx) hB).1 hx, rfl⟩
  -- A critical point `z` of `π` is not the centre, as `p₀ ∈ B`, so `ofPunctured c z` lies over
  -- it, off the exceptional divisor and off `blowdownPreimage c B`.
  rintro _ ⟨⟨z, hzB⟩, hz, rfl⟩
  have hz₀ : z ≠ p₀ := by
    rintro rfl
    exact Finset.mem_complOpens.1 hzB hp₀
  have hzD : ofPunctured c z ∉ exceptionalDivisor c := by
    rwa [ofPunctured_mem_exceptionalDivisor_iff]
  have hB : blowdown c (ofPunctured c z) ∈ B.complOpens := by rwa [blowdown_ofPunctured]
  have hzz : (⟨blowdown c (ofPunctured c z), hB⟩ : B.complOpens) = ⟨z, hzB⟩ :=
    Subtype.ext (blowdown_ofPunctured c z)
  refine ⟨ofPunctured c z, ⟨(mem_criticalSet_pencilMap_iff hzD hB).2 (hzz ▸ hz), ?_⟩,
    blowdown_ofPunctured c z⟩
  exact Finset.mem_complOpens.2 fun h ↦
    Finset.mem_complOpens.1 hzB (ofPunctured_mem_blowdownPreimage_iff.1 h).1

/-- **The pencil map of the blowup is injective on its critical points.** If `π` is
`x ↦ g • [c x]` on the source of `c` off the centre `p₀`, with `p₀ ∈ B`, and `π` is injective on
its critical points, then the pencil map of the blowup is injective on its critical points off
`blowdownPreimage c B`. -/
theorem injOn_pencilMap_criticalSet [T2Space M]
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0,
      π x = g • Projectivization.mk ℂ (c x) hx)
    (hp₀ : p₀ ∈ B) (hinj : InjOn π (criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π)) :
    InjOn (pencilMap c π g)
      (Subtype.val '' criticalSet 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        (fun y : (blowdownPreimage c B).complOpens ↦ pencilMap c π g y)) := by
  have h := bijOn_blowdown_criticalSet_pencilMap hπ hp₀
  rw [image_val_criticalSet_comp_val] at h ⊢
  intro x hx y hy hxy
  obtain ⟨⟨x', hxB⟩, hx', hxx⟩ := h.mapsTo hx
  obtain ⟨⟨y', hyB⟩, hy', hyy⟩ := h.mapsTo hy
  subst hxx hyy
  have hD {x} := notMem_exceptionalDivisor_of_mem_criticalSet_pencilMap (g := g) (x := x) hπ
  refine h.injOn hx hy (congrArg Subtype.val (hinj hx' hy' ?_))
  rwa [← pencilMap_of_notMem (π := π) (g := g) (hD hx.1),
    ← pencilMap_of_notMem (π := π) (g := g) (hD hy.1)]

end Blowup

end SymplecticGeometry

end
