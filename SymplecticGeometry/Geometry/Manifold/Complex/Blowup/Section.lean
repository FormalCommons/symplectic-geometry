/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Basic

/-!
# A section of the blowdown

For a chart `c` of `M` centred at `p₀`, the blowdown `Blowup.blowdown c : Blowup c → M` is onto,
and has a section `SymplecticGeometry.Blowup.ofPunctured c : M → Blowup c`: a point `x ≠ p₀` goes
to the point `inl x` of the blowup over it, and `p₀` to a point of the exceptional divisor. Off
the centre the section is smooth, since `inl` is a local diffeomorphism there. Composing with it
lifts maps into `M` that avoid `p₀` to maps into the blowup.

## Main definitions

* `SymplecticGeometry.Blowup.ofPunctured c`: the section of the blowdown.

## Main results

* `SymplecticGeometry.Blowup.blowdown_ofPunctured`: it is a section of the blowdown, so it is
  injective (`SymplecticGeometry.Blowup.injective_ofPunctured`), and the blowdown is onto
  (`SymplecticGeometry.Blowup.surjective_blowdown`).
* `SymplecticGeometry.Blowup.ofPunctured_of_ne`,
  `SymplecticGeometry.Blowup.ofPunctured_mem_exceptionalDivisor_iff`,
  `SymplecticGeometry.Blowup.ofPunctured_blowdown`: off the centre it is `inl`, it meets the
  divisor only at the centre, and it inverts the blowdown off the divisor.
* `SymplecticGeometry.Blowup.disjoint_ofPunctured_comp_image_iff`: lifts of two maps have disjoint
  images exactly when the maps have.
* `SymplecticGeometry.Blowup.contMDiffAt_ofPunctured`: the section is smooth off the centre.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1.
-/

public section

noncomputable section

open Set Function

namespace SymplecticGeometry

namespace Blowup

open GluedAlong (inl)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M] {p₀ : M}
  (c : BlowupChart (n := n) M p₀)

open Classical in
/-- The section of the blowdown: a point `x ≠ p₀` goes to the point `inl x` of the blowup over
it, and the centre `p₀` to an arbitrary point of the exceptional divisor. -/
def ofPunctured (x : M) : Blowup c :=
  if h : x = p₀ then ofDirection c (Classical.arbitrary _)
  else inl (gluingHomeomorph c) ⟨x, (mem_puncturedOpens c).2 h⟩

variable {c}

/-- Away from the centre, `ofPunctured c x` is the point `inl x` of the blowup over `x`. -/
theorem ofPunctured_of_ne {x : M} (hx : x ≠ p₀) :
    ofPunctured c x = inl (gluingHomeomorph c) ⟨x, (mem_puncturedOpens c).2 hx⟩ :=
  dite_eq_right hx

variable (c) in
/-- `ofPunctured c` is a section of the blowdown. -/
@[simp]
theorem blowdown_ofPunctured (x : M) : blowdown c (ofPunctured c x) = x := by
  by_cases hx : x = p₀
  · rw [ofPunctured, dite_eq_left hx, blowdown_ofDirection, hx]
  · rw [ofPunctured_of_ne hx, blowdown_inl]

variable (c) in
/-- The blowdown `Blowup c → M` is onto. -/
theorem surjective_blowdown : Surjective (blowdown c) :=
  LeftInverse.surjective (blowdown_ofPunctured c)

variable (c) in
/-- The section `ofPunctured c` is injective. -/
theorem injective_ofPunctured : Injective (ofPunctured c) :=
  LeftInverse.injective (blowdown_ofPunctured c)

/-- `ofPunctured c x` is on the exceptional divisor exactly when `x` is the centre. -/
@[simp]
theorem ofPunctured_mem_exceptionalDivisor_iff {x : M} :
    ofPunctured c x ∈ exceptionalDivisor c ↔ x = p₀ := by
  rw [← blowdown_eq_center_iff, blowdown_ofPunctured]

/-- A point off the exceptional divisor is the image under `ofPunctured c` of its blowdown. -/
theorem ofPunctured_blowdown {z : Blowup c} (hz : z ∉ exceptionalDivisor c) :
    ofPunctured c (blowdown c z) = z := by
  rw [← blowdown_eq_center_iff] at hz
  rw [ofPunctured_of_ne hz, inl_blowdown c hz]

/-- The lifts along `ofPunctured c` of two maps have disjoint images of `s` and `t` exactly when
the maps have. -/
theorem disjoint_ofPunctured_comp_image_iff {α β : Type*} {f : α → M} {f' : β → M} {s : Set α}
    {t : Set β} :
    Disjoint ((ofPunctured c ∘ f) '' s) ((ofPunctured c ∘ f') '' t) ↔
      Disjoint (f '' s) (f' '' t) := by
  rw [image_comp, image_comp, disjoint_image_iff (injective_ofPunctured c)]

open scoped Manifold ContDiff TauCeti.ComplexManifold in
/-- The section `ofPunctured c` is smooth at every point other than the centre. -/
theorem contMDiffAt_ofPunctured [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
    [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M)]
    {x : M} (hx : x ≠ p₀) :
    ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (ofPunctured c) x := by
  have h : (fun y : puncturedOpens c ↦ ofPunctured c (y : M)) = inl (gluingHomeomorph c) :=
    funext fun y ↦ ofPunctured_of_ne ((mem_puncturedOpens c).1 y.property)
  rw [← contMDiffAt_subtype_iff (U := puncturedOpens c) (x := ⟨x, (mem_puncturedOpens c).2 hx⟩),
    h]
  exact (isLocalDiffeomorph_inl_real c).contMDiff.contMDiffAt

end Blowup

end SymplecticGeometry

end
