/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid

/-!
# Automorphisms supported on one component in the isotropy group of a map

For a map `u` out of the normalization of a marked nodal curve and a diffeomorphism `φ` of the
component `i` fixing its special points, the automorphism `NodalGluing.AuxiliaryAut.ofComponent i φ`
of Tau Ceti, which is `φ` on `i` and the identity elsewhere, lies in Tau Ceti's isotropy group
`NodalGluing.AuxiliaryAut.isotropy` of `u` exactly when `φ` preserves the restriction of `u` to
the component `i`. Tau Ceti proves the case of a map constant on `i`
(`TauCeti.NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy`); the proof here follows that one.

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy_iff`: `ofComponent i φ` lies in the
  isotropy group of `u` exactly when `u ⟨i, φ x⟩ = u ⟨i, x⟩` for every point `x` of `X i`.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for automorphisms of marked nodal curves.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing.AuxiliaryAut

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {d : FlagPairData ι Flag X} {N R : Type*} {m : Marking d (N ⊕ R)} {Y : Type*}
  {u : (Σ i, X i) → Y}

/-- **Automorphisms supported on one component in the isotropy group.** A diffeomorphism `φ` of
the component `i` fixing its special points, extended by the identity on the other components,
intertwines `u` exactly when `φ` intertwines the restriction of `u` to the component `i`. -/
theorem ofComponent_mem_isotropy_iff {i : ι}
    (φ : Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i)) :
    (ofComponent i φ : AuxiliaryAut I n m) ∈ isotropy I n m u ↔
      ∀ x : X i, u ⟨i, (φ : X i ≃ₘ^n⟮I, I⟯ X i) x⟩ = u ⟨i, x⟩ := by
  rw [mem_isotropy_iff_forall]
  refine ⟨fun h x ↦ by simpa only [ofComponent_apply_mk_self] using h ⟨i, x⟩, ?_⟩
  rintro h ⟨j, x⟩
  by_cases hj : j = i
  · subst hj
    rw [ofComponent_apply_mk_self]
    exact h x
  · rw [ofComponent_apply_mk_of_ne hj]

end TauCeti.NodalGluing.AuxiliaryAut

end
