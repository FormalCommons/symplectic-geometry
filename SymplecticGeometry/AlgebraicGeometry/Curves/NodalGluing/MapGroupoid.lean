/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Analysis.Complex.RiemannSurface.Genus

/-!
# Isotropy groups of maps out of marked nodal curves

For a map `u` out of the normalization of a marked nodal curve and a diffeomorphism `φ` of the
component `i` fixing its special points, the automorphism `NodalGluing.AuxiliaryAut.ofComponent i φ`
of Tau Ceti, which is `φ` on `i` and the identity elsewhere, lies in Tau Ceti's isotropy group
`NodalGluing.AuxiliaryAut.isotropy` of `u` exactly when `φ` preserves the restriction of `u` to
the component `i`. Tau Ceti proves the case of a map constant on `i`
(`TauCeti.NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy`); the proof here follows that one.
Since `ofComponent i` is injective, infinitely many such `φ` make the isotropy group of `u`
infinite (`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_setOf_ofComponent_mem`),
which generalizes Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_fixingSubgroup` from maps
constant on `i` to any map.

Let `u` be a map out of the normalization of a marked nodal curve whose components are compact
connected Hausdorff Riemann surfaces, with finitely many flag pairs and labels. If only finitely
many automorphisms of the marked curve intertwine `u`, then every component `X i` on which `u` is
constant satisfies the stability condition `2 gᵢ - 2 + nᵢ > 0` of Deligne–Mumford and Knudsen,
where `gᵢ` is the genus `TauCeti.surfaceGenus (X i)` and `nᵢ` the number of special points of the
component
(`TauCeti.NodalGluing.AuxiliaryAut.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_isotropy`).

The biholomorphisms of `X i` fixing its special points then form a finite group
(`TauCeti.NodalGluing.AuxiliaryAut.finite_fixingSubgroup_of_finite_isotropy`), so this is the
same inequality for one Riemann surface and a finite set of points on it
(`Diffeomorph.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_fixingSubgroup`).

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy_iff`: `ofComponent i φ` lies in the
  isotropy group of `u` exactly when `u ⟨i, φ x⟩ = u ⟨i, x⟩` for every point `x` of `X i`.
* `TauCeti.NodalGluing.AuxiliaryAut.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_isotropy`:
  a component on which a map with finite isotropy is constant satisfies `2 gᵢ - 2 + nᵢ > 0`.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for automorphisms of marked nodal curves and their
  stability.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing.AuxiliaryAut

section OfComponent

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

/-- **Infinitely many automorphisms supported on one component.** If infinitely many
diffeomorphisms `φ` of the component `i` fixing its special points, extended by the identity on
the other components, intertwine `u`, the isotropy group of `u` is infinite. Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_fixingSubgroup` is the case of a
map constant on `i`, which every such `φ` intertwines. -/
theorem infinite_isotropy_of_infinite_setOf_ofComponent_mem {i : ι}
    (h : {φ : Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i) |
      (ofComponent i φ : AuxiliaryAut I n m) ∈ isotropy I n m u}.Infinite) :
    Infinite (isotropy I n m u) :=
  Set.infinite_coe_iff.2 fun hfin ↦
    h (hfin.preimage (Subtype.val_injective.comp (ofComponent_injective i)).injOn)

end OfComponent

section Stability

variable {ι Flag : Type*} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ConnectedSpace (X i)] {d : FlagPairData ι Flag X} {N R : Type*} [Finite Flag] [Finite N]
  [Finite R] {m : Marking d (N ⊕ R)} {Y : Type*} {u : (Σ i, X i) → Y}

/-- **Constant components of a map with finite isotropy are stable.** For a map `u` out of the
normalization of a marked nodal curve with compact connected Hausdorff Riemann surfaces as
components and finitely many flag pairs and labels, if only finitely many automorphisms of the
marked curve intertwine `u`, every component `X i` on which `u` is constant satisfies
`2 gᵢ - 2 + nᵢ > 0`, for its genus `gᵢ = TauCeti.surfaceGenus (X i)` and its number `nᵢ` of
special points. -/
theorem two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_isotropy
    [Finite (isotropy 𝓘(ℂ) ∞ m u)] {i : ι} (hu : ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) :
    0 < 2 * (surfaceGenus (X i) : ℤ) - 2 + (m.specialPoints i).ncard := by
  have := finite_fixingSubgroup_of_finite_isotropy (I := 𝓘(ℂ)) (n := ∞) (m := m) hu
  exact Diffeomorph.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_fixingSubgroup
    (m.finite_specialPoints i)

end Stability

end TauCeti.NodalGluing.AuxiliaryAut

end
