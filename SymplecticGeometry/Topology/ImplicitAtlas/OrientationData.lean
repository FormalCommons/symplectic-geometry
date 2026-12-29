/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation

/-!
# Orientation data of an implicit atlas

Let `𝒜` be an implicit atlas with boundary and `k` a commutative ring. This file defines

* `TauCeti.ImplicitAtlasWithBoundary.OrientationData 𝒜 k`: for every finite set `S` of indices, a
  `Γ_S`-invariant section of `o_(X_S^reg) ⊗ o_(E_S)^∨` over the whole regular zero set `Z_S`
  whose germs generate every stalk, such that the global sections of the chart orientation
  sheaves that they define agree over the overlaps of the regular footprints, through
  `chartOrientationSheafIso`. This is the orientation part of [Pardon2016], Proposition 9.2.6, in
  the form in which it is used, stated for any implicit atlas with boundary;
* `TauCeti.ImplicitAtlasWithBoundary.OrientationData.isLocallyOrientable`: an atlas with
  orientation data over a nontrivial ring in which the orders of the groups `Γ_α` are units is
  locally orientable, by
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2, Proposition 9.2.6 (iii).
-/

public section

open CategoryTheory SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}

/-- **The orientation data** of an implicit atlas with boundary `𝒜`, over a commutative ring `k`:
for every finite set `S` of indices, a `Γ_S`-invariant section `orientation S`, over the whole
regular zero set `Z_S`, of the sheaf `o_(X_S^reg) ⊗ o_(E_S)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k S`, such that

* its germ spans the stalk at every point of `Z_S` (`span_germ_orientation`), so that it
  identifies the orientation sheaf of the regular locus with the orientation line of the
  obstruction space `E_S` along `Z_S`;
* for `S ⊆ S'`, the comparison `chartOrientationSheafIso 𝒜 k h` of the chart orientation sheaves
  over `V_S ∩ V_S'` maps the restriction of the global section `chartOrientationSheafSection`
  of `chartOrientationSheaf 𝒜 k S` that `orientation S` defines to the restriction of that of
  `orientation S'` (`chartOrientationSheafIso_orientation`).

Nothing of stable maps enters the definition, so it is stated for every implicit atlas with
boundary; it is used for the atlases on the moduli space of stable maps
(`SymplecticGeometry.StableMap.atlas`).

This is the part of [Pardon2016], Proposition 9.2.6, on orientations, the third statement of the
proposition, taken as data: of the canonical isomorphism there it keeps only that it is an
isomorphism on each regular zero set, invariant under the groups and compatible along the
footprint maps, and nothing of how it comes from the linearized operators. The coefficients `k`
lie in the universe of the atlas, as `chartOrientationSheaf` asks; for the atlases on the moduli
space of stable maps, that is `Type 1`. -/
@[ext]
structure OrientationData (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w)
    [CommRing k] : Type w where
  /-- The invariant section of `o_(X_S^reg) ⊗ o_(E_S)^∨` over the regular zero set `Z_S`. -/
  orientation (S : Finset A) :
    (𝒜.regZeroSetOrientationEquivariantStructure k S).invariantSubmodule
      (TopCat.ofHom (𝒜.regZeroSetFootprint S)) (𝒜.regZeroSetFootprint_restrictAction S) ⊤
  /-- The germ of `orientation S` spans the stalk at every point of `Z_S`. -/
  span_germ_orientation (S : Finset A) (z : TopCat.of (𝒜.regZeroSet S)) :
    (k ∙ TopCat.Presheaf.germ (TopCat.Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : S) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k S)))
        ((TopologicalSpace.Opens.map (TopCat.ofHom (𝒜.regZeroSetFootprint S))).obj ⊤) z trivial
        (orientation S).val) = ⊤
  /-- The global sections of the chart orientation sheaves that the `orientation S` define agree
  over the overlaps of the regular footprints, through `chartOrientationSheafIso`. -/
  chartOrientationSheafIso_orientation {S S' : Finset A} (h : S ⊆ S') :
    (TopCat.Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso S S').hom
        ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).hom
        ((𝒜.chartOrientationSheafIso k h).hom.hom.app (Opposite.op ⊤)
          (eqToHom ((𝒜.footprintInter S S').sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S) ⊤).symm
            ((𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
              (𝒜.chartOrientationSheafSection k S (orientation S))))) =
      ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')).obj.map
        (homOfLE le_top).op
        (eqToHom ((𝒜.footprintInter S' S).sheafRestrict_obj_obj_obj'
          (𝒜.chartOrientationSheaf k S') ⊤).symm
          ((𝒜.chartOrientationSheaf k S').obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S' (orientation S'))))

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {k : Type w} [CommRing k]

/-- **Orientation data make the atlas locally orientable.** Let `k` be a nontrivial commutative
ring in which the orders of the groups `Γ_α` are units. An implicit atlas with boundary that has
orientation data over `k` is locally orientable: the
sections `orientation S` are invariant and generate every stalk, which is what
`TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section` asks for. -/
theorem OrientationData.isLocallyOrientable (o : OrientationData 𝒜 k) [Nontrivial k]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) : 𝒜.IsLocallyOrientable :=
  𝒜.isLocallyOrientable_of_invariant_section k hΓ o.orientation o.span_germ_orientation

end TauCeti.ImplicitAtlasWithBoundary

end
