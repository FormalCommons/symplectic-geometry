/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OverlapOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationTrivialization
import SymplecticGeometry.Topology.ImplicitAtlas.ChartOrientationLocallyConstant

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
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section`;
* `TauCeti.ImplicitAtlasWithBoundary.OrientationData.virtualOrientationSheafIso`: the isomorphism
  of the constant sheaf `k` with the virtual orientation sheaf that orientation data give, over
  any commutative ring `k`. It is `virtualOrientationSheafIsoOfChartSection` for the global
  sections of the chart orientation sheaves that the data define;
  `OrientationData.virtualOrientationSheafπ_hom_app_virtualOrientationSheafIso_hom_hom_app`
  describes it on those sections.

The global sections of the chart orientation sheaves that orientation data define are compatible
under `chartOrientationSheafIso`
(`OrientationData.chartOrientationSheafIso_chartOrientationSheafSection`) and freely generate
every stalk (`OrientationData.bijective_smul_germ_chartOrientationSheafSection`), the two
hypotheses of `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafIsoOfChartSection`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2, Proposition 9.2.6 (iii), and §9.3.
-/

public section

open CategoryTheory SymplecticGeometry TopologicalSpace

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
    (k ∙ TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k S))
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

/-- The global sections of the chart orientation sheaves that orientation data define are
compatible under `chartOrientationSheafIso`, in the form that
`virtualOrientationSheafIsoOfChartSection` asks for: this is the field
`chartOrientationSheafIso_orientation`, without the identification of the sections of the
pushforward along `footprintInterIso` and without the restriction to the preimage of the whole
overlap. -/
theorem OrientationData.chartOrientationSheafIso_chartOrientationSheafSection
    (o : OrientationData 𝒜 k) {S S' : Finset A} (h : S ⊆ S') :
    (𝒜.chartOrientationSheafIso k h).hom.hom.app (Opposite.op ⊤)
        (eqToHom ((𝒜.footprintInter S S').sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S) ⊤).symm
          ((𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S (o.orientation S)))) =
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso S S').hom
          ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).symm
        (eqToHom ((𝒜.footprintInter S' S).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k S') _).symm
          ((𝒜.chartOrientationSheaf k S').obj.map (homOfLE le_top).op
            (𝒜.chartOrientationSheafSection k S' (o.orientation S')))) := by
  have h' := congrArg (TopCat.Sheaf.pushforwardObjObjIso (𝒜.footprintInterIso S S').hom
    ((𝒜.footprintInter S' S).sheafRestrict.obj (𝒜.chartOrientationSheaf k S')) ⊤).inv
    (o.chartOrientationSheafIso_orientation h)
  rw [Iso.hom_inv_id_apply] at h'
  -- the restriction to the preimage of the whole overlap is along an equality of opens
  rw [h', TopCat.Sheaf.pushforwardObjObjIso_inv_eq_eqToHom,
    show (homOfLE le_top : (Opens.map (𝒜.footprintInterIso S S').hom).obj ⊤ ⟶ ⊤) =
      eqToHom (Opens.map_top _) from Subsingleton.elim _ _, eqToHom_op, eqToHom_map]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, eqToHom_trans]
  -- `rfl` and not a lemma: both sides restrict along `⊤ ≤ ⊤` in the chart at `S'` and then
  -- compose with one `eqToHom`; they differ only in how the open of the restriction is written
  rfl

/-- The global section of `chartOrientationSheaf 𝒜 k S` that `o.orientation S` defines freely
generates the stalk at every point `y` of the regular footprint `V_S`: `c ↦ c • germ` is a
bijection from `k` onto that stalk. This is `bijective_smul_germ_chartOrientationSheaf` for the
field `span_germ_orientation`. -/
theorem OrientationData.bijective_smul_germ_chartOrientationSheafSection
    (o : OrientationData 𝒜 k) (S : Finset A) (y : TopCat.of (𝒜.footprint S)) :
    Function.Bijective fun c : k ↦ c • (𝒜.chartOrientationSheaf k S).presheaf.germ ⊤ y trivial
      (𝒜.chartOrientationSheafSection k S (o.orientation S)) :=
  𝒜.bijective_smul_germ_chartOrientationSheaf k ⊤ _ (fun z _ ↦ by
    rw [← chartOrientationSheafObjEquiv_apply,
      chartOrientationSheafObjEquiv_chartOrientationSheafSection]
    exact o.span_germ_orientation S z) y trivial

/-- **The trivialization of the virtual orientation sheaf by orientation data.** Orientation data
`o` of an implicit atlas with boundary `𝒜` over a commutative ring `k` give an isomorphism of the
constant sheaf with value `k` on `X` with the virtual orientation sheaf
`virtualOrientationSheaf 𝒜 k`. It is `virtualOrientationSheafIsoOfChartSection` for the global
sections `chartOrientationSheafSection 𝒜 k S (o.orientation S)` of the chart orientation sheaves,
which are compatible and freely generate every stalk; on these sections it is described by
`OrientationData.virtualOrientationSheafπ_hom_app_virtualOrientationSheafIso_hom_hom_app`.
Neither the nontriviality of `k` nor the invertibility of the orders of the groups `Γ_α` is
assumed.

In [Pardon2016], §9.3, the canonical identification of Proposition 9.2.6 (iii) trivializes the
virtual orientation sheaf of the atlas of Theorem 9.2.10. This definition differs in that the
properties of that identification are the data `o`, over the one ring `k`, so the trivialization
depends on `o`, and in that it is stated for every implicit atlas with boundary.

Milestone: *Implicit atlas on the space of stable maps* (`3Q19D`, `ACZV4@1`), the trivialization
of the virtual orientation sheaf of the first statement. -/
noncomputable def OrientationData.virtualOrientationSheafIso (o : OrientationData 𝒜 k) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{w} k)).obj
        (ModuleCat.of k k) ≅ 𝒜.virtualOrientationSheaf k :=
  𝒜.virtualOrientationSheafIsoOfChartSection k
    (fun S ↦ 𝒜.chartOrientationSheafSection k S (o.orientation S))
    (fun _ _ h ↦ o.chartOrientationSheafIso_chartOrientationSheafSection h)
    o.bijective_smul_germ_chartOrientationSheafSection

theorem OrientationData.virtualOrientationSheafIso_def (o : OrientationData 𝒜 k) :
    o.virtualOrientationSheafIso =
      𝒜.virtualOrientationSheafIsoOfChartSection k
        (fun S ↦ 𝒜.chartOrientationSheafSection k S (o.orientation S))
        (fun _ _ h ↦ o.chartOrientationSheafIso_chartOrientationSheafSection h)
        o.bijective_smul_germ_chartOrientationSheafSection :=
  (rfl)

/-- **The trivialization on the sections of the orientation data.** Over an open `W` of `X` inside
the regular footprint `V_S`, the projection `virtualOrientationSheafπ 𝒜 k S` sends the image of
the class of `c : k` under `o.virtualOrientationSheafIso` to `c` times the global section of
`chartOrientationSheaf 𝒜 k S` that `o.orientation S` defines, restricted to the preimage of
`W`. -/
theorem OrientationData.virtualOrientationSheafπ_hom_app_virtualOrientationSheafIso_hom_hom_app
    (o : OrientationData 𝒜 k) (S : Finset A) (W : Opens (TopCat.of X))
    (hW : (W : Set X) ⊆ 𝒜.footprint S) (c : k) :
    (𝒜.virtualOrientationSheafπ k S).hom.app (Opposite.op W)
        (o.virtualOrientationSheafIso.hom.hom.app (Opposite.op W)
          ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
            ((Functor.const _).obj (ModuleCat.of k k))).app (Opposite.op W) c)) =
      c • (𝒜.chartOrientationSheaf k S).obj.map (homOfLE le_top).op
        (𝒜.chartOrientationSheafSection k S (o.orientation S)) := by
  rw [OrientationData.virtualOrientationSheafIso_def]
  exact 𝒜.virtualOrientationSheafπ_hom_app_virtualOrientationSheafIsoOfChartSection_hom_hom_app
    k _ _ _ S W hW c

end TauCeti.ImplicitAtlasWithBoundary

end
