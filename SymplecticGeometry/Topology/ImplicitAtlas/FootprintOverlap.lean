/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import TauCeti.Data.Finset.Pi
import SymplecticGeometry.Topology.Category.TopCat.CodRestrict
import SymplecticGeometry.Topology.Homeomorph.Subtype.Inter
import SymplecticGeometry.Topology.Maps.Closed

/-!
# The footprint map over the overlap of two regular footprints

Let `𝒜` be an implicit atlas with boundary, `I ⊆ J` finite sets of indices, `Z_I` and `Z_J` the
regular zero sets, `φ_I : Z_I → V_I` and `φ_J : Z_J → V_J` their footprint maps onto the regular
footprints, and `ψ_IJ : W_IJ → Z_I` the footprint map on the part `W_IJ` of `Z_J` over the
regular locus of `X_I` (`TauCeti.ImplicitAtlasWithBoundary.regZeroSetSliceFootprint`). This file
shows that over the overlap `V_I ∩ V_J ⊆ X`, the map `ψ_IJ` is the quotient of the preimage of
`V_I ∩ V_J` in `Z_J` by the elements of `Γ_J` whose components at the indices of `I` are
trivial, onto the preimage of `V_I ∩ V_J` in `Z_I`. These are the hypotheses of
`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`, through which the
sheaves of invariant sections on the two charts are compared over `V_I ∩ V_J`.

Since `φ_J` takes its values in `V_J`, the preimage of `V_I ∩ V_J` in `Z_J` is the set of the
points whose footprint lies in `V_I`, and it is exactly `W_IJ`
(`mem_regZeroSetSlice_iff_footprint_mem` and `coe_map_footprintInter_eq_regZeroSetSlice`), by
Tau Ceti's `TauCeti.ImplicitAtlas.Core.baseHomeomorph_footprintMap_mem_footprint_iff_of_subset`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.mem_regZeroSetSlice_iff_footprint_mem`: a point of `Z_J`
  lies in `W_IJ` if and only if its footprint lies in `V_I`.
* `coe_regZeroSetFootprint_regZeroSetSliceFootprint`: `φ_I ∘ ψ_IJ = φ_J` on `W_IJ`.
* `isOpenMap_regZeroSetSliceFootprint`: `ψ_IJ` is an open map, as the footprint map of the
  slice is a local homeomorphism (`isLocalHomeomorph_regLocusSliceFootprint`).
* `exists_regZeroSetSliceFootprint_eq`: every point of `Z_I` with footprint in `V_J` is a value
  of `ψ_IJ`.
* `exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq`: two points of `W_IJ` with the same
  image under `ψ_IJ` differ by an element of `Γ_J` whose restriction to `I` is trivial, by
  the atlas condition `TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`.
* `footprintInter I J`: `V_I ∩ V_J` as an open set `U_I` of `V_I`, and `footprintInterIso I J`,
  the homeomorphism `U_J ≅ U_I` that keeps each point of `X`, for `U_J = footprintInter J I`.
* `footprintInterIsoInf I J`: the homeomorphism from `U_I` to the open
  `footprintOpens I ⊓ footprintOpens J` of `X` that keeps each point of `X`, from
  `Homeomorph.Set.preimageValInter`.
* `regZeroSetOverlapAct I J`: the action of `Γ_J` on `(Opens.map φ_J).obj U_J`, restricted from
  its action `TauCeti.ImplicitAtlas.Core.regZeroSetAct J` on `Z_J`, which maps that preimage into
  itself (`mapsTo_regZeroSetAct_map_footprintInter`, from `TopCat.mapsTo_map_obj_of_apply_eq`).
* `regZeroSetOverlapInclusion h`: the inclusion `j` of `(Opens.map φ_J).obj U_J` into `W_IJ`, as a
  morphism of `TopCat`. It is onto (`surjective_regZeroSetOverlapInclusion`), an open map
  (`isOpenMap_regZeroSetOverlapInclusion`) and `Γ_J`-equivariant
  (`regZeroSetOverlapInclusion_restrictAction`), and `j ≫ w` is the inclusion of
  `(Opens.map φ_J).obj U_J` into `Z_J`, for `w : W_IJ → Z_J` the inclusion
  (`regZeroSetOverlapInclusion_comp_ofHom_subtypeVal`).
* `regZeroSetOverlapHom h`: `ψ_IJ` as a morphism `(Opens.map φ_J).obj U_J ⟶ (Opens.map φ_I).obj U_I`
  of `TopCat`, the corestriction (`TopCat.codRestrict`) of `j ≫ ψ_IJ`, so that
  `j ≫ ψ_IJ = regZeroSetOverlapHom h ≫ (φ_I⁻¹ U_I → Z_I)`
  (`regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint`). It goes between the
  preimages that
  `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` produces,
  with the square `regZeroSetOverlapHom_comp_ofHomRestrictPreimage` over
  `footprintInterIso I J`, and the hypotheses of `invariantPushforwardPullbackCompIso` for the
  actions restricted along `TopCat.mapsTo_map_obj_of_apply_eq`:
  `regZeroSetOverlapHom_restrictAction`, `isOpenMap_regZeroSetOverlapHom`,
  `surjective_regZeroSetOverlapHom` and `exists_restrictAction_eq_of_regZeroSetOverlapHom_eq`.
  Followed by the restriction of `φ_I` onto `U_I`, it is `Γ_J`-invariant
  (`regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction`).
  The surjectivity of the restriction `Finset.restrict₂MonoidHom Γ h : Γ_J →* Γ_I` is
  `Finset.surjective_restrict₂MonoidHom`, in `SymplecticGeometry.Algebra.Group.Pi.Finset`.
* `ofHom_regZeroSetSliceFootprint_apply_mem`: for an open `V` of `U_I`, `ψ_IJ` sends a point of
  `W_IJ` whose footprint lies in `V` to a point of `Z_I` whose footprint lies in `V`.
* `ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase`: the two maps `W_IJ → X`,
  through `Z_J` and through `ψ_IJ` and `Z_I`, are equal as morphisms of `TopCat`.
* `regZeroSetOverlapFootprint h`: the footprint map from `(Opens.map φ_J).obj U_J` to the open
  `V_I ⊓ V_J` of `X`, the composite of `regZeroSetOverlapHom h`, the restriction of `φ_I` onto `U_I`
  and `footprintInterIsoInf I J`
  (`regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterIsoInf_hom`).
  It sends a point to its footprint (`coe_regZeroSetOverlapFootprint_apply`) and is
  `Γ_J`-invariant (`regZeroSetOverlapFootprint_restrictAction`). It is open
  (`isOpenMap_regZeroSetOverlapFootprint`) and onto (`surjective_regZeroSetOverlapFootprint`),
  and its fibres are `Γ_J`-orbits (`exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq`),
  so it is a closed map (`isClosedMap_regZeroSetOverlapFootprint`) and, its fibres being finite,
  a proper map (`isProperMap_regZeroSetOverlapFootprint`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1
  and the proof of Proposition 4.3.3.
-/

public section

open CategoryTheory TopCat

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- For `I ⊆ J`, a point `x` of `Z_J` lies in the part `W_IJ` of `Z_J` over the regular locus of
`X_I` exactly when its footprint lies in `V_I`. -/
theorem mem_regZeroSetSlice_iff_footprint_mem {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSet J) :
    x ∈ 𝒜.regZeroSetSlice h ↔ (𝒜.regZeroSetFootprint J x : X) ∈ 𝒜.footprint I := by
  rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    𝒜.baseHomeomorph_footprintMap_mem_footprint_iff_of_subset h,
    mem_regZeroSetSlice_iff_footprintMap_mem]

/-- For `I ⊆ J`, the footprint map `ψ_IJ : W_IJ → Z_I` commutes with the footprint maps to `X`:
`φ_I ∘ ψ_IJ = φ_J`. -/
theorem coe_regZeroSetFootprint_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetSlice h) :
    (𝒜.regZeroSetFootprint I (𝒜.regZeroSetSliceFootprint h x) : X) =
      𝒜.regZeroSetFootprint J x := by
  rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
    ImplicitAtlas.Core.coe_regZeroSetFootprint_apply]
  refine congrArg _ (Eq.trans (congrArg _ (Subtype.ext ?_)) (𝒜.footprintMap_footprintMap_mk
    (Finset.empty_subset I) h ⟨x.val.val,
      (𝒜.mem_regLocusSlice.1 (𝒜.mem_regZeroSetSlice.1 x.property)).fst⟩
    (𝒜.mem_regZeroSet.1 x.val.property)))
  simp

/-- For `I ⊆ J`, the footprint map `ψ_IJ : W_IJ → Z_I` is an open map. The part `W_IJ` of `Z_J`
is the preimage of `Z_I` under the footprint map of the slice of `X_J^reg` over `X_I^reg`, which
is a local homeomorphism (`isLocalHomeomorph_regLocusSliceFootprint`), so the image of an open
set of `W_IJ` is the trace on `Z_I` of an open set of `X_I^reg`. -/
theorem isOpenMap_regZeroSetSliceFootprint {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetSliceFootprint h) := by
  intro U hU
  have hind : Topology.IsInducing (𝒜.regZeroSetSliceInclusion h) :=
    have hcomp : Subtype.val ∘ 𝒜.regZeroSetSliceInclusion h = Subtype.val ∘ Subtype.val :=
      funext (𝒜.coe_regZeroSetSliceInclusion_apply h)
    .of_comp (𝒜.regZeroSetSliceInclusion h).continuous continuous_subtypeVal
      (hcomp ▸ Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  obtain ⟨O, hO, rfl⟩ := hind.isOpen_iff.1 hU
  convert ((𝒜.isLocalHomeomorph_regLocusSliceFootprint h).isOpenMap O hO).preimage
    continuous_subtypeVal using 1
  ext y
  refine ⟨?_, fun ⟨c, hc, hcy⟩ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (𝒜.coe_regZeroSetSliceFootprint_apply h x).symm⟩
  obtain ⟨hcIJ, -⟩ := 𝒜.mem_regLocusSlice.1 c.property
  have hcJ : (c.val : T J) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ J := by
    refine (𝒜.mem_kuranishiZeroSet_iff_footprintMap_mem h ⟨_, hcIJ⟩).2 ?_
    rw [← coe_regLocusSliceFootprint_apply, hcy]
    exact 𝒜.mem_regZeroSet.1 y.property
  set x : 𝒜.regZeroSetSlice h :=
    ⟨⟨c.val, 𝒜.mem_regZeroSet.2 hcJ⟩, 𝒜.mem_regZeroSetSlice.2 c.property⟩
  have hxc : 𝒜.regZeroSetSliceInclusion h x = c :=
    Subtype.ext (𝒜.coe_regZeroSetSliceInclusion_apply h x)
  refine ⟨x, by rw [Set.mem_preimage, hxc]; exact hc, Subtype.ext ?_⟩
  rw [coe_regZeroSetSliceFootprint_apply, hxc]
  exact hcy

/-- For `I ⊆ J`, every point of `Z_I` whose footprint lies in `V_J` is a value of the footprint
map `ψ_IJ : W_IJ → Z_I`. -/
theorem exists_regZeroSetSliceFootprint_eq {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regZeroSet I)
    (hy : (𝒜.regZeroSetFootprint I y : X) ∈ 𝒜.footprint J) :
    ∃ x, 𝒜.regZeroSetSliceFootprint h x = y := by
  obtain ⟨x, hreg, hx⟩ := 𝒜.mem_footprint.1 hy
  set x₀ : 𝒜.regZeroSet J := ⟨⟨x.val, hreg⟩, 𝒜.mem_regZeroSet.2 x.property⟩
  have hx₀ : (𝒜.regZeroSetFootprint J x₀ : X) = 𝒜.regZeroSetFootprint I y := by
    rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply]
    exact hx
  have hx₀W : x₀ ∈ 𝒜.regZeroSetSlice h := by
    rw [mem_regZeroSetSlice_iff_footprint_mem, hx₀]
    exact (𝒜.regZeroSetFootprint I y).property
  obtain ⟨g, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq (x :=
    𝒜.regZeroSetSliceFootprint h ⟨x₀, hx₀W⟩) (y := y)
    (Subtype.ext (by rw [coe_regZeroSetFootprint_regZeroSetSliceFootprint, hx₀]))
  obtain ⟨g', rfl⟩ := Finset.restrict₂_surjective (π := Γ) h g
  exact ⟨_, (𝒜.regZeroSetSliceFootprint_restrictAction h g' ⟨x₀, hx₀W⟩).trans hg⟩

/-- For `I ⊆ J`, two points of `W_IJ` with the same image under the footprint map
`ψ_IJ : W_IJ → Z_I` differ by an element of `Γ_J` whose restriction to `I` is trivial. -/
theorem exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq {I J : Finset A} (h : I ⊆ J)
    {x y : 𝒜.regZeroSetSlice h}
    (hxy : 𝒜.regZeroSetSliceFootprint h x = 𝒜.regZeroSetSliceFootprint h y) :
    ∃ g : (α : J) → Γ α, Finset.restrict₂ (π := Γ) h g = 1 ∧ 𝒜.regZeroSetAct J g x = y := by
  have hxy' := congrArg (fun z : 𝒜.regZeroSet I ↦ (z : T I)) hxy
  simp only [coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regZeroSetSliceInclusion_apply] at hxy'
  obtain ⟨g, hgI, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff h _ _).1 hxy'
  refine ⟨g, hgI, Subtype.ext (Subtype.ext ?_)⟩
  rw [restrictAction_apply_coe, ImplicitAtlas.Core.coe_regLocusAct_apply]
  exact hg

/-- The overlap `V_I ∩ V_J` of two regular footprints, as an open set of `V_I`: the points of
`V_I` that lie in `V_J`. -/
def footprintInter (I J : Finset A) : TopologicalSpace.Opens (TopCat.of (𝒜.footprint I)) :=
  ⟨{x | (x : X) ∈ 𝒜.footprint J}, (𝒜.isOpen_footprint J).preimage continuous_subtypeVal⟩

-- Not `@[simp]`: the type of `footprintInter I J` contains `(TopCat.of S).carrier`, which simp
-- reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
theorem mem_footprintInter {I J : Finset A} {x : TopCat.of (𝒜.footprint I)} :
    x ∈ 𝒜.footprintInter I J ↔ (x : X) ∈ 𝒜.footprint J :=
  Iff.rfl

/-- The homeomorphism from `V_J ∩ V_I`, open in `V_J`, to `V_I ∩ V_J`, open in `V_I`, that keeps
each point of `X`, as an isomorphism of `TopCat`. -/
def footprintInterIso (I J : Finset A) :
    TopCat.of (𝒜.footprintInter J I) ≅ TopCat.of (𝒜.footprintInter I J) :=
  isoOfHomeo (Homeomorph.Set.preimageValComm (𝒜.footprint J) (𝒜.footprint I))

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The homeomorphism `footprintInterIso I J` keeps each point of `X`. -/
theorem coe_footprintInterIso_hom_apply (I J : Finset A) (x : TopCat.of (𝒜.footprintInter J I)) :
    (((𝒜.footprintInterIso I J).hom x : 𝒜.footprint I) : X) = (x : 𝒜.footprint J) :=
  congrArg (Subtype.val ∘ Subtype.val) (Homeomorph.Set.preimageValComm_apply _ _ x)

/-- The inverse of `footprintInterIso I J` is `footprintInterIso J I`. -/
@[simp]
theorem footprintInterIso_inv (I J : Finset A) :
    (𝒜.footprintInterIso I J).inv = (𝒜.footprintInterIso J I).hom :=
  congrArg (fun e ↦ ofHom (Homeomorph.toContinuousMap e))
    (Homeomorph.Set.preimageValComm_symm (𝒜.footprint J) (𝒜.footprint I))

/-- The homeomorphism from `U_I = footprintInter I J`, open in `V_I`, to the open
`footprintOpens I ⊓ footprintOpens J` of `X`, that keeps each point of `X`, as an isomorphism of
`TopCat`. It is `Homeomorph.Set.preimageValInter`. -/
def footprintInterIsoInf (I J : Finset A) :
    TopCat.of (𝒜.footprintInter I J) ≅
      TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        TopologicalSpace.Opens (TopCat.of X))) :=
  isoOfHomeo (Homeomorph.Set.preimageValInter (𝒜.footprint I) (𝒜.footprint J))

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The homeomorphism `footprintInterIsoInf I J` keeps each point of `X`. -/
theorem coe_footprintInterIsoInf_hom_apply (I J : Finset A)
    (x : TopCat.of (𝒜.footprintInter I J)) :
    ((𝒜.footprintInterIsoInf I J).hom x : X) = (x.val : X) :=
  Homeomorph.Set.preimageValInter_apply_coe _ _ x

-- Not `@[simp]`, for the reason given at `coe_footprintInterIsoInf_hom_apply`.
/-- The inverse of `footprintInterIsoInf I J` keeps each point of `X`. -/
theorem coe_footprintInterIsoInf_inv_apply (I J : Finset A)
    (y : TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        TopologicalSpace.Opens (TopCat.of X)))) :
    (((𝒜.footprintInterIsoInf I J).inv y).val : X) = (y : X) :=
  congrArg Subtype.val (Homeomorph.Set.preimageValInter_symm_apply_coe _ _ y)

end TauCeti.ImplicitAtlasWithBoundary

/-! ### The footprint map over `V_I ∩ V_J` on the preimages of opens of the footprints

The sheaf of a chart, restricted to an open `U` of `V_I`, is a sheaf of invariant sections on the
preimage `(Opens.map φ_I).obj U` of `U` in `Z_I`, for the action restricted along
`TopCat.mapsTo_map_obj_of_apply_eq`
(`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`). This section
gives the footprint map `ψ_IJ` over `V_I ∩ V_J` and its properties for these preimages, with the
opens `U_I = footprintInter I J` of `V_I` and `U_J = footprintInter J I` of `V_J` defined
above. The common base is `U_I`: the side of `J` is moved there along
`footprintInterIso I J : U_J ≅ U_I`.

The footprint maps `φ_I` are morphisms of `TopCat` here, from `Z_I ⊆ X_I` to `V_I ⊆ X`, so the
declarations of this section take `X` in the universe `w` of the spaces `X_I`. -/

namespace TauCeti.ImplicitAtlasWithBoundary

open TopologicalSpace

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point of `Z_I` lies in the preimage of `V_I ∩ V_J` under the footprint map
`φ_I : Z_I → V_I` exactly when its footprint lies in `V_J`. -/
theorem mem_map_footprintInter {I J : Finset A} {x : TopCat.of (𝒜.regZeroSet I)} :
    x ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) ↔
      (𝒜.regZeroSetFootprint I x : X) ∈ 𝒜.footprint J := by
  rw [Opens.mem_map, mem_footprintInter, TopCat.hom_ofHom]

/-- For `I ⊆ J`, the preimage of `V_J ∩ V_I` under the footprint map `φ_J : Z_J → V_J` is the
part `W_IJ` of `Z_J` over the regular locus of `X_I`. -/
theorem coe_map_footprintInter_eq_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
      Set (𝒜.regZeroSet J)) = 𝒜.regZeroSetSlice h := by
  ext x
  rw [SetLike.mem_coe, mem_map_footprintInter, mem_regZeroSetSlice_iff_footprint_mem]

/-- The action of `Γ_J` on `Z_J` maps the preimage of `U_J = V_J ∩ V_I` under the footprint map
`φ_J : Z_J → V_J` into itself, since `φ_J` is `Γ_J`-invariant
(`regZeroSetFootprint_restrictAction`). -/
theorem mapsTo_regZeroSetAct_map_footprintInter (I J : Finset A) (g : (α : J) → Γ α) :
    Set.MapsTo (𝒜.regZeroSetAct J g)
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
        Set (TopCat.of (𝒜.regZeroSet J)))
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) :=
  mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
    (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I) g

/-- The action of `Γ_J` on the preimage `L` of `U_J = V_J ∩ V_I` under the footprint map
`φ_J : Z_J → V_J`: the action of `Γ_J` on `Z_J`, restricted to `L`, which it maps into itself
since `φ_J` is `Γ_J`-invariant (`regZeroSetFootprint_restrictAction`). It is reducible, so that
the lemmas about `TopCat.restrictAction` apply to it. -/
abbrev regZeroSetOverlapAct (I J : Finset A) :
    ((α : J) → Γ α) →*
      (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ≃ₜ
        TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :=
  restrictAction (Y := TopCat.of (𝒜.regZeroSet J)) (𝒜.regZeroSetAct J)
    ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))
    (𝒜.mapsTo_regZeroSetAct_map_footprintInter I J)

theorem regZeroSetOverlapAct_def (I J : Finset A) :
    𝒜.regZeroSetOverlapAct I J =
      restrictAction (Y := TopCat.of (𝒜.regZeroSet J)) (𝒜.regZeroSetAct J)
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))
        (𝒜.mapsTo_regZeroSetAct_map_footprintInter I J) :=
  (rfl)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- An element `g` of `Γ_J` acts on a point of `L` as it acts on `Z_J`, and so as it acts on the
regular locus `X_J^reg`. -/
theorem coe_regZeroSetOverlapAct_apply (I J : Finset A) (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    ((𝒜.regZeroSetOverlapAct I J g x : 𝒜.regZeroSet J) : 𝒜.regLocus J) =
      𝒜.regLocusAct J g (x : 𝒜.regZeroSet J) := by
  rw [restrictAction_apply_coe, restrictAction_apply_coe]

/-- The inclusion of `L` into `Z_J` intertwines the action `regZeroSetOverlapAct I J` of `Γ_J` on
`L` with its action on `Z_J`. -/
theorem ofHom_subtypeVal_regZeroSetOverlapAct (I J : Finset A) (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
          Set (𝒜.regZeroSet J))) (𝒜.regZeroSetOverlapAct I J g x) =
      𝒜.regZeroSetAct J g (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
            Set (𝒜.regZeroSet J))) x) :=
  ofHom_subtypeVal_restrictAction _ _ _ g x

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J = V_J ∩ V_I` in `Z_J` into the part
`W_IJ = regZeroSetSlice h` of `Z_J`, as a morphism of `TopCat`; the two sets have the same
points (`coe_map_footprintInter_eq_regZeroSetSlice`). -/
def regZeroSetOverlapInclusion {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of (𝒜.regZeroSetSlice h) :=
  ofHom (ContinuousMap.inclusion (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset)

theorem regZeroSetOverlapInclusion_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h =
      ofHom (ContinuousMap.inclusion (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset) :=
  (rfl)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The inclusion `regZeroSetOverlapInclusion h` keeps each point of `Z_J`. -/
theorem coe_regZeroSetOverlapInclusion_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapInclusion h x : 𝒜.regZeroSet J) = x :=
  (rfl)

/-- The inclusion `regZeroSetOverlapInclusion h` sends `⟨x, hx⟩` to `x`, as a point of `W_IJ`. -/
theorem regZeroSetOverlapInclusion_mk {I J : Finset A} (h : I ⊆ J) (x : 𝒜.regZeroSet J)
    (hx : x ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) :
    𝒜.regZeroSetOverlapInclusion h ⟨x, hx⟩ =
      ⟨x, (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset hx⟩ :=
  (rfl)

/-- The inclusion `regZeroSetOverlapInclusion h` is an open map. -/
theorem isOpenMap_regZeroSetOverlapInclusion {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetOverlapInclusion h) :=
  IsOpen.isOpenMap_inclusion (Opens.isOpen _) (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).subset

/-- The footprint map `ψ_IJ`, for `I ⊆ J`, from the preimage of `V_J ∩ V_I ⊆ V_J` in `Z_J` to
the preimage of `V_I ∩ V_J ⊆ V_I` in `Z_I`, as a morphism of `TopCat`, between the preimages
`(Opens.map φ).obj U` that `sheafRestrictInvariantPushforwardIso` produces: the inclusion
`regZeroSetOverlapInclusion h` into `W_IJ` followed by `ψ_IJ`, with its values in the preimage
in `Z_I`. -/
def regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J)) :=
  TopCat.codRestrict (X := TopCat.of (𝒜.regZeroSet I))
    (𝒜.regZeroSetOverlapInclusion h ≫ ofHom (𝒜.regZeroSetSliceFootprint h))
    ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) : Set _)
    fun _ ↦ 𝒜.mem_map_footprintInter.2 <| (congrArg (· ∈ 𝒜.footprint J)
      (𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h _)).mpr (Subtype.property _)

-- Not `@[simp]`: the types in this left-hand side contain `(TopCat.of S).carrier` for subtypes
-- `S`, which simp reduces to `S` in the goal but not when it indexes a lemma, so it never matches.
/-- The footprint map `regZeroSetOverlapHom h` is `ψ_IJ` on points. -/
theorem coe_regZeroSetOverlapHom_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapHom h x : 𝒜.regZeroSet I) =
      𝒜.regZeroSetSliceFootprint h (𝒜.regZeroSetOverlapInclusion h x) :=
  TopCat.coe_codRestrict_apply _ _ _ x

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ`, followed by the inclusion of
`W_IJ` into `Z_J`, is the inclusion of the preimage of `U_J` into `Z_J`. -/
theorem regZeroSetOverlapInclusion_comp_ofHom_subtypeVal {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) =
      ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I) :
          Set (𝒜.regZeroSet J))) := by
  rw [regZeroSetOverlapInclusion_def, ← ofHom_comp, ContinuousMap.subtypeVal_comp_inclusion]

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ`, followed by the footprint map
`ψ_IJ : W_IJ → Z_I`, is the footprint map `regZeroSetOverlapHom h` onto the preimage of `U_I`,
followed by the inclusion of that preimage into `Z_I`. -/
theorem regZeroSetOverlapInclusion_comp_ofHom_regZeroSetSliceFootprint {I J : Finset A}
    (h : I ⊆ J) :
    𝒜.regZeroSetOverlapInclusion h ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      𝒜.regZeroSetOverlapHom h ≫ ofHom (ContinuousMap.subtypeVal
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
          Set (𝒜.regZeroSet I))) :=
  (TopCat.codRestrict_comp_ofHom_subtypeVal _ _ _).symm

/-- For `I ⊆ J`, the inclusion of the preimage of `U_J` into `W_IJ` intertwines the actions of
`Γ_J` on both, restricted from its action on `Z_J`. -/
theorem regZeroSetOverlapInclusion_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapInclusion h
        (𝒜.regZeroSetOverlapAct I J g x) =
      restrictAction (Y := TopCat.of (𝒜.regZeroSet J)) (𝒜.regZeroSetAct J)
        (𝒜.regZeroSetSlice h) (𝒜.mapsTo_restrictAction_regZeroSetSlice h) g
        (𝒜.regZeroSetOverlapInclusion h x) :=
  restrictAction_comp_apply_of_comm (π := MonoidHom.id _) (p := 𝟙 _)
    (fun _ _ ↦ by
      simp only [TopCat.hom_id, ContinuousMap.id_apply, MonoidHom.CompTriple.comp_eq]) _ _
    ((Category.comp_id _).trans (𝒜.regZeroSetOverlapInclusion_comp_ofHom_subtypeVal h).symm) g x

/-- **The commuting square over `V_I ∩ V_J`**, for the preimages of the opens `U_J` of `V_J` and
`U_I` of `V_I`: the footprint map `ψ_IJ` followed by the restriction of `φ_I` is the restriction
of `φ_J` followed by the homeomorphism `U_J ≅ U_I` that keeps each point of `X`. -/
theorem regZeroSetOverlapHom_comp_ofHomRestrictPreimage {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) =
      (𝒜.footprintInter J I).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint J)) ≫
        (𝒜.footprintInterIso I J).hom := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [Opens.coe_ofHomRestrictPreimage_apply, coe_footprintInterIso_hom_apply,
    Opens.coe_ofHomRestrictPreimage_apply, ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom,
    coe_regZeroSetOverlapHom_apply, coe_regZeroSetFootprint_regZeroSetSliceFootprint,
    coe_regZeroSetOverlapInclusion_apply]

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J = V_J ∩ V_I` in `Z_J` to that
of `U_I = V_I ∩ V_J` in `Z_I` intertwines the action of `g ∈ Γ_J` with that of its restriction
`g|_I ∈ Γ_I`, for the actions restricted to these preimages. -/
theorem regZeroSetOverlapHom_restrictAction {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapHom h
        (𝒜.regZeroSetOverlapAct I J g x) =
      ((𝒜.regZeroSetOverlapAct J I).comp
        (Finset.restrict₂MonoidHom Γ h)) g (𝒜.regZeroSetOverlapHom h x) := by
  refine Subtype.ext ?_
  rw [MonoidHom.comp_apply, restrictAction_apply_coe, coe_regZeroSetOverlapHom_apply,
    coe_regZeroSetOverlapHom_apply, Finset.coe_restrict₂MonoidHom,
    ← regZeroSetSliceFootprint_restrictAction, regZeroSetOverlapInclusion_restrictAction,
    restrictAction_def]

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J` in `Z_J`, followed by the
restriction of `φ_I` onto `U_I`, is invariant under the action of `Γ_J`. -/
theorem regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction {I J : Finset A}
    (h : I ⊆ J) (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)))
        (𝒜.regZeroSetOverlapAct I J g x) =
      (𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I))) x :=
  comp_apply_eq_of_semiconj_of_apply_eq (Finset.restrict₂MonoidHom Γ h)
    (𝒜.regZeroSetOverlapHom_restrictAction h)
    (restrictPreimage_restrictAction_apply _ (𝒜.regZeroSetFootprint_restrictAction I) _) g x

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J` in `Z_J` to that of `U_I` in
`Z_I` is an open map. -/
theorem isOpenMap_regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetOverlapHom h) := by
  refine ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
    (𝒜.footprintInter I J)).isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.2 ?_
  convert (𝒜.isOpenMap_regZeroSetSliceFootprint h).comp
    (𝒜.isOpenMap_regZeroSetOverlapInclusion h) using 1
  exact funext (𝒜.coe_regZeroSetOverlapHom_apply h)

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J` in `Z_J` to that of `U_I` in
`Z_I` is onto. -/
theorem surjective_regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    Function.Surjective (𝒜.regZeroSetOverlapHom h) := fun y ↦ by
  obtain ⟨x, hx⟩ := 𝒜.exists_regZeroSetSliceFootprint_eq h y (𝒜.mem_map_footprintInter.1 y.property)
  refine ⟨⟨x, (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).symm.subset x.property⟩,
    Subtype.ext ?_⟩
  rw [coe_regZeroSetOverlapHom_apply, regZeroSetOverlapInclusion_mk]
  exact hx

/-- For `I ⊆ J`, the inclusion `regZeroSetOverlapInclusion h` of the preimage of `U_J` in `Z_J`
into `W_IJ` is onto: the two sets have the same points. -/
theorem surjective_regZeroSetOverlapInclusion {I J : Finset A} (h : I ⊆ J) :
    Function.Surjective (𝒜.regZeroSetOverlapInclusion h) := fun y ↦
  ⟨⟨y, (𝒜.coe_map_footprintInter_eq_regZeroSetSlice h).symm.subset y.property⟩,
    Subtype.ext (𝒜.coe_regZeroSetOverlapInclusion_apply h _)⟩

/-- A point `z` of `W_IJ = regZeroSetSlice h` whose footprint lies in the open `V` of
`U_I = footprintInter I J` (read in `U_J` through `footprintInterIso I J`) is sent by the footprint
map `ψ_IJ` to a point of `Z_I` whose footprint lies in `V`: both footprints are the same point of
`X`. -/
theorem ofHom_regZeroSetSliceFootprint_apply_mem {I J : Finset A} (h : I ⊆ J)
    {V : Opens (𝒜.footprintInter I J)} {z : TopCat.of (𝒜.regZeroSetSlice h)}
    (hz : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((𝒜.footprintInter J I).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.map (𝒜.footprintInterIso I J).hom).obj V))) :
    ofHom (𝒜.regZeroSetSliceFootprint h) z ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
      ((𝒜.footprintInter I J).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) := by
  obtain ⟨a, ha, hae⟩ := hz
  refine ⟨(𝒜.footprintInterIso I J).hom a, ha, Subtype.ext ?_⟩
  exact (𝒜.coe_footprintInterIso_hom_apply I J a).trans ((congrArg Subtype.val hae).trans
    (𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h z).symm)

/-- A point `z` of `W_IJ = regZeroSetSlice h` whose footprint lies in an open `W` of `X` is sent
by the footprint map `ψ_IJ` to a point of `Z_I` whose footprint lies in `W`: both footprints are
the same point of `X`. -/
theorem ofHom_regZeroSetSliceFootprint_apply_mem_map_map {I J : Finset A} (h : I ⊆ J)
    {W : Opens (TopCat.of X)} {z : TopCat.of (𝒜.regZeroSetSlice h)}
    (hz : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) z ∈
      (Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
        ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint J)))).obj W)) :
    ofHom (𝒜.regZeroSetSliceFootprint h) z ∈ (Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj W) := by
  -- membership in a preimage is membership of the image, by definition
  change (𝒜.regZeroSetFootprint I (𝒜.regZeroSetSliceFootprint h z) : X) ∈ W
  rw [𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h z]
  exact hz

/-- For `I ⊆ J`, the two maps from `W_IJ = regZeroSetSlice h` to `X` agree: the inclusion
`W_IJ → Z_J` followed by `regZeroSetToBase J : Z_J → X`, and the footprint map
`ψ_IJ : W_IJ → Z_I` followed by `regZeroSetToBase I : Z_I → X`. This is
`coe_regZeroSetFootprint_regZeroSetSliceFootprint` as an equation of morphisms of `TopCat`. -/
theorem ofHom_subtypeVal_regZeroSetSlice_comp_regZeroSetToBase {I J : Finset A} (h : I ⊆ J) :
    ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) ≫ 𝒜.regZeroSetToBase J =
      ofHom (𝒜.regZeroSetSliceFootprint h) ≫ 𝒜.regZeroSetToBase I := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ImplicitAtlas.Core.regZeroSetToBase_apply, ImplicitAtlas.Core.regZeroSetToBase_apply]
  exact (𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h x).symm

/-- For `I ⊆ J`, two points of the preimage of `U_J` in `Z_J` with the same image under the
footprint map `ψ_IJ` differ by an element of `Γ_J` whose restriction to `I` is trivial, acting
by the action restricted to this preimage. -/
theorem exists_restrictAction_eq_of_regZeroSetOverlapHom_eq {I J : Finset A} (h : I ⊆ J)
    (x y : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)))
    (hxy : 𝒜.regZeroSetOverlapHom h x = 𝒜.regZeroSetOverlapHom h y) :
    ∃ g : (α : J) → Γ α, Finset.restrict₂MonoidHom Γ h g = 1 ∧
      𝒜.regZeroSetOverlapAct I J g x = y := by
  have hxy' := congrArg Subtype.val hxy
  rw [coe_regZeroSetOverlapHom_apply, coe_regZeroSetOverlapHom_apply] at hxy'
  obtain ⟨g, hgI, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq h hxy'
  refine ⟨g, by rwa [Finset.coe_restrict₂MonoidHom], Subtype.ext ?_⟩
  rw [coe_regZeroSetOverlapInclusion_apply] at hg
  rw [restrictAction_apply_coe]
  exact hg

/-- For `I ⊆ J`, the footprint map from the preimage `L` of `U_J = footprintInter J I` in `Z_J` to
the open `V_I ⊓ V_J` of `X`: the footprint map `regZeroSetOverlapHom h`, followed by the
restriction of `φ_I` onto `U_I` and by `footprintInterIsoInf I J`. It sends a point of `L` to its
footprint in `X` (`coe_regZeroSetOverlapFootprint_apply`). -/
noncomputable def regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))) :=
  𝒜.regZeroSetOverlapHom h ≫
    (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) ≫
    (𝒜.footprintInterIsoInf I J).hom

theorem regZeroSetOverlapFootprint_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapFootprint h =
      𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I)) ≫
        (𝒜.footprintInterIsoInf I J).hom :=
  (rfl)

/-- For `I ⊆ J`, `regZeroSetOverlapFootprint h` factors through the `Γ_J`-invariant map
`regZeroSetOverlapHom h ≫ (footprintInter I J).ofHomRestrictPreimage φ_I` onto `U_I`. -/
theorem regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterIsoInf_hom
    {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetOverlapHom h ≫
        (𝒜.footprintInter I J).ofHomRestrictPreimage (ofHom (𝒜.regZeroSetFootprint I))) ≫
        (𝒜.footprintInterIsoInf I J).hom =
      𝒜.regZeroSetOverlapFootprint h := by
  rw [Category.assoc, regZeroSetOverlapFootprint_def]

/-- The map `regZeroSetOverlapFootprint h` sends a point of `L` to its footprint in `X`. -/
theorem coe_regZeroSetOverlapFootprint_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapFootprint h x : X) = (𝒜.regZeroSetFootprint J x.val : X) := by
  have hx := ConcreteCategory.congr_hom (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage h) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
  rw [regZeroSetOverlapFootprint_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    coe_footprintInterIsoInf_hom_apply, hx, coe_footprintInterIso_hom_apply]
  exact congrArg Subtype.val (Opens.coe_ofHomRestrictPreimage_apply _ _ _)

/-- The map `regZeroSetOverlapFootprint h` is invariant under the action of `Γ_J` on `L`. -/
theorem regZeroSetOverlapFootprint_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapFootprint h
        (𝒜.regZeroSetOverlapAct I J g x) =
      𝒜.regZeroSetOverlapFootprint h x := by
  rw [← regZeroSetOverlapHom_comp_ofHomRestrictPreimage_comp_footprintInterIsoInf_hom]
  exact comp_apply_eq_of_apply_eq
    (𝒜.regZeroSetOverlapHom_comp_ofHomRestrictPreimage_restrictAction h)
    (𝒜.footprintInterIsoInf I J).hom g x

/-- For `I ⊆ J`, the footprint map `regZeroSetOverlapFootprint h : L → V_I ⊓ V_J` is an open
map. -/
theorem isOpenMap_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetOverlapFootprint h) := by
  rw [regZeroSetOverlapFootprint_def, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
  exact (homeoOfIso (𝒜.footprintInterIsoInf I J)).isOpenMap.comp
    (((𝒜.isOpenMap_regZeroSetFootprint I).restrictPreimage _).comp
      (𝒜.isOpenMap_regZeroSetOverlapHom h))

/-- For `I ⊆ J`, the footprint map `regZeroSetOverlapFootprint h : L → V_I ⊓ V_J` is onto. -/
theorem surjective_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    Function.Surjective (𝒜.regZeroSetOverlapFootprint h) := by
  rw [regZeroSetOverlapFootprint_def, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
  exact (homeoOfIso (𝒜.footprintInterIsoInf I J)).surjective.comp
    ((Set.restrictPreimage_surjective _ (𝒜.surjective_regZeroSetFootprint I)).comp
      (𝒜.surjective_regZeroSetOverlapHom h))

/-- For `I ⊆ J`, two points of `L` with the same image under the footprint map
`regZeroSetOverlapFootprint h` differ by an element of `Γ_J`, acting by the action restricted to
`L`. -/
theorem exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq {I J : Finset A} (h : I ⊆ J)
    (x y : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)))
    (hxy : 𝒜.regZeroSetOverlapFootprint h x = 𝒜.regZeroSetOverlapFootprint h y) :
    ∃ g : (α : J) → Γ α,
      𝒜.regZeroSetOverlapAct I J g x = y := by
  have hxy' := congrArg Subtype.val hxy
  rw [coe_regZeroSetOverlapFootprint_apply, coe_regZeroSetOverlapFootprint_apply] at hxy'
  obtain ⟨g, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq (Subtype.ext hxy')
  exact ⟨g, Subtype.ext ((restrictAction_apply_coe _ _ _ g x).trans hg)⟩

/-- **The footprint map `L → V_I ⊓ V_J` is closed**, for `I ⊆ J`: it is an open map onto
`V_I ⊓ V_J` whose fibres are orbits of the finite group `Γ_J`
(`IsOpenMap.isClosedMap_of_fiber_eq_orbit`). -/
theorem isClosedMap_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    IsClosedMap (𝒜.regZeroSetOverlapFootprint h) :=
  (𝒜.isOpenMap_regZeroSetOverlapFootprint h).isClosedMap_of_fiber_eq_orbit _
    (𝒜.surjective_regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
    (𝒜.exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq h)

/-- **The footprint map `L → V_I ⊓ V_J` is proper**, for `I ⊆ J`: it is continuous and closed
(`isClosedMap_regZeroSetOverlapFootprint`), and each of its fibres is finite, as it lies in the
orbit of one of its points under the finite group `Γ_J`. -/
theorem isProperMap_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    IsProperMap (𝒜.regZeroSetOverlapFootprint h) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨(𝒜.regZeroSetOverlapFootprint h).hom.continuous,
      𝒜.isClosedMap_regZeroSetOverlapFootprint h, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := 𝒜.surjective_regZeroSetOverlapFootprint h y
  refine ((Set.finite_range fun g : (α : J) → Γ α ↦ 𝒜.regZeroSetOverlapAct I J g x).subset
    fun z hz ↦ ?_).isCompact
  obtain ⟨g, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq h x z hz.symm
  exact ⟨g, hg⟩

end TauCeti.ImplicitAtlasWithBoundary

end
