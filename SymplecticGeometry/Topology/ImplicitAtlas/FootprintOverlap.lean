/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.Data.Finset.Pi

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

Since `φ_J` takes its values in `V_J`, the preimage of `V_I ∩ V_J` in `Z_J` is the set
`regZeroSetOverlap J I` of the points whose footprint lies in `V_I`, and it is exactly `W_IJ`
(`regZeroSetOverlap_eq_regZeroSetSlice`), by Tau Ceti's
`TauCeti.ImplicitAtlas.Core.baseHomeomorph_footprintMap_mem_footprint_iff_of_subset`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlap I J`: the points of `Z_I` whose
  footprint lies in `V_J`, an open set (`isOpen_regZeroSetOverlap`) invariant under `Γ_I`
  (`mapsTo_restrictAction_regZeroSetOverlap`).
* `coe_regZeroSetFootprint_regZeroSetSliceFootprint`: `φ_I ∘ ψ_IJ = φ_J` on `W_IJ`.
* `isOpenMap_regZeroSetSliceFootprint`: `ψ_IJ` is an open map, as the footprint map of the
  slice is a local homeomorphism (`isLocalHomeomorph_regLocusSliceFootprint`).
* `exists_regZeroSetSliceFootprint_eq`: every point of `Z_I` with footprint in `V_J` is a value
  of `ψ_IJ`.
* `exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq`: two points of `W_IJ` with the same
  image under `ψ_IJ` differ by an element of `Γ_J` whose restriction to `I` is trivial, by
  the atlas condition `TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`.
* `regZeroSetOverlapFootprint h`: `ψ_IJ` as a map from the preimage of `V_I ∩ V_J` in `Z_J` to
  that in `Z_I`, with the commuting square `coe_regZeroSetFootprint_regZeroSetOverlapFootprint`,
  its equivariance `regZeroSetOverlapFootprint_restrictAction`, and the remaining hypotheses of
  `invariantPushforwardPullbackCompIso`: `surjective_regZeroSetOverlapFootprint`,
  `isOpenMap_regZeroSetOverlapFootprint` and
  `exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq`. The surjectivity of the
  restriction `Finset.restrict₂MonoidHom Γ h : Γ_J →* Γ_I` is
  `Finset.surjective_restrict₂MonoidHom`, in `SymplecticGeometry.Algebra.Group.Pi.Finset`.
* `footprintInter I J`: `V_I ∩ V_J` as an open set `U_I` of `V_I`, and `footprintInterIso I J`,
  the homeomorphism `U_J ≅ U_I` that keeps each point of `X`, for `U_J = footprintInter J I`.
* `regZeroSetOverlapHom h`: the map `regZeroSetOverlapFootprint h` as a morphism
  `(Opens.map φ_J).obj U_J ⟶ (Opens.map φ_I).obj U_I` of `TopCat`, between the preimages
  that `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso` produces,
  with the hypotheses of `invariantPushforwardPullbackCompIso` for the actions restricted
  along `TopCat.mapsTo_map_obj_of_apply_eq` (`regZeroSetOverlapHom_restrictAction`,
  `isOpenMap_regZeroSetOverlapHom`, `surjective_regZeroSetOverlapHom` and
  `exists_restrictAction_eq_of_regZeroSetOverlapHom_eq`), and the square
  `regZeroSetOverlapHom_comp_ofHomRestrictPreimage` over `footprintInterIso I J`.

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

/-- The points of the regular zero set `Z_I` whose footprint lies in the regular footprint `V_J`:
the preimage of `V_I ∩ V_J` under the footprint map `Z_I → V_I`. -/
def regZeroSetOverlap (I J : Finset A) : Set (𝒜.regZeroSet I) :=
  {x | (𝒜.regZeroSetFootprint I x : X) ∈ 𝒜.footprint J}

@[simp]
theorem mem_regZeroSetOverlap {I J : Finset A} {x : 𝒜.regZeroSet I} :
    x ∈ 𝒜.regZeroSetOverlap I J ↔ (𝒜.regZeroSetFootprint I x : X) ∈ 𝒜.footprint J :=
  Iff.rfl

/-- The points of `Z_I` with footprint in `V_J` form an open set. -/
theorem isOpen_regZeroSetOverlap (I J : Finset A) : IsOpen (𝒜.regZeroSetOverlap I J) :=
  (𝒜.isOpen_footprint J).preimage
    (continuous_subtypeVal.comp (𝒜.regZeroSetFootprint I).continuous)

/-- The action of `Γ_I` on `Z_I` maps the points with footprint in `V_J` to themselves, since the
footprint map is invariant. -/
theorem mapsTo_restrictAction_regZeroSetOverlap (I J : Finset A) (g : (α : I) → Γ α) :
    Set.MapsTo (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g)
      (𝒜.regZeroSetOverlap I J) (𝒜.regZeroSetOverlap I J) := fun x hx ↦ by
  have hgx : restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
      (𝒜.mapsTo_regLocusAct_regZeroSet I) g x =
      ⟨𝒜.regLocusAct I g x, 𝒜.mapsTo_regLocusAct_regZeroSet I g x.property⟩ :=
    Subtype.ext (restrictAction_apply_coe (Y := TopCat.of (𝒜.regLocus I)) _ _ _ g x)
  rw [mem_regZeroSetOverlap] at hx ⊢
  rwa [hgx, 𝒜.regZeroSetFootprint_regLocusAct I g x]

/-- For `I ⊆ J`, a point `x` of `Z_J` has its footprint in `V_I` exactly when it lies in the part
`W_IJ` of `Z_J` over the regular locus of `X_I`. -/
theorem regZeroSetOverlap_eq_regZeroSetSlice {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlap J I = 𝒜.regZeroSetSlice h := by
  ext x
  rw [mem_regZeroSetOverlap, ImplicitAtlas.Core.coe_regZeroSetFootprint_apply,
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
    (hy : y ∈ 𝒜.regZeroSetOverlap I J) : ∃ x, 𝒜.regZeroSetSliceFootprint h x = y := by
  obtain ⟨x, hreg, hx⟩ := 𝒜.mem_footprint.1 hy
  set x₀ : 𝒜.regZeroSet J := ⟨⟨x.val, hreg⟩, 𝒜.mem_regZeroSet.2 x.property⟩
  have hx₀ : (𝒜.regZeroSetFootprint J x₀ : X) = 𝒜.regZeroSetFootprint I y := by
    rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply]
    exact hx
  have hx₀W : x₀ ∈ 𝒜.regZeroSetSlice h := by
    rw [← regZeroSetOverlap_eq_regZeroSetSlice, mem_regZeroSetOverlap, hx₀]
    exact (𝒜.regZeroSetFootprint I y).property
  obtain ⟨g, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq (x :=
    𝒜.regZeroSetSliceFootprint h ⟨x₀, hx₀W⟩) (y := y)
    (Subtype.ext (by rw [coe_regZeroSetFootprint_regZeroSetSliceFootprint, hx₀]))
  obtain ⟨g', rfl⟩ := Finset.surjective_restrict₂ (π := Γ) h g
  exact ⟨_, (𝒜.regZeroSetSliceFootprint_restrictAction h g' ⟨x₀, hx₀W⟩).trans hg⟩

/-- For `I ⊆ J`, two points of `W_IJ` with the same image under the footprint map
`ψ_IJ : W_IJ → Z_I` differ by an element of `Γ_J` whose restriction to `I` is trivial. -/
theorem exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq {I J : Finset A} (h : I ⊆ J)
    {x y : 𝒜.regZeroSetSlice h}
    (hxy : 𝒜.regZeroSetSliceFootprint h x = 𝒜.regZeroSetSliceFootprint h y) :
    ∃ g : (α : J) → Γ α, Finset.restrict₂ (π := Γ) h g = 1 ∧
      restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
        (𝒜.mapsTo_regLocusAct_regZeroSet J) g x = y := by
  have hxy' := congrArg (fun z : 𝒜.regZeroSet I ↦ (z : T I)) hxy
  simp only [coe_regZeroSetSliceFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_regZeroSetSliceInclusion_apply] at hxy'
  obtain ⟨g, hgI, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff h _ _).1 hxy'
  refine ⟨g, hgI, Subtype.ext (Subtype.ext ?_)⟩
  rw [restrictAction_apply_coe, ImplicitAtlas.Core.coe_regLocusAct_apply]
  exact hg

/-- The footprint map `ψ_IJ`, for `I ⊆ J`, as a map from the preimage of `V_I ∩ V_J` in `Z_J`
(which is `W_IJ`, by `regZeroSetOverlap_eq_regZeroSetSlice`) to the preimage of `V_I ∩ V_J` in
`Z_I`. -/
def regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    C(𝒜.regZeroSetOverlap J I, 𝒜.regZeroSetOverlap I J) where
  toFun x :=
    ⟨𝒜.regZeroSetSliceFootprint h ⟨x, (𝒜.regZeroSetOverlap_eq_regZeroSetSlice h).subset x.property⟩,
      (congrArg (· ∈ 𝒜.footprint J) (𝒜.coe_regZeroSetFootprint_regZeroSetSliceFootprint h _)).mpr
        (𝒜.regZeroSetFootprint J x).property⟩
  continuous_toFun := ((𝒜.regZeroSetSliceFootprint h).continuous.comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

@[simp]
theorem coe_regZeroSetOverlapFootprint_apply {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetOverlap J I) :
    (𝒜.regZeroSetOverlapFootprint h x : 𝒜.regZeroSet I) =
      𝒜.regZeroSetSliceFootprint h
        ⟨x, (𝒜.regZeroSetOverlap_eq_regZeroSetSlice h).subset x.property⟩ :=
  (rfl)

/-- **The commuting square over `V_I ∩ V_J`.** For `I ⊆ J`, the footprint map from the preimage
of `V_I ∩ V_J` in `Z_J` to that in `Z_I`, followed by the footprint map of `Z_I`, is the
footprint map of `Z_J`, as maps to `X`. -/
theorem coe_regZeroSetFootprint_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J)
    (x : 𝒜.regZeroSetOverlap J I) :
    (𝒜.regZeroSetFootprint I (𝒜.regZeroSetOverlapFootprint h x) : X) =
      𝒜.regZeroSetFootprint J x := by
  rw [coe_regZeroSetOverlapFootprint_apply, coe_regZeroSetFootprint_regZeroSetSliceFootprint]

/-- For `I ⊆ J`, the footprint map over `V_I ∩ V_J` intertwines the action of `g ∈ Γ_J` with that
of its restriction `g|_I ∈ Γ_I`. -/
theorem regZeroSetOverlapFootprint_restrictAction {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α) (x : TopCat.of (𝒜.regZeroSetOverlap J I)) :
    ofHom (𝒜.regZeroSetOverlapFootprint h)
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J))
          (𝒜.regZeroSetOverlap J I) (𝒜.mapsTo_restrictAction_regZeroSetOverlap J I) g x) =
      ((restrictAction (Y := TopCat.of (𝒜.regZeroSet I))
          (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
            (𝒜.mapsTo_regLocusAct_regZeroSet I))
          (𝒜.regZeroSetOverlap I J) (𝒜.mapsTo_restrictAction_regZeroSetOverlap I J)).comp
        (Finset.restrict₂MonoidHom Γ h)) g (ofHom (𝒜.regZeroSetOverlapFootprint h) x) := by
  refine Subtype.ext ?_
  rw [ConcreteCategory.hom_ofHom, MonoidHom.comp_apply, Finset.coe_restrict₂MonoidHom,
    restrictAction_apply_coe, coe_regZeroSetOverlapFootprint_apply,
    coe_regZeroSetOverlapFootprint_apply, ← regZeroSetSliceFootprint_restrictAction]
  exact congrArg _ (Subtype.ext (restrictAction_apply_coe (Y := TopCat.of (𝒜.regZeroSet J)) _ _ _
    g x))

/-- For `I ⊆ J`, the footprint map over `V_I ∩ V_J` is onto. -/
theorem surjective_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    Function.Surjective (𝒜.regZeroSetOverlapFootprint h) := fun y ↦ by
  obtain ⟨x, hx⟩ := 𝒜.exists_regZeroSetSliceFootprint_eq h y y.property
  exact ⟨⟨x, (𝒜.regZeroSetOverlap_eq_regZeroSetSlice h).symm.subset x.property⟩, Subtype.ext hx⟩

/-- For `I ⊆ J`, the footprint map over `V_I ∩ V_J` is an open map. -/
theorem isOpenMap_regZeroSetOverlapFootprint {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetOverlapFootprint h) :=
  (𝒜.isOpen_regZeroSetOverlap I J).isOpenEmbedding_subtypeVal.isOpenMap_iff.2 <|
    (𝒜.isOpenMap_regZeroSetSliceFootprint h).comp
      (Homeomorph.setCongr (𝒜.regZeroSetOverlap_eq_regZeroSetSlice h)).isOpenMap

/-- For `I ⊆ J`, two points of the preimage of `V_I ∩ V_J` in `Z_J` with the same image under the
footprint map over `V_I ∩ V_J` differ by an element of `Γ_J` whose restriction to `I` is
trivial. -/
theorem exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq {I J : Finset A} (h : I ⊆ J)
    (x y : TopCat.of (𝒜.regZeroSetOverlap J I))
    (hxy : ofHom (𝒜.regZeroSetOverlapFootprint h) x =
      ofHom (𝒜.regZeroSetOverlapFootprint h) y) :
    ∃ g : (α : J) → Γ α, Finset.restrict₂MonoidHom Γ h g = 1 ∧
      restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
        (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
          (𝒜.mapsTo_regLocusAct_regZeroSet J))
        (𝒜.regZeroSetOverlap J I) (𝒜.mapsTo_restrictAction_regZeroSetOverlap J I) g x = y := by
  rw [ConcreteCategory.hom_ofHom] at hxy
  obtain ⟨g, hgI, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetSliceFootprint_eq h
    (congrArg Subtype.val hxy)
  refine ⟨g, by rwa [Finset.coe_restrict₂MonoidHom], Subtype.ext ?_⟩
  exact (restrictAction_apply_coe (Y := TopCat.of (𝒜.regZeroSet J)) _ _ _ g x).trans hg

end TauCeti.ImplicitAtlasWithBoundary

/-! ### The footprint map over `V_I ∩ V_J` on the preimages of opens of the footprints

The sheaf of a chart, restricted to an open `U` of `V_I`, is a sheaf of invariant sections on the
preimage `(Opens.map φ_I).obj U` of `U` in `Z_I`, for the action restricted along
`TopCat.mapsTo_map_obj_of_apply_eq`
(`SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`). This section
restates the footprint map over `V_I ∩ V_J` and its properties for these preimages, with the
open `U_I = footprintInter I J` of `V_I` and the open `U_J = footprintInter J I` of `V_J`,
which are both `V_I ∩ V_J`. The common base is `U_I`: the side of `J` is moved there along the
homeomorphism `footprintInterIso I J : U_J ≅ U_I` that keeps each point of `X`.

As for `chartOrientationSheaf`, the indices, the spaces `E_α` and `X` live in the universe `w`
of the spaces `X_I` here, since the invariance `regZeroSetFootprint_restrictAction` of the
footprint map, through which the restricted actions are written, is stated so. -/

namespace TauCeti.ImplicitAtlasWithBoundary

open TopologicalSpace

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The overlap `V_I ∩ V_J` of two regular footprints, as an open set of `V_I`: the points of
`V_I` that lie in `V_J`. -/
def footprintInter (I J : Finset A) : Opens (TopCat.of (𝒜.footprint I)) :=
  ⟨{x | (x : X) ∈ 𝒜.footprint J}, (𝒜.isOpen_footprint J).preimage continuous_subtypeVal⟩

@[simp]
theorem mem_footprintInter {I J : Finset A} {x : TopCat.of (𝒜.footprint I)} :
    x ∈ 𝒜.footprintInter I J ↔ (x : X) ∈ 𝒜.footprint J :=
  Iff.rfl

/-- The homeomorphism from `V_J ∩ V_I`, open in `V_J`, to `V_I ∩ V_J`, open in `V_I`, that keeps
each point of `X`, as an isomorphism of `TopCat`. -/
def footprintInterIso (I J : Finset A) :
    TopCat.of (𝒜.footprintInter J I) ≅ TopCat.of (𝒜.footprintInter I J) :=
  isoOfHomeo
    { toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _ }

/-- The homeomorphism `footprintInterIso I J` keeps each point of `X`. -/
@[simp]
theorem coe_footprintInterIso_hom_apply (I J : Finset A) (x : TopCat.of (𝒜.footprintInter J I)) :
    (((𝒜.footprintInterIso I J).hom x : 𝒜.footprint I) : X) = (x : 𝒜.footprint J) :=
  (rfl)

/-- The inverse of `footprintInterIso I J` is `footprintInterIso J I`. -/
@[simp]
theorem footprintInterIso_inv (I J : Finset A) :
    (𝒜.footprintInterIso I J).inv = (𝒜.footprintInterIso J I).hom :=
  (rfl)

/-- The preimage of `V_I ∩ V_J` under the footprint map `φ_I : Z_I → V_I` is the set
`regZeroSetOverlap I J` of the points of `Z_I` whose footprint lies in `V_J`. -/
theorem coe_map_footprintInter (I J : Finset A) :
    ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J) :
      Set (𝒜.regZeroSet I)) = 𝒜.regZeroSetOverlap I J := by
  ext x
  rw [mem_regZeroSetOverlap, SetLike.mem_coe, Opens.mem_map, mem_footprintInter, TopCat.hom_ofHom]

/-- The footprint map `ψ_IJ`, for `I ⊆ J`, from the preimage of `V_J ∩ V_I ⊆ V_J` in `Z_J` to
the preimage of `V_I ∩ V_J ⊆ V_I` in `Z_I`, as a morphism of `TopCat`: the map
`regZeroSetOverlapFootprint h` between these sets, written as the preimages
`(Opens.map φ).obj U` that `sheafRestrictInvariantPushforwardIso` produces. -/
def regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)) ⟶
      TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.footprintInter I J)) :=
  ofHom <| (Homeomorph.setCongr (𝒜.coe_map_footprintInter I J).symm).toContinuousMap.comp <|
    (𝒜.regZeroSetOverlapFootprint h).comp
      (Homeomorph.setCongr (𝒜.coe_map_footprintInter J I)).toContinuousMap

theorem regZeroSetOverlapHom_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapHom h =
      ofHom ((Homeomorph.setCongr (𝒜.coe_map_footprintInter I J).symm).toContinuousMap.comp <|
        (𝒜.regZeroSetOverlapFootprint h).comp
          (Homeomorph.setCongr (𝒜.coe_map_footprintInter J I)).toContinuousMap) :=
  (rfl)

/-- The footprint map `regZeroSetOverlapHom h` is `regZeroSetOverlapFootprint h` on points. -/
@[simp]
theorem coe_regZeroSetOverlapHom_apply {I J : Finset A} (h : I ⊆ J)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    (𝒜.regZeroSetOverlapHom h x : 𝒜.regZeroSet I) =
      𝒜.regZeroSetOverlapFootprint h ⟨x, (𝒜.coe_map_footprintInter J I).subset x.property⟩ :=
  (rfl)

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
    coe_regZeroSetOverlapHom_apply]
  exact 𝒜.coe_regZeroSetFootprint_regZeroSetOverlapFootprint h _

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J = V_J ∩ V_I` in `Z_J` to that
of `U_I = V_I ∩ V_J` in `Z_I` intertwines the action of `g ∈ Γ_J` with that of its restriction
`g|_I ∈ Γ_I`, for the actions restricted to these preimages. -/
theorem regZeroSetOverlapHom_restrictAction {I J : Finset A} (h : I ⊆ J) (g : (α : J) → Γ α)
    (x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))) :
    𝒜.regZeroSetOverlapHom h
        (restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
            (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
            (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)) g x) =
      ((restrictAction (Y := TopCat.of (𝒜.regZeroSet I))
          (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
            (𝒜.mapsTo_regLocusAct_regZeroSet I)) _
          (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint I))
            (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.footprintInter I J))).comp
        (Finset.restrict₂MonoidHom Γ h)) g (𝒜.regZeroSetOverlapHom h x) := by
  refine Subtype.ext ?_
  have := congrArg Subtype.val (𝒜.regZeroSetOverlapFootprint_restrictAction h g
    ⟨x, (𝒜.coe_map_footprintInter J I).subset x.property⟩)
  rw [MonoidHom.comp_apply, restrictAction_apply_coe, coe_regZeroSetOverlapHom_apply,
    coe_regZeroSetOverlapHom_apply]
  rw [ConcreteCategory.hom_ofHom, MonoidHom.comp_apply,
    restrictAction_apply_coe (Y := TopCat.of (𝒜.regZeroSet I))] at this
  refine (congrArg (fun z ↦ (𝒜.regZeroSetOverlapFootprint h z : 𝒜.regZeroSet I))
    (Subtype.ext ?_)).trans this
  rw [restrictAction_apply_coe, restrictAction_apply_coe]

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J` in `Z_J` to that of `U_I` in
`Z_I` is an open map. -/
theorem isOpenMap_regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    IsOpenMap (𝒜.regZeroSetOverlapHom h) := by
  rw [regZeroSetOverlapHom_def, ConcreteCategory.hom_ofHom, ContinuousMap.coe_comp,
    ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap]
  exact (Homeomorph.setCongr (𝒜.coe_map_footprintInter I J).symm).isOpenMap.comp
    ((𝒜.isOpenMap_regZeroSetOverlapFootprint h).comp
      (Homeomorph.setCongr (𝒜.coe_map_footprintInter J I)).isOpenMap)

/-- For `I ⊆ J`, the footprint map `ψ_IJ` from the preimage of `U_J` in `Z_J` to that of `U_I` in
`Z_I` is onto. -/
theorem surjective_regZeroSetOverlapHom {I J : Finset A} (h : I ⊆ J) :
    Function.Surjective (𝒜.regZeroSetOverlapHom h) := by
  rw [regZeroSetOverlapHom_def, ConcreteCategory.hom_ofHom, ContinuousMap.coe_comp,
    ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap]
  exact (Homeomorph.setCongr (𝒜.coe_map_footprintInter I J).symm).surjective.comp
    ((𝒜.surjective_regZeroSetOverlapFootprint h).comp
      (Homeomorph.setCongr (𝒜.coe_map_footprintInter J I)).surjective)

/-- For `I ⊆ J`, two points of the preimage of `U_J` in `Z_J` with the same image under the
footprint map `ψ_IJ` differ by an element of `Γ_J` whose restriction to `I` is trivial, acting
by the action restricted to this preimage. -/
theorem exists_restrictAction_eq_of_regZeroSetOverlapHom_eq {I J : Finset A} (h : I ⊆ J)
    (x y : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I)))
    (hxy : 𝒜.regZeroSetOverlapHom h x = 𝒜.regZeroSetOverlapHom h y) :
    ∃ g : (α : J) → Γ α, Finset.restrict₂MonoidHom Γ h g = 1 ∧
      restrictAction (Y := TopCat.of (𝒜.regZeroSet J))
        (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regZeroSet J)
          (𝒜.mapsTo_regLocusAct_regZeroSet J)) _
        (mapsTo_map_obj_of_apply_eq (ofHom (𝒜.regZeroSetFootprint J))
          (𝒜.regZeroSetFootprint_restrictAction J) (𝒜.footprintInter J I)) g x = y := by
  have hxy' := congrArg Subtype.val hxy
  rw [coe_regZeroSetOverlapHom_apply, coe_regZeroSetOverlapHom_apply] at hxy'
  obtain ⟨g, hgI, hg⟩ := 𝒜.exists_restrictAction_eq_of_regZeroSetOverlapFootprint_eq h
    (⟨x, (𝒜.coe_map_footprintInter J I).subset x.property⟩ : 𝒜.regZeroSetOverlap J I)
    (⟨y, (𝒜.coe_map_footprintInter J I).subset y.property⟩ : 𝒜.regZeroSetOverlap J I)
    (by rw [ConcreteCategory.hom_ofHom]; exact Subtype.ext hxy')
  exact ⟨g, hgI, Subtype.ext (congrArg Subtype.val hg)⟩

end TauCeti.ImplicitAtlasWithBoundary

end
