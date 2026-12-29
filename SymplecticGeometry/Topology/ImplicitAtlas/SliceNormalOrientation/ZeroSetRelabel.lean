/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Relabel
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The slice comparison over the regular zeros under relabelling

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types and `𝒜.relabel f hf` the relabelled atlas. For finite `I ⊆ J` in `A'`, write `W'` for the
part `(𝒜.relabel f hf).regZeroSetSlice h` of the regular zero set `Z_J` of the relabelling over
`X_I^reg`, `W` for the part `𝒜.regZeroSetSlice h'` of `Z_(f J)` over `X_(f I)^reg`, where
`h' = Finset.map_subset_map.2 h`, and `e_W : W' ≃ₜ W` for `regZeroSetSliceRelabelHomeomorph`.

`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso` says
that the slice comparison over the regular zeros, `regZeroSetSliceNormalOrientationIso`, commutes
with the relabelling: `e_W^*` of the comparison of `𝒜` at `h'`, followed by the inverse of the
comparison `regZeroSetRelabelOrientationIso` at `I` pulled back along the footprint map, is the
comparison of the relabelling at `h`, preceded by the inverse of `regZeroSetRelabelOrientationIso`
at `J` inside the twist and by the identification
`k ⊗ o(∏_(α ∈ J∖I) E_(f α)) ≅ k ⊗ o(E_(f J ∖ f I))` of the twisting lines along
`LinearEquiv.piFinsetMap` and `LinearEquiv.piFinsetCongr`.

The comparison over the regular zeros is the restriction of the one on the slices of the regular
loci (`regZeroSetSliceNormalOrientationIso_def`), and the comparison of the regular zero sets is
the restriction of the one of the regular loci (`regZeroSetRelabelOrientationIso_def`). So the
statement is the restriction to the regular zeros of the same compatibility on the slices of the
regular loci,
`pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso`
(`SliceNormalOrientation/Relabel.lean`), and the proof restricts it with the general
`TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Prism`), along the commutative squares of
`RegZeroSetRelabel/Basic.lean` and `OrientationSheaf.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps
  `ψ_IJ`) and §5.2 (subatlases).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set Module MonoidalClosed
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type w} [DecidableEq A] [DecidableEq A'] (f : A' ↪ A)
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

variable (k : Type w) [CommRing k]

/-- **The slice comparison over the regular zeros commutes with relabelling.** For finite
`I ⊆ J` in `A'`, let `W'` be the part of the regular zero set `Z_J` of the relabelled atlas over
`X_I^reg`, `W` the part of `Z_(f J)` over `X_(f I)^reg`, `e_W : W' ≃ₜ W` the homeomorphism
`regZeroSetSliceRelabelHomeomorph`, `w`, `w'` the inclusions of `W`, `W'` in the regular zero
sets, and `ψ`, `ψ'` the footprint maps of `W`, `W'`. Write `R_I`, `R_J` for the comparisons
`regZeroSetRelabelOrientationIso` of the orientation sheaves of the regular zero sets, with
`R_J : 𝓕'_J ≅ e_J^* 𝓕_(f J)`, and `M : k ⊗ o(∏_(α ∈ J ∖ I) E_(f α)) ≃ k ⊗ o(E_(f J ∖ f I))` for
the base change of `LinearEquiv.orientationModuleEquiv` for `LinearEquiv.piFinsetMap` followed by
`LinearEquiv.piFinsetCongr` for `(J ∖ I).map f = f J ∖ f I`. Two morphisms from
`e_W^* Hom(k ⊗ o(E_(f J ∖ f I)), w^* 𝓕_(f J))` to `ψ'^* 𝓕'_I` agree:

* `e_W^*` of `regZeroSetSliceNormalOrientationIso` of `𝒜` at `f I ⊆ f J`, then the
  identification `e_W^* ψ^* ≅ ψ'^* e_I^*` of `TopCat.Sheaf.pullbackCompIsoOfComm` for the square
  of the footprint maps (`ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint`),
  then `ψ'^*` of the inverse of `R_I`;
* the twist moved past `e_W^*`, then, inside the twist, the identification
  `e_W^* w^* ≅ w'^* e_J^*` for the square of the inclusions
  (`ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph`) followed by `w'^*` of the inverse of
  `R_J`; then the precomposition with `M`, and `regZeroSetSliceNormalOrientationIso` of the
  relabelled atlas at `I ⊆ J`. -/
theorem pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso
    {I J : Finset A'} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap)).map
        (𝒜.regZeroSetSliceNormalOrientationIso k (Finset.map_subset_map.2 h)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf h)).hom.app
        (𝒜.regZeroSetOrientationSheaf k (I.map f)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint h))).map
        (𝒜.regZeroSetRelabelOrientationIso f hf k I).inv =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))
        (ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal
          (𝒜.regZeroSetSlice (Finset.map_subset_map.2 h))))).obj
          (𝒜.regZeroSetOrientationSheaf k (J.map f))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J.map f \ I.map f : Finset A)) → E α))))).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
            (𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf h).symm).hom.app
            (𝒜.regZeroSetOrientationSheaf k (J.map f)) ≫
          (Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSetSlice h)))).map
            (𝒜.regZeroSetRelabelOrientationIso f hf k J).inv) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
            LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).orientationModuleEquiv.baseChange
            ℤ k _ _).toLinearMap))).app
        ((Sheaf.pullback (ModuleCat.{w} k)
          (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSetSlice h)))).obj
          ((𝒜.relabel f hf).regZeroSetOrientationSheaf k J)) ≫
      ((𝒜.relabel f hf).regZeroSetSliceNormalOrientationIso k h).hom := by
  have hC := 𝒜.pullback_map_regLocusSliceNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso
    f hf k h
  rw [regZeroSetSliceNormalOrientationIso_def, regZeroSetSliceNormalOrientationIso_def,
    regZeroSetRelabelOrientationIso_def, regZeroSetRelabelOrientationIso_def]
  exact TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm
    (𝒜.ofHom_subtypeVal_regZeroSetSlice_comp (Finset.map_subset_map.2 h))
    ((𝒜.relabel f hf).ofHom_subtypeVal_regZeroSetSlice_comp h)
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf J)
    (𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf h).symm
    (𝒜.ofHom_regZeroSetSliceInclusion_comp_regLocusSliceRelabelHomeomorph f hf h).symm _
    (𝒜.ofHom_regZeroSetSliceFootprint_comp (Finset.map_subset_map.2 h))
    ((𝒜.relabel f hf).ofHom_regZeroSetSliceFootprint_comp h)
    (𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel f hf I)
    (𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf h) _
    _ _ _ _ _ _ _ _ _ _ _ hC

end TauCeti.ImplicitAtlasWithBoundary

end
