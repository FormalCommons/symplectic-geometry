/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Orientation
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.ZeroSetRelabel
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# The twisted orientation sheaves on the slices under relabelling

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types and `𝒜.relabel f hf` the relabelled atlas. For finite `I ⊆ J` in `A'`, write `W'` for the
regular zeros `(𝒜.relabel f hf).regZeroSetSlice h` of the slice of the relabelling, `W` for those
of the slice `𝒜.regZeroSetSlice h'` of `𝒜`, where `h' = Finset.map_subset_map.2 h`, and
`e_W : W' ≃ₜ W` for `regZeroSetSliceRelabelHomeomorph`. With `𝓖_X` the twisted orientation sheaf
`Hom(k ⊗ o(E_X), 𝓕_X)` on the regular zero set `Z_X`, `regZeroSetSliceOrientationIso` is an
isomorphism `𝓖_J|_(W_IJ) ≅ ψ_IJ^* 𝓖_I`, and `regZeroSetRelabelTwistedOrientationIso` compares the
pullbacks of the sheaves `𝓖_(f I)` of `𝒜` with the sheaves `𝓖'_I` of the relabelling.

This file proves that the two commute, in the namespace `TauCeti.ImplicitAtlasWithBoundary`:
`pullback_map_regZeroSetRelabelTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`.
Around the commutative squares of `Basic.lean` for the inclusions of the slices and
for the footprint maps, the inverse of the comparison at `J` followed by `e_W^*` of the
isomorphism of `𝒜` at `h'` is the isomorphism of the relabelling at `h` followed by the inverse
of the comparison at `I`.

The proof unfolds the isomorphisms (`regZeroSetSliceOrientationIso_hom`,
`regZeroSetRelabelTwistedOrientationIso_hom`) and applies the general transport lemma
`TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Transport`). Its two hypotheses are the
compatibility of the slice comparison with relabelling,
`pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso`, and
the compatibility of the relabelling of orientation lines with their splittings and the currying,
`Representation.sheafCompose_map_pre_orientationPiFinsetMap_comp_sheafComposeIhomTensorIso_hom_eq`.
This follows the proof of the composition law `regZeroSetSliceOrientationIso_trans_hom_eq`.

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

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with
relabelling.** For finite `I ⊆ J` in `A'`, let `W'` be the regular zeros of the slice of the
relabelled atlas, `W` those of the slice of `𝒜` at `f I ⊆ f J`, `e_W : W' ≃ₜ W` the homeomorphism
`regZeroSetSliceRelabelHomeomorph`, `w`, `w'` the inclusions of `W`, `W'` in the regular zero sets
and `ψ`, `ψ'` their footprint maps. Write `R_X` for the comparison
`regZeroSetRelabelTwistedOrientationIso` at `X` of the twisted orientation sheaves of the regular
zero sets. Two morphisms from `w'^*` of the twisted sheaf of the relabelling at `J` to `ψ'^* e_I^*`
of the twisted sheaf of `𝒜` at `f I` agree:

* `w'^*` of the inverse of `R_J`, then the identification `w'^* e_J^* ≅ e_W^* w^*` of
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of the inclusions
  (`ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph`), then `e_W^*` of
  `regZeroSetSliceOrientationIso` of `𝒜` at `f I ⊆ f J`, then the identification
  `e_W^* ψ^* ≅ ψ'^* e_I^*` for the square of the footprint maps
  (`ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint`);
* `regZeroSetSliceOrientationIso` of the relabelled atlas at `I ⊆ J`, then `ψ'^*` of the
  inverse of `R_I`. -/
theorem pullback_map_regZeroSetRelabelTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A'} (h : I ⊆ J) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSetSlice h)))).map
        (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k J).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf h).symm).inv.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : J.map f) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k (J.map f))) ≫
      (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (𝒜.regZeroSetSliceRelabelHomeomorph f hf h).toContinuousMap)).map
        (𝒜.regZeroSetSliceOrientationIso k (Finset.map_subset_map.2 h)).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
        (𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf h)).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I.map f) → E α))))).obj
          (𝒜.regZeroSetOrientationSheaf k (I.map f))) =
    ((𝒜.relabel f hf).regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜.relabel f hf).regZeroSetSliceFootprint h))).map
        (𝒜.regZeroSetRelabelTwistedOrientationIso f hf k I).inv := by
  have hσ :=
    Representation.sheafCompose_map_pre_orientationPiFinsetMap_comp_sheafComposeIhomTensorIso_hom_eq
      ρ k (f := f) (Opens.grothendieckTopology (TopCat.of ((𝒜.relabel f hf).regZeroSetSlice h))) h
      ((Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal ((𝒜.relabel f hf).regZeroSetSlice h)))).obj
        ((𝒜.relabel f hf).regZeroSetOrientationSheaf k J))
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    regZeroSetRelabelTwistedOrientationIso_inv, regZeroSetRelabelTwistedOrientationIso_inv]
  exact Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport
    (𝒜.ofHom_subtypeVal_comp_regZeroSetRelabelHomeomorph f hf h).symm
    (𝒜.ofHom_regZeroSetSliceRelabelHomeomorph_comp_regZeroSetSliceFootprint f hf h)
    (𝒜.regZeroSetRelabelOrientationIso f hf k J).symm
    (𝒜.regZeroSetRelabelOrientationIso f hf k I).symm
    _ _ _ _ _ _ _
    (𝒜.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetRelabelOrientationIso
      f hf k h) hσ

end TauCeti.ImplicitAtlasWithBoundary

end
