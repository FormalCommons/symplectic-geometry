/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Shrinking

/-!
# The partial virtual complexes of equal atlases

Let `𝒜 = 𝒜₀` be two implicit atlases (`TauCeti.ImplicitAtlas.Core`) on the same space `X` with the
same thickenings, equal only propositionally. Their partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) are then equal, but an `eqToIso` between them
has components that say nothing about chains. This file gives instead the isomorphism of
K-presheaves `R^𝒜_IJ ≅ R^{𝒜₀}_IJ`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexIsoOfEq`) whose two maps are the maps of partial
virtual complexes (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`) of the
shrinkings given by the identity isomorphisms of atlases `TauCeti.ImplicitAtlas.Core.Iso.ofEq`
(`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`). Its embedding of deformation spaces keeps every
point `(e, t, x)`, so in each cochain degree the isomorphism is the map of invariant relative
chains induced by the identity of the common ambient space of the deformation spaces
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexIsoOfEq_hom_app_f`).

This is how an implicit atlas `𝒜` and the same atlas seen as an implicit atlas with empty
boundary, `𝒜.toImplicitAtlasWithBoundary`, are compared: Tau Ceti's
`TauCeti.ImplicitAtlas.toCore_toImplicitAtlasWithBoundary` says that they have the same core, and
holds by `rfl` only inside Tau Ceti. For the boundary atlas `𝒜.boundaryAtlas` of an atlas with
boundary, of virtual dimension `d - 1`, this compares the partial virtual complex that Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex` pushes forward to `X` with the
partial virtual complex of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`, the target of the slice
maps of atlases with boundary.

The construction follows `TauCeti.ImplicitAtlas.Core.virtualComplexIso`, which does the same for
the virtual cochain complexes along any isomorphism of atlases whose isomorphisms of groups and
of obstruction spaces are identities.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the partial
  virtual complexes) [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 𝒜₀ : ImplicitAtlas.Core Γ E ρ T act X}

variable (k : Type u) [CommRing k] (d : ℤ)

/-- The shrinking given by the identity isomorphism of equal atlases, followed by that of the
reverse equality, is the identity shrinking. -/
private theorem ofIso_ofEq_trans_ofIso_ofEq (h : 𝒜 = 𝒜₀) :
    (Shrinking.ofIso (Iso.ofEq h) (Iso.ofEq_groupEquiv h) (Iso.ofEq_obstructionEquiv h)).trans
        (Shrinking.ofIso (Iso.ofEq h.symm) (Iso.ofEq_groupEquiv h.symm)
          (Iso.ofEq_obstructionEquiv h.symm)) =
      Shrinking.refl 𝒜 := by
  ext I x
  simp

/-- **The isomorphism of partial virtual complexes of equal atlases** `R^𝒜_IJ ≅ R^{𝒜₀}_IJ`, an
isomorphism of K-presheaves on `X` for `I ⊆ J ⊆ B` and an equality `𝒜 = 𝒜₀` of implicit atlases
with the same thickenings: its two maps are the maps of partial virtual complexes of the
shrinkings given by the identity isomorphisms `Iso.ofEq h` and `Iso.ofEq h.symm`. Both complexes
are formed with the same virtual dimension `d`. -/
def partialVirtualComplexIsoOfEq (h : 𝒜 = 𝒜₀) (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ≅ 𝒜₀.partialVirtualComplex k d I hJB where
  hom := (Shrinking.ofIso (Iso.ofEq h) (Iso.ofEq_groupEquiv h)
    (Iso.ofEq_obstructionEquiv h)).partialVirtualComplexHom k d I hJB
  inv := (Shrinking.ofIso (Iso.ofEq h.symm) (Iso.ofEq_groupEquiv h.symm)
    (Iso.ofEq_obstructionEquiv h.symm)).partialVirtualComplexHom k d I hJB
  hom_inv_id := by
    rw [← Shrinking.trans_partialVirtualComplexHom, ofIso_ofEq_trans_ofIso_ofEq,
      Shrinking.refl_partialVirtualComplexHom]
  inv_hom_id := by
    rw [← Shrinking.trans_partialVirtualComplexHom, ofIso_ofEq_trans_ofIso_ofEq,
      Shrinking.refl_partialVirtualComplexHom]

variable {k d}

/-- The forward map of the isomorphism of partial virtual complexes of equal atlases is the map of
the shrinking given by the identity isomorphism `Iso.ofEq h`. -/
theorem partialVirtualComplexIsoOfEq_hom (h : 𝒜 = 𝒜₀) (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (partialVirtualComplexIsoOfEq k d h I hJB).hom =
      (Shrinking.ofIso (Iso.ofEq h) (Iso.ofEq_groupEquiv h)
        (Iso.ofEq_obstructionEquiv h)).partialVirtualComplexHom k d I hJB :=
  (rfl)

/-- The inverse of the isomorphism of partial virtual complexes along `h : 𝒜 = 𝒜₀` is the
forward map of the isomorphism along `h.symm`. -/
theorem partialVirtualComplexIsoOfEq_inv (h : 𝒜 = 𝒜₀) (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (partialVirtualComplexIsoOfEq k d h I hJB).inv =
      (partialVirtualComplexIsoOfEq k d h.symm I hJB).hom :=
  (rfl)

/-- The isomorphism of partial virtual complexes along `h : 𝒜 = 𝒜₀`, inverted, is the isomorphism
along `h.symm`. -/
@[simp]
theorem partialVirtualComplexIsoOfEq_symm (h : 𝒜 = 𝒜₀) (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (partialVirtualComplexIsoOfEq k d h I hJB).symm =
      partialVirtualComplexIsoOfEq k d h.symm I hJB :=
  (rfl)

variable (𝒜 k d) in
/-- The isomorphism of partial virtual complexes along `rfl : 𝒜 = 𝒜` is the identity. -/
@[simp]
theorem partialVirtualComplexIsoOfEq_rfl (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexIsoOfEq k d (rfl : 𝒜 = 𝒜) I hJB = CategoryTheory.Iso.refl _ := by
  ext : 1
  rw [partialVirtualComplexIsoOfEq_hom, CategoryTheory.Iso.refl_hom]
  simp only [Iso.ofEq_rfl, Shrinking.ofIso_refl, Shrinking.refl_partialVirtualComplexHom]

/-- **The isomorphism of partial virtual complexes of equal atlases on chains.** On a compact set
`K ⊆ X`, in the cochain degree `q = d + m_B - i`, `m_B = dim E_B`, the isomorphism along
`h : 𝒜 = 𝒜₀` is the composite of the identification of the term of degree `q` of `R^𝒜_IJ(K)` with
the invariant chains of dimension `i` of `(D^𝒜, D^𝒜 ∖ Z_K)`, the map that the map of deformation
pairs of the shrinking given by `Iso.ofEq h` induces on them, and the identification of the
invariant chains of dimension `i` of `(D^{𝒜₀}, D^{𝒜₀} ∖ Z_K)` with the term of degree `q` of
`R^{𝒜₀}_IJ(K)`. That map of pairs keeps every point of the ambient space
(`TauCeti.ImplicitAtlas.Core.Shrinking.deformationPairHom_app_app_fst_apply`, with
`TauCeti.ImplicitAtlas.Core.Shrinking.val_deformationEmbedding_apply`). There is no sign. -/
theorem partialVirtualComplexIsoOfEq_hom_app_f (h : 𝒜 = 𝒜₀) (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q) :
    ((partialVirtualComplexIsoOfEq k d h I hJB).hom.app K).f q =
      ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          (𝒜.deformationPairFunctor I hJB K.unop))).extendXIso _ hq).hom ≫
        (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          (((Shrinking.ofIso (Iso.ofEq h) (Iso.ofEq_groupEquiv h)
            (Iso.ofEq_obstructionEquiv h)).deformationPairHom I hJB).app K))).f i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          (𝒜₀.deformationPairFunctor I hJB K.unop))).extendXIso _ hq).inv := by
  rw [partialVirtualComplexIsoOfEq_hom, Shrinking.partialVirtualComplexHom_app,
    invariantChainsFunctor_map]
  -- The deformation pairs of `K` are the values of the K-presheaf of deformation pairs by
  -- definition (`deformationPairPresheaf_obj`), which `rw` cannot use inside `extendXIso`.
  exact HomologicalComplex.extendMap_f _ _ hq

end TauCeti.ImplicitAtlas.Core

end
