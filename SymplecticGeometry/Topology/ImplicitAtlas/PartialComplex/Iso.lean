/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Shrinking

/-!
# The partial virtual complexes along an isomorphism of atlases

Let `Φ : 𝒜.Iso 𝒜'` be an isomorphism of implicit atlases (`TauCeti.ImplicitAtlas.Core.Iso`) on the
same space `X` whose isomorphisms of isotropy groups and of obstruction spaces are identities.
This file gives the isomorphism of K-presheaves `R^𝒜_IJ ≅ R^{𝒜'}_IJ`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso`) whose two maps are the maps of partial
virtual complexes (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`) of the
shrinkings given by `Φ` and by its inverse (`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`), with its
behaviour under identities, composites and inverses, and its components on chains
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexIso_hom_app_f`).

For two atlases `𝒜 = 𝒜₀` that are equal only as propositions, an `eqToIso` between their partial
virtual complexes has components that say nothing about chains; the isomorphism along the
identity isomorphism `TauCeti.ImplicitAtlas.Core.Iso.ofEq` does. This is how an implicit atlas `𝒜`
and the same atlas seen as an implicit atlas with empty boundary, `𝒜.toImplicitAtlasWithBoundary`,
are compared: Tau Ceti's `TauCeti.ImplicitAtlas.toCore_toImplicitAtlasWithBoundary` says that they
have the same core, and holds by `rfl` only inside Tau Ceti. For the boundary atlas
`𝒜.boundaryAtlas` of an atlas with boundary, of virtual dimension `d - 1`, this compares the
partial virtual complex that Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex` pushes forward to `X` with the
partial virtual complex of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`, the target of the slice
maps of atlases with boundary.

The construction follows `TauCeti.ImplicitAtlas.Core.virtualComplexIso`, which does the same for
the virtual cochain complexes.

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
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {T'' : Finset A → Type u} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X}

variable (Φ : 𝒜.Iso 𝒜') (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
  (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _) (k : Type u) [CommRing k] (d : ℤ)

/-- **The isomorphism of partial virtual complexes along an isomorphism of atlases**
`R^𝒜_IJ ≅ R^{𝒜'}_IJ` of K-presheaves on `X`, for `I ⊆ J ⊆ B` and an isomorphism `Φ : 𝒜.Iso 𝒜'`
whose isomorphisms of isotropy groups and of obstruction spaces are identities: its two maps are
the maps of partial virtual complexes of the shrinkings given by `Φ` and by its inverse
(`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`). Both complexes are formed with the same virtual
dimension `d`. -/
def partialVirtualComplexIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ≅ 𝒜'.partialVirtualComplex k d I hJB where
  hom := (Shrinking.ofIso Φ hg hE).partialVirtualComplexHom k d I hJB
  inv := (Shrinking.ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
    (Iso.symm_obstructionEquiv_eq_refl hE)).partialVirtualComplexHom k d I hJB
  hom_inv_id := by
    rw [← Shrinking.trans_partialVirtualComplexHom, Shrinking.ofIso_trans_ofIso_symm,
      Shrinking.refl_partialVirtualComplexHom]
  inv_hom_id := by
    rw [← Shrinking.trans_partialVirtualComplexHom, Shrinking.ofIso_symm_trans_ofIso,
      Shrinking.refl_partialVirtualComplexHom]

variable {Φ hg hE k d}

/-- The forward map of the isomorphism of partial virtual complexes along `Φ` is the map of the
shrinking given by `Φ`. -/
theorem partialVirtualComplexIso_hom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (partialVirtualComplexIso Φ hg hE k d I hJB).hom =
      (Shrinking.ofIso Φ hg hE).partialVirtualComplexHom k d I hJB :=
  (rfl)

/-- The inverse map of the isomorphism of partial virtual complexes along `Φ` is the map of the
shrinking given by the inverse of `Φ`. -/
theorem partialVirtualComplexIso_inv (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (partialVirtualComplexIso Φ hg hE k d I hJB).inv =
      (Shrinking.ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
        (Iso.symm_obstructionEquiv_eq_refl hE)).partialVirtualComplexHom k d I hJB :=
  (rfl)

variable (𝒜 k d) in
/-- The isomorphism of partial virtual complexes along the identity isomorphism of atlases is the
identity. -/
@[simp]
theorem partialVirtualComplexIso_refl (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexIso (Iso.refl 𝒜) (Iso.refl_groupEquiv 𝒜)
      (Iso.refl_obstructionEquiv 𝒜) k d I hJB = CategoryTheory.Iso.refl _ := by
  ext1
  rw [partialVirtualComplexIso_hom, Shrinking.ofIso_refl, Shrinking.refl_partialVirtualComplexHom,
    CategoryTheory.Iso.refl_hom]

/-- The isomorphism of partial virtual complexes along a composite of isomorphisms of atlases is
the composite of their isomorphisms. -/
theorem partialVirtualComplexIso_trans (Ψ : 𝒜'.Iso 𝒜'')
    (hΨg : ∀ α, Ψ.groupEquiv α = MulEquiv.refl _)
    (hΨE : ∀ α, Ψ.obstructionEquiv α = LinearEquiv.refl ℝ _) (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    partialVirtualComplexIso (Φ.trans Ψ) (Iso.trans_groupEquiv_eq_refl hg hΨg)
        (Iso.trans_obstructionEquiv_eq_refl hE hΨE) k d I hJB =
      partialVirtualComplexIso Φ hg hE k d I hJB ≪≫
        partialVirtualComplexIso Ψ hΨg hΨE k d I hJB := by
  ext1
  rw [partialVirtualComplexIso_hom, Shrinking.ofIso_trans,
    Shrinking.trans_partialVirtualComplexHom, CategoryTheory.Iso.trans_hom,
    partialVirtualComplexIso_hom, partialVirtualComplexIso_hom]

/-- The isomorphism of partial virtual complexes along the inverse of an isomorphism of atlases is
the inverse of its isomorphism. -/
theorem partialVirtualComplexIso_symm (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
        (Iso.symm_obstructionEquiv_eq_refl hE) k d I hJB =
      (partialVirtualComplexIso Φ hg hE k d I hJB).symm := by
  ext1
  rw [partialVirtualComplexIso_hom, CategoryTheory.Iso.symm_hom, partialVirtualComplexIso_inv]

/-- **The isomorphism of partial virtual complexes along `Φ` on chains.** On a compact set
`K ⊆ X`, in the cochain degree `q = d + m_B - i`, `m_B = dim E_B`, the isomorphism along `Φ` is
the composite of the identification of the term of degree `q` of `R^𝒜_IJ(K)` with the invariant
chains of dimension `i` of `(D^𝒜, D^𝒜 ∖ Z_K)`, the map that the map of deformation pairs of the
shrinking given by `Φ` induces on them, and the identification of the invariant chains of
dimension `i` of `(D^{𝒜'}, D^{𝒜'} ∖ Z_K)` with the term of degree `q` of `R^{𝒜'}_IJ(K)`. There is
no sign. -/
theorem partialVirtualComplexIso_hom_app_f (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f i = q) :
    ((partialVirtualComplexIso Φ hg hE k d I hJB).hom.app K).f q =
      ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          (𝒜.deformationPairFunctor I hJB K.unop))).extendXIso _ hq).hom ≫
        (lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          (((Shrinking.ofIso Φ hg hE).deformationPairHom I hJB).app K))).f i ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          (𝒜'.deformationPairFunctor I hJB K.unop))).extendXIso _ hq).inv := by
  rw [partialVirtualComplexIso_hom]
  exact Shrinking.partialVirtualComplexHom_app_f _ I hJB K hq

end TauCeti.ImplicitAtlas.Core

end
