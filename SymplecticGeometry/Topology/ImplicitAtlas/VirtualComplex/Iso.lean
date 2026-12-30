/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Shrinking

/-!
# The virtual cochain complexes along an isomorphism of atlases

Let `Φ : 𝒜.Iso 𝒜'` be an isomorphism of implicit atlases on the same space `X`
(`TauCeti.ImplicitAtlas.Core.Iso`), with the same isotropy groups and obstruction spaces, whose
isomorphisms of isotropy groups and of obstruction spaces are identities. Then `Φ` and its
inverse are shrinkings (`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`), and their maps of virtual
cochain complexes (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`) are inverse
isomorphisms of K-presheaves `C_vir^𝒜(−; B) ≅ C_vir^{𝒜'}(−; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexIso`), by the functoriality of the shrinking maps
(`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking_refl`,
`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking_trans`) and of `Shrinking.ofIso`.

The isomorphism restricts to the map of the top partial complexes `R_BB`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexIso_hom`), is the identity
for `Iso.refl` (`TauCeti.ImplicitAtlas.Core.virtualComplexIso_refl`), the composite for
`Iso.trans` (`TauCeti.ImplicitAtlas.Core.virtualComplexIso_trans`), and the inverse for
`Iso.symm` (`TauCeti.ImplicitAtlas.Core.virtualComplexIso_symm`).

Isomorphisms with nontrivial isomorphisms of isotropy groups or of obstruction spaces, which
change the coefficient lines and the group actions, are not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complexes) and Section 5.2 [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory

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
  (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The isomorphism of virtual cochain complexes along an isomorphism of atlases**
`C_vir^𝒜(−; B) ≅ C_vir^{𝒜'}(−; B)` of K-presheaves on `X`, for an isomorphism `Φ : 𝒜.Iso 𝒜'`
whose isomorphisms of isotropy groups and of obstruction spaces are identities, and a finite set
`B` of indices: the maps of virtual complexes of the shrinkings given by `Φ` and by its inverse
(`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`). Both complexes are formed with the same virtual
dimension `d`. -/
def virtualComplexIso (B : Finset A) :
    𝒜.virtualComplex k hΓ d B ≅ 𝒜'.virtualComplex k hΓ d B where
  hom := virtualComplexShrinking (Shrinking.ofIso Φ hg hE) k hΓ d B
  inv := virtualComplexShrinking (Shrinking.ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
    (Iso.symm_obstructionEquiv_eq_refl hE)) k hΓ d B
  hom_inv_id := by
    rw [← virtualComplexShrinking_trans, Shrinking.ofIso_trans_ofIso_symm,
      virtualComplexShrinking_refl]
  inv_hom_id := by
    rw [← virtualComplexShrinking_trans]
    have h := Shrinking.ofIso_trans_ofIso_symm Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
      (Iso.symm_obstructionEquiv_eq_refl hE)
    -- `Φ.symm.symm` is `Φ` up to the proofs carried by `ofIso`.
    simp only [Iso.symm_symm] at h
    rw [h, virtualComplexShrinking_refl]

variable {Φ hg hE k hΓ d}

/-- The forward map of the isomorphism of virtual cochain complexes along `Φ` is the map of the
shrinking given by `Φ`. -/
theorem virtualComplexIso_hom (B : Finset A) :
    (virtualComplexIso Φ hg hE k hΓ d B).hom =
      virtualComplexShrinking (Shrinking.ofIso Φ hg hE) k hΓ d B :=
  (rfl)

/-- The inverse map of the isomorphism of virtual cochain complexes along `Φ` is the map of the
shrinking given by the inverse of `Φ`. -/
theorem virtualComplexIso_inv (B : Finset A) :
    (virtualComplexIso Φ hg hE k hΓ d B).inv =
      virtualComplexShrinking (Shrinking.ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
        (Iso.symm_obstructionEquiv_eq_refl hE)) k hΓ d B :=
  (rfl)

/-- **The isomorphism of virtual cochain complexes along `Φ` restricts to the map of the top
partial complexes**: on the summand `R^𝒜_BB` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`),
it is the map of partial virtual complexes `R^𝒜_BB ⟶ R^{𝒜'}_BB` of the shrinking given by `Φ`,
followed by the summand `R^{𝒜'}_BB` of `C_vir^{𝒜'}(−; B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexIso_hom (B : Finset A) :
    𝒜.virtualComplexTopι k hΓ d B ≫ (virtualComplexIso Φ hg hE k hΓ d B).hom =
      (Shrinking.ofIso Φ hg hE).partialVirtualComplexHom k d B (subset_refl B) ≫
        𝒜'.virtualComplexTopι k hΓ d B := by
  rw [virtualComplexIso_hom]
  exact virtualComplexTopι_comp_virtualComplexShrinking _ B

/-- The inverse of the isomorphism of virtual cochain complexes along `Φ` restricts on the
summand `R^{𝒜'}_BB` to the map of partial virtual complexes of the shrinking given by the
inverse of `Φ`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexIso_inv (B : Finset A) :
    𝒜'.virtualComplexTopι k hΓ d B ≫ (virtualComplexIso Φ hg hE k hΓ d B).inv =
      (Shrinking.ofIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
          (Iso.symm_obstructionEquiv_eq_refl hE)).partialVirtualComplexHom k d B
          (subset_refl B) ≫
        𝒜.virtualComplexTopι k hΓ d B := by
  rw [virtualComplexIso_inv]
  exact virtualComplexTopι_comp_virtualComplexShrinking _ B

variable (𝒜 k hΓ d) in
/-- The isomorphism of virtual cochain complexes along the identity isomorphism of atlases is
the identity. -/
@[simp]
theorem virtualComplexIso_refl (B : Finset A) :
    virtualComplexIso (Iso.refl 𝒜) (Iso.refl_groupEquiv 𝒜)
      (Iso.refl_obstructionEquiv 𝒜) k hΓ d B = CategoryTheory.Iso.refl _ := by
  ext1
  rw [virtualComplexIso_hom, Shrinking.ofIso_refl, virtualComplexShrinking_refl,
    CategoryTheory.Iso.refl_hom]

/-- The isomorphism of virtual cochain complexes along a composite of isomorphisms of atlases is
the composite of their isomorphisms. -/
theorem virtualComplexIso_trans (Ψ : 𝒜'.Iso 𝒜'')
    (hΨg : ∀ α, Ψ.groupEquiv α = MulEquiv.refl _)
    (hΨE : ∀ α, Ψ.obstructionEquiv α = LinearEquiv.refl ℝ _) (B : Finset A) :
    virtualComplexIso (Φ.trans Ψ) (Iso.trans_groupEquiv_eq_refl hg hΨg)
        (Iso.trans_obstructionEquiv_eq_refl hE hΨE) k hΓ d B =
      virtualComplexIso Φ hg hE k hΓ d B ≪≫ virtualComplexIso Ψ hΨg hΨE k hΓ d B := by
  ext1
  rw [virtualComplexIso_hom, Shrinking.ofIso_trans, virtualComplexShrinking_trans,
    CategoryTheory.Iso.trans_hom, virtualComplexIso_hom, virtualComplexIso_hom]

/-- The isomorphism of virtual cochain complexes along the inverse of an isomorphism of atlases
is the inverse of its isomorphism. -/
theorem virtualComplexIso_symm (B : Finset A) :
    virtualComplexIso Φ.symm (Iso.symm_groupEquiv_eq_refl hg)
        (Iso.symm_obstructionEquiv_eq_refl hE) k hΓ d B =
      (virtualComplexIso Φ hg hE k hΓ d B).symm := by
  ext1
  rw [virtualComplexIso_hom, CategoryTheory.Iso.symm_hom, virtualComplexIso_inv]

end TauCeti.ImplicitAtlas.Core

end
