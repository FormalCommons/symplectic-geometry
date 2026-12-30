/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant

/-!
# The transport of orientation sheaves along a homeomorphism, composed with a local homeomorphism

For a homeomorphism `φ : M ≃ₜ N` and local homeomorphisms `ψ : N → P`, `ψ' : M → P` with
`ψ ∘ φ = ψ'`, this file compares the transport `orientationSheafPullbackIsoOfFinrankEq` along `φ`,
after `φ^*` of the isomorphism `orientationSheafPullbackIsoOfIsLocalHomeomorph` of `ψ`, with the
isomorphism of `ψ'`.

## Main results

* `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq_comp_of_eq`: the two agree, through
  the identification `φ^* ψ^* ≅ ψ'^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`.

The proof unfolds the transport (`orientationSheafPullbackIsoOfFinrankEq_def`) and applies
`orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq` and
`orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom`.
-/

public section

noncomputable section

open CategoryTheory TopCat

universe u

namespace SymplecticGeometry

/-- **The transport along a homeomorphism after the isomorphism of a local homeomorphism.** Let
`φ : M ≃ₜ N` be a homeomorphism and `ψ : N → P`, `ψ' : M → P` local homeomorphisms with
`ψ ∘ φ = ψ'`, the spaces charted with corners on the same `E`, with models `I₁`, `I₂` and `I'`.
Then `φ^*` of the isomorphism `ψ^* 𝔬_P ≅ 𝔬_N` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`,
followed by the transport `φ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfFinrankEq`, is the
identification `φ^* ψ^* ≅ ψ'^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the isomorphism
`ψ'^* 𝔬_P ≅ 𝔬_M`. -/
theorem orientationSheafPullbackIsoOfFinrankEq_comp_of_eq (k : Type u) [Ring k] {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [T2Space M] [T2Space N]
    [T2Space P] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₁ H₂ H' : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H']
    (I₁ : ModelWithCorners ℝ E H₁) (I₂ : ModelWithCorners ℝ E H₂)
    (I' : ModelWithCorners ℝ E H') [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H' P]
    (φ : M ≃ₜ N) (ψ : C(N, P)) (ψ' : C(M, P)) (hψ : IsLocalHomeomorph ψ)
    (hψ' : IsLocalHomeomorph ψ') (hw : ∀ x, ψ (φ x) = ψ' x) :
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ.toContinuousMap)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I' ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ rfl φ).hom =
    (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φ.toContinuousMap) (g := ofHom ψ)
        (h := ofHom ψ') (by ext x; exact hw x)).hom.app (orientationSheaf k P I') ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ I' ψ' hψ').hom := by
  -- the charts of `N` pulled back to `M`
  let c : ChartedSpace H₂ M := φ.symm.chartedSpace
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₂ I₂ I'
    φ.toContinuousMap ψ ψ' φ.isLocalHomeomorph hψ hψ' (ContinuousMap.ext hw)
  rw [Iso.comp_inv_eq, Category.assoc] at hc
  rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom, reassoc_of% hc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom]
  exact (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ rfl).symm

end SymplecticGeometry

end
