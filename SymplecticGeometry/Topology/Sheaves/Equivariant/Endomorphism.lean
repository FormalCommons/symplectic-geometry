/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Endomorphism

/-!
# Equivariant endomorphisms of a locally constant sheaf of rank one

Let a monoid `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, and let `F`
be a sheaf of modules over a commutative ring `k` on `Y`, locally constant with value `k`, with
an equivariant structure `e`. Every endomorphism `φ` of `F` is multiplication by its coefficient
function, a locally constant function `c : Y → k`
(`CategoryTheory.Sheaf.IsLocallyConstantIn.coeff`). If `φ` is equivariant from `e` to `e`, then
`c` is invariant: `c (ρ g y) = c y`.

On the stalks, `φ` is multiplication by `c y` at `y` and by `c (ρ g y)` at `ρ g y`, and it
commutes with the `k`-linear isomorphism `F_y ≅ F_{ρ g y}` of `g`
(`EquivariantStructure.stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff`). Applied to the
preimage of a generator of the free rank-one module `F_{ρ g y}`, this gives `c y = c (ρ g y)`.

## Main results

* `SymplecticGeometry.EquivariantStructure.IsHom.coeff_apply`: the coefficient function of an
  equivariant endomorphism is invariant under the action.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F : Y.Sheaf (ModuleCat.{u} k)} {e : EquivariantStructure ρ F} {φ : F ⟶ F}

/-- **The coefficient function of an equivariant endomorphism is invariant.** For a sheaf `F`
locally constant with value `k` and an endomorphism `φ` of `F` that is equivariant from an
equivariant structure of `F` to itself, the coefficient function of `φ` takes the same value at
`ρ g y` as at `y`. -/
theorem IsHom.coeff_apply (hφ : IsHom e e φ)
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology Y)
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure) (g : G) (y : Y) :
    hF.coeff φ (ρ g y) = hF.coeff φ y := by
  -- the stalk maps of `φ` at `y` and at `x'` are multiplication by `c y` and `c x'`; a
  -- `k`-linear isomorphism of stalks that intertwines them, applied to the preimage of a
  -- generator of the stalk at `x'`, forces `c y = c x'`
  have key (x' : Y) (ψ : F.presheaf.stalk y ≅ F.presheaf.stalk x')
      (h : (Presheaf.stalkFunctor (ModuleCat k) y).map φ.hom ≫ ψ.hom =
        ψ.hom ≫ (Presheaf.stalkFunctor (ModuleCat k) x').map φ.hom) :
      hF.coeff φ x' = hF.coeff φ y := by
    obtain ⟨u⟩ := hF.nonempty_stalk_linearEquiv x'
    have hψ (v : F.presheaf.stalk x') : ψ.hom.hom (ψ.inv.hom v) = v := by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
    have h1 := congrArg (fun f ↦ u (f.hom (ψ.inv.hom (u.symm 1)))) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [hF.stalkFunctor_map_apply_eq_coeff_smul, map_smul, hψ,
      hF.stalkFunctor_map_apply_eq_coeff_smul, map_smul, map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    exact h1.symm
  exact key _ _ ((stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff φ g y).1
    (congrArg _ (hφ.comm g)))

end EquivariantStructure

end SymplecticGeometry

end
