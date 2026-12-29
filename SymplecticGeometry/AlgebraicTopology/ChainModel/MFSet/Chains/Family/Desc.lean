/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic

/-!
# Maps out of the chains of a family whose summands have one generator

Let `F` be a family over an MF-set `Y`. In many families, such as those over the standard
simplicial MF-set, the cell of every index is a standard simplex, and the orientation module of
its greatest stratum is free of rank one on the standard generator
(`SymplecticGeometry.PLCell.stdSimplexOrientationEquiv`). A map out of the chains of degree `n` is
then given by one value per generator, and two maps agree when they agree on the standard
generator of every summand. This file states both facts once, for any family, under hypotheses
that supply such a description of the summands:

* `SymplecticGeometry.MFSet.Family.intChainsDesc c f`: given a `ℤ`-linear coordinate
  `c g : (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ` on the summand of every generator `g` of degree
  `n` and a value `f g` in a module `M`, the `ℤ`-linear map out of the chains over `ℤ` of degree
  `n` that sends `z` in the summand of `g` to `c g z • f g`;
* `SymplecticGeometry.MFSet.Family.chainsDesc R c f`: the same out of the chains over a
  commutative ring `R`, to an `R`-module, sending `r ⊗ z` to `c g z • r • f g`;
* `SymplecticGeometry.MFSet.Family.chains_hom_ext_of_span_eq_top`: two morphisms out of the
  chains over `R` of degree `n` agree when they agree on `r ⊗ o g` for every generator `g` and
  every `r`, where `o g` spans the summand of `g` over `ℤ`.

The first two are the special cases of `SymplecticGeometry.MFSet.Family.intChainsLift` and
`SymplecticGeometry.MFSet.Family.chainsLift`, the maps out of the chains given by one linear map
per summand, for the maps `(c g).smulRight (f g)`, `z ↦ c g z • f g`.

For the standard simplices, `c g` is the inverse of `PLCell.stdSimplexOrientationEquiv ⊤` and
`o g` is `PLCell.stdSimplexOrientation ⊤`, which spans by
`SymplecticGeometry.PLCell.span_stdSimplexOrientation`.
-/

public section

namespace SymplecticGeometry

universe u v w

namespace MFSet

namespace Family

open scoped TensorProduct

variable {Y : MFSet.{u}} {F : Family.{u, v} Y} {n : ℕ}

section Int

variable {M : Type*} [AddCommMonoid M] [Module ℤ M]

/-- The `ℤ`-linear map out of the chains over `ℤ` of degree `n` of a family that is given by a
coordinate `c g` on the summand of every generator `g` and a value `f g`: it sends `z` in the
summand of `g` to `c g z • f g`
(`SymplecticGeometry.MFSet.Family.intChainsDesc_intChainsLof`). It is
`SymplecticGeometry.MFSet.Family.intChainsLift` of the maps `(c g).smulRight (f g)`. -/
noncomputable def intChainsDesc (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ)
    (f : F.Generator n → M) : F.intChains n →ₗ[ℤ] M :=
  intChainsLift fun g => (c g).smulRight (f g)

/-- `SymplecticGeometry.MFSet.Family.intChainsDesc` unfolded:
`SymplecticGeometry.MFSet.Family.intChainsLift` of the maps `z ↦ c g z • f g`. -/
theorem intChainsDesc_def (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ)
    (f : F.Generator n → M) :
    intChainsDesc c f = intChainsLift fun g => (c g).smulRight (f g) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.intChainsDesc c f` sends `z` in the summand of a generator
`g` to `c g z • f g`. -/
@[simp]
theorem intChainsDesc_intChainsLof
    (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ) (f : F.Generator n → M)
    (g : F.Generator n) (z : (Y.cell g.idx).orientation ⊤) :
    intChainsDesc c f (F.intChainsLof g z) = c g z • f g := by
  rw [intChainsDesc_def, intChainsLift_intChainsLof, LinearMap.smulRight_apply]

end Int

section Ring

variable (R : Type w) [CommRing R]

/-- The morphism out of the chains over `R` of degree `n` of a family to an `R`-module `M` that is
given by a coordinate `c g` on the summand of every generator `g` and a value `f g`: it sends
`r ⊗ z` in the summand of `g` to `c g z • r • f g`
(`SymplecticGeometry.MFSet.Family.chainsDesc_chainsLof_tmul`). It is
`SymplecticGeometry.MFSet.Family.chainsLift` of the maps `(c g).smulRight (f g)`, the extension
of scalars of `SymplecticGeometry.MFSet.Family.intChainsDesc`. -/
noncomputable def chainsDesc {M : ModuleCat.{max u v w} R}
    (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ) (f : F.Generator n → M) :
    (F.chains R).X n ⟶ M :=
  chainsLift R fun g => (c g).smulRight (f g)

/-- `SymplecticGeometry.MFSet.Family.chainsDesc` unfolded:
`SymplecticGeometry.MFSet.Family.chainsLift` of the maps `z ↦ c g z • f g`. -/
theorem chainsDesc_def {M : ModuleCat.{max u v w} R}
    (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ) (f : F.Generator n → M) :
    chainsDesc R c f = chainsLift R fun g => (c g).smulRight (f g) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.chainsDesc R c f` sends `r ⊗ z` in the summand of a
generator `g` to `c g z • r • f g`. -/
theorem chainsDesc_chainsLof_tmul {M : ModuleCat.{max u v w} R}
    (c : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] ℤ) (f : F.Generator n → M)
    (g : F.Generator n) (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    (chainsDesc R c f).hom (chainsLof R g (r ⊗ₜ z)) = c g z • r • f g := by
  rw [chainsDesc_def, chainsLift_chainsLof_tmul, LinearMap.smulRight_apply, smul_comm]

variable {R}

/-- Two morphisms out of the chains over `R` of degree `n` of a family agree when they agree on
`r ⊗ o g` in the summand of every generator `g`, for every `r`, where `o g` spans the summand of
`g` over `ℤ`. -/
theorem chains_hom_ext_of_span_eq_top {M : ModuleCat.{max u v w} R}
    {φ ψ : (F.chains R).X n ⟶ M} (o : ∀ g : F.Generator n, (Y.cell g.idx).orientation ⊤)
    (ho : ∀ g, Submodule.span ℤ {o g} = ⊤)
    (h : ∀ (g : F.Generator n) (r : R),
      φ.hom (chainsLof R g (r ⊗ₜ o g)) = ψ.hom (chainsLof R g (r ⊗ₜ o g))) :
    φ = ψ := by
  refine chains_hom_ext fun g => TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp (ho g ▸ Submodule.mem_top : z ∈ _)
  simp only [LinearMap.comp_apply, TensorProduct.tmul_smul, map_zsmul, h g r]

end Ring

end Family

end MFSet

end SymplecticGeometry

end
