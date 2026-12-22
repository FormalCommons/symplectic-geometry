/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.FunLeft

/-!
# Translation of functions on basis vectors, and the lift to `G → V`

Tau Ceti's `Representation.funLeft ρ X` is the representation of a group `G` on functions
`X → A` given by `(g • φ) x = ρ g (φ (g⁻¹ • x))`. This file computes it on the functions
`Pi.single x a` that are supported at one point: `Representation.funLeft_single` says that
`g` sends `Pi.single x a` to `Pi.single (g • x) (ρ g a)`.

For the trivial representation of a finite group `G` on a module `V` and the action of `G` on
itself by left multiplication, `(Representation.trivial k G V).funLeft G` is the representation
`V ⊗ k[G]` on `G → V`, `(γ • f) δ = f (γ⁻¹ * δ)`. It extends Mathlib's
`TannakaDuality.FiniteGroup.leftRegular` from `G → k` to `G → V`. There
`Representation.funLeft_single` reads `γ • Pi.single δ v = Pi.single (γ * δ) v`.

For a representation `σ` of a finite group `G` on `W` and a linear map `L : V → W`,
`Representation.funLeftLift σ L : (G → V) →ₗ[k] W` is `f ↦ ∑ g, σ g (L (f g))`. It extends `L`
along `v ↦ Pi.single 1 v` (`Representation.funLeftLift_single_one`) and intertwines the
representation `V ⊗ k[G]` with `σ` (`Representation.isIntertwiningMap_funLeftLift`), and it is
the only such map: an intertwining map `F` is the lift of `v ↦ F (Pi.single 1 v)`
(`Representation.funLeftLift_comp_single`). So it is the lift of `L` through the representation
induced from the trivial subgroup. Mathlib's
`Representation.freeLift` is the same sum on the free representation `α →₀ G →₀ k`, which needs
`V` to be free on `α`; here `V` is any module and the domain is the functions `G → V`. The proof
of `Representation.funLeftLift_funLeft`, by the change of variable `h ↦ g⁻¹ * h`, follows a step of
the proof of Tau Ceti's `Representation.id_mem_range_norm_linHom_of_ker_norm_le`, which defines
the same sum there for a submodule `W` of `V` and keeps it local to that proof.
-/

public section

namespace Representation

variable {k G A : Type*} [Semiring k] [Group G] [AddCommMonoid A] [Module k A]
variable (ρ : Representation k G A) {X : Type*} [MulAction G X] [DecidableEq X]

/-- The translation representation `Representation.funLeft ρ X` sends the function supported at
`x` with value `a` to the function supported at `g • x` with value `ρ g a`. -/
@[simp]
theorem funLeft_single (g : G) (x : X) (a : A) :
    ρ.funLeft X g (Pi.single x a) = Pi.single (g • x) (ρ g a) := by
  ext y
  rcases eq_or_ne y (g • x) with rfl | hy
  · simp
  · have hy' : g⁻¹ • y ≠ x := fun h ↦ hy (by rw [← h, smul_inv_smul])
    simp [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy']

section Lift

variable {k G V W : Type*} [Semiring k] [Group G] [Finite G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] (σ : Representation k G W)

/-- The extension of a linear map `L : V → W` into a representation `σ` of a finite group `G` to
the representation `V ⊗ k[G]` on `G → V`: the linear map `f ↦ ∑ g, σ g (L (f g))`. It
intertwines the translation `(Representation.trivial k G V).funLeft G` with `σ`
(`Representation.isIntertwiningMap_funLeftLift`), and it extends `L` along
`v ↦ Pi.single 1 v` (`Representation.funLeftLift_single_one`). -/
noncomputable def funLeftLift (L : V →ₗ[k] W) : (G → V) →ₗ[k] W where
  toFun f := ∑ᶠ g, σ g (L (f g))
  map_add' f f' := by
    simp only [Pi.add_apply, map_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  map_smul' t f := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact (smul_finsum' t (Set.toFinite _)).symm

theorem funLeftLift_apply (L : V →ₗ[k] W) (f : G → V) :
    σ.funLeftLift L f = ∑ᶠ g, σ g (L (f g)) :=
  (rfl)

/-- `Representation.funLeftLift` as a sum over the elements of the group. -/
theorem funLeftLift_apply_eq_sum [Fintype G] (L : V →ₗ[k] W) (f : G → V) :
    σ.funLeftLift L f = ∑ g, σ g (L (f g)) := by
  rw [funLeftLift_apply, finsum_eq_sum_of_fintype]

/-- On the function supported at the identity with value `v`, `Representation.funLeftLift σ L`
is `L v`. -/
@[simp]
theorem funLeftLift_single_one [DecidableEq G] (L : V →ₗ[k] W) (v : V) :
    σ.funLeftLift L (Pi.single 1 v) = L v := by
  rw [funLeftLift_apply, finsum_eq_single _ 1 fun g hg ↦ by
    rw [Pi.single_eq_of_ne hg, map_zero, map_zero], Pi.single_eq_same, map_one,
    one_apply_eq_self]

/-- `Representation.funLeftLift σ L` carries the translation of `f` by `g` to `σ g` applied to
its value at `f`. -/
theorem funLeftLift_funLeft (L : V →ₗ[k] W) (g : G) (f : G → V) :
    σ.funLeftLift L ((trivial k G V).funLeft G g f) = σ g (σ.funLeftLift L f) := by
  have := Fintype.ofFinite G
  simp only [funLeftLift_apply_eq_sum, funLeft_trivial_apply, map_sum, ← mul_apply_eq_comp,
    ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp

/-- `Representation.funLeftLift σ L` intertwines the representation `V ⊗ k[G]` on `G → V` with
`σ`. -/
theorem isIntertwiningMap_funLeftLift (L : V →ₗ[k] W) :
    ((trivial k G V).funLeft G).IsIntertwiningMap σ (σ.funLeftLift L) :=
  ⟨σ.funLeftLift_funLeft L⟩

/-- A linear map `F : (G → V) → W` that intertwines the representation `V ⊗ k[G]` on `G → V`
with `σ` is `Representation.funLeftLift σ` of its restriction `v ↦ F (Pi.single 1 v)`: the
intertwining maps that extend a given `L` along `v ↦ Pi.single 1 v` are unique. -/
theorem funLeftLift_comp_single [DecidableEq G] (F : (G → V) →ₗ[k] W)
    (hF : ((trivial k G V).funLeft G).IsIntertwiningMap σ F) :
    σ.funLeftLift (F ∘ₗ LinearMap.single k (fun _ ↦ V) 1) = F := by
  have := Fintype.ofFinite G
  refine LinearMap.ext fun f ↦ ?_
  conv_rhs => rw [← Finset.univ_sum_single f]
  simp only [funLeftLift_apply_eq_sum, LinearMap.comp_apply, LinearMap.coe_single, map_sum,
    ← hF.isIntertwining, funLeft_single, smul_eq_mul, mul_one, trivial_apply]

end Lift

end Representation

end
