/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External

/-!
# Splitting the orientation line of `E_J` along `I ⊆ J`

Let `ρ α` be real representations of groups `Γ α` on finite-dimensional normed spaces `E α`, and
write `E_I = ∏_(α ∈ I) E_α`, with the action `Representation.externalPi` of
`Γ_I = ∏_(α ∈ I) Γ_α`, for a finite set of indices `I`. For finite sets `I ⊆ J` and a
commutative ring `k`, this file identifies the orientation line `k ⊗ o(E_J)` with
`(k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`, equivariantly for `Γ_J`.

* `LinearEquiv.piFinsetSdiff`: the linear equivalence `E_J ≃ E_I × E_(J∖I)` that takes the
  restrictions of a family to `I` and to `J ∖ I`, with inverse the gluing of the two families.
  Tau Ceti's `LinearEquiv.piFinsetUnion` glues over `I ∪ (J ∖ I)`, a finite set equal to `J`
  but not by definition, so the splitting is written for `J` directly.
* `Representation.det_externalPi_eq_mul`: the determinant of the action of `g ∈ Γ_J` on `E_J` is
  the product of those of its restrictions to `Γ_I` on `E_I` and to `Γ_(J∖I)` on `E_(J∖I)`.
* `Representation.orientationSplitting`: the splitting
  `k ⊗ o(E_J) ≃ (k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`, the scalar extension of the identification
  `LinearEquiv.orientationModuleEquiv` along `LinearEquiv.piFinsetSdiff`, followed by the inverse
  of the identification `TauCeti.baseChangeOrientationModuleCrossEquiv` induced by the cross
  product. It is an equivalence of representations of `Γ_J`, from the scalar extension of
  `Representation.orientation` of `E_J` to the tensor product of the representations of `Γ_J` on
  the two factors through the restrictions `Γ_J → Γ_I` and `Γ_J → Γ_(J∖I)`.

The equivariance holds because `g` acts on each orientation line by the sign of the determinant of
its action (`Representation.baseChange_orientation_eq_sign_det_smul`), and determinants multiply.
The proof of `Representation.det_externalPi_eq_mul` follows the step on determinants in Tau Ceti's
`TauCeti.ImplicitAtlas.localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.1
  (orientation lines) and Definition 4.1.3.
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct

universe w

namespace LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {I J : Finset ι}

/-- **The splitting of a family over `J` along `I ⊆ J`**: the linear equivalence
`(∀ i : J, M i) ≃ (∀ i : I, M i) × (∀ i : J ∖ I, M i)` that takes the restrictions to `I` and
to `J ∖ I` (`LinearEquiv.piFinsetSdiff_apply`). -/
def piFinsetSdiff (h : I ⊆ J) :
    (∀ i : J, M i) ≃ₗ[R] (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i where
  toFun x := (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x)
  invFun p j :=
    if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun j ↦ by by_cases hj : (j : ι) ∈ I <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.property]
    · simp [(Finset.mem_sdiff.1 i.property).2]

/-- The splitting of a family over `J` along `I ⊆ J` takes its restrictions to `I` and to
`J ∖ I`. -/
@[simp]
theorem piFinsetSdiff_apply (h : I ⊆ J) (x : ∀ i : J, M i) :
    piFinsetSdiff R M h x =
      (Finset.restrict₂ h x, Finset.restrict₂ Finset.sdiff_subset x) :=
  (rfl)

/-- The inverse of the splitting of a family over `J` along `I ⊆ J` glues a family on `I` and a
family on `J ∖ I`. -/
theorem piFinsetSdiff_symm_apply (h : I ⊆ J) (p : (∀ i : I, M i) × ∀ i : (J \ I : Finset ι), M i)
    (j : J) : (piFinsetSdiff R M h).symm p j =
      if hj : (j : ι) ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_sdiff.2 ⟨j.property, hj⟩⟩ :=
  (rfl)

end LinearEquiv

namespace Representation

section Det

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)]

/-- **Determinants of external products split along `I ⊆ J`**: the determinant of the action of
`g ∈ Γ_J` on `∏_(α ∈ J) V_α` is the product of the determinants of the actions of its
restrictions to `Γ_I` on `∏_(α ∈ I) V_α` and to `Γ_(J∖I)` on `∏_(α ∈ J ∖ I) V_α`. -/
theorem det_externalPi_eq_mul {k : Type*} [CommRing k] {V : A → Type*}
    [∀ α, AddCommGroup (V α)] [∀ α, Module k (V α)] [∀ α, Module.Free k (V α)]
    [∀ α, Module.Finite k (V α)] (ρ : ∀ α, Representation k (Γ α) (V α)) {I J : Finset A}
    (h : I ⊆ J) (g : ∀ α : J, Γ α) :
    LinearMap.det (externalPi (fun α : J ↦ ρ α) g) =
      LinearMap.det (externalPi (fun α : I ↦ ρ α) (Finset.restrict₂ h g)) *
        LinearMap.det (externalPi (fun α : (J \ I : Finset A) ↦ ρ α)
          (Finset.restrict₂ Finset.sdiff_subset g)) := by
  let f : A → k := fun α ↦ if hα : α ∈ J then LinearMap.det (ρ α (g ⟨α, hα⟩)) else 1
  have hprod (K : Finset A) (hK : K ⊆ J) :
      LinearMap.det (externalPi (fun α : K ↦ ρ α) (Finset.restrict₂ hK g)) = ∏ α ∈ K, f α := by
    rw [det_externalPi, ← Finset.prod_coe_sort K f]
    exact Finset.prod_congr rfl fun α _ ↦ by simp [f, hK α.property, Finset.restrict₂]
  have hJ : LinearMap.det (externalPi (fun α : J ↦ ρ α) g) = ∏ α ∈ J, f α := by
    simpa [Finset.restrict₂] using hprod J subset_rfl
  rw [hprod _ Finset.sdiff_subset, hprod I h, hJ, ← Finset.prod_sdiff h, mul_comm]

end Det

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type w}
  [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type w)
  [CommRing k] {I J : Finset A}

/-- **The `Γ_J`-equivariant splitting of the orientation line of `E_J` along `I ⊆ J`**,
`k ⊗ o(E_J) ≃ (k ⊗ o(E_I)) ⊗ (k ⊗ o(E_(J∖I)))`: the scalar extension of the identification of
orientation lines along `E_J ≃ E_I × E_(J∖I)` (`LinearEquiv.piFinsetSdiff`), followed by the
inverse of the identification `TauCeti.baseChangeOrientationModuleCrossEquiv` induced by the
cross product. It intertwines the action of `Γ_J` on `k ⊗ o(E_J)` with the tensor product of its
actions on `k ⊗ o(E_I)` and on `k ⊗ o(E_(J∖I))` through the restrictions to `Γ_I` and to
`Γ_(J∖I)`. -/
def orientationSplitting (h : I ⊆ J) :
    ((externalPi fun α : J ↦ ρ α).orientation.baseChange k).Equiv
      (Representation.tprod (((externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h))
        (((externalPi fun α : (J \ I : Finset A) ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset))) :=
  .mk ((LinearEquiv.piFinsetSdiff ℝ E h).orientationModuleEquiv.baseChange ℤ k
      (orientationModule (∀ α : J, E α))
      (orientationModule ((∀ α : I, E α) × ∀ α : (J \ I : Finset A), E α)) ≪≫ₗ
      (baseChangeOrientationModuleCrossEquiv k (∀ α : I, E α)
        (∀ α : (J \ I : Finset A), E α)).symm) fun g ↦ by
    have hdet := det_externalPi_eq_mul ρ h g
    -- `g` acts on each orientation line by the sign of a determinant, an integer scalar.
    have hmap (a b : ℤ) (z : (k ⊗[ℤ] orientationModule (∀ α : I, E α)) ⊗[k]
        (k ⊗[ℤ] orientationModule (∀ α : (J \ I : Finset A), E α))) :
        TensorProduct.map (a • LinearMap.id) (b • LinearMap.id) z = (a * b) • z := by
      rw [← Int.cast_smul_eq_zsmul k a, ← Int.cast_smul_eq_zsmul k b,
        ← Int.cast_smul_eq_zsmul k (a * b), TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, TensorProduct.map_id, Int.cast_mul, mul_smul]
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, tprod_apply, MonoidHom.comp_apply,
      baseChange_orientation_eq_sign_det_smul, Finset.coe_restrict₂MonoidHom, hdet, sign_mul,
      SignType.coe_mul, hmap, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]

/-- The splitting of the orientation line of `E_J` along `I ⊆ J` is the scalar extension of the
identification of orientation lines along `LinearEquiv.piFinsetSdiff`, followed by the inverse of
`TauCeti.baseChangeOrientationModuleCrossEquiv`. -/
theorem orientationSplitting_apply (h : I ⊆ J) (y : k ⊗[ℤ] orientationModule (∀ α : J, E α)) :
    orientationSplitting ρ k h y = (baseChangeOrientationModuleCrossEquiv k (∀ α : I, E α)
        (∀ α : (J \ I : Finset A), E α)).symm
      ((LinearEquiv.piFinsetSdiff ℝ E h).orientationModuleEquiv.baseChange ℤ k
        (orientationModule (∀ α : J, E α))
        (orientationModule ((∀ α : I, E α) × ∀ α : (J \ I : Finset A), E α)) y) :=
  (rfl)

end Representation
