/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameHermitian
public import SymplecticGeometry.LinearAlgebra.Symplectic.TameUnitaryNormalization
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.LinearAlgebra.Complex.LinearIndependent

/-!
# Unitary normalization of a complex frame on the tangent space of a tame structure

Let `ω` be a smooth two-form on `M` that tames a smooth almost complex structure `J`, and let `F`
be a complex inner product space with an orthonormal basis `e` indexed by a finite linearly
ordered type. For a point `x` and a real-linear map `Φ₀ : F → E`, read as a map into `T_x M`,
this file defines the unitary normalization `Φ` of `Φ₀` at `x`: the complex Gram–Schmidt
process, for the Hermitian product `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt` on `T_x M`,
applied to the vectors `Φ₀ (e k)` and extended complex linearly for `J_x`. It is the linear
construction `TauCeti.SymplecticForm.Tames.unitaryNormalization` for the tame pair `(ω_x, J_x)`.

When `Φ₀` is bijective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the map `Φ` is again bijective with
`Φ (i • v) = J_x (Φ v)`, and it carries the inner product of `F` to the Hermitian product at `x`.
The Gram–Schmidt outputs at `x` are given by a recursion that involves only the Hermitian
product at `x` and the complex structure of `J_x`
(`TauCeti.SmoothTwoForm.Tames.gramSchmidtAt_eq_sub_sum`,
`TauCeti.SmoothTwoForm.Tames.gramSchmidtNormedAt_eq_smul`), with positive squared norms
(`TauCeti.SmoothTwoForm.Tames.re_hermitianCoreAt_inner_gramSchmidtAt_self_pos`). The regularity
of `Φ` in the point and in the structure follows from this recursion and the regularity results
of `SymplecticGeometry/Geometry/Symplectic/Manifold/AlmostComplex/TameHermitian.lean`, without
the normed structures that the Hermitian product puts on `T_x M`.

## Main definitions and results

* `TauCeti.SmoothTwoForm.Tames.gramSchmidtAt`, `TauCeti.SmoothTwoForm.Tames.gramSchmidtNormedAt`:
  the complex Gram–Schmidt process on `T_x M` for the Hermitian product at `x`.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt`: the unitary normalization of `Φ₀` at
  `x`, with `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_apply` and
  `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_apply_basis`.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_smul`,
  `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_I_smul`,
  `TauCeti.SmoothTwoForm.Tames.bijective_unitaryNormalizationAt` and
  `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt_inner_unitaryNormalizationAt`: it is complex linear
  for `J_x`, is bijective, and carries the inner product of `F` to the Hermitian product.
* `TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt_congr`: it depends only on `ω`, `J`, `x`
  and `Φ₀`, not on the proof of tameness.
* `TauCeti.SmoothAlmostComplexStructure.linearIndependent_comp_of_map_I_smul`: an injective
  `Φ₀` with `Φ₀ (i • v) = J_x (Φ₀ v)` carries a family of `F` that is linearly independent over
  `ℂ` to one of `T_x M` that is linearly independent for `J_x`, as the positivity of the squared
  norms needs.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

open Finset

namespace TauCeti.SmoothTwoForm.Tames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The complex Gram–Schmidt process, without normalization, on the tangent space `T_x M` of a
tame pair `(ω, J)`, for the Hermitian product `Tames.hermitianCoreAt` and the complex structure
of `J_x`. -/
noncomputable def gramSchmidtAt (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    ι → TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).gramSchmidt f

/-- `Tames.gramSchmidtAt` is the Gram–Schmidt process of the tame linear pair at the point. -/
lemma gramSchmidtAt_def (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    h.gramSchmidtAt x f = (h.isNondegenerate.tames_iff.1 h x).gramSchmidt f :=
  (rfl)

/-- The normalized complex Gram–Schmidt process on the tangent space `T_x M` of a tame pair
`(ω, J)`, for the Hermitian product `Tames.hermitianCoreAt` and the complex structure of
`J_x`. -/
noncomputable def gramSchmidtNormedAt (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    ι → TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).gramSchmidtNormed f

/-- `Tames.gramSchmidtNormedAt` is the normalized Gram–Schmidt process of the tame linear pair
at the point. -/
lemma gramSchmidtNormedAt_def (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) :
    h.gramSchmidtNormedAt x f = (h.isNondegenerate.tames_iff.1 h x).gramSchmidtNormed f :=
  (rfl)

/-- **The Gram–Schmidt recursion on `T_x M`**, with the Hermitian product `⟪·, ·⟫` at `x` and the
complex structure of `J_x` only: the `k`-th output `g k` is
`f k - ∑ i < k, (⟪g i, f k⟫ / Re ⟪g i, g i⟫) • g i`. -/
theorem gramSchmidtAt_eq_sub_sum (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    h.gramSchmidtAt x f k = f k - ∑ i ∈ Iio k,
      (@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f i) (f k) /
        ((@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f i)
          (h.gramSchmidtAt x f i)).re : ℂ)) • h.gramSchmidtAt x f i := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def]
  exact SymplecticForm.Tames.gramSchmidt_eq_sub_sum _ f k

/-- The normalized Gram–Schmidt outputs on `T_x M` are the outputs of `Tames.gramSchmidtAt`
divided by the square roots `√(Re ⟪g k, g k⟫)` of their squared norms for the Hermitian product
at `x`, a real scaling. -/
theorem gramSchmidtNormedAt_eq_smul (h : ω.Tames J) (x : M) (f : ι → TangentSpace I x) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    h.gramSchmidtNormedAt x f k =
      (√(@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f k)
        (h.gramSchmidtAt x f k)).re)⁻¹ • h.gramSchmidtAt x f k := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def, gramSchmidtNormedAt_def]
  exact SymplecticForm.Tames.gramSchmidtNormed_eq_smul _ f k

/-- If the vectors `f k` of `T_x M` are linearly independent over `ℂ` for the complex structure
of `J_x`, the squared norms `Re ⟪g k, g k⟫` of the outputs of `Tames.gramSchmidtAt` for the
Hermitian product at `x` are positive. -/
theorem re_hermitianCoreAt_inner_gramSchmidtAt_self_pos (h : ω.Tames J) (x : M)
    {f : ι → TangentSpace I x}
    (hf : letI := (J.almostComplexStructureAt x).complexModule; LinearIndependent ℂ f) (k : ι) :
    letI := (J.almostComplexStructureAt x).complexModule
    0 < (@inner ℂ _ (h.hermitianCoreAt x).toInner (h.gramSchmidtAt x f k)
      (h.gramSchmidtAt x f k)).re := by
  rw [hermitianCoreAt_def, gramSchmidtAt_def]
  exact SymplecticForm.Tames.re_inner_gramSchmidt_self_pos _ hf k

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- The **unitary normalization** at `x` of a real-linear map `Φ₀ : F → E`, read as a map into
`T_x M`, for a tame pair `(ω, J)` and an orthonormal basis `e` of `F`: the map
`v ↦ ∑ k, ⟪e k, v⟫ • u k`, where `u` is the normalized Gram–Schmidt process
`Tames.gramSchmidtNormedAt` applied to the vectors `Φ₀ (e k)` and `•` is the complex structure of
`J_x`. -/
noncomputable def unitaryNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) : F →L[ℝ] E :=
  haveI := Module.Finite.of_basis e.toBasis
  LinearMap.toContinuousLinearMap
    ((h.isNondegenerate.tames_iff.1 h x).unitaryNormalization e Φ₀.toLinearMap)

/-- The unitary normalization at `x` is the linear unitary normalization of the tame linear pair
at `x`. -/
lemma unitaryNormalizationAt_apply_eq (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    h.unitaryNormalizationAt e x Φ₀ v =
      (h.isNondegenerate.tames_iff.1 h x).unitaryNormalization e Φ₀.toLinearMap v :=
  (rfl)

/-- The unitary normalization at `x` is `v ↦ ∑ k, ⟪e k, v⟫ • u k`, with `u k` the normalized
Gram–Schmidt outputs on `T_x M` and `•` the complex structure of `J_x`. -/
theorem unitaryNormalizationAt_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    (h.unitaryNormalizationAt e x Φ₀ v : TangentSpace I x) =
      ∑ k, inner ℂ (e k) v • h.gramSchmidtNormedAt x (fun i ↦ Φ₀ (e i)) k := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_apply _ e _ v

/-- The unitary normalization at `x` sends the `k`-th vector of the basis `e` to the `k`-th
normalized Gram–Schmidt output on `T_x M` of the vectors `Φ₀ (e i)`. -/
@[simp]
theorem unitaryNormalizationAt_apply_basis (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (k : ι) :
    h.unitaryNormalizationAt e x Φ₀ (e k) = h.gramSchmidtNormedAt x (fun i ↦ Φ₀ (e i)) k := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_apply_basis _ e _ k

/-- The unitary normalization at `x` is complex linear for the complex structure of `J_x`. -/
theorem unitaryNormalizationAt_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (z : ℂ) (v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    -- `HSMul` is given its types, since `z • _` would look for a complex action on `E`.
    (h.unitaryNormalizationAt e x Φ₀ (z • v) : TangentSpace I x) =
      @HSMul.hSMul ℂ (TangentSpace I x) _ _ z (h.unitaryNormalizationAt e x Φ₀ v) := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`),
  -- which `rw` cannot use here since `TangentSpace I x` is `E` only by unfolding.
  exact SymplecticForm.Tames.unitaryNormalization_smul _ e _ z v

/-- The unitary normalization at `x` intertwines multiplication by `i` on `F` with `J_x`. -/
theorem unitaryNormalizationAt_I_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ₀ : F →L[ℝ] E) (v : F) :
    h.unitaryNormalizationAt e x Φ₀ (Complex.I • v) = J x (h.unitaryNormalizationAt e x Φ₀ v) := by
  have := SymplecticForm.Tames.unitaryNormalization_I_smul (h.isNondegenerate.tames_iff.1 h x) e
    Φ₀.toLinearMap v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at this
  rw [unitaryNormalizationAt_apply_eq, unitaryNormalizationAt_apply_eq]
  exact this

/-- If `Φ₀` is bijective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary normalization at `x` is
bijective. -/
theorem bijective_unitaryNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) {x : M}
    {Φ₀ : F →L[ℝ] E} (hbij : Function.Bijective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) :
    Function.Bijective (h.unitaryNormalizationAt e x Φ₀) := by
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`).
  exact SymplecticForm.Tames.bijective_unitaryNormalization _ e hbij (fun v ↦
    (hΦ₀ v).trans (J.almostComplexStructureAt_apply x (Φ₀ v)).symm)

/-- If `Φ₀` is injective and `Φ₀ (i • v) = J_x (Φ₀ v)`, the unitary normalization at `x` carries
the inner product of `F` to the Hermitian product `Tames.hermitianCoreAt` at `x`. -/
theorem hermitianCoreAt_inner_unitaryNormalizationAt (h : ω.Tames J)
    (e : OrthonormalBasis ι ℂ F) {x : M} {Φ₀ : F →L[ℝ] E} (hinj : Function.Injective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) (u v : F) :
    letI := (J.almostComplexStructureAt x).complexModule
    @inner ℂ (TangentSpace I x) (h.hermitianCoreAt x).toInner (h.unitaryNormalizationAt e x Φ₀ u)
      (h.unitaryNormalizationAt e x Φ₀ v) = inner ℂ u v := by
  rw [hermitianCoreAt_def]
  -- `unitaryNormalizationAt` is `unitaryNormalization` at `x` (`unitaryNormalizationAt_apply_eq`).
  exact SymplecticForm.Tames.inner_unitaryNormalization _ e hinj (fun v ↦
    (hΦ₀ v).trans (J.almostComplexStructureAt_apply x (Φ₀ v)).symm) u v

/-- **The unitary normalization depends only on the form, the structure, the point and `Φ₀`**:
for equal two-forms, equal almost complex structures (equal as structures on all of `M`), equal
points and equal maps it is the same map, whichever proofs of tameness are given. So a family of
structures with `J (t + 1) = J t`, say, and a family `Φ₀` with the same period have a periodic
unitary normalization. -/
theorem unitaryNormalizationAt_congr {ω' : SmoothTwoForm I M}
    {J' : SmoothAlmostComplexStructure I M} (hω : ω = ω') (hJ : J = J') (h : ω.Tames J)
    (h' : ω'.Tames J') (e : OrthonormalBasis ι ℂ F)
    {x x' : M} (hx : x = x') {Φ₀ Φ₀' : F →L[ℝ] E} (hΦ : Φ₀ = Φ₀') :
    h.unitaryNormalizationAt e x Φ₀ = h'.unitaryNormalizationAt e x' Φ₀' := by
  subst hω hJ hx hΦ
  rfl

end TauCeti.SmoothTwoForm.Tames

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {J : SmoothAlmostComplexStructure I M} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If a real-linear map `Φ₀ : F → E`, read as a map into `T_x M`, is injective and satisfies
`Φ₀ (i • v) = J_x (Φ₀ v)`, it carries a family of `F` that is linearly independent over `ℂ` to a
family of `T_x M` that is linearly independent over `ℂ` for the complex structure of `J_x`. -/
theorem linearIndependent_comp_of_map_I_smul {ι : Type*} {b : ι → F}
    (hb : LinearIndependent ℂ b) {x : M} {Φ₀ : F →L[ℝ] E} (hinj : Function.Injective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J x (Φ₀ v)) :
    letI := (J.almostComplexStructureAt x).complexModule
    LinearIndependent (M := TangentSpace I x) ℂ (fun k ↦ Φ₀ (b k)) := by
  let := (J.almostComplexStructureAt x).complexModule
  have := (J.almostComplexStructureAt x).complexModule_isScalarTower
  -- The `show` gives `Φ₀` the module structures of `T_x M`, which carry the complex structure of
  -- `J_x`, in place of those of `E`.
  refine LinearMap.linearIndependent_comp_of_map_I_smul
    (u := show F →ₗ[ℝ] TangentSpace I x from Φ₀.toLinearMap) hinj (fun v ↦ ?_) hb
  rw [(J.almostComplexStructureAt x).complexModule_I_smul, J.almostComplexStructureAt_apply]
  exact hΦ₀ v

end TauCeti.SmoothAlmostComplexStructure

end
