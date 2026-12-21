/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import SymplecticGeometry.LinearAlgebra.Symplectic.Darboux
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Local Darboux frames of a symplectic vector bundle

Let `ω` be a nondegenerate `Cⁿ` two-form on a real vector bundle `V → M` of finite rank. This file
shows that `ω` has local `Cⁿ` frames that are Darboux bases at every point, and deduces that the
structure group of `(V, ω)` reduces to the linear symplectic group.

## Main results

* `ContMDiffTwoForm.IsNondegenerate.exists_local_darboux_sections`: with no hypothesis on the
  base, every point has an open neighbourhood with `Cⁿ` sections `aᵢ`, `bᵢ` that satisfy the
  Darboux relations of `ω` at each of its points.
* `ContMDiffTwoForm.IsNondegenerate.exists_isLocalFrameOn_isDarbouxBasis`: with no hypothesis on
  the base, every point has an open neighbourhood with a `Cⁿ` local frame
  `(q₁, p₁, …, q_k, p_k)` that is a Darboux basis of `ω` at each of its points.
* `ContMDiffTwoForm.IsNondegenerate.exists_trivialization_isSymplectomorphism`: for a symplectic
  form `σ` on the model fibre, every point lies in the base set of a trivialization of the `Cⁿ`
  maximal atlas whose fibre maps carry `ω` to `σ`.
* `ContMDiffTwoForm.IsNondegenerate.isSymplectomorphism_coordChangeL`: the coordinate changes
  between two such trivializations preserve `σ`.
* `ContMDiffTwoForm.IsNondegenerate.exists_isSymplecticFrameOn`: for a symplectic form `σ` on a
  space `W` of the rank of `V`, every point has an open neighbourhood with a symplectic frame of
  `ω` for `σ`.

## Implementation notes

The local Darboux sections come from Tau Ceti's
`Bundle.Trivialization.exists_contMDiffOn_bilinear_symm_apply_eq`, applied with `ε = -1` to the
flat map `ContMDiffTwoForm.flat` of `ω`, a `Cⁿ` section of the bundle of continuous bilinear forms.
In the trivialization `e` at the given point `x₀`, it gives a `Cⁿ` family `P` of operators of the
model fibre in which `ω` has the coefficients it has at `x₀`. A Darboux basis `b₀` of the fibre at
`x₀` then gives the sections `y ↦ e.symm y (P y (e b₀ₚ))`, which satisfy the Darboux relations
near `x₀`. This needs neither a bundle metric nor a partition of unity, and works over any base.
The trivializations are Tau Ceti's frame trivializations `IsLocalFrameOn.trivialization`. The
symplectic frames do not go through them: they come from the Darboux sections through
`ContMDiffTwoForm.exists_isSymplecticFrameOn_of_darboux`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercise 2.6.2 and Theorem 2.6.3
-/

public section

noncomputable section

open _root_.Bundle Set Module
open scoped Manifold

namespace SymplecticGeometry.Bundle

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞}

namespace ContMDiffTwoForm

variable {ω : ContMDiffTwoForm I n F V}

/-! ### Coordinate changes of symplectic trivializations -/

/-- Let `e` and `e'` be linear trivializations whose maps on the fibre over `y` are both linear
symplectomorphisms from `ω_y` to a symplectic form `σ` on the model fibre. Then their coordinate
change at `y` is a linear symplectomorphism of `σ`. -/
theorem IsNondegenerate.isSymplectomorphism_coordChangeL (hω : ω.IsNondegenerate)
    {σ : TauCeti.SymplecticForm F} {e e' : Trivialization F (π F V)} [e.IsLinear ℝ]
    [e'.IsLinear ℝ] {y : M} (hy : y ∈ e.baseSet ∩ e'.baseSet)
    (he : (hω.symplecticFormAt y).IsSymplectomorphism σ (e.linearEquivAt ℝ y hy.1))
    (he' : (hω.symplecticFormAt y).IsSymplectomorphism σ (e'.linearEquivAt ℝ y hy.2)) :
    σ.IsSymplectomorphism σ (e.coordChangeL ℝ e' y).toLinearEquiv := by
  rw [Trivialization.coe_coordChangeL' e e' hy]
  exact he.symm.trans he'

/-! ### Local Darboux frames -/

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle n F V I]

/-- **Local Darboux sections.** For a nondegenerate `Cⁿ` two-form `ω` on a bundle of rank `2k`,
every point `x₀` has an open neighbourhood `U` with `k` pairs of sections `aᵢ`, `bᵢ` that are `Cⁿ`
on `U` and satisfy the Darboux relations `ω(aᵢ, aⱼ) = 0`, `ω(bᵢ, bⱼ) = 0` and `ω(aᵢ, bⱼ) = δᵢⱼ`
at every point of `U`. -/
theorem IsNondegenerate.exists_local_darboux_sections (hω : ω.IsNondegenerate) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ k : ℕ, finrank ℝ F = 2 * k ∧
      ∃ a b : Fin k → ∀ y, V y, (∀ i, CMDiff[U] n (T% (a i))) ∧ (∀ i, CMDiff[U] n (T% (b i))) ∧
        ∀ y ∈ U, (∀ i j, ω.bilinFormAt y (a i y) (a j y) = 0) ∧
          (∀ i j, ω.bilinFormAt y (b i y) (b j y) = 0) ∧
          ∀ i j, ω.bilinFormAt y (a i y) (b j y) = if i = j then 1 else 0 := by
  have := VectorBundle.finiteDimensional ℝ F V
  -- A Darboux basis `b₀` of the fibre at `x₀`.
  obtain ⟨k, b₀, hb₀⟩ := (hω.symplecticFormAt x₀).exists_isDarbouxBasis
  have hk : finrank ℝ F = 2 * k := by
    rw [← VectorBundle.finrank_eq ℝ F V x₀, finrank_eq_card_basis b₀]
    simp [mul_comm]
  -- In the trivialization `e` at `x₀`, Tau Ceti's frames with constant coefficients give a `Cⁿ`
  -- family `P` of operators of `F` in which `ω` reads as it does at `x₀`.
  set e := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hflat (y : M) (u v : V y) : ω.flat y u v = ω.bilinFormAt y u v := by
    rw [flat_apply, bilinFormAt_apply]
  have hinj : Function.Injective (ω.flat x₀) := by
    refine (injective_iff_map_eq_zero (ω.flat x₀)).2 fun u hu ↦
      isNondegenerate_iff_separatingLeft.1 hω x₀ u fun w ↦ ?_
    rw [← flat_apply, hu, zero_apply]
  obtain ⟨U, hU, hx₀U, hUe, P, -, hP, -, -, hPω⟩ :=
    e.exists_contMDiffOn_bilinear_symm_apply_eq ω.contMDiff_flat.contMDiffOn (-1)
      (fun y _ u v ↦ by
        rw [hflat, hflat, neg_one_mul, ← LinearMap.IsAlt.neg (ω.isAlt_bilinFormAt y)]) hx₀ hinj
  -- The sections `y ↦ e.symm y (P y (e b₀ₚ))` satisfy at every point of `U` the relations of
  -- `b₀` at `x₀`.
  set s : Fin k × Fin 2 → ∀ y, V y := fun p y ↦ e.symm y (P y (e ⟨x₀, b₀ p⟩).2)
  have hs (p : Fin k × Fin 2) : CMDiff[U] n (T% (s p)) :=
    e.contMDiffOn_section_symm hUe (hP.clm_apply contMDiffOn_const)
  have hrel (y : M) (hy : y ∈ U) (p q : Fin k × Fin 2) :
      ω.bilinFormAt y (s p y) (s q y) = hω.symplecticFormAt x₀ (b₀ p) (b₀ q) := by
    rw [← hflat, hPω y hy, e.symm_apply_apply_mk hx₀, e.symm_apply_apply_mk hx₀, hflat,
      symplecticFormAt_apply, bilinFormAt_apply]
  refine ⟨U, hU, hx₀U, k, hk, fun i ↦ s (i, 0), fun i ↦ s (i, 1), fun _ ↦ hs _, fun _ ↦ hs _,
    fun y hy ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · rw [hrel y hy, hb₀.apply_fst_fst]
  · rw [hrel y hy, hb₀.apply_snd_snd]
  · rw [hrel y hy, hb₀.apply_fst_snd]

/-- **Local Darboux frames.** For a nondegenerate `Cⁿ` two-form `ω` on a bundle of finite rank,
every point `x₀` has an open neighbourhood `U` with a `Cⁿ` local frame
`s : Fin k × Fin 2 → ∀ y, V y` on `U` that is a Darboux basis of `ω_y` at every `y ∈ U`. -/
theorem IsNondegenerate.exists_isLocalFrameOn_isDarbouxBasis (hω : ω.IsNondegenerate) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ (k : ℕ) (s : Fin k × Fin 2 → ∀ y, V y)
      (hs : IsLocalFrameOn I F n s U), ∀ y (hy : y ∈ U),
        (hω.symplecticFormAt y).IsDarbouxBasis (hs.toBasisAt hy) := by
  classical
  have hB (y : M) (u v : V y) : hω.symplecticFormAt y u v = ω.bilinFormAt y u v := by
    rw [symplecticFormAt_apply, bilinFormAt_apply]
  obtain ⟨U, hU, hx₀U, k, hk, a, b, ha, hb, hrel⟩ := hω.exists_local_darboux_sections x₀
  let s : Fin k × Fin 2 → ∀ y, V y := fun p ↦ if p.2 = 0 then a p.1 else b p.1
  have hs₀ (i : Fin k) : s (i, 0) = a i := by simp [s]
  have hs₁ (i : Fin k) : s (i, 1) = b i := by simp [s]
  have hrel' (y : M) (hy : y ∈ U) :
      (∀ i j, hω.symplecticFormAt y (s (i, 0) y) (s (j, 0) y) = 0) ∧
      (∀ i j, hω.symplecticFormAt y (s (i, 1) y) (s (j, 1) y) = 0) ∧
      (∀ i j, hω.symplecticFormAt y (s (i, 0) y) (s (j, 1) y) = if i = j then 1 else 0) := by
    simpa only [hs₀, hs₁, hB] using hrel y hy
  have hli (y : M) (hy : y ∈ U) : LinearIndependent ℝ (fun p ↦ s p y) :=
    TauCeti.SymplecticForm.linearIndependent_of_apply_fst_snd (hrel' y hy).1 (hrel' y hy).2.1
      (hrel' y hy).2.2
  have hs : IsLocalFrameOn I F n s U :=
    .of_linearIndependent_of_card_eq_finrank (hli := hli) (by simp [hk, mul_comm]) fun ⟨i, j⟩ ↦ by
      by_cases hj : j = 0
      · simpa only [s, hj, ↓reduceIte] using ha i
      · simpa only [s, hj, ↓reduceIte] using hb i
  refine ⟨U, hU, hx₀U, k, s, hs, fun y hy ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hrel' y hy
  exact ⟨by simpa only [hs.toBasisAt_coe] using h₁, by simpa only [hs.toBasisAt_coe] using h₂,
    by simpa only [hs.toBasisAt_coe] using h₃⟩

/-- **Local symplectic trivializations.** Let `ω` be a nondegenerate `Cⁿ` two-form on a bundle
with finite-dimensional model fibre `F`, and `σ` a symplectic form on `F`. Every point `x₀` lies
in the base set of a linear trivialization `e` of
the maximal atlas of `Cⁿ` trivializations whose map on each fibre over its base set is a linear
symplectomorphism from `ω_y` to `σ`. By `IsNondegenerate.isSymplectomorphism_coordChangeL`, the
coordinate changes of such trivializations are linear symplectomorphisms of `σ`.

Milestone: *Symplectic vector bundles are complex vector bundles*. -/
theorem IsNondegenerate.exists_trivialization_isSymplectomorphism (hω : ω.IsNondegenerate)
    (σ : TauCeti.SymplecticForm F) (x₀ : M) :
    ∃ (e : Trivialization F (π F V)) (_ : e.IsLinear ℝ),
      e.toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M F I n).maximalAtlas (TotalSpace F V) ∧
      x₀ ∈ e.baseSet ∧ ∀ y (hy : y ∈ e.baseSet),
        (hω.symplecticFormAt y).IsSymplectomorphism σ (e.linearEquivAt ℝ y hy) := by
  obtain ⟨U, hU, hx₀, k, s, hs, hD⟩ := hω.exists_isLocalFrameOn_isDarbouxBasis x₀
  obtain ⟨c, hc⟩ := σ.exists_isDarbouxBasis_of_finrank_eq (n := k)
    (by rw [← hs.card_eq_finrank hx₀, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  have hxe : x₀ ∈ (hs.trivialization hU c).baseSet := by
    rwa [IsLocalFrameOn.baseSet_trivialization]
  refine ⟨hs.trivialization hU c, inferInstance, hs.trivialization_mem_maximalAtlas hU c, hxe,
    fun y hy ↦ ?_⟩
  have hyU : y ∈ U := by rwa [IsLocalFrameOn.baseSet_trivialization] at hy
  -- The fibre map sends the Darboux basis `s · y` of `ω_y` to the Darboux basis `c` of `σ`.
  have he : (hs.trivialization hU c).linearEquivAt ℝ y hy =
      (hs.toBasisAt hyU).darbouxBasisEquiv.trans c.darbouxBasisEquiv.symm := by
    refine (hs.toBasisAt hyU).ext' fun p ↦ ?_
    rw [Trivialization.linearEquivAt_apply, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
    nth_rw 1 [IsLocalFrameOn.toBasisAt_coe hs hyU]
    rw [IsLocalFrameOn.trivialization_apply_frame hs hU c hyU]
    rcases p with ⟨i, a⟩
    fin_cases a <;> simp [-IsLocalFrameOn.toBasisAt_coe]
  rw [he]
  exact (hD y hyU).isSymplectomorphism_darbouxBasisEquiv.trans
    hc.isSymplectomorphism_darbouxBasisEquiv.symm

/-- **Local symplectic frames.** Let `ω` be a nondegenerate `Cⁿ` two-form on a bundle with
finite-dimensional model fibre `F`, and `σ` a symplectic form on a finite-dimensional normed space
`W` with `dim W = dim F`. Every point `x₀` has an open
neighbourhood `U` with a symplectic frame `Φ` of `ω` for `σ` over `U`. -/
theorem IsNondegenerate.exists_isSymplecticFrameOn (hω : ω.IsNondegenerate) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (σ : TauCeti.SymplecticForm W) (hW : finrank ℝ W = finrank ℝ F) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ Φ : ∀ x, W ≃L[ℝ] V x, ω.IsSymplecticFrameOn σ U Φ := by
  classical
  -- Darboux sections near `x₀` give a symplectic frame for `stdForm (Fin k)`, which a linear
  -- symplectomorphism from `σ` to `stdForm (Fin k)` turns into one for `σ`.
  obtain ⟨U, hU, hx₀, k, hk, a, b, ha, hb, hrel⟩ := hω.exists_local_darboux_sections x₀
  obtain ⟨Ψ, hΨ, -⟩ := exists_isSymplecticFrameOn_of_darboux (by rw [hk, Fintype.card_fin]) ha hb
    (fun y hy ↦ (hrel y hy).1) (fun y hy ↦ (hrel y hy).2.1) (fun y hy ↦ (hrel y hy).2.2)
  obtain ⟨e, he⟩ := exists_isSymplectomorphism_stdForm σ (ι := Fin k)
    (by rw [hW, hk, Fintype.card_fin])
  refine ⟨U, hU, hx₀, _, hΨ.precomp e.symm.toContinuousLinearEquiv ?_⟩
  rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]
  exact he.symm

end ContMDiffTwoForm

end SymplecticGeometry.Bundle

end
