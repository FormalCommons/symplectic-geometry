/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Symplectic.Prod.Metric
import TauCeti.Geometry.Symplectic.Standard.L2
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Neck estimates for Floer solutions in coordinates, uniform over a parameter window

Tau Ceti proves two estimates for solutions `u : ℂ → V` of the Floer equation in coordinates,

`∂ₜu - X(z, u) i = J(z, u) (∂ₛu - X(z, u) 1)`,

on an annulus around a point `z₀`: the energy of a neck is controlled by the energies of its
collars (`TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le`), and a
neck of small energy and small scaled derivative has small image
(`TauCeti.Floer.exists_pos_forall_norm_sub_lt_annulus`). Their constants are obtained by
compactness for one structure `J` and one Hamiltonian one-form `X`.

This file proves the same two estimates for data `J (p, z, x)`, `X (p, z, x)` that depend on a
parameter `p` of a finite-dimensional real normed space `P`, with constants that serve every
parameter of a compact window `S ⊆ P`, in the namespace `SymplecticGeometry.Floer`:

* `exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le_parametric`
  (collar control);
* `exists_pos_forall_norm_sub_lt_annulus_parametric` (small image of the whole neck).

The proof reduces to Tau Ceti's theorems by moving the parameter into the target. Let `Q` be the
Euclidean space `toEuclidean` attaches to `P`. On the target `V × (Q × Q)`, with the Euclidean
norms, take the structure `J (q₁, z, x) ⊕ J_std`, where `q₁` is the first coordinate of the
`Q × Q` factor read back in `P` and `J_std (q₁, q₂) = (-q₂, q₁)`, the one-form `X (q₁, z, x) ⊕ 0`,
and the symplectic form `ω ⊕ ω_std`, for which `ω_std(·, J_std ·)` is the inner product
(`TauCeti.stdSymplecticFormL2_apply_productL2`). A solution `u` for the data at `p` gives the
solution `w ↦ (u w, (p, 0))` for these fixed data, with the same derivative in the `V` factor and
zero derivative in the other, so with the same energy density. The fixed-data theorems apply on
the compact set of points `(x, (p, 0))` with `x ∈ K` and `p ∈ S`, and distances in the target
bound those in `V`.

This construction adapts Tau Ceti's `TauCeti.Floer.augmentedPoint`, `TauCeti.Floer.augmentedJ`
and `TauCeti.Floer.augmentedX` (with `TauCeti.Floer.contDiffOn_augmentedJ` and
`TauCeti.Floer.contDiffOn_augmentedX` for the regularity) to an `L²` target. Those are stated on
the target `(P × P) × F` with the product (sup) norm, which is not an inner product space, while
the neck estimates need the compatibility of `ω ⊕ ω_std` with `J ⊕ J_std` and an inner-product
target; so the parameter is moved to a Euclidean space first, and the factors are combined in
`WithLp 2`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (long cylinders of small energy) and Section 8.1 (the inhomogeneous equation).
-/

public section

open Complex MeasureTheory Module Set

namespace SymplecticGeometry.Floer

open TauCeti

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

section Suspension

variable (P) in
/-- The Euclidean space that carries the parameter. -/
private abbrev ParamSpace := WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ P)) ×
  EuclideanSpace ℝ (Fin (finrank ℝ P)))

variable (V P) in
/-- The target into which the parameter is moved. -/
private abbrev Target := WithLp 2 (V × ParamSpace P)

variable (V P) in
/-- The parameter of a point of the target: the first coordinate of its second factor, read
back in `P`. -/
private noncomputable def param : Target V P →L[ℝ] P :=
  (toEuclidean (E := P)).symm.toContinuousLinearMap ∘L WithLp.fstL 2 ℝ _ _ ∘L
    WithLp.sndL 2 ℝ _ _

/-- The point of the parameter factor that records `p`. -/
private noncomputable def paramPoint (p : P) : ParamSpace P :=
  WithLp.toLp 2 (toEuclidean p, 0)

private theorem param_toLp_paramPoint (x : V) (p : P) :
    param V P (WithLp.toLp 2 (x, paramPoint p)) = p := by
  simp [param, paramPoint]

variable (P) in
/-- The standard structure `J_std` on the parameter factor. -/
private noncomputable def stdJ : ParamSpace P →L[ℝ] ParamSpace P :=
  LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.productL2 (EuclideanSpace ℝ (Fin (finrank ℝ P)))).toLinearMap

/-- The point of `P × ℂ × V` at which the suspended data read the data. -/
private noncomputable def base (q : ℂ × Target V P) : P × ℂ × V :=
  (param V P q.2, q.1, q.2.fst)

private theorem contDiff_base : ContDiff ℝ 2 (base (V := V) (P := P)) :=
  ((param V P).contDiff.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk ((WithLp.fstL 2 ℝ V (ParamSpace P)).contDiff.comp contDiff_snd))

/-- The suspended structure `J (q₁, z, x) ⊕ J_std` on the target. -/
private noncomputable def suspJ (J : P × ℂ × V → V →L[ℝ] V) (q : ℂ × Target V P) :
    Target V P →L[ℝ] Target V P :=
  (J (base q)).withLpProdMap 2 (stdJ P)

/-- The suspended one-form `X (q₁, z, x) ⊕ 0` on the target. -/
private noncomputable def suspX (X : P × ℂ × V → ℂ →L[ℝ] V) (q : ℂ × Target V P) :
    ℂ →L[ℝ] Target V P :=
  WithLp.inlL2 ℝ V (ParamSpace P) ∘L X (base q)

private theorem suspJ_apply (J : P × ℂ × V → V →L[ℝ] V) (q : ℂ × Target V P)
    (y : Target V P) :
    suspJ J q y = WithLp.toLp 2 (J (base q) y.fst,
      AlmostComplexStructure.productL2 _ y.snd) := by
  simp [suspJ, stdJ]

/-- The compact set of points `(x, (p, 0))` with `x ∈ K` and `p ∈ S`. -/
private noncomputable def suspK (S : Set P) (K : Set V) : Set (Target V P) :=
  (fun r : V × P ↦ WithLp.toLp 2 (r.1, paramPoint r.2)) '' (K ×ˢ S)

omit [InnerProductSpace ℝ V] in
private theorem isCompact_suspK {S : Set P} {K : Set V} (hS : IsCompact S) (hK : IsCompact K) :
    IsCompact (suspK S K) :=
  (hK.prod hS).image (by unfold paramPoint; fun_prop)

private theorem suspJ_suspJ {J : P × ℂ × V → V →L[ℝ] V} {S : Set P} {D : Set ℂ} {K : Set V}
    (hJsq : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (p, z, x) (J (p, z, x) v) = -v) :
    ∀ z ∈ D, ∀ y ∈ suspK S K, ∀ v, suspJ J (z, y) (suspJ J (z, y) v) = -v := by
  rintro z hz _ ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ v
  have h := hJsq p hp z hz x hx v.fst
  have hb : base (z, WithLp.toLp 2 (x, paramPoint p)) = (p, z, x) := by
    simp [base, param_toLp_paramPoint]
  rw [suspJ_apply, suspJ_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, AlmostComplexStructure.apply_apply, hb, h]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

private theorem suspJ_tame {ω : SymplecticForm V} {J : P × ℂ × V → V →L[ℝ] V} {S : Set P}
    {D : Set ℂ} {K : Set V} {c : ℝ}
    (htame : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (p, z, x) v)) :
    ∀ z ∈ D, ∀ y ∈ suspK S K, ∀ v, min c 1 * ‖v‖ ^ 2 ≤
      ω.prodL2 stdSymplecticFormL2 v (suspJ J (z, y) v) := by
  rintro z hz _ ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ v
  have h := htame p hp z hz x hx v.fst
  have hstd : stdSymplecticFormL2 v.snd (AlmostComplexStructure.productL2 _ v.snd) =
      ‖v.snd‖ ^ 2 := by
    rw [stdSymplecticFormL2_apply_productL2, real_inner_self_eq_norm_sq]
  rw [SymplecticForm.prodL2_apply, suspJ_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, base, param_toLp_paramPoint, hstd]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [min_le_left c 1, min_le_right c 1, sq_nonneg ‖v.fst‖, sq_nonneg ‖v.snd‖]

/-- The suspension `w ↦ (u w, (p, 0))` of a map `u`. -/
private noncomputable def susp (p : P) (u : ℂ → V) (w : ℂ) : Target V P :=
  WithLp.toLp 2 (u w, paramPoint p)

private theorem hasFDerivAt_susp (p : P) {u : ℂ → V} {z : ℂ} {u' : ℂ →L[ℝ] V}
    (hu : HasFDerivAt u u' z) :
    HasFDerivAt (susp p u) (WithLp.inlL2 ℝ V (ParamSpace P) ∘L u') z := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ V (ParamSpace P)).symm.hasFDerivAt.comp z
    (hu.prodMk (hasFDerivAt_const (paramPoint p) z))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

private theorem fderiv_susp_apply (p : P) {u : ℂ → V} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (v : ℂ) : fderiv ℝ (susp p u) z v = WithLp.toLp 2 (fderiv ℝ u z v, 0) := by
  rw [(hasFDerivAt_susp p hu.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, WithLp.inlL2_apply]

private theorem norm_fderiv_susp_apply (p : P) {u : ℂ → V} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (v : ℂ) : ‖fderiv ℝ (susp p u) z v‖ = ‖fderiv ℝ u z v‖ := by
  rw [fderiv_susp_apply p hu, WithLp.norm_toLp_fst]

private theorem contDiffAt_susp (p : P) {u : ℂ → V} {z : ℂ} (hu : ContDiffAt ℝ 3 u z) :
    ContDiffAt ℝ 3 (susp p u) z :=
  WithLp.contDiff_toLp.contDiffAt.comp z (hu.prodMk contDiffAt_const)

private theorem susp_floer (J : P × ℂ × V → V →L[ℝ] V) (X : P × ℂ × V → ℂ →L[ℝ] V) (p : P)
    {u : ℂ → V} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hF : fderiv ℝ u z I - X (p, z, u z) I = J (p, z, u z) (fderiv ℝ u z 1 - X (p, z, u z) 1)) :
    fderiv ℝ (susp p u) z I - suspX X (z, susp p u z) I =
      suspJ J (z, susp p u z) (fderiv ℝ (susp p u) z 1 - suspX X (z, susp p u z) 1) := by
  have hb : base (z, susp p u z) = (p, z, u z) := by
    simp [base, susp, param_toLp_paramPoint]
  simp only [fderiv_susp_apply p hu, suspX, ContinuousLinearMap.comp_apply, WithLp.inlL2_apply, hb,
    suspJ_apply]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [hF]

/-- The energy of the suspension over a measurable set on which `u` is differentiable is that
of `u`. -/
private theorem setIntegral_susp_eq (p : P) {u : ℂ → V} {A : Set ℂ} (hA : MeasurableSet A)
    (hu : ∀ z ∈ A, DifferentiableAt ℝ u z) :
    ∫ z in A, ‖fderiv ℝ (susp p u) z 1‖ ^ 2 = ∫ z in A, ‖fderiv ℝ u z 1‖ ^ 2 :=
  setIntegral_congr_fun hA fun z hz ↦ by rw [norm_fderiv_susp_apply p (hu z hz)]

end Suspension

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : P × ℂ × V → V →L[ℝ] V} {X : P × ℂ × V → ℂ →L[ℝ] V} {W : Set (P × ℂ × V)} {S : Set P}
  {D : Set ℂ} {K : Set V} {c : ℝ}

omit [FiniteDimensional ℝ V] in
/-- The fixed data on the suspended target satisfy the hypotheses of Tau Ceti's neck estimates. -/
private theorem susp_hypotheses (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hSDKW : S ×ˢ D ×ˢ K ⊆ W) :
    IsOpen (base ⁻¹' W) ∧ ContDiffOn ℝ 2 (suspJ J) (base ⁻¹' W) ∧
      ContDiffOn ℝ 2 (suspX X) (base ⁻¹' W) ∧ D ×ˢ suspK S K ⊆ base ⁻¹' W := by
  refine ⟨hW.preimage contDiff_base.continuous, ?_, ?_, ?_⟩
  · -- Tau Ceti has no `ContDiffOn` lemma for `withLpProdMap`: split the block sum into its two
    -- blocks, each a composition with fixed maps.
    have h : suspJ J = fun q : ℂ × Target V P ↦
        WithLp.inlL2 ℝ V (ParamSpace P) ∘L J (base q) ∘L WithLp.fstL 2 ℝ _ _ +
          WithLp.inrL2 ℝ V (ParamSpace P) ∘L stdJ P ∘L WithLp.sndL 2 ℝ _ _ := by
      funext q
      ext y : 1
      refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [suspJ]
    rw [h]
    exact (contDiffOn_const.clm_comp
      ((hJ.comp contDiff_base.contDiffOn (mapsTo_preimage _ _)).clm_comp
        contDiffOn_const)).add contDiffOn_const
  · exact contDiffOn_const.clm_comp (hX.comp contDiff_base.contDiffOn (mapsTo_preimage _ _))
  · rintro ⟨z, _⟩ ⟨hz, ⟨x, p⟩, ⟨hx, hp⟩, rfl⟩
    simpa [base, param_toLp_paramPoint] using hSDKW ⟨hp, hz, hx⟩

/-- **The energy of a neck of a Floer solution is controlled by its collars, uniformly over a
compact parameter window.** Let `P` be a finite-dimensional real normed space, and let
`J : P × ℂ × V → (V →L[ℝ] V)` and `X : P × ℂ × V → (ℂ →L[ℝ] V)` be `C²` on an open set `W`
containing `S × D × K`, for compact `S ⊆ P`, `D ⊆ ℂ` and `K ⊆ V`, with `J(p, z, x)² = -1` and
`J(p, z, x)` tamed by `ω` with constant `c > 0` on `S × D × K`, where `ω(·, J₀ ·)` is the inner
product of `V`. There are `δ > 0` and `C` with the following property, for every `p ∈ S`. Let
`u` be a `C³` solution of `∂ₜu - X(p, z, u) i = J(p, z, u)(∂ₛu - X(p, z, u) 1)` on the annulus
`a / 2 ≤ |z - z₀| ≤ 3b / 2`, `a ≤ b`, contained in `D`, with image in `K`. If the energies
`E_a`, `E_b` of the collars `a / 2 ≤ |z - z₀| ≤ 3a / 2` and `b / 2 ≤ |z - z₀| ≤ 3b / 2` are less
than `δ`, and `b² < δ`, then the energy of the neck `a ≤ |z - z₀| ≤ b` is at most
`C (E_a + E_b + b²)`.

This is `TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le` with
constants that do not depend on the parameter. -/
theorem exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le_parametric (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hS : IsCompact S) (hD : IsCompact D) (hK : IsCompact K)
    (hSDKW : S ×ˢ D ×ˢ K ⊆ W)
    (hJsq : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (p, z, x) (J (p, z, x) v) = -v)
    (htame : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (p, z, x) v)) :
    ∃ δ > 0, ∃ C, ∀ p ∈ S, ∀ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄, a ≤ b →
      {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2} ⊆ D →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2},
        fderiv ℝ u z I - X (p, z, u z) I = J (p, z, u z) (fderiv ℝ u z 1 - X (p, z, u z) 1)) →
      (∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, u z ∈ K) →
      (∫ z in {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * a / 2}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      (∫ z in {z : ℂ | b / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      b ^ 2 < δ →
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 ≤
        C * ((∫ z in {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * a / 2}, ‖fderiv ℝ u z 1‖ ^ 2) +
          (∫ z in {z : ℂ | b / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, ‖fderiv ℝ u z 1‖ ^ 2) +
            b ^ 2) := by
  obtain ⟨hW', hJ', hX', hDKW'⟩ := susp_hypotheses hW hJ hX hSDKW
  obtain ⟨δ, hδ, C, h⟩ :=
    TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le
    (lt_min hc one_pos) (SymplecticForm.prodL2_apply_prodL2_eq_inner hg
      stdSymplecticFormL2_apply_productL2) hW' hJ' hX' hD (isCompact_suspK hS hK) hDKW'
    (suspJ_suspJ hJsq) (suspJ_tame htame)
  refine ⟨δ, hδ, C, fun p hp u z₀ a b hab hAD hu hF huK hEa hEb hb ↦ ?_⟩
  have hd : ∀ z ∈ {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}, DifferentiableAt ℝ u z :=
    fun z hz ↦ (hu z hz).differentiableAt (by norm_num)
  have hmeas (r₁ r₂ : ℝ) : MeasurableSet {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} :=
    (isCompact_setOf_le_norm_sub_le z₀ r₁ r₂).isClosed.measurableSet
  have hE {r₁ r₂ : ℝ} (hA : {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} ⊆
      {z : ℂ | a / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}) :=
    setIntegral_susp_eq p (hmeas r₁ r₂) fun z hz ↦ hd z (hA hz)
  have hEa' := hE (r₁ := a / 2) (r₂ := 3 * a / 2)
    (setOf_le_norm_sub_le_subset le_rfl (by linarith))
  have hEb' := hE (r₁ := b / 2) (r₂ := 3 * b / 2)
    (setOf_le_norm_sub_le_subset (by linarith) le_rfl)
  have hN := hE (setOf_le_norm_sub_le_subset_half_three_halves z₀ a b)
  have := h (u := susp p u) (z₀ := z₀) hab hAD (fun z hz ↦ contDiffAt_susp p (hu z hz))
    (fun z hz ↦ susp_floer J X p (hd z hz) (hF z hz))
    (fun z hz ↦ ⟨(u z, p), ⟨huK z hz, hp⟩, rfl⟩) (hEa'.trans_lt hEa) (hEb'.trans_lt hEb) hb
  rwa [hEa', hEb', hN] at this

/-- **A neck of a Floer solution of small energy and small scaled derivative has small image,
uniformly over a compact parameter window.** Under the hypotheses on `J`, `X`, `S`, `D`, `K` of
`exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le_parametric`,
for every `ε > 0` there is `δ > 0` with the following property, for every `p ∈ S`. Let `u` be a
`C³` solution of `∂ₜu - X(p, z, u) i = J(p, z, u)(∂ₛu - X(p, z, u) 1)` on the annulus
`a ≤ |z - z₀| ≤ b`, `0 < a`, contained in `D`, with image in `K`. If its energy `∫ ‖∂ₛu‖²` is
less than `δ`, `b < δ`, and `|z - z₀| ‖∂ₛu(z)‖ < δ` on the annulus, then any two points of the
annulus have images within `ε` of each other.

This is `TauCeti.Floer.exists_pos_forall_norm_sub_lt_annulus` with a `δ` that does not depend on
the parameter. -/
theorem exists_pos_forall_norm_sub_lt_annulus_parametric (hc : 0 < c)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hS : IsCompact S) (hD : IsCompact D) (hK : IsCompact K)
    (hSDKW : S ×ˢ D ×ˢ K ⊆ W)
    (hJsq : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (p, z, x) (J (p, z, x) v) = -v)
    (htame : ∀ p ∈ S, ∀ z ∈ D, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (p, z, x) v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ S, ∀ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ D →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I - X (p, z, u z) I = J (p, z, u z) (fderiv ℝ u z 1 - X (p, z, u z) 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 < δ → b < δ →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖z - z₀‖ * ‖fderiv ℝ u z 1‖ < δ) →
      ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b},
      ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}, ‖u w₁ - u w₂‖ < ε := by
  obtain ⟨hW', hJ', hX', hDKW'⟩ := susp_hypotheses hW hJ hX hSDKW
  obtain ⟨δ, hδ, h⟩ := TauCeti.Floer.exists_pos_forall_norm_sub_lt_annulus
    (lt_min hc one_pos) (SymplecticForm.prodL2_apply_prodL2_eq_inner hg
      stdSymplecticFormL2_apply_productL2) hW' hJ' hX' hD (isCompact_suspK hS hK) hDKW'
    (suspJ_suspJ hJsq) (suspJ_tame htame) hε
  refine ⟨δ, hδ, fun p hp u z₀ a b ha hAD hu hF huK hE hb hdu w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hd : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, DifferentiableAt ℝ u z :=
    fun z hz ↦ (hu z hz).differentiableAt (by norm_num)
  have hE' := setIntegral_susp_eq p
    (isCompact_setOf_le_norm_sub_le z₀ a b).isClosed.measurableSet hd
  have := h (u := susp p u) (z₀ := z₀) ha hAD (fun z hz ↦ contDiffAt_susp p (hu z hz))
    (fun z hz ↦ susp_floer J X p (hd z hz) (hF z hz))
    (fun z hz ↦ ⟨(u z, p), ⟨huK z hz, hp⟩, rfl⟩) (hE'.trans_lt hE) hb
    (fun z hz ↦ by rw [norm_fderiv_susp_apply p (hd z hz)]; exact hdu z hz) w₁ hw₁ w₂ hw₂
  have hsub : susp p u w₁ - susp p u w₂ = WithLp.toLp 2 (u w₁ - u w₂, 0) := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [susp]
  rwa [hsub, WithLp.norm_toLp_fst] at this

end SymplecticGeometry.Floer

end
