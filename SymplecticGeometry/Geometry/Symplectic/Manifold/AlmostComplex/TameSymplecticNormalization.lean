/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.TameSymplecticNormalization
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Symplectic frames along a map from complex frames of tame structures

Let `ω` be a smooth two-form on `M` that tames a smooth almost complex structure `J`, and let `F`
be a finite-dimensional complex inner product space with an orthonormal basis `e` indexed by a
finite linearly ordered type. For a point `x` and a real-linear isomorphism
`Φ : F ≃L[ℝ] T_x M` with `Φ (i • v) = J_x (Φ v)`, this file defines the symplectic normalization
`Ψ = Tames.symplecticNormalizationAt h e x Φ hΦ` of `Φ` at `x`: the linear construction
`TauCeti.SymplecticForm.Tames.symplecticNormalization`
(`SymplecticGeometry/LinearAlgebra/Symplectic/TameSymplecticNormalization.lean`) for the tame pair
`(ω_x, J_x)`. It carries the symplectic form `Im ⟪·, ·⟫` of `F` to `ω_x`, and it is `Φ` when `Φ`
already does so.

For a family of tame structures `J p`, maps `q : X → P` and `u : X → M` from a topological space
`X`, and frames `Φ x : F ≃L[ℝ] T_{u x} M` that are complex linear for `J (q x)` at `u x`, the
normalizations `Ψ x` are continuous into the tangent bundle as soon as the `Φ x` are and the
endomorphisms `J (q x)` at `u x` form a continuous section of the endomorphism bundle of `TM`
along `u`; so they form a symplectic frame along `u` in the sense of Tau Ceti's
`TauCeti.SmoothTwoForm.IsSymplecticFrame`. A smooth such section, as for the structures of a
smooth family along a smooth map, is in particular continuous.

The continuity is read in the trivialization of `TM` at `u x₀`. Near `x₀` its fibres are
real-linear isomorphisms `T x : T_{u x} M ≃L[ℝ] E`; through them, `ω_{u x}`, `J (q x)` at `u x`
and `Φ x` become a tame pair and a frame on the fixed space `E`, which depend continuously on `x`
(by Mathlib's `continuousAt_hom_bundle` for the structures and
`continuousAt_continuousAlternatingMap_bundle` for the form, the latter as in Tau Ceti's
`TauCeti.IsSmoothForm.tendsto_apply`). The symplectic normalization commutes with `T x`
(`TauCeti.SymplecticForm.Tames.symplecticNormalization_transport`), so the coordinates of `Ψ x`
are the normalization of the transported data, which is continuous in the data
(`TauCeti.SymplecticForm.continuousWithinAt_symplecticNormalization`). The file sits next to
`TameUnitaryNormalization.lean` in this folder, which treats the unitary normalization.

## Main definitions and results

* `TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt`: the symplectic normalization of a
  complex frame of `T_x M`.
* `TauCeti.SmoothTwoForm.Tames.eval₂_symplecticNormalizationAt`: it carries `Im ⟪·, ·⟫` to `ω_x`.
* `TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt_eq_self`: it is `Φ` when `Φ` already
  carries `Im ⟪·, ·⟫` to `ω_x`.
* `TauCeti.SmoothTwoForm.continuousAt_symplecticNormalizationAt`,
  `TauCeti.SmoothTwoForm.continuous_symplecticNormalizationAt`: for a family of tame structures,
  the normalizations of a continuous family of complex frames along a map are continuous into the
  tangent bundle, at a point and everywhere.
* `TauCeti.SmoothTwoForm.isSymplecticFrame_symplecticNormalizationAt`: they form a symplectic
  frame along the map for `Im ⟪·, ·⟫`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

open Bundle ContinuousLinearMap
open scoped Topology

namespace TauCeti.SmoothTwoForm.Tames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The **symplectic normalization** at `x` of a real-linear isomorphism
`Φ : F ≃L[ℝ] T_x M` with `Φ (i • v) = J_x (Φ v)`, for a tame pair `(ω, J)` and an orthonormal
basis `e` of `F`: the linear construction
`TauCeti.SymplecticForm.Tames.symplecticNormalization` for the tame pair `(ω_x, J_x)`. -/
noncomputable def symplecticNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) :
    F ≃L[ℝ] TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).symplecticNormalization e Φ fun v ↦
    (hΦ v).trans (J.almostComplexStructureAt_apply x (Φ v)).symm

/-- `Tames.symplecticNormalizationAt` is the symplectic normalization of the tame linear pair at
the point. -/
lemma symplecticNormalizationAt_def (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) :
    h.symplecticNormalizationAt e x Φ hΦ =
      (h.isNondegenerate.tames_iff.1 h x).symplecticNormalization e Φ fun v ↦
        (hΦ v).trans (J.almostComplexStructureAt_apply x (Φ v)).symm :=
  (rfl)

/-- **The symplectic normalization at `x` is symplectic**: it carries the symplectic form
`Im ⟪·, ·⟫` of `F` to `ω_x`. -/
theorem eval₂_symplecticNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) (v w : F) :
    ω.eval₂ x (h.symplecticNormalizationAt e x Φ hΦ v) (h.symplecticNormalizationAt e x Φ hΦ w) =
      imInnerSymplecticForm F v w := by
  rw [imInnerSymplecticForm_apply, ← SymplecticForm.Tames.apply_symplecticNormalization_apply
    (h.isNondegenerate.tames_iff.1 h x) e Φ, symplecticNormalizationAt_def,
    IsNondegenerate.symplecticFormAt_apply]

/-- **The symplectic normalization at `x` of a symplectic frame is itself**: if `Φ` already carries
`Im ⟪·, ·⟫` to `ω_x`, its symplectic normalization at `x` is `Φ`. -/
theorem symplecticNormalizationAt_eq_self (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) {x : M}
    {Φ : F ≃L[ℝ] TangentSpace I x} (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v))
    (hω : ∀ v w, ω.eval₂ x (Φ v) (Φ w) = imInnerSymplecticForm F v w) :
    h.symplecticNormalizationAt e x Φ hΦ = Φ :=
  SymplecticForm.Tames.symplecticNormalization_eq_self _ e _ fun v w ↦ by
    rw [IsNondegenerate.symplecticFormAt_apply]
    exact hω v w

end TauCeti.SmoothTwoForm.Tames

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {P : Type*} {J : P → SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {X : Type*} [TopologicalSpace X] {q : X → P} {u : X → M}

/-- **Continuity of the symplectic normalizations along a map, at a point.** Let `J p` be smooth
almost complex structures, depending on a parameter `p`, each tamed by `ω`, and let
`Φ x : F ≃L[ℝ] T_{u x} M` be real-linear isomorphisms with `Φ x (i • v) = J (q x) (u x) (Φ x v)`.
If the endomorphisms `J (q x)` at `u x` are continuous at `x₀` as a section of the bundle of
endomorphisms of `TM` along `u`, and so is each field `x ↦ Φ x v` as a section of `TM`, then the
symplectic normalizations `Ψ x` of `Φ x` (`Tames.symplecticNormalizationAt` for `J (q x)` at
`u x`) are jointly continuous into the tangent bundle at `(x₀, v₀)`. -/
theorem continuousAt_symplecticNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {x₀ : X}
    (hJ : ContinuousAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun m : M ↦ TangentSpace I m →L[ℝ] TangentSpace I m) (u x)
      ((J (q x)).toEndomorphism (u x))) x₀)
    {Φ : ∀ x, F ≃L[ℝ] TangentSpace I (u x)}
    (hΦ : ∀ x v, Φ x (Complex.I • v) = J (q x) (u x) (Φ x v))
    (hΦc : ∀ v, ContinuousAt (fun x ↦ (⟨u x, Φ x v⟩ : TangentBundle I M)) x₀) (v₀ : F) :
    ContinuousAt (fun z : X × F ↦ (⟨u z.1,
      (hτ (q z.1)).symplecticNormalizationAt e (u z.1) (Φ z.1) (hΦ z.1) z.2⟩ : TangentBundle I M))
      (x₀, v₀) := by
  classical
  have hu : ContinuousAt u x₀ := (FiberBundle.continuous_proj _ _).continuousAt.comp hJ
  set tr := trivializationAt E (TangentSpace I) (u x₀) with htr
  have hU : ∀ᶠ x in 𝓝 x₀, u x ∈ tr.baseSet :=
    hu.preimage_mem_nhds (tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
  -- The fibres of the trivialization at `u x₀`, completed by the identity outside its base set,
  -- where they are not used.
  let T (x : X) : TangentSpace I (u x) ≃L[ℝ] E :=
    if hx : u x ∈ tr.baseSet then tr.continuousLinearEquivAt ℝ (u x) hx
    else ContinuousLinearEquiv.refl ℝ E
  have hT {x : X} (hx : u x ∈ tr.baseSet) (w : TangentSpace I (u x)) :
      T x w = (tr ⟨u x, w⟩).2 := by
    simp [T, hx, Trivialization.continuousLinearEquivAt_apply]
  have hTs {x : X} (hx : u x ∈ tr.baseSet) (a : E) : (T x).symm a = tr.symm (u x) a := by
    simp [T, hx, Trivialization.continuousLinearEquivAt_symm_apply]
  -- The tame pairs and the frames read in `E` through `T x`. The symplectic normalization of the
  -- frame read in `E` is the one at `u x` read in `E`.
  let hL (x : X) := (hτ (q x)).isNondegenerate.tames_iff.1 (hτ (q x)) (u x)
  let ΦE (x : X) : F ≃L[ℝ] E := (Φ x).trans (T x)
  have hΦE (x : X) (v : F) : ΦE x (Complex.I • v) =
      ((J (q x)).almostComplexStructureAt (u x)).transport (T x).toLinearEquiv (ΦE x v) := by
    simp [ΦE, hΦ]
  have hE (x : X) := (hL x).transport (T x).toLinearEquiv
  have key (x : X) : (hE x).symplecticNormalization e (ΦE x) (hΦE x) =
      ((hτ (q x)).symplecticNormalizationAt e (u x) (Φ x) (hΦ x)).trans (T x) :=
    (hL x).symplecticNormalization_transport e (T x) (Φ x) _ (hΦE x)
  have : FiniteDimensional ℝ E := LinearEquiv.finiteDimensional (ΦE x₀).toLinearEquiv
  -- The data read in `E` are continuous at `x₀`, as their values on fixed vectors are.
  have hΦEc : ContinuousAt (fun x ↦ (ΦE x : F →L[ℝ] E)) x₀ := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    refine ((FiberBundle.continuousAt_totalSpace E _).1 (hΦc v)).2.congr
      (hU.mono fun x hx ↦ ?_)
    simp [ΦE, hT hx, htr]
  have hJEc : ContinuousAt (fun x ↦ (((J (q x)).almostComplexStructureAt (u x)).transport
      (T x).toLinearEquiv).toLinearMap.toContinuousLinearMap) x₀ := by
    refine continuousAt_clm_apply.2 fun a ↦ ?_
    have h := ((continuousAt_hom_bundle (RingHom.id ℝ) (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun m : M ↦ TangentSpace I m →L[ℝ] TangentSpace I m) (u x)
      ((J (q x)).toEndomorphism (u x)))).1 hJ).2
    refine (h.clm_apply (continuousAt_const (y := a))).congr (hU.mono fun x hx ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.inCoordinates_eq hx hx]
    simp [hT hx, hTs hx, ← htr]
  have hωEc : ContinuousAt (fun x ↦ (((hτ (q x)).isNondegenerate.symplecticFormAt
      (u x)).transport (T x).toLinearEquiv).toBilinForm.toContinuousBilinearMap) x₀ := by
    refine continuousAt_clm_apply.2 fun a ↦ continuousAt_clm_apply.2 fun b ↦ ?_
    have hω : ContinuousAt (fun x ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun m : M ↦ TangentSpace I m [⋀^Fin 2]→L[ℝ] Trivial M ℝ m) (u x)
        (ω.toContMDiffSection (u x))) x₀ :=
      ω.toContMDiffSection.contMDiff.continuous.continuousAt.comp hu
    have h := ((continuousAt_continuousAlternatingMap_bundle _).1 hω).2
    refine ((ContinuousAlternatingMap.apply ℝ E ℝ ![a, b]).continuous.continuousAt.comp h).congr
      (hU.mono fun x hx ↦ ?_)
    rw [Function.comp_apply, ContinuousAlternatingMap.inCoordinates_eq (hx := hx) (hy := by simp)]
    simp only [Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearEquivAt_trivialization, ContinuousLinearEquiv.coe_refl,
      SmoothForm.toContMDiffSection_apply, id_compContinuousAlternatingMap,
      ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_symm_apply,
      SymplecticForm.transport_toBilinForm, LinearMap.toContinuousBilinearMap_apply,
      LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply]
    congr 1
    ext i
    fin_cases i <;> simp [hTs hx, htr]
  have hΨE := SymplecticForm.continuousWithinAt_symplecticNormalization (s := Set.univ) hE e
    hωEc.continuousWithinAt hJEc.continuousWithinAt hΦE hΦEc.continuousWithinAt (Set.mem_univ _)
  rw [continuousWithinAt_univ] at hΨE
  have hΨE' : ContinuousAt (fun z : X × F ↦
      ((hE z.1).symplecticNormalization e (ΦE z.1) (hΦE z.1) : F →L[ℝ] E)) (x₀, v₀) :=
    ContinuousAt.comp (f := Prod.fst) (x := (x₀, v₀)) hΨE continuousAt_fst
  -- Near `x₀`, the second coordinate of `Ψ x v` in the trivialization is the value at `v` of the
  -- symplectic normalization of the frame read in `E`.
  refine (FiberBundle.continuousAt_totalSpace E _).2
    ⟨ContinuousAt.comp (g := u) (f := Prod.fst) (x := (x₀, v₀)) hu continuousAt_fst,
    ?_⟩
  refine (hΨE'.clm_apply continuousAt_snd).congr
    ((continuousAt_fst.eventually hU).mono fun z hz ↦ ?_)
  simp [key, hT hz, htr]

/-- **Continuity of the symplectic normalizations along a map.** Let `J p` be smooth almost
complex structures, depending on a parameter `p`, each tamed by `ω`, and let
`Φ x : F ≃L[ℝ] T_{u x} M` be real-linear isomorphisms with `Φ x (i • v) = J (q x) (u x) (Φ x v)`.
If the endomorphisms `J (q x)` at `u x` form a continuous section of the bundle of endomorphisms
of `TM` along `u`, and the `Φ x` are jointly continuous into the tangent bundle, then so are their
symplectic normalizations `Tames.symplecticNormalizationAt` for `J (q x)` at `u x`. -/
theorem continuous_symplecticNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F)
    (hJ : Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun m : M ↦ TangentSpace I m →L[ℝ] TangentSpace I m) (u x)
      ((J (q x)).toEndomorphism (u x)))
    {Φ : ∀ x, F ≃L[ℝ] TangentSpace I (u x)}
    (hΦ : ∀ x v, Φ x (Complex.I • v) = J (q x) (u x) (Φ x v))
    (hΦc : Continuous fun z : X × F ↦ (⟨u z.1, Φ z.1 z.2⟩ : TangentBundle I M)) :
    Continuous fun z : X × F ↦ (⟨u z.1,
      (hτ (q z.1)).symplecticNormalizationAt e (u z.1) (Φ z.1) (hΦ z.1) z.2⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun z ↦ continuousAt_symplecticNormalizationAt hτ e
    hJ.continuousAt hΦ
    (fun v ↦ (hΦc.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousAt)
    z.2

/-- **The symplectic normalizations form a symplectic frame along the map.** Under the hypotheses
of `TauCeti.SmoothTwoForm.continuous_symplecticNormalizationAt`, the symplectic normalizations
`Tames.symplecticNormalizationAt` of the `Φ x`, for `J (q x)` at `u x`, form a symplectic frame
along `u` for the symplectic form `Im ⟪·, ·⟫` of `F`. -/
theorem isSymplecticFrame_symplecticNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F)
    (hJ : Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun m : M ↦ TangentSpace I m →L[ℝ] TangentSpace I m) (u x)
      ((J (q x)).toEndomorphism (u x)))
    {Φ : ∀ x, F ≃L[ℝ] TangentSpace I (u x)}
    (hΦ : ∀ x v, Φ x (Complex.I • v) = J (q x) (u x) (Φ x v))
    (hΦc : Continuous fun z : X × F ↦ (⟨u z.1, Φ z.1 z.2⟩ : TangentBundle I M)) :
    IsSymplecticFrame ω (imInnerSymplecticForm F) u fun x ↦
      (hτ (q x)).symplecticNormalizationAt e (u x) (Φ x) (hΦ x) :=
  ⟨continuous_symplecticNormalizationAt hτ e hJ hΦ hΦc, fun x ↦
    (hτ (q x)).eval₂_symplecticNormalizationAt e (u x) (Φ x) (hΦ x)⟩

end TauCeti.SmoothTwoForm

end
