/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Pullback
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback

/-!
# The primitive of the symplectic form away from the zeros of a section

Let `P → M` be a smooth principal `Circle`-bundle with a connection form `α` whose curvature is
`-(2π) σ` for a two-form `σ` on `M`, `k ≠ 0` an integer and `s` a smooth section of
`PowerBundle P k`. On the open set `W = Bundle.nonzeroOpens hs` where `s` does not vanish, the
unit section `u = ‖s‖⁻¹ • s` is smooth, and `D_k u = (i β) • u` for the real one-form
`β = ⟪i u, D_k u⟫`, where `D_k = powerConnection α k`; this is
`SymplecticGeometry.connectionCovector α k u`. Its exterior derivative is
`dβ = k F_α = -2πk σ` (`SymplecticGeometry.mextDeriv_connectionCovector_apply`),
so `λ_s = -(2πk)⁻¹ β` is a primitive of the restriction of `σ` to `W`. This is the one-form of
Giroux's proof of Lemma 12, the Liouville form whose dual field is a pseudogradient of
`-log ‖s‖`, and that of Giroux's Section A on the complement of a transverse zero set.

The form is defined on `M` and restricted to `W` along the inclusion: `W` is an open subset, so
its tangent spaces are those of `M` and the restriction does not change the values
(`TauCeti.mpullback_subtype_val_apply`). Tau Ceti's `TauCeti.mpullback_mextDeriv_at` moves the
exterior derivative through the restriction, at each point of `W` where the form on `M` is of
class `C¹`. No transversality of `s` is used.

Along a smooth map `g : X → M`, if `s ∘ g = r • ŝ` for a real function `r` and a smooth section
`ŝ` of `PowerBundle P k` along `g`, as for the Hadamard quotient of `s` along the tube in polar
coordinates (`Geometry/Symplectic/Weinstein/Complement/Liouville/PolarQuotient.lean`), the
pull-back of `λ_s` extends across the zeros of `r`: moved into `PowerBundle (g *ᵖ P) k`, the
section `ŝ` has its own primitive for the pulled-back connection form `g^* α`, which is smooth
wherever `ŝ` does not vanish, and it agrees with the pull-back of `λ_s` where `s ∘ g` does not
vanish. Near such a point `r` has a constant sign, so the pull-back of `u` is `± ‖ŝ‖⁻¹ • ŝ`, and
the connection covector does not see the sign (`SymplecticGeometry.connectionCovector_neg`); the
naturality of the connection covector
(`SymplecticGeometry.connectionCovector_mpullback_pullbackLift`) gives the rest.

## Main definitions

* `SymplecticGeometry.zeroSetPrimitive`: the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on
  the open set where `s` does not vanish.

## Main results

* `SymplecticGeometry.zeroSetPrimitive_apply`: its value on a tangent vector.
* `SymplecticGeometry.mextDeriv_zeroSetPrimitive`: if the curvature of `α` is `-(2π) σ` and
  `k ≠ 0`, then `dλ_s` is the restriction of `σ` to the open set where `s` does not vanish.
* `SymplecticGeometry.zeroSetPrimitive_apply_mfderiv`: along a smooth map `g` with
  `s ∘ g = r • ŝ`, the pull-back of `λ_s` is, where `s ∘ g` does not vanish, the primitive of
  the pulled-back connection form and of `ŝ`, a smooth form wherever `ŝ` does not vanish.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, proof of
  Lemma 12, and Section A (the pull-back along the tube).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff Topology InnerProductSpace

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [∀ b, Nonempty (P b)]

attribute [local instance] finrank_real_complex_fact'

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

/-- At a point where the smooth section `s` does not vanish, the one-form
`-(2πk)⁻¹ β` on `B`, for the connection covector `β = connectionCovector α k u` of the unit
section `u = ‖s‖⁻¹ • s`, is smooth. -/
private theorem contMDiffAt_zeroSetPrimitive_aux (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) {x : B} (hx : s x ≠ 0) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y
        ((-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace IB y) ℝ (0 : Fin 1)
            (connectionCovector α k (fun z ↦ ‖s z‖⁻¹ • s z) y) : RoughForm IB B ℝ 1) y)) x := by
  have hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (‖s y‖⁻¹ • s y)) x :=
    (hs x).inv_norm_smul_bundle hx
  exact (contMDiffAt_connectionCovector α k hα le_rfl hu
    (eventually_norm_inv_norm_smul_eq_one (hs x) hx)).const_smul_section
    (a := -(2 * Real.pi * k)⁻¹)

variable (α k) in
/-- **The primitive away from the zeros of a section.** For a connection form `α` and a smooth
section `s` of `PowerBundle P k`, the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on the open set
`Bundle.nonzeroOpens hs` where `s` does not vanish, for the unit section `u = ‖s‖⁻¹ • s` and the
real inner product of the fibres; that is, `λ_s = -(2πk)⁻¹ β` for the connection covector
`β = connectionCovector α k u`. -/
def zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    SmoothForm IB (nonzeroOpens hs) ℝ 1 :=
  ⟨TauCeti.mpullback IB IB Subtype.val
    (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1) (connectionCovector α k (fun z ↦ ‖s z‖⁻¹ • s z) y) :
          RoughForm IB B ℝ 1),
    ((isSmoothForm_def _ _).2 fun x ↦
      (contMDiffAt_zeroSetPrimitive_aux hα hs (mem_nonzeroOpens.1 x.property)).mpullback_form
        (contMDiff_subtypeVal (n := ∞)).contMDiffAt (by simp)).mem_smoothBundleForms⟩

variable (α k) in
/-- `zeroSetPrimitive` is the restriction to the open set where `s` does not vanish of the rough
form `-(2πk)⁻¹ β` on `B`, for the connection covector `β = connectionCovector α k u` of the unit
section `u = ‖s‖⁻¹ • s`. -/
theorem coe_zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    (zeroSetPrimitive α k hα hs).val = TauCeti.mpullback IB IB Subtype.val
      (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1) (connectionCovector α k (fun z ↦ ‖s z‖⁻¹ • s z) y) :
          RoughForm IB B ℝ 1) :=
  (rfl)

variable (α k) in
/-- The value of `zeroSetPrimitive` on a tangent vector `v` at `x`:
`λ_s(v) = -(2πk)⁻¹ β_x v` for the connection covector `β_x = connectionCovector α k u x`, so
`β_x v = ⟪i u x, D_k u x v⟫` for `u = ‖s‖⁻¹ • s` (`connectionCovector_apply`). -/
theorem zeroSetPrimitive_apply (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (x : nonzeroOpens hs) (v : TangentSpace IB x) :
    (zeroSetPrimitive α k hα hs).val x ![v] =
      -(2 * Real.pi * k)⁻¹ * connectionCovector α k (fun z ↦ ‖s z‖⁻¹ • s z) x v := by
  rw [coe_zeroSetPrimitive, mpullback_subtype_val_apply]
  -- The values of the form lie in `Trivial B ℝ x`, whose scalar action is that of `ℝ`.
  exact ContinuousAlternatingMap.smul_apply _ _ _

section Pullback

/-! ### The pull-back of the primitive along a map -/

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  (g : C^∞⟮IX, X; IB, B⟯) {ŝ : Π p, PowerBundle P k (g p)}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [IsManifold IX ∞ X] in
/-- A smooth section `ŝ` of `PowerBundle P k` along a smooth map `g`, moved into the pull-back
bundle `PowerBundle (g *ᵖ P) k` by the comparison
`AssociatedBundle.pullbackContinuousLinearEquiv ℂ g`, is a smooth section of it. -/
theorem contMDiff_pullbackContinuousLinearEquiv_symm_powerBundle
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p))) :
    ContMDiff IX (IX.prod 𝓘(ℝ, PowerModel k)) ∞ (fun p ↦ TotalSpace.mk' (PowerModel k) p
      ((AssociatedBundle.pullbackContinuousLinearEquiv ℂ g p).symm (ŝ p) :
        PowerBundle ((g : X → B) *ᵖ P) k p)) :=
  (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm (n := ∞)
    (IB' := IX) (𝕜' := ℂ) (f := g) (G := Circle) (P := P) (F := PowerModel k)).comp
      ((Bundle.Pullback.contMDiff_iff g g.contMDiff (q := fun p ↦
        (⟨p, ŝ p⟩ : TotalSpace (PowerModel k) ((g : X → B) *ᵖ (PowerBundle P k))))).2
          ⟨contMDiff_id, hŝ⟩)

variable (α k) in
/-- **The pull-back of the primitive extends across the zeros of the quotient.** Let `g : X → B`
be smooth, `r` a real function on `X`, and `ŝ` a smooth section of `PowerBundle P k` along `g`
with `s (g p) = r p • ŝ p` for all `p`. At a point `p` of `X` where `ŝ` does not vanish and whose
image `x = g p` lies in the open set where `s` does not vanish, if `r` is continuous at `p`, the
value of `zeroSetPrimitive α k` at `x` on `mfderiv g p v` is the value at `p` on `v` of the
primitive of the pulled-back connection form `g^* α` and of `ŝ`, moved into
`PowerBundle (g *ᵖ P) k`. The latter form is smooth on the whole open set where `ŝ` does not
vanish, including the points where `r` vanishes. -/
theorem zeroSetPrimitive_apply_mfderiv (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p)))
    {r : X → ℝ} (hsr : ∀ p, s (g p) = r p • ŝ p) {p : X} (hx : g p ∈ nonzeroOpens hs)
    (hp : p ∈ nonzeroOpens (contMDiff_pullbackContinuousLinearEquiv_symm_powerBundle g hŝ))
    (hr : ContinuousAt r p) (v : TangentSpace IX p) :
    (zeroSetPrimitive α k hα hs).val ⟨g p, hx⟩ ![mfderiv IX IB g p v] =
      (zeroSetPrimitive _ k (hα.mpullback_pullbackLift g)
        (contMDiff_pullbackContinuousLinearEquiv_symm_powerBundle g hŝ)).val ⟨p, hp⟩ ![v] := by
  -- The comparison `e q` of the fibre at `q` of `PowerBundle (g *ᵖ P) k` with that of
  -- `PowerBundle P k` at `g q` preserves norms and real multiples.
  have hnorm (q : X) (y : PowerBundle ((g : X → B) *ᵖ P) k q) :
      ‖(AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ g q y : PowerBundle P k (g q))‖ = ‖y‖ := by
    rw [AssociatedBundle.pullbackContinuousLinearEquiv_apply]
    exact AssociatedBundle.norm_pullbackEquiv g q y
  have hsmul (q : X) (y : PowerBundle ((g : X → B) *ᵖ P) k q) (c : ℝ) :
      (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ g q (c • y) : PowerBundle P k (g q)) =
      c • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ g q y : PowerBundle P k (g q)) := by
    have h := (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℝ g q).map_smul c y
    simp only [AssociatedBundle.pullbackContinuousLinearEquiv_apply] at h ⊢
    exact h
  set ŝ' : Π q, PowerBundle ((g : X → B) *ᵖ P) k q := fun q ↦
    (AssociatedBundle.pullbackContinuousLinearEquiv ℂ g q).symm (ŝ q)
  have hsx : s (g p) ≠ 0 := mem_nonzeroOpens.1 hx
  have hrp : r p ≠ 0 := fun h ↦ hsx (by rw [hsr, h, zero_smul])
  have hu := ((hs (g p)).inv_norm_smul_bundle hsx).mdifferentiableAt (by simp)
  have hŝp : ŝ' p ≠ 0 := mem_nonzeroOpens.1 hp
  have hû := (((contMDiff_pullbackContinuousLinearEquiv_symm_powerBundle g hŝ) p
    ).inv_norm_smul_bundle hŝp).mdifferentiableAt (by simp)
  refine (zeroSetPrimitive_apply α k hα hs ⟨g p, hx⟩ (mfderiv IX IB g p v)).trans
    (Eq.trans ?_ (zeroSetPrimitive_apply _ k (hα.mpullback_pullbackLift g) _ ⟨p, hp⟩ v).symm)
  refine congrArg (fun t ↦ -(2 * Real.pi * k)⁻¹ * t)
    ((connectionCovector_mpullback_pullbackLift k g hα hu v).symm.trans ?_)
  -- The pulled-back unit section of `s` is `|r|⁻¹ r` times the unit section of `ŝ'`.
  have hw (q : X) : (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℂ g q).symm (‖s (g q)‖⁻¹ • s (g q)) =
        (|r q|⁻¹ * r q) • (‖ŝ' q‖⁻¹ • ŝ' q) := by
    have hŝq : (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ g q (ŝ' q) : PowerBundle P k (g q)) = ŝ q :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hn : ‖ŝ' q‖ = ‖ŝ q‖ := (hnorm q _).symm.trans (congrArg norm hŝq)
    apply (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℂ g q).injective
    refine (ContinuousLinearEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ (hsmul q _ _).symm)
    refine Eq.trans ?_ (congrArg ((|r q|⁻¹ * r q) • ·) (hsmul q _ _)).symm
    rw [hn, hŝq, hsr, norm_smul, smul_smul]
    refine (congrArg (· • ŝ q) ?_).trans (smul_smul _ _ (ŝ q)).symm
    rw [Real.norm_eq_abs, mul_inv]
    ring
  -- Near `p`, the factor `|r|⁻¹ r` is a constant `ε = ± 1`.
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ q in 𝓝 p, |r q|⁻¹ * r q = ε := by
    rcases hrp.lt_or_gt with h | h
    · refine ⟨-1, Or.inr rfl, (hr.eventually (gt_mem_nhds h)).mono fun q hq ↦ ?_⟩
      rw [abs_of_neg hq]
      field_simp [hq.ne]
    · refine ⟨1, Or.inl rfl, (hr.eventually (lt_mem_nhds h)).mono fun q hq ↦ ?_⟩
      rw [abs_of_pos hq]
      field_simp [hq.ne']
  have heq : (fun q ↦ (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℂ g q).symm (‖s (g q)‖⁻¹ • s (g q)))
        =ᶠ[𝓝 p] ε • fun q ↦ ‖ŝ' q‖⁻¹ • ŝ' q :=
    hεr.mono fun q hq ↦ (hw q).trans (congrArg (· • _) hq)
  have hεû := hû.const_smul_section ε
  rw [connectionCovector_congr_of_eventuallyEq _ k (hεû.congr_of_eventuallyEq (heq.mono fun q hq ↦
    congrArg (TotalSpace.mk' (PowerModel k) q) hq)) hεû heq]
  rcases hε with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, connectionCovector_neg]

end Pullback

variable [CompleteSpace EB] [IB.Boundaryless]

variable (α) in
/-- **The primitive away from the zeros of a section is a primitive.** Let `α` be a connection
form with curvature `-(2π) σ`, `k ≠ 0` and `s` a smooth section of `PowerBundle P k`. Then
`dλ_s = σ` on the open set where `s` does not vanish, for the restriction of `σ` to it. -/
theorem mextDeriv_zeroSetPrimitive (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm IB B}
    (hασ : hα.curvature = -(2 * Real.pi) • σ) (hk : k ≠ 0)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    TauCeti.mextDeriv (zeroSetPrimitive α k hα hs).val =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val := by
  funext x
  have hx : s x ≠ 0 := mem_nonzeroOpens.1 x.property
  rw [SmoothForm.coe_mpullback_subtype_val_apply, coe_zeroSetPrimitive,
    ← mpullback_mextDeriv_at contMDiff_subtypeVal.contMDiffAt
      ((contMDiffAt_zeroSetPrimitive_aux hα hs hx).of_le (by simp)),
    mpullback_subtype_val_apply, mextDeriv_smul, Pi.smul_apply]
  rw [mextDeriv_connectionCovector_apply α k hα
      (((hs x).inv_norm_smul_bundle hx).of_le (by simp))
      (eventually_norm_inv_norm_smul_eq_one (hs x) hx), hασ]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hc : -(2 * Real.pi * k)⁻¹ * k * -(2 * Real.pi) = 1 := by
    field_simp
  rw [Submodule.coe_smul, Pi.smul_apply, smul_smul, smul_smul, hc, one_smul]

end SymplecticGeometry

end
