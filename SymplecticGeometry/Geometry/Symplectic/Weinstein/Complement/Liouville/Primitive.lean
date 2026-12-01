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
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap
import SymplecticGeometry.Data.Bundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection

/-!
# The primitive of the symplectic form away from the zeros of a section

Let `P → M` be a smooth principal `Circle`-bundle with a connection form `α` whose curvature is
`-(2π) σ` for a two-form `σ` on `M`, `k ≠ 0` an integer and `s` a smooth section of
`PowerBundle P k`. On the open set `W = Bundle.nonzeroOpens hs` where `s` does not vanish, the
unit section `u = ‖s‖⁻¹ • s` is smooth, and `D_k u = (i β) • u` for the real one-form
`β = ⟪i u, D_k u⟫`, where `D_k = powerConnection α k`; this is
Tau Ceti's phase form `(powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u`.
Its exterior derivative is
`dβ = k F_α = -2πk σ` (`SymplecticGeometry.mextDeriv_phaseForm_powerConnection_apply`),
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
the phase form does not see the sign
(`CovariantDerivative.phaseForm_smul_of_eventuallyEq_one_or_neg_one`); the naturality of the
phase form (`SymplecticGeometry.phaseForm_powerConnection_mpullback_pullbackLift`) gives the rest.

On a slice where `g` factors as `f ∘ π` through the projection `π` of the bundle `S` of unitary
frames of `PowerBundle (f *ᵖ P) k`, along a map `j : S → X`, and where `ŝ ∘ j` is a positive
multiple of the tautological vector `φ ↦ φ 1`, the unit section of `ŝ` along `j` is that vector,
carried to `PowerBundle P k`. The covariant derivative along `j` for the connection of `g^* α`,
read in `PowerBundle P k`, is then the derivative along `f ∘ π` for that of `α`
(`SymplecticGeometry.phaseForm_powerConnection_mpullback_pullbackLift_apply_mfderiv`), which is the
connection form of `S` for `f^* α`
(`SymplecticGeometry.sphereConnectionForm_mpullback_pullbackLift_apply`).
So the extended form pulls back along `j` to `-(2πk)⁻¹` times that connection form. For the tube
in polar coordinates, `j φ = (φ, 0)` is the slice `r = 0`.

## Main definitions

* `SymplecticGeometry.zeroSetPrimitive`: the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on
  the open set where `s` does not vanish.

## Main results

* `SymplecticGeometry.zeroSetPrimitive_apply`: its value on a tangent vector.
* `SymplecticGeometry.mextDeriv_zeroSetPrimitive`: if the curvature of `α` is `-(2π) σ` and
  `k ≠ 0`, then `dλ_s` is the restriction of `σ` to the open set where `s` does not vanish.
* `SymplecticGeometry.mextDeriv_zeroSetPrimitive_sub_mextDerivₗ`: then `λ_s - dφ` is a
  primitive of that restriction too, for every function `φ` on that open set.
* `SymplecticGeometry.zeroSetPrimitive_apply_mfderiv`: along a smooth map `g` with
  `s ∘ g = r • ŝ`, the pull-back of `λ_s` is, where `s ∘ g` does not vanish, the primitive of
  the pulled-back connection form and of `ŝ`, a smooth form wherever `ŝ` does not vanish.
* `SymplecticGeometry.mem_nonzeroOpens_of_apply_eq_smul`,
  `SymplecticGeometry.mem_nonzeroOpens_of_totalSpaceMk_eq_smul_frame`: `ŝ`, moved into
  `PowerBundle (g *ᵖ P) k`, does not vanish where `s ∘ g` does not, and on a slice of frames as
  below.
* `SymplecticGeometry.zeroSetPrimitive_apply_mfderiv_eq_sphereConnectionForm`: on a slice of
  unitary frames along which `ŝ` is a positive multiple of the tautological vector, the extended
  form pulls back to `-(2πk)⁻¹` times `PowerBundle.sphereConnectionForm`.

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
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

attribute [local instance] finrank_real_complex_fact'

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

/-- At a point where the smooth section `s` does not vanish, the one-form
`-(2πk)⁻¹ β` on `B`, for the phase form
`β = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u` of the unit section
`u = ‖s‖⁻¹ • s`, is smooth. -/
private theorem contMDiffAt_zeroSetPrimitive_aux (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) {x : B} (hx : s x ≠ 0) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y
        ((-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace IB y) ℝ (0 : Fin 1)
            ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
              (fun z ↦ ‖s z‖⁻¹ • s z) y) :
              RoughForm IB B ℝ 1) y)) x := by
  have hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (‖s y‖⁻¹ • s y)) x :=
    (hs x).inv_norm_smul_bundle hx
  exact (contMDiffAt_phaseForm_powerConnection α k hα le_rfl hu
    (eventually_norm_inv_norm_smul_eq_one (hs x) hx)).const_smul_section
    (a := -(2 * Real.pi * k)⁻¹)

variable (α k) in
/-- **The primitive away from the zeros of a section.** For a connection form `α` and a smooth
section `s` of `PowerBundle P k`, the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on the open set
`Bundle.nonzeroOpens hs` where `s` does not vanish, for the unit section `u = ‖s‖⁻¹ • s` and the
real inner product of the fibres; that is, `λ_s = -(2πk)⁻¹ β` for the phase form
`β = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u`. -/
def zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    SmoothForm IB (nonzeroOpens hs) ℝ 1 :=
  ⟨TauCeti.mpullback IB IB Subtype.val
    (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1)
          ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
            (fun z ↦ ‖s z‖⁻¹ • s z) y) :
          RoughForm IB B ℝ 1),
    ((isSmoothForm_def _ _).2 fun x ↦
      (contMDiffAt_zeroSetPrimitive_aux hα hs (mem_nonzeroOpens.1 x.property)).mpullback_form
        (contMDiff_subtypeVal (n := ∞)).contMDiffAt (by simp)).mem_smoothBundleForms⟩

variable (α k) in
/-- `zeroSetPrimitive` is the restriction to the open set where `s` does not vanish of the rough
form `-(2πk)⁻¹ β` on `B`, for the phase form
`β = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u` of the unit section
`u = ‖s‖⁻¹ • s`. -/
theorem coe_zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    (zeroSetPrimitive α k hα hs).val = TauCeti.mpullback IB IB Subtype.val
      (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1)
          ((powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _)
            (fun z ↦ ‖s z‖⁻¹ • s z) y) :
          RoughForm IB B ℝ 1) :=
  (rfl)

variable (α k) in
/-- The value of `zeroSetPrimitive` on a tangent vector `v` at `x`:
`λ_s(v) = -(2πk)⁻¹ β_x v` for the phase form
`β_x = (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) u x`, so
`β_x v = ⟪i u x, D_k u x v⟫` for `u = ‖s‖⁻¹ • s`
(`CovariantDerivative.phaseForm_smul_id_apply`). -/
theorem zeroSetPrimitive_apply (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (x : nonzeroOpens hs) (v : TangentSpace IB x) :
    (zeroSetPrimitive α k hα hs).val x ![v] =
      -(2 * Real.pi * k)⁻¹ *
        (powerConnection α k).phaseForm (fun _ ↦ Complex.I • .id ℝ _) (fun z ↦ ‖s z‖⁻¹ • s z)
          x v := by
  rw [coe_zeroSetPrimitive, mpullback_subtype_val_apply]
  -- The values of the form lie in `Trivial B ℝ x`, whose scalar action is that of `ℝ`.
  exact ContinuousAlternatingMap.smul_apply _ _ _

section Pullback

/-! ### The pull-back of the primitive along a map -/

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  (g : C^∞⟮IX, X; IB, B⟯) {ŝ : Π p, PowerBundle P k (g p)}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [IsManifold IX ∞ X] in
/-- Let `g : X → B` be smooth and `ŝ` a smooth section of `PowerBundle P k` along `g` with
`s (g p) = c • ŝ p` for a real number `c`. If `s` does not vanish at `g p`, then neither does `ŝ`
at `p`, moved into `PowerBundle (g *ᵖ P) k`. -/
theorem mem_nonzeroOpens_of_apply_eq_smul
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p)))
    {p : X} {c : ℝ} (hsc : s (g p) = c • ŝ p) (hx : g p ∈ nonzeroOpens hs) :
    haveI := nonempty_fiber_of_nonempty Circle P
    p ∈ nonzeroOpens
      (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
        g ℂ g.contMDiff hŝ) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [mem_nonzeroOpens, ← norm_ne_zero_iff,
    AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm, norm_ne_zero_iff]
  exact fun h ↦ mem_nonzeroOpens.1 hx (by rw [hsc, h, smul_zero])

variable (α k) in
/-- **The pull-back of the primitive extends across the zeros of the quotient.** Let `g : X → B`
be smooth, `r` a real function on `X`, and `ŝ` a smooth section of `PowerBundle P k` along `g`
with `s (g p) = r p • ŝ p` for all `p`. At a point `p` of `X` whose image `x = g p` lies in the
open set where `s` does not vanish, the value of `zeroSetPrimitive α k` at `x` on
`mfderiv g p v` is the value at `p` on `v` of the primitive of the pulled-back connection form
`g^* α` and of `ŝ`, moved into `PowerBundle (g *ᵖ P) k`; the point `p` lies in the open set
where `ŝ` does not vanish by `mem_nonzeroOpens_of_apply_eq_smul`. The latter form is smooth on
that whole open set, including the points where `r` vanishes. -/
theorem zeroSetPrimitive_apply_mfderiv (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p)))
    {r : X → ℝ} (hsr : ∀ p, s (g p) = r p • ŝ p) {p : X} (hx : g p ∈ nonzeroOpens hs)
    (v : TangentSpace IX p) :
    haveI := nonempty_fiber_of_nonempty Circle P
    (zeroSetPrimitive α k hα hs).val ⟨g p, hx⟩ ![mfderiv IX IB g p v] =
      (zeroSetPrimitive _ k (hα.mpullback_pullbackLift g)
        (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
          g ℂ g.contMDiff hŝ)).val ⟨p, mem_nonzeroOpens_of_apply_eq_smul g hs hŝ (hsr p) hx⟩
        ![v] := by
  have := nonempty_fiber_of_nonempty Circle P
  have hp := mem_nonzeroOpens_of_apply_eq_smul g hs hŝ (hsr p) hx
  -- The comparison of the fibre at `q` of `PowerBundle (g *ᵖ P) k` with that of
  -- `PowerBundle P k` at `g q`.
  let e (q : X) := AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ g q
  have hsmul (q : X) (y : PowerBundle ((g : X → B) *ᵖ P) k q) (c : ℝ) :
      (e q (c • y) : PowerBundle P k (g q)) = c • (e q y : PowerBundle P k (g q)) :=
    map_real_smul (e q) (e q).continuous c y
  set ŝ' : Π q, PowerBundle ((g : X → B) *ᵖ P) k q := fun q ↦ (e q).symm (ŝ q)
  have hsx : s (g p) ≠ 0 := mem_nonzeroOpens.1 hx
  have hrp : r p ≠ 0 := fun h ↦ hsx (by rw [hsr, h, zero_smul])
  -- The function `r` is continuous at `p`: near `p`, it is `⟪ŝ, s ∘ g⟫ / ⟪ŝ, ŝ⟫`.
  have hr : ContinuousAt r p := by
    have hsc : ContMDiffAt IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun q ↦ TotalSpace.mk' (PowerModel k) (g q) (s (g q))) p :=
      (hs (g p)).comp p (g.contMDiff p)
    have hd := ((hŝ p).inner_bundle (hŝ p)).continuousAt
    have hd0 : ⟪ŝ p, ŝ p⟫_ℝ ≠ 0 :=
      inner_self_ne_zero.2 fun h ↦ hsx (by rw [hsr, h, smul_zero])
    refine ((((hŝ p).inner_bundle hsc).continuousAt).div hd hd0).congr ?_
    filter_upwards [hd.eventually_ne hd0] with q hq
    rw [Pi.div_apply, hsr, real_inner_smul_right, mul_div_assoc, div_self hq, mul_one]
  have hu := ((hs (g p)).inv_norm_smul_bundle hsx).mdifferentiableAt (by simp)
  have hŝp : ŝ' p ≠ 0 := mem_nonzeroOpens.1 hp
  have hû := (((AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
    g ℂ g.contMDiff hŝ) p).inv_norm_smul_bundle hŝp
      ).mdifferentiableAt (by simp)
  refine (zeroSetPrimitive_apply α k hα hs ⟨g p, hx⟩ (mfderiv IX IB g p v)).trans
    (Eq.trans ?_ (zeroSetPrimitive_apply _ k (hα.mpullback_pullbackLift g) _ ⟨p, hp⟩ v).symm)
  refine congrArg (fun t ↦ -(2 * Real.pi * k)⁻¹ * t)
    ((phaseForm_powerConnection_mpullback_pullbackLift k g hu v).symm.trans ?_)
  -- The pulled-back unit section of `s` is `|r|⁻¹ r` times the unit section of `ŝ'`.
  have hw : (fun q ↦ (e q).symm (‖s (g q)‖⁻¹ • s (g q))) =
      fun q ↦ (|r q|⁻¹ * r q) • (‖ŝ' q‖⁻¹ • ŝ' q) := by
    funext q
    have hŝq : (e q (ŝ' q) : PowerBundle P k (g q)) = ŝ q :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hn : ‖ŝ' q‖ = ‖ŝ q‖ :=
      (AssociatedBundle.norm_pullbackContinuousLinearEquiv g q _).symm.trans (congrArg norm hŝq)
    apply (e q).injective
    refine (ContinuousLinearEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ (hsmul q _ _).symm)
    refine Eq.trans ?_ (congrArg ((|r q|⁻¹ * r q) • ·) (hsmul q _ _)).symm
    rw [hn, hŝq, hsr, norm_smul, smul_smul]
    refine (congrArg (· • ŝ q) ?_).trans (smul_smul _ _ (ŝ q)).symm
    rw [Real.norm_eq_abs, mul_inv]
    ring
  -- Near `p`, the factor `|r|⁻¹ r` is `1` or `-1`.
  have hc : (∀ᶠ q in 𝓝 p, |r q|⁻¹ * r q = 1) ∨ ∀ᶠ q in 𝓝 p, |r q|⁻¹ * r q = -1 := by
    rcases hrp.lt_or_gt with h | h
    · refine Or.inr ((hr.eventually (gt_mem_nhds h)).mono fun q hq ↦ ?_)
      rw [abs_of_neg hq]
      field_simp [hq.ne]
    · refine Or.inl ((hr.eventually (lt_mem_nhds h)).mono fun q hq ↦ ?_)
      rw [abs_of_pos hq]
      field_simp [hq.ne']
  rw [hw, CovariantDerivative.phaseForm_smul_of_eventuallyEq_one_or_neg_one _ _ hû hc]


variable {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B'] (f : C^∞⟮IB', B'; IB, B⟯)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [IsManifold IX ∞ X]
  [IsManifold IB' ∞ B'] in
/-- Let `e_g y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ g y` and `e_f` the same for
`f`, and suppose that `(g (j φ), ŝ (j φ)) = (f (π φ), e_f (π φ) (c φ • φ 1))` in the total space
of `PowerBundle P k` for every frame `φ`, with `c > 0`. Then the unit vector of `ŝ (j ψ)`, taken
in `PowerBundle (g *ᵖ P) k` and carried back by `e_g`, is the point `e_f (π ψ) (ψ 1)` of the
same total space. -/
private theorem totalSpaceMk_inv_norm_smul_eq_frame
    {j : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ) → X}
    {c : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hj : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, TotalSpace.mk' (PowerModel k) (g (j φ)) (ŝ (j φ)) =
      TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)))
    (ψ : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ)) :
    haveI := nonempty_fiber_of_nonempty Circle P
    TotalSpace.mk' (PowerModel k) (g (j ψ))
      (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℂ g (j ψ) (‖(AssociatedBundle.pullbackContinuousLinearEquiv
          (G := Circle) (P := P) (F := PowerModel k) ℂ g (j ψ)).symm (ŝ (j ψ))‖⁻¹ •
            (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
              (F := PowerModel k) ℂ g (j ψ)).symm (ŝ (j ψ)))) =
      TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm ψ).proj)
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm ψ).proj
          (((ManifoldTotalSpace.homeomorph _ _).symm ψ).snd.frame 1)) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [← AssociatedBundle.pullbackContinuousLinearEquiv_symm_inv_norm_smul]
  refine (congrArg (TotalSpace.mk' (PowerModel k) (g (j ψ)))
    ((AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P) (F := PowerModel k) ℂ
      g (j ψ)).apply_symm_apply _)).trans ?_
  refine (congrArg (fun z : TotalSpace (PowerModel k) (PowerBundle P k) ↦
    TotalSpace.mk' (PowerModel k) z.proj (‖z.snd‖⁻¹ • z.snd)) (hj ψ)).trans
      (congrArg (TotalSpace.mk' (PowerModel k) _) ?_)
  rw [AssociatedBundle.norm_pullbackContinuousLinearEquiv]
  -- `map_real_smul` scales in the fibre of `f *ᵖ PowerBundle P k`, the goal in that of
  -- `PowerBundle P k`; the two scalar actions agree by definition.
  refine (map_real_smul (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ f _) (ContinuousLinearEquiv.continuous _) _ _).symm.trans ?_
  rw [smul_smul]
  simp [norm_smul, abs_of_pos (hc ψ), (hc ψ).ne']

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [IsManifold IX ∞ X]
  [IsManifold IB' ∞ B'] in
/-- Let `e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`, let `φ` be a unitary frame
of `PowerBundle (f *ᵖ P) k` over `y = π φ`, and let `c ≠ 0` be real. If
`(g (j φ), ŝ (j φ)) = (f y, e y (c • φ 1))` in the total space of `PowerBundle P k`, then `ŝ`,
moved into `PowerBundle (g *ᵖ P) k`, does not vanish at `j φ`, since `‖ŝ (j φ)‖ = |c|`. -/
theorem mem_nonzeroOpens_of_totalSpaceMk_eq_smul_frame
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p)))
    {j : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ) → X}
    {φ : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ)}
    {c : ℝ} (hc : c ≠ 0)
    (hj : haveI := nonempty_fiber_of_nonempty Circle P
      TotalSpace.mk' (PowerModel k) (g (j φ)) (ŝ (j φ)) =
      TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (c • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1))) :
    haveI := nonempty_fiber_of_nonempty Circle P
    j φ ∈ nonzeroOpens
      (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
        g ℂ g.contMDiff hŝ) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [mem_nonzeroOpens, ← norm_ne_zero_iff,
    AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm,
    congrArg (fun z : TotalSpace (PowerModel k) (PowerBundle P k) ↦ ‖z.snd‖) hj,
    AssociatedBundle.norm_pullbackContinuousLinearEquiv]
  simp [norm_smul, hc]

attribute [local instance] Bundle.contMDiffFiberBundle_circleFiber in
/-- **The extended primitive on a slice of frames.** Let `g : X → B` be smooth and `ŝ` a smooth
section of `PowerBundle P k` along `g`, moved into `PowerBundle (g *ᵖ P) k`, and let `f : B' → B`
be smooth, with `S` the bundle of unitary frames of `PowerBundle (f *ᵖ P) k` and `π : S → B'` its
projection. Let `j : S → X` be a map with `g (j φ) = f (π φ)` and `ŝ (j φ) = e (π φ) (c φ • φ 1)`
for every frame `φ`, as points of the total space of `PowerBundle P k`, where `c` is a positive
function and `e y = AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y`. Then at a frame `φ`
where `j` is differentiable, the primitive of `g^* α` and `ŝ` takes on
`mfderiv j φ w` the value `-(2πk)⁻¹` times that of the connection form
`PowerBundle.sphereConnectionForm` of `f^* α` on `w`.

For the tube `Φ` around the zero set `Z` of a transverse section, `f` the inclusion of `Z`,
`g = Φ ∘ discBundlePolar _ k` on an open set of the `(φ, r)` where it is smooth, and `ŝ` the
Hadamard quotient along `g`, the map `j φ = (φ, 0)` satisfies these hypotheses
with `c φ = √(c' (π φ))` for the function `c'` of the tube
(`PowerBundle.totalSpaceMk_hadamardQuotient_discBundlePolar_zero`): on the slice `r = 0`, the
extended form is `-(2πk)⁻¹` times the connection form of the frame bundle. -/
theorem zeroSetPrimitive_apply_mfderiv_eq_sphereConnectionForm (hα : IsCircleConnectionForm α)
    (hŝ : ContMDiff IX (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p ↦ TotalSpace.mk' (PowerModel k) (g p) (ŝ p)))
    {j : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ) → X}
    {c : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ) → ℝ}
    (hc : ∀ φ, 0 < c φ)
    (hj : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, TotalSpace.mk' (PowerModel k) (g (j φ)) (ŝ (j φ)) =
      TotalSpace.mk' (PowerModel k) (f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj)
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℂ f ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj
          (c φ • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1)))
    {φ : haveI := nonempty_fiber_of_nonempty Circle P; ManifoldTotalSpace Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle ((f : B' → B) *ᵖ P) k) ℂ)}
    (hjφ : MDifferentiableAt (IB'.prod (𝓡 1)) IX j φ)
    (w : TangentSpace (IB'.prod (𝓡 1)) φ) :
    haveI := nonempty_fiber_of_nonempty Circle P
    (zeroSetPrimitive _ k (hα.mpullback_pullbackLift g)
        (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
          g ℂ g.contMDiff hŝ)).val
          ⟨j φ, mem_nonzeroOpens_of_totalSpaceMk_eq_smul_frame g f hŝ (hc φ).ne' (hj φ)⟩
          ![mfderiv (IB'.prod (𝓡 1)) IX j φ w] =
      -(2 * Real.pi * k)⁻¹ *
        (PowerBundle.sphereConnectionForm (hα.mpullback_pullbackLift f) k).val φ ![w] := by
  have := nonempty_fiber_of_nonempty Circle P
  have hp := mem_nonzeroOpens_of_totalSpaceMk_eq_smul_frame g f hŝ (hc φ).ne' (hj φ)
  have hŝp := mem_nonzeroOpens.1 hp
  have hû := (((AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
    g ℂ g.contMDiff hŝ) (j φ)).inv_norm_smul_bundle hŝp).mdifferentiableAt (by simp)
  refine (zeroSetPrimitive_apply _ k (hα.mpullback_pullbackLift g) _ ⟨j φ, hp⟩ _).trans ?_
  rw [sphereConnectionForm_mpullback_pullbackLift_apply k f hα]
  refine congrArg (fun t ↦ -(2 * Real.pi * k)⁻¹ * t) ?_
  rw [phaseForm_powerConnection_mpullback_pullbackLift_apply_mfderiv k g hjφ hû]
  have hU := totalSpaceMk_inv_norm_smul_eq_frame g f hc hj
  exact TotalSpace.congr_fiber₂ (E := PowerBundle P k) (fun _ v x ↦ ⟪Complex.I • v, x⟫_ℝ) (hU φ)
    (CovariantDerivative.totalSpaceMk_alongMap_congr (powerConnection α k) hU φ w)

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
  rw [mextDeriv_phaseForm_powerConnection_apply α k hα
      (((hs x).inv_norm_smul_bundle hx).of_le (by simp))
      (eventually_norm_inv_norm_smul_eq_one (hs x) hx), hασ]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hc : -(2 * Real.pi * k)⁻¹ * k * -(2 * Real.pi) = 1 := by
    field_simp
  rw [Submodule.coe_smul, Pi.smul_apply, smul_smul, smul_smul, hc, one_smul]

variable (α) in
/-- **The primitive corrected by an exact form is still a primitive.** If the curvature of `α` is
`-(2π) σ` and `k ≠ 0`, then for every function `φ` on the open set where `s` does not vanish,
`d(λ_s - dφ)` is the restriction of `σ` to that set. -/
theorem mextDeriv_zeroSetPrimitive_sub_mextDerivₗ (hα : IsCircleConnectionForm α)
    {σ : SmoothTwoForm IB B} (hασ : hα.curvature = -(2 * Real.pi) • σ) (hk : k ≠ 0)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (φ : SmoothForm IB (nonzeroOpens hs) ℝ 0) :
    TauCeti.mextDeriv (zeroSetPrimitive α k hα hs - mextDerivₗ IB 0 φ).val =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val := by
  rw [← mextDerivₗ_apply, map_sub, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
    LinearMap.zero_apply, sub_zero, mextDerivₗ_apply, mextDeriv_zeroSetPrimitive α hα hασ hk hs]

end SymplecticGeometry

end
