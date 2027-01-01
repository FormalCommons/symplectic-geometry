/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FixingSubgroup
import all SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FixingSubgroup

/-!
# Dilations of the projective line and biholomorphisms of the Riemann sphere fixing `0` and `∞`

The dilations `z ↦ a * z` of the projective line `OnePoint 𝕜`, by the units `a : 𝕜ˣ`, are
analytic diffeomorphisms fixing `0` and `∞`: the dilation by `a` is the Möbius transformation
`OnePoint.pglFixingZeroInftyEquiv.symm a` of Tau Ceti, acting through
`Diffeomorph.smulMonoidHom`. Conversely, a biholomorphism of the Riemann sphere `OnePoint ℂ` that
fixes `0` and `∞` is a dilation `z ↦ a * z` by a unit `a : ℂˣ`. This is the specialization to
`b = 0` of Tau Ceti's `Diffeomorph.exists_apply_coe_eq_mul_add`, by which a biholomorphism fixing
`∞` is affine; the group-theoretic counterpart for Möbius transformations is Tau Ceti's
`OnePoint.pglFixingZeroInftyEquiv`.

The same dilation, as the matrix `Diffeomorph.dilation c = diag(c, 1)` acting on `OnePoint 𝕜`,
fixes `0`, and in the chart `invChart` at `∞` it reads as the scaling by `c⁻¹`; the diffeomorphism
`dilationFixingZeroInfty` of a unit `c` acts as this matrix. The file imports
`SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FixingSubgroup` with `import all` as
well, since that copy of Tau Ceti's file does not expose the body of `Diffeomorph.dilation`, which
`Diffeomorph.coe_dilation` states.

## Main definitions

* `OnePoint.dilationFixingZeroInfty`: the homomorphism from `𝕜ˣ` to the `C^n` diffeomorphisms of
  `OnePoint 𝕜` fixing `0` and `∞`, sending `a` to `z ↦ a * z`.

## Main results

* `Diffeomorph.exists_apply_coe_eq_mul`: a biholomorphism of the Riemann sphere fixing `0` and
  `∞` is `z ↦ a * z` on `ℂ` for some `a : ℂˣ`.
* `OnePoint.dilationFixingZeroInfty_apply_coe`,
  `OnePoint.dilationFixingZeroInfty_symm_apply_coe`, `OnePoint.dilationFixingZeroInfty_injective`:
  the dilation by `a` sends `z` to `a * z`, its inverse sends `z` to `a⁻¹ * z`, and distinct units
  give distinct dilations.
* `OnePoint.dilationFixingZeroInfty_surjective`: over `ℂ`, every biholomorphism fixing `0` and `∞`
  is a dilation.
* `Diffeomorph.coe_dilation`: the matrix of `Diffeomorph.dilation c` is `diag(c, 1)`.
* `Diffeomorph.dilation_smul_zero`, `Diffeomorph.dilation_smul_invChart_symm`: the matrix
  `diag(c, 1)` fixes `0`, and reads as `w ↦ c⁻¹ * w` in the chart at `∞`.
* `Diffeomorph.exists_pos_forall_le_norm_exists_norm_lt_dilation_smul_eq`: finitely many
  points other than `∞` are images of points of the unit disc under every large enough dilation.
* `OnePoint.dilationFixingZeroInfty_apply`: the dilation by a unit `a` acts as the matrix
  `diag(a, 1)`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, for the Möbius transformations of the Riemann sphere.
-/

public section

open OnePoint
open scoped Manifold MatrixGroups

namespace Diffeomorph

variable {n : WithTop ℕ∞}

/-- **A biholomorphism of the Riemann sphere fixing `0` and `∞` is a dilation**: it is
`z ↦ a * z` on `ℂ`, for some unit `a`. -/
theorem exists_apply_coe_eq_mul (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (hn : n ≠ 0)
    (h0 : f (0 : ℂ) = (0 : ℂ)) (hinf : f ∞ = ∞) :
    ∃ a : ℂˣ, ∀ z : ℂ, f z = ((a * z : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, b, ha, hab⟩ := f.exists_apply_coe_eq_mul_add hn hinf
  have hb : b = 0 := by simpa using (hab 0).symm.trans h0
  exact ⟨Units.mk0 a ha, fun z ↦ by simp [hab, hb]⟩

section DilationMatrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The matrix of the dilation `Diffeomorph.dilation c` is `diag(c, 1)`. -/
@[simp]
theorem coe_dilation (c : ({0}ᶜ : Set 𝕜)) :
    (dilation c : Matrix (Fin 2) (Fin 2) 𝕜) = !![(c : 𝕜), 0; 0, 1] :=
  (rfl)

variable [DecidableEq 𝕜]

attribute [simp] dilation_smul_coe dilation_smul_infty

/-- The dilation `diag(c, 1)` of the projective line fixes `0`. -/
theorem dilation_smul_zero (c : ({0}ᶜ : Set 𝕜)) :
    dilation c • ((0 : 𝕜) : OnePoint 𝕜) = ((0 : 𝕜) : OnePoint 𝕜) := by
  rw [dilation_smul_coe, mul_zero]

/-- **The dilation `z ↦ c * z` in the chart at `∞`.** Read in the inverted chart `invChart`, the
dilation `diag(c, 1)` of the projective line is the scaling `w ↦ c⁻¹ * w` of `𝕜`. -/
@[simp]
theorem dilation_smul_invChart_symm [ProperSpace 𝕜] (c : ({0}ᶜ : Set 𝕜)) (w : 𝕜) :
    dilation c • invChart.symm w = invChart.symm ((c : 𝕜)⁻¹ * w) := by
  have hc : (c : 𝕜) ≠ 0 := c.property
  rcases eq_or_ne w 0 with rfl | hw
  · rw [mul_zero, invChart_symm_zero, dilation_smul_infty]
  · rw [invChart_symm_of_ne_zero hw, invChart_symm_of_ne_zero (mul_ne_zero (inv_ne_zero hc) hw),
      dilation_smul_coe, mul_inv, inv_inv]

/-- **A large dilation brings finitely many points into the unit disc.** Let `q i`, for `i` in a
finite type, be points of the projective line other than `∞`. Then there is `R > 0` such that,
for every `c` with `R ≤ ‖c‖`, each `q i` is the image under the dilation `diag(c, 1)` of a point
`z` of `𝕜` with `‖z‖ < 1`. -/
theorem exists_pos_forall_le_norm_exists_norm_lt_dilation_smul_eq {ι : Type*} [Finite ι]
    {q : ι → OnePoint 𝕜} (hq : ∀ i, q i ≠ ∞) :
    ∃ R > 0, ∀ c : ({0}ᶜ : Set 𝕜), R ≤ ‖(c : 𝕜)‖ →
      ∀ i, ∃ z : 𝕜, ‖z‖ < 1 ∧ dilation c • (z : OnePoint 𝕜) = q i := by
  choose w hw using fun i ↦ OnePoint.ne_infty_iff_exists.1 (hq i)
  obtain ⟨R, hR, hRw⟩ := (Set.finite_range w).isBounded.subset_ball_lt 0 0
  refine ⟨R, hR, fun c hc i ↦ ⟨(c : 𝕜)⁻¹ * w i, ?_, ?_⟩⟩
  · have hc0 : (c : 𝕜) ≠ 0 := c.property
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hc0), mul_one]
    exact (mem_ball_zero_iff.1 (hRw ⟨i, rfl⟩)).trans_le hc
  · rw [dilation_smul_coe, mul_inv_cancel_left₀ c.property, hw]

end DilationMatrix

end Diffeomorph

namespace OnePoint

section Dilation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]
  {n : WithTop ℕ∞}

variable (𝕜 n) in
/-- **The dilations of the projective line.** The homomorphism sending a unit `a` to the
`C^n` diffeomorphism `z ↦ a * z` of `OnePoint 𝕜`, which fixes `0` and `∞`. It is the action of
the Möbius transformation `pglFixingZeroInftyEquiv.symm a`. -/
noncomputable def dilationFixingZeroInfty :
    𝕜ˣ →* Diffeomorph.fixingSubgroup (I := 𝓘(𝕜)) (n := n) {((0 : 𝕜) : OnePoint 𝕜), ∞} :=
  ((Diffeomorph.smulMonoidHom 𝓘(𝕜) n PGL(2, 𝕜) (OnePoint 𝕜)).comp
      ((fixingSubgroup PGL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞}).subtype.comp
        pglFixingZeroInftyEquiv.symm.toMonoidHom)).codRestrict _ fun a ↦
    Diffeomorph.mem_fixingSubgroup_of_forall fun z hz ↦ by
      rcases hz with rfl | rfl <;> simp

/-- The dilation by `a` is the diffeomorphism of the Möbius transformation
`pglFixingZeroInftyEquiv.symm a`. -/
theorem coe_dilationFixingZeroInfty (a : 𝕜ˣ) :
    (dilationFixingZeroInfty 𝕜 n a : OnePoint 𝕜 ≃ₘ^n⟮𝓘(𝕜), 𝓘(𝕜)⟯ OnePoint 𝕜) =
      Diffeomorph.constSmul 𝓘(𝕜) n (pglFixingZeroInftyEquiv.symm a : PGL(2, 𝕜)) :=
  Diffeomorph.smulMonoidHom_apply _

/-- The dilation by `a` sends `z` to `a * z`. -/
@[simp]
theorem dilationFixingZeroInfty_apply_coe (a : 𝕜ˣ) (z : 𝕜) :
    (dilationFixingZeroInfty 𝕜 n a : OnePoint 𝕜 ≃ₘ^n⟮𝓘(𝕜), 𝓘(𝕜)⟯ OnePoint 𝕜) z =
      ((a * z : 𝕜) : OnePoint 𝕜) := by
  rw [coe_dilationFixingZeroInfty, Diffeomorph.constSmul_apply,
    pglFixingZeroInftyEquiv_symm_smul_coe]

/-- The inverse of the dilation by `a` sends `z` to `a⁻¹ * z`. -/
@[simp]
theorem dilationFixingZeroInfty_symm_apply_coe (a : 𝕜ˣ) (z : 𝕜) :
    (dilationFixingZeroInfty 𝕜 n a : OnePoint 𝕜 ≃ₘ^n⟮𝓘(𝕜), 𝓘(𝕜)⟯ OnePoint 𝕜).symm z =
      ((a⁻¹ * z : 𝕜) : OnePoint 𝕜) := by
  rw [← Diffeomorph.inv_apply, ← Subgroup.coe_inv, ← map_inv, dilationFixingZeroInfty_apply_coe]

/-- **The dilation by `a` is the matrix `diag(a, 1)`**: the diffeomorphism
`dilationFixingZeroInfty` of a unit `a` acts on the projective line as the matrix
`Diffeomorph.dilation ⟨a, a.ne_zero⟩`. -/
theorem dilationFixingZeroInfty_apply (a : 𝕜ˣ) (x : OnePoint 𝕜) :
    (dilationFixingZeroInfty 𝕜 n a : OnePoint 𝕜 ≃ₘ^n⟮𝓘(𝕜), 𝓘(𝕜)⟯ OnePoint 𝕜) x =
      Diffeomorph.dilation ⟨(a : 𝕜), a.ne_zero⟩ • x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => rw [dilationFixingZeroInfty_apply_coe, Diffeomorph.dilation_smul_coe]

/-- Distinct units give distinct dilations, since the dilation by `a` sends `1` to `a`. -/
theorem dilationFixingZeroInfty_injective :
    Function.Injective (dilationFixingZeroInfty 𝕜 n) := fun a b hab ↦ by
  have := congrArg (fun g : Diffeomorph.fixingSubgroup (I := 𝓘(𝕜)) (n := n)
      {((0 : 𝕜) : OnePoint 𝕜), ∞} ↦ (g : OnePoint 𝕜 ≃ₘ^n⟮𝓘(𝕜), 𝓘(𝕜)⟯ OnePoint 𝕜) (1 : 𝕜)) hab
  simpa [Units.ext_iff] using this

end Dilation

/-- **Every biholomorphism of the Riemann sphere fixing `0` and `∞` is a dilation**: for an order
of smoothness `n ≠ 0`, the dilations `dilationFixingZeroInfty ℂ n` exhaust the `C^n`
diffeomorphisms fixing `0` and `∞`. -/
theorem dilationFixingZeroInfty_surjective {n : WithTop ℕ∞} (hn : n ≠ 0) :
    Function.Surjective (dilationFixingZeroInfty ℂ n) := fun f ↦ by
  have hf := Diffeomorph.mem_fixingSubgroup_iff.1 f.property
  obtain ⟨a, ha⟩ := Diffeomorph.exists_apply_coe_eq_mul (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ _) hn
    (hf _ (by simp)) (hf _ (by simp))
  refine ⟨a, Subtype.ext (Diffeomorph.ext fun z ↦ ?_)⟩
  induction z using OnePoint.rec with
  | infty => simp
  | coe z => rw [dilationFixingZeroInfty_apply_coe, ha]

end OnePoint

end
