/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Analysis.Complex.RiemannSurface.CriticalPoint
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The lift of the normalization is an immersion, and smooth

For a chart of stable curves `c : CurveChart g n r` and a point `b` of its base, the lift
`CurveChart.normalizationLift c b` of the normalization of the curve over `b` to the smooth locus
is an immersion into the fibre off the flag points: its vertical differential
`CurveChart.verticalDeriv c b z` is injective (`CurveChart.injective_verticalDeriv`), hence a
real linear isomorphism onto the vertical tangent space (`CurveChart.bijective_verticalDeriv`).
The points off the flag points whose lift lies in a given open set form an open set
(`CurveChart.isOpen_compl_flagPointSet_inter_preimage_normalizationLift`). The lift is smooth off
the flag points (`CurveChart.contMDiffAt_normalizationLift`), for every chart, and so is the
lift of positions of auxiliary marks (`CurveChart.contMDiffOn_normalizationLift_comp`).

The proof reads the lift in a holomorphic coordinate of the fibre. Near the image of `z` there is
a map `ψ` to `ℂ` (`NodalCurveFamily.exists_fibreCoordinate`) that is injective on the fibre and
whose differential on vertical vectors is injective and complex linear. Near `z`, off the flag
points, the composite `ψ ∘ normalizationLift c b` is real differentiable with a differential that
commutes with multiplication by `i`, so it is holomorphic by Tau Ceti's
`TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply`, and it is injective, since the
lift is (`CurveChart.eq_of_fibreHomeomorph_mk_eq`). By Tau Ceti's
`TauCeti.RiemannSurface.localMultiplicity_eq_one_iff` it has local multiplicity one at `z`, so by
`TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one` its real differential
at `z` is nonzero. That differential is the differential of `ψ` on vertical vectors after the
vertical differential of the lift, which is therefore nonzero; being complex linear on a complex
line, it is injective (Tau Ceti's `LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero`). This is the
classical fact that an injective holomorphic map of Riemann surfaces is an immersion; Tau Ceti
cites Forster [Forster1981], §2, for this local behaviour of holomorphic maps. The holomorphy of
`ψ` after the lift is `CurveChart.mdifferentiableAt_comp_normalizationLift`, and its differential
is `CurveChart.mfderiv_comp_normalizationLift`.

The same coordinate gives the smoothness of the lift. The coordinate `ψ` has a smooth inverse
`ρ` along the fibre, so near `z` the lift is `ρ` after the holomorphic map `ψ ∘ L`. A
holomorphic map is smooth, by Tau Ceti's `TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt`,
also as a map of real manifolds (`ContMDiffAt.restrictScalars`), hence so is the lift. Only the
differentiability and complex linearity of the lift, which the fields of the chart give, enter.
The proof of [Pardon2016], Theorem 9.2.10, uses this smoothness of the curves of the fibres.

The last section reads the lift in a partial diffeomorphism `σ` from `B × ℂ` to the smooth
locus over the base, such as a fibre chart of `NodalCurveFamily.exists_fibreChart`. Off the flag
points, where the lift lies in the target of `σ`, its fibre coordinate
`ψ z = (σ.symm (normalizationLift c b z)).2` is smooth
(`CurveChart.contMDiffAt_snd_symm_normalizationLift`), as the lift is
(`CurveChart.contMDiffAt_normalizationLift`), with differential the vertical
differential followed by that of `Prod.snd ∘ σ.symm`
(`CurveChart.mfderiv_snd_symm_normalizationLift`). For `σ` over the base, that differential is
injective (`CurveChart.injective_mfderiv_snd_symm_normalizationLift`), as the fibre part of
`σ.symm` is injective on vertical vectors (`NodalCurveFamily.injective_snd_mfderiv_symm`), and
it is complex linear for the fibre structure read in `σ` at `(b, ψ z)`
(`CurveChart.isComplexLinear_mfderiv_snd_symm_normalizationLift`, from
`NodalCurveFamily.isComplexLinear_snd_mfderiv_symm`), and the vertical differential of the lift is
that of `σ` at `(b, ψ z)` after it (`CurveChart.coe_verticalDeriv_eq_verticalDerivInChart`).
For `σ` over the base, `ψ` itself is injective on these points
(`CurveChart.injOn_snd_symm_normalizationLift`), since the lift is. By Tau Ceti's inverse
function theorem `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`, `ψ` is then a smooth local
diffeomorphism at each of these points
(`CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift`), so it has a smooth local inverse
(`IsLocalDiffeomorphAt.localInverse`).

For an isomorphism `φ` from a marked curve to the fibre over `b`, the composite
`z ↦ (σ.symm (normalizationLift c b (φ z))).2` is smooth at each `z` where `φ z` is such a
point (`CurveChart.contMDiffAt_snd_symm_normalizationLift_comp`), as `φ` is, with differential
that of `ψ` after that of `φ`, by the chain rule
(`CurveChart.mfderiv_snd_symm_normalizationLift_comp`). For `σ` over the base it is a smooth local
diffeomorphism there (`CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`), as `φ`
is one (`TauCeti.NodalGluing.AuxiliaryIso.isLocalDiffeomorph_real`).

Conversely, a map `f` from a complex curve into the smooth locus that sends a neighbourhood of
`z` into the fibre over `b` and is holomorphic at `z` for the family
(`NodalCurveFamily.IsHolomorphicAt`) is, near `z`, the lift after a map `φ` into the
normalization that is holomorphic at `z`
(`CurveChart.exists_mdifferentiableAt_normalizationLift_eq`). In a fibre chart, `φ` is the local
inverse of the fibre coordinate of the lift after that of `f`, so it is real differentiable, and
its differential commutes with multiplication by `i` since the vertical differential of the lift
is injective and complex linear.

## References

* [O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer,
  1981][Forster1981]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016]
-/

public section

open Set Topology Filter TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **Off the flag points, the preimage of an open set under the lift is open**: for an open set
`U` of the smooth locus, the points `z` of the normalization of the curve over `b` that are not
flag points and satisfy `CurveChart.normalizationLift c b z ∈ U` form an open set. The flag
points are finitely many, and the lift is continuous off them. -/
theorem isOpen_compl_flagPointSet_inter_preimage_normalizationLift (b : c.B) {U : Set c.Y}
    (hU : IsOpen U) :
    IsOpen ((flagPointSet (c.fibre b).data)ᶜ ∩ c.normalizationLift b ⁻¹' U) :=
  (c.continuousOn_normalizationLift b).isOpen_inter_preimage
    (complFlagPointSet (c.fibre b).data).isOpen hU

/-- **The differential of a map after the lift of the normalization**: off the flag points, for
a map `ψ` from the smooth locus to a real normed space, real differentiable at the lift of `z`,
the real differential of `ψ ∘ normalizationLift c b` at `z` is the differential of `ψ` on
vertical vectors after the vertical differential of the lift. -/
theorem mfderiv_comp_normalizationLift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (b : c.B) {z : Σ i, (c.fibre b).X i} (hz : z ∉ flagPointSet (c.fibre b).data) {ψ : c.Y → E'}
    (hψ : MDifferentiableAt (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E') ψ
      (c.normalizationLift b z)) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E') (ψ ∘ c.normalizationLift b) z).toLinearMap =
      ((mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E') ψ
          (c.normalizationLift b z)).toLinearMap ∘ₗ
        (c.family.verticalSpace (c.normalizationLift b z)).subtype) ∘ₗ c.verticalDeriv b z := by
  rw [mfderiv_comp z hψ (c.mdifferentiableAt_normalizationLift b hz)]
  ext v
  simp [c.coe_verticalDeriv_apply b hz]

/-- **A map that is holomorphic along the fibre is holomorphic after the lift of the
normalization**: off the flag points, for a map `ψ` from the smooth locus to `ℂ`, real
differentiable at the lift of `z`, whose differential there is complex linear on vertical vectors,
from the vertical structure to multiplication by `i`, the composite
`ψ ∘ normalizationLift c b` is holomorphic at `z`. -/
theorem mdifferentiableAt_comp_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) {ψ : c.Y → ℂ}
    (hψ : MDifferentiableAt (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ
      (c.normalizationLift b z))
    (hl : TauCeti.IsComplexLinear (c.family.verticalStructure (c.normalizationLift b z)).toLinearMap
      (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ
          (c.normalizationLift b z)).toLinearMap ∘ₗ
        (c.family.verticalSpace (c.normalizationLift b z)).subtype)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ c.normalizationLift b) z := by
  have hl' : TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ c.normalizationLift b) z).toLinearMap := by
    rw [c.mfderiv_comp_normalizationLift b hz hψ]
    exact hl.comp (c.isComplexLinear_verticalDeriv b hz)
  refine (TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply
    (hψ.comp z (c.mdifferentiableAt_normalizationLift b hz))).2 fun v ↦ ?_
  rw [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (E := ℂ)]
  exact hl'.apply v

/-- **The vertical differential of the lift of the normalization is injective** off the flag
points: at a point `z` of the normalization of the curve over `b` that is not a flag point, the
differential of `CurveChart.normalizationLift c b` at `z`, with values in the vertical tangent
space, is injective. -/
theorem injective_verticalDeriv (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) : Function.Injective (c.verticalDeriv b z) := by
  set L := c.normalizationLift b
  obtain ⟨U, ψ, _, hUo, hzU, hψd, hψi, hψl⟩ := c.family.exists_fibreCoordinate (L z)
  set W := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' U
  have hW : W ∈ 𝓝 z :=
    (c.isOpen_compl_flagPointSet_inter_preimage_normalizationLift b hUo).mem_nhds ⟨hz, hzU⟩
  have hb {z' : Σ i, (c.fibre b).X i} (hz' : z' ∈ W) :
      c.family.proj (c.family.incl (L z')) = c.family.proj (c.family.incl (L z)) :=
    (c.proj_incl_normalizationLift b hz'.1).trans (c.proj_incl_normalizationLift b hz).symm
  have hhol : ∀ z' ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ L) z' := fun z' hz' ↦
    c.mdifferentiableAt_comp_normalizationLift b hz'.1 (hψd _ hz'.2) (hψl _ hz'.2 (hb hz')).1
  have hinj : InjOn (ψ ∘ L) W := by
    intro z₁ hz₁ z₂ hz₂ h
    have hL := hψi ⟨hz₁.2, hb hz₁⟩ ⟨hz₂.2, hb hz₂⟩ h
    refine c.eq_of_fibreHomeomorph_mk_eq hz₁.1 ?_
    rw [← c.incl_normalizationLift b hz₁.1, ← c.incl_normalizationLift b hz₂.1]
    exact congrArg c.family.incl hL
  -- An injective holomorphic function has multiplicity one, so its real differential is nonzero.
  have hev : ∀ᶠ z' in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ L) z' := eventually_of_mem hW hhol
  have hne : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ L) z ≠ 0 := fun h ↦
    (TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one hev).1 h
      ((TauCeti.RiemannSurface.localMultiplicity_eq_one_iff hev).2 ⟨W, hW, hinj⟩)
  -- A complex linear map out of `ℂ` that vanishes at a nonzero vector is zero.
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ hne ?_
  have h0 := LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero (c.verticalDeriv b z)
    (A := (c.family.verticalStructure (L z)).toLinearMap)
    (by simpa using (c.isComplexLinear_verticalDeriv b hz).apply 1)
    (TauCeti.AlmostComplexStructure.apply_apply _) hv0 hv
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw := LinearMap.congr_fun (c.mfderiv_comp_normalizationLift b hz (hψd _ hzU)) w
  have h0w : c.verticalDeriv b z w = 0 := LinearMap.congr_fun h0 w
  simp only [LinearMap.coe_comp, Function.comp_apply, h0w, map_zero] at hw
  simpa using hw

/-- **The lift of the normalization is smooth off the flag points**: at a point `z` of the
normalization of the curve over `b` that is not a flag point, `CurveChart.normalizationLift c b`
is smooth. Near the lift of `z` there is a holomorphic coordinate `ψ` along the fibre, with a
smooth inverse `ρ` along it (`NodalCurveFamily.exists_fibreCoordinate`); `ψ` after the lift is
holomorphic near `z` (`CurveChart.mdifferentiableAt_comp_normalizationLift`), hence smooth, and
the lift is `ρ` after it near `z`. -/
theorem contMDiffAt_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) z := by
  set L := c.normalizationLift b
  obtain ⟨U, ψ, ρ, hUo, hzU, hψd, -, hψl⟩ := c.family.exists_fibreCoordinate (L z)
  set W := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' U
  have hW : W ∈ 𝓝 z :=
    (c.isOpen_compl_flagPointSet_inter_preimage_normalizationLift b hUo).mem_nhds ⟨hz, hzU⟩
  have hb {z' : Σ i, (c.fibre b).X i} (hz' : z' ∈ W) :
      c.family.proj (c.family.incl (L z')) = c.family.proj (c.family.incl (L z)) :=
    (c.proj_incl_normalizationLift b hz'.1).trans (c.proj_incl_normalizationLift b hz).symm
  -- `ψ ∘ L` is holomorphic near `z`, hence smooth as a map of real manifolds.
  have hev : ∀ᶠ z' in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ L) z' :=
    eventually_of_mem hW fun z' hz' ↦
      c.mdifferentiableAt_comp_normalizationLift b hz'.1 (hψd _ hz'.2) (hψl _ hz'.2 (hb hz')).1
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ ∘ L) z := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (n := ∞) (by simp)).2 hev
        |>.restrictScalars ℝ)
  refine ((hψl _ hzU rfl).2.2.1.comp z hs).congr_of_eventuallyEq ?_
  filter_upwards [hW] with z' hz'
  exact ((hψl _ hz'.2 (hb hz')).2.2.2).symm

/-- **The lift of the normalization is smooth on the complement of the flag points**, the form of
`CurveChart.contMDiffAt_normalizationLift` on that open set. -/
theorem contMDiffOn_normalizationLift (b : c.B) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ :=
  fun _ hz ↦ (c.contMDiffAt_normalizationLift b hz).contMDiffWithinAt

/-- **Lifting positions of the auxiliary marks is smooth**: on the positions of `r'` auxiliary
marks of the curve over `b`, the map `x ↦ normalizationLift c b ∘ x` to tuples of points of the
smooth locus is smooth, since the marks are off the flag points, where the lift is smooth
(`CurveChart.contMDiffOn_normalizationLift`). -/
theorem contMDiffOn_normalizationLift_comp {r' : ℕ} (b : c.B) :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin r' ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r' ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : Fin r' → Σ i, (c.fibre b).X i ↦ c.normalizationLift b ∘ x)
      (c.fibre b).marking.auxiliaryPositions :=
  contMDiffOn_pi_iff.2 fun j ↦ (c.contMDiffOn_normalizationLift b).comp contMDiffOn_apply
    fun _ hx ↦ (Marking.mem_auxiliaryPositions_iff.1 hx |>.2 j).1

/-- **The vertical differential of the lift of the normalization is bijective** off the flag
points: at a point `z` of the normalization of the curve over `b` that is not a flag point, the
differential of `CurveChart.normalizationLift c b` at `z` is a real linear isomorphism onto the
vertical tangent space. -/
theorem bijective_verticalDeriv (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) : Function.Bijective (c.verticalDeriv b z) := by
  refine ⟨c.injective_verticalDeriv b hz, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (c.injective_verticalDeriv b hz)
  rw [NodalCurveFamily.finrank_verticalSpace]
  exact Complex.finrank_real_complex

section FibreChart

/-! ### The lift read in a fibre chart -/


variable {c} {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
  (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.B × ℂ) c.Y ∞}
  {b : c.B} {z : Σ i, (c.fibre b).X i}

/-- **The lift of the normalization read in a fibre chart is smooth**: off the flag points,
where the lift lies in the target of `σ`, its fibre coordinate
`z ↦ (σ.symm (normalizationLift c b z)).2` is smooth, since the lift is
(`CurveChart.contMDiffAt_normalizationLift`). -/
theorem contMDiffAt_snd_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z :=
  contMDiffAt_snd.comp z ((σ.symm.contMDiffOn.contMDiffAt (σ.open_target.mem_nhds hzσ)).comp z
    (c.contMDiffAt_normalizationLift b hz))

/-- **The differential of the lift read in a fibre chart**: off the flag points, where the lift
lies in the target of `σ`, the differential of the fibre coordinate
`z ↦ (σ.symm (normalizationLift c b z)).2` is the vertical differential of the lift followed by
the differential of `Prod.snd ∘ σ.symm` on vertical vectors. -/
theorem mfderiv_snd_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z).toLinearMap =
      ((ContinuousLinearMap.snd ℝ (CurveChartModel g n r) ℂ ∘L
          mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
            (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm
            (c.normalizationLift b z)).toLinearMap ∘ₗ
        (c.family.verticalSpace (c.normalizationLift b z)).subtype) ∘ₗ c.verticalDeriv b z := by
  have hσd := σ.symm.mdifferentiableAt (by simp) hzσ
  have hL := c.mdifferentiableAt_normalizationLift b hz
  rw [show (fun z ↦ (σ.symm (c.normalizationLift b z)).2) =
      Prod.snd ∘ σ.symm ∘ c.normalizationLift b from rfl,
    mfderiv_comp z mdifferentiableAt_snd (hσd.comp z hL), mfderiv_comp z hσd hL, mfderiv_snd]
  ext v
  -- Both sides are `(dσ⁻¹ w).2` for the same vector `w`, read at the lift.
  exact congrArg (fun w ↦ (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (c.normalizationLift b z) w).2)
    (c.coe_verticalDeriv_apply b hz v).symm

variable (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
include hσ

/-- Off the flag points, where the lift lies in the target of a partial diffeomorphism `σ` over
the base, the base coordinate of `σ.symm (normalizationLift c b z)` is `b`. -/
theorem fst_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    (σ.symm (c.normalizationLift b z)).1 = b :=
  (σ.fst_symm_apply (f := c.family.proj ∘ c.family.incl) hσ hzσ).trans
    (c.proj_incl_normalizationLift b hz)

/-- Off the flag points, where the lift lies in the target of a partial diffeomorphism `σ` over
the base, the point `(b, (σ.symm (normalizationLift c b z)).2)` lies in the source of `σ`, and
`σ` sends it to the lift. -/
theorem apply_mk_snd_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    (b, (σ.symm (c.normalizationLift b z)).2) ∈ σ.source ∧
      σ (b, (σ.symm (c.normalizationLift b z)).2) = c.normalizationLift b z := by
  have hb : (b, (σ.symm (c.normalizationLift b z)).2) = σ.symm (c.normalizationLift b z) :=
    Prod.ext (fst_symm_normalizationLift hσ hz hzσ).symm rfl
  rw [hb]
  exact ⟨σ.map_target hzσ, σ.right_inv hzσ⟩

/-- **The fibre coordinate of the lift of the normalization is injective** on the points off the
flag points whose lift lies in the target of a partial diffeomorphism `σ` over the base: the map
`z ↦ (σ.symm (normalizationLift c b z)).2` is injective there. -/
theorem injOn_snd_symm_normalizationLift :
    InjOn (fun z ↦ (σ.symm (c.normalizationLift b z)).2)
      ((flagPointSet (c.fibre b).data)ᶜ ∩ c.normalizationLift b ⁻¹' σ.target) := by
  intro z₁ hz₁ z₂ hz₂ h
  refine c.injOn_normalizationLift b hz₁.1 hz₂.1 ?_
  rw [← (apply_mk_snd_symm_normalizationLift hσ hz₁.1 hz₁.2).2,
    ← (apply_mk_snd_symm_normalizationLift hσ hz₂.1 hz₂.2).2]
  exact congrArg (fun w ↦ σ (b, w)) h

/-- **The fibre coordinate of the lift of the normalization has injective differential**: off
the flag points, where the lift lies in the target of a partial diffeomorphism `σ` over the base,
the real differential of `z ↦ (σ.symm (normalizationLift c b z)).2` is injective. -/
theorem injective_mfderiv_snd_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z) := by
  -- The fibre part of `dσ⁻¹` is injective on the vertical space at the lift.
  have hfib : Function.Injective
      ((ContinuousLinearMap.snd ℝ (CurveChartModel g n r) ℂ ∘L
          mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
            (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm
            (c.normalizationLift b z)).toLinearMap ∘ₗ
        (c.family.verticalSpace (c.normalizationLift b z)).subtype) := by
    rw [← σ.right_inv hzσ]
    exact NodalCurveFamily.injective_snd_mfderiv_symm hσ (σ.map_target hzσ)
  rw [← ContinuousLinearMap.coe_coe, mfderiv_snd_symm_normalizationLift hz hzσ]
  exact hfib.comp (c.injective_verticalDeriv b hz)

/-- **The fibre coordinate of the lift of the normalization is a local diffeomorphism.** If `σ` is
a partial diffeomorphism from `B × ℂ` to the smooth locus of the chart over the base, such as a
fibre chart (`NodalCurveFamily.exists_fibreChart`), then at a point `z` of the normalization of
the curve over `b` that is not a flag point, and whose lift lies in the target of `σ`, the map
`z ↦ (σ⁻¹ (normalizationLift c b z)).2` is a smooth local diffeomorphism. Its differential is
injective (`CurveChart.injective_mfderiv_snd_symm_normalizationLift`), and Tau Ceti's inverse
function theorem `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z := by
  set L := c.normalizationLift b
  -- The points off the flag points whose lift lies in the target of `σ` form an open set.
  set s := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' σ.target
  have hs : IsOpen s :=
    c.isOpen_compl_flagPointSet_inter_preimage_normalizationLift b σ.open_target
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (σ.symm (L z)).2) s := fun z hz ↦
    (contMDiffAt_snd_symm_normalizationLift hz.1 hz.2).contMDiffWithinAt
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf hs ⟨hz, hzσ⟩
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_snd_symm_normalizationLift hσ hz hzσ) rfl

/-- **The lift of the normalization read in a fibre chart is holomorphic**: off the flag points,
where the lift lies in the target of a partial diffeomorphism `σ` over the base, the
differential of its fibre coordinate `ψ z = (σ.symm (normalizationLift c b z)).2` is complex
linear, from multiplication by `i` to the fibre structure read in `σ` at `(b, ψ z)`. -/
theorem isComplexLinear_mfderiv_snd_symm_normalizationLift
    (hz : z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b z ∈ σ.target) :
    TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (c.family.verticalStructureInChart σ b (σ.symm (c.normalizationLift b z)).2).toLinearMap
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z).toLinearMap := by
  obtain ⟨hq, hy⟩ := apply_mk_snd_symm_normalizationLift hσ hz hzσ
  -- The structures at `σ (b, w)` and at the lift are compared through the equality of the points.
  have key : ∀ y (_ : σ (b, (σ.symm (c.normalizationLift b z)).2) = y),
      TauCeti.IsComplexLinear (c.family.verticalStructure y).toLinearMap
        (c.family.verticalStructureInChart σ b (σ.symm (c.normalizationLift b z)).2).toLinearMap
        ((ContinuousLinearMap.snd ℝ (CurveChartModel g n r) ℂ ∘L
            mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
              (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm y).toLinearMap ∘ₗ
          (c.family.verticalSpace y).subtype) := by
    rintro _ rfl
    exact NodalCurveFamily.isComplexLinear_snd_mfderiv_symm hσ hq
  rw [mfderiv_snd_symm_normalizationLift hz hzσ]
  exact (key _ hy).comp (c.isComplexLinear_verticalDeriv b hz)

/-- **The vertical differential of the lift in a fibre chart**: off the flag points, where the
lift lies in the target of a partial diffeomorphism `σ` over the base, the vertical differential
of the lift at `z` is the vertical differential of `σ` at `(b, ψ z)` after the differential of
the fibre coordinate `ψ z = (σ.symm (normalizationLift c b z)).2`; both sides are read in the
tangent space of the smooth locus, at the lift and at `σ (b, ψ z)`, which are the same point
(`CurveChart.apply_mk_snd_symm_normalizationLift`). -/
theorem coe_verticalDeriv_eq_verticalDerivInChart (hz : z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b z ∈ σ.target) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (c.verticalDeriv b z v :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b z)) =
      (c.family.verticalDerivInChart σ (b, (σ.symm (c.normalizationLift b z)).2)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (σ (b, (σ.symm (c.normalizationLift b z)).2))) := by
  obtain ⟨hq, hy⟩ := apply_mk_snd_symm_normalizationLift hσ hz hzσ
  -- A vertical vector at the lift is compared with one at `σ (b, w)`, the same point.
  have key : ∀ y (_ : σ (b, (σ.symm (c.normalizationLift b z)).2) = y)
      (u : c.family.verticalSpace y),
      (u : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) y) =
        (c.family.verticalDerivInChart σ (b, (σ.symm (c.normalizationLift b z)).2)
          (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
            (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm y u).2 :
          TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
            (σ (b, (σ.symm (c.normalizationLift b z)).2))) := by
    rintro _ rfl u
    rw [NodalCurveFamily.verticalDerivInChart_snd_mfderiv_symm hσ hq]
  have hv := LinearMap.congr_fun (mfderiv_snd_symm_normalizationLift hz hzσ) v
  simp only [ContinuousLinearMap.coe_coe] at hv
  rw [hv]
  exact key _ hy _

end FibreChart

section HolomorphicMap

/-! ### Holomorphic maps into the smooth locus over a point, read in the normalization -/


variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

/-- **A map into the normalization is holomorphic where its lift is.** Let `φ` be a map from a
complex curve `N` to the normalization of the curve over `b`, real differentiable at `z`, with
`φ z` not a flag point. If near `z` the lift `CurveChart.normalizationLift c b ∘ φ` agrees with a
map `f` into the smooth locus that is holomorphic at `z` for the family
(`NodalCurveFamily.IsHolomorphicAt`), then `φ` is holomorphic at `z`. The vertical differential
of the lift at `φ z` is injective (`CurveChart.injective_verticalDeriv`) and complex linear, so
the differential of `φ` commutes with multiplication by `i` because that of `f` does. -/
theorem mdifferentiableAt_of_normalizationLift_comp_eventuallyEq (b : c.B)
    {φ : N → Σ i, (c.fibre b).X i} {f : N → c.Y} {z : N}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) (hz : φ z ∉ flagPointSet (c.fibre b).data)
    (hf : c.family.IsHolomorphicAt f z) (hLφ : c.normalizationLift b ∘ φ =ᶠ[𝓝 z] f) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z := by
  set L := c.normalizationLift b
  have : IsManifold 𝓘(ℝ, ℂ) ∞ N := (inferInstance : IsManifold 𝓘(ℂ) ∞ N).restrictScalars ℝ
  rw [← TauCeti.isPseudoholomorphicAt_ofComplexManifold_iff (E := ℂ) (E' := ℂ),
    TauCeti.isPseudoholomorphicAt_iff_mfderiv]
  refine ⟨hφ, fun v ↦ ?_⟩
  simp only [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
  have hD (w : TangentSpace 𝓘(ℝ, ℂ) z) :
      (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z w) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (L (φ z))) =
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f z w := by
    rw [c.coe_verticalDeriv_mfderiv_apply b hφ hz]
    exact congrArg (fun D ↦ D w) (hLφ.mfderiv_eq (I := 𝓘(ℝ, ℂ))
      (I' := 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)))
  -- The structures of the fibre at `L (φ z)` and at `f z`, the same point, are compared.
  have key : ∀ y (_ : L (φ z) = y) (a : c.family.verticalSpace (L (φ z)))
      (a' : c.family.verticalSpace y), a.val = a'.val →
      (c.family.verticalStructure y a').val = (c.family.verticalStructure (L (φ z)) a).val := by
    rintro _ rfl a a' h
    rw [Subtype.ext h]
  refine c.injective_verticalDeriv b hz (Subtype.ext ?_)
  refine (hD _).trans ((hf.mfderiv_I_smul v).trans ((key _ hLφ.eq_of_nhds _ _ (hD v)).trans ?_))
  exact congrArg Subtype.val ((c.isComplexLinear_verticalDeriv b hz).apply _).symm

/-- **A holomorphic map into the fibre over `b` factors through the normalization of its
curve.** Let `f` be a map from a complex curve `N` into the smooth locus of the chart that sends
a neighbourhood of `z` into the fibre over `b`, and is holomorphic at `z` for the family
(`NodalCurveFamily.IsHolomorphicAt`). Then there is a map `φ` from `N` to the normalization of
the curve over `b` that is holomorphic at `z` and, near `z`, takes values off the flag points with
`CurveChart.normalizationLift c b (φ w) = f w`. In a fibre chart `σ` around `f z`, `φ` is the
local inverse of the fibre coordinate of the lift
(`CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift`) after the fibre coordinate of `f`,
hence real differentiable, and it is holomorphic by
`CurveChart.mdifferentiableAt_of_normalizationLift_comp_eventuallyEq`. -/
theorem exists_mdifferentiableAt_normalizationLift_eq (b : c.B) {f : N → c.Y} {z : N}
    (hb : ∀ᶠ w in 𝓝 z, c.family.proj (c.family.incl (f w)) = b)
    (hf : c.family.IsHolomorphicAt f z) :
    ∃ φ : N → Σ i, (c.fibre b).X i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z ∧
      ∀ᶠ w in 𝓝 z, φ w ∉ flagPointSet (c.fibre b).data ∧ c.normalizationLift b (φ w) = f w := by
  classical
  set L := c.normalizationLift b
  have hb₀ : c.family.proj (c.family.incl (f z)) = b := hb.self_of_nhds
  set φ : N → Σ i, (c.fibre b).X i := fun w ↦
    if h : c.family.proj (c.family.incl (f w)) = b then c.fibrePoint b (f w) h
    else c.fibrePoint b (f z) hb₀ with hφ_def
  have hφ : ∀ᶠ w in 𝓝 z, φ w ∉ flagPointSet (c.fibre b).data ∧ L (φ w) = f w :=
    hb.mono fun w h ↦ by
      simp only [hφ_def, h, ↓reduceDIte]
      exact ⟨c.fibrePoint_notMem_flagPointSet b h, c.normalizationLift_fibrePoint b h⟩
  refine ⟨φ, ?_, hφ⟩
  obtain ⟨hz₀, hLz₀⟩ := hφ.self_of_nhds
  obtain ⟨-, -, σ, -, -, -, -, hfσ, hσ⟩ := c.family.exists_fibreChart (f z)
  have hz₀σ : L (φ z) ∈ σ.target := hLz₀ ▸ hfσ
  -- The fibre coordinate of the lift is a local diffeomorphism at `φ z`.
  have hψ := isLocalDiffeomorphAt_snd_symm_normalizationLift hσ hz₀ hz₀σ
  set u : N → ℂ := fun w ↦ (σ.symm (f w)).2
  have hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u z :=
    mdifferentiableAt_snd.comp z
      ((σ.symm.mdifferentiableAt (by simp) hfσ).comp z hf.mdifferentiableAt)
  have huz : u z = (σ.symm (L (φ z))).2 := by simp only [u, hLz₀]
  -- Near `z`, `φ` is the local inverse of the fibre coordinate of the lift after `u`, since the
  -- fibre coordinate is injective off the flag points.
  have heq : φ =ᶠ[𝓝 z] hψ.localInverse ∘ u := by
    have hut : Tendsto u (𝓝 z) (𝓝 (σ.symm (L (φ z))).2) := huz ▸ hu.continuousAt.tendsto
    have hs : (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' σ.target ∈ 𝓝 (φ z) :=
      (c.isOpen_compl_flagPointSet_inter_preimage_normalizationLift b σ.open_target).mem_nhds
        ⟨hz₀, hz₀σ⟩
    have hlt : Tendsto hψ.localInverse (𝓝 (σ.symm (L (φ z))).2) (𝓝 (φ z)) := by
      have := hψ.continuousAt_localInverse.tendsto
      rwa [hψ.localInverse_left_inv hψ.localInverse_mem_target] at this
    filter_upwards [hφ, hf.mdifferentiableAt.continuousAt.preimage_mem_nhds
        (σ.open_target.mem_nhds hfσ),
      hut.eventually (hψ.localInverse_open_source.mem_nhds hψ.localInverse_mem_source),
      hut.eventually (hlt.eventually hs)] with w hw hwσ hws hwt
    refine injOn_snd_symm_normalizationLift hσ ⟨hw.1, show L (φ w) ∈ σ.target from hw.2 ▸ hwσ⟩
      hwt ((?_ : _ = u w).trans (hψ.localInverse_right_inv hws).symm)
    -- The fibre coordinate of the lift at `φ w`, unfolded.
    change (σ.symm (L (φ w))).2 = (σ.symm (f w)).2
    rw [hw.2]
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :=
    ((hψ.mdifferentiableAt_localInverse (by simp)).comp_of_eq z hu huz).congr_of_eventuallyEq heq
  exact c.mdifferentiableAt_of_normalizationLift_comp_eventuallyEq b hφd hz₀ hf
    (hφ.mono fun w h ↦ h.2)

end HolomorphicMap

section AuxiliaryIso

/-! ### The lift after an isomorphism of marked curves, read in a fibre chart

For an isomorphism `φ` from a marked curve to the fibre over `b`, the fibre coordinate
`z ↦ (σ.symm (normalizationLift c b (φ z))).2` reads the curve in `σ`. By the chain rule,
where `φ z` is not a flag point and its lift lies in the target of `σ`, it is real
differentiable at `z`, with differential that of the lift read in `σ` after that of `φ`. -/


variable {c} {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.B × ℂ) c.Y ∞}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
  {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking} {z : Σ i, X i}

/-- **The coordinate of a curve in a fibre chart is smooth**: where `φ z` is not a flag point and
its lift lies in the target of `σ`, the map `z ↦ (σ.symm (c.normalizationLift b (φ z))).2` is
smooth at `z`. -/
theorem contMDiffAt_snd_symm_normalizationLift_comp
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b (φ z) ∈ σ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z :=
  (contMDiffAt_snd_symm_normalizationLift hz hzσ).comp z (φ.contMDiff_real z)

/-- **The fibre coordinate along an isomorphism is a local diffeomorphism.** If `σ` is a partial
diffeomorphism from `B × ℂ` to the smooth locus of the chart over the base, and `φ`
is an isomorphism of marked curves onto the fibre over `b`, then at a point `z₀` such that `φ z₀`
is not a flag point and its lift lies in the target of `σ`, the map
`z ↦ (σ⁻¹ (normalizationLift c b (φ z))).2` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift_comp
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {z₀ : Σ i, X i}
    (hz₀ : φ z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b (φ z₀) ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z₀ :=
  (φ.isLocalDiffeomorph_real z₀).comp
    (hg := isLocalDiffeomorphAt_snd_symm_normalizationLift hσ hz₀ hσz₀)

/-- The differential of the coordinate of a curve in a fibre chart is that of the lift of the
normalization read in the chart, after the differential of `φ`. -/
theorem mfderiv_snd_symm_normalizationLift_comp
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b (φ z) ∈ σ.target) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) (φ z) ∘L
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :=
  mfderiv_comp (g := fun z ↦ (σ.symm (c.normalizationLift b z)).2) z
    ((contMDiffAt_snd_symm_normalizationLift hz hzσ).mdifferentiableAt (by simp))
    (φ.mdifferentiableAt_real z)

end AuxiliaryIso

end CurveChart

end SymplecticGeometry

end
