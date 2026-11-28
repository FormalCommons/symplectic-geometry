/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Lifting diffeomorphisms that are the identity near the centre to the blowup

Let `c` be a smooth chart of a real manifold `M` modelled on `ℂⁿ⁺¹`, around `p₀`, so that the
blowup `Blowup c` is a smooth manifold (`Blowup.instIsManifoldReal`). A diffeomorphism `Φ` of `M`
that is the identity on a neighbourhood of `p₀` lifts to a diffeomorphism `Φ̃` of `Blowup c`
(`SymplecticGeometry.Blowup.liftDiffeomorph`): `Φ̃` is the identity at every point over a fixed
point of `Φ`, in particular on the exceptional divisor, and it is `Φ` on the complement of the
divisor, which is `M \ {p₀}`. So the blowdown `π` intertwines them, `π ∘ Φ̃ = Φ ∘ π`.

The map `Φ̃` is smooth near a point `z` off the divisor because there it is `inl ∘ Φ ∘ π`, and
`inl` is a local diffeomorphism; near a point of the divisor it is the identity, since `Φ` is the
identity near `p₀`. Its inverse is the lift of `Φ.symm`. No holomorphy of `Φ` is needed, unlike
for the lifts of `SymplecticGeometry.BlowupModel.liftPartialDiffeomorph`, since `Φ` is not asked
to act on the directions at `p₀`.

## Main definitions and results

* `SymplecticGeometry.Blowup.liftDiffeomorph c Φ hΦ`: the lift of `Φ`, for
  `hΦ : ∀ᶠ x in 𝓝 p₀, Φ x = x`.
* `SymplecticGeometry.Blowup.liftDiffeomorph_inl`: off the divisor the lift is `Φ`.
* `SymplecticGeometry.Blowup.blowdown_liftDiffeomorph`: the lift lies over `Φ`.
* `SymplecticGeometry.Blowup.liftDiffeomorph_apply_eq_self`: the lift fixes every point over a
  fixed point of `Φ`, and `liftDiffeomorph_apply_of_mem_exceptionalDivisor` every point of the
  divisor; `eqOn_liftDiffeomorph_of_eqOn` restates the first over a set fixed by `Φ`.
* `SymplecticGeometry.Blowup.liftDiffeomorph_symm`: the inverse of the lift of `Φ` is the lift
  of `Φ.symm`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1.
-/

public section

open Filter Set
open scoped LinearAlgebra.Projectivization Manifold ContDiff Topology

namespace SymplecticGeometry

namespace Blowup

open GluedAlong (inl)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  {p₀ : M} (c : BlowupChart (n := n) M p₀)

/-- An injective map that fixes `p₀` sends `M \ {p₀}` into itself. -/
theorem apply_mem_puncturedOpens {Φ : M → M} (hΦ : Function.Injective Φ) (hp₀ : Φ p₀ = p₀)
    (x : puncturedOpens c) : Φ x ∈ puncturedOpens c :=
  (mem_puncturedOpens c).2 fun h ↦ (mem_puncturedOpens c).1 x.property (hΦ (h.trans hp₀.symm))

/-- A point of the blowup off the exceptional divisor is the image under `inl` of its
blowdown. -/
theorem inl_blowdown {z : Blowup c} (hz : blowdown c z ≠ p₀) :
    inl (gluingHomeomorph c) ⟨blowdown c z, (mem_puncturedOpens c).2 hz⟩ = z := by
  have hz' : z ∈ range (inl (gluingHomeomorph c)) := by
    rw [range_inl, mem_compl_iff, ← blowdown_eq_center_iff]
    exact hz
  obtain ⟨x, rfl⟩ := hz'
  simp only [blowdown_inl]

/-- The map underlying the lift of an injective map `Φ` fixing `p₀`: the identity over `p₀`, and
`Φ` through the blowdown elsewhere. -/
private noncomputable def liftFun (Φ : M → M) (hΦ : Function.Injective Φ) (hp₀ : Φ p₀ = p₀)
    (z : Blowup c) : Blowup c :=
  open Classical in
  if hz : blowdown c z = p₀ then z
  else inl (gluingHomeomorph c)
    ⟨Φ (blowdown c z), apply_mem_puncturedOpens c hΦ hp₀ ⟨_, (mem_puncturedOpens c).2 hz⟩⟩

variable {c} {Φ : M → M} (hΦ : Function.Injective Φ) (hp₀ : Φ p₀ = p₀)

private theorem liftFun_of_blowdown_eq {z : Blowup c} (hz : blowdown c z = p₀) :
    liftFun c Φ hΦ hp₀ z = z := by
  simp only [liftFun, hz, dite_true]

private theorem liftFun_inl (x : puncturedOpens c) :
    liftFun c Φ hΦ hp₀ (inl (gluingHomeomorph c) x) =
      inl (gluingHomeomorph c) ⟨Φ x, apply_mem_puncturedOpens c hΦ hp₀ x⟩ := by
  have hx : (x : M) ≠ p₀ := (mem_puncturedOpens c).1 x.property
  simp only [liftFun, blowdown_inl, hx, dite_false]

private theorem blowdown_liftFun (z : Blowup c) :
    blowdown c (liftFun c Φ hΦ hp₀ z) = Φ (blowdown c z) := by
  by_cases hz : blowdown c z = p₀
  · rw [liftFun_of_blowdown_eq hΦ hp₀ hz, hz, hp₀]
  · simp only [liftFun, hz, dite_false, blowdown_inl]

private theorem liftFun_apply_eq_self {z : Blowup c} (h : Φ (blowdown c z) = blowdown c z) :
    liftFun c Φ hΦ hp₀ z = z := by
  by_cases hz : blowdown c z = p₀
  · exact liftFun_of_blowdown_eq hΦ hp₀ hz
  · conv_lhs => rw [← inl_blowdown c hz]
    rw [liftFun_inl]
    conv_rhs => rw [← inl_blowdown c hz]
    simp only [h]

private theorem liftFun_liftFun {Ψ : M → M} (hΨ : Function.Injective Ψ) (hq₀ : Ψ p₀ = p₀)
    (h : ∀ x, Ψ (Φ x) = x) (z : Blowup c) :
    liftFun c Ψ hΨ hq₀ (liftFun c Φ hΦ hp₀ z) = z := by
  by_cases hz : blowdown c z = p₀
  · rw [liftFun_of_blowdown_eq hΦ hp₀ hz, liftFun_of_blowdown_eq hΨ hq₀ hz]
  · conv_lhs => rw [← inl_blowdown c hz]
    rw [liftFun_inl, liftFun_inl]
    conv_rhs => rw [← inl_blowdown c hz]
    simp only [h]

open scoped TauCeti.ComplexManifold in
private theorem contMDiff_liftFun [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
    [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M)]
    (hΦs : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Φ)
    (hΦe : ∀ᶠ x in 𝓝 p₀, Φ x = x) :
    ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (liftFun c Φ hΦ hp₀) := by
  intro z
  by_cases hz : blowdown c z = p₀
  · -- near the divisor the lift is the identity
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ w in 𝓝 z, Φ (blowdown c w) = blowdown c w :=
      (blowdown c).continuous.continuousAt.eventually (hz ▸ hΦe)
    exact hev.mono fun w hw ↦ liftFun_apply_eq_self hΦ hp₀ hw
  · -- off the divisor the lift is `inl ∘ Φ`, read through the local diffeomorphism `inl`
    rw [← inl_blowdown c hz]
    refine ((isLocalDiffeomorph_inl_real c _).contMDiffAt_comp_iff le_rfl).1 ?_
    have hcomp : liftFun c Φ hΦ hp₀ ∘ inl (gluingHomeomorph c) =
        inl (gluingHomeomorph c) ∘ fun x : puncturedOpens c ↦
          (⟨Φ x, apply_mem_puncturedOpens c hΦ hp₀ x⟩ : puncturedOpens c) :=
      funext fun x ↦ liftFun_inl hΦ hp₀ x
    rw [hcomp]
    refine (isLocalDiffeomorph_inl_real c).contMDiff.contMDiffAt.comp _ ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (hΦs _).comp _ contMDiff_subtypeVal.contMDiffAt

variable (c)

section Diffeomorph

variable [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M)]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ M) (hΦ : ∀ᶠ x in 𝓝 p₀, Φ x = x)

/-- **The lift of a diffeomorphism to the blowup.** A diffeomorphism `Φ` of `M` that is the
identity near `p₀` lifts to the diffeomorphism of `Blowup c` that is `Φ` off the exceptional
divisor (`liftDiffeomorph_inl`) and fixes every point over a fixed point of `Φ`
(`liftDiffeomorph_apply_eq_self`). -/
noncomputable def liftDiffeomorph :
    Blowup c ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ Blowup c :=
  have hΦ' : ∀ᶠ x in 𝓝 p₀, Φ.symm x = x :=
    hΦ.mono fun _ hx ↦ (Φ.symm_apply_eq).2 hx.symm
  { toFun := liftFun c Φ Φ.injective hΦ.self_of_nhds
    invFun := liftFun c Φ.symm Φ.symm.injective hΦ'.self_of_nhds
    left_inv := liftFun_liftFun Φ.injective hΦ.self_of_nhds Φ.symm.injective hΦ'.self_of_nhds
      Φ.symm_apply_apply
    right_inv := liftFun_liftFun Φ.symm.injective hΦ'.self_of_nhds Φ.injective hΦ.self_of_nhds
      Φ.apply_symm_apply
    contMDiff_toFun := contMDiff_liftFun Φ.injective hΦ.self_of_nhds Φ.contMDiff hΦ
    contMDiff_invFun := contMDiff_liftFun Φ.symm.injective hΦ'.self_of_nhds
      Φ.symm.contMDiff hΦ' }

-- The map of `liftDiffeomorph c Φ hΦ` is `liftFun`, by definition.
private theorem coe_liftDiffeomorph :
    ⇑(liftDiffeomorph c Φ hΦ) = liftFun c Φ Φ.injective hΦ.self_of_nhds :=
  (rfl)

/-- Off the exceptional divisor, the lift of `Φ` is `Φ`. -/
@[simp]
theorem liftDiffeomorph_inl (x : puncturedOpens c) :
    liftDiffeomorph c Φ hΦ (inl (gluingHomeomorph c) x) =
      inl (gluingHomeomorph c)
        ⟨Φ x, apply_mem_puncturedOpens c Φ.injective hΦ.self_of_nhds x⟩ := by
  rw [coe_liftDiffeomorph, liftFun_inl]

/-- The lift of `Φ` lies over `Φ`. -/
@[simp]
theorem blowdown_liftDiffeomorph (z : Blowup c) :
    blowdown c (liftDiffeomorph c Φ hΦ z) = Φ (blowdown c z) := by
  rw [coe_liftDiffeomorph, blowdown_liftFun]

/-- The lift of `Φ` lies over `Φ`: `π ∘ Φ̃ = Φ ∘ π`. -/
theorem blowdown_comp_liftDiffeomorph :
    blowdown c ∘ liftDiffeomorph c Φ hΦ = Φ ∘ blowdown c :=
  funext (blowdown_liftDiffeomorph c Φ hΦ)

/-- The lift of `Φ` fixes every point whose blowdown is a fixed point of `Φ`. -/
theorem liftDiffeomorph_apply_eq_self {z : Blowup c} (h : Φ (blowdown c z) = blowdown c z) :
    liftDiffeomorph c Φ hΦ z = z := by
  rw [coe_liftDiffeomorph, liftFun_apply_eq_self _ _ h]

/-- The lift of `Φ` is the identity over a set on which `Φ` is the identity. -/
theorem eqOn_liftDiffeomorph_of_eqOn {V : Set M} (hV : EqOn Φ id V) :
    EqOn (liftDiffeomorph c Φ hΦ) id (blowdown c ⁻¹' V) :=
  fun _ hz ↦ liftDiffeomorph_apply_eq_self c Φ hΦ (hV hz)

/-- The lift of `Φ` is the identity on the exceptional divisor. -/
theorem liftDiffeomorph_apply_of_mem_exceptionalDivisor {z : Blowup c}
    (hz : z ∈ exceptionalDivisor c) : liftDiffeomorph c Φ hΦ z = z :=
  liftDiffeomorph_apply_eq_self c Φ hΦ <| by
    rw [(blowdown_eq_center_iff c).2 hz, hΦ.self_of_nhds]

/-- The lift of `Φ` fixes the point `ofDirection c ℓ` of the exceptional divisor. -/
@[simp]
theorem liftDiffeomorph_ofDirection (ℓ : ℙ ℂ (Fin (n + 1) → ℂ)) :
    liftDiffeomorph c Φ hΦ (ofDirection c ℓ) = ofDirection c ℓ :=
  liftDiffeomorph_apply_of_mem_exceptionalDivisor c Φ hΦ (ofDirection_mem_exceptionalDivisor c ℓ)

/-- The inverse of the lift of `Φ` is the lift of `Φ.symm`. -/
theorem liftDiffeomorph_symm (hΦ' : ∀ᶠ x in 𝓝 p₀, Φ.symm x = x) :
    (liftDiffeomorph c Φ hΦ).symm = liftDiffeomorph c Φ.symm hΦ' := by
  ext z
  refine (liftDiffeomorph c Φ hΦ).toEquiv.symm_apply_eq.2 ?_
  rw [Diffeomorph.coe_toEquiv, coe_liftDiffeomorph, coe_liftDiffeomorph]
  exact (liftFun_liftFun _ _ _ _ (fun x ↦ Φ.apply_symm_apply x) z).symm

/-- The lift of the identity is the identity. -/
@[simp]
theorem liftDiffeomorph_refl
    (h : ∀ᶠ x in 𝓝 p₀, Diffeomorph.refl 𝓘(ℝ, Fin (n + 1) → ℂ) M ∞ x = x) :
    liftDiffeomorph c (Diffeomorph.refl 𝓘(ℝ, Fin (n + 1) → ℂ) M ∞) h =
      Diffeomorph.refl 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup c) ∞ :=
  Diffeomorph.ext fun _ ↦ by
    rw [Diffeomorph.coe_refl, id_eq]
    exact liftDiffeomorph_apply_eq_self c _ h (by rw [Diffeomorph.coe_refl, id_eq])

end Diffeomorph

end Blowup

end SymplecticGeometry

end
