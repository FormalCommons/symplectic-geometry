/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
import SymplecticGeometry.Geometry.Diffeomorphism.Smoothing
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.FundamentalGroup
import SymplecticGeometry.Geometry.Diffeomorphism.Topology
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Topology.Homotopy.Homotopic.PathComponent

/-!
# Smooth loops in `Diff⁺(S²)` up to smooth homotopy

Every loop `γ : AddCircle 1 → diffPlus` whose uncurried map `(θ, x) ↦ γ θ x` is smooth is
homotopic, through a family `h : ℝ → AddCircle 1 → diffPlus` that is jointly smooth in
`(t, θ, x)` together with its inverses, to the loop `θ ↦ γ 0 * rotationLoop ε θ` with `ε = 0` or
`ε = 1`. This is Smale's theorem in the form that the clutching of sphere bundles over surfaces
uses (the hypotheses of `SymplecticGeometry.exists_diffeomorph_of_homotopic_clutching`).

## Main results

* `SymplecticGeometry.exists_contMDiff_homotopy_mul_rotationLoop`: a smooth loop in `diffPlus` is
  smoothly homotopic in `diffPlus` to a constant times the rotation loop of degree `0` or `1`.

## Implementation notes

A jointly smooth family of diffeomorphisms is continuous for the weak Whitney topology
(`ContMDiffOn.continuousOn_diffeomorphWeakWhitney`), so
`SymplecticGeometry.exists_homotopic_mul_rotationLoop` gives a continuous homotopy from `γ` to
`θ ↦ γ 0 * rotationLoop ε θ`. Reparametrized in time so that it is constant for `t ≤ 1/3` and
for `t ≥ 2/3`, it is a continuous family over `ℝ × AddCircle 1` that is jointly smooth near
`(Iic 0 ∪ Ici 1) × AddCircle 1`, and `ContinuousMap.exists_contMDiff_uncurry_homotopyRel_diff`
smooths it relative to that set. The smoothing homotopy starts in `diffPlus`, which is clopen
(`SymplecticGeometry.isClopen_diffPlus`), so it ends there, and the inverses are smooth by Tau
Ceti's `Diffeomorph.contMDiff_symm_family`. The same steps prove
`Diffeomorph.exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends` for families over a band.

## References

* [S. Smale, *Diffeomorphisms of the 2-sphere*][Smale1959].
-/

public section

open Set
open scoped Manifold ContDiff unitInterval TauCeti.ComplexManifold
  TauCeti.DiffeomorphWeakWhitney

namespace SymplecticGeometry

/-- **Smooth loops in `Diff⁺(S²)` up to smooth homotopy.** Let `γ : AddCircle 1 → diffPlus` be a
loop of orientation preserving diffeomorphisms of the Riemann sphere whose uncurried map
`(θ, x) ↦ γ θ x` is smooth. Then for `ε = 0` or `ε = 1` there is a family
`h : ℝ → AddCircle 1 → diffPlus` with `h 0 = γ` and `h 1 θ = γ 0 * rotationLoop ε θ`, whose
uncurried maps `(t, θ, x) ↦ h t θ x` and `(t, θ, x) ↦ (h t θ)⁻¹ x` are smooth. -/
theorem exists_contMDiff_homotopy_mul_rotationLoop {γ : AddCircle (1 : ℝ) → diffPlus}
    (hγ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : AddCircle (1 : ℝ) × OnePoint ℂ ↦
      (γ p.1 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2) :
    ∃ (ε : ℤ) (h : ℝ → AddCircle (1 : ℝ) → diffPlus), (ε = 0 ∨ ε = 1) ∧ h 0 = γ ∧
      (∀ θ, h 1 θ = γ 0 * rotationLoop ε θ) ∧
      ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × AddCircle (1 : ℝ)) × OnePoint ℂ ↦
          (h p.1.1 p.1.2 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2) ∧
      ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × AddCircle (1 : ℝ)) × OnePoint ℂ ↦
          ((h p.1.1 p.1.2)⁻¹ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2) := by
  -- A continuous homotopy from `γ` to a translated rotation loop.
  have hγc : Continuous γ := continuous_induced_rng.2 <| continuousOn_univ.1 <|
    (hγ.contMDiffOn (s := univ ×ˢ univ)).continuousOn_diffeomorphWeakWhitney isOpen_univ
  obtain ⟨ε, hε, ⟨H⟩⟩ := exists_homotopic_mul_rotationLoop ⟨γ, hγc⟩
  -- Reparametrized in time, it is constant for `t ≤ 1/3` and for `t ≥ 2/3`.
  let ρ : ℝ → I := fun t ↦ projIcc 0 1 zero_le_one (3 * t - 1)
  have hρ : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  let G : C(ℝ × AddCircle (1 : ℝ), TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) :=
    ⟨fun p ↦ H (ρ p.1, p.2), continuous_subtypeVal.comp
      (H.continuous.comp ((hρ.comp continuous_fst).prodMk continuous_snd))⟩
  have hG0 {p : ℝ × AddCircle (1 : ℝ)} (hp : p.1 < 1 / 3) : G p = γ p.2 := by
    have : ρ p.1 = 0 := projIcc_of_le_left _ (by linarith)
    simp [G, this]
  have hG1 {p : ℝ × AddCircle (1 : ℝ)} (hp : 2 / 3 < p.1) :
      G p = (γ 0 * rotationLoop ε p.2 : diffPlus) := by
    have : ρ p.1 = 1 := projIcc_of_right_le _ (by linarith)
    simp [G, this]
  -- It is jointly smooth near the two ends `t ≤ 0` and `t ≥ 1`.
  let C : Set (ℝ × AddCircle (1 : ℝ)) := (Iic 0 ∪ Ici 1) ×ˢ univ
  let U : Set (ℝ × AddCircle (1 : ℝ)) := (Iio (1 / 3) ∪ Ioi (2 / 3)) ×ˢ univ
  have hC : IsClosed C := (isClosed_Iic.union isClosed_Ici).prod isClosed_univ
  have hCU : C ⊆ U := prod_mono (union_subset_union (Iic_subset_Iio.2 (by norm_num))
    (Ici_subset_Ioi.2 (by norm_num))) subset_rfl
  have hUo : IsOpen U := (isOpen_Iio.union isOpen_Ioi).prod isOpen_univ
  have hGU : ContMDiffOn ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (ℝ × AddCircle (1 : ℝ)) × OnePoint ℂ ↦ G q.1 q.2) (U ×ˢ univ) := by
    rintro q ⟨⟨hq | hq, -⟩, -⟩
    · refine ContMDiffAt.contMDiffWithinAt <|
        (hγ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
          |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage (continuous_fst.comp continuous_fst)).mem_nhds hq]
        with q' hq'
      simp [hG0 hq']
    · refine ContMDiffAt.contMDiffWithinAt <|
        ((γ 0 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).contMDiff.comp
          ((contMDiff_uncurry_rotationLoop ε).comp
            ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))).contMDiffAt
          |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)).mem_nhds hq]
        with q' hq'
      simp [hG1 hq']
  -- Smooth it relative to the ends; the smoothing stays in the clopen set `diffPlus`.
  obtain ⟨γ', hγ', ⟨K⟩⟩ := G.exists_contMDiff_uncurry_homotopyRel_diff hC
    (hUo.mem_nhdsSet.2 hCU) hGU
  have hmem (p : ℝ × AddCircle (1 : ℝ)) : γ' p ∈ diffPlus := by
    simpa using K.toHomotopy.apply_mem isClopen_diffPlus.pathComponent_subset
      (H (ρ p.1, p.2)).property 1
  have hγ'0 (θ : AddCircle (1 : ℝ)) : γ' (0, θ) = γ θ :=
    (K.fst_eq_snd (show ((0 : ℝ), θ) ∈ C by simp [C])).symm.trans (hG0 (by norm_num))
  have hγ'1 (θ : AddCircle (1 : ℝ)) : γ' (1, θ) = (γ 0 * rotationLoop ε θ : diffPlus) :=
    (K.fst_eq_snd (show ((1 : ℝ), θ) ∈ C by simp [C])).symm.trans (hG1 (by norm_num))
  refine ⟨ε, fun t θ ↦ ⟨γ' (t, θ), hmem _⟩, hε, funext fun θ ↦ Subtype.ext (hγ'0 θ),
    fun θ ↦ Subtype.ext (hγ'1 θ), by simpa using hγ', ?_⟩
  simpa [Diffeomorph.inv_apply] using Diffeomorph.contMDiff_symm_family hγ' (by simp)

end SymplecticGeometry

end
