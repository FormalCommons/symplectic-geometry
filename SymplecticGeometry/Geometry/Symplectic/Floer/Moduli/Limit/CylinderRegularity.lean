/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Manifold.TendstoLocallyC1On
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderCompactness
import SymplecticGeometry.Topology.Algebra.Order.Floor
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# `C¹` convergence, the limit equation and the masses on the shifted cylinders

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, and `φ` a
parametrization of the simplex by a finite-dimensional normed space, `C²` on an open set `U` and
onto the simplex from a compact `C ⊆ U`. The theorem
`Floer.JHSimplex.exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset`
of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderCompactness` gives, for
solutions `u_ν` of period one in `t` of the Floer equation for the data `σ.cylinderJ φ p_ν`,
`σ.cylinderKt φ p_ν` with bounded energies over the strip `ℝ × [0, 1)`, convergence of the
parameters to some `p₀ ∈ C` and locally uniform convergence of the solutions off the translates
`Z + (0, k)` of a finite set `Z` of the strip. This file upgrades it, for smooth solutions and with
the same threshold `δ`, chosen before the sequence: along a further subsequence,

* the limit `v` is `C¹` off the translates of `Z` and the solutions converge to it in `C¹` there:
  in the chart at every point of `M`, the derivatives of the coordinate expressions converge
  locally uniformly where `v` lies in the chart source;
* `v` solves there the Floer equation for the limit data `σ.cylinderJ φ p₀`, `σ.cylinderKt φ p₀`,
  and the energy densities converge locally uniformly there to that of `v`;
* the energy density of `v` is integrable over the strip, every point `z ∈ Z` carries a mass
  `m z ≥ δ`, the limit of the energies of small discs about `z` minus the energy of `v` over the
  punctured disc, and the energy of `v` over the strip plus the masses is at most the bound.

## Main results

* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset`:
  the theorem above.
* `SymplecticGeometry.Floer.IsStripLevelLimit`: these conclusions for a sequence of maps on the
  strip with their Hamiltonians, the structures and the Hamiltonian of the limit equation, stated
  along the sequence itself, and `SymplecticGeometry.Floer.IsStripLevelLimit.comp_tendsto`: they
  hold along every reindexing that tends to infinity.
* `SymplecticGeometry.Floer.IsStripLevelLimit.congr_of_eqOn`: they only depend on the limit map
  off the translates of `Z`, as long as the new map still has period one in `t`.

## Proof

The proof adapts that of Tau Ceti's
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`
and `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`), which treat data fixed
along the sequence, to data that move with converging parameters, as
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_parametric`, in
the same namespace (`SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Parametric`), does
on one window. On the open set `G` of points off the translates of `Z`
(`TauCeti.isOpen_setOf_fract_snd_notMem`), with the open set `W = U × ℝ²` of parameters and
domain points and the regularity of the data from
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`, it applies

* the `C¹` upgrade over converging parameters,
  `contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, with the bounds of the energy densities on
  compact subsets of `G` from the `C⁰` theorem;
* the locally uniform convergence of the energy densities over converging parameters,
  `TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`;
* the accounting of the energy on the cylinder,
  `TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`, to
  the energy densities, which are nonnegative and of period one in `t`.

For `IsStripLevelLimit.congr_of_eqOn`: on the open set `G` the two maps have the same germs, so
their derivatives, their Floer equations and their energy densities agree there
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq`,
`TauCeti.SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn`), and the `C¹` convergence on `G` carries
over (`SymplecticGeometry.TendstoLocallyC1On.congr_right`). The complement of `G` is countable
(`SymplecticGeometry.countable_setOf_fract_snd_mem`), so it has measure zero, and the two energy
densities agree almost everywhere: the integrability and the integrals over the strip and over
punctured discs, which enter the masses, do not change.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

section StripLevel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [UniformSpace F]

/-- The limit, off finitely many bubbling points, of a sequence of maps `u k` on the strip, with
the Hamiltonians `K k`, as the bubbling theorems for cylinders give it. The limit is a map `v`
with a finite set `Z` of bubbling points in the strip `ℝ × [0, 1)` and masses `m`, and it solves
the Floer equation for the structures `J₀` and the Hamiltonian `K₀`. Here `δ` is the threshold
of the masses, `E₀` the bound on the energies, and `G` below is the set of `y` with
`(y.1, fract y.2) ∉ Z`, the complement of the translates `Z + (0, k)`. Everything is stated along
the sequence itself; `IsStripLevelLimit.comp_tendsto` passes it to a reindexed sequence. -/
structure IsStripLevelLimit (ω : SmoothTwoForm I M) (e : M → F) (δ E₀ : ℝ)
    (u : ℕ → ℝ × ℝ → M) (K : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (K₀ : ℝ × ℝ → M → ℝ)
    (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) : Prop where
  /-- The bubbling points lie in the strip `ℝ × [0, 1)`. -/
  subset_univ_prod_Ico : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1
  /-- The number of bubbling points, times `δ`, is at most `E₀`. -/
  card_mul_le : Z.card * δ ≤ E₀
  /-- Every disc about a bubbling point eventually carries energy at least `δ`. -/
  le_setIntegral_ball : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop,
    δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k) y
  /-- The energy densities are uniformly bounded on every compact subset of `G`. -/
  exists_floerEnergyDensity_le : ∀ L, IsCompact L → L ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
    ∃ A, ∀ k, ∀ y ∈ L, ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k) y ≤ A
  /-- The limit map is `C¹` on `G`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  /-- The limit map has period one in `t`. -/
  periodic : ∀ s t, v (s, t + 1) = v (s, t)
  /-- The maps converge to `v` in `C¹_loc` on `G`. -/
  tendstoLocallyC1On : TendstoLocallyC1On I e u v atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  /-- The limit map solves on `G` the Floer equation for `J₀` and `K₀`. -/
  isComplexLinearMap : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ y (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) K₀ v y).toLinearMap
  /-- On `G` the energy densities converge locally uniformly to that of `v`. -/
  tendstoLocallyUniformlyOn : TendstoLocallyUniformlyOn
    (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k))
    (ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  /-- The energy density of the limit map is integrable over the strip. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v) (univ ×ˢ Ico 0 1)
  /-- Every bubbling point carries a mass at least `δ`. -/
  le_mass : ∀ z ∈ Z, δ ≤ m z
  /-- For small `ε > 0`, the energies over the disc `B_ε(z)` about a bubbling point `z` tend to
  its mass plus the energy of `v` over the punctured disc. -/
  tendsto_setIntegral_ball : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto
    (fun k ↦ ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (K k) (u k) y) atTop
    (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v y))
  /-- The energy of the limit map over the strip and the masses are together at most `E₀`. -/
  setIntegral_add_sum_le :
    (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v y) + ∑ z ∈ Z, m z ≤ E₀

/-- The limit of a level holds along every reindexing `χ` that tends to infinity, in particular
along every subsequence. -/
theorem IsStripLevelLimit.comp_tendsto {ω : SmoothTwoForm I M} {e : M → F} {δ E₀ : ℝ}
    {u : ℕ → ℝ × ℝ → M} {K : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K₀ : ℝ × ℝ → M → ℝ}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (h : IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v m) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) :
    IsStripLevelLimit ω e δ E₀ (fun k ↦ u (χ k)) (fun k ↦ K (χ k)) J₀ K₀ Z v m :=
  ⟨h.subset_univ_prod_Ico, h.card_mul_le,
    fun z hz ε hε ↦ hχ.eventually (h.le_setIntegral_ball z hz ε hε),
    fun L hL hLZ ↦ (h.exists_floerEnergyDensity_le L hL hLZ).imp fun _ hA k ↦ hA (χ k),
    h.contMDiffOn, h.periodic, h.tendstoLocallyC1On.comp_tendsto hχ, h.isComplexLinearMap,
    h.tendstoLocallyUniformlyOn.comp_tendsto hχ, h.integrableOn, h.le_mass,
    fun z hz ↦ (h.tendsto_setIntegral_ball z hz).mono fun _ h ↦ h.comp hχ,
    h.setIntegral_add_sum_le⟩

/-- The limit of a level on the strip only depends on the limit map off the translates of the
bubbling points: if `v'` agrees with `v` at every `y` with `(y.1, Int.fract y.2) ∉ Z` and has
period one in `t`, then the sequence that converges to `v` with bubbling points `Z` and masses `m`
also converges to `v'`, with the same bubbling points and masses. -/
theorem IsStripLevelLimit.congr_of_eqOn {ω : SmoothTwoForm I M} {e : M → F} {δ E₀ : ℝ}
    {u : ℕ → ℝ × ℝ → M} {K : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K₀ : ℝ × ℝ → M → ℝ}
    {Z : Finset (ℝ × ℝ)} {v v' : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (h : IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v m)
    (hv : EqOn v' v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hper : ∀ s t, v' (s, t + 1) = v' (s, t)) :
    IsStripLevelLimit ω e δ E₀ u K J₀ K₀ Z v' m := by
  have hG := isOpen_setOf_fract_snd_notMem Z
  have hfG :=
    SmoothTwoForm.eqOn_floerEnergyDensity_of_eqOn (ω := ω) (Ks := fun _ _ ↦ 0) (Kt := K₀) hG hv
  -- The complement of `G` is countable, so the energy densities agree almost everywhere.
  have hae : ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v' =ᵐ[volume]
      ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v := by
    filter_upwards [(countable_setOf_fract_snd_mem Z.countable_toSet).ae_notMem volume] with y hy
    exact hfG hy
  have hint (S : Set (ℝ × ℝ)) : ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v' y =
      ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0) K₀ v y :=
    integral_congr_ae (ae_restrict_of_ae hae)
  refine
    { h with
      contMDiffOn := h.contMDiffOn.congr fun y hy ↦ hv hy
      periodic := hper
      tendstoLocallyC1On := h.tendstoLocallyC1On.congr_right hG hv.symm
      isComplexLinearMap := fun y hy ↦ ?_
      tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.congr_right hfG.symm
      integrableOn := h.integrableOn.congr_fun_ae (ae_restrict_of_ae hae.symm)
      tendsto_setIntegral_ball := fun z hz ↦
        (h.tendsto_setIntegral_ball z hz).mono fun ε hε ↦ by rwa [hint]
      setIntegral_add_sum_le := by rw [hint]; exact h.setIntegral_add_sum_le }
  exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq (u := v') _ _
    (eventually_of_mem (hG.mem_nhds hy) fun z hz ↦ hv hz) (h.isComplexLinearMap y hy)

end StripLevel

namespace JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : P → orderPolytope (Fin n)} {U C : Set P}

/-- **`C¹` convergence off bubbling points on the shifted cylinders, with the limit equation and
the masses.** Let `ω` be a two-form on a compact boundaryless manifold `M`, `σ` a family of
Floer data over the `n`-simplex, which makes `ω` nondegenerate, and `e : M → F` an injective `C¹`
map into a normed space. Let `φ` map a finite-dimensional normed space `P` to the simplex, `C²`
on an open set `U` and onto the simplex from a compact set `C ⊆ U`. There is a threshold `δ > 0`
with the following property.

Let `u_ν : ℝ × ℝ → M` be smooth maps of period one in `t` that solve the Floer equation for the
data `σ.cylinderJ φ (p_ν)`, `σ.cylinderKt φ (p_ν) dt` at parameters `p_ν ∈ C`, with integrable
energy densities over the strip `ℝ × [0, 1)` and energies there at most `E₀`. Then there are a
subsequence, a limit `p₀ ∈ C` of the parameters along it, a finite set `Z` in the strip with
`#Z δ ≤ E₀`, a map `v` of period one in `t` and masses `m` such that, writing `G` for the
complement of the translates `Z + (0, k)` of `Z`, along the subsequence (`IsStripLevelLimit`)

* every disc about a point of `Z` eventually carries energy at least `δ`, and the energy densities
  are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`: locally uniformly after `e`,
  pointwise in `M`, and with the derivatives of their coordinate expressions in the chart at every
  point of `M`, locally uniformly where `v` lies in the chart source;
* `v` solves on `G` the Floer equation for the limit data `σ.cylinderJ φ p₀`, `σ.cylinderKt φ p₀`,
  and on `G` the energy densities converge locally uniformly to that of `v`;
* the energy density of `v` is integrable over the strip;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies over the disc `B_ε(z)`
  converge to `m z` plus the energy of `v` over the punctured disc `B_ε(z) \ {z}`;
* the energy of `v` over the strip and the masses together are at most `E₀`. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinder_subseq_off_finset
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hU : IsOpen U) (hCU : C ⊆ U) (hC : IsCompact C)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U)
    (hφC : ∀ b : orderPolytope (Fin n), ∃ p ∈ C, φ p = b) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) → (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (p k) z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p k)) (u k) z ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (p₀ : P) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        StrictMono ψ ∧ p₀ ∈ C ∧ Tendsto (fun j ↦ p (ψ j)) atTop (𝓝 p₀) ∧
        IsStripLevelLimit ω e δ E₀ (fun j ↦ u (ψ j)) (fun j ↦ σ.cylinderKt φ (p (ψ j)))
          (σ.cylinderJ φ p₀) (σ.cylinderKt φ p₀) Z v m := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset σ he he_inj hU hCU
      hC hφ hφC
  have hω := σ.isNondegenerate
  refine ⟨δ, hδ, fun p u E₀ hpC hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨ψ₁, p₀, Z, v, hψ₁, hp₀C, hp₀, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 hpC (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  set G : Set (ℝ × ℝ) := {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}
  have hG : IsOpen G := isOpen_setOf_fract_snd_notMem Z
  -- The data over `W = U × ℝ²`, read in the charts of `M`, are `C²`, and over `C × G` the
  -- structures are tamed by `ω`.
  obtain ⟨_, _, hF⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt hU hφ he
  obtain ⟨hW, hCW, hJ, hXs, hXt, hJt, -, -, -, -⟩ := hF.mono hCU (subset_univ G)
  have he' : ContinuousOn e univ := he.continuous.continuousOn
  have hWp₀ (z : ℝ × ℝ) : U ×ˢ univ ∈ 𝓝 (p₀, z) := hW.mem_nhds ⟨hCU hp₀C, mem_univ z⟩
  -- The convergence holds in `C¹`, and the limit solves the equation of the limit data.
  obtain ⟨hvC1, hdconv, hvfl, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := σ.cylinderJ φ) (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) hG isCompact_univ hW
      hCW (fun α _ ↦ hJ α) hXs hXt he' he_inj.injOn hJt (fun k ↦ hpC (ψ₁ k)) hp₀C
      hp₀ (fun k ↦ (hu (ψ₁ k)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun k z _ ↦ hfl (ψ₁ k) z)
      (fun y hy ↦ by
        obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hy)
        obtain ⟨A, hA⟩ := hbd _ (isCompact_closedBall y r) hrG
        exact ⟨closedBall y r, closedBall_mem_nhds y hr, A, .of_forall fun k ↦ hA k⟩)
      hv (mapsTo_univ _ _) hconv hpt
  -- The energy densities converge locally uniformly off the translates of `Z`.
  have hdens := SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric
    (Ks := fun _ _ _ ↦ (0 : ℝ)) (Kt := σ.cylinderKt φ) isCompact_univ
    (fun α _ ↦ (hXs α).continuousOn) (fun α _ ↦ (hXt α).continuousOn) he' he_inj.injOn hG hp₀
    (fun z _ ↦ hWp₀ z) (fun k ↦ ((hu (ψ₁ k)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hvC1 (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α (mem_univ α)
  -- The energy is accounted for at the bubbling points, with the energy densities, which are
  -- nonnegative and of period one in `t`.
  obtain ⟨ψ, m, hψ, hvint, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic
      (e := fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (p (ψ₁ k))) (u (ψ₁ k)))
      hZ (fun k y ↦ σ.floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ φ (hfl _ y))
      (fun k ↦ ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
        (σ.cylinderKt_add_one φ _) (hper _))
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (σ.cylinderKt_add_one φ _) hvper)
      (fun k ↦ hint _) (fun k ↦ hE _) hdens hconc
  exact ⟨ψ₁ ∘ ψ, p₀, Z, v, m, hψ₁.comp hψ, hp₀C, hp₀.comp hψ.tendsto_atTop, hZ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun L hL hLG ↦ (hbd L hL hLG).imp fun _ h j ↦ h (ψ j), hvC1, hvper,
    (TendstoLocallyC1On.mk hconv hpt fun α ↦ hdconv α (mem_univ α)).comp_tendsto
      hψ.tendsto_atTop, hvfl,
    hdens.comp_tendsto hψ.tendsto_atTop, hvint, hδm, hm, hmE⟩

end JHSimplex

end SymplecticGeometry.Floer

end
