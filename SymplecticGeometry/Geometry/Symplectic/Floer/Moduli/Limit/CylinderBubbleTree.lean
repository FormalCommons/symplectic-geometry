/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip

/-!
# Bubble trees at the bubbling points of the cylinders of a sequence of trajectories

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, let `x_ν` be Floer
trajectories of type `(σ, p, q_ν)`, and for every `ν` pick a cylinder `i_ν` of `x_ν` and a shift
`c_ν`. The convergence theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling` finds a subsequence
along which the starting points `ℓ_{i_ν}(c_ν)` of the shifted flow lines converge to the starting
point of a flow line `ℓ`, and the shifted cylinder maps
`u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)` converge off the translates of a finite set `Z` of
the strip `ℝ × [0, 1)`, every `z ∈ Z` carrying a mass `m z > 0`.

This file proves that a further subsequence carries at every `z ∈ Z`, all at once, a bubble tree of
mass `m z` (Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `σ.J (ℓ (z.1))`: the
structure of the family frozen at the point of `ℓ` over `z`, which is the limit of the points
`ℓ_{i_ν}(c_ν + z.1)` of the shifted flow lines.

## Main results

* `exists_strictMono_forall_mem_exists_isBubbleTree_cylinderMap`, in the namespace
  `SymplecticGeometry.Floer.Trajectory`: the theorem above, stated for any sequence of
  trajectories with the convergence and the masses that the theorem
  `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
  provides along its subsequence.

## Proof

The shifted cylinder maps solve the Floer equation for the data `σ.cylinderJ φ r_ν`,
`σ.cylinderKt φ r_ν dt` of `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`
at parameters `r_ν` of a parametrization `φ` of the simplex, smooth on an open set and onto the
simplex from a compact set `C`, with `φ r_ν = ℓ_{i_ν}(c_ν)`; along a subsequence `r_ν` converges
to some `r₀ ∈ C`, and then `φ r₀ = ℓ 0`. Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`
applies to this family on a bounded open set about `Z` of height two in `t`, on which the energy
densities are integrable: those of the `u_ν` because they are continuous, and that of the limit
because it has period one in `t` and is integrable over the strip. This follows the proof of Tau
Ceti's `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`), which does the same for fixed
data of period one in `t`; the parametrization of the simplex and the choice of the parameters
`r_ν` follow the proof of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {p : DiscCappedOrbit ω (σ.vertexH 0)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **Bubble trees at the bubbling points of the shifted cylinders of trajectories.** Let `M` be a
compact boundaryless manifold, `σ` a family of Floer data over the `n`-simplex, and `e : M → F` an
injective `C¹` map into a normed space. Let `x_ν` be trajectories of type `(σ, p, q_ν)`, `i_ν` a
cylinder of `x_ν` and `c_ν` a real, and write `u_ν (s, t) = x_ν.cylinderMap i_ν (c_ν + s, t)` and
`K_ν (s, t) = σ.flowLineHamiltonian ℓ_ν (c_ν + s, t)`, `ℓ_ν` being the flow line of the cylinder
`i_ν`. Let `ℓ` be a flow line of the simplex with `ℓ_ν (c_ν) → ℓ 0`, let `v` be a map of period
one in `t` whose energy density for the Hamiltonian along `ℓ` is integrable over the strip
`ℝ × [0, 1)`, and let a finite set `Z` in the strip carry masses `m z > 0`: for small `ε > 0`, the
energies of `u_ν` over `B_ε(z)` converge to `m z` plus the energy of `v` over `B_ε(z) \ {z}`.

Then along one subsequence `χ` every `z ∈ Z` carries a bubble tree of mass `m z`, with a mass gap
`η > 0`, for the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, the energies of the data `0`, `K_{χ k} dt`,
and the structure `σ.J (ℓ (z.1))` frozen at the point of `ℓ` over `z`.

These are the convergence of the starting points and the masses that
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_cylinderMap_subseq_off_finset`
provides along its subsequence, so the trees are found along a further subsequence of it. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x : (k : ℕ) → Trajectory σ p (q k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ η > 0,
      SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) := by
  classical
  have hω := σ.isNondegenerate
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset.
  obtain ⟨U, C, φ₀, hU, hCU, hC, hφ₀, hφ₀U, hφ₀C⟩ := exists_contDiffOn_mapsTo_surjOn_orderPolytope n
  set φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n) :=
    fun r ↦ if h : r ∈ U then ⟨φ₀ r, hφ₀U h⟩ else simplexVertexPt n 0 with hφ_def
  have hφU (r : Fin (n + 1) → ℝ) (hr : r ∈ U) : (φ r : Fin n → ℝ) = φ₀ r := by
    simp [hφ_def, hr]
  have hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U :=
    (hφ₀.of_le (by simp)).congr hφU
  have hφC (b : orderPolytope (Fin n)) : ∃ r ∈ C, φ r = b := by
    obtain ⟨r, hr, hrb⟩ := hφ₀C b.property
    exact ⟨r, hr, Subtype.ext ((hφU r (hCU hr)).trans hrb)⟩
  -- Parameters of the shifted cylinders, converging along a subsequence to `r₀` with
  -- `φ r₀ = ℓ 0`.
  choose r hrC hr using fun k ↦
    hφC ⟨(x k).flowLine (i k) (c k), ((x k).flowLine (i k)).apply_mem_orderPolytope (c k)⟩
  have hr' (k : ℕ) : (φ (r k) : Fin n → ℝ) = (x k).flowLine (i k) (c k) :=
    congrArg Subtype.val (hr k)
  obtain ⟨r₀, hr₀C, ψ, hψ, hrψ⟩ := hC.tendsto_subseq hrC
  have hr₀ : (φ r₀ : Fin n → ℝ) = ℓ 0 := by
    refine tendsto_nhds_unique (((hφ.continuousOn.continuousAt
      (hU.mem_nhds (hCU hr₀C))).tendsto).comp hrψ) ?_
    simpa only [comp_def, hr'] using hℓ.comp hψ.tendsto_atTop
  have hKt (k : ℕ) : σ.cylinderKt φ (r k) =
      fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2) :=
    funext (σ.cylinderKt_eq_of_eq φ (hr' k))
  have hK₀ : σ.cylinderKt φ r₀ = σ.flowLineHamiltonian ℓ :=
    funext fun w ↦ by rw [σ.cylinderKt_eq_of_eq φ hr₀, zero_add]
  -- The trees are built on a bounded open set `V` about `Z`, of height two in `t`.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  set V : Set (ℝ × ℝ) := ball 0 S ∩ univ ×ˢ Ioo (-1) 1
  have hu (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (fun w : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) :=
    (x k).contMDiff_cylinderMap (i k) |>.comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
  -- The energy densities of the shifted cylinders are continuous, so integrable on `V`.
  have hint (k : ℕ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r k))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) V :=
    ((σ.continuous_floerEnergyDensity_cylinderKt φ (r k) ((hu k).of_le (by simp))
      ).continuousOn.integrableOn_compact (isCompact_closedBall 0 S)).mono_set
      (inter_subset_left.trans ball_subset_closedBall)
  -- The energy density of the limit has period one in `t`, so it is integrable on `V`.
  have hvV : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ r₀) v) V := by
    rw [hK₀]
    refine (integrableOn_prod_Ico_sub_add_of_periodic (μ := volume) (s := univ) (a := 0)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
        (σ.flowLineHamiltonian_add_one ℓ) hvper) (by rwa [zero_add])).mono_set ?_
    exact fun y hy ↦ ⟨mem_univ _, by simpa using Ioo_subset_Ico_self hy.2.2⟩
  have hJ₀ (z : ℝ × ℝ) (y : M) (w : TangentSpace I y) :
      σ.cylinderJ φ r₀ z y w = σ.J (ℓ.curve z.1) y w := by
    rw [σ.cylinderJ_eq_of_eq φ hr₀, zero_add,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  obtain ⟨B, -, hB⟩ := σ.exists_forall_norm_mvfderiv_hamiltonianVectorField_cylinderKt_le φ he
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (J := σ.cylinderJ φ) (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) (W := U ×ˢ univ)
    (C := U) (p₀ := r₀) (U := V) (p := r ∘ ψ)
    (u := fun k (w : ℝ × ℝ) ↦ (x (ψ k)).cylinderMap (i (ψ k)) (c (ψ k) + w.1, w.2))
    (Z := Z) (m := m)
    (he := fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj (hU.prod isOpen_univ)
    (hU.mem_nhds (hCU hr₀C)) (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
    (prod_mono subset_rfl (subset_univ _))
    (fun α ↦ σ.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ hφ α)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (fun α ↦ σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt hφ α)
    (fun r' _ z _ y ↦ σ.tames_symplecticFormAt_cylinderJ hω φ r' z y)
    (fun _ _ _ ↦ (σ.exists_pos_forall_mul_norm_mvfderiv_sq_le_cylinderJ hω φ he).imp
      fun _ h ↦ ⟨h.1, fun r' _ z _ ↦ h.2 r' z⟩)
    (fun _ _ _ ↦ ⟨B, fun r' _ z _ y ↦
      ⟨(ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e y).trans
        ((norm_nonneg _).trans (hB 0 0 y)), hB r' z y⟩⟩)
    hrψ (fun k ↦ (hu (ψ k)).contMDiffOn)
    (fun k z _ ↦ (x (ψ k)).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i (ψ k))
      (hr' (ψ k)) z)
    (fun k ↦ hint (ψ k))
    (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩)
    (fun z _ ↦ ⟨σ.J (ℓ.curve z.1), hJ₀ z⟩) (hvV.mono_set sdiff_subset)
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ by
      simpa only [comp_def, hKt, hK₀] using h.comp hψ.tendsto_atTop) hm₀
  refine ⟨ψ ∘ χ, hψ.comp hχ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, η, hη, hT⟩ := htree z hz
  have hJ : J₀ = σ.J (ℓ.curve z.1) :=
    SmoothAlmostComplexStructure.ext fun y w ↦ ((hJ₀z y w).symm.trans (hJ₀ z y w))
  subst hJ
  refine ⟨η, hη, ?_⟩
  simpa only [comp_def, hKt] using hT

end SymplecticGeometry.Floer.Trajectory

end
