/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Chart
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.FromTauCeti
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Limit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.RemovableSingularity.Smooth
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Removable singularities of the Floer equation

This file collects removal-of-singularity statements for the Floer equation
`∂ₛu - X_{K_s} + J(z, u) (∂ₜu - X_{K_t}) = 0` for maps `u` from an open set of `ℝ × ℝ` into a
manifold `M`, with domain-dependent almost complex structures `J(z, x)` and a Hamiltonian
perturbation `K_s ds + K_t dt`.

* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_forall_ne`: a map `w` that is
  `C¹` on an open set `Ω` and solves the Floer equation at every point of `Ω` except possibly
  `y₀` solves it at `y₀` too, provided the structures and the Hamiltonian vector fields, read in
  the chart at `w y₀`, are continuous.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_update_of_tendsto`: a `C¹` solution `u` on a
  punctured disc, of finite energy, with a limit `q` at the puncture at which `J` is tamed by a
  nondegenerate `ω`, extends by `q` to a `C^ℓ` solution on the whole disc, for `C^ℓ` data,
  `3 ≤ ℓ ≤ ∞`.

The proof of the first applies Tau Ceti's
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_tendsto`
(`TauCeti.Geometry.Symplectic.Floer.Manifold.Limit`), by which a limit of solutions of the Floer
equation is a solution, to the constant family `w` along the punctured neighbourhoods of `y₀`.
The continuity of the structures and of the Hamiltonian vector fields in tangent coordinates
comes from `TauCeti.Floer.continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt`
and `TauCeti.SmoothTwoForm.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt`, and
that of the derivative of `w` from `ContMDiffAt.continuousAt_tangentMap`.

The proof of the second adapts that of Tau Ceti's private
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffAt_update_of_tendsto`, the main step of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`
(`TauCeti/Geometry/Symplectic/Floer/Compactness/RemovableSingularity.lean`), from a fixed
structure without perturbation to the Floer equation with domain-dependent structures and a
Hamiltonian term. Off the puncture `u` is `C^ℓ` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). Near `(z₀, q)`, the
coordinates of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_coordinates_parametric`, with a
parameter on which the data do not depend, turn `u` into a solution of a coordinate Floer
equation whose energy is bounded by that of `u`, and Tau Ceti's removal of punctures in
coordinates (`TauCeti.Floer.exists_contDiffOn_update_of_finite_energy`) fills it. Two steps of
Tau Ceti's proof, `TauCeti.SmoothTwoForm.integrableOn_sq_norm_fderiv_one_ball` and
`TauCeti.SmoothTwoForm.contMDiffAt_update_of_eq_chart`, are used as they stand, from their copy in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/RemovableSingularity/FromTauCeti.lean`.
The filled map is then `C¹` on the disc, so it solves the equation at `z₀` by the first theorem,
and elliptic regularity on the whole disc gives `C^ℓ`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 8.1 (inhomogeneous equations).
-/

public section

open Filter Function Manifold MeasureTheory Metric Set Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The Floer equation extends across a point.** Let `J(z, x)` be a family, indexed by
`z ∈ ℝ × ℝ`, of almost complex structures on `M`, and `Ks`, `Kt` a Hamiltonian perturbation.
Let `Ω ⊆ ℝ × ℝ` be open, `y₀ ∈ Ω`, and `w` a map that is `C¹` on `Ω`, such that `J` and the
Hamiltonian vector fields of `Ks` and `Kt`, read in the chart of `M` at `w y₀`, are continuous on
`Ω ×ˢ (extChartAt I (w y₀)).target`. If `w` solves the Floer equation at every point of `Ω` other
than `y₀`, then it solves the Floer equation at `y₀` as well. -/
theorem isComplexLinearMap_perturbedMFDeriv_of_forall_ne (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ω : Set (ℝ × ℝ)} {w : ℝ × ℝ → M} {y₀ : ℝ × ℝ} (hΩ : IsOpen Ω) (hy₀ : y₀ ∈ Ω)
    (hJ : ContinuousOn (almostComplexInChartAt I (w y₀) J) (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (w y₀) Ks)
      (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hXt : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (w y₀) Kt)
      (Ω ×ˢ (extChartAt I (w y₀)).target))
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w Ω)
    (h : ∀ y ∈ Ω, y ≠ y₀ → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
      (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y₀ (w y₀))
      (ω.perturbedMFDeriv Ks Kt w y₀).toLinearMap := by
  have hΩ₀ : Ω ∈ 𝓝 y₀ := hΩ.mem_nhds hy₀
  refine ω.isComplexLinearMap_perturbedMFDeriv_of_tendsto (l := 𝓝[≠] y₀) (u := fun _ ↦ w)
    (z := id) nhdsWithin_le_nhds (fun e ↦ ?_)
    (continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt
      (c := Prod.fst) (γ := Prod.snd) (x₀ := (y₀, w y₀))
      (hJ _ ⟨hy₀, mem_extChartAt_target _⟩) continuousAt_fst continuousAt_snd
      (continuousAt_fst.eventually_mem hΩ₀))
    (ω.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt hΩ₀ hXs)
    (ω.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt hΩ₀ hXt)
    (eventually_nhdsWithin_iff.2 (eventually_of_mem hΩ₀ fun y hy hne ↦ h y hy hne))
  -- The derivative of `w` in the direction `e` is continuous at `y₀`.
  have hc : ContinuousAt (fun y : ℝ × ℝ ↦ (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) y₀ :=
    (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨continuousAt_id, by simpa using continuousAt_const⟩
  exact (ContinuousAt.comp (x := y₀)
    (f := fun y : ℝ × ℝ ↦ (⟨y, e⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
    ((hw.contMDiffAt hΩ₀).continuousAt_tangentMap (x₀ := ⟨y₀, e⟩) le_rfl) hc).tendsto.mono_left
    nhdsWithin_le_nhds

/-- **Removal of a puncture with a given limit for the Floer equation.** Let `ω` be a
nondegenerate two-form on `M`, `J(z, x)` a family of almost complex structures indexed by
`z ∈ ℝ × ℝ`, and `Ks`, `Kt` a Hamiltonian perturbation, such that `J` and the Hamiltonian vector
fields of `Ks` and `Kt`, read in every chart of `M`, are `C^ℓ`, `3 ≤ ℓ ≤ ∞`, on
`B_R(z₀) × (extChartAt I α).target`. Let `u` be `C¹` and solve the Floer equation on the punctured
disc `B_R(z₀) \ {z₀}`, with energy density `ω.floerEnergyDensity Ks Kt u` integrable on `B_R(z₀)`,
and let `u` tend to `q` at `z₀`, where `J(z₀, q)` is tamed by `ω`. Then `u`, updated at `z₀` to `q`,
is `C^ℓ` on `B_R(z₀)` and solves the Floer equation at every point of `B_R(z₀)`, `z₀` included. -/
theorem IsNondegenerate.contMDiffOn_update_of_tendsto [I.Boundaryless]
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ℓ : ℕ∞} (hℓ : 3 ≤ ℓ)
    {z₀ : ℝ × ℝ} {R : ℝ}
    (hJ : ∀ α, ContDiffOn ℝ ℓ (almostComplexInChartAt I α J)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) {q : M}
    (hq : Tendsto u (𝓝[≠] z₀) (𝓝 q)) (hJq : (hω.symplecticFormAt q).Tames (J z₀ q)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ (Function.update u z₀ q) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hD : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hsub (α : M) : (ball z₀ R \ {z₀}) ×ˢ (extChartAt I α).target ⊆
      ball z₀ R ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- Off the puncture, `u` is `C^ℓ` by elliptic regularity, in particular `C³`.
  have hreg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ u (ball z₀ R \ {z₀}) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hD (fun α ↦ (hJ α).mono (hsub α))
      (fun α ↦ (hXs α).mono (hsub α)) (fun α ↦ (hXt α).mono (hsub α)) hu hfl
  have hreg3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}) :=
    hreg.of_le (WithTop.coe_le_coe.2 hℓ)
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ :=
    WithTop.coe_le_coe.2 ((by norm_num : (2 : ℕ∞) ≤ 3).trans hℓ)
  /- **Coordinates at `(z₀, q)`**, from the parametric coordinates with a parameter in `ℝ` on
  which the data do not depend. -/
  set φ := extChartAt I q
  set y₀ := φ q
  set π : (ℝ × (ℝ × ℝ)) × E → (ℝ × ℝ) × E := fun x ↦ (x.1.2, x.2)
  have hπ : ContDiff ℝ ℓ π := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  set W : Set ((ℝ × (ℝ × ℝ)) × E) := π ⁻¹' (ball z₀ R ×ˢ φ.target)
  have hW : IsOpen W := (isOpen_ball.prod (isOpen_extChartAt_target q)).preimage hπ.continuous
  have hJW : ContDiffOn ℝ 2 (almostComplexInChartAt I q (uncurry fun (_ : ℝ) ↦ J)) W :=
    (((hJ q).comp hπ.contDiffOn (mapsTo_preimage _ _)).of_le h2).congr
      fun ⟨⟨p, z⟩, y⟩ _ ↦ almostComplexInChartAt_uncurry _ p z y
  have hXsW : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt q (uncurry fun (_ : ℝ) ↦ Ks)) W :=
    (((hXs q).comp hπ.contDiffOn (mapsTo_preimage _ _)).of_le h2).congr
      fun ⟨⟨p, z⟩, y⟩ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry q _ p z y
  have hXtW : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt q (uncurry fun (_ : ℝ) ↦ Kt)) W :=
    (((hXt q).comp hπ.contDiffOn (mapsTo_preimage _ _)).of_le h2).congr
      fun ⟨⟨p, z⟩, y⟩ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry q _ p z y
  have hy₀ : y₀ ∈ φ.target := mem_extChartAt_target q
  have hJt : (hω.symplecticFormAt (φ.symm y₀)).Tames (J z₀ (φ.symm y₀)) := by
    rw [extChartAt_to_inv]
    exact hJq
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, A₂, -, -, hg, hW', hJ', hX', hSDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates_parametric (J := fun _ ↦ J) (Ks := fun _ ↦ Ks)
      (Kt := fun _ ↦ Kt) (p₀ := (0 : ℝ)) q hW hJW hXsW hXtW ⟨mem_ball_self hR, hy₀⟩ hy₀ hJt
  /- **Localization.** Near `z₀`, `u` lies in the open set `O` of points of the chart source with
  coordinates in `ball y₀ r`, so a punctured disc of radius `b₁ ≤ min R r` about the complex
  coordinate `w₀` of `z₀` is mapped into it. -/
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set w₀ := L'.symm z₀
  set O : Set M := φ.source ∩ φ ⁻¹' ball y₀ r
  have hO : O ∈ 𝓝 q := ((continuousOn_extChartAt q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_ball).mem_nhds ⟨mem_extChartAt_source q, mem_ball_self hr⟩
  have hqw : Tendsto (fun w ↦ u (L' w)) (𝓝[≠] w₀) (𝓝 q) :=
    hq.comp (map_equivRealProdCLM_nhdsNE z₀).le
  obtain ⟨b, hb, hbO⟩ := Metric.mem_nhdsWithin_iff.1 (hqw hO)
  set b₁ := min b (min R r)
  have hb₁ : 0 < b₁ := lt_min hb (lt_min hR hr)
  have hpw {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} :=
    mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R
      ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw.1, hw.2⟩
  have hball {w : ℂ} (hw : w ∈ ball w₀ b₁) : L' w ∈ closedBall z₀ r :=
    ball_subset_closedBall (mapsTo_equivRealProdCLM_ball z₀ r
      (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw))
  have hwO {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : u (L' w) ∈ O :=
    hbO ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
  have hp₀ : (0 : ℝ) ∈ closedBall (0 : ℝ) r := mem_closedBall_self hr.le
  /- **The coordinate expression** `v = T ∘ φ ∘ u ∘ L'` is a `C³` solution of the coordinate Floer
  equation on the punctured disc, with values in `T '' closedBall y₀ r`. -/
  set v := fun w ↦ T (φ (u (L' w)))
  have hsolw {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) :=
    hsol 0 hp₀ hD hreg3 hfl (hpw hw) (hball hw.1) (hwO hw).1 (ball_subset_closedBall (hwO hw).2)
  have hvK {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : v w ∈ T '' closedBall y₀ r :=
    ⟨_, ball_subset_closedBall (hwO hw).2, rfl⟩
  have hι : ContDiff ℝ 2 fun x : ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ ((0 : ℝ), x) :=
    contDiff_const.prodMk contDiff_id
  /- **The removal of a puncture in coordinates** fills `v` at `w₀` to a `C²` map; its value
  there is `T y₀`, the limit of `v`. -/
  obtain ⟨q', -, hlim, -, hvn, -⟩ := Floer.exists_contDiffOn_update_of_finite_energy
    (J := fun x ↦ J' (0, x)) (X := fun x ↦ X' (0, x)) (ℓ := 2) le_rfl hg one_half_pos hb₁
    (hW'.preimage hι.continuous) (hJ'.comp hι.contDiffOn (mapsTo_preimage _ _))
    (hX'.comp hι.contDiffOn (mapsTo_preimage _ _))
    ((isCompact_closedBall y₀ r).image T.continuous)
    (fun x hx ↦ hSDKW' ⟨hp₀, hball hx.1, hx.2⟩)
    (fun x hx ↦ hJsq' 0 hp₀ x.1 (hball hx.1) x.2 hx.2)
    (fun w hw ↦ (hsolw hw).1.contDiffWithinAt) (fun w hw ↦ (hsolw hw).2.1)
    (fun w hw ↦ hvK hw) (fun w hw ↦ htame' 0 hp₀ w (hball hw.1) _ (hvK hw))
    (integrableOn_sq_norm_fderiv_one_ball
      (fun w hw ↦ ((hsolw hw).1.of_le (by norm_num)).contDiffWithinAt)
      ((((integrableOn_comp_equivRealProdCLM_ball hint).mono_set
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))).const_mul A₁).add
          (integrableOn_const measure_ball_lt_top.ne))
      fun w hw ↦ (hsolw hw).2.2.2.1)
  have hq' : q' = T y₀ := tendsto_nhds_unique hlim
    ((T.continuous.continuousAt.comp (continuousAt_extChartAt q)).tendsto.comp hqw)
  subst hq'
  /- **Back to the manifold**: the updated map is `C²` at `z₀`, hence on the whole disc, so it
  solves the Floer equation at `z₀` too, and elliptic regularity gives `C^ℓ`. -/
  have hz₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (2 : ℕ∞) (Function.update u z₀ q) z₀ :=
    contMDiffAt_update_of_eq_chart q T hb₁ hvn (Function.update_self _ _ _)
      fun w hw ↦ ⟨(hwO hw).1, Function.update_of_ne hw.2 _ _⟩
  have hC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (Function.update u z₀ q) (ball z₀ R) :=
    (contMDiffOn_update_of_contMDiffOn_diff_singleton isOpen_ball (hreg.of_le h2) hz₀).of_le
      (by norm_num)
  have hne (z : ℝ × ℝ) (hz : z ∈ ball z₀ R) (hzz : z ≠ z₀) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap :=
    ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq Ks Kt (J := J z)
      ((eventually_ne_nhds hzz).mono fun _ h ↦ Function.update_of_ne h _ _) (hfl z ⟨hz, hzz⟩)
  have heq (z : ℝ × ℝ) (hz : z ∈ ball z₀ R) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap := by
    rcases eq_or_ne z z₀ with rfl | hzz
    · refine ω.isComplexLinearMap_perturbedMFDeriv_of_forall_ne isOpen_ball hz ?_ ?_ ?_ hC1 hne
      · simpa only [Function.update_self] using (hJ q).continuousOn
      · simpa only [Function.update_self] using (hXs q).continuousOn
      · simpa only [Function.update_self] using (hXt q).continuousOn
    · exact hne z hz hzz
  exact ⟨ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_ball hJ hXs hXt hC1 heq, heq⟩

end TauCeti.SmoothTwoForm

end
