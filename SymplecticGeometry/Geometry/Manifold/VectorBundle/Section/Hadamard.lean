/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization

import SymplecticGeometry.Analysis.Calculus.FiberRescale
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Hadamard's lemma for a section along a map that vanishes at `r = 0`

Let `V → M` be a real vector bundle, `X` a manifold, `g : X × ℝ → M` a map and `u` a section of
`V` along `g`, so that `u p : V (g p)`. Its *Hadamard quotient*
`SymplecticGeometry.hadamardQuotient IX F g u` is the section along `g` equal to `r⁻¹ • u (x, r)`
at `(x, r)` for `r ≠ 0`, and at `(x, 0)` to the derivative of `u` at `(x, 0)` in the direction
`(0, 1)`, as given by Tau Ceti's linearization `TauCeti.sectionLinearization` of a section along a
map. Where `u (x, 0) = 0`, that linearization does not depend on the trivialization in which it
is computed, so the definition involves no choice.

If `V` is a smooth vector bundle with complete model fibre, `X` has no boundary, `W ⊆ X × ℝ` is
open, `u` is `C^(n+1)` on `W` as a map into the total space of `V`, and `u` vanishes at the
points of `W` with `r = 0`, then:

* `u p = p.2 • hadamardQuotient IX F g u p` for every `p ∈ W`
  (`SymplecticGeometry.smul_hadamardQuotient`);
* the Hadamard quotient is `C^n` on `W` as a map into the total space
  (`SymplecticGeometry.contMDiffOn_hadamardQuotient`);
* at `(x, 0)` it is the vertical part `TauCeti.Bundle.zeroSectionVerticalPart` of the image
  of `(0, 1)` under the differential of `u` as a map into the total space
  (`SymplecticGeometry.hadamardQuotient_zero_eq_mfderiv`).

No star-shapedness of `W` in the variable `r` is needed: away from `r = 0` the quotient is a
smooth multiple of `u`, and near a point `(x₀, 0)` the statement is local. There `u` is read in
the trivialization of `V` at `g (x₀, 0)` and the chart of `X` at `x₀`, and its Hadamard quotient
becomes the rescaling `fiberRescale` of that reading in the variable `r` (with the vector `1`),
which is smooth by Hadamard's lemma with parameters (`contDiffAt_fiberRescale_zero`,
`Analysis/Calculus/FiberRescale.lean`). The passage to charts follows the proof of
`SymplecticGeometry.contMDiffOn_vectorBundleRescaledFamily`
(`Geometry/Manifold/VectorBundle/RescaledFamily.lean`).

## Main definitions and results

* `SymplecticGeometry.hadamardQuotient`: the section `u / r` along `g`, extended at `r = 0` by
  the derivative of `u` in the direction of `r`.
* `SymplecticGeometry.hadamardQuotient_of_ne_zero`, `SymplecticGeometry.hadamardQuotient_zero`:
  its values.
* `SymplecticGeometry.smul_hadamardQuotient`: Hadamard's factorization `u = r • û`.
* `SymplecticGeometry.contMDiffOn_hadamardQuotient`: its smoothness.
* `SymplecticGeometry.hadamardQuotient_zero_eq_mfderiv`: the value at `r = 0` through the
  differential of `u`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4, §5.
-/

public section

noncomputable section

open Set Bundle Filter Topology TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EX HX X : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X] {F EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {g : X × ℝ → M} {u : ∀ p, V (g p)}

variable (IX F) in
/-- The **Hadamard quotient** of a section `u` of `V` along `g : X × ℝ → M`: the section along
`g` equal to `r⁻¹ • u (x, r)` at `(x, r)` for `r ≠ 0`, and at `(x, 0)` to the linearization
`TauCeti.sectionLinearization` of `u` at `(x, 0)` applied to the tangent vector `(0, 1)`, the
derivative of `u` in the direction of `r`. -/
def hadamardQuotient (g : X × ℝ → M) (u : ∀ p, V (g p)) (p : X × ℝ) : V (g p) :=
  if p.2 = 0 then sectionLinearization (F := F) (IX.prod 𝓘(ℝ, ℝ)) g u p ((0 : EX), (1 : ℝ))
  else p.2⁻¹ • u p

theorem hadamardQuotient_def (p : X × ℝ) :
    hadamardQuotient IX F g u p =
      if p.2 = 0 then sectionLinearization (F := F) (IX.prod 𝓘(ℝ, ℝ)) g u p ((0 : EX), (1 : ℝ))
      else p.2⁻¹ • u p :=
  (rfl)

/-- Away from `r = 0`, the Hadamard quotient is `r⁻¹ • u`. -/
theorem hadamardQuotient_of_ne_zero {p : X × ℝ} (hp : p.2 ≠ 0) :
    hadamardQuotient IX F g u p = p.2⁻¹ • u p := by
  simp [hadamardQuotient_def, hp]

/-- At `r = 0`, the Hadamard quotient is the linearization of `u` in the direction `(0, 1)`. -/
@[simp]
theorem hadamardQuotient_zero (x : X) :
    hadamardQuotient IX F g u (x, 0) =
      sectionLinearization (F := F) (IX.prod 𝓘(ℝ, ℝ)) g u (x, 0) ((0 : EX), (1 : ℝ)) := by
  simp [hadamardQuotient_def]

/-- **Hadamard's factorization.** At every point where `u` vanishes if `r = 0`, `u` is `r` times
its Hadamard quotient. -/
theorem smul_hadamardQuotient {p : X × ℝ} (hp : p.2 = 0 → u p = 0) :
    p.2 • hadamardQuotient IX F g u p = u p := by
  by_cases h : p.2 = 0
  · rw [h, zero_smul, hp h]
  · rw [hadamardQuotient_of_ne_zero h, smul_inv_smul₀ h]

/-- **The value at `r = 0` through the differential.** If `u` is differentiable at `(x, 0)` as a
map into the total space of `V`, its Hadamard quotient at `(x, 0)` is the vertical part, at
`g (x, 0)`, of the image of the tangent vector `(0, 1)` under the differential of `u` at
`(x, 0)`. -/
theorem hadamardQuotient_zero_eq_mfderiv {x : X}
    (hu : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F))
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) (x, 0)) :
    hadamardQuotient IX F g u (x, 0) =
      Bundle.zeroSectionVerticalPart IM F V (g (x, 0))
        (mfderiv (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (fun p ↦ TotalSpace.mk' F (g p) (u p))
          (x, 0) ((0 : EX), (1 : ℝ))) := by
  rw [hadamardQuotient_zero]
  exact (Bundle.zeroSectionVerticalPart_mfderiv hu _).symm

/-- At a point `(x, 0)` where `u` vanishes, the fibre coordinate of the Hadamard quotient in a
trivialization `e` is the derivative at `0` of the fibre coordinate of `r ↦ u (x, r)` in `e`. -/
private theorem snd_trivialization_hadamardQuotient_zero {e : Trivialization F (π F V)}
    [MemTrivializationAtlas e] {x : X} (hg : ContinuousAt g (x, 0)) (he : g (x, 0) ∈ e.baseSet)
    (hd : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) (fun p ↦ (e ⟨g p, u p⟩).2) (x, 0))
    (h0 : u (x, 0) = 0) :
    (e ⟨g (x, 0), hadamardQuotient IX F g u (x, 0)⟩).2 =
      fderiv ℝ (fun r ↦ (e ⟨g (x, r), u (x, r)⟩).2) 0 1 := by
  rw [hadamardQuotient_zero]
  refine (snd_trivialization_sectionLinearization_apply hg he hd h0 _).trans ?_
  have h1 := congrArg (fun L ↦ L (1 : ℝ)) (mvfderiv_curry_right x (0 : ℝ) hd)
  -- the right side of `h1` is the differential applied to `inr 1 = (0, 1)`
  refine (mvfderiv_apply_eq_mfderiv_apply (I := IX.prod 𝓘(ℝ, ℝ)) _ _ _).symm.trans
    (h1.symm.trans ?_)
  refine (mvfderiv_eq_fderiv_apply (𝕜 := ℝ) _ _ (1 : ℝ)).trans ?_
  rw [funext (Function.curry_apply _ x)]

variable [IsManifold IX ∞ X] [IX.Boundaryless] [ContMDiffVectorBundle ∞ F V IM] [CompleteSpace F]
  {n : ℕ∞} {W : Set (X × ℝ)}

/-- Read `u` in the trivialization of `V` at `g (x₀, 0)` and in the chart of `X` at `x₀`, in the
first variable. If `u` is `C^(n+1)` on the open set `W` and vanishes at its points with `r = 0`,
the rescaling `fiberRescale` of that reading in the variable `r`, with the vector `1`, is `C^n`
at `(x₀, 0)` as a function of the point of `X × ℝ`. -/
private theorem contMDiffAt_fiberRescale_trivializationAt (hW : IsOpen W)
    (hu : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) W)
    (hu0 : ∀ x, (x, (0 : ℝ)) ∈ W → u (x, 0) = 0) {x₀ : X} (hx₀ : (x₀, (0 : ℝ)) ∈ W) :
    ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n
      (fun p : X × ℝ ↦ fiberRescale (fun q : EX × ℝ ↦ (trivializationAt F V (g (x₀, 0))
        ⟨g ((extChartAt IX x₀).symm q.1, q.2), u ((extChartAt IX x₀).symm q.1, q.2)⟩).2)
        ((extChartAt IX x₀ p.1, (1 : ℝ)), p.2)) (x₀, 0) := by
  set e := trivializationAt F V (g (x₀, 0))
  set φ := extChartAt IX x₀
  have hgW : ContinuousOn g W := (FiberBundle.continuous_proj F V).comp_continuousOn hu.continuousOn
  have hn1 : ((n : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have : ContMDiffVectorBundle (n + 1) F V IM := ContMDiffVectorBundle.of_le hn1
  -- the chart of `X` at `x₀`, in the first variable
  set κ : EX × ℝ → X × ℝ := fun q ↦ (φ.symm q.1, q.2) with hκ_def
  have hκ : ContinuousOn κ (φ.target ×ˢ univ) :=
    ((continuousOn_extChartAt_symm x₀).comp continuousOn_fst
      fun q (hq : q ∈ φ.target ×ˢ univ) ↦ hq.1).prodMk
      continuous_snd.continuousOn
  -- the open set `D` where the reading is defined
  set D : Set (EX × ℝ) := ((φ.target ×ˢ univ) ∩ κ ⁻¹' W) ∩ (g ∘ κ) ⁻¹' e.baseSet
  have hD₁ : IsOpen ((φ.target ×ˢ univ) ∩ κ ⁻¹' W) :=
    hκ.isOpen_inter_preimage ((isOpen_extChartAt_target x₀).prod isOpen_univ) hW
  have hD : IsOpen D :=
    (hgW.comp (hκ.mono inter_subset_left) fun q hq ↦ hq.2).isOpen_inter_preimage hD₁ e.open_baseSet
  have hf : ContDiffOn ℝ (n + 1) (fun q ↦ (e ⟨g (κ q), u (κ q)⟩).2) D := by
    refine ContMDiffOn.contDiffOn fun q (hq : q ∈ D) ↦ ?_
    have hκq : ContMDiffAt 𝓘(ℝ, EX × ℝ) (IX.prod 𝓘(ℝ, ℝ)) (n + 1) κ q :=
      ((((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.1.1.1)).of_le hn1).comp q
          contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
    exact ((e.contMDiffAt_iff (e.mem_source.2 (show g (κ q) ∈ e.baseSet from hq.2))).1
      ((hu.contMDiffAt (hW.mem_nhds hq.1.2)).comp q hκq)).2.contMDiffWithinAt
  have hf0 : ∀ y, (y, (0 : ℝ)) ∈ D → (e ⟨g (κ (y, 0)), u (κ (y, 0))⟩).2 = 0 := fun y hy ↦ by
    rw [hκ_def]
    dsimp only
    rw [hu0 _ hy.1.2]
    exact (e.linear ℝ hy.2).map_zero
  have hκ₀ : κ (φ x₀, 0) = (x₀, 0) := by simp [κ, φ]
  have hD₀ : (φ x₀, (0 : ℝ)) ∈ D := by
    refine ⟨⟨⟨mem_extChartAt_target x₀, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [mem_preimage, hκ₀]
      exact hx₀
    · rw [mem_preimage, Function.comp_apply, hκ₀]
      exact mem_baseSet_trivializationAt F V _
  have hκ' : ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (EX × ℝ) × ℝ) n
      (fun p : X × ℝ ↦ ((φ p.1, (1 : ℝ)), p.2)) (x₀, 0) :=
    ((((contMDiffAt_extChartAt (x := x₀)).of_le (by exact_mod_cast le_top)).comp _
      contMDiffAt_fst).prodMk_space contMDiffAt_const).prodMk_space contMDiffAt_snd
  exact (contDiffAt_fiberRescale_zero (p := (φ x₀, (1 : ℝ))) hD hf hf0
    hD₀).contMDiffAt.comp (x₀, 0) hκ'

/-- Near a point `(x₀, 0)` of `W`, read in the trivialization of `V` at `g (x₀, 0)` and the chart
of `X` at `x₀`, the Hadamard quotient is the rescaling `fiberRescale` of the reading of `u`, and
so is `C^n` at `(x₀, 0)`. -/
private theorem contMDiffAt_hadamardQuotient_zero (hW : IsOpen W)
    (hu : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) W)
    (hu0 : ∀ x, (x, (0 : ℝ)) ∈ W → u (x, 0) = 0) {x₀ : X} (hx₀ : (x₀, (0 : ℝ)) ∈ W) :
    ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (g p) (hadamardQuotient IX F g u p)) (x₀, 0) := by
  have hh := contMDiffAt_fiberRescale_trivializationAt hW hu hu0 hx₀
  set e := trivializationAt F V (g (x₀, 0))
  set φ := extChartAt IX x₀
  set f : EX × ℝ → F := fun q ↦ (e ⟨g (φ.symm q.1, q.2), u (φ.symm q.1, q.2)⟩).2 with hf_def
  have hb₀ : g (x₀, 0) ∈ e.baseSet := mem_baseSet_trivializationAt F V _
  have huAt : ∀ p ∈ W, ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) p := fun p hp ↦ hu.contMDiffAt (hW.mem_nhds hp)
  have hgW : ContinuousOn g W := (FiberBundle.continuous_proj F V).comp_continuousOn hu.continuousOn
  have hn1 : ((n : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : n ≤ ⊤)
  have : ContMDiffVectorBundle (n + 1) F V IM := ContMDiffVectorBundle.of_le hn1
  -- the Hadamard quotient read in `e` is that rescaling near `(x₀, 0)`
  rw [e.contMDiffAt_iff (e.mem_source.2 hb₀)]
  have : ContMDiffVectorBundle n F V IM := ContMDiffVectorBundle.of_le hn
  refine ⟨((e.contMDiffAt_iff (e.mem_source.2 hb₀)).1 (huAt _ hx₀)).1.of_le le_self_add,
    hh.congr_of_eventuallyEq ?_⟩
  have hN₁ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p ∈ W := hW.mem_nhds hx₀
  have hN₂ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.1 ∈ (chartAt HX x₀).source :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt HX x₀).open_source.mem_nhds (mem_chart_source HX x₀))
  have hN₃ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), g p ∈ e.baseSet :=
    (hgW.continuousAt (hW.mem_nhds hx₀)).preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)
  filter_upwards [hN₁, hN₂, hN₃] with ⟨x, r⟩ hxW hxs hb
  have hfx : ∀ w, f (φ x, w) = (e ⟨g (x, w), u (x, w)⟩).2 := fun w ↦ by
    rw [hf_def]
    dsimp only
    rw [φ.left_inv (by rwa [extChartAt_source])]
  dsimp only
  rcases eq_or_ne r 0 with rfl | hr
  · have hs := (e.contMDiffAt_iff (e.mem_source.2 hb)).1 (huAt _ hxW)
    rw [fiberRescale_zero, snd_trivialization_hadamardQuotient_zero hs.1.continuousAt hb
      (hs.2.mdifferentiableAt (by simp)) (hu0 x hxW)]
    simp only [hfx]
  · rw [hadamardQuotient_of_ne_zero hr, fiberRescale_of_ne_zero _ hr]
    dsimp only
    rw [smul_eq_mul, mul_one, hfx, ← (e.linear ℝ hb).map_smul]

/-- **Smoothness of the Hadamard quotient.** Let `V → M` be a smooth real vector bundle with
complete model fibre, `X` a manifold without boundary, `W ⊆ X × ℝ` an open set, and `u` a
section of `V` along `g : X × ℝ → M` that is `C^(n+1)` on `W` as a map into the total space and
vanishes at the points `(x, 0)` of `W`. Then the Hadamard quotient of `u` is `C^n` on `W` as a
map into the total space. -/
theorem contMDiffOn_hadamardQuotient (hW : IsOpen W)
    (hu : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) W)
    (hu0 : ∀ x, (x, (0 : ℝ)) ∈ W → u (x, 0) = 0) :
    ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (g p) (hadamardQuotient IX F g u p)) W := by
  rintro ⟨x₀, r₀⟩ hp₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases eq_or_ne r₀ 0 with rfl | hr₀
  · exact contMDiffAt_hadamardQuotient_zero hW hu hu0 hp₀
  have hs : ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) n (fun p : X × ℝ ↦ p.2) (x₀, r₀) :=
    contMDiffAt_snd
  refine (ContMDiffAt.smul_totalSpace (hs.inv₀ hr₀) ((hu.contMDiffAt (hW.mem_nhds hp₀)).of_le
    le_self_add)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually_ne hr₀] with p hp
  rw [hadamardQuotient_of_ne_zero hp]

end SymplecticGeometry
