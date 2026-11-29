/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

import SymplecticGeometry.Analysis.Calculus.FiberRescale
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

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
* at `(x, 0)` it is the fibre component, in Tau Ceti's splitting
  `TauCeti.Bundle.zeroSectionTangentEquiv` of the tangent space along the zero section, of the
  image of `(0, 1)` under the differential of `u` as a map into the total space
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
* `TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_snd`: for a section `s` along a map `b`, the
  fibre component, in the splitting `TauCeti.Bundle.zeroSectionTangentEquiv`, of the
  differential of `s` as a map into the total space is `TauCeti.sectionLinearization`.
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

namespace TauCeti.Bundle

variable {𝕜 EN HN N EB HB B F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- For a section `s` along a map `b : N → B`, differentiable at `x` as a map into the total
space, the fibre component of its differential at `x`, in the splitting
`TauCeti.Bundle.zeroSectionTangentEquiv` at `b x`, is the linearization
`TauCeti.sectionLinearization` of `s` at `x`. The splitting is that of the tangent space at the
zero vector over `b x`, which is the tangent space at `s x` when `s x = 0`; in general both are
the model space, and the differential is read in the chart at `s x`. -/
theorem zeroSectionTangentEquiv_mfderiv_snd {b : N → B} {s : ∀ y, V (b y)} {x : N}
    (hs : MDifferentiableAt IN (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F (b y) (s y)) x)
    (v : TangentSpace IN x) :
    (zeroSectionTangentEquiv (I := IB) (b x)
      (mfderiv IN (IB.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F (b y) (s y)) x v)).2 =
        sectionLinearization (F := F) IN b s x v := by
  have h := (TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.1 hs.hasMFDerivAt).2
  -- the tangent spaces at `⟨b x, s x⟩` and at `0_{b x}` are both the model space
  erw [zeroSectionTangentEquiv_apply]
  rw [sectionLinearization_def, ContinuousLinearMap.comp_apply,
    mvfderiv, h.mfderiv]
  -- both sides are the inverse of the trivialization at `b x` applied to the fibre component of
  -- the differential; `NormedSpace.fromTangentSpace` is the identity of `F`
  rfl

end TauCeti.Bundle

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
map into the total space of `V`, its Hadamard quotient at `(x, 0)` is the fibre component, in
the splitting `TauCeti.Bundle.zeroSectionTangentEquiv` at `g (x, 0)`, of the image of the
tangent vector `(0, 1)` under the differential of `u` at `(x, 0)`. -/
theorem hadamardQuotient_zero_eq_mfderiv {x : X}
    (hu : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F))
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) (x, 0)) :
    hadamardQuotient IX F g u (x, 0) =
      (Bundle.zeroSectionTangentEquiv (I := IM) (g (x, 0))
        (mfderiv (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (fun p ↦ TotalSpace.mk' F (g p) (u p))
          (x, 0) ((0 : EX), (1 : ℝ)))).2 := by
  rw [hadamardQuotient_zero]
  exact (Bundle.zeroSectionTangentEquiv_mfderiv_snd hu _).symm

variable [IsManifold IX ∞ X] [IX.Boundaryless] [ContMDiffVectorBundle ∞ F V IM] [CompleteSpace F]
  {n : ℕ∞} {W : Set (X × ℝ)}

/-- Near a point `(x₀, 0)` of `W`, read in the trivialization of `V` at `g (x₀, 0)` and the chart
of `X` at `x₀`, the Hadamard quotient is the rescaling `fiberRescale` of the reading of `u`, and
so is `C^n` at `(x₀, 0)`. -/
private theorem contMDiffAt_hadamardQuotient_zero (hW : IsOpen W)
    (hu : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) W)
    (hu0 : ∀ x, (x, (0 : ℝ)) ∈ W → u (x, 0) = 0) {x₀ : X} (hx₀ : (x₀, (0 : ℝ)) ∈ W) :
    ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (g p) (hadamardQuotient IX F g u p)) (x₀, 0) := by
  set e := trivializationAt F V (g (x₀, 0))
  set φ := extChartAt IX x₀
  have hb₀ : g (x₀, 0) ∈ e.baseSet := mem_baseSet_trivializationAt F V _
  have huAt : ∀ p ∈ W, ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F)) (n + 1)
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) p := fun p hp ↦ hu.contMDiffAt (hW.mem_nhds hp)
  have hgW : ContinuousOn g W := (FiberBundle.continuous_proj F V).comp_continuousOn hu.continuousOn
  have hn1 : ((n : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : n ≤ ⊤)
  have : ContMDiffVectorBundle (n + 1) F V IM := ContMDiffVectorBundle.of_le hn1
  -- the chart of `X` at `x₀`, in the first variable
  set κ : EX × ℝ → X × ℝ := fun q ↦ (φ.symm q.1, q.2)
  have hκ : ContinuousOn κ (φ.target ×ˢ univ) :=
    ((continuousOn_extChartAt_symm x₀).comp continuousOn_fst
      fun q (hq : q ∈ φ.target ×ˢ univ) ↦ hq.1).prodMk
      continuous_snd.continuousOn
  -- the reading `f` of `u` and the open set `D` where it is defined
  set D : Set (EX × ℝ) := ((φ.target ×ˢ univ) ∩ κ ⁻¹' W) ∩ (g ∘ κ) ⁻¹' e.baseSet
  have hD₁ : IsOpen ((φ.target ×ˢ univ) ∩ κ ⁻¹' W) :=
    hκ.isOpen_inter_preimage ((isOpen_extChartAt_target x₀).prod isOpen_univ) hW
  have hD : IsOpen D :=
    (hgW.comp (hκ.mono inter_subset_left) fun q hq ↦ hq.2).isOpen_inter_preimage hD₁ e.open_baseSet
  set f : EX × ℝ → F := fun q ↦ (e ⟨g (κ q), u (κ q)⟩).2 with hf_def
  have hf : ContDiffOn ℝ (n + 1) f D := by
    refine ContMDiffOn.contDiffOn fun q (hq : q ∈ D) ↦ ?_
    have hκq : ContMDiffAt 𝓘(ℝ, EX × ℝ) (IX.prod 𝓘(ℝ, ℝ)) (n + 1) κ q :=
      ((((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.1.1.1)).of_le hn1).comp q
          contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
    exact ((e.contMDiffAt_iff (e.mem_source.2 (show g (κ q) ∈ e.baseSet from hq.2))).1
      ((huAt _ hq.1.2).comp q hκq)).2.contMDiffWithinAt
  have hf0 : ∀ y, (y, (0 : ℝ)) ∈ D → f (y, 0) = 0 := fun y hy ↦ by
    change (e ⟨g (φ.symm y, 0), u (φ.symm y, 0)⟩).2 = 0
    rw [hu0 _ hy.1.2]
    exact (e.linear ℝ hy.2).map_zero
  have hκ₀ : κ (φ x₀, 0) = (x₀, 0) := by simp [κ, φ]
  have hD₀ : (φ x₀, (0 : ℝ)) ∈ D := by
    refine ⟨⟨⟨mem_extChartAt_target x₀, mem_univ _⟩, ?_⟩, ?_⟩
    · change κ (φ x₀, 0) ∈ W
      rw [hκ₀]
      exact hx₀
    · change g (κ (φ x₀, 0)) ∈ e.baseSet
      rw [hκ₀]
      exact hb₀
  -- the rescaling of the reading is smooth at `(x₀, 0)`
  have hh : ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n
      (fun p : X × ℝ ↦ fiberRescale f ((φ p.1, (1 : ℝ)), p.2)) (x₀, 0) := by
    have hκ' : ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (EX × ℝ) × ℝ) n
        (fun p : X × ℝ ↦ ((φ p.1, (1 : ℝ)), p.2)) (x₀, 0) :=
      ((((contMDiffAt_extChartAt (x := x₀)).of_le hn).comp _ contMDiffAt_fst).prodMk_space
        contMDiffAt_const).prodMk_space contMDiffAt_snd
    exact (contDiffAt_fiberRescale_zero (p := (φ x₀, (1 : ℝ))) hD hf hf0
      hD₀).contMDiffAt.comp (x₀, 0) hκ'
  -- the Hadamard quotient read in `e` is that rescaling near `(x₀, 0)`
  have : ContMDiffVectorBundle n F V IM := ContMDiffVectorBundle.of_le hn
  rw [e.contMDiffAt_iff (e.mem_source.2 hb₀)]
  refine ⟨((e.contMDiffAt_iff (e.mem_source.2 hb₀)).1 (huAt _ hx₀)).1.of_le le_self_add,
    hh.congr_of_eventuallyEq ?_⟩
  have hN₁ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p ∈ W := hW.mem_nhds hx₀
  have hN₂ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.1 ∈ (chartAt HX x₀).source :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt HX x₀).open_source.mem_nhds (mem_chart_source HX x₀))
  have hN₃ : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), g p ∈ e.baseSet :=
    (hgW.continuousAt (hW.mem_nhds hx₀)).preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)
  filter_upwards [hN₁, hN₂, hN₃] with ⟨x, r⟩ hxW hxs hb
  have hκx : ∀ w, κ (φ x, w) = (x, w) := fun w ↦ by
    change (φ.symm (φ x), w) = (x, w)
    rw [φ.left_inv (by rwa [extChartAt_source])]
  have hfx : ∀ w, f (φ x, w) = (e ⟨g (x, w), u (x, w)⟩).2 := fun w ↦ by
    rw [hf_def]
    dsimp only
    rw [hκx]
  dsimp only
  rcases eq_or_ne r 0 with rfl | hr
  · have hs := (e.contMDiffAt_iff (e.mem_source.2 hb)).1 (huAt _ hxW)
    have hd := hs.2.mdifferentiableAt (by simp)
    have hc := congrArg (fun L ↦ L ((0 : EX), (1 : ℝ)))
      (continuousLinearMapAt_comp_sectionLinearization hs.1.continuousAt hb hd (hu0 x hxW))
    rw [hadamardQuotient_zero, fiberRescale_zero,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb]
    have h1 := congrArg (fun L ↦ L (1 : ℝ)) (mvfderiv_curry_right x (0 : ℝ) hd)
    -- the left side is that of `hc`, with the composition applied, and `inr 1 = (0, 1)`
    refine hc.trans (h1.symm.trans ?_)
    refine (mvfderiv_eq_fderiv_apply (𝕜 := ℝ) _ _ (1 : ℝ)).trans ?_
    simp only [hfx]
    rfl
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
