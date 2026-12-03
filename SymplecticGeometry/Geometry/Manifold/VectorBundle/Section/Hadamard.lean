/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization

import SymplecticGeometry.Geometry.Manifold.VectorBundle.FiberRescale
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Trivialization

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

The value at `(x, 0)` depends only on the germ of `u` there
(`SymplecticGeometry.hadamardQuotient_zero_congr`). For a section `v` of the tangent bundle of
`M` along `g` that vanishes at `(x, 0)` and a map `h : M → N` that is `C¹` at `g (x, 0)`, the
Hadamard quotient at `(x, 0)` of `p ↦ dh (v p)` along `h ∘ g` is `dh` applied to that of `v`
(`SymplecticGeometry.hadamardQuotient_mfderiv_apply_zero`), by
`TauCeti.sectionLinearization_clm_apply_of_continuousAt_inCoordinates`, since `dh` read in charts
is continuous at `g (x, 0)` (Mathlib's `ContMDiffAt.mfderiv_const`).

If `u` is differentiable at `(x, 0)` as a map into the total space and `u (x, r) = r • w r` near
`r = 0` for a family `w` continuous at `0`, the Hadamard quotient at `(x, 0)` is `w 0`
(`SymplecticGeometry.hadamardQuotient_zero_eq_of_eventuallyEq_smul`).

No star-shapedness of `W` in the variable `r` is needed: away from `r = 0` the quotient is a
smooth multiple of `u`, and near a point `(x₀, 0)` the statement is local. There `u` is read in
the trivialization of `V` at `g (x₀, 0)` and the chart of `X` at `x₀`, and its Hadamard quotient
becomes the rescaling `fiberRescale` of that reading in the variable `r` (with the vector `1`),
which is smooth by Hadamard's lemma with parameters
(`Bundle.Trivialization.contDiffAt_fiberRescale_snd_comp`,
`Geometry/Manifold/VectorBundle/FiberRescale.lean`, which the proof of
`SymplecticGeometry.contMDiffOn_vectorBundleRescaledFamily` also uses).

For a function `f : X × ℝ → G` into a complete normed space, `C¹` on `W` and zero at the points
`(x, 0)` of `W`, the Hadamard quotient of `f`, as a section of the trivial bundle along the
identity, is continuous on `W`, so it is bounded on every compact `K ⊆ W`, and `‖f p‖ ≤ C |p.2|`
there (`IsCompact.exists_forall_norm_le_mul_abs_snd`). If `f` is `C²`, the same holds for its
derivative along a `C¹` family of vectors `(A p, 0)` tangent to `X`
(`IsCompact.exists_forall_norm_mvfderiv_le_mul_abs_snd`), which is `C¹` and vanishes at `r = 0`
since `f` does.

## Main definitions and results

* `SymplecticGeometry.hadamardQuotient`: the section `u / r` along `g`, extended at `r = 0` by
  the derivative of `u` in the direction of `r`.
* `SymplecticGeometry.hadamardQuotient_of_ne_zero`, `SymplecticGeometry.hadamardQuotient_zero`:
  its values.
* `SymplecticGeometry.smul_hadamardQuotient`: Hadamard's factorization `u = r • û`.
* `SymplecticGeometry.contMDiffOn_hadamardQuotient`: its smoothness.
* `SymplecticGeometry.hadamardQuotient_zero_eq_mfderiv`: the value at `r = 0` through the
  differential of `u`.
* `SymplecticGeometry.hadamardQuotient_zero_congr`: that value depends only on the germ of `u`.
* `SymplecticGeometry.hadamardQuotient_mfderiv_apply_zero`: the value at `r = 0` commutes with a
  differential.
* `SymplecticGeometry.hadamardQuotient_zero_eq_of_eventuallyEq_smul`: the value at `r = 0` of
  the quotient of `r` times a family continuous at `0`.
* `IsCompact.exists_forall_norm_le_mul_abs_snd`: a function zero at `r = 0` is `O(r)` on compact
  sets.
* `IsCompact.exists_forall_norm_mvfderiv_le_mul_abs_snd`: so is its derivative along `X`.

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

/-- **The value at `r = 0` depends only on the germ.** If two sections `u` and `u'` along `g`
agree near `(x, 0)`, their Hadamard quotients agree at `(x, 0)`. -/
theorem hadamardQuotient_zero_congr {u' : ∀ p, V (g p)} {x : X}
    (h : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), u p = u' p) :
    hadamardQuotient IX F g u (x, 0) = hadamardQuotient IX F g u' (x, 0) := by
  rw [hadamardQuotient_zero, hadamardQuotient_zero, sectionLinearization_congr h]

section Tangent

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IM 1 M] [IsManifold IN 1 N]

/-- **The Hadamard quotient through a differential.** Let `v` be a section of the tangent bundle
of `M` along `g : X × ℝ → M` that vanishes at `(x, 0)` and is differentiable there as a map into
the tangent bundle, and let `h : M → N` be `C¹` at `g (x, 0)`. Then the Hadamard quotient at
`(x, 0)` of the section `p ↦ dh_{g p} (v p)` along `h ∘ g` is the image under `dh_{g (x, 0)}` of
the Hadamard quotient of `v` at `(x, 0)`. -/
theorem hadamardQuotient_mfderiv_apply_zero {v : ∀ p, TangentSpace IM (g p)} {h : M → N} {x : X}
    (hh : ContMDiffAt IM IN 1 h (g (x, 0)))
    (hv : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) IM.tangent
      (fun p ↦ TotalSpace.mk' EM (g p) (v p)) (x, 0))
    (hv0 : v (x, 0) = 0) :
    hadamardQuotient IX EN (V := TangentSpace IN) (fun p ↦ h (g p))
        (fun p ↦ mfderiv IM IN h (g p) (v p)) (x, 0) =
      mfderiv IM IN h (g (x, 0)) (hadamardQuotient IX EM (V := TangentSpace IM) g v (x, 0)) := by
  have hg : ContinuousAt g (x, 0) :=
    (FiberBundle.continuous_proj EM (TangentSpace IM)).continuousAt.comp hv.continuousAt
  -- the differential of `h`, read in the charts at `g (x, 0)` and `h (g (x, 0))`, is
  -- continuous at `g (x, 0)`
  have hΦ := ((hh.mfderiv_const (m := 0) (by simp)).continuousAt).comp hg
  rw [hadamardQuotient_zero, hadamardQuotient_zero,
    sectionLinearization_clm_apply_of_continuousAt_inCoordinates (b₂ := fun p ↦ h (g p)) hg
      (hh.continuousAt.comp hg) hΦ ((mdifferentiableAt_totalSpace _ _).1 hv).2 hv0]
  -- the two sides differ only by the identification of `TangentSpace` with the model space
  exact ContinuousLinearMap.comp_apply _ _ _

end Tangent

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

/-- **The Hadamard quotient on the slice of `r` times a continuous family.** Let `u` be
differentiable at `(x, 0)` as a map into the total space of `V`, and let `w r : V (g (x, r))` be
a family, continuous at `0` as a map into the total space, with `u (x, r) = r • w r` for `r` near
`0`. Then the Hadamard quotient of `u` at `(x, 0)` is `w 0`. -/
theorem hadamardQuotient_zero_eq_of_eventuallyEq_smul {x : X} {w : ∀ r : ℝ, V (g (x, r))}
    (hu : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) (IM.prod 𝓘(ℝ, F))
      (fun p ↦ TotalSpace.mk' F (g p) (u p)) (x, 0))
    (huw : ∀ᶠ r in 𝓝 (0 : ℝ), u (x, r) = r • w r)
    (hw : ContinuousAt (fun r ↦ TotalSpace.mk' F (g (x, r)) (w r)) 0) :
    hadamardQuotient IX F g u (x, 0) = w 0 := by
  set e := trivializationAt F V (g (x, 0))
  have hb : g (x, 0) ∈ e.baseSet := mem_baseSet_trivializationAt F V _
  have hg : ContinuousAt g (x, 0) :=
    (FiberBundle.continuous_proj F V).continuousAt.comp hu.continuousAt
  have hd := (TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.1 hu.hasMFDerivAt).2.mdifferentiableAt
  have h0 : u (x, 0) = 0 := by rw [huw.self_of_nhds, zero_smul]
  -- the base point and the fibre coordinate in `e` of `w` are continuous at `0`
  obtain ⟨hgx, hf⟩ := (FiberBundle.continuousAt_totalSpace F _).1 hw
  -- near `0`, the fibre coordinate of `u` in `e` is `r` times that of `w`
  have hbr : ∀ᶠ r in 𝓝 (0 : ℝ), g (x, r) ∈ e.baseSet :=
    hgx.preimage_mem_nhds (FiberBundle.eventually_mem_baseSet_trivializationAt F V _)
  have heq : (fun r ↦ (e ⟨g (x, r), u (x, r)⟩).2) =ᶠ[𝓝 0]
      fun r ↦ r • (e ⟨g (x, r), w r⟩).2 := by
    filter_upwards [huw, hbr] with r hr hr'
    rw [hr, ← (e.linear ℝ hr').map_smul]
  have hD := (((hasDerivAt_id (0 : ℝ)).smul_of_eq_zero hf rfl).congr_of_eventuallyEq heq).deriv
  rw [← e.symm_apply_apply_mk hb (hadamardQuotient IX F g u (x, 0)),
    ← e.symm_apply_apply_mk hb (w 0),
    snd_trivialization_hadamardQuotient_zero hg hb hd h0, fderiv_apply_one_eq_deriv, hD,
    one_smul]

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
  set φ := extChartAt IX x₀
  have hn1 : ((n : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have : ContMDiffVectorBundle (n + 1) F V IM := ContMDiffVectorBundle.of_le hn1
  -- the chart of `X` at `x₀`, in the first variable
  have hκ : ContMDiffOn 𝓘(ℝ, EX × ℝ) (IX.prod 𝓘(ℝ, ℝ)) (n + 1)
      (fun q : EX × ℝ ↦ (φ.symm q.1, q.2)) (φ.target ×ˢ univ) := fun q hq ↦
    (((((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq.1)).of_le hn1).comp q
        contDiff_fst.contMDiff.contMDiffAt).prodMk
          contDiff_snd.contMDiff.contMDiffAt).contMDiffWithinAt
  have hκ₀ : (φ.symm (φ x₀), (0 : ℝ)) = (x₀, 0) := by simp [φ]
  have hκ' : ContMDiffAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (EX × ℝ) × ℝ) n
      (fun p : X × ℝ ↦ ((φ p.1, (1 : ℝ)), p.2)) (x₀, 0) :=
    ((((contMDiffAt_extChartAt (x := x₀)).of_le (by exact_mod_cast le_top)).comp _
      contMDiffAt_fst).prodMk_space contMDiffAt_const).prodMk_space contMDiffAt_snd
  refine ContDiffAt.contMDiffAt ?_ |>.comp (x₀, 0) hκ'
  exact (trivializationAt F V (g (x₀, 0))).contDiffAt_fiberRescale_snd_comp (q := (φ x₀, 1))
    ((isOpen_extChartAt_target x₀).prod isOpen_univ) hκ hW hu (fun y _ hy ↦ hu0 _ hy)
    ⟨mem_extChartAt_target x₀, mem_univ _⟩ (by rwa [hκ₀])
    (by rw [hκ₀]; exact mem_baseSet_trivializationAt F V _)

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
    (hgW.continuousAt (hW.mem_nhds hx₀)).preimage_mem_nhds
      (FiberBundle.eventually_mem_baseSet_trivializationAt F V _)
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


/-! ### Functions that vanish at `r = 0` are `O(r)` on compact sets -/

section Bound

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **A function that vanishes at `r = 0` is `O(r)` on compact sets.** Let `X` be a manifold
without boundary, `W ⊆ X × ℝ` an open set and `f : X × ℝ → G` a function that is `C¹` on `W`
and vanishes at the points `(x, 0)` of `W`. For every compact `K ⊆ W` there is `C` with
`‖f p‖ ≤ C * |p.2|` on `K`. -/
theorem _root_.IsCompact.exists_forall_norm_le_mul_abs_snd {K : Set (X × ℝ)} (hK : IsCompact K)
    (hKW : K ⊆ W) (hW : IsOpen W) {f : X × ℝ → G}
    (hf : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, G) 1 f W)
    (hf0 : ∀ x, (x, (0 : ℝ)) ∈ W → f (x, 0) = 0) :
    ∃ C, ∀ p ∈ K, ‖f p‖ ≤ C * |p.2| := by
  -- `f` is a section of the trivial bundle along the identity; its Hadamard quotient is
  -- continuous on `W`, hence bounded on `K`.
  have hu : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) ((IX.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G)) ((0 : ℕ∞) + 1)
      (fun p ↦ TotalSpace.mk' G (E := Bundle.Trivial (X × ℝ) G) (id p) (f p)) W := fun p hp ↦
    contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, by simpa using hf p hp⟩
  have hc : ContinuousOn
      (fun p ↦ (hadamardQuotient IX G (V := Bundle.Trivial (X × ℝ) G) id f p : G)) W :=
    (Bundle.Trivial.homeomorphProd (X × ℝ) G).continuous.snd.comp_continuousOn
      (contMDiffOn_hadamardQuotient hW hu hf0).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKW)
  refine ⟨C, fun ⟨x, r⟩ hp ↦ ?_⟩
  rw [← smul_hadamardQuotient (IX := IX) (F := G) (V := Bundle.Trivial (X × ℝ) G) (g := id)
    (u := f) (p := (x, r)) fun h : r = 0 ↦ by subst h; exact hf0 x (hKW hp), norm_smul,
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ hp) (abs_nonneg _)

/-- **The derivative along `X` of a function that vanishes at `r = 0` is `O(r)`.** Let `X` be a
manifold without boundary, `W ⊆ X × ℝ` an open set, `f : X × ℝ → G` a function that is `C²` on
`W` and vanishes at the points `(x, 0)` of `W`, and `p ↦ A p` a family of tangent vectors to `X`
at `p.1`, `C¹` on `W`. For every compact `K ⊆ W` there is `C` such that the derivative of `f` at
`p` along the vector `(A p, 0)` has norm at most `C * |p.2|` on `K`. -/
theorem _root_.IsCompact.exists_forall_norm_mvfderiv_le_mul_abs_snd {K : Set (X × ℝ)}
    (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W) {f : X × ℝ → G}
    (hf : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, G) 2 f W)
    (hf0 : ∀ x, (x, (0 : ℝ)) ∈ W → f (x, 0) = 0) {A : Π p : X × ℝ, TangentSpace IX p.1}
    (hA : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) IX.tangent 1
      (fun p ↦ (TotalSpace.mk' EX p.1 (A p) : TangentBundle IX X)) W) :
    ∃ C, ∀ p ∈ K, ‖mvfderiv (IX.prod 𝓘(ℝ, ℝ)) f p (A p, (0 : ℝ))‖ ≤ C * |p.2| := by
  -- The tangent vector `(A p, 0)` to the product, which has no component along `ℝ`.
  have hlift : ContMDiffOn (IX.prod 𝓘(ℝ, ℝ)) (IX.prod 𝓘(ℝ, ℝ)).tangent 1
      (fun p ↦ (equivTangentBundleProd IX X 𝓘(ℝ, ℝ) ℝ).symm (⟨p.1, A p⟩, ⟨p.2, 0⟩)) W :=
    contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
      (hA.prodMk (contMDiff_tangentBundle_mk_zero contMDiff_snd).contMDiffOn)
  refine hK.exists_forall_norm_le_mul_abs_snd hKW hW
    (hf.contMDiffOn_mvfderiv_apply hW hlift (by norm_num)) fun x hx ↦ ?_
  have hfx : MDifferentiableAt (IX.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, G) f (x, 0) :=
    ((hf _ hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by norm_num)
  -- Along the slice `r = 0`, `f` vanishes near `x`, so its derivative along `X` is zero there.
  have hloc : (fun y ↦ f (y, 0)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hx)] with y hy using hf0 y hy
  have h := congrArg (· (A (x, 0))) (mvfderiv_curry_left x (0 : ℝ) hfx)
  simp only [hloc.mvfderiv_eq, mvfderiv_const] at h
  exact h.symm

end Bound

end SymplecticGeometry
