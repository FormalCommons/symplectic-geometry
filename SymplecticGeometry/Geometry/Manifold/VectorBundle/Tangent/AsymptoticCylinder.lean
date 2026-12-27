/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import SymplecticGeometry.Topology.VectorBundle.Tendsto

/-!
# Frames along the free homotopy traced by a cylinder with asymptotic loops

Let `f : ℝ × ℝ → M` be a cylinder in a manifold whose loops `t ↦ f (s, t)` converge to loops
`γ₀` and `γ₁` as `s → ∓∞`, and let `TauCeti.asymptoticLoopHomotopy` be the free homotopy of loops
that it traces, which runs through the loop of `f` at the height `s = log (r / (1 - r))` at the
time `r ∈ (0, 1)`, and is closed up by `γ₀` and `γ₁` at `r = 0` and `r = 1`.

A frame `φ z : G →L T_(f z) M` along the cylinder, from a finite-dimensional space `G`, whose
vectors converge in the tangent bundle to those of frames `ψ₀ t` and `ψ₁ t` along the two loops,
is reparametrized and closed up in the same way (`SymplecticGeometry.asymptoticLoopFrame`). The
result is a frame along the free homotopy that is continuous as a map into the tangent bundle
(`SymplecticGeometry.continuous_asymptoticLoopFrame`).

The proof applies Tau Ceti's `TauCeti.continuous_asymptoticLoopHomotopy_family` to the cylinders
`z ↦ (f z, φ z v)` of the tangent bundle, one for each vector `v ∈ G`. Its hypothesis that the
loops converge locally uniformly in `v` comes from the convergence on each vector, since the
frames are linear and `G` is finite-dimensional (`Bundle.tendsto_prod_mk_apply_of_forall_tendsto`).

The map `SymplecticGeometry.asymptoticLoopFrame` is built like the private map of the square
underlying `TauCeti.asymptoticLoopHomotopy`, but from frames that are not paths of linear maps:
they are continuous only as maps into the tangent bundle.
-/

public section

open Bundle Filter Set Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The frame along the free homotopy of loops traced by a cylinder with asymptotic loops: at the
point `(r, t)` of the square, the frame `ψ₀ t` of the loop at `-∞` if `r = 0`, the frame `ψ₁ t` of
the loop at `+∞` if `r = 1`, and the frame `φ (log (r / (1 - r)), t)` of the cylinder in
between. -/
noncomputable def asymptoticLoopFrame (φ : ℝ × ℝ → G →L[ℝ] E)
    (ψ₀ ψ₁ : unitInterval → G →L[ℝ] E) (q : unitInterval × unitInterval) : G →L[ℝ] E :=
  if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
    else φ (Real.log (q.1 / (1 - q.1)), q.2)

theorem asymptoticLoopFrame_def (φ : ℝ × ℝ → G →L[ℝ] E) (ψ₀ ψ₁ : unitInterval → G →L[ℝ] E)
    (q : unitInterval × unitInterval) :
    asymptoticLoopFrame φ ψ₀ ψ₁ q = if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
      else φ (Real.log (q.1 / (1 - q.1)), q.2) :=
  (rfl)

variable {φ : ℝ × ℝ → G →L[ℝ] E} {ψ₀ ψ₁ : unitInterval → G →L[ℝ] E}

@[simp]
theorem asymptoticLoopFrame_zero (t : unitInterval) :
    asymptoticLoopFrame φ ψ₀ ψ₁ (0, t) = ψ₀ t := by
  simp [asymptoticLoopFrame_def]

@[simp]
theorem asymptoticLoopFrame_one (t : unitInterval) :
    asymptoticLoopFrame φ ψ₀ ψ₁ (1, t) = ψ₁ t := by
  simp [asymptoticLoopFrame_def]

theorem asymptoticLoopFrame_of_mem_Ioo {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1)
    (t : unitInterval) :
    asymptoticLoopFrame φ ψ₀ ψ₁ (r, t) = φ (Real.log (r / (1 - r)), t) := by
  simp [asymptoticLoopFrame_def, hr.1.ne', hr.2.ne]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The loop `t ↦ (γ t, ψ t v)` in the tangent bundle of a frame `ψ` along a loop `γ`. -/
private def framePath {x : M} (γ : Path x x) (ψ : unitInterval → G →L[ℝ] E)
    (hψ : Continuous fun p : unitInterval × G ↦ (⟨γ p.1, ψ p.1 p.2⟩ : TangentBundle I M))
    (hloop : ψ 0 = ψ 1) (v : G) :
    Path (⟨x, ψ 0 v⟩ : TangentBundle I M) ⟨x, ψ 0 v⟩ where
  toFun t := ⟨γ t, ψ t v⟩
  continuous_toFun := hψ.comp (continuous_id.prodMk continuous_const)
  source' := congrArg (fun a : M ↦ (⟨a, ψ 0 v⟩ : TangentBundle I M)) γ.source
  target' := by
    rw [← hloop]
    exact congrArg (fun a : M ↦ (⟨a, ψ 0 v⟩ : TangentBundle I M)) γ.target

private theorem framePath_apply {x : M} (γ : Path x x) (ψ : unitInterval → G →L[ℝ] E)
    (hψ : Continuous fun p : unitInterval × G ↦ (⟨γ p.1, ψ p.1 p.2⟩ : TangentBundle I M))
    (hloop : ψ 0 = ψ 1) (v : G) (t : unitInterval) :
    framePath γ ψ hψ hloop v t = ⟨γ t, ψ t v⟩ :=
  (rfl)

variable [FiniteDimensional ℝ G]

/-- **A frame along a cylinder with asymptotic frames is continuous along the closed-up free
homotopy.** Let `f : ℝ × ℝ → M` be a continuous cylinder with loops `t ↦ f (s, t)` on `[0, 1]`,
converging to loops `γ₀` and `γ₁` as `s → ∓∞`, and let `φ z : G →L T_(f z) M` be a frame along
it, from a finite-dimensional space `G`, continuous into the tangent bundle and periodic in `t`.
Let `ψ₀ t : G →L T_(γ₀ t) M` and `ψ₁ t : G →L T_(γ₁ t) M` be frames along the two loops,
continuous into the tangent bundle and closing up at `t = 1`, such that for each vector `v`,
`(f, φ · v)` tends to `(γ₀ t, ψ₀ t v)` as `s → -∞` and to `(γ₁ t, ψ₁ t v)` as `s → +∞`, jointly
with the angular coordinate tending to `t`. Then the frame `SymplecticGeometry.asymptoticLoopFrame`
along the free homotopy `TauCeti.asymptoticLoopHomotopy` traced by `f` is continuous as a map
into the tangent bundle. -/
theorem continuous_asymptoticLoopFrame {f : ℝ × ℝ → M} {x y : M} {γ₀ : Path x x}
    {γ₁ : Path y y} (hf : Continuous f) (hloop : ∀ s, f (s, 0) = f (s, 1))
    (h₀ : ∀ t : unitInterval, Tendsto f (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval, Tendsto f (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hφ : Continuous fun p : (ℝ × ℝ) × G ↦ (⟨f p.1, φ p.1 p.2⟩ : TangentBundle I M))
    (hφloop : ∀ s, φ (s, 0) = φ (s, 1))
    (hψ₀ : Continuous fun p : unitInterval × G ↦ (⟨γ₀ p.1, ψ₀ p.1 p.2⟩ : TangentBundle I M))
    (hψ₁ : Continuous fun p : unitInterval × G ↦ (⟨γ₁ p.1, ψ₁ p.1 p.2⟩ : TangentBundle I M))
    (hψ₀loop : ψ₀ 0 = ψ₀ 1) (hψ₁loop : ψ₁ 0 = ψ₁ 1)
    (hφ₀ : ∀ v (t : unitInterval), Tendsto (fun z ↦ (⟨f z, φ z v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ₀ t, ψ₀ t v⟩))
    (hφ₁ : ∀ v (t : unitInterval), Tendsto (fun z ↦ (⟨f z, φ z v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ₁ t, ψ₁ t v⟩)) :
    Continuous fun p : (unitInterval × unitInterval) × G ↦
      (⟨TauCeti.asymptoticLoopHomotopy hf hloop h₀ h₁ p.1, asymptoticLoopFrame φ ψ₀ ψ₁ p.1 p.2⟩ :
        TangentBundle I M) := by
  -- The cylinders `z ↦ (f z, φ z v)` of the tangent bundle, one for each `v`.
  -- Tangent vectors are elements of `E`, so `congrArg` moves a vector to an equal base point.
  set w : G → ℝ × ℝ → TangentBundle I M := fun v z ↦ ⟨f z, φ z v⟩ with hw_def
  have hw : ∀ v, Continuous (w v) := fun v ↦ hφ.comp (continuous_id.prodMk continuous_const)
  have hwloop : ∀ v s, w v (s, 0) = w v (s, 1) := fun v s ↦ by
    simp only [hw_def, hφloop s]
    exact congrArg (fun a : M ↦ (⟨a, φ (s, 1) v⟩ : TangentBundle I M)) (hloop s)
  have hfam := TauCeti.continuous_asymptoticLoopHomotopy_family (w := w)
    (γ₀ := framePath γ₀ ψ₀ hψ₀ hψ₀loop) (γ₁ := framePath γ₁ ψ₁ hψ₁ hψ₁loop) hw hwloop
    (fun v t ↦ by simpa only [framePath_apply] using hφ₀ v t)
    (fun v t ↦ by simpa only [framePath_apply] using hφ₁ v t)
    (hφ.comp (continuous_snd.prodMk continuous_fst))
    -- the values of `framePath` are `(γ t, ψ t v)` by definition (`framePath_apply`)
    (hψ₀.comp (continuous_snd.prodMk continuous_fst))
    (hψ₁.comp (continuous_snd.prodMk continuous_fst))
    (fun v t ↦ tendsto_prod_mk_apply_of_forall_tendsto (fun v ↦ hφ₀ v t) v)
    (fun v t ↦ tendsto_prod_mk_apply_of_forall_tendsto (fun v ↦ hφ₁ v t) v)
  refine (hfam.comp (continuous_snd.prodMk continuous_fst)).congr fun ⟨⟨r, t⟩, v⟩ ↦ ?_
  -- The homotopy of each cylinder of the tangent bundle lies over that of `f`, with the frame
  -- as its fibre component.
  simp only [Function.comp_apply]
  by_cases hr₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext hr₀
    rw [ContinuousMap.HomotopyWith.apply_zero, Path.coe_toContinuousMap, framePath_apply,
      asymptoticLoopFrame_zero]
    exact congrArg (fun a : M ↦ (⟨a, ψ₀ t v⟩ : TangentBundle I M))
      (ContinuousMap.HomotopyWith.apply_zero _ t).symm
  by_cases hr₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext hr₁
    rw [ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap, framePath_apply,
      asymptoticLoopFrame_one]
    exact congrArg (fun a : M ↦ (⟨a, ψ₁ t v⟩ : TangentBundle I M))
      (ContinuousMap.HomotopyWith.apply_one _ t).symm
  have hr : (r : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr₀), lt_of_le_of_ne r.property.2 hr₁⟩
  rw [TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr,
    TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr, asymptoticLoopFrame_of_mem_Ioo hr]

end SymplecticGeometry

end
