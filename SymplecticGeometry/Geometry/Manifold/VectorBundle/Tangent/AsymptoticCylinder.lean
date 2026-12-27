/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Tendsto

/-!
# Frames along the free homotopy traced by a cylinder with asymptotic loops

Let `f : ℝ × ℝ → M` be a cylinder in a manifold whose loops `t ↦ f (s, t)` converge to loops
`γ₀` and `γ₁` as `s → ∓∞`, and let `TauCeti.asymptoticLoopHomotopy` be the free homotopy of loops
that it traces, which runs through the loop of `f` at the height `s = log (r / (1 - r))` at the
time `r ∈ (0, 1)`, and is closed up by `γ₀` and `γ₁` at `r = 0` and `r = 1`.

The map `SymplecticGeometry.asymptoticLoopMap φ ψ₀ ψ₁` of the square does the same for any maps
`φ : ℝ × ℝ → Y` and `ψ₀ ψ₁ : I → Y`; for a cylinder and its asymptotic loops it is the homotopy
itself (`SymplecticGeometry.asymptoticLoopHomotopy_eq_asymptoticLoopMap`). Applied to a frame
`φ z : G →L T_(f z) M` along the cylinder, from a finite-dimensional space `G`, whose vectors
converge in the tangent bundle to those of frames `ψ₀ t` and `ψ₁ t` along the two loops, it gives
a frame along the free homotopy that is continuous as a map into the tangent bundle
(`SymplecticGeometry.continuous_asymptoticLoopHomotopy_asymptoticLoopMap`).

The proof applies Tau Ceti's `TauCeti.continuous_asymptoticLoopHomotopy_family` to the cylinders
`z ↦ (f z, φ z v)` of the tangent bundle, one for each vector `v ∈ G`. Its hypothesis that the
loops converge locally uniformly in `v` comes from the convergence on each vector, since the
frames are linear and `G` is finite-dimensional (`Bundle.tendsto_prod_mk_apply_of_forall_tendsto`).
The frames `ψ₀` and `ψ₁` close up at `t = 1` because they are limits of the periodic frame `φ`
(`Bundle.eq_of_tendsto_mk_nhds_mk`).

The map `SymplecticGeometry.asymptoticLoopMap` is built like the private map of the square
underlying `TauCeti.asymptoticLoopHomotopy`, but from maps `ψ₀`, `ψ₁` that are not paths: the
frames are continuous only as maps into the tangent bundle.
-/

public section

open Bundle Filter Set Topology

namespace SymplecticGeometry

section Map

variable {Y : Type*}

/-- The map of the square that is `ψ₀ t` at the point `(0, t)`, `ψ₁ t` at `(1, t)`, and
`φ (log (r / (1 - r)), t)` at `(r, t)` for `0 < r < 1`. -/
noncomputable def asymptoticLoopMap (φ : ℝ × ℝ → Y) (ψ₀ ψ₁ : unitInterval → Y)
    (q : unitInterval × unitInterval) : Y :=
  if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
    else φ (Real.log (q.1 / (1 - q.1)), q.2)

theorem asymptoticLoopMap_def (φ : ℝ × ℝ → Y) (ψ₀ ψ₁ : unitInterval → Y)
    (q : unitInterval × unitInterval) :
    asymptoticLoopMap φ ψ₀ ψ₁ q = if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
      else φ (Real.log (q.1 / (1 - q.1)), q.2) :=
  (rfl)

variable {φ : ℝ × ℝ → Y} {ψ₀ ψ₁ : unitInterval → Y}

@[simp]
theorem asymptoticLoopMap_zero (t : unitInterval) : asymptoticLoopMap φ ψ₀ ψ₁ (0, t) = ψ₀ t := by
  simp [asymptoticLoopMap_def]

@[simp]
theorem asymptoticLoopMap_one (t : unitInterval) : asymptoticLoopMap φ ψ₀ ψ₁ (1, t) = ψ₁ t := by
  simp [asymptoticLoopMap_def]

theorem asymptoticLoopMap_of_mem_Ioo {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1)
    (t : unitInterval) :
    asymptoticLoopMap φ ψ₀ ψ₁ (r, t) = φ (Real.log (r / (1 - r)), t) := by
  simp [asymptoticLoopMap_def, hr.1.ne', hr.2.ne]

/-- A map `g` applied to the map of the square of `φ`, `ψ₀` and `ψ₁` is the map of the square of
their composites with `g`. -/
theorem apply_asymptoticLoopMap {Z : Type*} (g : Y → Z) (q : unitInterval × unitInterval) :
    g (asymptoticLoopMap φ ψ₀ ψ₁ q) = asymptoticLoopMap (g ∘ φ) (g ∘ ψ₀) (g ∘ ψ₁) q := by
  simp only [asymptoticLoopMap_def]
  split_ifs <;> rfl

/-- **The free homotopy traced by a cylinder is its map of the square.** The free homotopy of loops
`TauCeti.asymptoticLoopHomotopy` traced by a cylinder `w` with asymptotic loops `γ₀` and `γ₁`
is `SymplecticGeometry.asymptoticLoopMap w γ₀ γ₁` at every point of the square. -/
theorem asymptoticLoopHomotopy_eq_asymptoticLoopMap [TopologicalSpace Y] {w : ℝ × ℝ → Y}
    {x y : Y} {γ₀ : Path x x} {γ₁ : Path y y} (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (q : unitInterval × unitInterval) :
    TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁ q = asymptoticLoopMap w γ₀ γ₁ q := by
  obtain ⟨r, t⟩ := q
  by_cases hr₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext hr₀
    simp
  by_cases hr₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext hr₁
    simp
  have hr : (r : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr₀), lt_of_le_of_ne r.property.2 hr₁⟩
  rw [TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr, asymptoticLoopMap_of_mem_Ioo hr]

end Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {φ : ℝ × ℝ → G →L[ℝ] E} {ψ₀ ψ₁ : unitInterval → G →L[ℝ] E}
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


/-- A frame `ψ` along a loop `γ` that is a limit, along `l` in the height, of a frame `φ` along a
periodic cylinder `f`, periodic too, closes up: `ψ 0 = ψ 1`. -/
private theorem eq_zero_one_of_tendsto {f : ℝ × ℝ → M} {x : M} {γ : Path x x}
    {ψ : unitInterval → G →L[ℝ] E} {l : Filter ℝ} [l.NeBot] (hloop : ∀ s, f (s, 0) = f (s, 1))
    (hφloop : ∀ s, φ (s, 0) = φ (s, 1))
    (h : ∀ v (t : unitInterval), Tendsto (fun z ↦ (⟨f z, φ z v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ t, ψ t v⟩)) :
    ψ 0 = ψ 1 := by
  ext v
  -- Restrict the convergence at `t = 0` and at `t = 1` to the lines `s ↦ (s, 0)` and `(s, 1)`.
  have h₀ := (h v 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := ((0 : unitInterval) : ℝ))))
  have h₁ := (h v 1).comp (tendsto_id.prodMk (tendsto_const_nhds (x := ((1 : unitInterval) : ℝ))))
  simp only [Function.comp_def, id, Set.Icc.coe_zero, Set.Icc.coe_one, ← hφloop] at h₀ h₁
  -- Tangent vectors are elements of `E`, so `congrArg` moves a vector to an equal base point.
  rw [show (fun s ↦ (⟨f (s, 1), φ (s, 0) v⟩ : TangentBundle I M)) = fun s ↦ ⟨f (s, 0), φ (s, 0) v⟩
    from funext fun s ↦ congrArg (fun a : M ↦ (⟨a, φ (s, 0) v⟩ : TangentBundle I M))
      (hloop s).symm] at h₁
  rw [congrArg (fun a : M ↦ (⟨a, ψ 0 v⟩ : TangentBundle I M)) γ.source] at h₀
  rw [congrArg (fun a : M ↦ (⟨a, ψ 1 v⟩ : TangentBundle I M)) γ.target] at h₁
  exact eq_of_tendsto_mk_nhds_mk (F := E) h₀ h₁

variable [FiniteDimensional ℝ G]

/-- **A frame along a cylinder with asymptotic frames is continuous along the closed-up free
homotopy.** Let `f : ℝ × ℝ → M` be a continuous cylinder with loops `t ↦ f (s, t)` on `[0, 1]`,
converging to loops `γ₀` and `γ₁` as `s → ∓∞`, and let `φ z : G →L T_(f z) M` be a frame along
it, from a finite-dimensional space `G`, continuous into the tangent bundle and periodic in `t`.
Let `ψ₀ t : G →L T_(γ₀ t) M` and `ψ₁ t : G →L T_(γ₁ t) M` be frames along the two loops,
continuous into the tangent bundle, such that for each vector `v`, `(f, φ · v)` tends to
`(γ₀ t, ψ₀ t v)` as `s → -∞` and to `(γ₁ t, ψ₁ t v)` as `s → +∞`, jointly with the angular
coordinate tending to `t`. Then the frame `SymplecticGeometry.asymptoticLoopMap φ ψ₀ ψ₁` along the
free homotopy `TauCeti.asymptoticLoopHomotopy` traced by `f` is continuous as a map into the
tangent bundle. -/
theorem continuous_asymptoticLoopHomotopy_asymptoticLoopMap {f : ℝ × ℝ → M} {x y : M}
    {γ₀ : Path x x} {γ₁ : Path y y} (hf : Continuous f) (hloop : ∀ s, f (s, 0) = f (s, 1))
    (h₀ : ∀ t : unitInterval, Tendsto f (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval, Tendsto f (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hφ : Continuous fun p : (ℝ × ℝ) × G ↦ (⟨f p.1, φ p.1 p.2⟩ : TangentBundle I M))
    (hφloop : ∀ s, φ (s, 0) = φ (s, 1))
    (hψ₀ : Continuous fun p : unitInterval × G ↦ (⟨γ₀ p.1, ψ₀ p.1 p.2⟩ : TangentBundle I M))
    (hψ₁ : Continuous fun p : unitInterval × G ↦ (⟨γ₁ p.1, ψ₁ p.1 p.2⟩ : TangentBundle I M))
    (hφ₀ : ∀ v (t : unitInterval), Tendsto (fun z ↦ (⟨f z, φ z v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ₀ t, ψ₀ t v⟩))
    (hφ₁ : ∀ v (t : unitInterval), Tendsto (fun z ↦ (⟨f z, φ z v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ₁ t, ψ₁ t v⟩)) :
    Continuous fun p : (unitInterval × unitInterval) × G ↦
      (⟨TauCeti.asymptoticLoopHomotopy hf hloop h₀ h₁ p.1, asymptoticLoopMap φ ψ₀ ψ₁ p.1 p.2⟩ :
        TangentBundle I M) := by
  have hψ₀loop : ψ₀ 0 = ψ₀ 1 := eq_zero_one_of_tendsto hloop hφloop hφ₀
  have hψ₁loop : ψ₁ 0 = ψ₁ 1 := eq_zero_one_of_tendsto hloop hφloop hφ₁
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
  rw [Function.comp_apply, asymptoticLoopHomotopy_eq_asymptoticLoopMap,
    asymptoticLoopHomotopy_eq_asymptoticLoopMap hf]
  -- `simp` does not rewrite the base point, on which the type of the vector depends; `rw` does.
  rw [asymptoticLoopMap_def f]
  simp only [asymptoticLoopMap_def, framePath_apply]
  split_ifs with hr₀ hr₁
  · rw [ite_eq_left hr₀]
  · rw [ite_eq_right hr₀, ite_eq_left hr₁]
  · rw [ite_eq_right hr₀, ite_eq_right hr₁]

end SymplecticGeometry

end
