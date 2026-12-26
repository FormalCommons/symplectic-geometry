/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.VectorBundle.Complex.RectangleTrans
import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.WittExtension
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.SymplecticFrame

/-!
# The torus clutching number as the Maslov index of a change of frame

Let `u` and `u'` be maps of the plane, read on the unit square as cylinders: they close up in `t`,
agree along the edge `s = 0`, and agree along the edge `s = 1`. Gluing `u` run backwards to `u'`
along `s = 0` gives the map `T = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` of the
torus. Let `χ` and `χ'` be symplectic frames of the tangent bundle along `u` and `u'` on the unit
square, with a symplectic model `(W, ω₀)`, periodic in `t` and equal along `s = 0`. The maps and
the frames need only be continuous.

The main result,
`TauCeti.SmoothTwoForm.IsSymplecticFrame.maslovIndex_transitionLoop_eq_torusClutchingNumber`,
says that the Maslov index of the change of frame `t ↦ χ (1, t)⁻¹ ∘ χ' (1, t)` along the edge
`s = 1` (`TauCeti.SmoothTwoForm.transitionLoop`) is the torus clutching number of the tangent
bundle on `T`, `+ c₁(T)` with this orientation of the torus, for every almost complex structure
tamed by `σ`. This is the change-of-frame term of
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex` for frames that come from
two cylinders in place of one.

The proof:

* pick an almost complex structure `J₀` compatible with `σ`, and a linear symplectomorphism `e`
  from `(ℂⁿ, Im ⟪·, ·⟫)` to `(W, ω₀)`. The frames `χ ∘ e` and `χ' ∘ e` are replaced by unitary
  frames `φ`, `φ'` for `J₀`, determined pointwise by the frames
  (`TauCeti.SmoothTwoForm.Compatible.exists_unitary_isSymplecticFrame_of_isSymplecticFrame`), so
  that they are again periodic and agree along `s = 0`;
* the changes of frame `χ⁻¹ φ e⁻¹` and `χ'⁻¹ φ' e⁻¹` are homotopies of loops of linear symplectic
  maps of `W` that agree at `s = 0`. So the change of frame of `χ` and `χ'` along `s = 1` has the
  Maslov index of the change of frame `φ (1, ·)⁻¹ φ' (1, ·)`
  (`TauCeti.SymplecticForm.maslovIndex_eq_of_mul_eq_mul`), a loop of unitary maps, whose Maslov
  index is minus the winding of its complex determinant
  (`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`);
* `φ` and `φ'`, extended to the plane, glue along `s = 0` to a complex frame over the square of
  `T` (Tau Ceti's `TauCeti.exists_frame_rectangleTrans`), which differs across the vertical edges
  by the same loop of complex maps. So `TauCeti.torusClutchingNumber_mul_two_pi_eq_of_frame` gives
  the clutching number as the same minus winding, and
  `TauCeti.SmoothTwoForm.Tames.torusClutchingNumber_eq` passes from `J₀` to any tame structure.

This follows the proof of Tau Ceti's cylinder-change law
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber` and of its
private lemmas `torusClutchingNumber_mul_two_pi_eq_of_complex_frames` and
`frameConleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`
(`TauCeti/Geometry/Symplectic/Manifold/ConleyZehnder/Torus.lean`), where the cylinders are smooth,
the frames are unitary frames chosen there and agree along `s = 1`, and the frames are glued with
`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans`. Here the frames agree along
`s = 0`, so the gluing follows the proof of that lemma with the frames compared along `s = 1`.
The step that the unitarization only depends on the point and the frame there repeats the one in
the proof of
`TauCeti.SmoothTwoForm.Compatible.exists_unitary_isSymplecticFrame_of_isSymplecticFrame`, for two
maps in place of one.

## Main results

* `TauCeti.SymplecticForm.maslovIndex_eq_of_mul_eq_mul`: two loops related through homotopies of
  loops that agree at one end have the same Maslov index.
* `TauCeti.rectangleTrans_eq_rectangleTrans_of_eqOn_square`,
  `TauCeti.rectangleTrans_apply_one_eq_apply_zero`: on the unit square, `rectangleTrans` only sees
  the unit square, and closes up when its two maps do.
* `TauCeti.SmoothTwoForm.IsSymplecticFrame.maslovIndex_transitionLoop_eq_torusClutchingNumber`:
  the change of frame at the free end has Maslov index the torus clutching number.

The references are those of Tau Ceti's `Torus.lean`; this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the change of the
  Conley–Zehnder index with the trivialization).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V}

/-- **Comparing two loops through homotopies of loops.** Let `a` and `a'` be homotopies through
loops of linear symplectic maps (`a (s, 0) = a (s, 1)`), equal at `s = 0`. If two loops `g` and
`κ` satisfy `g t ∘ a' (1, t) = a (1, t) ∘ κ t`, they have the same Maslov index. -/
theorem maslovIndex_eq_of_mul_eq_mul (a a' : C(unitInterval × unitInterval, V →L[ℝ] V))
    (ha : ∀ p u v, ω₀ (a p u) (a p v) = ω₀ u v) (ha' : ∀ p u v, ω₀ (a' p u) (a' p v) = ω₀ u v)
    (hper : ∀ s, a (s, 0) = a (s, 1)) (hper' : ∀ s, a' (s, 0) = a' (s, 1))
    (h₀ : ∀ t, a (0, t) = a' (0, t)) {A B : V →L[ℝ] V} (g : Path A A) (κ : Path B B)
    (hg : ∀ t u v, ω₀ (g t u) (g t v) = ω₀ u v) (hκ : ∀ t u v, ω₀ (κ t u) (κ t v) = ω₀ u v)
    (hmul : ∀ t, g t * a' (1, t) = a (1, t) * κ t) :
    ω₀.maslovIndex g hg = ω₀.maslovIndex κ hκ := by
  -- The loops `t ↦ a (s, t)` and `t ↦ a' (s, t)`.
  let α (s : unitInterval) : Path (a (s, 0)) (a (s, 0)) :=
    ⟨⟨fun t ↦ a (s, t), by fun_prop⟩, rfl, (hper s).symm⟩
  let α' (s : unitInterval) : Path (a' (s, 0)) (a' (s, 0)) :=
    ⟨⟨fun t ↦ a' (s, t), by fun_prop⟩, rfl, (hper' s).symm⟩
  have hα (s : unitInterval) : ∀ t u v, ω₀ (α s t u) (α s t v) = ω₀ u v := fun t ↦ ha (s, t)
  have hα' (s : unitInterval) : ∀ t u v, ω₀ (α' s t u) (α' s t v) = ω₀ u v := fun t ↦ ha' (s, t)
  have e₁ := ω₀.maslovIndex_mul g (α' 1) hg (hα' 1)
  have e₂ := ω₀.maslovIndex_mul (α 1) κ (hα 1) hκ
  have e₃ : ω₀.maslovIndex (g.mul (α' 1)) (ω₀.apply_path_mul_apply hg (hα' 1)) =
      ω₀.maslovIndex ((α 1).mul κ) (ω₀.apply_path_mul_apply (hα 1) hκ) :=
    ω₀.maslovIndex_congr _ _ _ hmul
  have h₁ : ω₀.maslovIndex (α 0) (hα 0) = ω₀.maslovIndex (α 1) (hα 1) :=
    ω₀.maslovIndex_eq_of_homotopy (α 0) (α 1) a ha (fun _ ↦ rfl) (fun _ ↦ rfl) hper
  have h₁' : ω₀.maslovIndex (α' 0) (hα' 0) = ω₀.maslovIndex (α' 1) (hα' 1) :=
    ω₀.maslovIndex_eq_of_homotopy (α' 0) (α' 1) a' ha' (fun _ ↦ rfl) (fun _ ↦ rfl) hper'
  have h₂ : ω₀.maslovIndex (α 0) (hα 0) = ω₀.maslovIndex (α' 0) (hα' 0) :=
    ω₀.maslovIndex_congr _ _ _ h₀
  omega

end SymplecticForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [TopologicalSpace H] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M] in
/-- On the unit square, the concatenation `rectangleTrans u₁ u₂` of two maps that agree along
their common edge only depends on their values on the unit square. -/
theorem rectangleTrans_eq_rectangleTrans_of_eqOn_square {u₁ u₂ v₁ v₂ : ℝ × ℝ → M}
    (hu : ∀ t, u₁ (1, t) = u₂ (0, t)) (hv : ∀ t, v₁ (1, t) = v₂ (0, t))
    (h₁ : ∀ z : unitInterval × unitInterval, u₁ (z.1, z.2) = v₁ (z.1, z.2))
    (h₂ : ∀ z : unitInterval × unitInterval, u₂ (z.1, z.2) = v₂ (z.1, z.2))
    (z : unitInterval × unitInterval) :
    rectangleTrans u₁ u₂ (z.1, z.2) = rectangleTrans v₁ v₂ (z.1, z.2) := by
  by_cases hz : (z.1 : ℝ) ≤ 1 / 2
  · rw [rectangleTrans_eq_left hu (by simp only; linarith),
      rectangleTrans_eq_left hv (by simp only; linarith)]
    exact h₁ (⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * z.1)⟩, z.2)
  · rw [rectangleTrans_eq_right hu (by simp only; linarith),
      rectangleTrans_eq_right hv (by simp only; linarith)]
    exact h₂ (⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * z.1 - 2)⟩,
      z.2)

omit [TopologicalSpace H] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M] in
/-- The concatenation `rectangleTrans u₁ u₂` of two maps that agree along their common edge and
close up in `t` on the unit square closes up in `t` on the unit square. -/
theorem rectangleTrans_apply_one_eq_apply_zero {u₁ u₂ : ℝ × ℝ → M}
    (h : ∀ t, u₁ (1, t) = u₂ (0, t)) (h₁ : ∀ s : unitInterval, u₁ (s, 1) = u₁ (s, 0))
    (h₂ : ∀ s : unitInterval, u₂ (s, 1) = u₂ (s, 0)) (s : unitInterval) :
    rectangleTrans u₁ u₂ (s, 1) = rectangleTrans u₁ u₂ (s, 0) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [rectangleTrans_eq_left h (by simp only; linarith),
      rectangleTrans_eq_left h (by simp only; linarith)]
    exact h₁ ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * s)⟩
  · rw [rectangleTrans_eq_right h (by simp only; linarith),
      rectangleTrans_eq_right h (by simp only; linarith)]
    exact h₂ ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one (3 * s - 2)⟩

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- The clutching number of the torus glued from two maps of the square, from complex frames along
them that are periodic and agree along the seam `s = 0`: it is minus the winding of the change of
frame along the edge `s = 1`. -/
private theorem torusClutchingNumber_mul_two_pi_eq_of_square_frames [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {u u' : ℝ × ℝ → M} {T : C(Fin 2 → unitInterval, M)}
    (hT : ∀ y, T y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    (hu : ∀ s : unitInterval, u (s, 1) = u (s, 0)) (hu' : ∀ s : unitInterval, u' (s, 1) = u' (s, 0))
    (hseam : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hend : ∀ t : unitInterval, u (1, t) = u' (1, t))
    {φ : ∀ z : unitInterval × unitInterval, G ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {φ' : ∀ z : unitInterval × unitInterval, G ≃L[ℝ] TangentSpace I (u' (z.1, z.2))}
    (hφ : Continuous fun q : (unitInterval × unitInterval) × G ↦
      (⟨u (q.1.1, q.1.2), φ q.1 q.2⟩ : TangentBundle I M))
    (hφ' : Continuous fun q : (unitInterval × unitInterval) × G ↦
      (⟨u' (q.1.1, q.1.2), φ' q.1 q.2⟩ : TangentBundle I M))
    (hφJ : ∀ z v, φ z (Complex.I • v) = J (u (z.1, z.2)) (φ z v))
    (hφJ' : ∀ z v, φ' z (Complex.I • v) = J (u' (z.1, z.2)) (φ' z v))
    (hper : ∀ s v, φ (s, 1) v = φ (s, 0) v) (hper' : ∀ s v, φ' (s, 1) v = φ' (s, 0) v)
    (hseamφ : ∀ t v, φ (0, t) v = φ' (0, t) v)
    {k : unitInterval → G ≃L[ℂ] G} (hk : ∀ t v, φ' (1, t) v = φ (1, t) (k t v))
    {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber T : ℝ) *
      (2 * Real.pi) = θ 0 - θ 1 := by
  set J₀ := J.toContMDiff 0
  set P := projIcc (0 : ℝ) 1 zero_le_one
  have hP (t : unitInterval) : P t = t := projIcc_val zero_le_one t
  have hP₀ : P 0 = 0 := Subtype.ext (by simp [P])
  have hP₁ : P 1 = 1 := Subtype.ext (by simp [P])
  -- The frames extended to the plane, constant along the normals of the square.
  let p : ℝ × ℝ → unitInterval × unitInterval := fun z ↦ (P z.1, P z.2)
  have hp : Continuous p := by fun_prop
  have hJ₀ {b : M} (w : TangentSpace I b) : J b w = J₀ b w := (J.toContMDiff_apply 0 b w).symm
  let Φ (z : ℝ × ℝ) : G ≃L[ℂ] J₀.toContinuousComplexStructure.Fiber (u ((p z).1, (p z).2)) :=
    J₀.complexFrame (φ (p z)) fun v ↦ (hφJ (p z) v).trans (hJ₀ _)
  let Φ' (z : ℝ × ℝ) : G ≃L[ℂ] J₀.toContinuousComplexStructure.Fiber (u' ((p z).1, (p z).2)) :=
    J₀.complexFrame (φ' (p z)) fun v ↦ (hφJ' (p z) v).trans (hJ₀ _)
  have hΦ : Continuous fun q : (ℝ × ℝ) × G ↦
      TotalSpace.mk' G (u ((p q.1).1, (p q.1).2)) (Φ q.1 q.2) :=
    J₀.continuous_complexFrame (f := fun z ↦ u ((p z).1, (p z).2)) (χ := fun z ↦ φ (p z))
      (hφ.comp ((hp.comp continuous_fst).prodMk continuous_snd))
      fun z v ↦ (hφJ (p z) v).trans (hJ₀ _)
  have hΦ' : Continuous fun q : (ℝ × ℝ) × G ↦
      TotalSpace.mk' G (u' ((p q.1).1, (p q.1).2)) (Φ' q.1 q.2) :=
    J₀.continuous_complexFrame (f := fun z ↦ u' ((p z).1, (p z).2)) (χ := fun z ↦ φ' (p z))
      (hφ'.comp ((hp.comp continuous_fst).prodMk continuous_snd))
      fun z v ↦ (hφJ' (p z) v).trans (hJ₀ _)
  -- Points of the tangent bundle read in `φ` or `φ'` only depend on the point of the square.
  have hmk {z z' : unitInterval × unitInterval} (h : z = z') (v : G) :
      (⟨u (z.1, z.2), φ z v⟩ : TangentBundle I M) = ⟨u (z'.1, z'.2), φ z' v⟩ := by
    subst h
    rfl
  have hmk' {z z' : unitInterval × unitInterval} (h : z = z') (v : G) :
      (⟨u' (z.1, z.2), φ' z v⟩ : TangentBundle I M) = ⟨u' (z'.1, z'.2), φ' z' v⟩ := by
    subst h
    rfl
  have hseamℝ (t : ℝ) : u ((p (0, t)).1, (p (0, t)).2) = u' ((p (0, t)).1, (p (0, t)).2) := by
    simpa [p, hP₀] using hseam (P t)
  have hs₁ : ∀ t, (u ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = u' (0, t) := fun t ↦ by
    simpa using hseam t
  have hTℝ (y : Fin 2 → unitInterval) : T y =
      rectangleTrans ((fun z ↦ u ((p z).1, (p z).2)) ∘ Prod.map (fun s ↦ 1 - s) id)
        (fun z ↦ u' ((p z).1, (p z).2)) ((y 0 : ℝ), (y 1 : ℝ)) :=
    (hT y).trans (rectangleTrans_eq_rectangleTrans_of_eqOn_square (z := (y 0, y 1)) hs₁
      (fun t ↦ by simpa using hseamℝ t)
      (fun z ↦ by simp [p, hP, ← unitInterval.coe_symm_eq]) (fun z ↦ by simp [p, hP]))
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_frame_rectangleTrans (F := G)
    (E := J₀.toContinuousComplexStructure.Fiber) hseamℝ hTℝ hΦ hΦ'
    (k := fun _ ↦ ContinuousLinearEquiv.refl ℂ G) continuous_const fun t v ↦
      J₀.mk_complexFrame_eq_mk_complexFrame _ _ (by
        refine ((hmk (z := p (0, t)) (z' := (0, P t)) (Prod.ext hP₀ rfl) v).trans ?_).trans
          (hmk' (z := (0, P t)) (z' := p (0, t)) (Prod.ext hP₀ rfl : p (0, t) = (0, P t)).symm v)
        exact TotalSpace.ext (hseam _) (heq_of_eq (hseamφ _ v)))
  have hβ₁ : P (Real.smoothTransition (3 * 1 - 2)) = 1 := by
    rw [Real.smoothTransition.one_of_one_le (by norm_num), hP₁]
  have hβ₀ : P (1 - Real.smoothTransition (3 * 0)) = 1 := by
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero, hP₁]
  refine torusClutchingNumber_mul_two_pi_eq_of_frame hΨc (k := k) (fun t v ↦ ?_) (fun s v ↦ ?_)
    hθ hθk
  · rw [hΨ, hΨ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Icc.coe_one, Icc.coe_zero]
    simp only [show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    refine J₀.mk_complexFrame_eq_mk_complexFrame (G := G) _ _ ?_
    refine ((hmk' (z := p _) (z' := (1, t)) (Prod.ext hβ₁ (hP t)) v).trans ?_).trans
      (hmk (z := (1, t)) (z' := p _) (Prod.ext hβ₀ (hP t)).symm _)
    exact TotalSpace.ext (hend t).symm (heq_of_eq (hk t v))
  · rw [hΨ, hΨ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Icc.coe_one, Icc.coe_zero]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [hs, ↓reduceIte]
      refine J₀.mk_complexFrame_eq_mk_complexFrame (G := G) _ _ ?_
      refine ((hmk (z := p _) (z' := (P _, 1)) (Prod.ext rfl hP₁) v).trans ?_).trans
        (hmk (z := (P _, 0)) (z' := p _) (Prod.ext rfl hP₀.symm) _)
      exact TotalSpace.ext (hu _) (heq_of_eq (hper _ v))
    · simp only [hs, ↓reduceIte]
      refine J₀.mk_complexFrame_eq_mk_complexFrame (G := G) _ _ ?_
      refine ((hmk' (z := p _) (z' := (P _, 1)) (Prod.ext rfl hP₁) _).trans ?_).trans
        (hmk' (z := (P _, 0)) (z' := p _) (Prod.ext rfl hP₀.symm) _)
      exact TotalSpace.ext (hu' _) (heq_of_eq (hper' _ _))


namespace SmoothTwoForm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-- **The change of two symplectic frames at the free end of two cylinders is a torus clutching
number.** Let `u` and `u'` be maps of the plane that close up in `t` on the unit square, agree
along the line `s = 0` and along the edge `s = 1`, so that the square
`T = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` glued from them is a map of the torus.
Let `χ` and `χ'` be symplectic frames with model `(W, ω₀)` along `u` and `u'` on the unit square,
periodic in `t` and equal along the edge `s = 0`. Then the Maslov index of the change of frame
`t ↦ χ (1, t)⁻¹ ∘ χ' (1, t)` along the edge `s = 1` is the clutching number of the tangent bundle
on `T`, for any almost complex structure `J` tamed by `σ` and any complex model `G`. The frames
along the edge are `χ (1, ·)` and `χ' (1, ·)`, both read along `t ↦ u (1, t)`. -/
theorem IsSymplecticFrame.maslovIndex_transitionLoop_eq_torusClutchingNumber
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] (h : σ.IsNondegenerate)
    (hJ : σ.Tames J) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {u u' : ℝ × ℝ → M} {T : C(Fin 2 → unitInterval, M)}
    (hT : ∀ y, T y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    (hu : ∀ s : unitInterval, u (s, 1) = u (s, 0)) (hu' : ∀ s : unitInterval, u' (s, 1) = u' (s, 0))
    (hseam : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hend : ∀ t : unitInterval, u (1, t) = u' (1, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u' (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ)
    (hχ' : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u' (z.1, z.2)) χ')
    (hper : ∀ s v, χ (s, 1) v = χ (s, 0) v) (hper' : ∀ s v, χ' (s, 1) v = χ' (s, 0) v)
    (hseamχ : ∀ t v, χ (0, t) v = χ' (0, t) v) :
    ω₀.maslovIndex
        (transitionLoop (γ := fun t : unitInterval ↦ u (1, t)) (χ := fun t ↦ χ (1, t))
          (χ' := fun t ↦ χ' (1, t))
          ((hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ rfl).continuous
          ((hχ'.comp (Continuous.prodMk_right 1)).congr hend).continuous
          (trans_symm_zero_eq_trans_symm_one (χ := fun t ↦ χ (1, t)) (χ' := fun t ↦ χ' (1, t))
            (fun v ↦ (hper 1 v).symm) fun v ↦ (hper' 1 v).symm))
        (apply_transitionLoop_apply ((hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ rfl)
          ((hχ'.comp (Continuous.prodMk_right 1)).congr hend) _) =
      torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber T := by
  have hγ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ u (1, t)) fun t ↦ χ (1, t) :=
    (hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ rfl
  have hγ' : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ u (1, t)) fun t ↦ χ' (1, t) :=
    (hχ'.comp (Continuous.prodMk_right 1)).congr hend
  have hl : (χ' (1, 0)).trans (χ (1, 0)).symm = (χ' (1, 1)).trans (χ (1, 1)).symm :=
    trans_symm_zero_eq_trans_symm_one (I := I) (γ := fun t : unitInterval ↦ u (1, t))
      (χ := fun t ↦ χ (1, t)) (χ' := fun t ↦ χ' (1, t)) (fun v ↦ (hper 1 v).symm)
      fun v ↦ (hper' 1 v).symm
  let G₀ := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))
  have : Fact (finrank ℝ E = 2 * finrank ℂ G₀) := ⟨h.two_mul_finrank_euclideanSpace (u (0, 0))⟩
  obtain ⟨J₀, hJ₀⟩ := h.exists_compatible
  have hdim : finrank ℝ G₀ = finrank ℝ W := by
    rw [finrank_real_of_complex, ← (this.out : finrank ℝ E = _)]
    exact (χ (0, 0)).toLinearEquiv.finrank_eq.symm
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism (imInnerSymplecticForm G₀) ω₀ hdim
  set eC := e.toContinuousLinearEquiv
  have heC : SymplecticForm.IsSymplectomorphism (imInnerSymplecticForm G₀) ω₀ eC.toLinearEquiv := he
  have he' : ∀ v w, ω₀ (eC v) (eC w) = imInnerSymplecticForm G₀ v w := he.apply
  have he'' : ∀ v w, imInnerSymplecticForm G₀ (eC.symm v) (eC.symm w) = ω₀ v w := fun v w ↦ by
    simpa using (he' (eC.symm v) (eC.symm w)).symm
  -- Unitary frames for `J₀`, determined pointwise by `χ` and `χ'`.
  obtain ⟨φ, hφs, hφJ, -, hφf, hφpt⟩ :=
    hJ₀.exists_unitary_isSymplecticFrame_of_isSymplecticFrame (hχ.trans eC he')
  obtain ⟨φ', hφs', hφJ', -, hφf', hφpt'⟩ :=
    hJ₀.exists_unitary_isSymplecticFrame_of_isSymplecticFrame (hχ'.trans eC he')
  have hφper (s : unitInterval) (v : G₀) : φ (s, 1) v = φ (s, 0) v :=
    hφpt (s, 1) (s, 0) (hu s) (fun v ↦ hper s (eC v)) v
  have hφper' (s : unitInterval) (v : G₀) : φ' (s, 1) v = φ' (s, 0) v :=
    hφpt' (s, 1) (s, 0) (hu' s) (fun v ↦ hper' s (eC v)) v
  -- The unitarization of the `J₀`-linear part only depends on the point and on the frame there.
  have hcongr {a b : M} (hab : a = b) (L : G₀ ≃L[ℝ] TangentSpace I a)
      (L' : G₀ ≃L[ℝ] TangentSpace I b) (hL : ∀ v, L v = L' v) (v : G₀) :
      (hJ₀.isNondegenerate.symplecticFormAt a).unitarization (J₀.almostComplexStructureAt a)
          (complexLinearPart (Complex.smulIEquiv G₀).toLinearEquiv.toLinearMap
            (J₀.almostComplexStructureAt a).toLinearMap L.toLinearMap) v =
        (hJ₀.isNondegenerate.symplecticFormAt b).unitarization (J₀.almostComplexStructureAt b)
          (complexLinearPart (Complex.smulIEquiv G₀).toLinearEquiv.toLinearMap
            (J₀.almostComplexStructureAt b).toLinearMap L'.toLinearMap) v := by
    subst hab
    obtain rfl : L = L' := ContinuousLinearEquiv.ext (funext hL)
    rfl
  have hφseam (t : unitInterval) (v : G₀) : φ (0, t) v = φ' (0, t) v :=
    (hφf (0, t) v).trans ((hcongr (a := u ((0 : unitInterval), t)) (b := u' ((0 : unitInterval), t))
      (hseam t) (eC.trans (χ (0, t))) (eC.trans (χ' (0, t))) (fun v ↦ hseamχ t (eC v)) v).trans
      (hφf' (0, t) v).symm)
  -- Along the edge `s = 1` the unitary frames differ by complex-linear maps `k t`.
  have hγφ : IsSymplecticFrame σ (imInnerSymplecticForm G₀) (fun t : unitInterval ↦ u (1, t))
      fun t ↦ φ (1, t) :=
    (hφs.comp (Continuous.prodMk_right 1)).congr fun _ ↦ rfl
  have hγφ' : IsSymplecticFrame σ (imInnerSymplecticForm G₀) (fun t : unitInterval ↦ u (1, t))
      fun t ↦ φ' (1, t) :=
    (hφs'.comp (Continuous.prodMk_right 1)).congr hend
  obtain ⟨k, hkc, hk⟩ := J₀.exists_continuous_complex_frame_change
    (f := fun t : unitInterval ↦ u (1, t)) hγφ'.continuous
    hγφ.continuous (fun t v ↦ (hφJ' (1, t) v).trans (J₀.apply_congr (hend t).symm _))
    (fun t v ↦ hφJ (1, t) v)
  obtain ⟨θ, hθ⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k t).normalizedDet, hkc.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hθk (t : unitInterval) : Circle.exp (θ t) = (k t).normalizedDet := hθ t
  -- The clutching number is minus the winding of `det k`.
  have hc := torusClutchingNumber_mul_two_pi_eq_of_square_frames (J := J₀) hT hu hu' hseam hend
    hφs.continuous hφs'.continuous hφJ hφJ' hφper hφper' hφseam hk θ.continuous hθk
  have hR (t : unitInterval) : T ![1, t] = T ![0, t] := by
    rw [hT, hT]
    simpa using (hend t).symm
  have hTT (s : unitInterval) : T ![s, 1] = T ![s, 0] := by
    rw [hT, hT]
    simpa using rectangleTrans_apply_one_eq_apply_zero (u₁ := u ∘ Prod.map (fun s ↦ 1 - s) id)
      (fun t ↦ by simpa using hseam t) (fun s ↦ hu (unitInterval.symm s)) hu' s
  rw [Tames.torusClutchingNumber_eq G G₀ hJ hJ₀.tames 0 0 T hR hTT] at hc
  -- So is the Maslov index of the change of the unitary frames along the edge `s = 1`.
  have hlφ := trans_symm_zero_eq_trans_symm_one (I := I) (γ := fun t : unitInterval ↦ u (1, t))
    (χ := fun t ↦ φ (1, t)) (χ' := fun t ↦ φ' (1, t)) (fun v ↦ (hφper 1 v).symm)
    (fun v ↦ (hφper' 1 v).symm)
  let κ₀ := transitionLoop (γ := fun t : unitInterval ↦ u (1, t)) (χ := fun t ↦ φ (1, t))
    (χ' := fun t ↦ φ' (1, t)) hγφ.continuous hγφ'.continuous hlφ
  have hκ₀ := apply_transitionLoop_apply hγφ hγφ' hlφ
  have hm := SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq κ₀ hκ₀ (k := k)
    (fun t v ↦ (transitionLoop_apply _ _ hlφ t v).trans
      (by rw [hk, ContinuousLinearEquiv.symm_apply_apply]))
    θ.continuous hθk
  rw [← (imInnerSymplecticForm G₀).maslovIndex_map_conj eC heC κ₀ hκ₀] at hm
  -- The two changes of frame have the same Maslov index.
  have hgt (t : unitInterval) (v : W) : transitionLoop (γ := fun t : unitInterval ↦ u (1, t))
      (χ := fun t ↦ χ (1, t)) (χ' := fun t ↦ χ' (1, t)) hγ.continuous hγ'.continuous hl t v =
      (χ (1, t)).symm (χ' (1, t) v) := transitionLoop_apply _ _ _ t v
  have hκt (t : unitInterval) (v : G₀) : κ₀ t v = (φ (1, t)).symm (φ' (1, t) v) :=
    transitionLoop_apply _ _ hlφ t v
  have hφW := hφs.trans eC.symm he''
  have hφW' := hφs'.trans eC.symm he''
  let a : C(unitInterval × unitInterval, W →L[ℝ] W) :=
    ⟨fun p ↦ (((eC.symm.trans (φ p)).trans (χ p).symm : W ≃L[ℝ] W) : W →L[ℝ] W),
      continuous_trans_symm_of_continuous_frame hφW.continuous hχ.continuous⟩
  let a' : C(unitInterval × unitInterval, W →L[ℝ] W) :=
    ⟨fun p ↦ (((eC.symm.trans (φ' p)).trans (χ' p).symm : W ≃L[ℝ] W) : W →L[ℝ] W),
      continuous_trans_symm_of_continuous_frame hφW'.continuous hχ'.continuous⟩
  have hμ := SymplecticForm.maslovIndex_eq_of_mul_eq_mul a a' (hφW.apply_trans_symm_apply hχ)
    (hφW'.apply_trans_symm_apply hχ') (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) _ _
    (apply_transitionLoop_apply hγ hγ' hl) (SymplecticForm.apply_path_map_conj_apply _ eC heC hκ₀)
    (fun t ↦ ?_)
  · rw [hμ]
    refine Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
    rw [hm, hc]
  · ext w
    change (χ (s, 0)).symm (φ (s, 0) (eC.symm w)) = (χ (s, 1)).symm (φ (s, 1) (eC.symm w))
    rw [ContinuousLinearEquiv.symm_apply_eq, ← hper s, ContinuousLinearEquiv.apply_symm_apply,
      hφper]
  · ext w
    change (χ' (s, 0)).symm (φ' (s, 0) (eC.symm w)) = (χ' (s, 1)).symm (φ' (s, 1) (eC.symm w))
    rw [ContinuousLinearEquiv.symm_apply_eq, ← hper' s, ContinuousLinearEquiv.apply_symm_apply,
      hφper']
  · ext w
    change (χ (0, t)).symm (φ (0, t) (eC.symm w)) = (χ' (0, t)).symm (φ' (0, t) (eC.symm w))
    rw [ContinuousLinearEquiv.symm_apply_eq, hseamχ, ContinuousLinearEquiv.apply_symm_apply,
      hφseam]
  · ext w
    simp only [a, a', κ₀, ContinuousMap.coe_mk, Path.map_coe, Function.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hgt, hκt,
      ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (χ (1, t)).symm ((φ (1, t)).apply_symm_apply _).symm

end SmoothTwoForm

end TauCeti
