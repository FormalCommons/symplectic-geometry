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

Work in progress.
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
/-- On the unit square, the square glued from `u` and `u'` only sees their values on the unit
square. -/
private theorem rectangleTrans_congr_square {u u' v v' : ℝ × ℝ → M}
    (hs : ∀ t, u (0, t) = u' (0, t)) (hs' : ∀ t, v (0, t) = v' (0, t))
    (hu : ∀ z : unitInterval × unitInterval, u (z.1, z.2) = v (z.1, z.2))
    (hu' : ∀ z : unitInterval × unitInterval, u' (z.1, z.2) = v' (z.1, z.2))
    (y : Fin 2 → unitInterval) :
    rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)) =
      rectangleTrans (v ∘ Prod.map (fun s ↦ 1 - s) id) v' ((y 0 : ℝ), (y 1 : ℝ)) := by
  have hβ₀ (r : ℝ) := Real.smoothTransition.nonneg r
  have hβ₁ (r : ℝ) := Real.smoothTransition.le_one r
  have h₁ : ∀ t, (u ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = u' (0, t) := fun t ↦ by
    simpa using hs t
  have h₂ : ∀ t, (v ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = v' (0, t) := fun t ↦ by
    simpa using hs' t
  by_cases hy : (y 0 : ℝ) ≤ 1 / 2
  · rw [rectangleTrans_eq_left h₁ (by simp only; linarith),
      rectangleTrans_eq_left h₂ (by simp only; linarith)]
    exact hu (⟨1 - Real.smoothTransition (3 * y 0), by linarith [hβ₁ (3 * (y 0 : ℝ))],
      by linarith [hβ₀ (3 * (y 0 : ℝ))]⟩, y 1)
  · rw [rectangleTrans_eq_right h₁ (by simp only; linarith),
      rectangleTrans_eq_right h₂ (by simp only; linarith)]
    exact hu' (⟨Real.smoothTransition (3 * y 0 - 2), hβ₀ _, hβ₁ _⟩, y 1)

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
  have hTℝ (y : Fin 2 → unitInterval) : T y =
      rectangleTrans ((fun z ↦ u ((p z).1, (p z).2)) ∘ Prod.map (fun s ↦ 1 - s) id)
        (fun z ↦ u' ((p z).1, (p z).2)) ((y 0 : ℝ), (y 1 : ℝ)) :=
    (hT y).trans (rectangleTrans_congr_square hseam hseamℝ (fun z ↦ by simp [p, hP])
      (fun z ↦ by simp [p, hP]) y)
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

end TauCeti
