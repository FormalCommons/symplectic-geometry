/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Disc
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Reparam
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans

/-!
# Changing a cylinder with asymptotic ends on discs

Read `ℝ × ℝ` as `ℂ`, the first coordinate `s` as the real part and the loop coordinate `t` as the
imaginary part. Let `w w' : ℝ × ℝ → X` be two cylinders, `1`-periodic in `t`, that tend to the
same loops `x` and `y` as `s → ∓∞`, so that both have a class
`SymplecticGeometry.CylinderClass.ofAsymptotic` from `x` to `y`. Take finitely many pairwise
disjoint closed discs `closedBall (z i) (r i)` in one open period strip `c < im < c + 1`, and
suppose that `w` and `w'` agree at the points of the closed strip `c ≤ im ≤ c + 1` outside these
discs; by periodicity they then agree outside the translates of the discs by `k i`, `k : ℤ`. Their
classes differ by the sum of the spherical classes of the doubled discs,
as in `SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Disc.lean` for cylinders on
`I × AddCircle 1`.

**Proof.** Pick `R` with all discs in `-R < re < R`. Cutting at the heights `-R` and `R`
(`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_trans`) writes each class as the class of the
part below `-R`, then that of the part between `-R` and `R`, then that of the part above `R`. The
outer parts of `w` and `w'` are the same cylinder, so the difference of the two classes is the
difference of the middle parts (`SymplecticGeometry.CylinderClass.coe_trans_vsub_trans` and
`SymplecticGeometry.CylinderClass.trans_vsub_trans`), which are the homotopies
`SymplecticGeometry.cylinderSegmentHomotopy`
(`SymplecticGeometry.CylinderClass.ofAsymptotic_clamp_eq_mk`).
Rotating the loop parameter by `c` keeps the class of the two middle parts
(`ContinuousMap.Homotopy.cylinderHomologyClass_compContinuousMap_addRight`); afterwards their
squares are `(s, t) ↦ w (-R + 2R s, c + t)`, that is `w` read through the rectangle
`(s, t) ↦ (-R + c i) + 2R s + t i` of `ℂ`, which keeps the discs round. The identity is then
`SymplecticGeometry.cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc_complexRectangle`.

The sign is that of
`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc`:
the sphere of each disc carries `w'` on the disc and `w` on its reflection.

## Main results

All in the namespace `SymplecticGeometry.CylinderClass`.

* `coe_ofAsymptotic_vsub_ofAsymptotic_eq_sum_sphericalClass_doubledDisc`:
  changing a cylinder with asymptotic ends on finitely many disjoint discs of one period strip
  shifts its class by the sum of the spherical classes of the doubled discs.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open Metric Set Filter Topology TauCeti
open scoped unitInterval

namespace SymplecticGeometry

namespace CylinderClass

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w : ℝ × ℝ → X}
  {hw : Continuous w} {hloop : ∀ s, w (s, 0) = w (s, 1)}
  {h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
  {h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))}

/-- The difference of two classes cut in three, whose first and last parts agree up to
transport, is the class of the middle parts. -/
private theorem coe_trans_trans_vsub_trans_trans {ℓa ℓa' ℓb ℓb' m m' : C(AddCircle (1 : ℝ), X)}
    (A : CylinderClass x ℓa) (A' : CylinderClass x ℓa') (M : CylinderClass ℓa ℓb)
    (M' : CylinderClass ℓa' ℓb') (B : CylinderClass ℓb y) (B' : CylinderClass ℓb' y)
    (u : ContinuousMap.Homotopy ℓa m) (u' : ContinuousMap.Homotopy ℓa' m')
    (ea : ℓa = ℓa') (eb : ℓb = ℓb') (hm : m = ℓb) (hm' : m' = ℓb')
    (hA : A' = A.cast rfl ea) (hB : B' = B.cast eb rfl) (hM : M = (mk u).cast rfl hm)
    (hM' : M' = (mk u').cast rfl hm') :
    (↑(A.trans (M.trans B) -ᵥ A'.trans (M'.trans B') : torusClasses (ZerothHomotopy.mk x)) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      u.cylinderHomologyClass (u'.cast ea.symm (hm'.trans (eb.symm.trans hm.symm))) := by
  subst hA hB hM hM' ea eb hm
  obtain rfl := hm'
  simp only [cast_rfl]
  rw [coe_trans_vsub_trans, trans_vsub_trans, coe_mk_vsub_mk]
  exact congrArg _ (ContinuousMap.Homotopy.ext fun q ↦
    (ContinuousMap.Homotopy.cast_apply _ _ _ q).symm)

/-- At the time `v 0` and the point `v 1 + c` of the circle, the part of a cylinder of period one
between the heights `a` and `b` is the cylinder at the point `a + (b - a) v 0 + (c + v 1) i` of
the rectangle `complexRectangle (a + c i) (b - a)`. -/
private theorem cylinderSegmentHomotopy_apply_addRight (hper : ∀ s t, w (s, t + 1) = w (s, t))
    (a b c : ℝ) (v : I^(Fin 2)) :
    cylinderSegmentHomotopy hw hloop a b
      (v 0, ContinuousMap.addRight ((c : ℝ) : AddCircle (1 : ℝ))
        (AddCircle.ofUnitInterval 1 (v 1))) =
      w ((complexRectangle ⟨a, c⟩ (b - a) v).re, (complexRectangle ⟨a, c⟩ (b - a) v).im) := by
  have ht : ContinuousMap.addRight ((c : ℝ) : AddCircle (1 : ℝ))
      (AddCircle.ofUnitInterval 1 (v 1)) = ((v 1 + c : ℝ) : AddCircle (1 : ℝ)) := by
    simp [AddCircle.ofUnitInterval_apply]
  rw [ht, cylinderSegmentHomotopy_apply_coe_of_periodic hw hloop hper, complexRectangle_apply]
  refine congrArg w (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The middle step of the proof of
`coe_ofAsymptotic_vsub_ofAsymptotic_eq_sum_sphericalClass_doubledDisc`: for discs in the open
rectangle `a < re < b`, `c < im < c + 1`, the parts of `w` and `w'` between the heights `a` and
`b` differ by the sum of the spherical classes of the doubled discs. -/
private theorem cylinderHomologyClass_cylinderSegmentHomotopy_eq_sum_sphericalClass
    {w' : ℝ × ℝ → X} {hw' : Continuous w'} {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) (hper' : ∀ s t, w' (s, t + 1) = w' (s, t))
    {a b c : ℝ} (hab : a < b) {ι : Type*} [Fintype ι] {z : ι → ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hD : ∀ i, closedBall (z i) (r i) ⊆ Ioo a b ×ℂ Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ p : ℂ, p.im ∈ Icc c (c + 1) → (∀ i, p ∉ closedBall (z i) (r i)) →
      w (p.re, p.im) = w' (p.re, p.im))
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hwf : ∀ i, ∀ p ∈ closedBall (z i) (r i), w (p.re, p.im) = f i p)
    (hwf' : ∀ i, ∀ p ∈ closedBall (z i) (r i), w' (p.re, p.im) = f' i p)
    (e₀ : cylinderLoopAt hw' hloop' a = cylinderLoopAt hw hloop a)
    (e₁ : cylinderLoopAt hw' hloop' b = cylinderLoopAt hw hloop b) :
    (cylinderSegmentHomotopy hw hloop a b).cylinderHomologyClass
        ((cylinderSegmentHomotopy hw' hloop' a b).cast e₀ e₁) =
      ((∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) :
          sphericalClasses X 1) :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  -- Rotate the loop parameter by `c`; the squares are then `w` and `w'` read through the
  -- rectangle `(s, t) ↦ (a + c i) + (b - a) s + t i`.
  rw [← ContinuousMap.Homotopy.cylinderHomologyClass_compContinuousMap_addRight _ _
    ((c : ℝ) : AddCircle (1 : ℝ))]
  have hL : 0 < b - a := sub_pos.2 hab
  have hIm : ∀ v : I^(Fin 2), (complexRectangle ⟨a, c⟩ (b - a) v).im ∈ Icc c (c + 1) := fun v ↦ by
    rw [complexRectangle_apply]
    simpa using ⟨unitInterval.nonneg (v 1), unitInterval.le_one (v 1)⟩
  have hD' : ∀ i, closedBall (z i) (r i) ⊆
      Ioo (⟨a, c⟩ : ℂ).re ((⟨a, c⟩ : ℂ).re + (b - a)) ×ℂ
        Ioo (⟨a, c⟩ : ℂ).im ((⟨a, c⟩ : ℂ).im + 1) := by
    simpa only [add_sub_cancel] using hD
  rw [ContinuousMap.Homotopy.cylinderHomologyClass_eq_cubePairHomologyClass fun v hv ↦ by
    simp only [ContinuousMap.Homotopy.cylinderSquare_apply,
      ContinuousMap.Homotopy.compContinuousMap_apply, ContinuousMap.Homotopy.cast_apply,
      cylinderSegmentHomotopy_apply_addRight hper, cylinderSegmentHomotopy_apply_addRight hper']
    exact h _ (hIm v) fun i hp ↦ complexRectangle_ne_of_mem_boundary _ hL (hD' i hp) hv rfl]
  exact cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc_complexRectangle hL hr hD' hdisj
    (fun v hv ↦ by
      simpa only [ContinuousMap.Homotopy.cylinderSquare_apply,
        ContinuousMap.Homotopy.compContinuousMap_apply, ContinuousMap.Homotopy.cast_apply,
        cylinderSegmentHomotopy_apply_addRight hper,
        cylinderSegmentHomotopy_apply_addRight hper'] using h _ (hIm v) hv) hf hf' hff'
    (fun i v hv ↦ by
      simpa only [ContinuousMap.Homotopy.cylinderSquare_apply,
        ContinuousMap.Homotopy.compContinuousMap_apply,
        cylinderSegmentHomotopy_apply_addRight hper] using hwf i _ hv)
    (fun i v hv ↦ by
      simpa only [ContinuousMap.Homotopy.cylinderSquare_apply,
        ContinuousMap.Homotopy.compContinuousMap_apply, ContinuousMap.Homotopy.cast_apply,
        cylinderSegmentHomotopy_apply_addRight hper'] using hwf' i _ hv)

/-- **Changing a cylinder with asymptotic ends on finitely many disjoint discs shifts its class by
the sum of the classes of the doubled discs.** Read `ℝ × ℝ` as `ℂ` through `(s, t) ↦ s + t i`. Let
`w w' : ℝ × ℝ → X` be continuous cylinders, `1`-periodic in `t`, that tend to the loop of `x` as
`s → -∞` and to the loop of `y` as `s → +∞`. Let `closedBall (z i) (r i)`, with `0 < r i`, be a
finite family of pairwise disjoint closed discs in one open strip `c < im < c + 1`. Let `w` and
`w'` agree at each point of the closed strip `c ≤ im ≤ c + 1` that lies in none of these discs,
and let `w = f i` and `w' = f' i` over the disc `i`. Then the difference of
their classes `ofAsymptotic` is the sum over `i` of the spherical classes of the doubled discs
with `f' i` on the disc and `f i` on its image under the inversion in the circle. -/
theorem coe_ofAsymptotic_vsub_ofAsymptotic_eq_sum_sphericalClass_doubledDisc {w' : ℝ × ℝ → X}
    {hw' : Continuous w'} {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))}
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) (hper' : ∀ s t, w' (s, t + 1) = w' (s, t))
    {ι : Type*} [Fintype ι] {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i) {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ p : ℂ, p.im ∈ Icc c (c + 1) → (∀ i, p ∉ closedBall (z i) (r i)) →
      w (p.re, p.im) = w' (p.re, p.im))
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hwf : ∀ i, ∀ p ∈ closedBall (z i) (r i), w (p.re, p.im) = f i p)
    (hwf' : ∀ i, ∀ p ∈ closedBall (z i) (r i), w' (p.re, p.im) = f' i p) :
    ↑(ofAsymptotic hw hloop h₀ h₁ -ᵥ ofAsymptotic hw' hloop' h₀' h₁' :
        torusClasses (ZerothHomotopy.mk x)) =
      ((∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) :
          sphericalClasses X 1) :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  -- A height `R` with all discs in the strip `-R < re < R`.
  set R : ℝ := ∑ i, (‖z i‖ + r i) + 1
  have hsum : ∀ i, ‖z i‖ + r i ≤ ∑ j, (‖z j‖ + r j) := fun i ↦
    Finset.single_le_sum (f := fun j ↦ ‖z j‖ + r j)
      (fun j _ ↦ add_nonneg (norm_nonneg _) (hr j).le) (Finset.mem_univ i)
  have hR : ∀ i, ∀ p ∈ closedBall (z i) (r i), |p.re| < R := fun i p hp ↦ by
    linarith [Complex.abs_re_le_norm p, norm_le_of_mem_closedBall hp, hsum i]
  have hR0 : 0 < R := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      add_nonneg (norm_nonneg (z j)) (hr j).le
    linarith
  have hab : -R < R := by linarith
  -- Off the strip `-R < s < R`, the two cylinders agree.
  have hout : ∀ q : ℝ × ℝ, q.1 ≤ -R ∨ R ≤ q.1 → w q = w' q := by
    rintro ⟨s, t⟩ hq
    -- Move the point into the period strip `c ≤ im ≤ c + 1` of the discs.
    have e : w (s, t - toIcoDiv one_pos c t • 1) = w (s, t) :=
      Function.Periodic.sub_zsmul_eq (f := fun t ↦ w (s, t)) (hper s) _
    have e' : w' (s, t - toIcoDiv one_pos c t • 1) = w' (s, t) :=
      Function.Periodic.sub_zsmul_eq (f := fun t ↦ w' (s, t)) (hper' s) _
    rw [← e, ← e', self_sub_toIcoDiv_zsmul]
    simpa using h ⟨s, toIcoMod one_pos c t⟩ (Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _))
      fun i hp ↦ by
        have := abs_lt.1 (hR i _ hp)
        rcases hq with hq | hq <;> simp only at this hq <;> linarith
  -- Cut both cylinders at `-R` and at `R`.
  have hwR : Continuous fun q : ℝ × ℝ ↦ w (max q.1 (-R), q.2) := by fun_prop
  have hwR' : Continuous fun q : ℝ × ℝ ↦ w' (max q.1 (-R), q.2) := by fun_prop
  have ea : cylinderLoopAt hw hloop (-R) = cylinderLoopAt hw' hloop' (-R) :=
    cylinderLoopAt_congr _ _ _ _ fun t ↦ hout _ (Or.inl le_rfl)
  have eb : cylinderLoopAt hwR (fun s ↦ hloop _) R = cylinderLoopAt hwR' (fun s ↦ hloop' _) R :=
    cylinderLoopAt_congr _ _ _ _ fun t ↦ hout _ (Or.inr (le_max_left _ _))
  have hm : cylinderLoopAt hw hloop R = cylinderLoopAt hwR (fun s ↦ hloop _) R :=
    cylinderLoopAt_congr _ _ _ _ fun t ↦ by rw [max_eq_left hab.le]
  have hm' : cylinderLoopAt hw' hloop' R = cylinderLoopAt hwR' (fun s ↦ hloop' _) R :=
    cylinderLoopAt_congr _ _ _ _ fun t ↦ by rw [max_eq_left hab.le]
  rw [ofAsymptotic_eq_trans hw hloop h₀ h₁ (-R), ofAsymptotic_eq_trans hw' hloop' h₀' h₁' (-R),
    ofAsymptotic_eq_trans hwR _ _ _ R, ofAsymptotic_eq_trans hwR' _ _ _ R]
  refine (coe_trans_trans_vsub_trans_trans (u := cylinderSegmentHomotopy hw hloop (-R) R)
    (u' := cylinderSegmentHomotopy hw' hloop' (-R) R) (ea := ea) (eb := eb) (hm := hm)
    (hm' := hm') _ _ _ _ _ _ ?_ ?_ ?_ ?_).trans ?_
  · exact ofAsymptotic_eq_cast _ _ _ _
      (fun q ↦ (hout _ (Or.inl (min_le_right _ _))).symm) rfl _
  · exact ofAsymptotic_eq_cast _ _ _ _
      (fun q ↦ (hout _ (Or.inr ((le_max_right _ _).trans (le_max_left _ _)))).symm) _ rfl
  · rw [← ofAsymptotic_clamp_eq_mk hw hloop hab]
    exact ofAsymptotic_eq_cast _ _ _ _ (fun q ↦ rfl) rfl _
  · rw [← ofAsymptotic_clamp_eq_mk hw' hloop' hab]
    exact ofAsymptotic_eq_cast _ _ _ _ (fun q ↦ rfl) rfl _
  have hD' : ∀ i, closedBall (z i) (r i) ⊆ Ioo (-R) R ×ℂ Ioo c (c + 1) := fun i p hp ↦
    ⟨abs_lt.1 (hR i p hp), hD i hp⟩
  exact cylinderHomologyClass_cylinderSegmentHomotopy_eq_sum_sphericalClass hper hper' hab hr hD'
    hdisj h hf hf' hff' hwf hwf' _ _

end CylinderClass

end SymplecticGeometry

end
