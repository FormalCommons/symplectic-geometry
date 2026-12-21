/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Marks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# The motion of the extra marks under an arrow of thickened maps

Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, so that `y.u ∘ ε = x.u`, and let `σ` be the permutation
of the extra marks of a datum `α` that `ε` induces (`ThickenedMap.markingIso`): `ε` sends the
`k`-th extra mark `x_k` of `x` to the `σ k`-th one of `y`. This file shows that the pieces of the
mark term `ThickenedMap.markTerm` that do not involve the unfoldings are carried by `ε` from `x`
to `y`, a step towards the invariance of the regular locus of the thickened spaces under
isomorphisms of thickened maps ([Pardon2016], Definitions 9.2.3 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection`: for an isomorphism `e` of
  the marked curves with `y.u ∘ e = x.u`, the differential of `e` at `x_k` sends the correction
  `x.markCorrection α k v` to `y.markCorrection α (σ k) v`. The two marks have the same image in
  `M` (`ThickenedMap.u_marking_point_inr_eq`), and both preimages of that point in
  the parametrization of the divisor are the same point, since the parametrization is injective
  (`ThickenedMap.choose_u_marking_inr_mem_range_eq`); the chain rule for `y.u ∘ e = x.u` then
  shows that the image of `x.markCorrection α k v` satisfies the condition that characterizes
  `y.markCorrection α (σ k) v` (`ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`).
* `SymplecticGeometry.StableMap.ThickenedMap.markDisplacement_eq_of_u_eq`: the displacement from
  an extra mark depends only on the image of the mark in `M`, so
  `x.markDisplacement α k = y.markDisplacement α (σ k)`
  (`ThickenedMap.markDisplacement_markingIso`).
* `SymplecticGeometry.StableMap.ThickenedMap.markDirection_comp_perm_symm_hom`: for values `ys`
  at the extra marks of `y`, the motion `x.markDirection α (ys ∘ σ)` of the extra marks of `x`,
  indexed by the auxiliary marks of the fibre through the permutation of `x.φ α`, is the motion
  `y.markDirection α ys` indexed in the same way through the permutation of `y.φ α`. Besides the
  two results above, this uses the chain rule along `y.φ α ∘ ε`, which is `x.φ α` followed by the
  arrow `eqToHom` between the fibres over `x.b α` and `y.b α`
  (`ThickenedMap.φ_hom_apply`), and the relation between the permutations
  (`ThickenedMap.perm_markingIso_trans_perm_φ`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open CategoryTheory TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

/-- **An isomorphism of thickened maps preserves the images of the extra marks**: for an
isomorphism `e` of the marked curves of `x` and `y` with `y.u ∘ e = x.u`, the image under `x.u`
of the `k`-th extra mark of `x` for `α` is the image under `y.u` of the `σ k`-th one of `y`, where
`σ` is the permutation of `markingIso e he α`. -/
theorem u_marking_point_inr_eq (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
    (he : y.u ∘ e = x.u) (α : A) (k : Fin α.val.r) :
    x.u ((x.marking α).point (.inr k)) =
      y.u ((y.marking α).point (.inr ((markingIso e he α).perm k))) := by
  rw [← apply_marking_point_inr e he α k, ← he, Function.comp_apply]

/-- The point of the parametrization of the divisor of `α` that
`ThickenedMap.u_marking_inr_mem_range` chooses over the image of an extra mark depends only on
that image: if the `k`-th extra mark of `x` and the `k'`-th one of `y` have the same image in
`M`, the two chosen points agree, since the parametrization is injective. -/
theorem choose_u_marking_inr_mem_range_eq {α : A} {k k' : Fin α.val.r}
    (h : x.u ((x.marking α).point (.inr k)) = y.u ((y.marking α).point (.inr k'))) :
    (x.u_marking_inr_mem_range α k).choose = (y.u_marking_inr_mem_range α k').choose :=
  α.val.divisor.exists_parametrization.choose.ι.isEmbedding.injective <| by
    rw [(x.u_marking_inr_mem_range α k).choose_spec, (y.u_marking_inr_mem_range α k').choose_spec,
      h]

/-- **The mark corrections under an isomorphism of thickened maps**: for an isomorphism `e` of the
marked curves of `x` and `y` with `y.u ∘ e = x.u`, the differential of `e` at the `k`-th extra
mark of `x` for a datum `α` sends the correction `x.markCorrection α k v` of a vector `v` to the
correction `y.markCorrection α (σ k) v`, where `σ` is the permutation of `markingIso e he α`. -/
theorem mfderiv_markCorrection (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
    (he : y.u ∘ e = x.u) (α : A) (k : Fin α.val.r) (v : F) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e ((x.marking α).point (.inr k)) (x.markCorrection α k v) =
      y.markCorrection α ((markingIso e he α).perm k) v := by
  set z := (x.marking α).point (.inr k)
  have hz := apply_marking_point_inr e he α k
  have hyu : MDifferentiableAt 𝓘(ℝ, ℂ) I y.u (e z) :=
    (contMDiff_sigma_iff.2 y.contMDiff).mdifferentiableAt (by simp)
  have he' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z := by
    rw [← AuxiliaryIso.coe_toIso]
    exact e.toIso.contMDiff_real.mdifferentiableAt (by simp)
  have hchain : (mfderiv 𝓘(ℝ, ℂ) I y.u (e z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z) =
      mfderiv 𝓘(ℝ, ℂ) I x.u z := by
    rw [← mfderiv_comp z hyu he', he]
  refine y.eq_markCorrection_of_mfderiv_add_mem α _ ?_
  have key : ∀ p, e z = p → mfderiv 𝓘(ℝ, ℂ) I y.u p
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z (x.markCorrection α k v)) =
        mfderiv 𝓘(ℝ, ℂ) I x.u z (x.markCorrection α k v) := by
    rintro _ rfl
    exact (ContinuousLinearMap.comp_apply _ _ _).symm.trans (DFunLike.congr_fun hchain _)
  rw [← choose_u_marking_inr_mem_range_eq (u_marking_point_inr_eq e he α k)]
  have hm := x.mfderiv_markCorrection_add_mem_range α k v
  rw [← key _ hz] at hm
  -- `hm` and the goal differ only in the point at which `v` is read as a tangent vector of `M`,
  -- `x.u z` or `y.u (σ k)`-th mark; both tangent spaces are `F`.
  exact hm

variable [FiniteDimensional ℝ F]

/-- **The displacement from an extra mark depends only on its image**: if the `k`-th extra mark
of `x` for `α` and the `k'`-th one of `y` for `α'` have the same image in `M`, the displacements
from them are the same function on `M`. -/
theorem markDisplacement_eq_of_u_eq {α α' : A} {k : Fin α.val.r} {k' : Fin α'.val.r}
    (h : x.u ((x.marking α).point (.inr k)) = y.u ((y.marking α').point (.inr k'))) :
    x.markDisplacement α k = y.markDisplacement α' k' := by
  funext q
  rw [markDisplacement_def, markDisplacement_def, markBump_def, markBump_def]
  generalize x.u ((x.marking α).point (.inr k)) = p at h ⊢
  subst h
  rfl

/-- **The displacements from the extra marks under an isomorphism of thickened maps**: for an
isomorphism `e` of the marked curves of `x` and `y` with `y.u ∘ e = x.u`, the displacement from
the `k`-th extra mark of `x` for `α` is that from the `σ k`-th one of `y`, where `σ` is the
permutation of `markingIso e he α`. -/
theorem markDisplacement_markingIso (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
    (he : y.u ∘ e = x.u) (α : A) (k : Fin α.val.r) :
    x.markDisplacement α k = y.markDisplacement α ((markingIso e he α).perm k) :=
  markDisplacement_eq_of_u_eq (u_marking_point_inr_eq e he α k)

/-- **The motion of the extra marks under an arrow of thickened maps**: for an arrow `f : x ⟶ y`
with underlying isomorphism of curves `ε`, a datum `α` and values `ys` at the extra marks of `y`
for `α`, the motion of the extra marks of `x` for the values `ys ∘ σ`, where `σ` is the
permutation of `markingIso ε hu α`, read with its entries indexed by the auxiliary marks of the
fibre over `x.b α` through the permutation of `x.φ α`, is the motion of the extra marks of `y`
for `ys`, read with its entries indexed by the auxiliary marks of the fibre over `y.b α` through
the permutation of `y.φ α`. -/
theorem markDirection_comp_perm_symm_hom (f : x ⟶ y)
    (hu : y.u ∘ DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom = x.u) (α : A) (ys : Fin α.val.r → M) :
    x.markDirection α (ys ∘ (markingIso _ hu α).perm) ∘ (x.φ α).perm.symm =
      y.markDirection α ys ∘ (y.φ α).perm.symm := by
  set ε : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  funext j
  obtain ⟨k, rfl⟩ := (x.φ α).perm.surjective j
  have hσ : (y.φ α).perm.symm ((x.φ α).perm k) = (markingIso ε hu α).perm k := by
    rw [← perm_markingIso_trans_perm_φ f hu α, Equiv.trans_apply, Equiv.symm_apply_apply]
  set z := (x.marking α).point (.inr k)
  set c := x.markCorrection α k (y.markDisplacement α ((markingIso ε hu α).perm k)
    (ys ((markingIso ε hu α).perm k)))
  -- After `subst` of the equality of base points, the arrow `eqToHom` between the fibres is the
  -- identity, so a map that is `x.φ α` followed by it has the differential of `x.φ α`.
  have hfib : ∀ (b : α.val.chart.B) (h : x.b α = b)
      (φ' : (Σ i, x.curve.X i) → Σ i, (α.val.chart.fibre b).X i)
      (_ : ∀ w, φ' w = DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ (α.val.chart.fibre (x.b α)).marking
        (α.val.chart.fibre b).marking) (eqToHom (congrArg α.val.chart.fibre h)) (x.φ α w)),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ' z c = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z c := by
    rintro _ rfl φ' hφ'
    obtain rfl : φ' = x.φ α := funext fun w ↦ by
      rw [hφ', eqToHom_refl, AuxiliaryMarkedCurve.id_def, AuxiliaryIso.refl_apply]
    rfl
  have hyφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) (ε z) := by
    rw [← AuxiliaryIso.coe_toIso]
    exact (y.φ α).toIso.contMDiff_real.mdifferentiableAt (by simp)
  have hε : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ε z := by
    rw [← AuxiliaryIso.coe_toIso]
    exact ε.toIso.contMDiff_real.mdifferentiableAt (by simp)
  have key : ∀ p, ε z = p → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) p
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ε z c) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z c := by
    rintro _ rfl
    have h := hfib _ (b_eq_of_hom f α) (y.φ α ∘ ε) (φ_hom_apply f α)
    rw [mfderiv_comp z hyφ hε] at h
    exact (ContinuousLinearMap.comp_apply _ _ _).symm.trans h
  rw [Function.comp_apply, Equiv.symm_apply_apply, Function.comp_apply, hσ, markDirection_apply,
    markDirection_apply, Function.comp_apply, markDisplacement_markingIso ε hu α k,
    ← mfderiv_markCorrection ε hu α k]
  exact (key _ (apply_marking_point_inr ε hu α k)).symm

end ThickenedMap

end StableMap

end SymplecticGeometry

end
