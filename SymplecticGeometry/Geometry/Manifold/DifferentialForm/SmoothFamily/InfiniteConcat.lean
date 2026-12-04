/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Exhaustion

/-!
# Infinite concatenation of smooth families of forms

Let `Φ n : N × [0, 1] → SmoothForm I M F k`, `n : ℕ`, be smooth families of forms over
`N × [0, 1]`, each starting where the previous one ends, `Φ (n + 1) (l, 0) = Φ n (l, 1)`, and let
`V n` be open sets covering `M` such that the later families no longer move on `V n`:
`Φ m (l, t) = Φ n (l, 1)` on `V n` for `m > n`. Run `Φ n` on the times `[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]`
and end at a form `ε l` equal on each `V n` to `Φ n (l, 1)`; this is
`SymplecticGeometry.infiniteConcat` of `Geometry/Manifold/Instances/Icc.lean`. The result is a
smooth family over `N × [0, 1]` (`SymplecticGeometry.IsSmoothFamily.infiniteConcat`). For
families over `[0, 1]` with no parameter, this is
`SymplecticGeometry.isSmoothFamily_infiniteConcat`: take `N = [0, 1]` and restrict to the
diagonal.

A family of forms is smooth when its slice, the map `(p, x) ↦ (x, Φ p x)` into the bundle of
alternating `k`-linear maps, is smooth (`SymplecticGeometry.isSmoothFamily_iff_contMDiff`). The
slice of the concatenation is, up to reordering the factors of `(N × [0, 1]) × M`, the infinite
concatenation of the slices of the `Φ n` ending at the slice of `ε`
(`SymplecticGeometry.apply_infiniteConcat`), and over `N × V n` those slices are the slice of `ε`
from stage `n + 1` on. So the smoothness of the infinite concatenation of maps,
`ContMDiff.infiniteConcat`, gives that of the family.

The end forms exist, and have there the exterior derivatives of the `Φ n (l, 1)`, by
`TauCeti.SmoothForm.exists_eq_limit` (`DifferentialForm/Exhaustion.lean`); together this is
`SymplecticGeometry.exists_isSmoothFamily_infiniteConcat`.

## Main results

* `SymplecticGeometry.IsSmoothFamily.infiniteConcat`: the infinite concatenation of smooth
  families of forms that settle on the sets of an open cover, with a given end, is smooth.
* `SymplecticGeometry.isSmoothFamily_infiniteConcat`: the same for families over `[0, 1]` with
  no parameter.
* `SymplecticGeometry.exists_isSmoothFamily_infiniteConcat`: the end exists, and the
  concatenation with it is smooth.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (locality of the exterior derivative).
-/

public section

open TauCeti Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M EN HN N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N] {J : ModelWithCorners ℝ EN HN} [IsManifold J 1 N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {Φ : ℕ → N × unitInterval → SmoothForm I M F k} {V : ℕ → Set M}

/-- **Infinite concatenation of smooth families of forms.** Let `Φ n` be smooth families of
forms over `N × [0, 1]` with `Φ (n + 1) (l, 0) = Φ n (l, 1)`, and `V n` open sets covering `M`
with `Φ m (l, t) = Φ n (l, 1)` on `V n` whenever `n < m`. Let `ε l` be a form equal on each
`V n` to `Φ n (l, 1)`. Then the infinite concatenation of the families `Φ n (l, ·)` ending at
`ε l` is a smooth family over `N × [0, 1]`. -/
protected theorem IsSmoothFamily.infiniteConcat {ε : N → SmoothForm I M F k}
    (hΦ : ∀ n, IsSmoothFamily (J.prod (𝓡∂ 1)) (Φ n))
    (hseam : ∀ n l, Φ (n + 1) (l, 0) = Φ n (l, 1))
    (hVo : ∀ n, IsOpen (V n)) (hV : ∀ x, ∃ n, x ∈ V n)
    (hΦV : ∀ n m, n < m → ∀ p, ∀ x ∈ V n, (Φ m p).val x = (Φ n (p.1, 1)).val x)
    (hε : ∀ n l, ∀ x ∈ V n, (ε l).val x = (Φ n (l, 1)).val x) :
    IsSmoothFamily (J.prod (𝓡∂ 1))
      (fun p : N × unitInterval ↦ infiniteConcat (fun n s ↦ Φ n (p.1, s)) (ε p.1) p.2) := by
  simp_rw [isSmoothFamily_iff_contMDiff] at hΦ ⊢
  -- The stages and the end as maps on `[0, 1] × (N × M)`, through their slices.
  have hreo : ContMDiff ((𝓡∂ 1).prod (J.prod I)) ((J.prod (𝓡∂ 1)).prod I) ∞
      fun q : unitInterval × (N × M) ↦ ((q.2.1, q.1), q.2.2) :=
    (contMDiff_snd.fst.prodMk contMDiff_fst).prodMk contMDiff_snd.snd
  have h := ContMDiff.infiniteConcat
    (a := fun n q ↦ sliceSection (fun p ↦ (Φ n p).val) ((q.2.1, q.1), q.2.2))
    (e := sliceSection fun l ↦ (ε l).val) (fun n ↦ (hΦ n).comp hreo)
    (fun n y ↦ by simp only [sliceSection_apply, hseam]) ?_ le_rfl
  · refine (h.comp ((contMDiff_fst.snd.prodMk (contMDiff_fst.fst.prodMk contMDiff_snd)) :
      ContMDiff ((J.prod (𝓡∂ 1)).prod I) ((𝓡∂ 1).prod (J.prod I)) ∞
        fun q : (N × unitInterval) × M ↦ (q.1.2, (q.1.1, q.2)))).congr fun q ↦ ?_
    simp only [Function.comp_apply, sliceSection_apply]
    exact apply_infiniteConcat (fun η : SmoothForm I M F k ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y) q.2 (η.val q.2)) _ _ _
  · -- Near a point of `N × V n`, the stages after `n` are the end.
    rintro ⟨l, x⟩
    obtain ⟨n, hx⟩ := hV x
    refine ⟨Set.univ ×ˢ V n, prod_mem_nhds Filter.univ_mem ((hVo n).mem_nhds hx), n + 1,
      fun m hm t z hz ↦ ?_⟩
    simp only [sliceSection_apply, hΦV n m hm _ z.2 hz.2, hε n z.1 z.2 hz.2]

/-- **Infinite concatenation of smooth families of forms over `[0, 1]`.** Let `Ψ n` be smooth
families of forms over `[0, 1]` with `Ψ (n + 1) 0 = Ψ n 1`, and `V n` open sets covering `M` with
`Ψ m t = Ψ n 1` on `V n` whenever `n < m`. Let `ε` be a form equal on each `V n` to `Ψ n 1`.
Then the infinite concatenation of the `Ψ n` ending at `ε` is a smooth family over `[0, 1]`. -/
theorem isSmoothFamily_infiniteConcat {Ψ : ℕ → unitInterval → SmoothForm I M F k}
    {ε : SmoothForm I M F k} (hΨ : ∀ n, IsSmoothFamily (𝓡∂ 1) (Ψ n))
    (hseam : ∀ n, Ψ (n + 1) 0 = Ψ n 1) (hVo : ∀ n, IsOpen (V n)) (hV : ∀ x, ∃ n, x ∈ V n)
    (hΨV : ∀ n m, n < m → ∀ t, ∀ x ∈ V n, (Ψ m t).val x = (Ψ n 1).val x)
    (hε : ∀ n, ∀ x ∈ V n, ε.val x = (Ψ n 1).val x) :
    IsSmoothFamily (𝓡∂ 1) (infiniteConcat Ψ ε) :=
  -- The families over the parameter space `[0, 1]`, restricted to the diagonal.
  (IsSmoothFamily.infiniteConcat (N := unitInterval) (J := 𝓡∂ 1) (Φ := fun n p ↦ Ψ n p.2)
    (ε := fun _ ↦ ε) (fun n ↦ (hΨ n).comp Prod.snd contMDiff_snd) (fun n _ ↦ hseam n) hVo hV
    (fun n m hnm p ↦ hΨV n m hnm p.2) (fun n _ ↦ hε n)).comp (fun t ↦ (t, t))
    (contMDiff_id.prodMk contMDiff_id)

/-- **Infinite concatenation of smooth families of forms, with its end.** Let `Φ n` be smooth
families of forms over `N × [0, 1]` with `Φ (n + 1) (l, 0) = Φ n (l, 1)`, and `V n` open sets
covering `M` with `Φ m (l, t) = Φ n (l, 1)` on `V n` whenever `n < m`. Then there are forms
`ε l`, equal on each `V n` to `Φ n (l, 1)` and with the same exterior derivative there, such that
the infinite concatenation of the families `Φ n (l, ·)` ending at `ε l` is a smooth family over
`N × [0, 1]`. -/
theorem exists_isSmoothFamily_infiniteConcat [IsManifold I 2 M]
    (hΦ : ∀ n, IsSmoothFamily (J.prod (𝓡∂ 1)) (Φ n))
    (hseam : ∀ n l, Φ (n + 1) (l, 0) = Φ n (l, 1))
    (hVo : ∀ n, IsOpen (V n)) (hV : ∀ x, ∃ n, x ∈ V n)
    (hΦV : ∀ n m, n < m → ∀ p, ∀ x ∈ V n, (Φ m p).val x = (Φ n (p.1, 1)).val x) :
    ∃ ε : N → SmoothForm I M F k,
      (∀ n l, ∀ x ∈ V n, (ε l).val x = (Φ n (l, 1)).val x ∧
        (mextDerivₗ I k (ε l)).val x = (mextDerivₗ I k (Φ n (l, 1))).val x) ∧
      IsSmoothFamily (J.prod (𝓡∂ 1))
        (fun p : N × unitInterval ↦ infiniteConcat (fun n s ↦ Φ n (p.1, s)) (ε p.1) p.2) := by
  have hlim : ∀ l : N, ∃ θ : SmoothForm I M F k, ∀ n, ∀ x ∈ V n,
      θ.val x = (Φ n (l, 1)).val x ∧
        (mextDerivₗ I k θ).val x = (mextDerivₗ I k (Φ n (l, 1))).val x := fun l ↦
    SmoothForm.exists_eq_limit hVo hV fun n m hnm x hx ↦ by
      rcases hnm.lt_or_eq with h | rfl
      exacts [hΦV n m h (l, 1) x hx, rfl]
  choose ε hε using hlim
  exact ⟨ε, fun n l x hx ↦ hε l n x hx, IsSmoothFamily.infiniteConcat hΦ hseam hVo hV hΦV
    fun n l x hx ↦ (hε l n x hx).1⟩

end SymplecticGeometry

end
