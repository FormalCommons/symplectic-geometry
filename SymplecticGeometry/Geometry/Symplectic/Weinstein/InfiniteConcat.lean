/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.InfiniteConcat

/-!
# Gluing infinitely many Weinstein homotopies

Let `t ↦ (ω k t, X k t, f k t)`, `k : ℕ`, be Weinstein homotopies, each starting where the one
before ends, which settle near every point: for each `x` there is an index `n` such that, near
`x`, every step `k ≥ n` is the Weinstein structure `(ω', X', f')` at all times. Running step `k`
on the times `[1 - 2⁻ᵏ, 1 - 2⁻ᵏ⁻¹]` and ending at `(ω', X', f')`, which is
`SymplecticGeometry.infiniteConcat`, gives a Weinstein homotopy from the start of step `0` to
`(ω', X', f')`, provided that the steps have regular barriers that agree at the seams, settle,
level by level, after finitely many steps, and tend to infinity uniformly in the step.

## Main results

* `SymplecticGeometry.IsRegularBarrier.infiniteConcat`: the infinite concatenation of regular
  barriers `c k` of the steps, level by level, ending at the eventual values `c' j` of the levels,
  is a regular barrier of the infinite concatenation of the functions.
* `SymplecticGeometry.IsWeinsteinHomotopy.infiniteConcat`: the infinite concatenation of such
  Weinstein homotopies is a Weinstein homotopy.

## Implementation notes

Before time `1` the concatenation is, near each time, one step reparametrized in time, and at
time `1` it is near each point a late step, constant in time. So the smoothness of the forms is
`SymplecticGeometry.IsSmoothFamily.infiniteConcat`, over the open sets on which the steps from
some index on are the limit, and that of the fields, the functions and the barriers is
`ContMDiff.infiniteConcat`. Both are stated for families over a parameter space. For the fields
and the functions that space is the manifold `M` itself. For the forms and the barrier levels it
is `[0, 1]`, on which the families do not depend, and the diagonal `t ↦ (t, t)` gives back a
family over `[0, 1]`.

At each time before `1`, the concatenation of the structures and that of the barriers run through
the same step at the same time, by the definition of `SymplecticGeometry.infiniteConcat`. At time
`1`, a level `c' j` is regular for `f'`, since near each point of its level set `f'` is the end
function of a late step, for which `c' j` is a level of its barrier
(`TauCeti.IsRegularPoint.congr_of_eventuallyEq`).

The completeness of the limit field `X'` is a hypothesis here, as a part of the Weinstein
structure `(ω', X', f')`; it does not follow from that of the fields of the steps. The induction
over sublevels that this gluing serves gets it by rescaling every step by `exp ∘ f`, as in
Cieliebak–Eliashberg's Remark 11.16, before gluing. The gluing in this file, with smoothness at
time `1` coming from the steps settling near each point and the barrier ending at the eventual
values of its levels, follows the maintainer's addendum to the proposal on issue #14209 of this
repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.6 (Weinstein homotopies), Remark 11.16
-/

public section

open Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace IsRegularBarrier

/-- **Infinite concatenation of regular barriers.** Let `c k` be regular barriers of families of
functions `f k`, with `c (k + 1) j 0 = c k j 1` for all `k` and `j`, such that each level `j`
is, from some step on, the constant `c' j`, and the levels tend to infinity uniformly in the step
and the time. If near each point the end functions `f k 1` of the late steps are `f'`, then the
level-by-level infinite concatenation of the barriers, ending at `c'`, is a regular
barrier of the infinite concatenation of the `f k`, ending at `f'`. -/
protected theorem infiniteConcat {f : ℕ → unitInterval → M → ℝ} {f' : M → ℝ}
    {c : ℕ → ℕ → unitInterval → ℝ} {c' : ℕ → ℝ} (hc : ∀ k, IsRegularBarrier E (f k) (c k))
    (hcc : ∀ k j, c (k + 1) j 0 = c k j 1) (hc' : ∀ j, ∃ n, ∀ k ≥ n, ∀ t, c k j t = c' j)
    (hcC : ∀ C, ∀ᶠ j in atTop, ∀ k t, C ≤ c k j t)
    (hf' : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, ∀ k ≥ n, f k 1 y = f' y) :
    IsRegularBarrier E (infiniteConcat f f') fun j ↦ infiniteConcat (fun k ↦ c k j) (c' j) where
  contMDiff j := by
    obtain ⟨n, hn⟩ := hc' j
    -- The levels as a family over the parameter space `[0, 1]`, restricted to the diagonal.
    have hj := ContMDiff.infiniteConcat (N := unitInterval) (I := 𝓡∂ 1) (a := fun k q ↦ c k j q.1)
      (e := fun _ ↦ c' j) (fun k ↦ ((hc k).contMDiff j).comp contMDiff_fst)
      (fun k _ ↦ hcc k j) (fun _ ↦ ⟨univ, univ_mem, n, fun k hk t _ _ ↦ hn k hk t⟩) le_rfl
    exact hj.comp (contMDiff_id.prodMk contMDiff_id)
  strictMono t := by
    simp only [infiniteConcat_def]
    split_ifs
    · exact (hc _).strictMono _
    · refine strictMono_nat_of_lt_succ fun j ↦ ?_
      obtain ⟨n, hn⟩ := hc' j
      obtain ⟨n', hn'⟩ := hc' (j + 1)
      rw [← hn (max n n') (le_max_left _ _) 0, ← hn' (max n n') (le_max_right _ _) 0]
      exact (hc _).strictMono 0 (Nat.lt_succ_self j)
  eventually_le C := by
    filter_upwards [hcC C] with j hj t
    rw [infiniteConcat_def]
    split_ifs
    · exact hj _ _
    · obtain ⟨n, hn⟩ := hc' j
      rw [← hn n le_rfl 0]
      exact hj n 0
  isRegularValue j t := by
    simp only [infiniteConcat_def]
    split_ifs
    · exact (hc _).isRegularValue j _
    · refine isRegularValue_iff.2 fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := hc' j
      obtain ⟨n', hn'⟩ := hf' x
      have hfe : f' =ᶠ[𝓝 x] f (max n n') 1 :=
        hn'.mono fun y hy ↦ (hy _ (le_max_right _ _)).symm
      refine (((hc (max n n')).isRegularValue j 1).isRegularPoint ?_).congr_of_eventuallyEq hfe
      rw [← hfe.self_of_nhds, hx, hn _ (le_max_left _ _)]

end IsRegularBarrier

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

namespace IsWeinsteinHomotopy

/-- **Gluing infinitely many Weinstein homotopies.** Let `t ↦ (ω k t, X k t, f k t)`, `k : ℕ`, be
Weinstein homotopies, each starting where the one before ends, and let `(ω', X', f')` be a
Weinstein structure such that near each point the steps from some index on are `(ω', X', f')`
at all times. Let the steps have regular barriers `c k` that agree at the seams, with each level
`j` constant from some step on and the levels tending to infinity uniformly in the step and the
time. Then the infinite concatenation of the steps, ending at `(ω', X', f')`, is a Weinstein
homotopy, from `(ω 0 0, X 0 0, f 0 0)` (`SymplecticGeometry.infiniteConcat_zero`) to
`(ω', X', f')` (`SymplecticGeometry.infiniteConcat_one`). Its regular barrier is the infinite
concatenation of the barriers, `SymplecticGeometry.IsRegularBarrier.infiniteConcat`. -/
protected theorem infiniteConcat {ω : ℕ → unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X : ℕ → unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : ℕ → unitInterval → M → ℝ}
    {ω' : SmoothTwoForm 𝓘(ℝ, E) M} {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f' : M → ℝ}
    (h : ∀ k, IsWeinsteinHomotopy (ω k) (X k) (f k)) (hω : ∀ k, ω (k + 1) 0 = ω k 1)
    (hX : ∀ k, X (k + 1) 0 = X k 1) (hf : ∀ k, f (k + 1) 0 = f k 1)
    (hW : IsWeinsteinStructure ω' X' f')
    (hstab : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, ∀ k ≥ n, ∀ t,
      (ω k t).val y = ω'.val y ∧ X k t y = X' y ∧ f k t y = f' y)
    {c : ℕ → ℕ → unitInterval → ℝ} {c' : ℕ → ℝ} (hc : ∀ k, IsRegularBarrier E (f k) (c k))
    (hcc : ∀ k j, c (k + 1) j 0 = c k j 1) (hc' : ∀ j, ∃ n, ∀ k ≥ n, ∀ t, c k j t = c' j)
    (hcC : ∀ C, ∀ᶠ j in atTop, ∀ k t, C ≤ c k j t) :
    IsWeinsteinHomotopy (infiniteConcat ω ω') (infiniteConcat X X') (infiniteConcat f f') where
  isSmoothFamily := by
    -- The forms as families over the parameter space `[0, 1]`, restricted to the diagonal.
    have hV (x : M) : ∃ n, x ∈ interior {y | ∀ k ≥ n, ∀ t, (ω k t).val y = ω'.val y} := by
      obtain ⟨n, hn⟩ := hstab x
      exact ⟨n, mem_interior_iff_mem_nhds.2 (hn.mono fun y hy k hk t ↦ (hy k hk t).1)⟩
    have hΦ := IsSmoothFamily.infiniteConcat (N := unitInterval) (J := 𝓡∂ 1)
      (Φ := fun k p ↦ ω k p.2) (ε := fun _ ↦ ω')
      (fun k ↦ (h k).isSmoothFamily.comp Prod.snd contMDiff_snd)
      (fun k _ ↦ hω k) (fun _ ↦ isOpen_interior) hV
      (fun _ m hnm p _ hx ↦ ((interior_subset hx) m hnm.le p.2).trans
        ((interior_subset hx) _ le_rfl 1).symm)
      (fun _ _ _ hx ↦ ((interior_subset hx) _ le_rfl 1).symm)
    exact hΦ.comp (fun t ↦ (t, t)) (contMDiff_id.prodMk contMDiff_id)
  contMDiff_field := by
    refine (ContMDiff.infiniteConcat (a := fun k q ↦ (⟨q.2, X k q.1 q.2⟩ : TangentBundle _ M))
      (e := fun y ↦ ⟨y, X' y⟩) (fun k ↦ (h k).contMDiff_field) (fun k y ↦ by rw [hX])
      (fun y ↦ ?_) le_rfl).congr fun p ↦ ?_
    · obtain ⟨n, hn⟩ := hstab y
      exact ⟨_, hn, n, fun k hk t z hz ↦ by rw [(hz k hk t).2.1]⟩
    · exact apply_infiniteConcat (fun Y ↦ (⟨p.2, Y p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) X X' p.1
  contMDiff_function := by
    refine (ContMDiff.infiniteConcat (a := fun k q ↦ f k q.1 q.2) (e := f')
      (fun k ↦ (h k).contMDiff_function) (fun k y ↦ by rw [hf]) (fun y ↦ ?_) le_rfl).congr
      fun p ↦ ?_
    · obtain ⟨n, hn⟩ := hstab y
      exact ⟨_, hn, n, fun k hk t z hz ↦ (hz k hk t).2.2⟩
    · exact apply_infiniteConcat (fun g ↦ g p.2) f f' p.1
  isWeinsteinStructure t := by
    simp only [infiniteConcat_def]
    split_ifs
    exacts [(h _).isWeinsteinStructure _, hW]
  exists_isRegularBarrier := ⟨_, IsRegularBarrier.infiniteConcat hc hcc hc' hcC fun x ↦
    (hstab x).imp fun _ hn ↦ hn.mono fun _ hy k hk ↦ (hy k hk 1).2.2⟩

end IsWeinsteinHomotopy

end SymplecticGeometry

end
