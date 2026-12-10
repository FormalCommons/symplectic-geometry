/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
public import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
import SymplecticGeometry.Geometry.Manifold.Orientation.Sphere
import SymplecticGeometry.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Symplectic.Manifold.Surface

/-!
# The symplectic orientation: negated forms, surfaces, families, and symplectomorphisms

Let `σ` be a fiberwise nondegenerate smooth two-form on a manifold modelled on a real vector space
of dimension `2 * n`. Then `-σ` is nondegenerate too, and its volume form `(-σ)ⁿ / n!` is
`(-1)ⁿ` times the volume form `σⁿ / n!` of `σ`. So when `n` is odd, the symplectic orientation of
`-σ` is the opposite of that of `σ`. (When `n` is even the two orientations agree.)

On a surface (`n = 1`) the volume form `σ¹ / 1!` is `σ` itself (Tau Ceti's
`TauCeti.SmoothTwoForm.volumeForm_one`), so the symplectic orientation of a nondegenerate
two-form `σ` is the orientation `TauCeti.Manifold.Orientation.ofTopForm` on which
`σ` is positive. For the volume form of the unit sphere of an oriented three-dimensional space,
this is the outward-normal orientation.

Along a continuous family `τ t` of nondegenerate two-forms over a preconnected parameter space,
in particular along a smooth family over a preconnected manifold, the symplectic orientation does
not change. At each point `x` the tangent symplectic forms of the `τ t` form a continuous family
of linear symplectic forms, so the library's
`TauCeti.SymplecticForm.orientation_eq_of_preconnectedSpace` applies pointwise.

Finally, a smooth map that pulls one nondegenerate form back to another preserves their
symplectic orientations; in particular every diffeomorphism that preserves `σ` preserves its
symplectic orientation, so a
fibre bundle atlas whose coordinate changes are symplectic is oriented for it.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isPositive_volumeForm`: the volume form `σⁿ / n!` is
  positive for the symplectic orientation of `σ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_neg`: for odd `n`, the symplectic
  orientation of `-σ` is the negative of that of `σ`, from Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd` with `c = -1`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_orientation`: in every dimension,
  the orientation `volumeOrientation` of `σ` is Tau Ceti's other symplectic orientation
  `IsNondegenerate.orientation`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_ofTopForm_of_finrank_eq_two`: on a
  surface, the symplectic orientation of `σ` is the orientation defined by `σ` itself as a top
  form (Tau Ceti's `IsNondegenerate.volumeOrientation_eq_ofTopForm` defines it by `σⁿ / n!`).
  This is Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_ofTopForm`, stated
  for `volumeOrientation`, which equals Tau Ceti's `IsNondegenerate.orientation` by
  `volumeOrientation_eq_orientation`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_isPositive`: on a surface, an
  orientation for which `σ` is positive is the symplectic orientation of `σ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_iff_isPositive`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_iff_isPositive`: on a surface, an
  orientation is the symplectic orientation of `σ` exactly when `σ` is positive for it; then
  `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_symplecticFormAt_of_isPositive` gives this
  on each tangent space.
* `TauCeti.SmoothTwoForm.isPositive_of_forall_exists_symplecticForm`: conversely, on a surface,
  a two-form whose bilinear form at each point is a linear symplectic form with the orientation
  of `o` there is positive for `o`.
* `TauCeti.SmoothTwoForm.orientation_eq_of_continuous`,
  `TauCeti.SmoothTwoForm.volumeOrientation_eq_of_continuous`: along a continuous family of
  nondegenerate two-forms over a preconnected space, the symplectic orientation is constant.
* `TauCeti.SmoothTwoForm.orientation_eq_of_isSmoothFamily`,
  `TauCeti.SmoothTwoForm.volumeOrientation_eq_of_isSmoothFamily`: the same along a smooth family
  over a preconnected manifold.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_volumeOrientation`: a smooth
  map pulling `σ'` back to `σ` preserves their symplectic orientations at every point, from Tau
  Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation` and
  `volumeOrientation_eq_orientation`.
* `TauCeti.SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup`: a diffeomorphism
  preserving `σ` preserves the symplectic orientation of `σ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_map`: if a diffeomorphism `e` pulls
  `σ'` back to `σ`, the symplectic orientation of `σ'` is that of `σ` carried along `e`.
* `Orientation.volumeOrientation_sphereVolumeForm`: the symplectic orientation of the volume form
  of the unit two-sphere is its outward-normal orientation.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, Berlin, 2001][CannasdaSilva2001Lectures]
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {n : ℕ}

/-- The volume form `σⁿ / n!` of a fiberwise nondegenerate two-form `σ`, on a manifold modelled
on a space of dimension `2 * n > 0`, is positive for the symplectic orientation of `σ`. -/
theorem IsNondegenerate.isPositive_volumeForm [NeZero (2 * n)] (h : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) :
    (h.volumeOrientation hn).IsPositive (σ.volumeForm n).val :=
  Manifold.Orientation.isPositive_iff_forall_apply_pos.2 fun _ c hc ↦
    (h.orientation_eq_orientationAt_volumeOrientation_iff hn c).1 hc

/-- Tau Ceti's two symplectic orientations of a fiberwise nondegenerate two-form `σ` agree:
`IsNondegenerate.volumeOrientation`, on which the volume form `σⁿ / n!` is positive, is
`IsNondegenerate.orientation`, the linear symplectic orientation of each tangent space. -/
theorem IsNondegenerate.volumeOrientation_eq_orientation (h : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) : h.volumeOrientation hn = h.orientation hn :=
  Manifold.Orientation.ext fun x ↦ by simp

/-- **The symplectic orientation of a negated two-form.** On a manifold modelled on a space of
dimension `2 * n` with `n` odd, the symplectic orientation of `-σ` is the opposite of the
symplectic orientation of a fiberwise nondegenerate two-form `σ`. This is Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd` for `c = -1`, stated for
`-σ` and `volumeOrientation`. -/
theorem IsNondegenerate.volumeOrientation_neg (h : σ.IsNondegenerate) (hodd : Odd n)
    (hn : finrank ℝ E = 2 * n) :
    h.neg.volumeOrientation hn = -h.volumeOrientation hn := by
  rw [h.neg.volumeOrientation_eq_orientation hn, h.volumeOrientation_eq_orientation hn]
  -- `-σ` is `(-1) • σ` only up to `neg_one_smul`, so `convert` matches the two forms.
  convert h.orientation_smul_of_neg_of_odd hn (c := -1) (by norm_num)
    (by rwa [Nat.mul_div_cancel_left n two_pos]) using 3
  exact (neg_one_smul ℝ σ).symm

/-- **The symplectic orientation of a surface.** On a manifold modelled on a plane, the symplectic
orientation of a fiberwise nondegenerate two-form `σ` is the orientation on which `σ`, as a
nowhere-vanishing top form, is positive. -/
theorem IsNondegenerate.volumeOrientation_eq_ofTopForm_of_finrank_eq_two
    (h : σ.IsNondegenerate) (hE : finrank ℝ E = 2) :
    h.volumeOrientation (n := 1) hE = Manifold.Orientation.ofTopForm hE σ.val
      (σ.isSmoothForm.of_le zero_le)
      (fun x ↦ by simpa using h.volumeForm_apply_ne_zero (n := 1) hE x) :=
  (h.volumeOrientation_eq_orientation hE).trans (h.orientation_eq_ofTopForm hE)

/-- On a manifold modelled on a plane, if a fiberwise nondegenerate two-form `σ` is positive for
an orientation `o`, then `o` is the symplectic orientation of `σ`. -/
theorem IsNondegenerate.volumeOrientation_eq_of_isPositive (h : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) {o : Manifold.Orientation I M (Fin 2)} (ho : o.IsPositive σ.val) :
    h.volumeOrientation (n := 1) hE = o := by
  have hv := h.isPositive_volumeForm (n := 1) hE
  rw [volumeForm_one] at hv
  exact hv.eq ho

/-- On a manifold modelled on a plane, an orientation `o` is the symplectic orientation of a
fiberwise nondegenerate two-form `σ` if and only if `σ` is positive for `o`. -/
theorem IsNondegenerate.volumeOrientation_eq_iff_isPositive (h : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) {o : Manifold.Orientation I M (Fin 2)} :
    h.volumeOrientation (n := 1) hE = o ↔ o.IsPositive σ.val := by
  refine ⟨?_, h.volumeOrientation_eq_of_isPositive hE⟩
  rintro rfl
  have hv := h.isPositive_volumeForm (n := 1) hE
  rwa [volumeForm_one] at hv

/-- On a manifold modelled on a plane, an orientation `o` is Tau Ceti's symplectic orientation
`IsNondegenerate.orientation` of a fiberwise nondegenerate two-form `σ` if and only if `σ` is
positive for `o`. -/
theorem IsNondegenerate.orientation_eq_iff_isPositive (h : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) {o : Manifold.Orientation I M (Fin 2)} :
    h.orientation hE = o ↔ o.IsPositive σ.val := by
  -- After the rewrites the two sides differ only in the index `2 * 1` against `2` of
  -- `Fin`, which `rw` closes by `rfl`.
  rw [← h.volumeOrientation_eq_iff_isPositive hE, h.volumeOrientation_eq_orientation (n := 1) hE]

/-- On a manifold modelled on a plane, if a fiberwise nondegenerate two-form `σ` is positive for
an orientation `o`, then `o` is Tau Ceti's symplectic orientation `IsNondegenerate.orientation`
of `σ`. -/
theorem IsNondegenerate.orientation_eq_of_isPositive (h : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) {o : Manifold.Orientation I M (Fin 2)} (ho : o.IsPositive σ.val) :
    h.orientation hE = o :=
  (h.orientation_eq_iff_isPositive hE).2 ho

/-- On a manifold modelled on a plane, if a fiberwise nondegenerate two-form `σ` is positive for
an orientation `o`, then at each point `x` the symplectic orientation of the linear form `σ_x` on
the tangent space is the orientation `o` gives it. -/
theorem IsNondegenerate.orientation_symplecticFormAt_of_isPositive (h : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) {o : Manifold.Orientation I M (Fin 2)} (ho : o.IsPositive σ.val)
    (x : M) : (h.symplecticFormAt x).orientation hE = o.orientationAt x := by
  rw [← h.orientation_eq_of_isPositive hE ho, orientationAt_orientation]

/-- On a manifold modelled on a plane, let `o` be an orientation, and suppose that at each point
`x` the bilinear form of a smooth two-form `σ` on the tangent space is a linear symplectic form
whose symplectic orientation is the orientation `o` gives that tangent space. Then `σ` is
positive for `o`. -/
theorem isPositive_of_forall_exists_symplecticForm (hE : finrank ℝ E = 2)
    {o : Manifold.Orientation I M (Fin 2)}
    (hσ : ∀ x, ∃ s : SymplecticForm (TangentSpace I x),
      s.orientation hE = o.orientationAt x ∧ σ.bilinFormAt x = s.toBilinForm) :
    o.IsPositive σ.val := by
  have hn : σ.IsNondegenerate := isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.2 fun x ↦ by
    obtain ⟨s, -, hs⟩ := hσ x
    exact (hs ▸ s.nondegenerate).ker_eq_bot
  refine (hn.orientation_eq_iff_isPositive hE).1 (Manifold.Orientation.ext fun x ↦ ?_)
  obtain ⟨s, hso, hs⟩ := hσ x
  rw [IsNondegenerate.orientationAt_orientation, ← hso,
    SymplecticForm.toBilinForm_injective ((hn.toBilinForm_symplecticFormAt x).trans hs)]

section Family

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {τ : X → SmoothTwoForm I M}
  {k : ℕ}

/-- **The symplectic orientation is constant along a continuous family.** Let `τ` be a family of
fiberwise nondegenerate two-forms on `M`, indexed by a preconnected topological space `X`, such
that `t ↦ (τ t) x (v, w)` is continuous for every point `x` and tangent vectors `v`, `w` at `x`.
Then all the forms `τ t` have the same symplectic orientation `IsNondegenerate.orientation`. -/
theorem orientation_eq_of_continuous (h : ∀ t, (τ t).IsNondegenerate)
    (hτ : ∀ x v w, Continuous fun t ↦ (τ t).val x ![v, w]) (hk : finrank ℝ E = k) (s t : X) :
    (h s).orientation hk = (h t).orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    simp only [IsNondegenerate.orientationAt_orientation]
    refine SymplecticForm.orientation_eq_of_preconnectedSpace
      («ω» := fun t ↦ (h t).symplecticFormAt x) (fun v w ↦ ?_) hk s t
    simpa [IsNondegenerate.symplecticFormAt_apply] using hτ x v w

/-- The symplectic orientation `IsNondegenerate.volumeOrientation` is constant along a family `τ`
of fiberwise nondegenerate two-forms on `M`, indexed by a preconnected topological space `X`,
such that `t ↦ (τ t) x (v, w)` is continuous for every point `x` and tangent vectors `v`, `w`. -/
theorem volumeOrientation_eq_of_continuous (h : ∀ t, (τ t).IsNondegenerate)
    (hτ : ∀ x v w, Continuous fun t ↦ (τ t).val x ![v, w]) {n : ℕ} (hn : finrank ℝ E = 2 * n)
    (s t : X) : (h s).volumeOrientation hn = (h t).volumeOrientation hn := by
  rw [(h s).volumeOrientation_eq_orientation, (h t).volumeOrientation_eq_orientation,
    orientation_eq_of_continuous h hτ hn s t]

end Family

section SmoothFamily

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N] {J : ModelWithCorners ℝ EN HN} [IsManifold J 1 N]
  [PreconnectedSpace N] {τ : N → SmoothTwoForm I M} {k : ℕ}

/-- **The symplectic orientation is constant along a smooth family.** If `τ` is a smooth family
of fiberwise nondegenerate two-forms on `M`, indexed by a preconnected manifold `N`, then all the
forms `τ t` have the same symplectic orientation `IsNondegenerate.orientation`. -/
theorem orientation_eq_of_isSmoothFamily (hτ : SymplecticGeometry.IsSmoothFamily J τ)
    (h : ∀ t, (τ t).IsNondegenerate) (hk : finrank ℝ E = k) (s t : N) :
    (h s).orientation hk = (h t).orientation hk :=
  orientation_eq_of_continuous h (fun x v w ↦ (hτ.contMDiff_apply x ![v, w]).continuous) hk s t

/-- The symplectic orientation `IsNondegenerate.volumeOrientation` is constant along a smooth
family of fiberwise nondegenerate two-forms on `M` indexed by a preconnected manifold `N`. -/
theorem volumeOrientation_eq_of_isSmoothFamily (hτ : SymplecticGeometry.IsSmoothFamily J τ)
    (h : ∀ t, (τ t).IsNondegenerate) {n : ℕ} (hn : finrank ℝ E = 2 * n) (s t : N) :
    (h s).volumeOrientation hn = (h t).volumeOrientation hn :=
  volumeOrientation_eq_of_continuous h
    (fun x v w ↦ (hτ.contMDiff_apply x ![v, w]).continuous) hn s t

end SmoothFamily

section Map

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {σ' : SmoothTwoForm I' M'}

/-- **Symplectic maps preserve the symplectic orientation.** A smooth map `f : M → M'` between
manifolds of the same dimension `2 * n` that pulls a fiberwise nondegenerate two-form `σ'` back
to `σ` preserves the symplectic orientations `volumeOrientation` of `σ` and `σ'` at every
point. -/
theorem IsNondegenerate.isOrientationPreservingAt_volumeOrientation (h : σ.IsNondegenerate)
    (h' : σ'.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (hn' : finrank ℝ E' = 2 * n)
    {f : M → M'} (hf : ContMDiff I I' ∞ f) (hfσ : SmoothForm.mpullback f hf σ' = σ) (x : M) :
    Manifold.Orientation.IsOrientationPreservingAt (h.volumeOrientation hn)
      (h'.volumeOrientation hn') f x := by
  rw [volumeOrientation_eq_orientation, volumeOrientation_eq_orientation]
  exact h.isOrientationPreservingAt_orientation hn h' hn' hf hfσ x

/-- **The symplectic orientation carried along a diffeomorphism.** If a smooth diffeomorphism
`e : M → M'` pulls a fiberwise nondegenerate two-form `σ'` back to `σ`, then the symplectic
orientation of `σ'` is that of `σ` carried to `M'` along `e`. -/
theorem IsNondegenerate.volumeOrientation_eq_map (h : σ.IsNondegenerate)
    (h' : σ'.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (hn' : finrank ℝ E' = 2 * n)
    (e : M ≃ₘ⟮I, I'⟯ M') (he : SmoothForm.mpullback e e.contMDiff σ' = σ) :
    h'.volumeOrientation hn' =
      (h.volumeOrientation hn).map e (by simp) (by rw [Fintype.card_fin, hn']) := by
  rw [Manifold.Orientation.eq_map_iff']
  exact h.isOrientationPreservingAt_volumeOrientation h' hn hn' e.contMDiff he

end Map

end SmoothTwoForm

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {n : ℕ}

/-- **Symplectomorphisms preserve the symplectic orientation.** Every smooth diffeomorphism that
pulls a fiberwise nondegenerate two-form `σ` back to itself preserves the symplectic orientation
`volumeOrientation` of `σ` at every point. This holds in every dimension `2 * n`, `n = 0`
included. -/
theorem diffeomorphStabilizer_le_orientationPreservingSubgroup (h : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) :
    diffeomorphStabilizer σ ≤
      Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp) (h.volumeOrientation hn) :=
  fun φ hφ ↦ Diffeomorph.mem_orientationPreservingSubgroup_iff.2
    (h.isOrientationPreservingAt_volumeOrientation h hn hn φ.contMDiff
      (mem_diffeomorphStabilizer.1 hφ))

end SmoothForm

end TauCeti

namespace Orientation

/-- **The symplectic orientation of the two-sphere.** On the unit sphere of an oriented
three-dimensional real inner product space, the symplectic orientation of the volume form
`o.sphereVolumeForm`, a nondegenerate two-form, is the outward-normal orientation
`o.sphereOrientation`. -/
theorem volumeOrientation_sphereVolumeForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)] (o : Orientation ℝ E (Fin (2 + 1)))
    (h : TauCeti.SmoothTwoForm.IsNondegenerate o.sphereVolumeForm) :
    h.volumeOrientation (n := 1) finrank_euclideanSpace_fin = o.sphereOrientation := by
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_ofTopForm_of_finrank_eq_two
    h, o.sphereOrientation_eq_ofTopForm]

end Orientation

end
