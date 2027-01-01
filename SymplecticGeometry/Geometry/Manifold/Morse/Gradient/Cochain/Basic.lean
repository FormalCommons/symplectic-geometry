/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# Morse cochains on orientation lines

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a `C²`
function. The **Morse cochains** of `f` with coefficients in a ring `R`,
`morseCochains g hf R`, are the families `c` with `c p` in the orientation line
`unstableOrientationLine g hf p R` of the unstable tangent space at each critical point `p`.
Those of degree `k`, `morseCochainsAt g hf R k`, are the families that vanish at every critical
point whose Morse index is not `k`. No orientation is chosen.

When `f` is a Morse function, so that it has finitely many critical points, all nondegenerate, a
choice `o` of an orientation of the unstable tangent space at every critical point identifies the
cochains of degree `k` with the free module on the critical points of index `k`, by evaluating each
`c p` at `o p` (`morseCochainsAtEquiv`). Reversing the orientations at the points of a set changes
this identification by `Finsupp.signReversal` (`morseCochainsAtEquiv_reverse`).

For a commutative ring `R`, the cochains of degree `k` are identified with their dual without any
choice (`morseCochainsAtDualEquiv`): a cochain `a` goes to the linear form
`b ↦ ∑ p, a p (o p) * b p (o p)`, the sum over the critical points of index `k`, which does not
depend on the orientations `o`, since changing `o p` changes both factors by the same sign
(`morseCochainsAtDualEquiv_apply`). In chosen orientations the generator of `p` goes to the dual
basis vector of `p` (`morseCochainsAtDualEquiv_morseCochainsAtBasis`). It identifies the
cochains with the dual of the chains on the same orientation lines.

There are no cochains in degrees above the dimension of `M`
(`morseCochainsAt_eq_bot_of_finrank_lt`).

## Main definitions

* `SymplecticGeometry.morseCochains`: the families of elements of the orientation lines of the
  critical points.
* `SymplecticGeometry.morseCochainsAt`: the cochains of degree `k`.
* `SymplecticGeometry.morseCochainsEquiv`: evaluation at chosen orientations, from all cochains to
  the free module on the critical points.
* `SymplecticGeometry.morseCochainsAtEquiv`: evaluation at chosen orientations, from the cochains
  of degree `k` to the free module on the critical points of index `k`.
* `SymplecticGeometry.morseCochainsAtBasis`: the basis of the cochains of degree `k` that chosen
  orientations give.
* `SymplecticGeometry.morseCochainsAtDualEquiv`: the identification of the cochains of degree `k`
  with their dual.

## Main results

* `SymplecticGeometry.morseCochainsAtEquiv_reverse`: reversing orientations changes the evaluation
  by a sign reversal.
* `SymplecticGeometry.morseCochainsAtDualEquiv_apply`: the duality, computed in any orientations.
* `SymplecticGeometry.morseCochainsAt_eq_bot_of_finrank_lt`: no cochains above the dimension.

## Implementation notes

The cochains of degree `k` and the evaluation at chosen orientations follow Tau Ceti's chains on
orientation lines, `TauCeti.orientationLineChainsAt`,
`TauCeti.MorseOrientation.orientationLineEquiv` and
`TauCeti.MorseOrientation.orientationLineEquivAt`, with the orientation line of the unstable
tangent space in place of that of the coordinates of negative weight of a Morse chart; the effect
of reversing orientations is proved as `TauCeti.MorseOrientation.orientationLineEquiv_reverse` is,
`morseCochainsEquiv_symm_apply` as `TauCeti.MorseOrientation.orientationLineEquiv_symm_apply`, and
`mapDomain_morseCochainsAtEquiv` as `TauCeti.MorseOrientation.mapDomain_orientationLineEquivAt`.
The duality is defined as `Module.Basis.toDualEquiv` of the basis of some orientations; that it
does not depend on them is `morseCochainsAtDualEquiv_apply`, from Tau Ceti's
`Module.Basis.toDual_apply_eq_sum`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1.
-/

public section

open Module TauCeti TauCeti.Manifold
open Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (R : Type*) [Ring R]

/-- The **Morse cochains** with coefficients in `R`: the families `c` with `c p` in the orientation
line of the unstable tangent space at each critical point `p` of `f`. -/
abbrev morseCochains : Type _ :=
  (p : criticalPoints 𝓘(ℝ, E) f) → unstableOrientationLine g hf p R

/-- The **Morse cochains of degree `k`**: the families of elements of the orientation lines that
vanish at every critical point whose Morse index is not `k`. -/
noncomputable def morseCochainsAt (k : ℕ) : Submodule R (morseCochains g hf R) :=
  Submodule.pi {p | manifoldMorseIndex 𝓘(ℝ, E) f p ≠ k} fun _ ↦ ⊥

/-- The additive group of the cochains of degree `k`, which is `Submodule.addCommGroup`. It is
stated here for instance search, which does not find the negation and the `ℤ`-action on linear
maps between these submodules without it. -/
noncomputable instance (k : ℕ) : AddCommGroup (morseCochainsAt g hf R k) :=
  Submodule.addCommGroup _

variable {g hf R} in
/-- A family lies in the cochains of degree `k` exactly when it vanishes at the critical points
whose index is not `k`. -/
theorem mem_morseCochainsAt {k : ℕ} {c : morseCochains g hf R} :
    c ∈ morseCochainsAt g hf R k ↔
      ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ k → c p = 0 := by
  simp [morseCochainsAt, Submodule.mem_pi]

variable {g hf R} in
/-- **No cochains above the dimension.** The cochains of degree `k` vanish when `k` is larger than
the dimension of `M`, since every Morse index is at most that dimension. -/
theorem morseCochainsAt_eq_bot_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k) :
    morseCochainsAt g hf R k = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hc ↦ funext fun p ↦
    mem_morseCochainsAt.1 hc p (manifoldMorseIndex_le_finrank.trans_lt hk).ne

variable {g hf R} in
/-- The cochains of degree `k` form a subsingleton when `k` is larger than the dimension of `M`. -/
theorem subsingleton_morseCochainsAt {k : ℕ} (hk : finrank ℝ E < k) :
    Subsingleton (morseCochainsAt g hf R k) := by
  rw [morseCochainsAt_eq_bot_of_finrank_lt hk]
  infer_instance

section Orientations

variable {g hf} (hm : IsMorse 𝓘(ℝ, E) f)
  (o : (p : criticalPoints 𝓘(ℝ, E) f) →
    Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))

/-- **Evaluation at chosen orientations, on all cochains.** For a Morse function `f`, a choice `o`
of an orientation of the unstable tangent space at every critical point identifies the cochains
with the free module on the critical points: a cochain `c` goes to the function whose value at
`p` is `c p` evaluated at `o p`. -/
noncomputable def morseCochainsEquiv :
    morseCochains g hf R ≃ₗ[R] (criticalPoints 𝓘(ℝ, E) f →₀ R) :=
  haveI := hm.finite_criticalPoints.to_subtype
  (LinearEquiv.piCongrRight fun p ↦ (o p).orientationLineEquiv R
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property))).trans
    (Finsupp.linearEquivFunOnFinite R R _).symm

variable {R hm o} in
/-- The value at `p` of the evaluation of `c` at chosen orientations is `c p` evaluated at
`o p`. -/
@[simp]
theorem morseCochainsEquiv_apply (c : morseCochains g hf R) (p : criticalPoints 𝓘(ℝ, E) f) :
    morseCochainsEquiv R hm o c p = (c p : _ → R) (o p) := by
  simp [morseCochainsEquiv]

variable {R hm o} in
/-- The cochain that the inverse of the evaluation at chosen orientations gives takes the values of
`c` at the chosen orientations. -/
@[simp]
theorem morseCochainsEquiv_symm_apply (c : criticalPoints 𝓘(ℝ, E) f →₀ R)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    (((morseCochainsEquiv R hm o).symm c) p : _ → R) (o p) = c p := by
  rw [← morseCochainsEquiv_apply (hm := hm), LinearEquiv.apply_symm_apply]

/-- Evaluation at chosen orientations maps the cochains of degree `k` onto the functions supported
on the critical points of index `k`. -/
private theorem map_morseCochainsEquiv_morseCochainsAt (k : ℕ) :
    (morseCochainsAt g hf R k).map (morseCochainsEquiv R hm o).toLinearMap =
      Finsupp.supported R R
        {p : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f p = k} := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext c
  rw [Submodule.mem_comap, mem_morseCochainsAt, Finsupp.mem_supported']
  refine forall_congr' fun p ↦ imp_congr Iff.rfl ?_
  -- An element of an orientation line vanishes exactly when its value at an orientation does.
  rw [LinearEquiv.coe_toLinearMap, ← morseCochainsEquiv_symm_apply (hm := hm) (o := o) c p]
  exact ⟨fun h ↦ by rw [h, ZeroMemClass.coe_zero, Pi.zero_apply], fun h ↦ orientationLine_ext
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)) (o p)
    (by rw [h, ZeroMemClass.coe_zero, Pi.zero_apply])⟩

/-- **Evaluation at chosen orientations.** For a Morse function `f`, a choice `o` of an orientation
of the unstable tangent space at every critical point identifies the cochains of degree `k` with the
free module on the critical points of index `k`: a cochain `c` goes to the function whose value at
`p` is `c p` evaluated at `o p`. -/
noncomputable def morseCochainsAtEquiv (k : ℕ) :
    morseCochainsAt g hf R k ≃ₗ[R]
      ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ R) :=
  ((morseCochainsEquiv R hm o).ofSubmodules _ _
    (map_morseCochainsEquiv_morseCochainsAt R hm o k)).trans (Finsupp.supportedEquivFinsupp _)

variable {R hm o}

/-- The value at `p` of the evaluation of `c` at chosen orientations is `c p` evaluated at the
chosen orientation of `p`. -/
@[simp]
theorem morseCochainsAtEquiv_apply {k : ℕ} (c : morseCochainsAt g hf R k)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    morseCochainsAtEquiv R hm o k c p = (c.val p.val : _ → R) (o p.val) :=
  morseCochainsEquiv_apply (hm := hm) c.val p.val

/-- The cochain of degree `k` that the inverse of the evaluation at chosen orientations gives takes
the values of `c` at the chosen orientations. -/
@[simp]
theorem morseCochainsAtEquiv_symm_apply {k : ℕ}
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    (((morseCochainsAtEquiv R hm o k).symm c).val p.val : _ → R) (o p.val) = c p := by
  rw [← morseCochainsAtEquiv_apply (hm := hm), LinearEquiv.apply_symm_apply]

/-- The evaluation at chosen orientations of a cochain of degree `k`, extended by zero to all
critical points, is the evaluation of the cochain on all critical points. -/
theorem mapDomain_morseCochainsAtEquiv {k : ℕ} (c : morseCochainsAt g hf R k) :
    (morseCochainsAtEquiv R hm o k c).mapDomain Subtype.val = morseCochainsEquiv R hm o c.val := by
  ext p
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k
  · rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨p, hp⟩,
      morseCochainsAtEquiv_apply, morseCochainsEquiv_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property),
      morseCochainsEquiv_apply, mem_morseCochainsAt.1 c.property p hp, ZeroMemClass.coe_zero,
      Pi.zero_apply]

/-- **Reversing orientations changes the evaluation by a sign reversal**: evaluating at the
orientations reversed at the critical points of `S` negates the coefficients of the points of `S`.
-/
theorem morseCochainsAtEquiv_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f))
    [DecidablePred (· ∈ S)] {k : ℕ} (c : morseCochainsAt g hf R k) :
    morseCochainsAtEquiv R hm (fun p ↦ if p ∈ S then -o p else o p) k c =
      Finsupp.signReversal R
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} | p.val ∈ S}
        (morseCochainsAtEquiv R hm o k c) := by
  ext p
  simp only [Finsupp.signReversal_apply, morseCochainsAtEquiv_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

variable (R hm o) in
/-- The **basis of the cochains of degree `k`** given by chosen orientations: its vector at a
critical point `p` of index `k` is the cochain that takes the value `1` at `o p` and vanishes at
the other critical points. -/
noncomputable def morseCochainsAtBasis (k : ℕ) :
    Basis {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} R
      (morseCochainsAt g hf R k) :=
  .ofRepr (morseCochainsAtEquiv R hm o k)

@[simp]
theorem morseCochainsAtBasis_repr {k : ℕ} :
    (morseCochainsAtBasis R hm o k).repr = morseCochainsAtEquiv R hm o k :=
  (rfl)

/-- The vector of the basis given by chosen orientations at a critical point `p` of index `k` takes
the value `1` at `o p` and vanishes at the other critical points of index `k`. -/
@[simp]
theorem morseCochainsAtBasis_apply {k : ℕ}
    (p q : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    ((morseCochainsAtBasis R hm o k p).val q.val : _ → R) (o q.val) = Finsupp.single p 1 q := by
  rw [← morseCochainsAtEquiv_apply (hm := hm), ← morseCochainsAtBasis_repr, Basis.repr_self]

end Orientations

section Duality

variable {g hf} (R : Type*) [CommRing R] (hm : IsMorse 𝓘(ℝ, E) f)

/-- Some orientation of the unstable tangent space at every critical point of a Morse function. -/
private noncomputable def someOrientation (p : criticalPoints 𝓘(ℝ, E) f) :
    Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) :=
  (Orientation.nonempty_of_card_eq_finrank (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent
    (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property))).some

/-- **The cochains of degree `k` are their own dual.** For a Morse function and a commutative ring
`R`, the isomorphism of the cochains of degree `k` with their dual that sends `a` to the linear form
`b ↦ ∑ p, a p (o p) * b p (o p)`, the sum over the critical points of index `k`, for any choice of
orientations `o` (`morseCochainsAtDualEquiv_apply`). -/
noncomputable def morseCochainsAtDualEquiv (k : ℕ) :
    morseCochainsAt g hf R k ≃ₗ[R] Dual R (morseCochainsAt g hf R k) :=
  haveI := hm.finite_criticalPoints.to_subtype
  by classical exact (morseCochainsAtBasis R hm (someOrientation hm) k).toDualEquiv

variable {R hm}

/-- **The duality in any orientations.** The image of `a` under the duality isomorphism, applied
to `b`, is the sum over the critical points `p` of index `k` of `a p (o p) * b p (o p)`, for every
choice of orientations `o`. -/
theorem morseCochainsAtDualEquiv_apply {k : ℕ}
    (o : (p : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (a b : morseCochainsAt g hf R k) :
    morseCochainsAtDualEquiv R hm k a b =
      ∑ᶠ p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k},
        (a.val p.val : _ → R) (o p.val) * (b.val p.val : _ → R) (o p.val) := by
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} :=
    Fintype.ofFinite _
  classical
  rw [finsum_eq_sum_of_fintype, morseCochainsAtDualEquiv, Basis.toDualEquiv_apply,
    Basis.toDual_apply_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [morseCochainsAtBasis_repr, morseCochainsAtEquiv_apply]
  -- The two orientations of `p` agree up to sign, and the sign appears in both factors.
  rcases (someOrientation hm p.val).eq_or_eq_neg_of_card_eq_finrank (o p.val)
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.val.property)) with h | h <;>
    simp [h]

/-- **The duality sends a generator to its dual basis vector**: in any orientations `o`, the image
of the generator of the critical point `p` is the coordinate function of `p`. -/
theorem morseCochainsAtDualEquiv_morseCochainsAtBasis {k : ℕ}
    (o : (p : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k}) :
    morseCochainsAtDualEquiv R hm k (morseCochainsAtBasis R hm o k p) =
      (morseCochainsAtBasis R hm o k).coord p := by
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} :=
    Fintype.ofFinite _
  ext c
  rw [morseCochainsAtDualEquiv_apply o, Basis.coord_apply, finsum_eq_sum_of_fintype]
  simp_rw [← morseCochainsAtEquiv_apply (hm := hm), ← morseCochainsAtBasis_repr (hm := hm),
    Basis.repr_self, Finsupp.single_apply]
  simp

end Duality

end SymplecticGeometry

end
