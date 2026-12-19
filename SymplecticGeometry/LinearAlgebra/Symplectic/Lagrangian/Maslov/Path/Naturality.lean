/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Maslov.Path.Basic
import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Maslov.Loop
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Fibration
import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov.Pair
import TauCeti.Topology.Homotopy.Path
import SymplecticGeometry.Topology.Homotopy.Path
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Stratum
import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Transverse

/-!
# The Maslov index of paths: naturality, values, homotopy and the reference Lagrangian

Write `ℒ ι` for the space of Lagrangian subspaces of the standard model `(StdSpace ι, ω₀)` and
`μ(γ, V)` for the Robbin–Salamon index `SymplecticGeometry.LagrangianGrassmannian.pathMaslovIndex`
of a path `γ` in `ℒ ι` relative to a Lagrangian `V`.

## Main results

* `pathMaslovIndex_eq_of_homotopy`: a homotopy of paths whose ends move inside the sets where the
  dimension of the intersection with `V` is constant does not change `μ(·, V)`.
  This is one direction of [RobbinSalamon1993], Theorem 2.4.
* `pathMaslovIndex_smul`: **naturality**, `μ(Ψ γ, Ψ V) = μ(γ, V)` for every symplectic matrix
  `Ψ`.
* `pathMaslovIndex_add_half_sub_mem`: **the values property**, `μ(γ, V)` is congruent modulo `ℤ`
  to half the change of `dim (γ t ∩ V)` between the ends; so `2 μ(γ, V)` is an integer
  (`two_mul_pathMaslovIndex_mem`).
* `pathMaslovIndex_eq_iff_homotopic`: two paths with the same ends are homotopic with fixed ends
  exactly when they have the same index, relative to any Lagrangian.
* `pathMaslovIndex_eq_and_finrank_eq_iff_homotopicWith`: **stratum homotopy**, two paths, with
  ends that need not agree, are homotopic through paths whose ends stay in the strata of their
  ends exactly when they have the same index and the same dimensions of intersection with `V`
  at their ends ([RobbinSalamon1993], Theorem 2.4).
* `pathMaslovIndex_sub_pathMaslovIndex`: the difference `μ(γ, V') - μ(γ, V)` depends only on the
  ends of `γ` (it is the Hörmander index of the four Lagrangians). Of [RobbinSalamon1993],
  Theorem 3.5, only this independence of the path, part (1), is proved: the library defines no
  Hörmander index as a function of four Lagrangians, and proves neither its antisymmetry under
  exchanging the two pairs, part (2), nor its formula for graphs, part (3) (see `ERRATA.md`).

## Implementation notes

Naturality is Tau Ceti's symplectic invariance of the index of a pair of paths of unitary
frames, `Matrix.UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin`. Frame `V` by a
unitary matrix `W` and lift `γ` to a path `δ` of unitary frames. Then `μ(γ, V)` is the pair index
of `δ` and the constant path at `W` (`pathMaslovIndex_unitaryFrame_eq_pairMaslovIndex`), and Tau
Ceti's `TauCeti.GLSymplectic.imageUnitaryFrame Ψ` carries both paths to frames of their images
under `Ψ` (`unitaryFrame_imageUnitaryFrame`), whose pair index is `μ(Ψ γ, Ψ V)`.

The proof of `pathMaslovIndex_eq_of_homotopy` adapts Tau Ceti's proof of
`TauCeti.GLSymplectic.conleyZehnderIndex_map_conj`: a square packaged as a homotopy, the square
lemma, catenation, and the zero axiom on both edges.

The converse half of `pathMaslovIndex_eq_and_finrank_eq_iff_homotopicWith` follows the proof in
[RobbinSalamon1993], §4: the ends of the first path are moved
along paths inside their strata, which are path connected
(`isPathConnected_setOfPred_finrank_inf_eq_iff`), onto the ends of the second path
(`Path.homotopicWith_symm_trans_trans`); by the zero axiom the moved path keeps its index, and
the homotopy classification with fixed ends concludes.

The values property compares the formula of `μ` with Tau Ceti's
`Matrix.det_eq_neg_one_pow_mul_exp_spectralAngleSum`, in which the multiplicity of the eigenvalue
`1` of the Souriau map is the dimension of the intersection with `{y = 0}`
(`rootMultiplicity_one_charpoly_souriau`). This angle-and-determinant calculation follows the one
in Tau Ceti's `Matrix.UnitaryGroup.maslovIndex_eq_zero_of_rootMultiplicity_eq`.

## References

* [J. Robbin, D. Salamon, *The Maslov index for paths*][RobbinSalamon1993], §2 (Theorems 2.3
  and 2.4) and §3 (Theorem 3.5).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti
open scoped unitInterval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

/-! ### Homotopies with moving ends -/

/-- **Homotopy invariance with moving ends.** Let `F` be a homotopy from the path `γ₀` to the path
`γ₁` whose ends `F (s, 0)` and `F (s, 1)` move inside the sets where the dimension of the
intersection with `V` is constant. Then `γ₀` and `γ₁` have the same index relative to `V`. -/
theorem pathMaslovIndex_eq_of_homotopy {Λ₀ Λ₁ Λ₀' Λ₁' : ℒ ι} (γ₀ : Path Λ₀ Λ₁)
    (γ₁ : Path Λ₀' Λ₁') (V : ℒ ι) (F : C(I × I, ℒ ι)) (h₀ : ∀ t, F (0, t) = γ₀ t)
    (h₁ : ∀ t, F (1, t) = γ₁ t) {k k' : ℕ}
    (hF₀ : ∀ s, Module.finrank ℝ
      ↥((F (s, 0) : Submodule ℝ (StdSpace ι)) ⊓ (V : Submodule ℝ (StdSpace ι))) = k)
    (hF₁ : ∀ s, Module.finrank ℝ
      ↥((F (s, 1) : Submodule ℝ (StdSpace ι)) ⊓ (V : Submodule ℝ (StdSpace ι))) = k') :
    pathMaslovIndex γ₀ V = pathMaslovIndex γ₁ V := by
  let H : ContinuousMap.Homotopy γ₀.toContinuousMap γ₁.toContinuousMap :=
    { toContinuousMap := F
      map_zero_left := h₀
      map_one_left := h₁ }
  have h := pathMaslovIndex_eq_of_homotopic (Path.Homotopic.map_trans_evalAt H Path.id) V
  rw [pathMaslovIndex_trans, pathMaslovIndex_trans,
    pathMaslovIndex_eq_zero_of_finrank_eq (H.evalAt 0) V (k := k) hF₀,
    pathMaslovIndex_eq_zero_of_finrank_eq (H.evalAt 1) V (k := k') hF₁, add_zero,
    zero_add] at h
  refine ((pathMaslovIndex_congr γ₀ _ (fun t ↦ ?_) V).trans h).trans
    (pathMaslovIndex_congr _ γ₁ (fun t ↦ ?_) V) <;> simp

/-! ### Naturality -/

/-- **Naturality.** A symplectic matrix `Ψ` does not change the index when it moves both the path
and the reference Lagrangian: `μ(Ψ γ, Ψ V) = μ(γ, V)`. -/
theorem pathMaslovIndex_smul (Ψ : GLSymplectic ι ℝ) {Λ Λ' : ℒ ι} (γ : Path Λ Λ') (V : ℒ ι) :
    pathMaslovIndex (γ.map (continuous_const_smul Ψ)) (Ψ • V) = pathMaslovIndex γ V := by
  obtain ⟨W, rfl⟩ := unitaryFrame_surjective V
  obtain ⟨U, hU⟩ := unitaryFrame_surjective Λ
  obtain ⟨U', δ, hδ⟩ := exists_path_lift_unitaryFrame γ hU
  let δ' := ((Path.refl Ψ).prod δ).map GLSymplectic.continuous_imageUnitaryFrame
  rw [← unitaryFrame_imageUnitaryFrame,
    pathMaslovIndex_unitaryFrame_eq_pairMaslovIndex _ δ' (fun t ↦ by
      simp [δ', hδ]),
    pathMaslovIndex_unitaryFrame_eq_pairMaslovIndex γ δ hδ]
  exact UnitaryGroup.pairMaslovIndex_eq_of_realImage_eq_map_realCoordLin (Path.refl Ψ) δ
    (Path.refl W) δ' (Path.refl _) (fun t ↦ by simp [δ']) (fun t ↦ by simp)

/-! ### The values property -/

/-- The values property relative to `{y = 0}`, read off Souriau's formula. -/
private theorem pathMaslovIndex_horizontal_sub_half_sub_mem {Λ Λ' : ℒ ι} (γ : Path Λ Λ') :
    pathMaslovIndex γ (horizontal ι) -
        ((Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) : ℝ) -
          Module.finrank ℝ ↥((Λ' : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι)) / 2 ∈
      Set.range (Int.cast : ℤ → ℝ) := by
  set n := Fintype.card ι
  -- `det (W Λ) = (-1) ^ (n - k) e^{2πi s(W Λ)}`, where `k = dim (Λ ∩ {y = 0})`.
  have hdet (Λ₀ : ℒ ι) :
      ((souriau Λ₀ : Matrix ι ι ℂ).det : ℂ) =
        Complex.exp (((Real.pi * (n - Module.finrank ℝ
          ↥((Λ₀ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) : ℝ) +
            2 * Real.pi * spectralAngleSum (souriau Λ₀ : Matrix ι ι ℂ) : ℝ) : ℂ) *
          Complex.I) := by
    have hle : (souriau Λ₀ : Matrix ι ι ℂ).charpoly.rootMultiplicity 1 ≤ n :=
      (Polynomial.count_roots _).symm.le.trans ((Multiset.count_le_card _ _).trans
        ((Polynomial.card_roots' _).trans (charpoly_natDegree_eq_dim _).le))
    rw [det_eq_neg_one_pow_mul_exp_spectralAngleSum (souriau Λ₀).property,
      ← rootMultiplicity_one_charpoly_souriau, ← Nat.cast_sub hle, ← Complex.exp_pi_mul_I,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- `e^{iθ} det (W Λ) = det (W Λ')` for the angle `θ` swept by the Maslov phase.
  have hθ : Complex.exp (Circle.angleChange (γ.map continuous_maslovPhase) * Complex.I) *
      (souriau Λ : Matrix ι ι ℂ).det = (souriau Λ' : Matrix ι ι ℂ).det := by
    have h := congrArg ((↑) : Circle → ℂ) (Circle.exp_angleChange (γ.map continuous_maslovPhase))
    have hρ (Λ₀ : ℒ ι) : (maslovPhase Λ₀ : ℂ) = (souriau Λ₀ : Matrix ι ι ℂ).det := by
      rw [maslovPhase_def, UnitaryGroup.coe_detCircle]
    rw [Circle.coe_exp, Circle.coe_div, hρ, hρ] at h
    rw [h, div_mul_cancel₀ _ (hρ Λ ▸ Circle.coe_ne_zero _)]
  rw [hdet, hdet, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hθ
  obtain ⟨m, hm⟩ := hθ
  have hm' := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat] at hm'
  refine ⟨m, ?_⟩
  rw [pathMaslovIndex_horizontal, eq_comm, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    div_eq_iff (by positivity)]
  linear_combination hm'

/-- **The values property.** The index of a path `γ` from `Λ` to `Λ'` relative to `V`, plus half
the change `dim (Λ ∩ V) - dim (Λ' ∩ V)`, is an integer. -/
theorem pathMaslovIndex_add_half_sub_mem {Λ Λ' : ℒ ι} (γ : Path Λ Λ') (V : ℒ ι) :
    pathMaslovIndex γ V +
        ((Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ V) : ℝ) -
          Module.finrank ℝ ↥((Λ' : Submodule ℝ (StdSpace ι)) ⊓ V)) / 2 ∈
      Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨U, rfl⟩ := unitaryFrame_surjective V
  obtain ⟨m, hm⟩ := pathMaslovIndex_horizontal_sub_half_sub_mem
    (γ.map (continuous_const_smul U⁻¹))
  refine ⟨m + Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ unitaryFrame U) -
    Module.finrank ℝ ↥((Λ' : Submodule ℝ (StdSpace ι)) ⊓ unitaryFrame U), ?_⟩
  rw [pathMaslovIndex_unitaryFrame, finrank_inf_unitaryFrame Λ, finrank_inf_unitaryFrame Λ']
  push_cast
  linear_combination hm

/-- Twice the index of a path is an integer. -/
theorem two_mul_pathMaslovIndex_mem {Λ Λ' : ℒ ι} (γ : Path Λ Λ') (V : ℒ ι) :
    2 * pathMaslovIndex γ V ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨m, hm⟩ := pathMaslovIndex_add_half_sub_mem γ V
  refine ⟨2 * m - Module.finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ V) +
    Module.finrank ℝ ↥((Λ' : Submodule ℝ (StdSpace ι)) ⊓ V), ?_⟩
  push_cast
  linear_combination 2 * hm

/-! ### Homotopy and the reference Lagrangian -/

/-- **Homotopy classification of paths.** Two paths of Lagrangians with the same ends are homotopic
with fixed ends exactly when they have the same index relative to `V`, whatever `V` is. -/
theorem pathMaslovIndex_eq_iff_homotopic {Λ Λ' : ℒ ι} {γ γ' : Path Λ Λ'} (V : ℒ ι) :
    pathMaslovIndex γ V = pathMaslovIndex γ' V ↔ γ.Homotopic γ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ pathMaslovIndex_eq_of_homotopic h V⟩
  have hloop : maslovIndex (γ.trans γ'.symm) = maslovIndex (γ'.trans γ'.symm) := by
    have h₁ := pathMaslovIndex_eq_maslovIndex (γ.trans γ'.symm) V
    have h₂ := pathMaslovIndex_eq_maslovIndex (γ'.trans γ'.symm) V
    rw [pathMaslovIndex_trans, pathMaslovIndex_symm, h] at h₁
    rw [pathMaslovIndex_trans, pathMaslovIndex_symm] at h₂
    exact_mod_cast h₁.symm.trans h₂
  exact Path.Homotopic.trans_right_cancel (maslovIndex_eq_iff_homotopic.1 hloop)

/-- **Classification up to stratum homotopy.** Let `γ` be a path from `Λ₀` to `Λ₁` and `γ'` a path
from `Λ₀'` to `Λ₁'`, with ends that need not agree. Then `γ` and `γ'` have the same index relative
to `V`, and `dim (Λ₀' ∩ V) = dim (Λ₀ ∩ V)`, `dim (Λ₁' ∩ V) = dim (Λ₁ ∩ V)`, exactly when they are
homotopic through paths `p` with `dim (p 0 ∩ V) = dim (Λ₀ ∩ V)` and
`dim (p 1 ∩ V) = dim (Λ₁ ∩ V)`, that is, through paths whose ends stay in the strata of `γ`'s
ends. This is [RobbinSalamon1993], Theorem 2.4, without its values relation, which is
`pathMaslovIndex_add_half_sub_mem`. -/
theorem pathMaslovIndex_eq_and_finrank_eq_iff_homotopicWith {Λ₀ Λ₁ Λ₀' Λ₁' : ℒ ι}
    (γ : Path Λ₀ Λ₁) (γ' : Path Λ₀' Λ₁') (V : ℒ ι) :
    (pathMaslovIndex γ V = pathMaslovIndex γ' V ∧
        Module.finrank ℝ ↥((Λ₀' : Submodule ℝ (StdSpace ι)) ⊓ V) =
          Module.finrank ℝ ↥((Λ₀ : Submodule ℝ (StdSpace ι)) ⊓ V) ∧
        Module.finrank ℝ ↥((Λ₁' : Submodule ℝ (StdSpace ι)) ⊓ V) =
          Module.finrank ℝ ↥((Λ₁ : Submodule ℝ (StdSpace ι)) ⊓ V)) ↔
      γ.toContinuousMap.HomotopicWith γ'.toContinuousMap fun p ↦
        Module.finrank ℝ ↥((p 0 : Submodule ℝ (StdSpace ι)) ⊓ V) =
            Module.finrank ℝ ↥((Λ₀ : Submodule ℝ (StdSpace ι)) ⊓ V) ∧
          Module.finrank ℝ ↥((p 1 : Submodule ℝ (StdSpace ι)) ⊓ V) =
            Module.finrank ℝ ↥((Λ₁ : Submodule ℝ (StdSpace ι)) ⊓ V) := by
  constructor
  · rintro ⟨hμ, h₀, h₁⟩
    -- Move the ends of `γ` onto those of `γ'` inside their strata, which are path connected.
    have hstratum (Λ : ℒ ι) :=
      (isPathConnected_setOfPred_finrank_inf_eq_iff V).2 (finrank_inf_le Λ V)
    obtain ⟨α, hα⟩ := (hstratum Λ₀).joinedIn Λ₀ rfl Λ₀' h₀
    obtain ⟨β, hβ⟩ := (hstratum Λ₁).joinedIn Λ₁ rfl Λ₁' h₁
    -- The moved path keeps its index, by the zero axiom on `α` and `β`.
    have hμ' : pathMaslovIndex (α.symm.trans (γ.trans β)) V = pathMaslovIndex γ' V := by
      rw [pathMaslovIndex_trans, pathMaslovIndex_trans, pathMaslovIndex_symm,
        pathMaslovIndex_eq_zero_of_finrank_eq α V hα,
        pathMaslovIndex_eq_zero_of_finrank_eq β V hβ, hμ]
      ring
    exact (Path.homotopicWith_symm_trans_trans γ hα hβ).trans
      (((pathMaslovIndex_eq_iff_homotopic V).1 hμ').homotopicWith_mem h₀ h₁)
  · rintro ⟨F⟩
    have hF (s t : I) : F.curry s t = F (s, t) := F.curry_apply s t
    refine ⟨pathMaslovIndex_eq_of_homotopy γ γ' V F.toContinuousMap F.apply_zero F.apply_one
      (fun s ↦ hF s 0 ▸ (F.prop s).1) (fun s ↦ hF s 1 ▸ (F.prop s).2), ?_, ?_⟩
    · have h := (F.prop 1).1
      rwa [hF, F.apply_one, Path.coe_toContinuousMap, γ'.source] at h
    · have h := (F.prop 1).2
      rwa [hF, F.apply_one, Path.coe_toContinuousMap, γ'.target] at h

/-- **The difference of the indices relative to two Lagrangians depends only on the ends.** For two
paths `γ`, `γ'` from `Λ` to `Λ'` and two Lagrangians `V`, `V'`,
`μ(γ, V') - μ(γ, V) = μ(γ', V') - μ(γ', V)`. This is only part (1) of
[RobbinSalamon1993], Theorem 3.5; its parts (2) and (3), the antisymmetry of the Hörmander index
and its formula for graphs, are not proved. -/
theorem pathMaslovIndex_sub_pathMaslovIndex {Λ Λ' : ℒ ι} (γ γ' : Path Λ Λ') (V V' : ℒ ι) :
    pathMaslovIndex γ V' - pathMaslovIndex γ V = pathMaslovIndex γ' V' - pathMaslovIndex γ' V := by
  have h := (pathMaslovIndex_eq_maslovIndex (γ.trans γ'.symm) V).trans
    (pathMaslovIndex_eq_maslovIndex (γ.trans γ'.symm) V').symm
  simp only [pathMaslovIndex_trans, pathMaslovIndex_symm] at h
  linarith

end LagrangianGrassmannian

end SymplecticGeometry

end
