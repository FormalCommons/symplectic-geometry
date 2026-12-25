/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Attachment
import TauCeti.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Algebra.Order.Field

/-!
# Attachment of the levels of a bubble tree, for data at converging parameters

Let `uₙ` solve the Floer equation in a closed manifold for data `J_{pₙ}`, `K_{s,pₙ}`, `K_{t,pₙ}`
at parameters `pₙ` in a compact window `C`, under the uniform hypotheses
`IsNondegenerate.IsUniformFloerData` over `C × D` for a compact set `D` of the domain. A level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of rescalings of the `uₙ` (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`) has composed centres `cₙ = sₙ + εₙ s'ₙ`, composed scales
`κₙ = εₙ ε'ₙ` and sphere `v`; a second level at a point `z`, of the rescalings at `cₙ` by `κₙ`,
has centres `s''ₙ`, scales `ε''ₙ`, sphere `v''` and limit `q''` at infinity. This file shows that
the second level is attached to the first at `z`, `v z = q''`, under small energy on the neck
between them, with a threshold that depends only on the data over `C × D`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.tendsto_const_mul_mul_scale_div`, `IsBubbleLevel.tendsto_comp_smul_cocompact` and
  `IsBubbleLevel.eventually_tendsto_comp_smul`: a level read at `k` times its composed scale:
  for `k > 0`, that scale is small against the outer scale; for `k ≠ 0`, the sphere
  `w ↦ v (k w)` tends to the limit of the level at infinity, and the rescalings converge to it
  near infinity;
* `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`: for data at
  parameters in `C`, a level at `z` of the rescalings at centres `c'ₙ` by scales `κₙ` has its limit
  at infinity as the limit at `z` of any map to which these rescalings converge off `z`, under
  the soft-rescaling hypotheses on the neck about `c'ₙ + κₙ s''ₙ`, for a scale `k κₙ ε''ₙ` with any
  constant `k > 0`;
* `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one`: the case of
  `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric` for the identity
  rescaling (centres `0`, scales `1`) as outer rescaling and `k = 8`, under the root-neck bounds
  whose annulus starts at `2 ε'ₙ`, with the annulus in the domain derived from the convergence of
  the centres;
* `IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`: the attachment of a level
  to its parent for data at parameters in `C`, under these hypotheses about the composed centres
  `σₙ = cₙ + κₙ s''ₙ` of the child;
* `IsAttachedChild`: at a bubbling point `z` of a level, every child level at `z` whose unit disc
  keeps all but at most `η` of the mass `m' z` is attached to the level at `z`;
* `IsAttachedBubbleTree`: a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) with this condition
  at every level and every bubbling point, the instance of
  `TauCeti.SmoothTwoForm.IsBubbleTreeWith` for `IsAttachedChild`;
  `IsBubbleTreeWith.isBubbleTree` forgets the attachment;
* `IsNondegenerate.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric`: a level whose
  root is an `IsConvergentRoot` is attached to its children at a point where the neck below it
  has the bounds of `IsSmallNeck`, with threshold `δ' ≤ δ`;
* `IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric`: a
  bubble tree with neck energy below a threshold `δ' ≤ δ` (`IsBubbleTreeNeck`,
  `SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`) of
  solutions for the data at parameters in `C` on an open neighbourhood in `D` of the limit of its
  root is an `IsAttachedBubbleTree`;
* `IsNondegenerate.exists_pos_forall_isAttachedChild_parametric`: for solutions at parameters
  `pₙ → p₀` with integrable energy densities on an open `Ω ⊆ D`, and every mass gap below a
  threshold that depends only on the data and `J₀`, every level whose root is an
  `IsConvergentRoot c₀`, `c₀ ∈ Ω`, is attached to its children at each of its bubbling points,
  without a given tree or given neck bounds;
* `BubbleTreeSpheres.sphere_infty_eq_of_parent_eq_some`: in a `BubbleTreeSpheres`, the sphere of
  a level at `∞` is the sphere of its parent at the point where the level is found, if the parent
  is attached to its children there and the level keeps its mass up to the gap;
* `BubbleTreeSpheres.isAttached_sphere`: so the spheres of a `BubbleTreeSpheres` that is
  `BubbleTreeLevels.IsBalanced` are attached when every level is attached to its children at each
  of its bubbling points;
* `IsNondegenerate.exists_pos_forall_isAttached_sphere_parametric`: so the spheres of a
  `BubbleTreeSpheres` for the property `IsConvergentRoot c₀` that is `BubbleTreeLevels.IsBalanced`
  with a mass gap below that threshold are attached
  (`SymplecticGeometry.Floer.BubbleLevelTree.IsAttached`).

In the namespace `SymplecticGeometry`:

* `exists_pos_neck_zero_one_of_root_neck`: the bounds on a root neck whose annulus starts at
  `2 ε'ₙ` are the bounds on the neck of a level of the rescalings at centres `0` by scales `1`,
  for the scale `8 ε'ₙ` and some neck radius `ρ > 0`.

## Proof

`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric` and
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric` adapt the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel` (in
`TauCeti/Geometry/Symplectic/Floer/Rescaling/Tree/Attachment.lean`), which is the case of data
that do not depend on `n` and `k = 1`. The former reads the level in the form of the library's
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Attachment.lean`), in place of Tau
Ceti's `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`: the bubble is
the level at `c'ₙ + κₙ s''ₙ` by `k κₙ ε''ₙ`, converging near infinity to `w ↦ v''(k w)`, as the
three `IsBubbleLevel` lemmas above say; the ratio of the scales comes from Tau Ceti's
`TauCeti.tendsto_mul_nhdsGT_zero`, and the homothety by `k` is proper
(`Complex.tendsto_equivRealProdCLM_smul_cocompact`).
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one` takes its hypotheses
from `SymplecticGeometry.exists_pos_neck_zero_one_of_root_neck`, which chooses `ρ` so small that the
annuli of radius at most `2 ρ` about the centres eventually lie in `U`
(`Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem`).
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric` applies
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric` with the parent at
`cₙ` by `κₙ` as outer rescaling, which converges off `Z` to `v`; since `v` is continuous at
`z`, its limit there is `v z`.

The constant `k` is there for the trees of `IsBubbleTreeNeck`, whose annulus bound starts at
`2 κₙ ε''ₙ`, that is at a quarter of the child scale `8 κₙ ε''ₙ`, and for the root-neck bounds of
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one`, whose annulus starts
at `2 ε'ₙ`. The attachment at one level from the bounds of `IsSmallNeck` applies
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric` with `k = 8` to every child
level whose unit disc keeps the mass up to `η`. At a level whose root is an
`IsConvergentRoot c₀`, the composed scales tend to `0` and the composed centres to `c₀`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`), so the necks
eventually lie in the neighbourhood of `c₀` on which the maps are solutions
(`Complex.eventually_forall_norm_sub_le_mem`). The tree theorem applies this at each level of
the tree (`IsBubbleTreeWith.imp_of_imp`); the unit condition of a child tree is the condition on
its top level. The theorem for every level instead proves the bounds of `IsSmallNeck` at the
level, by `IsBubbleRootProperty.isSmallNeck`, as the proof of
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric` does. In a balanced
`BubbleTreeSpheres`, a level is a child level of its parent whose unit disc keeps the mass of
its point up to `η`, by the field `unit` of `BubbleTreeLevels.IsBalanced`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*][ParkerWolfson1993]
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold OnePoint

open SymplecticGeometry (IsConvergentRoot)

namespace TauCeti.SmoothTwoForm

section Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ}

/-- **A child level attached to its parent.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a
level of a bubble tree with mass gap `η`, and `z` one of its bubbling points. Every child level at
`z`, of the rescalings at the composed centres `sₙ + εₙ s'ₙ` by the composed scales `εₙ ε'ₙ`, whose
unit disc carries an energy `a''` with `m' z ≤ a'' + η`, has limit `q''` at infinity equal to the
value `v z` of the parent at `z`. -/
def IsAttachedChild (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M)
    (s : ℕ → ℝ × ℝ) (ε ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (v : ℝ × ℝ → M) (m' : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : Prop :=
  ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
    ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'' → m' z ≤ a'' + η → v z = q''

/-- The definition of `IsAttachedChild`. -/
theorem isAttachedChild_def {η : ℝ} {ε' : ℕ → ℝ} {s' : ℕ → ℝ × ℝ} {v : ℝ × ℝ → M}
    {m' : ℝ × ℝ → ℝ} {z : ℝ × ℝ} :
    IsAttachedChild ω Ks Kt J₀ e η u s ε ε' s' v m' z ↔
      ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
        ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
        IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
          Z'' v'' q'' m'' a'' → m' z ≤ a'' + η → v z = q'' :=
  Iff.rfl

/-- **A bubble tree whose levels are attached.** A bubble tree with mass gap `η`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) in which, at every level and every bubbling point `z` of it,
every child level at `z` whose unit disc keeps the mass `m' z` up to `η` is attached to the level
(`IsAttachedChild`): the instance of `TauCeti.SmoothTwoForm.IsBubbleTreeWith` for
`IsAttachedChild`. The top level of the child tree at `z` is such a child level, by the unit
condition of that tree, so every parent/child pair of the tree is attached.
`IsBubbleTreeWith.isBubbleTree` forgets the attachment. -/
abbrev IsAttachedBubbleTree (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop :=
  IsBubbleTreeWith ω Ks Kt J₀ e η u (IsAttachedChild ω Ks Kt J₀ e η u)

/-- **The sphere of a level is attached to the sphere of its parent.** Let `T` be a
`BubbleTreeSpheres` for a property `P` of the roots, and let `a` and `b` be levels with
`T.parent a = some b`. Suppose that `b` is attached, for the mass gap `η`, to its children at the
point `T.w a` at which `a` is found (`IsAttachedChild`), and that the normalisation of `a` keeps
its mass up to `η`, as the field `unit` of `BubbleTreeLevels.IsBalanced` gives. Then the sphere of
`a` at `∞` is the sphere of `b` at `T.w a`, read in the complex coordinate.

The level `a` is a child level of `b` at `T.w a`, whose unit disc keeps the mass of `T.w a` up to
`η`. -/
theorem BubbleTreeSpheres.sphere_infty_eq_of_parent_eq_some
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m η : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) {a b : T.ι} (hab : T.parent a = some b)
    (hatt : IsAttachedChild ω Ks Kt J₀ e η u (T.s b) (T.ε b) (T.ε' b) (T.s' b) (T.v b) (T.m' b)
      (T.w a))
    (hunit : T.mass a ≤ T.a a + η) :
    T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a)) := by
  have hl := T.isBubbleLevel a
  rw [T.s_eq_of_parent_eq_some hab, T.ε_eq_of_parent_eq_some hab] at hl
  rw [T.sphere_infty, T.sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
  refine (isAttachedChild_def.1 hatt hl ?_).symm
  rwa [← T.mass_eq_of_parent_eq_some hab]

/-- **The spheres of a balanced family of levels are attached, if every level is attached to its
children.** Let `T` be a `BubbleTreeSpheres` for a property `P` of the roots that is
`BubbleTreeLevels.IsBalanced` for the mass gap `η`, and suppose that every level `b` of `T` is
attached, for `η`, to its children at each of its bubbling points (`IsAttachedChild`). Then the
spheres of `T` are attached (`SymplecticGeometry.Floer.BubbleLevelTree.IsAttached`): for levels
`a` and `b` with `T.parent a = some b`, the sphere of `a` at `∞` is the sphere of `b` at the point
`T.w a`, read in the complex coordinate.

This is `BubbleTreeSpheres.sphere_infty_eq_of_parent_eq_some` at every parent/child pair, with the
unit condition of `BubbleTreeLevels.IsBalanced`. -/
theorem BubbleTreeSpheres.isAttached_sphere
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {m η : ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (hT : T.IsBalanced η)
    (hatt : ∀ b, ∀ z ∈ T.Z b,
      IsAttachedChild ω Ks Kt J₀ e η u (T.s b) (T.ε b) (T.ε' b) (T.s' b) (T.v b) (T.m' b) z) :
    T.IsAttached T.sphere :=
  SymplecticGeometry.Floer.BubbleLevelTree.isAttached_iff.2 fun a b hab ↦
    T.sphere_infty_eq_of_parent_eq_some hab (hatt b _ (T.mapsTo_w b hab)) (hT.unit a).2

section Scale

variable {ε' : ℕ → ℝ} {s' : ℕ → ℝ × ℝ} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M}
  {m' : ℝ × ℝ → ℝ} {a k : ℝ}

/-- **The scale of a level against the outer scale.** For a level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the rescalings at centres `sₙ` by eventually
positive scales `εₙ`, and `k > 0`, the ratio `k (εₙ ε'ₙ) / εₙ` of `k` times the composed scale to
the outer scale tends to `0⁺`. -/
theorem IsBubbleLevel.tendsto_const_mul_mul_scale_div
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hk : 0 < k) :
    Tendsto (fun n ↦ k * (ε n * ε' n) / ε n) atTop (𝓝[>] 0) :=
  (TauCeti.tendsto_mul_nhdsGT_zero (.of_forall fun _ ↦ hk) tendsto_const_nhds
    h.tendsto_scale).congr' (hε.mono fun n hn ↦ by rw [eq_div_iff hn.ne']; ring)

/-- **The sphere of a level, rescaled, at infinity.** For a level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` and `k ≠ 0`, the map `w ↦ v (k w)`, read in the
complex coordinate `w`, tends to the limit `q` of the level at infinity. -/
theorem IsBubbleLevel.tendsto_comp_smul_cocompact
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hk : k ≠ 0) :
    Tendsto (fun w : ℂ ↦ v (equivRealProdCLM (k • w))) (cocompact ℂ) (𝓝 q) :=
  h.tendsto_cocompact.comp (Complex.tendsto_equivRealProdCLM_smul_cocompact hk)

/-- **A level read at a multiple of its scale.** For a level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` and `k ≠ 0`, at every point `w` of `ℂ` outside a
compact set, the rescalings of the `uₙ` at the composed centres `sₙ + εₙ s'ₙ` by `k` times the
composed scales `εₙ ε'ₙ` converge at `w`, through `e`, to `v (k w)`. -/
theorem IsBubbleLevel.eventually_tendsto_comp_smul
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hk : k ≠ 0) :
    ∀ᶠ w in cocompact ℂ, Tendsto (fun n ↦ e (u n (equivRealProdCLM
      (equivRealProdCLM.symm (s n + ε n • s' n) + (k * (ε n * ε' n)) • w)))) atTop
      (𝓝 (e (v (equivRealProdCLM (k • w))))) := by
  filter_upwards [Complex.tendsto_equivRealProdCLM_smul_cocompact hk
    Z.finite_toSet.isCompact.compl_mem_cocompact] with w hw
  refine (h.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
  simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  ring_nf

end Scale

end Tree

/-- **The bounds of a root neck, read at centres `0` and scales `1`.** Let `gₙ` be functions on
`ℝ × ℝ`, such as the energy densities of maps `uₙ`, let centres `s'ₙ` tend to `z`, let `U` be a
neighbourhood of `z` and let `δ ≤ δ₀`. Suppose that, for the annuli of `ℂ` about `s'ₙ` and the
integrals of `gₙ` over them, read in the complex coordinate `w`, the outer collars
`r / 2 ≤ |w - s'ₙ| ≤ 3 r / 2` (for small `r > 0`) and the inner collars
`R ε'ₙ / 2 ≤ |w - s'ₙ| ≤ 3 R ε'ₙ / 2` (for large `R`) eventually carry arbitrarily little, and
that for small `ρ > 0` the annuli `2 ε'ₙ ≤ |w - s'ₙ| ≤ 2 ρ` eventually carry less than `δ`. Then
there is `ρ > 0` such that these are the bounds on the neck about `0 + 1 • s'ₙ` of a level of
the rescalings at centres `0` by scales `1`, for the scale `8 (1 ε'ₙ)`: the annulus
`8 (1 ε'ₙ) / 4 ≤ |w - s'ₙ| ≤ 2 ρ 1` eventually lies in `U` and carries less than `δ₀`, and the
inner collars at the radii `R 8 (1 ε'ₙ)` and the outer collars at the radii `r 1` eventually carry
arbitrarily little. -/
theorem _root_.SymplecticGeometry.exists_pos_neck_zero_one_of_root_neck
    {g : ℕ → ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {z : ℝ × ℝ} {ε' : ℕ → ℝ} {s' : ℕ → ℝ × ℝ}
    {δ δ₀ : ℝ} (hs' : Tendsto s' atTop (𝓝 z)) (hU : U ∈ 𝓝 z) (hδ : δ ≤ δ₀)
    (hout : ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * r / 2}, g n (equivRealProdCLM w) < η)
    (hann : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | 2 * ε' n ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 2 * ρ}, g n (equivRealProdCLM w) < δ)
    (hin : ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * ε' n / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * (R * ε' n) / 2},
        g n (equivRealProdCLM w) < η) :
    ∃ ρ > 0,
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (1 * ε' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ≤ 2 * (ρ * 1)},
        equivRealProdCLM w ∈ U) ∧
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | 8 * (1 * ε' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ≤ 2 * (ρ * 1)},
        g n (equivRealProdCLM w) < δ₀) ∧
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (8 * (1 * ε' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ≤ 3 * (R * (8 * (1 * ε' n))) / 2},
          g n (equivRealProdCLM w) < η) ∧
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * 1 / 2 ≤
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (0 + (1 : ℝ) • s' n)‖ ≤ 3 * (r * 1) / 2},
          g n (equivRealProdCLM w) < η) := by
  -- The neck radius `ρ`, so small that the annuli of radius at most `2 ρ` eventually lie in `U`.
  obtain ⟨ρ, hρE, hρ, hρU⟩ := (hann.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsGT_zero_mul_left two_pos
      (Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem hs' hU)))).exists
  simp only [zero_add, one_smul, one_mul, mul_one]
  refine ⟨ρ, hρ, ?_, ?_, fun η hη ↦ ?_, hout⟩
  · filter_upwards [hρU] with n hn w hw
    exact hn w hw.2
  · filter_upwards [hρE] with n hn
    rw [show 8 * ε' n / 4 = 2 * ε' n by ring]
    exact hn.trans_le hδ
  · filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hin η hη)] with R hR
    simpa only [fun x : ℝ ↦ show R * (8 * x) = 8 * R * x by ring, id] using hR


variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **A level of rescalings at given centres and scales is attached to an outer limit at its
bubbling point, for data at parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric`,
there is `δ > 0` with the following property. Let `uₙ` be eventually `C³` solutions on open sets
`Ωₙ ⊆ D` of the Floer equation for the data at parameters `pₙ`, eventually in `C`, let `c'ₙ` be
outer centres and `κₙ` eventually positive outer scales, and let a level at a point `z` of the
rescalings `w ↦ uₙ(c'ₙ + κₙ w)` have centres `s''ₙ`, scales `ε''ₙ` and sphere `v''` with limit
`q''` at infinity; write `σₙ = c'ₙ + κₙ s''ₙ`. Let `k > 0` and `ρ > 0`. Suppose that the
annulus `k κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ`, read in the complex coordinate `w`, eventually lies
in `Ωₙ` and carries energy less than `δ`, that the inner collars about `σₙ` at the radii
`R k κₙ ε''ₙ` and the outer collars at the radii `r κₙ` eventually carry small energy, as in
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`, and that the rescalings
converge through `e` to a map `f` at every point other than `z` near `z`. Then `f(y) → q''` as
`y → z`, `y ≠ z`. The threshold `δ` does not depend on the parameters.

The outer rescaling need not be a level: in a tree it is the parent level, and for the root of a
tree of shifted cylinders it is the identity. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃c' : ℕ → ℝ × ℝ⦄
      ⦃κ : ℕ → ℝ⦄ ⦃f : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄
      ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ k : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u c' κ z ε'' s'' Z'' v'' q''
        m'' a'' →
      (∀ᶠ n in atTop, 0 < κ n) → 0 < ρ → 0 < k → (∀ᶠ n in atTop, p n ∈ C) →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | k * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | k * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (k * (κ n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 3 * (R * (k * (κ n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * κ n / 2 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ᶠ y in 𝓝[≠] z, Tendsto (fun n ↦ e (u n (c' n + κ n • y))) atTop (𝓝 (e (f y)))) →
      Tendsto f (𝓝[≠] z) (𝓝 q'') := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric he he_inj
      hC hD hF
  refine ⟨δ, hδ, fun J₀ p u Ω c' κ f z ε'' s'' Z'' v'' q'' m'' a'' ρ k hch hκ0 hρ hk hp hΩ hΩD
    hu hfl hAΩ hE hin hout hf ↦ ?_⟩
  have hlim := h (s := fun n ↦ equivRealProdCLM.symm (c' n + κ n • s'' n))
    (c' := fun n ↦ equivRealProdCLM.symm (c' n)) (ε := fun n ↦ k * (κ n * ε'' n)) (κ := κ)
    (z₀ := equivRealProdCLM.symm z) (f := fun w ↦ f (equivRealProdCLM w))
    (g := fun w ↦ v'' (equivRealProdCLM (k • w))) (hch.tendsto_const_mul_mul_scale_div hκ0 hk)
    hκ0 hρ hp hΩ hΩD hu hfl hAΩ hE hin hout ?_ ?_ (hch.eventually_tendsto_comp_smul hk.ne')
    (hch.tendsto_comp_smul_cocompact hk.ne')
  · rw [← map_equivRealProdCLM_nhdsNE z]
    exact tendsto_map'_iff.2 hlim
  · -- Read in the outer rescaling, the centres of the level are its centres `s''ₙ`, which tend
    -- to `z`.
    refine ((equivRealProdCLM.symm.continuous.tendsto z).comp hch.tendsto_center).congr'
      (hκ0.mono fun n hn ↦ ?_)
    beta_reduce
    rw [comp_apply, ← map_sub, add_sub_cancel_left, map_smul, inv_smul_smul₀ hn.ne']
  · -- Off `z`, the rescalings converge to `f`.
    filter_upwards [(map_equivRealProdCLM_nhdsNE z).le hf] with w hw
    simpa only [mem_preimage, mem_ofPred_eq, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply] using hw

/-- **A level of the rescalings at centres `0` and scales `1` is attached to the limit of the
maps themselves, for data at parameters in a compact window.** With the Floer data and `δ₀` of
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`, let
`IsBubbleLevel … u (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v' q' m' a` be a level for the data `K_{pₙ}`
of the rescalings at the centres `0` and the scales `1`, such as the root level of a bubble tree
whose parent is the sequence `uₙ` itself. Let the `uₙ` be eventually `C³` solutions of the Floer
equation on an open set `U ⊆ D` that contains `z`, with eventually `pₙ ∈ C`. Suppose that, for
annuli of `ℂ` about `s'ₙ`, the outer collars `r / 2 ≤ |w - s'ₙ| ≤ 3 r / 2` (for small `r > 0`)
and the inner collars `R ε'ₙ / 2 ≤ |w - s'ₙ| ≤ 3 R ε'ₙ / 2` (for large `R`) eventually carry
arbitrarily little energy, that for small `ρ > 0` the annuli `2 ε'ₙ ≤ |w - s'ₙ| ≤ 2 ρ`
eventually carry energy less than some `δ ≤ δ₀`, and that the `uₙ` converge through `e` to a map
`f` at every point other than `z` near `z`. Then `f(y) → q'` as `y → z`, `y ≠ z`.

These are the bounds that the root-neck estimates of the shifted cylinders of trajectories and of
the readings of spheres give. The annulus bound starts at `2 ε'ₙ`, a quarter of `8 ε'ₙ`, so the
theorem is the case `k = 8` of the outer rescaling with centres `0` and scales `1`. The annuli need
not be assumed to lie in the domain: for small `ρ` they eventually lie in `U`, since the centres
`s'ₙ` tend to `z ∈ U`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃U : Set (ℝ × ℝ)⦄ ⦃f : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a δ : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun _ ↦ 0) (fun _ ↦ 1) z ε'
        s' Z' v' q' m' a →
      δ ≤ δ₀ → (∀ᶠ n in atTop, p n ∈ C) → IsOpen U → U ⊆ D → z ∈ U →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) U) →
      (∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | 2 * ε' n ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 2 * ρ},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε' n / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * (R * ε' n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      (∀ᶠ y in 𝓝[≠] z, Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (f y)))) →
      Tendsto f (𝓝[≠] z) (𝓝 q') := by
  obtain ⟨δ₀, hδ₀, hroot⟩ :=
    hω.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric he he_inj hC hD hF
  refine ⟨δ₀, hδ₀, fun J₀ p u U f z ε' s' Z' v' q' m' a δ hl hδ hp hU hUD hzU hu hfl hout hann
    hin hf ↦ ?_⟩
  -- The bounds on the root neck are those on the neck of the identity rescaling, of centres `0`
  -- and scales `1`, for the bubble scale `8 ε'ₙ` and some neck radius `ρ`.
  obtain ⟨ρ, hρ, hAU, hE, hin', hout'⟩ := SymplecticGeometry.exists_pos_neck_zero_one_of_root_neck
    hl.tendsto_center (hU.mem_nhds hzU) hδ hout hann hin
  -- The level is attached to the identity rescaling, whose limit off `z` is `f`.
  refine hroot (Ω := fun _ ↦ U) (k := 8) hl (.of_forall fun _ ↦ one_pos) hρ (by norm_num) hp
    (.of_forall fun _ ↦ hU) (.of_forall fun _ ↦ hUD) hu hfl hAU hE hin' hout' ?_
  simpa only [zero_add, one_smul] using hf

/-- **A child level of a bubble tree is attached to its parent at its bubbling point, for data at
parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric`, there is
`δ > 0` with the following property. Let `uₙ` be eventually `C³` solutions on open sets `Ωₙ ⊆ D` of
the Floer equation for the data at parameters `pₙ`, eventually in `C`, let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings with eventually `εₙ > 0`, let a level at `w₀` of these rescalings have composed centres
`cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ` and sphere `v`, and let a level at a point `z` of
the rescalings at `cₙ` by `κₙ` have centres `s''ₙ`, scales `ε''ₙ` and sphere `v''` with limit `q''`
at infinity; write `σₙ = cₙ + κₙ s''ₙ`. Let `k > 0` and `ρ > 0`. Suppose that, read in the complex
coordinate `w`, the annulus `k κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lies in `Ωₙ` and carries
energy less than `δ`, that for every `η > 0` and all large `R` the inner collars
`R k κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R k κₙ ε''ₙ / 2` eventually carry energy less than `η`, and that for
every `η > 0` and all small `r > 0` the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2`
eventually carry energy less than `η`. Then `v z = q''`. The threshold `δ` does not depend on the
parameters.

These are the soft-rescaling hypotheses of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel` (in the namespace
`TauCeti.SmoothTwoForm`) for the child scale `k κₙ ε''ₙ`. That theorem is the case `k = 1` of data
that do not depend on `n`, with the structures tamed on an open neighbourhood of `D`; here they
are tamed on `C × D` only. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
      ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄
      ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ k : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n) → 0 < ρ → 0 < k → (∀ᶠ n in atTop, p n ∈ C) →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (k * (ε n * ε' n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (k * (ε n * ε' n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * (ε n * ε' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      v z = q'' := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric he he_inj hC hD hF
  refine ⟨δ, hδ, fun p u Ω s ε w₀ ε' s' Z v q m' a z ε'' s'' Z'' v'' q'' m'' a'' ρ k hpar hch hε
    hρ hk hp hΩ hΩD hu hfl hAΩ hE hin hout ↦ ?_⟩
  -- The composed scales `κₙ = εₙ ε'ₙ` of the parent are eventually positive.
  have hκ0 := hpar.eventually_mul_pos hε
  -- Near `z`, the points of the plane other than `z` are not bubbling points of the parent.
  have hZ : ∀ᶠ y in 𝓝[≠] z, y ∉ (Z : Set (ℝ × ℝ)) := by
    have h₁ : ∀ᶠ y in 𝓝 z, y ∉ ((Z.erase z : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with y hy (hyz : y ≠ z) hyZ
    exact hy (by simp [hyZ, hyz])
  -- The child is attached to the limit `v` of the parent off `Z`, which is continuous at `z`;
  -- `M` is Hausdorff, as `e` is a continuous injection into `F`.
  have : T2Space M := .of_injective_continuous he_inj (MDifferentiable.continuous he)
  refine tendsto_nhds_unique
    ((hpar.contMDiff.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
    (h hch hκ0 hρ hk hp hΩ hΩD hu hfl hAΩ hE hin hout ?_)
  filter_upwards [hZ] with y hy
  exact hpar.tendstoLocallyUniformlyOn.tendsto_at hy

/-- **A level with a convergent root is attached to its children at a point with small neck
energy, for data at parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`, there is `δ > 0` with the
following property. Let `uₙ` be eventually `C³` solutions of the Floer equation for the data at
parameters `pₙ`, eventually in `C`, on an open set `Ω ⊆ D`. Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for some
`c₀ ∈ Ω`, and let `z` be a point at which the neck between the level and its children has the
bounds of `IsSmallNeck`, with threshold `δ' ≤ δ` for the annulus. Then every child level at `z`
whose unit disc keeps the mass `m' z` up to `η` is attached to the level at `z`
(`IsAttachedChild`).

The soft-rescaling hypotheses of
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric` are taken from the bounds of
`IsSmallNeck`, for the child scale `8 κₙ ε''ₙ`: the `annulus` bound for the annulus, and the
`inner` and `outer` bounds for the collars. -/
theorem IsNondegenerate.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
      ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a η δ' : ℝ⦄ ⦃c₀ z : ℝ × ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsConvergentRoot c₀ s ε w₀ →
      IsSmallNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ' u s ε ε' s' v m' z →
      δ' ≤ δ → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      IsAttachedChild ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε ε' s' v m' z := by
  obtain ⟨δ, hδ, hatt⟩ :=
    hω.exists_pos_forall_eq_of_isBubbleLevel_parametric (J₀ := J₀) he he_inj hC hD hF
  refine ⟨δ, hδ, fun p u Ω s ε w₀ ε' s' Z v q m' a η δ' c₀ z hlevel hP hneck hδ' hp hΩ hΩD hc₀
    hu hfl ↦ isAttachedChild_def.2 fun ε'' s'' Z'' v'' q'' m'' a'' hc hmη ↦ ?_⟩
  have h8 : ∀ R x : ℝ, R * (8 * x) = 8 * R * x := fun _ _ ↦ by ring
  have h84 : ∀ x : ℝ, 8 * x / 4 = 2 * x := fun _ ↦ by ring
  -- The composed scales `κₙ = εₙ ε'ₙ` tend to `0⁺`, and the root of the child level at `z` is
  -- again an `IsConvergentRoot` for `c₀`.
  have hκ := (hlevel.tendsto_mul_scale_and_tendsto_add_smul hP).1
  have hPc := hlevel.isConvergentRoot hP
  obtain ⟨ρ, hρE, hρ⟩ := ((hneck.annulus hc hmη).and self_mem_nhdsWithin).exists
  -- The composed centres `σₙ = cₙ + κₙ s''ₙ` of the child tend to `c₀`, so the annuli about them
  -- of radii at most `2 ρ κₙ` eventually lie in `Ω`.
  have hAΩ : ∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (ε n * ε' n * ε'' n) / 4 ≤
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
        2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω :=
    (Complex.eventually_forall_norm_sub_le_mem
      (hc.tendsto_mul_scale_and_tendsto_add_smul (hPc z)).2
      (by simpa using ((tendsto_nhds_of_tendsto_nhdsWithin hκ).const_mul ρ).const_mul 2)
      (hΩ.mem_nhds hc₀)).mono fun _ hn w hw ↦ hn w hw.2
  refine hatt hlevel hc hP.eventually_pos hρ (by norm_num : (0 : ℝ) < 8) hp (.of_forall fun _ ↦ hΩ)
    (.of_forall fun _ ↦ hΩD) hu hfl hAΩ ?_ (fun η' hη' ↦ ?_) (hneck.outer hc)
  · filter_upwards [hρE] with n hn
    simp only [h84]
    exact hn.trans_le hδ'
  · filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hneck.inner hc η' hη')] with R hR
    simpa only [h8, id] using hR

/-- **The necks of a bubble tree of solutions for data at converging parameters are attached.**
Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`, there is `δ > 0` with the
following property. Let `uₙ` be eventually `C³` solutions of the Floer equation for the data at
parameters `pₙ`, eventually in `C`, on an open set `Ω ⊆ D`. Let a bubble tree of rescalings
`w ↦ uₙ(sₙ + εₙ w)` at `w₀`, whose root is an `IsConvergentRoot` for some `c₀ ∈ Ω` (eventually
positive root scales `εₙ → ε₀` and root centres with `sₙ + εₙ w₀ → c₀`), have neck energy below
a threshold `δ' ≤ δ` (`IsBubbleTreeNeck`). Then every child level is attached to its parent, as
`IsAttachedBubbleTree` says.

The proof applies `IsNondegenerate.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric`
at each level, with the bounds of `IsSmallNeck` that `IsBubbleTreeNeck` gives there; the root of
each child tree is again an `IsConvergentRoot` for `c₀`. -/
theorem IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃η δ' m : ℝ⦄ ⦃c₀ : ℝ × ℝ⦄,
      IsBubbleTreeNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ' u s ε w₀ m →
      δ' ≤ δ → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      IsConvergentRoot c₀ s ε w₀ →
      IsAttachedBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m := by
  obtain ⟨δ, hδ, hatt⟩ :=
    hω.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric (J₀ := J₀) he he_inj hC hD hF
  refine ⟨δ, hδ, fun p u Ω s ε w₀ η δ' m c₀ htree hδ' hp hΩ hΩD hc₀ hu hfl hr ↦ ?_⟩
  -- The roots that the induction keeps, `IsConvergentRoot c₀`: eventually positive converging
  -- scales, and centres whose point at the root tends to `c₀`. The root of each child tree has
  -- the same properties.
  exact htree.imp_of_imp (IsConvergentRoot c₀) hr
    (fun _ _ _ _ _ _ _ _ _ _ hl hP z _ ↦ hl.isConvergentRoot hP z)
    fun _ _ _ _ _ _ _ _ _ _ hlevel hP _ _ hneck ↦
      hatt hlevel hP hneck hδ' hp hΩ hΩD hc₀ hu hfl

/-- **Every level with a convergent root is attached to its children, for data at converging
parameters in a compact window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly
tame over a window `C × D`, with `C` and `D` compact (`IsNondegenerate.IsUniformFloerData`). Then
there is `δ₀ > 0`, depending only on the data and `J₀`, with the following property. Let `uₙ` be
maps that, for all large `n`, are `C³` on an open set `Ω ⊆ D` and solve the Floer equation there
for the data at parameters `pₙ → p₀`, eventually in `C`, with energy densities eventually
integrable on `Ω`, and let `c₀ ∈ Ω` and `η < δ₀`. Then every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root is an `IsConvergentRoot` for `c₀` is
attached, for the mass gap `η`, to its children at each of its bubbling points
(`IsAttachedChild`).

Unlike `IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric`,
no tree and no neck bounds are given: at each level the bounds of `IsSmallNeck` come from
`IsBubbleRootProperty.isSmallNeck`, for the `IsNeckRootProperty` of
`IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`; the energy densities are
integrable on the balls about the composed centres of the child levels since these balls
eventually lie in `Ω`
(`IsBubbleLevel.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot`). -/
theorem IsNondegenerate.exists_pos_forall_isAttachedChild_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃η : ℝ⦄
      ⦃c₀ : ℝ × ℝ⦄, η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
        IsConvergentRoot c₀ s ε w₀ → ∀ z ∈ Z,
        IsAttachedChild ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε ε' s' v m' z := by
  obtain ⟨δ₁, hδ₁, hP⟩ := hω.exists_pos_forall_isNeckRootProperty_parametric he he_inj hC hD hF
  obtain ⟨δ₂, hδ₂, hatt⟩ :=
    hω.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric (J₀ := J₀) he he_inj hC hD hF
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p p₀ u Ω η c₀ hη hp hpC hΩ hΩD hc₀ hu hfl hint
    s ε w₀ ε' s' Z v q m' a hl hr z hz ↦ ?_⟩
  have hPη := hP (J₀ := J₀) (hη.trans_le (min_le_left _ _)) hp hpC hΩ hΩD hc₀ hu hfl hint
  have hJt : ∀ᶠ n in atTop, ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J (p n) y x) :=
    hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x
  -- The bounds `outer`, `annulus` and `inner` on the necks below the level at `z`, with
  -- threshold `min δ₁ δ₂`. The balls about the composed centres of a child level eventually lie
  -- in `Ω`, where the energy densities are integrable.
  have hsn := hPη.isSmallNeck hη (fun _ _ _ _ _ _ _ _ _ _ hc hPc ↦ .of_forall
    (hc.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot hω (hΩ.mem_nhds hc₀)
      hJt hfl hint hPc)) hl hr hz
  exact hatt hl hr hsn (min_le_right _ _) hpC hΩ hΩD hc₀ hu hfl

/-- **The spheres of a balanced family of levels with a convergent root are attached to their
parents, for data at converging parameters in a compact window.** With the Floer data of
`IsNondegenerate.exists_pos_forall_isAttachedChild_parametric`, there is `δ₀ > 0` with the
following property. Let `uₙ` be maps that, for all large `n`, are `C³` on an open set `Ω ⊆ D` and
solve the Floer equation there for the data at parameters `pₙ → p₀`, eventually in `C`, with
energy densities eventually integrable on `Ω`, and let `c₀ ∈ Ω` and `η < δ₀`. Let `T` be a
`BubbleTreeSpheres` for the property `IsConvergentRoot c₀` of the roots that is
`BubbleTreeLevels.IsBalanced` for `η`. Then the spheres of `T` are attached
(`SymplecticGeometry.Floer.BubbleLevelTree.IsAttached`): for levels `a` and `b` with
`T.parent a = some b`, the sphere of `a` at `∞` is the sphere of `b` at the point `T.w a`, read in
the complex coordinate. -/
theorem IsNondegenerate.exists_pos_forall_isAttached_sphere_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃η : ℝ⦄
      ⦃c₀ : ℝ × ℝ⦄ ⦃s₀ : ℕ → ℝ × ℝ⦄ ⦃ε₀ : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃m : ℝ⦄, η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      ∀ (T : BubbleTreeSpheres ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u
        (IsConvergentRoot c₀) s₀ ε₀ w₀ m), T.IsBalanced η →
      T.IsAttached T.sphere := by
  obtain ⟨δ₀, hδ₀, hatt⟩ :=
    hω.exists_pos_forall_isAttachedChild_parametric (J₀ := J₀) he he_inj hC hD hF
  exact ⟨δ₀, hδ₀, fun p p₀ u Ω η c₀ s₀ ε₀ w₀ m hη hp hpC hΩ hΩD hc₀ hu hfl hint T hT ↦
    T.isAttached_sphere hT fun b ↦
      hatt hη hp hpC hΩ hΩD hc₀ hu hfl hint (T.isBubbleLevel b) (T.prop b)⟩

end TauCeti.SmoothTwoForm

end
