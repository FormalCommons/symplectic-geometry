/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex

/-!
# The orientation module of a stratum of a cell

The **orientation module** `SymplecticGeometry.PLCell.orientation X s` of a stratum `s` of a cell
`X` (`SymplecticGeometry.PLCell`) is the `ℤ`-module of integral relative top cycles of the
subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`
(`PreAbstractSimplicialComplex.relativeTopCycles`): the ordered simplicial chains of degree
`X.dim s`, in Tau Ceti's `TauCeti.orderedSimplicialChainComplex`, whose boundary is supported on
the union of the subcomplexes of the strata below `s`. In dimension `0` these are the `0`-chains
supported on the single vertex of the stratum.

The pseudomanifold conditions in the definition of a cell make it free of rank one. A relative
top cycle spans it exactly when one of its coefficients on a top simplex of the stratum is `±1`;
in positive dimension these generators are the coherent orientations of the subcomplex
(`PreAbstractSimplicialComplex.IsCoherentOrientation`). This is the orientation module from
which the chains of a cell and the incidence signs between its strata are built; it is general
chain-model infrastructure, not tied to circle actions.

For the standard simplex on a finite linearly ordered type, the orientation module of the face
`V` is spanned by the cell of `V` itself; for the model circle, it is the module of `1`-cycles
of the boundary of the standard `2`-simplex, and `[0,1] + [1,2] - [0,2]` is a generator of it
that involves no choice.

For strata `s` of `X` and `t` of `Y`, the subcomplex of the stratum `(s, t)` of the product cell
`X.prod Y` is the staircase product of those of `s` and `t`, so its orientation module is the
tensor product of theirs (`SymplecticGeometry.PLCell.orientationProd`): `z ⊗ w` goes to the
Eilenberg–Zilber shuffle product of `z` and `w`. This is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for those
subcomplexes.

## Main definitions

* `SymplecticGeometry.PLCell.orientation`: the orientation module of a stratum of a cell.
* `SymplecticGeometry.PLCell.orientationProd`: the orientation module of a product stratum as
  the tensor product of those of its factors.
* `SymplecticGeometry.PLCell.orientationProdCircle`: the product orientation `z ⊗ w` with a fixed
  orientation `w` of the model circle, as a linear map in `z`.
* `SymplecticGeometry.PLCell.orientationEquivOfSpanVal`: the isomorphism of the orientation
  module with `ℤ` given by an element whose chain spans it.
* `SymplecticGeometry.PLCell.stdSimplexOrientation`,
  `SymplecticGeometry.PLCell.stdSimplexOrientationEquiv`:
  the standard generator of the orientation module of a face of the standard simplex, and the
  isomorphism of that module with `ℤ` that it gives.
* `SymplecticGeometry.PLCell.circleOrientation`,
  `SymplecticGeometry.PLCell.circleOrientationEquiv`: the standard generator
  `[0,1] + [1,2] - [0,2]` of the orientation module of the model circle, and the isomorphism of
  that module with `ℤ` that it gives.

## Main results

* `SymplecticGeometry.PLCell.span_singleton_eq_orientation_iff`: the generators of the
  orientation module.
* `SymplecticGeometry.PLCell.finrank_orientation`: the orientation module is free of rank one.
* `SymplecticGeometry.PLCell.span_singleton_eq_top_of_span_val`,
  `SymplecticGeometry.PLCell.exists_zsmul_eq_of_span_val`,
  `SymplecticGeometry.PLCell.zsmul_eq_zero_iff_of_span_val`,
  `SymplecticGeometry.PLCell.ne_zero_of_span_val`: an element of the orientation module whose
  chain spans the module spans it freely.
* `SymplecticGeometry.PLCell.mem_and_card_of_mem_support_toFinsetFinsupp_orientation`,
  `SymplecticGeometry.PLCell.filter_toFinsetFinsupp_orientation`,
  `SymplecticGeometry.PLCell.filter_toFinsetFinsupp_orientation_eq_zero`: a chain of the
  orientation module of `s`, as a function on finite sets of vertices, is supported on the faces
  of `s` with `X.dim s + 1` elements, so it vanishes on the faces of a stratum of smaller
  dimension.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_val_ofEq_cast`: a relative top cycle of the
  subcomplex of `s` in a degree equal to `X.dim s`, read in the orientation module of `s`, keeps
  its function on finite sets of vertices.
* `SymplecticGeometry.PLCell.stdSimplex_orientation`,
  `SymplecticGeometry.PLCell.circle_orientation`:
  the orientation modules of the standard simplex and of the model circle.
* `SymplecticGeometry.PLCell.span_val_stdSimplexOrientation`,
  `SymplecticGeometry.PLCell.span_val_circleOrientation`: the chains of the standard generators
  span the orientation modules of a face of the standard simplex and of the model circle.
* `SymplecticGeometry.PLCell.span_circleOrientation`,
  `SymplecticGeometry.PLCell.exists_zsmul_circleOrientation_eq`,
  `SymplecticGeometry.PLCell.circleOrientation_ne_zero`: the standard generator of the orientation
  module of the model circle spans it, freely.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_circleOrientation_apply_zero_one`,
  `SymplecticGeometry.PLCell.toFinsetFinsupp_circleOrientation_apply_one_two`,
  `SymplecticGeometry.PLCell.toFinsetFinsupp_circleOrientation_apply_zero_two`,
  `SymplecticGeometry.PLCell.toFinsetFinsupp_circleOrientation_apply_of_ne`: the values of that
  generator as a function on finite sets of vertices.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationProd_tmul`: the value of
  `SymplecticGeometry.PLCell.orientationProd` on pure tensors, as a function on finite sets of
  vertices.
* `SymplecticGeometry.PLCell.ofEq_orientationProd_tmul`: the value of
  `SymplecticGeometry.PLCell.orientationProd` on pure tensors, read as relative top cycles.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open PreAbstractSimplicialComplex TauCeti AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The **orientation module** of the stratum `s` of a cell `X`: the integral relative top cycles
of the subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`. These are the ordered
simplicial chains of degree `X.dim s` on the subcomplex of `s` whose boundary is supported on the
union of the subcomplexes of the strata below `s`; in dimension `0`, the `0`-chains supported on
the vertex of the stratum. -/
def orientation (s : X.Idx) :
    Submodule ℤ
      (OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)) :=
  (X.subcomplex s).relativeTopCycles ℤ (X.dim s)

variable {X}

theorem orientation_def (s : X.Idx) :
    X.orientation s = (X.subcomplex s).relativeTopCycles ℤ (X.dim s) :=
  (rfl)

section Support

open OrderedSimplicialChain Finset

/-- Each set in the support of the function on finite sets of vertices of a chain `z` of the
orientation module of `s` is a face of the subcomplex of `s` with `X.dim s + 1` elements. -/
theorem mem_and_card_of_mem_support_toFinsetFinsupp_orientation {s : X.Idx} (z : X.orientation s)
    {σ : Finset X.triangulation.ι} (hσ : σ ∈ (toFinsetFinsupp ℤ (X.dim s) z.val).support) :
    σ ∈ X.subcomplex s ∧ #σ = X.dim s + 1 :=
  mem_and_card_of_mem_support_of_mem_relativeTopCycles ((orientation_def s).le z.property) hσ

/-- The function on finite sets of vertices of a chain `z` of the orientation module of `s` is
supported on the faces of the subcomplex of `s`. -/
theorem filter_toFinsetFinsupp_orientation {s : X.Idx} [DecidablePred (· ∈ X.subcomplex s)]
    (z : X.orientation s) :
    (toFinsetFinsupp ℤ (X.dim s) z.val).filter (· ∈ X.subcomplex s) =
      toFinsetFinsupp ℤ (X.dim s) z.val :=
  filter_toFinsetFinsupp_of_mem_relativeTopCycles ((orientation_def s).le z.property)

/-- The function on finite sets of vertices of a chain `z` of the orientation module of `s`
vanishes on the faces of the subcomplex of a stratum `t` of smaller dimension: it is supported on
sets with `X.dim s + 1` elements, and the faces of `t` have at most `X.dim t + 1`. -/
theorem filter_toFinsetFinsupp_orientation_eq_zero {s t : X.Idx}
    [DecidablePred (· ∈ X.subcomplex t)] (hdim : X.dim t < X.dim s) (z : X.orientation s) :
    (toFinsetFinsupp ℤ (X.dim s) z.val).filter (· ∈ X.subcomplex t) = 0 :=
  (Finsupp.filter_eq_zero_iff _ _).mpr fun σ hσt ↦ Finsupp.notMem_support_iff.mp fun hσ ↦ by
    have hσc := (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2
    have := (X.isPseudomanifold t).isPure.card_le hσt
    omega

/-- Reading a relative top cycle `w` of the subcomplex of `s` in a degree `n = X.dim s` as an
element of the orientation module of `s` keeps its function on finite sets of vertices. -/
theorem toFinsetFinsupp_val_ofEq_cast {s : X.Idx} {n : ℕ} (hs : X.dim s = n)
    (w : (X.subcomplex s).relativeTopCycles ℤ n) :
    toFinsetFinsupp ℤ (X.dim s)
        (LinearEquiv.ofEq _ _ (orientation_def s).symm (cast (by rw [hs]) w) :
          X.orientation s).val =
      toFinsetFinsupp ℤ n w.val := by
  subst hs
  rfl

end Support

/-- A chain of the orientation module of a stratum `s` spans it exactly when its coefficient on
some top simplex of the subcomplex of `s` is a unit, that is `±1`. -/
theorem span_singleton_eq_orientation_iff {s : X.Idx}
    {z : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (hz : z ∈ X.orientation s) :
    Submodule.span ℤ {z} = X.orientation s ↔
      ∃ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
        σ.val.val ∈ X.subcomplex s ∧ IsUnit (z σ) := by
  rw [orientation_def] at hz ⊢
  exact (X.isPseudomanifold s).span_singleton_eq_relativeTopCycles_iff hz

/-- The orientation module of a stratum is spanned by one nonzero chain. -/
theorem exists_span_singleton_eq_orientation (s : X.Idx) :
    ∃ e ≠ 0, Submodule.span ℤ {e} = X.orientation s := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).exists_span_singleton_eq_relativeTopCycles

/-- The orientation module of a stratum is a free `ℤ`-module. -/
instance free_orientation (s : X.Idx) : Module.Free ℤ (X.orientation s) := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).free_relativeTopCycles

/-- The orientation module of a stratum has rank one. -/
@[simp]
theorem finrank_orientation (s : X.Idx) : Module.finrank ℤ (X.orientation s) = 1 := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).finrank_relativeTopCycles

/-- The orientation module of a stratum is a finitely generated `ℤ`-module. -/
instance finite_orientation (s : X.Idx) : Module.Finite ℤ (X.orientation s) :=
  Module.finite_of_finrank_eq_succ (finrank_orientation s)

/-! ### Generators of the orientation module

The results below hold for any element `z` of the orientation module of `s` whose chain spans
it, as `PLCell.span_singleton_eq_orientation_iff` characterizes. -/

section Generator

variable {s : X.Idx} {z : X.orientation s}

/-- An element of the orientation module whose chain spans the module spans it as an element. -/
theorem span_singleton_eq_top_of_span_val (hz : Submodule.span ℤ {z.val} = X.orientation s) :
    Submodule.span ℤ {z} = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun w ↦ Submodule.mem_span_singleton.mpr ?_
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hz.ge w.property)
  exact ⟨k, Subtype.ext hk⟩

/-- Every element of the orientation module is an integral multiple of an element whose chain
spans the module. -/
theorem exists_zsmul_eq_of_span_val (hz : Submodule.span ℤ {z.val} = X.orientation s)
    (w : X.orientation s) : ∃ k : ℤ, k • z = w :=
  Submodule.mem_span_singleton.mp ((span_singleton_eq_top_of_span_val hz).ge trivial)

/-- An element of the orientation module whose chain spans the module is not zero: the module
has rank one. -/
theorem ne_zero_of_span_val (hz : Submodule.span ℤ {z.val} = X.orientation s) : z ≠ 0 := by
  rintro rfl
  have : Subsingleton (X.orientation s) := ⟨fun w w' ↦ by
    obtain ⟨k, rfl⟩ := exists_zsmul_eq_of_span_val hz w
    obtain ⟨l, rfl⟩ := exists_zsmul_eq_of_span_val hz w'
    rw [smul_zero, smul_zero]⟩
  exact zero_ne_one ((Module.finrank_zero_of_subsingleton).symm.trans (finrank_orientation s))

/-- An integral multiple of an element of the orientation module whose chain spans the module
vanishes only for the coefficient `0`. -/
theorem zsmul_eq_zero_iff_of_span_val (hz : Submodule.span ℤ {z.val} = X.orientation s)
    {k : ℤ} : k • z = 0 ↔ k = 0 :=
  smul_eq_zero.trans (or_iff_left (ne_zero_of_span_val hz))

variable (z) in
/-- The orientation module is free of rank one on an element `z` whose chain spans it: `k` goes
to `k • z`. -/
def orientationEquivOfSpanVal (hz : Submodule.span ℤ {z.val} = X.orientation s) :
    ℤ ≃ₗ[ℤ] X.orientation s :=
  LinearEquiv.toSpanNonzeroSingleton ℤ _ z (ne_zero_of_span_val hz) ≪≫ₗ
    LinearEquiv.ofTop _ (span_singleton_eq_top_of_span_val hz)

/-- The isomorphism `PLCell.orientationEquivOfSpanVal z hz` sends `k` to `k • z`. -/
@[simp]
theorem orientationEquivOfSpanVal_apply (hz : Submodule.span ℤ {z.val} = X.orientation s)
    (k : ℤ) : orientationEquivOfSpanVal z hz k = k • z := by
  simp [orientationEquivOfSpanVal]

/-- The inverse of `PLCell.orientationEquivOfSpanVal z hz` sends `z` to `1`. -/
@[simp]
theorem orientationEquivOfSpanVal_symm_self (hz : Submodule.span ℤ {z.val} = X.orientation s) :
    (orientationEquivOfSpanVal z hz).symm z = 1 := by
  rw [LinearEquiv.symm_apply_eq, orientationEquivOfSpanVal_apply, one_smul]

end Generator

/-! ### Product strata -/

section Prod

open TensorProduct OrderedSimplicialChain

variable {X Y : PLCell.{u}}

variable (X Y) in
/-- The orientation module of the stratum `(s, t)` of the product cell `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`: the `ℤ`-linear isomorphism that sends `z ⊗ w`
to the Eilenberg–Zilber shuffle product of the relative top cycles `z` and `w`
(`PLCell.toFinsetFinsupp_orientationProd_tmul`). It is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplexes
of `s` and `t`, whose staircase product is the subcomplex of `(s, t)`. -/
def orientationProd (s : X.Idx) (t : Y.Idx) :
    X.orientation s ⊗[ℤ] Y.orientation t ≃ₗ[ℤ]
      (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) :=
  (X.isPseudomanifold s).relativeTopCyclesTensorEquiv (Y.isPseudomanifold t)

/-- Read as relative top cycles (`PLCell.orientation_def`), the image of `z ⊗ w` under
`PLCell.orientationProd` is the image of `z ⊗ w` under
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplexes
of `s` and `t`. -/
theorem ofEq_orientationProd_tmul {s : X.Idx} {t : Y.Idx} (z : X.orientation s)
    (w : Y.orientation t) :
    LinearEquiv.ofEq _ _ (orientation_def (X := X.prod Y) (s, t))
        (X.orientationProd Y s t (z ⊗ₜ w)) =
      (X.isPseudomanifold s).relativeTopCyclesTensorEquiv (Y.isPseudomanifold t)
        (LinearEquiv.ofEq _ _ (orientation_def s) z ⊗ₜ
          LinearEquiv.ofEq _ _ (orientation_def t) w) :=
  (rfl)

/-- As a function on finite sets of vertices, the image of `z ⊗ w` under `PLCell.orientationProd`
is the signed staircase product of the functions of `z` and `w`. -/
theorem toFinsetFinsupp_orientationProd_tmul {s : X.Idx} {t : Y.Idx} (z : X.orientation s)
    (w : Y.orientation t) :
    toFinsetFinsupp ℤ ((X.prod Y).dim (s, t)) (X.orientationProd Y s t (z ⊗ₜ w)).val =
      SymplecticGeometry.staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val)
        (toFinsetFinsupp ℤ (Y.dim t) w.val) :=
  IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul _ _ z w

end Prod

/-! ### Examples -/

/-- The orientation module of the face `V` of the standard simplex on `ι` is spanned by the cell
of `V` itself, with coefficient `1`. -/
theorem stdSimplex_orientation {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (V : (stdSimplex ι).Idx) :
    (stdSimplex ι).orientation V =
      Submodule.span ℤ {Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
        (Nat.sub_add_cancel V.property.card_pos).symm) 1} :=
  -- `(stdSimplex ι).subcomplex V` is `simplex V.val` by definition (`stdSimplex_subcomplex`); it
  -- is matched by unification, since a rewrite would change the type of the chains.
  (orientation_def V).trans (span_single_simplexTopCell_eq_relativeTopCycles _).symm

section StdSimplex

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The **standard generator** of the orientation module of the face `V` of the standard simplex
on `ι`: the cell of `V` itself, its vertices in increasing order, with coefficient `1`. -/
def stdSimplexOrientation (V : (stdSimplex ι).Idx) : (stdSimplex ι).orientation V :=
  ⟨Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
      (Nat.sub_add_cancel V.property.card_pos).symm) 1,
    (stdSimplex_orientation V).ge (Submodule.mem_span_singleton_self _)⟩

/-- The standard generator of the orientation module of `V` is the cell of `V` with
coefficient `1`. -/
theorem coe_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    (stdSimplexOrientation V).val = Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
      (Nat.sub_add_cancel V.property.card_pos).symm) 1 :=
  (rfl)

/-- As a function on finite sets of vertices, the standard generator of the orientation module
of `V` is `1` at `V` and `0` elsewhere. -/
theorem toFinsetFinsupp_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ ((stdSimplex ι).dim V)
        (stdSimplexOrientation V).val = Finsupp.single V.val 1 := by
  rw [coe_stdSimplexOrientation, OrderedSimplicialChain.toFinsetFinsupp_single,
    simplexTopCell_val_val]

/-- `PLCell.toFinsetFinsupp_stdSimplexOrientation` for a face `V` of the standard `n`-simplex
`PLCell.simplex n`: as a function on finite sets of vertices, the standard generator of the
orientation module of `V` is `1` at `V` and `0` elsewhere. -/
theorem toFinsetFinsupp_stdSimplexOrientation_simplex {n : ℕ} (V : (simplex.{u} n).Idx) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ ((simplex.{u} n).dim V)
        (stdSimplexOrientation V).val = Finsupp.single V.val 1 :=
  -- `simplex n` is `stdSimplex (ULift (Fin (n + 1)))` by definition (`simplex_eq_stdSimplex`);
  -- the general lemma is matched by unification, since a rewrite would change the type of `V`.
  toFinsetFinsupp_stdSimplexOrientation V

/-- The chain of the standard generator spans the orientation module of the face `V` of the
standard simplex. -/
theorem span_val_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    Submodule.span ℤ {(stdSimplexOrientation V).val} = (stdSimplex ι).orientation V := by
  rw [coe_stdSimplexOrientation, stdSimplex_orientation]

/-- Every element of the orientation module of the face `V` of the standard simplex is an integral
multiple of the standard generator. -/
theorem exists_zsmul_stdSimplexOrientation_eq {V : (stdSimplex ι).Idx}
    (z : (stdSimplex ι).orientation V) : ∃ k : ℤ, k • stdSimplexOrientation V = z :=
  exists_zsmul_eq_of_span_val (span_val_stdSimplexOrientation V) z

/-- The standard generator spans the orientation module of the face `V` of the standard
simplex. -/
theorem span_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    Submodule.span ℤ {stdSimplexOrientation V} = ⊤ :=
  span_singleton_eq_top_of_span_val (span_val_stdSimplexOrientation V)

/-- An integral multiple of the standard generator vanishes only for the coefficient `0`. -/
theorem zsmul_stdSimplexOrientation_eq_zero_iff {V : (stdSimplex ι).Idx} {k : ℤ} :
    k • stdSimplexOrientation V = 0 ↔ k = 0 :=
  zsmul_eq_zero_iff_of_span_val (span_val_stdSimplexOrientation V)

/-- The standard generator of the orientation module of the face `V` of the standard simplex is
not zero. -/
theorem stdSimplexOrientation_ne_zero (V : (stdSimplex ι).Idx) : stdSimplexOrientation V ≠ 0 :=
  ne_zero_of_span_val (span_val_stdSimplexOrientation V)

/-- The orientation module of the face `V` of the standard simplex is free of rank one on the
standard generator: `k` goes to `k` times `PLCell.stdSimplexOrientation V`. -/
def stdSimplexOrientationEquiv (V : (stdSimplex ι).Idx) :
    ℤ ≃ₗ[ℤ] (stdSimplex ι).orientation V :=
  orientationEquivOfSpanVal _ (span_val_stdSimplexOrientation V)

/-- The isomorphism `PLCell.stdSimplexOrientationEquiv` sends `k` to `k` times the standard
generator. -/
theorem stdSimplexOrientationEquiv_apply (V : (stdSimplex ι).Idx) (k : ℤ) :
    stdSimplexOrientationEquiv V k = k • stdSimplexOrientation V :=
  orientationEquivOfSpanVal_apply _ k

/-- The inverse of `PLCell.stdSimplexOrientationEquiv V` sends the standard generator to `1`. -/
@[simp]
theorem stdSimplexOrientationEquiv_symm_stdSimplexOrientation (V : (stdSimplex ι).Idx) :
    (stdSimplexOrientationEquiv V).symm (stdSimplexOrientation V) = 1 :=
  orientationEquivOfSpanVal_symm_self _

end StdSimplex

/-- The orientation module of the model circle is the module of integral `1`-cycles of the
boundary of the standard `2`-simplex: its boundary subcomplex is void. -/
theorem circle_orientation (s : circle.Idx) :
    circle.orientation s = LinearMap.ker (OrderedSimplicialChain.boundary ℤ 0) := by
  -- `circle.dim s` is `0 + 1` by definition (`circle_dim`); it is matched by unification, since a
  -- rewrite would change the type of the chains. Likewise `circle.subcomplex s` is the complex
  -- of `standardSuccSimplexBoundary 1` by definition (`circle_subcomplex`).
  refine (orientation_def s).trans ((relativeTopCycles_succ_eq_comap _ _ 0).trans ?_)
  have h : (circle.subcomplex s).pseudomanifoldBoundary (0 + 1) = ⊥ :=
    pseudomanifoldBoundary_standardSuccSimplexBoundary_one
  rw [h, OrderedSimplicialChain.supportedOn_bot, Submodule.comap_bot]

/-! ### The standard generator of the orientation module of the model circle -/

section CircleOrientation

open OrderedSimplicialChain

/-- An edge `s` of the boundary of the standard `2`-simplex, as a `1`-cell of the complex that
carries the chains of the orientation module of the model circle. -/
private def circleEdge (s : Finset (Fin (1 + 2))) (hs : s.Nonempty ∧ s ⊂ Finset.univ)
    (hc : s.card = 2) :
    RealizationCell (addSingletons circle.triangulation.ι (circle.subcomplex ⊤)) (circle.dim ⊤) :=
  addSingletonsCell (K := circle.subcomplex ⊤) (σ := s) (k := 1)
    (mem_toPreAbstractSimplicialComplex.mpr (mem_standardSuccSimplexBoundary_iff.mpr hs)) hc

private theorem circleEdge_val_val (s : Finset (Fin (1 + 2)))
    (hs : s.Nonempty ∧ s ⊂ Finset.univ) (hc : s.card = 2) :
    (circleEdge s hs hc).val.val = s :=
  addSingletonsCell_val_val _ _

/-- The edge `[0,1]` of the model circle. -/
private def circleEdge₀₁ :
    RealizationCell (addSingletons circle.triangulation.ι (circle.subcomplex ⊤)) (circle.dim ⊤) :=
  circleEdge {0, 1} (by decide) (by decide)

/-- The edge `[1,2]` of the model circle. -/
private def circleEdge₁₂ :
    RealizationCell (addSingletons circle.triangulation.ι (circle.subcomplex ⊤)) (circle.dim ⊤) :=
  circleEdge {1, 2} (by decide) (by decide)

/-- The edge `[0,2]` of the model circle. -/
private def circleEdge₀₂ :
    RealizationCell (addSingletons circle.triangulation.ι (circle.subcomplex ⊤)) (circle.dim ⊤) :=
  circleEdge {0, 2} (by decide) (by decide)

private theorem circleEdge₀₁_val_val : circleEdge₀₁.val.val = ({0, 1} : Finset (Fin (1 + 2))) :=
  circleEdge_val_val _ _ _

private theorem circleEdge₁₂_val_val : circleEdge₁₂.val.val = ({1, 2} : Finset (Fin (1 + 2))) :=
  circleEdge_val_val _ _ _

private theorem circleEdge₀₂_val_val : circleEdge₀₂.val.val = ({0, 2} : Finset (Fin (1 + 2))) :=
  circleEdge_val_val _ _ _

/-- The **standard generator** of the orientation module of the model circle: the `1`-cycle
`[0,1] + [1,2] - [0,2]` of the boundary of the standard `2`-simplex. Along the triangulation
homeomorphism `OrderedTriangulation.addCircleHomeomorph`, which sends the edge from the vertex
`j` to the vertex `j + 1` onto the arc `[j/3, (j+1)/3]`, it runs once around `AddCircle 1` in
the increasing direction. -/
def circleOrientation : circle.orientation ⊤ :=
  ⟨Finsupp.single circleEdge₀₁ 1 + Finsupp.single circleEdge₁₂ 1 - Finsupp.single circleEdge₀₂ 1,
    by
    -- The vertices of the circle are those of `Fin 3` by definition; `decide` needs the
    -- inequalities stated on `Fin 3` itself.
    rw [circle_orientation, LinearMap.mem_ker]
    exact boundary_single_add_single_sub_single_of_val_eq_pair ℤ circleEdge₀₁_val_val
      circleEdge₁₂_val_val circleEdge₀₂_val_val (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < 2)⟩

private theorem coe_circleOrientation :
    circleOrientation.val =
      Finsupp.single circleEdge₀₁ 1 + Finsupp.single circleEdge₁₂ 1 -
        Finsupp.single circleEdge₀₂ 1 :=
  (rfl)

private theorem circleEdge₁₂_ne_circleEdge₀₁ : circleEdge₁₂ ≠ circleEdge₀₁ := fun h ↦
  absurd (congrArg (·.val.val) h) (by
    rw [circleEdge₀₁_val_val, circleEdge₁₂_val_val]
    exact (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 1}))

private theorem circleEdge₀₂_ne_circleEdge₀₁ : circleEdge₀₂ ≠ circleEdge₀₁ := fun h ↦
  absurd (congrArg (·.val.val) h) (by
    rw [circleEdge₀₁_val_val, circleEdge₀₂_val_val]
    exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}))

private theorem circleEdge₀₂_ne_circleEdge₁₂ : circleEdge₀₂ ≠ circleEdge₁₂ := fun h ↦
  absurd (congrArg (·.val.val) h) (by
    rw [circleEdge₁₂_val_val, circleEdge₀₂_val_val]
    exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2}))

/-- The coefficient of the standard generator of the orientation module of the model circle on
the edge `[0,1]` is `1`. -/
private theorem coe_circleOrientation_apply_circleEdge₀₁ :
    circleOrientation.val circleEdge₀₁ = 1 := by
  rw [coe_circleOrientation, sub_apply, add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne circleEdge₁₂_ne_circleEdge₀₁.symm,
    Finsupp.single_eq_of_ne circleEdge₀₂_ne_circleEdge₀₁.symm, add_zero, sub_zero]

/-- The coefficient of the standard generator of the orientation module of the model circle on
the edge `[1,2]` is `1`. -/
private theorem coe_circleOrientation_apply_circleEdge₁₂ :
    circleOrientation.val circleEdge₁₂ = 1 := by
  rw [coe_circleOrientation, sub_apply, add_apply,
    Finsupp.single_eq_of_ne circleEdge₁₂_ne_circleEdge₀₁, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne circleEdge₀₂_ne_circleEdge₁₂.symm, zero_add, sub_zero]

/-- The coefficient of the standard generator of the orientation module of the model circle on
the edge `[0,2]` is `-1`. -/
private theorem coe_circleOrientation_apply_circleEdge₀₂ :
    circleOrientation.val circleEdge₀₂ = -1 := by
  rw [coe_circleOrientation, sub_apply, add_apply,
    Finsupp.single_eq_of_ne circleEdge₀₂_ne_circleEdge₀₁,
    Finsupp.single_eq_of_ne circleEdge₀₂_ne_circleEdge₁₂, Finsupp.single_eq_same, add_zero,
    zero_sub]

/-! The values of the standard generator as a function on finite sets of vertices. The vertex
type of the model circle is `Fin (1 + 2)` by definition, and the sets are written on it. -/

/-- As a function on finite sets of vertices, the standard generator of the orientation module of
the model circle is `1` on the edge `{0, 1}`. -/
theorem toFinsetFinsupp_circleOrientation_apply_zero_one :
    toFinsetFinsupp ℤ (circle.dim ⊤) circleOrientation.val ({0, 1} : Finset (Fin (1 + 2))) =
      1 := by
  rw [← circleEdge₀₁_val_val, toFinsetFinsupp_apply_val, coe_circleOrientation_apply_circleEdge₀₁]

/-- As a function on finite sets of vertices, the standard generator of the orientation module of
the model circle is `1` on the edge `{1, 2}`. -/
theorem toFinsetFinsupp_circleOrientation_apply_one_two :
    toFinsetFinsupp ℤ (circle.dim ⊤) circleOrientation.val ({1, 2} : Finset (Fin (1 + 2))) =
      1 := by
  rw [← circleEdge₁₂_val_val, toFinsetFinsupp_apply_val, coe_circleOrientation_apply_circleEdge₁₂]

/-- As a function on finite sets of vertices, the standard generator of the orientation module of
the model circle is `-1` on the edge `{0, 2}`. -/
theorem toFinsetFinsupp_circleOrientation_apply_zero_two :
    toFinsetFinsupp ℤ (circle.dim ⊤) circleOrientation.val ({0, 2} : Finset (Fin (1 + 2))) =
      -1 := by
  rw [← circleEdge₀₂_val_val, toFinsetFinsupp_apply_val, coe_circleOrientation_apply_circleEdge₀₂]

/-- As a function on finite sets of vertices, the standard generator of the orientation module of
the model circle vanishes on every set other than the edges `{0, 1}`, `{1, 2}` and `{0, 2}`. -/
theorem toFinsetFinsupp_circleOrientation_apply_of_ne {s : Finset circle.triangulation.ι}
    (h₀₁ : s ≠ ({0, 1} : Finset (Fin (1 + 2)))) (h₁₂ : s ≠ ({1, 2} : Finset (Fin (1 + 2))))
    (h₀₂ : s ≠ ({0, 2} : Finset (Fin (1 + 2)))) :
    toFinsetFinsupp ℤ (circle.dim ⊤) circleOrientation.val s = 0 := by
  rw [← circleEdge₀₁_val_val] at h₀₁
  rw [← circleEdge₁₂_val_val] at h₁₂
  rw [← circleEdge₀₂_val_val] at h₀₂
  rw [coe_circleOrientation, map_sub, map_add, toFinsetFinsupp_single, toFinsetFinsupp_single,
    toFinsetFinsupp_single, sub_apply, add_apply, Finsupp.single_eq_of_ne h₀₁,
    Finsupp.single_eq_of_ne h₁₂, Finsupp.single_eq_of_ne h₀₂, add_zero, sub_zero]

/-- The chain of the standard generator spans the orientation module of the model circle: its
coefficient on the edge `[0,1]` is `1`. -/
theorem span_val_circleOrientation :
    Submodule.span ℤ {circleOrientation.val} = circle.orientation ⊤ := by
  have hmem : circleEdge₀₁.val.val ∈ circle.subcomplex ⊤ := by
    rw [circleEdge₀₁_val_val]
    exact mem_toPreAbstractSimplicialComplex.mpr
      (mem_standardSuccSimplexBoundary_iff.mpr (by decide))
  exact (span_singleton_eq_orientation_iff circleOrientation.property).mpr
    ⟨circleEdge₀₁, hmem, coe_circleOrientation_apply_circleEdge₀₁ ▸ isUnit_one⟩

/-- Every element of the orientation module of the model circle is an integral multiple of the
standard generator. -/
theorem exists_zsmul_circleOrientation_eq (z : circle.orientation ⊤) :
    ∃ k : ℤ, k • circleOrientation = z :=
  exists_zsmul_eq_of_span_val span_val_circleOrientation z

/-- The standard generator spans the orientation module of the model circle. -/
theorem span_circleOrientation : Submodule.span ℤ {circleOrientation} = ⊤ :=
  span_singleton_eq_top_of_span_val span_val_circleOrientation

/-- An integral multiple of the standard generator of the orientation module of the model circle
vanishes only for the coefficient `0`. -/
theorem zsmul_circleOrientation_eq_zero_iff {k : ℤ} : k • circleOrientation = 0 ↔ k = 0 :=
  zsmul_eq_zero_iff_of_span_val span_val_circleOrientation

/-- The standard generator of the orientation module of the model circle is not zero. -/
theorem circleOrientation_ne_zero : circleOrientation ≠ 0 :=
  ne_zero_of_span_val span_val_circleOrientation

/-- The orientation module of the model circle is free of rank one on the standard generator:
`k` goes to `k` times `PLCell.circleOrientation`. -/
def circleOrientationEquiv : ℤ ≃ₗ[ℤ] circle.orientation ⊤ :=
  orientationEquivOfSpanVal _ span_val_circleOrientation

/-- The isomorphism `PLCell.circleOrientationEquiv` sends `k` to `k` times the standard
generator. -/
theorem circleOrientationEquiv_apply (k : ℤ) :
    circleOrientationEquiv k = k • circleOrientation :=
  orientationEquivOfSpanVal_apply _ k

/-- The inverse of `PLCell.circleOrientationEquiv` sends the standard generator to `1`. -/
theorem circleOrientationEquiv_symm_circleOrientation :
    circleOrientationEquiv.symm circleOrientation = 1 :=
  orientationEquivOfSpanVal_symm_self _

end CircleOrientation

section ProdCircle

open TensorProduct

/-- The product orientation `z ⊗ w` of an orientation `z` of the greatest stratum of a cell `X`
with a fixed orientation `w` of the model circle, as a `ℤ`-linear map in `z` to the orientation
module of the greatest stratum of `X.prod circle`. -/
def orientationProdCircle (X : PLCell.{0}) (w : circle.orientation ⊤) :
    X.orientation ⊤ →ₗ[ℤ] (X.prod circle).orientation ⊤ :=
  (X.orientationProd circle ⊤ ⊤).toLinearMap ∘ₗ (TensorProduct.mk ℤ _ _).flip w

/-- `PLCell.orientationProdCircle X w` sends `z` to the product orientation `z ⊗ w`. -/
theorem orientationProdCircle_apply (X : PLCell.{0}) (w : circle.orientation ⊤)
    (z : X.orientation ⊤) :
    X.orientationProdCircle w z = X.orientationProd circle ⊤ ⊤ (z ⊗ₜ w) :=
  (rfl)

end ProdCircle

end PLCell

end SymplecticGeometry

end
