# Lefschetz pencils

This is the detailed design of part 66 of `DESIGN.md`, *Lefschetz pencils*.
It covers the milestone *Donaldson's Lefschetz pencil theorem in dimension
four* of `atlas/constructing-symplectic-manifolds.md`: McDuff–Salamon
[McDuffSalamon2017], Definition 7.4.10 and Theorem 7.4.12, with Donaldson
[Donaldson1999] for the construction, Auroux [Auroux1997; Auroux2000] for
transversality of sections of rank greater than one, and Gompf–Stipsicz,
*4-Manifolds and Kirby Calculus*, AMS (1999), §8.2, for the Euler
characteristic of a Lefschetz fibration.

All statements about Tau Ceti and Mathlib below were checked against the
pinned Tau Ceti `0651fdbae946` and the Mathlib it pins. Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`, and paths of new files are
under `SymplecticGeometry/`.

## Setting and conventions

- **The four-manifold.** `M : Type` with `I : ModelWithCorners ℝ E H`,
  `[FiniteDimensional ℝ E]`, `hE : finrank ℝ E = 4`, `[IsManifold I ∞ M]`,
  `[T2Space M] [CompactSpace M] [ConnectedSpace M]`, and
  `ω : TauCeti.SmoothTwoForm I M` with `ω.IsSymplectic`. $M$ is oriented by
  $\omega$ (Tau Ceti's `Geometry/Symplectic/Orientation.lean`), and its
  fundamental class is that of this orientation.
- **The base.** $\mathbb CP^1$ is `ℙ ℂ (Fin 2 → ℂ)` as a real manifold
  through `Projectivization.instIsManifoldReal`, modelled on
  `𝓘(ℝ, Fin 1 → ℂ)`, as in `design/complex-projective-space.md`; its
  complex charts are Tau Ceti's `Projectivization.affineChart`.
- **Integrality.** As in *Blowups, sums and Donaldson hypersurfaces*: an
  integral lift is `a : H²(M; ℤ)` whose image in real singular cohomology is
  the image of $[\omega]$ under `TauCeti.deRhamHom`. Then
  $m=\langle a\smile a,[M]\rangle$ and $\langle K\smile a,[M]\rangle$ are
  integers under `evalFundamentalClass`. They do not depend on the lift,
  since two lifts differ by torsion, which pairs to zero with every class;
  the milestone fixes the lift, as the page does for the hypersurface
  theorem.
- **The canonical class.** $K=-c_1(TM,J)$, where $J$ is any structure
  compatible with $\omega$,
  with $c_1$ Tau Ceti's `TauCeti.firstChernClass`
  of the complex tangent bundle, exactly as in `design/adjunction.md`. Only
  this $J$ enters $K$; the pencil carries its own tame structure.
- **Euler characteristic and genus.** $\chi(M)$ is Tau Ceti's
  `TauCeti.eulerChar M`, with the finite CW type instance
  `TauCeti.FiniteCWType.of_isManifold`. The genus of a closed connected
  oriented surface is `TauCeti.surfaceGenus`, as in *Adjunction*.
- **Fibres in real homology.** "The fibre closure $\bar F$ represents
  $\mathrm{PD}(k[\omega])$ in real homology" is the equation
  $(k\,[\omega]_{\mathbb R})\frown[M]=i_*[\bar F]$ in $H_2(M;\mathbb R)$,
  with Tau Ceti's cap product and fundamental classes, the form in which
  *Poincaré duals of submanifolds* states $d_Z\frown[X]=i_*[Z]$; no inverse
  of the duality map is needed.

## Decisions

`DESIGN.md` leaves two questions to this file; a third, the Euler
characteristic count, is settled here because neither library has the
multiplicativity of the Euler characteristic in fibre bundles.

### The definitions

A Lefschetz fibration is the book's Definition 7.4.10 with its almost
complex structure as data, since the book's definition contains one and the
pencil theorem produces one:

- `IsLefschetzFibration ω J π`, for `J : TauCeti.SmoothAlmostComplexStructure I X`
  and a smooth `π : X → ℙ ℂ (Fin 2 → ℂ)`, a structure of `Prop` with fields
  - `tames : ω.Tames J`;
  - `injOn_criticalPoints`: `π` is injective on its set of critical points
    (the complement of Tau Ceti's `IsRegularPoint`), so each fibre holds at
    most one;
  - `exists_model`: at every critical point `p` there are an open
    neighbourhood `U`, a `J`-holomorphic open embedding `φ : U → (Fin 2 → ℂ)`
    with `φ p = 0` (its differential intertwines `J` with multiplication by
    `I`) and an affine chart `c : ℙ ℂ (Fin 2 → ℂ) → (Fin 1 → ℂ)` whose
    domain contains `π p`, such that
    `c (π x) 0 = c (π p) 0 + (φ x 0) ^ 2 + (φ x 1) ^ 2` on `U`. The chart
    takes values in `Fin 1 → ℂ`, so the equation is read in its one
    coordinate. It is centred at `c (π p)` because an affine chart vanishes
    only at a coordinate point: without that term every critical value
    would be `[1:0]` or `[0:1]`;
  - `isNondegenerate_ker`: at every regular point the restriction of `ω` to
    the kernel of `dπ` is nondegenerate.

  The book's integrability of `J` near the critical points, and the
  holomorphy of `π` there, follow from the holomorphic chart, and are
  lemmas, not fields.
- `IsLefschetzPencil ω J B π`, for `B : Finset X` in a T1 space `X` and a smooth
  `π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)` on the open complement (Mathlib's manifold
  structure on an open subset), with fields: `tames : ω.Tames J` on all of
  `X`; the restriction of `ω` and `J` makes `π` an `IsLefschetzFibration`;
  and at every `b ∈ B` a `J`-holomorphic open embedding `φ` near `b` with `φ b = 0` and
  `π x = Projectivization.mk ℂ (φ x) _` for `x ≠ b` near `b`.
- `fiberClosure B π t`, the set `Subtype.val '' (π ⁻¹' {t}) ∪ B`, with
  `fiberClosure_def` and `isClosed_fiberClosure`.

Both predicates come with the trivial example of the projection
`Prod.snd : Σ × ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)` for a closed surface
with an area form, the product form and the product structure, which has
no critical points. The local quadric is in `Model.lean`.

### The transversality for pairs

The pencil is $\pi=[s^0:s^1]$ for a section $s=(s^0,s^1)$ of
$L^{\otimes k}\otimes\mathbb C^2$, in Donaldson's construction. *Asymptotically
holomorphic sections* plans uniform transversality of one section of
$L^{\otimes k}$. The pencil needs three more conditions, each uniform in $k$
in the metric $g_k$ of that part:

1. **The pair.** $s$ is $\eta$-transverse to zero: where $|s|<\eta$, its
   $(1,0)$-part $\partial s:T_xM\to\mathbb C^2\otimes L^{\otimes k}_x$ is onto
   with a right inverse of norm at most $\eta^{-1}$. Its zero set $B$ is then
   finite, and every zero is positive (below).
2. **Each component.** $s^0$, $s^1$ are each
   $\eta$-transverse as sections of $L^{\otimes k}$, which by part 64's
   `Connectivity.lean` makes the fibre closures over $[0:1]$ and $[1:0]$
   connected.
3. **The derivative of the quotient.** Away from $B$, on the set where
   $|s^0|\ge|s^1|$ write $f=s^1/s^0$ (and symmetrically): the section
   $\partial f$ of $T^*M^{1,0}\otimes f^*T\mathbb CP^1$ is $\eta$-transverse
   to zero. Its critical points are then nondegenerate in the sense that
   $\nabla\partial f$ is an isomorphism with inverse bounded by $\eta^{-1}$
   and $|\bar\partial f|=O(k^{-1/2})$, which is what the perturbation to the
   model needs.

Each condition is local and open: for conditions 1 and 2, a perturbation of
$C^1$ size less than $\eta/2$ keeps an $\eta$-transverse section
$\eta/2$-transverse; condition 3 involves $\nabla\partial f$, so its
openness needs a $C^2$ bound (see `Transversality/Derivative/` below). So the
three are obtained one after another, each with the colouring iteration of
part 64's `GlobalTransversality.lean`, keeping the earlier ones by the
openness. The local step is the quantitative transversality for
approximately holomorphic maps to $\mathbb C^r$, $r\le n=2$, which is
Auroux's avoidance estimate [Auroux2000, Proposition 2] for target dimension
greater than one; part 64's `LocalTransversality.lean` derives the scalar
case from the same estimate. The pair step and the derivative step are
Auroux's treatment of $L^{\otimes k}\otimes\mathbb C^r$ [Auroux1997] and
Donaldson's [Donaldson1999].

What this part needs from *Asymptotically holomorphic sections* is
therefore: the line bundle and the rescaled metrics (`LineBundle.lean`), the
asymptotically holomorphic sequences and the transversality predicate
(`AsymptoticallyHolomorphic/Basic.lean`), the peak sections (`PeakSection.lean`),
the avoidance estimate for every target dimension (from the issues in which
that part's design splits it), the colouring iteration for a general local
open condition (`GlobalTransversality.lean`), the zero-set criterion with
its class (`ZeroSet.lean`) and the connectivity (`Connectivity.lean`).
Where that part states one of these for $L^{\otimes k}$ only, this part's
`Transversality/` files state the rank-two form beside it, with the same
proof, and do not copy it.

The pointwise linear algebra is one lemma, used three times: a real-linear
map $A+B$ between complex vector spaces of the same dimension, with $A$
complex-linear invertible and $B$ antilinear, $\|B\|<\|A^{-1}\|^{-1}$, is
invertible and preserves the complex orientations (the homotopy $A+tB$); and
for a target of complex dimension one, $\|B\|<\|A\|$ makes the kernel
symplectic for a compatible form. The second is the linear core of part
64's `ZeroSet.lean`, which this part imports; the first goes in
`LinearAlgebra/ComplexStructure/Dominant.lean`. With it, the zeros of $s$ are
positive, and every vertical tangent space at a regular point where
$|\partial f|\ge\eta$ is symplectic.

### The local models

Near the base points and the critical points the asymptotically holomorphic
$s$ is replaced by the holomorphic model, following Donaldson
[Donaldson1999] and the sketch after Theorem 7.4.12 of [McDuffSalamon2017]:

- at a base point $b$, in a Darboux chart for $\omega$ whose differential at
  $b$ is complex-linear (Tau Ceti's
  `TauCeti.SmoothTwoForm.IsSymplectic.exists_standardDarbouxChart` with
  a unitary correction), $s$ is interpolated by a cut-off to its
  complex-linear part at $b$, and $J$ to $J_0$; the pencil is then
  $[z_1:z_2]$ on a ball;
- at a critical point $p$, $f$ is interpolated to its holomorphic quadratic
  part, which is nondegenerate by condition 3, hence $z_1^2+z_2^2$ after a
  complex-linear change of coordinates, and $J$ to $J_0$;
- the critical values are made distinct, and different from $[0:1]$ and
  $[1:0]$, by adding to $f$, near each critical point, a small constant
  times a cut-off.

The cut-off regions have $g_k$-radius bounded below, so all errors are
$O(k^{-1/2})$ and conditions 1–3 survive with $\eta/2$; tameness of the new
$J$ and the symplectic vertical spaces follow from the dominant-part lemma.

### The blowup at the base points

The base points are blown up one after another with *Symplectic blowup*'s
`Weight/Basic.lean`, along the ball embeddings $\psi_b$ of radius $\lambda$ of
the Darboux charts above: these are disjoint for small $\lambda$, and each
blowup is the identity off its ball, so the remaining embeddings lift to it.
In the chart, the pencil $[z_1:z_2]$ composed with the blowdown is the
projection $\mathrm{pr}$ of the incidence set $\widetilde{\mathbb C}^2$
(*Complex blowup*'s `Model.lean`), so it extends smoothly over the divisor,
with no critical point there, and its fibres near $Z$ are the lines of
$\widetilde{\mathbb C}^2$, on which $\tilde\omega_\lambda$ restricts to
$\omega_0$: they are symplectic. So the extension is a Lefschetz fibration.

The identification with $M\#mk^2\,\overline{\mathbb CP}{}^2$, as the
approving review of #3195 asked, uses two facts of other parts: the blowup
of `Weight/Basic.lean` along $\psi$ is diffeomorphic to the complex blowup of
*Complex blowup*'s `Basic.lean` for the chart $\psi$, which *Symplectic
blowup* compares in `Normalized/Weight.lean` (the book's comparison of (7.1.14)
with Theorem 7.1.21); and *Complex blowup*'s `ConnectedSum/Basic.lean` gives an
orientation-preserving diffeomorphism from that blowup to
$M\#\overline{\mathbb CP}{}^2$. Iterating, the blowup at $N$ points is an iterated
connected sum, recorded by the predicate `IsReversedProjectiveSum oM oX N`
of `Geometry/Manifold/ConnectedSum/Iterate.lean`, defined by recursion on
`N`: for `N = 0`, an orientation-preserving diffeomorphism `M ≃ X`; for
`N + 1`, a manifold `Y : Type` with `IsReversedProjectiveSum oM oY N` and an
orientation-preserving diffeomorphism from `X` to a
`TauCeti.OrientedConnectedSum` of `Y` and $\overline{\mathbb CP}{}^2$. Here `X`
and `Y` are charted on `EuclideanSpace ℂ (Fin 2)`, an inner product space as
the oriented connected sum needs, and all orientations are indexed by `Fin 4`. By the
*Disc theorem* of *Connected sums* the choice of the balls does not matter,
but the predicate does not need that.

### The Euler characteristic count

The page's count is $\chi(\widetilde M)=2\chi(F)+\ell$ for a Lefschetz
fibration over $\mathbb CP^1$ with regular fibre $F$ and $\ell$ critical
points, and $\chi(\widetilde M)=\chi(M)+mk^2$. Neither library has the
multiplicativity of $\chi$ in fibre bundles. Tau Ceti has Euler's equality
for Morse–Bott functions, so the first equation is proved with one:

1. compose $\pi$ with a projective linear map of $\mathbb CP^1$ so that
   $[1:0]$ and $[0:1]$ are regular values (the critical values are finite);
   `IsLefschetzFibration` is preserved;
2. let $\mu$ be Tau Ceti's `projectiveMomentFunction` with weights $(0,1)$,
   a Morse function with critical points $[1:0]$ and $[0:1]$ of index $0$
   and $2$ (`isMorse_projectiveMomentFunction`);
3. $\mu\circ\pi$ is Morse–Bott: along the two fibres over the critical
   points of $\mu$ by Tau Ceti's
   `TauCeti.isNondegenerateCriticalSubmanifold_comp_regularFiber`,
   of index $0$ and $2$; at each critical point of $\pi$ it is
   $\mathrm{Re}(\lambda(z_1^2+z_2^2))$ plus a constant in the model, with
   $\lambda\neq0$ since $\mu$ is regular at the critical value, so a
   nondegenerate critical point of index $2$ (`Model.lean`); there are no
   other critical points, since `dπ` is onto elsewhere
   (`TauCeti.IsRegularPoint.mem_criticalPoints_comp_iff`);
4. Tau Ceti's `TauCeti.IsMorseBottFamily.sum_range_neg_one_pow_mul_bettiNumber_eq_sum`,
   over `ZMod 2`, gives $\chi(\widetilde M)=\chi(F_0)+\chi(F_\infty)+\ell$,
   turned into `eulerChar` by `TauCeti.eulerChar_eq_finsum_finrank_singularHomology`.

The pieces of a Morse–Bott family are connected, so the two fibres must be
connected. All regular fibres are diffeomorphic, by the local triviality
of proper submersions
(`Manifold.IsSubmersion.exists_trivialization_of_isProperMap` of
*Parallel transport*'s `RadialTrivialization.lean`) over the connected set
of regular values, so $F_0\cong F_\infty\cong F$, and it is enough that one
regular fibre is connected. For the pencil the fibre over $[0:1]$ is, by
condition 2, once the perturbation keeps $[0:1]$ a regular value.

The second equation is $\chi(X\#\overline{\mathbb CP}{}^2)=\chi(X)+1$, an
instance of $\chi(X\#Y)=\chi(X)+\chi(Y)-1-(-1)^n$ in dimension $n$: Tau
Ceti's `TauCeti.eulerChar_union_add_eulerChar_inter` for the two punctured
summands, which meet in an annulus, with `TauCeti.eulerChar_compl_of_finite`
and `TauCeti.eulerChar_complexProjectiveSpace`.

## Files

| File | Contents | Issue |
|---|---|---|
| `LinearAlgebra/ComplexStructure/Dominant.lean` | maps with dominant complex-linear part: invertibility and orientation | 1 |
| `Geometry/Manifold/ConnectedSum/EulerCharacteristic.lean` | the Euler characteristic of a connected sum | 2 |
| `Geometry/Manifold/ConnectedSum/Iterate.lean` | `IsReversedProjectiveSum` and its Euler characteristic | 2 |
| `Geometry/Symplectic/Lefschetz/Basic.lean` | `IsLefschetzFibration`, `IsLefschetzPencil`, `fiberClosure`, the product example | 3 |
| `Geometry/Symplectic/Lefschetz/Model.lean` | the local model $z_1^2+z_2^2$ | 3 |
| `Geometry/Symplectic/Lefschetz/EulerCharacteristic.lean` | $\chi=2\chi(F)+\ell$ | 4 |
| `Geometry/Symplectic/Lefschetz/Transversality/Pair.lean` | conditions 1 and 2 | 5 |
| `Geometry/Symplectic/Lefschetz/Transversality/Derivative/` | condition 3 and its consequences | 6 |
| `Analysis/Complex/QuotientDel/` | the local estimate for condition 3 | 6 |
| `Geometry/Symplectic/Lefschetz/Perturbation.lean` | the local models near base and critical points; distinct critical values | 7 |
| `Geometry/Symplectic/Lefschetz/FiberClosure.lean` | the pencil on $M$: base points, fibre closures, genus | 8 |
| `Geometry/Symplectic/Lefschetz/Pencil.lean` | the fibration on the blowup, the count of singular fibres, the milestone | 9 |

### `LinearAlgebra/ComplexStructure/Dominant.lean`

Namespace `TauCeti.AlmostComplexStructure`, for almost complex structures
on finite-dimensional real normed spaces `V`, `W` of the same dimension.

- `ContinuousLinearEquiv.addOfNormLt`, in
  `Analysis/Normed/Operator/Perturbation.lean`: for $A$ invertible and
  $\|B\|\,\|A^{-1}\|<1$, the isomorphism $A+B$ (no complex structure is
  needed);
- `orientation_map_add_of_norm_lt`: for $A$ complex-linear, $A+B$ carries
  the orientation of the structure on `V` to that on `W` (Tau Ceti's
  `AlmostComplexStructure.orientation`), by the homotopy $A+tB$ and
  `Orientation.map` along a path of isomorphisms.

### `Geometry/Manifold/ConnectedSum/EulerCharacteristic.lean`

Beside Tau Ceti's `Geometry/Manifold/ConnectedSum/`, in the namespace
`TauCeti.ConnectedSum`.

- `eulerChar_connectedSum`: for compact boundaryless manifolds of dimension
  `n`, `eulerChar (ConnectedSum e₁ e₂) = eulerChar M₁ + eulerChar M₂ - 1 - (-1) ^ n`,
  with the finite CW type of `M₁`, `M₂` and the sum as instance arguments,
  which `FiniteCWType.of_isManifold` supplies; and the same for `OrientedConnectedSum`.

### `Geometry/Manifold/ConnectedSum/Iterate.lean`

Namespace `SymplecticGeometry`.

- `IsReversedProjectiveSum oM oX N`, as in *Decisions*, with the lemmas
  `isReversedProjectiveSum_zero_iff`, `IsReversedProjectiveSum.succ` (the
  constructor), and `IsReversedProjectiveSum.eulerChar_eq`:
  `eulerChar X = eulerChar M + N` in dimension four, by
  `eulerChar_orientedConnectedSum` and `EuclideanComplexProjectiveSpace.eulerChar_eq`.

### `Geometry/Symplectic/Lefschetz/Basic.lean`

Namespace `SymplecticGeometry`, with the setting above for a manifold `X`
of real dimension four, not yet compact.

- `IsLefschetzFibration`, `IsLefschetzPencil` and `fiberClosure`, as in
  *Decisions*, with `fiberClosure_def`.
- `IsLefschetzFibration.finite_criticalPoints` for compact `X` (critical
  points are isolated by the model), `IsLefschetzFibration.isOpen_regularValue`
  and `IsLefschetzFibration.isConnected_regularValue` (the complement of a
  finite set in $\mathbb CP^1$), and `IsLefschetzFibration.comp_projectivizationMap`:
  composing with the map of $\mathbb CP^1$ induced by `g : GL (Fin 2) ℂ`
  gives a Lefschetz fibration.
- `IsLefschetzFibration.isIntegrable_on`, and `IsLefschetzChart.isIntegrable_on`
  and `IsLefschetzChart.mdifferentiableAt_of_mem`: `J` is integrable, and `π`
  holomorphic, on the chart domains of the model.
- The example: `isLefschetzFibration_snd` and `isLefschetzPencil_empty`
  for the product of a closed surface with $\mathbb CP^1$, with the product
  form of an area form and `fubiniStudyForm` and the product structure.
- `IsLefschetzFibration.manifoldMorseIndex_comp`: the same as
  `manifoldMorseIndex_re_mul_quadric` of `Model.lean` for `μ ∘ π` at a
  critical point `p` of `π`, for any `μ` with nonzero derivative at `π p`,
  through the chart of `exists_model`.

### `Geometry/Symplectic/Lefschetz/Model.lean`

Namespace `SymplecticGeometry.LefschetzModel`.

- `quadric : (Fin 2 → ℂ) → ℂ`, $z_1^2+z_2^2$, with `quadric_def`; its only
  critical point is `0`, where its complex Hessian is nondegenerate;
- `manifoldMorseIndex_re_mul_quadric`: for `λ ≠ 0`, `0` is a
  nondegenerate critical point of `fun z ↦ (λ * quadric z).re`, of Morse
  index `2` (Tau Ceti's `manifoldMorseIndex`);
- the model $[z_1:z_2]$ on $\mathbb C^2\setminus0$ is `Projectivization.mkNonzero ℂ 1`
  of `Geometry/Manifold/Projectivization/Hopf.lean`, regular at every point
  (`isRegularPoint_mkNonzero`), whose fibres are the punctured complex lines
  (`preimage_mkNonzero_singleton_mk`).

### `Geometry/Symplectic/Lefschetz/EulerCharacteristic.lean`

- `IsLefschetzFibration.eulerChar_eq`: for a compact connected `X`, a
  Lefschetz fibration `π`, and connected regular fibres,
  `eulerChar X = 2 * eulerChar F + (criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π).ncard` for any regular
  fibre `F` (as Tau Ceti's regular fibre manifold of `RegularValue/ManifoldLevel.lean`),
  by *Decisions*. With the genus, `eulerChar X = 4 - 4 * g + ℓ`, by
  `TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`.
- `IsLefschetzFibration.nonempty_diffeomorph_fiber`: regular fibres are
  pairwise diffeomorphic.

### `Geometry/Symplectic/Lefschetz/Transversality/Pair.lean`

Namespace `SymplecticGeometry`, in the setting of *Asymptotically
holomorphic sections* (the bundle $L$ with $c_1(L)=a$, its unitary
connection of curvature $-2\pi i\omega$, the compatible $J$, the metrics
$g_k$).

- The predicate of $\eta$-transversality for sections of
  $L^{\otimes k}\otimes\mathbb C^2$ (condition 1), `IsUniformlyTransversePair` in
  `Transversality/Pair/Basic.lean`, and the existence, for
  every large $k$, of asymptotically holomorphic $s_k$ satisfying conditions
  1 and 2 with one $\eta$; the local step from the avoidance estimate in
  target dimension two, the global step from part 64's iteration.
- `IsUniformlyTransversePair.finite_zeroSet`,
  `IsUniformlyTransversePair.zeroSet_card_eq` in `Transversality/Pair/ZeroSet.lean`:
  the zero set is finite, each zero is positive by `orientation_map_add_of_norm_lt`, and its cardinality is
  $\langle e(L^{\otimes k}\otimes\mathbb C^2),[M]\rangle=k^2m$, by Tau Ceti's
  `TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign`,
  the library's `eulerClass_prod` (`Topology/VectorBundle/Orientation/Whitney.lean`)
  and $c_1(L^{\otimes k})=ka$.

### `Geometry/Symplectic/Lefschetz/Transversality/Derivative/`

Condition 3, its existence while keeping conditions 1 and 2, and what it
gives for the pencil off the base points. Seven files, in the namespace
`SymplecticGeometry`, in the setting of `Transversality/Pair/` (the
metric `hg`, `hα`, rescaled unitary charts `D` with `0 < ρ₀`; a pair is a
section `s` with fibres `PowerBundle P k y × PowerBundle P k y` and the
maximum of the two norms).

**The quotient is a function.** Two sections of the same line bundle have
a quotient that is a complex function, so $\partial f$ needs no connection
and no frame. `pencilQuotient k s : M → ℂ` is
`fun y ↦ inner ℂ (s y).1 (s y).2 / (‖(s y).1‖ ^ 2 : ℂ)`, which is `0`
where `(s y).1 = 0`. API: `pencilQuotient_def`; `pencilQuotient_smul_fst`
(where `(s y).1 ≠ 0`, `pencilQuotient k s y • (s y).1 = (s y).2`, since
the fibre is a complex line); `pencilQuotient_swap` (the quotient of
`fun y ↦ (s y).swap` is the inverse, with no hypothesis, as `0⁻¹ = 0`);
`norm_pencilQuotient` (`‖(s y).2‖ / ‖(s y).1‖`). The two regions of
*Decisions* overlap: every point off $B$ has `‖(s y).2‖ ≤ ‖(s y).1‖` or
the reverse, and the statements below hold on the larger region
`‖s y‖ ≤ 2 * ‖(s y).1‖`, where `‖f‖ ≤ 2`, and on its swap. No metric on
$\mathbb CP^1$ enters: in the affine coordinate the Fubini–Study norm of
$\partial f$ is $|\partial f|/(1+|f|^2)$, between a fifth of $|\partial f|$
and $|\partial f|$ where $|f|\le2$, so condition 3 uses the flat norm and
the factor goes into $\eta$. Issue 7 defines the map `[s⁰ : s¹]`; in the
affine chart of $\mathbb CP^1$ where the first coordinate is nonzero it is
`pencilQuotient`, so its critical points off $B$ in the region are those of
`pencilQuotient`. Below, `∂f y` and `∂̄f y` stand for
`J.delFunction (pencilQuotient k (s k)) y` and `J.dbarFunction (pencilQuotient k (s k)) y`.

**The reading.** `D.quotientReading k x s : StdSpace ι → ℂ` is the quotient
of the readings, `D.reading k x (fun y ↦ (s y).2) z / D.reading k x (fun y ↦ (s y).1) z`.
The frame cancels: `quotientReading_eq_pencilQuotient` (for every `z`, it is
`pencilQuotient k s ((D.chart k x).symm z)`, from `inner_reading` and
`norm_reading`).
The Gaussian cancels too: where the readings are `qᵢ * exp (-‖·‖ ^ 2 / 4)`,
as in `Pair/PeakQuotient.lean`, the reading is `q₁ / q₀`, so the local step
needs no counterpart of 25k's `delReading_mul_gaussian`.
`D.quotientDelReading k x s : StdSpace ι → EuclideanSpace ℂ ι` reads
$\partial f$ as 25j's `delReading` reads $\nabla's$: its value at `z` has the
coordinates `ℓ_z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))`
of the `(1,0)`-part `ℓ_z` of `fderiv ℝ (D.quotientReading k x s) z` for
`J.chartPushforward (D.chart k x) z` and multiplication by `i` on `ℂ`. It is
a reading of the derivative of a function, not of a section, so it is not a
second copy of `delReading`, and no pair version of `delReading` is needed.
API: `quotientDelReading_def`; `quotientDelReading_eq_zero_iff` (where
`J.chartPushforward (D.chart k x) z` is within `1` of `J₀`, as for `k`
large and `‖z‖ ≤ 2`, the zeros are those
of `∂f` at `(D.chart k x).symm z`); `norm_quotientDelReading_zero`
(`(2π k)^(-1/2) * ‖∂f x‖`, as `norm_delReading_zero`);
`quotientReading_sub_snd` (changing the numerator by `t` subtracts the
reading of `t` divided by that of the denominator); `contDiffAt_quotientDelReading`;
and `exists_forall_jetNormAt_quotientDelReading_le`: for `c > 0` and `B`
there is `C` such that, for `k` large, readings with `3`-jet at most `B`
and a denominator of norm at least `c` on a ball give a `2`-jet of
`quotientDelReading` at most `C` there.

**The quantity and the predicate.** As `delTransversalityQuantity`, but
with the complex-linear part of the derivative, for `J₀ = stdComplexStructure ι`
on the source and multiplication by `i` on the target
(`TauCeti.complexLinearPartContinuousLinearMap`, as `modelDel` uses it):

```lean
noncomputable def quotientDelTransversalityQuantity (k : ℕ)
    (s : Π y, PowerBundle P k y × PowerBundle P k y) (x : M) : ℝ :=
  ContinuousLinearMap.maxNormInvRightInverseNorm (D.quotientDelReading k x s 0)
    (complexLinearPartContinuousLinearMap
      (stdComplexStructureCLM ι)
      (Complex.smulIEquiv (EuclideanSpace ℂ ι) :
        EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
      (fderiv ℝ (D.quotientDelReading k x s) 0))

def IsUniformlyTransverseQuotientDel (ε η : ℝ)
    (s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y) : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ y : M, ε ≤ ‖s k y‖ →
    (‖s k y‖ ≤ 2 * ‖(s k y).1‖ → η ≤ D.quotientDelTransversalityQuantity k (s k) y) ∧
    (‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      η ≤ D.quotientDelTransversalityQuantity k (fun y ↦ (s k y).swap) y)
```

The complex-linear part, not the whole real derivative as in 25j, because
issue 7 needs the holomorphic quadratic part of $f$ at a critical point to be
nondegenerate; the antilinear part is $O(k^{-1/2})$ where the denominator is
bounded below, so the real derivative is then invertible too (third
consequence below). At a zero of $\partial f$ the derivative read at `0` is
the intrinsic $\nabla\partial f$ up to the isometries of the chart. Source
and target have real dimension `2 * card ι`, so a right inverse of norm at
most `η⁻¹` is the lower bound `η * ‖v‖ ≤ ‖_ v‖` (Tau Ceti's
`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le`, as for
25j). `ε` is the threshold on `‖s‖` below which condition 1 already
excludes critical points; it is a parameter so that the predicate is
monotone. In dimension zero the quantity is `0`, as in 25j, so the
existence takes `[Nonempty ι]`.

API: `quotientDelTransversalityQuantity_def`, `_nonneg`,
`le_quotientDelTransversalityQuantity_iff` (for `[Nonempty ι]`),
`isUniformlyTransverseQuotientDel_def`, `.mono` (larger `ε`, smaller `η`),
`.congr`, `isUniformlyTransverseQuotientDel_swap`.

**Stability under `C²` perturbations** (the note of #3348).
`abs_quotientDelTransversalityQuantity_add_sub_le_jetNorm`: for `c > 0` and
`B` there is `C` such that, for `k` large, if the readings of `s` at `y`
have `2`-jet at most `B` at `0`, `c ≤ ‖(s y).1‖` and the `2`-jet norms of
the components of `t` at `y` are at most `c / 2`, then the quantity of
`s + t` at `y` differs from that of `s` by at most `C` times the larger of
those `2`-jet norms. The proof is that of
`abs_pairTransversalityQuantity_add_sub_le_jetNorm`, with
`ContinuousLinearMap.abs_inv_rightInverseNorm_add_sub_le` and
`TauCeti.norm_complexLinearPartContinuousLinearMap_le`, and the `1`-jet at
`0` of `quotientDelReading` locally Lipschitz in the `2`-jets of the readings
where the denominator is bounded below. The bound needs the denominator: the
quantity is not stable where it vanishes. So the global step uses the cut-off
quantity
`D.quotientDelCutQuantity ε k s y = min (ε / 16) (max (max (ε - ‖s y‖) (‖s y‖ - 3 * ‖(s y).1‖)) (D.quotientDelTransversalityQuantity k s y))`,
with `abs_quotientDelCutQuantity_add_sub_le_jetNorm`: it moves by at most
`C` times the `2`-jet norms of `t` everywhere, for those norms below a
constant times `ε`. The first two terms are at least `ε / 8` where `‖s y‖ < ε / 2`
or `‖(s y).1‖ < ‖s y‖ / 4`, and move by at most `4` times the `0`-jet of `t`;
elsewhere the denominator is at least `ε / 8` and the previous lemma
applies. A lower bound `b ≤ ε / 16` on the cut-off quantity gives
`b ≤ quotientDelTransversalityQuantity` where `ε ≤ ‖s y‖ ≤ 3 * ‖(s y).1‖`
(`le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity`).

**The local estimate.** In target dimension two, but for the second
derivatives, so the local estimate of `Pair/Local.lean` does not apply: its
perturbations are affine maps into `ℂ²` with any matrix, while the
derivative of $\partial(f-P)$ moves by a symmetric matrix and only through
the denominator. In `Analysis/Complex/QuotientDel/Transverse.lean`, for
`A ≥ 1`, with `quadraticPerturbation` of 25f:

```lean
theorem exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel {A : ℝ} (hA : 1 ≤ A) :
    ∃ r₀ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ g h : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 g z ∧ ContDiffAt ℝ 3 h z ∧
          jetNormAt ℝ 3 g z ≤ A ∧ jetNormAt ℝ 3 h z ≤ A ∧ A⁻¹ ≤ ‖h z‖) →
        (∀ z ∈ ball 0 1, ∀ j,
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p ∧
            jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤
              δ / Real.log (1 / δ) ^ p) →
        ∃ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 r₀,
          let u := fun y ↦ WithLp.toLp 2 fun i ↦ wirtingerDeriv
            (fun y ↦ (g y - quadraticPerturbation w y) / h y) y (EuclideanSpace.single i 1)
          δ / Real.log (1 / δ) ^ p ≤ ‖u z‖ ∨
            ∀ v, δ / Real.log (1 / δ) ^ p * ‖v‖ ≤ ‖wirtingerDeriv u z v‖
```

`r₀` depends on `A` and `n = card σ` only. Steps, in
`QuotientDel/BadParameters.lean` (6b) and `QuotientDel/Transverse.lean` (6c):

1. *The jet map.* At `z`, `w ↦ (u z, wirtingerDeriv u z)` is
   `U(z) - M(z) w`, with `U(z)` the same jet for `w = 0` and `M(z)`
   complex-linear from `ℂ^(σ ⊕ Sym2 σ)` to `ℂ^σ × (ℂ^σ →L[ℂ] ℂ^σ)`, whose
   coefficients are built from `h` and its derivatives up to order two. The
   second block is symmetric, with no `∂̄`-terms: second Wirtinger
   derivatives of a `C²` function commute (Tau Ceti's
   `wirtingerDeriv_wirtingerDeriv_comm`).
   `π ∘ M(0)`, for `π` as below, is triangular in `(b, A)`, with diagonal
   `1 / h 0` except `2 / h 0` at the entries `s(i, i)` of `A`, so for `r₀`
   small, depending on `A` and `n`, `M(z)` is injective on
   `closedBall 0 r₀` with a left inverse `L(z)` bounded by a constant,
   such as `(π ∘ M(z))⁻¹ ∘ π` for `π` the symmetrised entries indexed by
   `Sym2 σ`. Both `U` and `L` are approximately holomorphic, with conjugate
   derivatives bounded by the second hypothesis.
2. *Nearly degenerate symmetric matrices.* A symmetric `S` with
   `‖S v‖ ≤ θ * ‖v‖` for a unit `v` and `‖S‖ ≤ K` lies within `C * θ` of a
   symmetric `S'` with `S' v' = 0`, `v'` having a coordinate `1` at an index
   where `v` is largest and the others of modulus at most `1`; `S'` is
   determined by `v'` and its entries off that row and column. This is a
   holomorphic parametrization by `n(n+1)/2 - 1` complex variables, one
   chart per index, the symmetric counterpart of
   `ContinuousLinearMap.norm_proj_comp_sub_smul_proj_comp_mul_le`.
3. *Bad parameters lie near an approximately holomorphic image.* A `w`
   with both `‖u z‖` and the lower bound at `z` below `θ` is within
   `C * θ` of `L(z) (U(z) - (0, S'))`, a map of `z` and of the variables
   of step 2: `n + n(n+1)/2 - 1` complex variables, one fewer than `w` has.
4. *Avoidance.* `exists_norm_le_lt_infDist_iUnion_image_of_norm_le`, for
   these `n` maps on compact sets and the constant `C` of steps 1–3, gives
   `w` with `‖w‖ ≤ δ` at distance more than `C * δ / Real.log (1 / δ) ^ p`
   from their images. It absorbs the constants of
   `exists_infDist_iUnion_image_ge` by one more power of `log (1 / δ)`, and
   `exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le` uses it too.

This is Donaldson's derivative step [Donaldson1999], with Auroux's estimate
[Auroux2000, Proposition 2] in the form of `Avoidance.lean`; the dimension
count is the one-dimensional gap that the complex estimate needs, which
*The local step of Giroux's Lemma 14* in `design/stein-weinstein.md` shows
the real condition of 25g lacks.

**Changes of chart and of order** (6d). The local estimate holds at the
points `z` of a ball of the chart at `x`, the predicate at the centres of
the charts at `y = (D.chart k x).symm z`. The quotient readings in the two
charts differ by the transition (`chartTransition`) only, since the frame
cancels, so the change is smaller than for 25k: the derivative at `0` of the
reading in the chart at `y` is that at `z` composed with the derivative of
the transition, plus terms bounded by a constant times `‖u z‖` (the second
derivative of the transition, `exists_forall_norm_iteratedFDeriv_chartTransition_le`)
and `C * k ^ (-1/2)` (the pushed-forward structure,
`norm_chartPushforward_sub_le`). `exists_le_quotientDelTransversalityQuantity_of_flat`
gives, for `ι` nonempty, `C ≥ 1` such that, for `k` large, `‖z‖ ≤ 1`, readings
with `2`-jet at most `B` and denominator at least `c` at `z`, and every `θ`,
the alternative of the local estimate at `z` for `u` built from the readings
divided by a common factor that does not vanish near the point, such as the
Gaussian, gives
`θ / C - C * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ D.quotientDelTransversalityQuantity k s y`.
The additive term stays: `u` is flat, for `J₀`, while the quantity at `y`
uses `J` read in the chart, which differs from `J₀` at `z` by up to
`C * k ^ (-1/2)`, and the bound holds for all `θ` at once.
`le_quotientDelTransversalityQuantity_swap`: where both components have
norm at least `c`, a lower bound `θ` for `s` gives `θ / C` for the swap,
since $\partial(1/f)=-\partial f/f^2$ and the derivative of that at a point
where $\partial f$ is small is $-\nabla\partial f/f^2$ up to
$2\,\partial f\otimes\partial f/f^3$. With it,
`exists_isUniformlyTransverseQuotientDel_add_of_jetNorm_le`, the form in which
issue 7 keeps condition 3: given a bound `B` on the `2`-jets of the readings
of `s` (from asymptotic holomorphy) there is `C ≥ 1` such that adding `t`
whose components have `2`-jet norms at most `λ ≤ ε / C` turns
`IsUniformlyTransverseQuotientDel ε η s` into
`IsUniformlyTransverseQuotientDel (2 * ε) (η / C - C * λ) (s + t)`. A
point in the region of `s + t` but not in that of `s` has both denominators
at least a third of `‖s‖`, so the swap lemma covers it.

**The local correction** (6e), the counterpart of `exists_local_correction_del`:

```lean
theorem exists_local_correction_quotientDel [Nonempty ι] (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ r₁ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z ∧
          jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).1) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x fun y ↦ (s y).1) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10),
          ContDiffAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z ∧
          jetNormAt ℝ 3 (D.reading k x fun y ↦ (s y).2) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x fun y ↦ (s y).2) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (ι ⊕ Sym2 ι), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p ≤
              D.quotientDelCutQuantity ε k
                (fun y ↦ ((s y).1, (s y).2 - D.quadraticPeakSection k x w y))
                ((D.chart k x).symm z)
```

Only the numerator is corrected, by 25i's `quadraticPeakSection`; the
correction of the denominator is the same statement for the swap. `r₁`
depends on `ε`, `B` and `n`. Proof: if `‖s x‖ < 3 * ε / 4` or
`‖(s x).1‖ < ‖s x‖ / 5`, then `w = 0`, since the cut-off quantity is
`ε / 16` on a ball of radius `rs` about the centre
(`exists_forall_quotientDelCutQuantity_eq_of_norm_lt`), and `δ₀ ≤ ε / 16`.
Otherwise, by the mean value inequality and the `1`-jet bound, the reading
of the denominator is at least `ε / 10` on the ball of radius
`R = min (1 / 2) (ε / (20 * max B 1))`. Both readings, divided by the
cut-off Gaussian and read in complex coordinates, have `3`-jets bounded by a
constant and `∂̄`-readings of size `O(k ^ (-1/2))` in `C²`
(`exists_forall_jetNormAt_reading_div_peakFunction_comp_le`), so the local
estimate on the ball of radius `R`
(`exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel_ball`) applies,
with `A = max (max C₁ 1) (10 / ε)`, and gives `w`; its `∂̄`-hypothesis holds
for `k` large by `eventually_mul_rpow_neg_half_le_div_log_pow`. Hence
`r₁ = min rs (R * min r₀ (1 / 2))`. Near the points of that ball, the
corrected numerator divided by the cut-off Gaussian is the divided numerator
minus `quadraticPerturbation w`, by 25i's
`reading_sub_quadraticPeakSection_eventuallyEq`, and the `2`-jet of its
reading is bounded by the Leibniz rule. The chart change of 6d
turns the alternative into the lower bound, and the constant is absorbed by
taking `p + 1`, as `exists_pos_forall_mul_div_log_pow_le` does; its
additive `C * k ^ (-1/2)` is at most half the lower bound for `k` large,
since `δ` is fixed before `k`.

**The global step** (6f). `exists_coloring_iteration_constants` and
`exists_forall_le_sum_of_coloring` apply with
`Q v y = D.quotientDelCutQuantity ε k v y`, the net of 25h with cover
radius `r₁`, and `exists_correction_quotientDel_of_separated`, the
counterpart of `exists_correction_pair_of_separated`, with the bounds of
`quadraticPeakSection` from 25i in place of those of `affinePeakSection`.

*The order of the constants.* The radius `r₁` of 6e depends on the bound
`B` of its hypotheses, and the net's counting constant `C₀` depends on its
cover radius `r₁`. So `B` must not depend on `C₀`, and it does not: the
size of the corrections is paid for by the iteration's constant, not by
`B`. The choices are made in this order, each from those before it.

1. `B₀`, for `k` large a bound on `D.jetNorm k 3` of both components of
   `s₀`, and on their `D.dbarJetNorm k 2` divided by `k ^ (-1/2)`, from
   their asymptotic holomorphy. Then `B`, the bound in the charts that
   `exists_forall_jetNormAt_le_of_forall_jetNorm_le` (order `2`) gives
   for sections whose norms are at most `B₀ + 1`.
2. `r₁`, `p` and `δ₀` from 6e for `ε` and `B`. The swap uses the same.
3. The net of 25h with cover radius `r₁`: its counting constant `C₀`, the
   exponent `m` and its colourings.
4. `K` from `exists_jetNorm_sum_quadraticPeakSection_le_of_coloring` for `C₀`,
   `m` and order `3`, and the constants `C₁`, `C₂`, `c₂` that
   `exists_correction_quotientDel_of_separated` gives for `B`, `C₀`, `m`.
5. The separation `R`, the sequence `b` and the `δ j`, from
   `exists_coloring_iteration_constants` with `max C₁ K` for `C₁` and
   `min δ₀ (min 1 lam)` for `δ₀`, `lam > 0` being the bound wanted on the
   `2`-jet of the corrections; its bound `b 0 ≤ δ₀ / 2` gives
   `b 0 ≤ 1 / 2` and `b 0 ≤ lam / 2`, and
   `max C₁ K * δ j ≤ b j - b (j + 1)`.

The coefficients at the centres of colour `j` have norm at most `δ j`.
The sum lemma of step 4, with `δ j` as the bound on the coefficients,
bounds the `3`-jet norm of the
correction of colour `j` by `K * δ j`, and its `∂̄` `2`-jet norm by
`K * δ j * k ^ (-1/2)`. Before colour `j` the numerator is that of `s₀`
minus the corrections of the earlier colours, so its norms are at most
`B₀ + K * ∑ j' < j, δ j' ≤ B₀ + b 0 ≤ B₀ + 1 / 2`, and the denominator is
that of `s₀`. The second iteration, with its own run of step 5, corrects
the other component in the same way. So the hypotheses of 6e hold with `B`
at every step of both iterations, whatever `C₀` is. Accordingly
`exists_correction_quotientDel_of_separated` gives, for `B`, first `r₁ > 0`
and then, for every `C₀` and `m`, its exponent and constants; it corrects
the points of the balls of radius `r₁` about the centres.

The iteration runs twice, first correcting the numerators, then, for the
swap, the denominators; the second keeps the first by
`abs_quotientDelCutQuantity_add_sub_le_jetNorm`, since its corrections have
`2`-jet norm at most `∑ j, C₁ * δ j`, which the constants make small. Both
keep conditions 1 and 2 with half their constant, by
`IsUniformlyTransversePair.add_of_jetNorm_le` and
`IsUniformlyTransverse.add_of_jetNorm_le`, as `Pair/Existence.lean` keeps
condition 2 while it corrects condition 1:

```lean
theorem IsUniformlyTransversePair.exists_isUniformlyTransverseQuotientDel
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    [Nonempty ι] (hg) (hJ : σ.Compatible J) (hα) (hρ₀ : 0 < ρ₀) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1))
    (hs₀' : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2))
    (hp₀ : IsUniformlyTransversePair J α η₀ s₀)
    (h₀ : IsUniformlyTransverse J α η₀ (fun k y ↦ (s₀ k y).1))
    (h₁ : IsUniformlyTransverse J α η₀ (fun k y ↦ (s₀ k y).2)) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y,
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1) ∧
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2) ∧
      IsUniformlyTransversePair J α (η₀ / 2) s ∧
      IsUniformlyTransverse J α (η₀ / 2) (fun k y ↦ (s k y).1) ∧
      IsUniformlyTransverse J α (η₀ / 2) (fun k y ↦ (s k y).2) ∧
      ∃ η > 0, D.IsUniformlyTransverseQuotientDel (η₀ / 2) η s
```

Its threshold `ε = η₀ / 2` is the constant of condition 1, so the two
conditions meet: condition 1 covers `‖s y‖ < η₀ / 2`, condition 3 the rest.
`exists_isUniformlyTransverseQuotientDel` composes it with
`RescaledUnitaryCharts.exists_isUniformlyTransversePair`: under the
hypotheses of the latter and `[Nonempty ι]`, a pair of asymptotically
holomorphic sequences with `η > 0` for conditions 1 and 2, and `η' > 0`
with `D.IsUniformlyTransverseQuotientDel η η' s`.

**The consequences** (6g), for asymptotically holomorphic components,
`0 < η`, `0 < η'` and `0 < κ`; these are the statements issue 7 consumes.

- `IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
  if `IsUniformlyTransversePair J α η s`, then for `k` large, at every `y`
  with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and `‖s k y‖ ≤ 2 * ‖(s k y).1‖`,
  `‖∂̄f y‖ < κ * ‖∂f y‖`. Proof: $s^0\partial f$ is
  $\ell\circ\partial s/s^0$ for the nonzero covector $\ell=(-s^1,s^0)$, so the
  right inverse of condition 1 bounds it below by $|s|\eta$ in the rescaled
  norm, while the same expression for $\bar\partial f$ is $O(|s|k^{-1/2})$.
  So no critical point of the pencil has `‖s k y‖ < η`, which with the
  `1`-jet bound puts the critical points at `rescaledDist` at least a
  constant from $B$.
- `IsUniformlyTransverseQuotientDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`,
  the counterpart of Giroux's Lemma 15 in 25n, with the same steps: if
  moreover `D.IsUniformlyTransverseQuotientDel η η' s`, there are `ρ₁ > 0`
  and `c > 0` such that for every `ρ > 0`, for `k` large, the set
  `Δ = {a | (s k a).1 ≠ 0 ∧ ‖s k a‖ ≤ 2 * ‖(s k a).1‖ ∧ ∂f a = 0}` is finite;
  distinct points of `Δ` are at `rescaledDist I k` at least `2 * ρ₁`; every
  `a ∈ Δ` has `η ≤ ‖s k a‖`, `c ≤ rescaledDist I k a b` for every zero `b`
  of `s k`, `η' * ‖v‖ ≤ ‖complexLinearPart (fderiv ℝ (D.quotientDelReading k a (s k)) 0) v‖`
  and `η' / 2 * ‖v‖ ≤ ‖fderiv ℝ (D.quotientDelReading k a (s k)) 0 v‖` for
  all `v`; and every `y` with `(s k y).1 ≠ 0`, `‖(s k y).2‖ ≤ ‖(s k y).1‖`
  and `κ * ‖∂f y‖ ≤ ‖∂̄f y‖` has some `a ∈ Δ` with `rescaledDist I k a y < ρ`.
  (With the swap, every point off $B$ is covered.) Steps: the first item
  gives `η ≤ ‖s k y‖`; `norm_quotientDelReading_zero` and the bound on
  `∂̄f` make the reading at `0` small, so the predicate gives the lower
  bound; the `3`-jet bound makes the derivative of the reading Lipschitz on
  a ball of fixed radius; `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`
  (#10137) gives the zero and its uniqueness, `quotientDelReading_eq_zero_iff`
  carries it to `∂f`, and `exists_forall_card_le_of_le_rescaledDist` gives
  finiteness. These are steps 1–5 of 25n for another reading; the issue that
  builds second of 6g and 25n makes the shared steps public lemmas about
  maps on a ball, used by both, instead of proving them twice.
- `exists_norm_zeroOnePart_pencilQuotient_le`: there is `C` such that, for
  `k` large, `(2π k)^(-1/2) * ‖∂̄f y‖ ≤ C * k ^ (-1/2)` wherever
  `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`.

Where `‖∂̄f y‖ < ‖∂f y‖` the kernel of `mfderiv` of `f` at `y` is symplectic
and `f` is regular there, by this library's
`TauCeti.SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt`
(`LinearAlgebra/Complex/DominantLinearPart/Symplectic.lean`, in Tau Ceti's namespace),
the linear core of part 64's `ZeroSet.lean`; issue 7 applies it directly
with the first two items for `κ = 1`, away from the balls about `Δ` that it
modifies, and adds no lemma for it here.

**Files and steps.**

- 6a, `Derivative/Basic.lean`: `pencilQuotient`, `quotientReading`,
  `quotientDelReading`, `quotientDelTransversalityQuantity`,
  `IsUniformlyTransverseQuotientDel`, `quotientDelCutQuantity`, their API
  and the two stability lemmas. 450 lines.
- 6b, `Analysis/Complex/QuotientDel/BadParameters.lean`: steps 1–3 of the
  local estimate. 450 lines.
- 6c, `Analysis/Complex/QuotientDel/Transverse.lean`: step 4 and
  `exists_forall_le_norm_or_le_norm_wirtingerDeriv_quotientDel`. 250 lines.
- 6d, `Derivative/ChartChange.lean`:
  `exists_le_quotientDelTransversalityQuantity_of_flat`,
  `le_quotientDelTransversalityQuantity_swap`,
  `exists_isUniformlyTransverseQuotientDel_add_of_jetNorm_le`. 400 lines.
- 6e, `Derivative/LocalCorrection.lean`: `exists_local_correction_quotientDel`.
  350 lines.
- 6f, `Derivative/Existence.lean`: `exists_correction_quotientDel_of_separated`,
  `IsUniformlyTransversePair.exists_isUniformlyTransverseQuotientDel`,
  `exists_isUniformlyTransverseQuotientDel`. 450 lines.
- 6g, `Derivative/CriticalPoints.lean`: the three consequences. 450 lines.

6a builds on merged files only; 6b on 25f of `design/stein-weinstein.md`
(for `quadraticPerturbation`); 6c on 6b; 6d on 6a; 6e on 6c, 6d and 25i;
6f on 6e and 25h; 6g on 6a. Issue 6 is the union of 6f and 6g. 25f, 25h
and 25i have no issues yet; the issues of 6b, 6e and 6f wait for theirs
once #3549 is split.

### `Geometry/Symplectic/Lefschetz/Perturbation.lean`

- The local modifications of *Decisions*, near base points and critical
  points, and the separation of critical values; the result is a section
  $s_k$ and a tame $J_k$ for which `[s⁰ : s¹]` is an `IsLefschetzPencil`
  with base set $s_k^{-1}(0)$, of cardinality $k^2m$, and whose model
  charts at the base points are Darboux charts.

### `Geometry/Symplectic/Lefschetz/FiberClosure.lean`

- `fiberClosure_eq_zeroSet`: the fibre closure over $[\alpha:\beta]$ is the
  zero set of $\beta s^0-\alpha s^1$; over a regular value this section
  satisfies part 64's zero-set criterion, so the fibre closure is a closed
  symplectic surface whose class is $\mathrm{PD}(c_1(L^{\otimes k}))$, and so
  represents $\mathrm{PD}(k[\omega])$ in real homology; it is connected
  over $[0:1]$ and $[1:0]$ by `Connectivity.lean` (over every regular value
  in `Pencil.lean`).
- `two_mul_genus_sub_two`: for a regular value with connected fibre
  closure $\Sigma$, embedded by `i`,
  $2g-2=mk^2+k\langle K\smile a,[M]\rangle$: *Adjunction*'s
  `TauCeti.SmoothEmbedding.adjunction_formula`, for a compatible structure
  that preserves $T\Sigma$ (built on a tubular neighbourhood of $\Sigma$ and
  extended by Tau Ceti's `TauCeti.SmoothTwoForm.Compatible.exists_compatible_eqOn`),
  with the normal orientations matched by *Adjunction*'s
  `shortExact_orientationAt_normalSpace`, and with $\Sigma\cdot\Sigma=\langle d_\Sigma\smile
  d_\Sigma,[M]\rangle=k^2m$ and $\langle c_1,i_*[\Sigma]\rangle=k\langle
  c_1\smile a,[M]\rangle$ from *Poincaré duals of submanifolds*
  (`DualClass/Basic.lean`: $d_\Sigma$ restricts to the Euler class of the normal
  bundle; `Orientation/DualClass.lean`), and the invariance of $c_1$ along
  the path of compatible structures.

### `Geometry/Symplectic/Lefschetz/Pencil.lean`

- `mkNonzero_eq_pr`: `Projectivization.mkNonzero ℂ 1` is the projection `pr` of *Complex
  blowup*'s incidence set composed with the inverse of its blowdown off
  $Z$, so `pr` extends it across the exceptional divisor, as a submersion
  there.
- The iterated blowup $\widetilde M$ of *Decisions*, with its form, its
  blowdown map $\beta$, the Lefschetz fibration $\tilde\pi$ with
  $\tilde\pi=\pi\circ\beta$ off the exceptional divisors, and
  `IsReversedProjectiveSum oM oM̃ (k ^ 2 * m)`.
- `card_criticalPoints`: $\ell=3mk^2+2k\langle K\smile a,[M]\rangle+\chi(M)$,
  from `IsLefschetzFibration.eulerChar_eq`, `IsReversedProjectiveSum.eulerChar_eq`
  and `two_mul_genus_sub_two`; the fibres of $\tilde\pi$ are the fibre
  closures, since `pr` meets each exceptional divisor once, so all of them
  are connected by `nonempty_diffeomorph_fiber`.
- **Milestone** `exists_isLefschetzPencil`: under the setting, for every
  integral lift `a` and compatible `J`, for all sufficiently large `k`
  (`∀ᶠ k in Filter.atTop`) there are a tame structure `J'`, a finite set
  `B : Finset M` with `B.card = m * k ^ 2` and `π` with `IsLefschetzPencil ω J' B π`,
  such that every fibre closure over a regular value is a closed connected
  symplectic surface representing $\mathrm{PD}(k[\omega])$ in real
  homology, of genus `g` with `2 * g - 2 = m * k ^ 2 + k * ⟨K ⌣ a, [M]⟩`;
  and a symplectic four-manifold `M̃ : Type`, with
  `IsReversedProjectiveSum oM oM̃ (m * k ^ 2)`, a tame structure and a
  Lefschetz fibration on it agreeing with `π` under the blowdown off the
  exceptional divisors, whose number of critical points is
  `3 * m * k ^ 2 + 2 * k * ⟨K ⌣ a, [M]⟩ + eulerChar M`. Its docstring ends
  with the line Milestone: *Donaldson's Lefschetz pencil theorem in dimension
  four*.

The milestone is stated with the hypotheses of the page: closed connected,
dimension four, $[\omega]$ integral; the number of singular fibres is the
number of critical points, since `injOn_criticalPoints` puts at most one in
a fibre.

## What the part uses

- Tau Ceti: `IsRegularPoint`, `IsRegularValue`, regular fibres
  (`Geometry/Manifold/RegularValue/ManifoldLevel.lean`); Morse and
  Morse–Bott functions (`Geometry/Manifold/Morse/Projectivization.lean`,
  `Morse/Submersion.lean`, `Morse/Bott/Submersion.lean`,
  `Morse/Bott/Inequalities.lean`); Euler characteristics
  (`AlgebraicTopology/Cellular/EulerCharacteristic/`); connected sums
  (`Geometry/Manifold/ConnectedSum/`); Euler numbers of sections
  (`Geometry/Manifold/VectorBundle/Section/EulerNumber.lean`); Darboux charts
  and compatible structures.
- *Asymptotically holomorphic sections*: the files listed under *The
  transversality for pairs*.
- *Symplectic blowup*: `Weight/Basic.lean`, and the comparison with the complex
  blowup in `Normalized/Weight.lean`.
- *Complex blowup*: `Model.lean` (`pr`), `Basic.lean`, `ConnectedSum/Basic.lean`.
- *Poincaré duals of submanifolds*: `DualClass/Basic.lean`,
  `Orientation/DualClass.lean`.
- *Parallel transport*: `RadialTrivialization.lean`.
- *Stein and Weinstein structures*, for issue 6 only: `quadraticPerturbation`
  (25f, `Analysis/Complex/QuadraticPerturbation.lean`), the separated
  nets of any radius (25h, `AsymptoticallyHolomorphic/SeparatedNet.lean`) and
  `quadraticPeakSection` (25i,
  `AsymptoticallyHolomorphic/QuadraticPeakSection.lean`).
- The library's `Analysis/Complex/Avoidance.lean`
  (`exists_infDist_iUnion_image_ge`), for issue 6.
- Merged: *Adjunction* (`adjunction_formula`), *First Chern number*
  (`chernNumber`, on Tau Ceti's `TauCeti.firstChernClass`), *First Chern
  class of nondegenerate forms* (invariance of $c_1$), *Complex projective space* (`fubiniStudyForm`), the library's
  `Topology/VectorBundle/Orientation/Whitney.lean`.

Mathlib, Tau Ceti and this library were searched at the pinned versions for
Lefschetz fibrations and pencils, for the Euler characteristic of a fibre
bundle or of a connected sum, and for the local model $z_1^2+z_2^2$: none
has them. Tau Ceti has the Morse–Bott Euler equality, the Morse moment
function on projective space and the signed count of zeros used above.

## Building issues

In this order; sizes are estimates. All are sub-issues of #3295, *Build the
part Lefschetz pencils*.

| # | Issue | Files | Waits for | Size |
|---|---|---|---|---|
| 1 | Maps with dominant complex-linear part | `Dominant.lean` | — | 200 |
| 2 | Euler characteristic of connected sums; iterated sums with $\overline{\mathbb CP}{}^2$ | `ConnectedSum/EulerCharacteristic.lean`, `ConnectedSum/Iterate.lean` | — | 300 |
| 3 | Lefschetz fibrations and pencils, local models | `Basic.lean`, `Model.lean` | — | 400 |
| 4 | The Euler characteristic of a Lefschetz fibration | `Lefschetz/EulerCharacteristic.lean` | 3; *Parallel transport* `RadialTrivialization.lean` | 400 |
| 5 | Transversality of pairs | `Transversality/Pair.lean` | 1; *Asymptotically holomorphic sections* up to `GlobalTransversality.lean` | 500 |
| 6 | Transversality of the derivative of the quotient, split into 6a–6g | `Transversality/Derivative/`, `Analysis/Complex/QuotientDel/` | 5; *Stein and Weinstein structures* 25f, 25h, 25i; 6a–6g as in its section | — |
| 7 | Holomorphic models near base and critical points | `Perturbation.lean` | 3, 6 | 500 |
| 8 | The pencil on $M$ | `FiberClosure.lean` | 7; *Asymptotically holomorphic sections* `ZeroSet.lean`, `Connectivity.lean`; *Poincaré duals of submanifolds* `DualClass/Basic.lean`, `Orientation/DualClass.lean` | 400 |
| 9 | The fibration on the blowup and the milestone | `Lefschetz/Pencil.lean` | 2, 4, 8; *Symplectic blowup* `Weight/Basic.lean`, `Normalized/Weight.lean`; *Complex blowup* `Model.lean`, `ConnectedSum/Basic.lean` | 400 |

Issues 1, 2 and 3 can start once this design is merged; the issue that splits #3295 names, for each issue
of another part above, the issue of that part's design that builds it, once
those designs (#3290, #3284, #3280, #3278) are merged.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Definition 7.4.10, Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000].
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate
  Studies in Mathematics 20, AMS (1999), §8.2.
