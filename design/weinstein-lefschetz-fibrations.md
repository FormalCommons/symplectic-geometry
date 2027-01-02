# Weinstein Lefschetz fibrations

The detailed design of part 80 of `DESIGN.md`, *Weinstein Lefschetz
fibrations*. It fixes the files of the part, their definitions and API, the
Lean statements of its three milestones, the route of each long proof, what
it takes from Tau Ceti, Mathlib and the other parts, and the building issues
in an order in which they can be done.

The milestones are the items `38Z5X` *Abstract Weinstein Lefschetz
fibration* (statement `1JFZD@1`), `YPP90` *Vanishing cycles of a Stein
Lefschetz fibration* (statement `PKEGN@1`) and `C0HHM` *Lefschetz fibrations
on Weinstein domains* (statement `V393T@1`). The source is Giroux–Pardon
[GirouxPardon2017], read in the authors' arXiv version 1411.6176v3:
Definition 1.9, Theorem 1.10 and §6 (Theorem 6.1, Proposition 6.2,
Definitions 6.3 and 6.4, Lemmas 6.5 and 6.6). Weinstein's handles
[Weinstein1991] and Cieliebak–Eliashberg's Theorem 1.1 (a)
[CieliebakEliashberg2012] were not read for this design; both keys are on
the **Sources not read** line of `## Items of the plan` in `ERRATA.md`, and
the design uses neither as a quoted result: the handle attachment is built
here, and the first step of the existence theorem takes the library's own
finite route (see `Weinstein/Stein/Deformation.lean`).

Paths of Tau Ceti files are relative to `.lake/packages/TauCeti/TauCeti/`,
and every Tau Ceti name below was checked at the pinned commit
`cfcbe3fbcc2f`. Paths of new files are under `SymplecticGeometry/`. A new
name without a namespace is in `SymplecticGeometry`.

## Signs and setting

- **Forms and primitives.** The library's Weinstein structures
  (`SymplecticGeometry.IsWeinsteinStructure`,
  `SymplecticGeometry.IsWeinsteinDomain`) have a Liouville field `X` of `ω`
  and the primitive $\lambda=\iota_X\omega$ with $d\lambda=\omega$. Tau
  Ceti's exact Lagrangian maps
  (`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap`,
  `Geometry/Symplectic/Lagrangian/Exact.lean`) and contactization
  (`Geometry/Contact/Contactization.lean`) are written for a one-form
  $\theta$ with $\sigma=-d\theta$. So the part always passes
  $\theta=-\lambda$: a map $L$ is exact for the plan, with
  $dh=L^*\lambda$, exactly when it is Tau Ceti's exact Lagrangian map for
  $\theta=-\lambda$ with primitive $-h$. The lemma
  `TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff`
  (`Geometry/Symplectic/Lagrangian/Exact.lean`), stated for any one-form,
  says this once; no statement elsewhere repeats the sign.
- **The plane.** On $\mathbb C$, with $z=x+iy$, the part uses the form
  $2\,dx\wedge dy$, the field $\frac12(x\partial_x+y\partial_y)$ and the
  function $|z|^2$, as the plan does, so that
  $\iota_X\omega=r^2d\theta$. The library's radial Weinstein structure
  `SymplecticGeometry.isWeinsteinStructure_constSmooth_norm_sq`
  (`Weinstein/Basic.lean`) is stated for a symplectic vector space with the
  field $x/2$ and $\|x\|^2$; on $\mathbb C$ its form is taken to be
  $2\,dx\wedge dy$, that is $2$ times `TauCeti.stdComplexSymplecticForm`, and
  `Stabilization.lean` records this as `stdPlaneForm` with the lemma that
  the radial primitive on the circle of radius $\sqrt N$ is $N\,d\theta$.
  Giroux–Pardon use $-J^*d(\frac12|z|^2)$, which is the same one-form.
- **Tau Ceti's products of Liouville manifolds.** `DESIGN.md` names
  `TauCeti.IsLiouvilleCompletion.exists_prod` and
  `IsLiouvilleCompletion.prod_setOf_add_le`
  (`Geometry/Symplectic/Liouville/Prod.lean`). The stabilization does not
  need them: the fibre is carried as a Weinstein manifold (Decision 1), the
  product of two Weinstein structures is again one (`Weinstein/Prod.lean`),
  and its regular sublevel $\{f_0+|z|^2\le 0\}$ is a Weinstein domain by
  the library's `IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`.
  From Tau Ceti's product file only the Liouville property of the product
  field is used, through
  `TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`
  (`Geometry/Symplectic/Manifold/Prod.lean`). Tau Ceti's
  `prod_setOf_add_le` asks for functions that vanish on the domains, which
  $f_0$ and $|z|^2$ do not; no normalization on $\mathbb C$ is then needed.
- **Dimensions.** The total space has dimension $2(k+1)$ and the fibre
  $2k$, with $k\ge 0$. The spheres are
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1`, with Mathlib's
  manifold structure over `𝓡 k`; for $k=0$ this is the two points $\pm1$.
  The orthogonal group is `Matrix.orthogonalGroup (Fin (k + 1)) ℝ`, acting
  on the sphere by `EuclideanSpace` isometries.

## Decisions

1. **The fibre is a Weinstein manifold with a regular level.** The plan's
   fibre is a Weinstein domain of dimension $2k$. The library's
   `IsWeinsteinDomain` lives on a manifold over `𝓡∂ (n + 1)` and so has
   dimension at least one, while for $k=0$ the fibre is a finite set of
   points. The stabilization is built in the completion of the fibre in any
   case. So an abstract fibration carries a boundaryless manifold $M_0$ of
   dimension $2k$ with a Weinstein structure $(\omega_0,X_0,f_0)$, $f_0$
   Morse, $0$ a regular value, and every critical point in $\{f_0<0\}$;
   the fibre is the sublevel $\{f_0\le0\}$. This is the plan's object: for
   $k\ge1$, `IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_fibre`
   shows the sublevel is a Weinstein domain, and
   `IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration_of_fibre`
   shows every compact Weinstein domain with a Morse function and exact
   Lagrangian spheres in its interior arises so, through the completion
   (`IsWeinsteinDomain.exists_isWeinsteinStructure_completion`,
   `criticalPoints_completion_eq_image`,
   `isManifoldNondegenerateCriticalPoint_completion_iff`,
   `preimage_Iic_completion_eq_range`). The normalization $f_0=0$ on
   $\partial W_0$ of the plan is then built in. For $k=0$ the fibre is a
   finite set $\{f_0\le0\}$ of points, with $\omega_0=0$ and $X_0=0$, and a
   vanishing cycle is an ordered pair of distinct points of it.
2. **Morse functions.** The library's Weinstein structures allow
   birth–death points. The fibre asks for Tau Ceti's `TauCeti.IsMorse` of
   $f_0$, and the total space and every domain that the existence theorems
   produce have Morse functions, stated with `TauCeti.IsMorse` on the
   interior, so that the milestones say no less than the plan. Tau Ceti's
   `TauCeti.IsWeinstein` (`Geometry/Symplectic/Weinstein/Basic.lean`) has
   a Morse condition, but it is a structure on a Liouville completion with
   a primitive and a Riemannian metric, not on a domain, and the library's
   Weinstein API (flows, homotopies, handles, the Stein route) is written
   for `IsWeinsteinStructure`; so the part adds `TauCeti.IsMorse` as a
   separate hypothesis rather than moving to `TauCeti.IsWeinstein`, and
   adds no Morse field to `IsWeinsteinDomain`.
3. **"Given up to $O(k+1)$" and "defined up to deformation".** A vanishing
   cycle is carried as a parametrization, a smooth embedding of the sphere;
   two parametrizations that differ by an element of the orthogonal group
   are identified by `OrthogonalReparamRel`, and the total space is a
   predicate, `IsTotalSpace`, not a function. Its three theorems say what
   the plan means: a total space exists
   (`IsAbstractWeinsteinLefschetzFibration.exists_isTotalSpace`), any two
   are deformation equivalent (`IsTotalSpace.deformationEquivalent`), and
   the predicate depends on each cycle only through its class
   (`isTotalSpace_congr_rel`). The deformation equivalence is that of part
   77, *Stein domains*, in `Weinstein/Deformation.lean`; this file uses it
   only as an equivalence relation invariant under isomorphism of domains,
   and writes it `AreDeformationEquivalent` where a statement needs a name.
   If `design/stein-domains.md` names it otherwise, its name replaces this
   one here.
4. **Handle attachment in a boundaryless manifold.** The library's
   `Weinstein/Handle/` files work inside one Weinstein manifold, and
   neither library glues Weinstein manifolds. Tau Ceti glues manifolds along
   open subsets (`Geometry/Manifold/Gluing/GlueData.lean`:
   `TopCat.GlueData.chartedSpace`, `TopCat.GlueData.IsCompatible.isManifold`,
   and `Gluing/Map.lean` for maps out of the glued space), for
   boundaryless pieces on one model. So the attachment glues the
   completion of the domain to an open piece of the standard handle of
   `Handle/Model.lean` along an open set, both boundaryless and modelled on
   `EuclideanSpace ℝ (Fin (2 n))`, and the new domain is the regular
   sublevel of the glued function. Attachment is characterized by
   `IsCriticalHandleAttachment`, a predicate on a Weinstein structure
   $(\omega',X',F')$ on a boundaryless $M'$, two regular levels $c<c'$ and
   an embedding of the old domain onto $\{F'\le c\}$; the rest of the part
   uses only the predicate and its existence and uniqueness theorems.
5. **Uniqueness of the attachment over an interval.** Giroux–Pardon's
   Lemma 6.6 says that a space of attachments is weakly contractible. The
   part needs only that two attachments along the same spheres, and more
   generally attachments along a smooth family of domains and Legendrian
   isotopies, give deformation equivalent domains: the case of $\partial
   D^1$ extended over $D^1$. `ERRATA.md` records this as a difference
   (*Giroux–Pardon's Lemma 6.6 only over an interval*).
6. **The second half of the passage to a Stein domain.** `DESIGN.md`
   leaves the choice between two routes to this file. It takes the first:
   carry paths along the constructions that the Stein side already uses.
   `IsWeinsteinStructure.exists_isSteinStructureOn_top_smul`
   (`Stein/FiniteType.lean`), with
   `isWeinsteinHomotopy_one_sub_mul_add_mul` (`Rescale.lean`), already
   joins the end of the finite homotopy to a Stein structure on the whole
   completion by a Weinstein homotopy once the statement that
   `Stein/Domain.lean` uses returns the witnesses of its call; then only
   the step of `Stein/Level.lean` (`mpullbackDCSegment`,
   `IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq`) needs a new
   path, a deformation of domains rather than a homotopy of the
   completion (`Stein/Deformation.lean`, *Second half*). Giroux's
   Theorem 17 would need a new path of Liouville forms on the domain and
   its own gradient-like estimates, which nothing in the library provides.
7. **File names.** `DESIGN.md` names
   `Weinstein/Stein/DomainDeformation.lean`, which with the existing
   `Weinstein/Stein/Domain.lean` would be a `Foo.lean`/`FooBar.lean` pair;
   the file is `Weinstein/Stein/Deformation.lean`. The steps of the
   proposition on vanishing cycles and of the handle attachment get files
   of their own whose names do not extend `VanishingCycle` or `Domain`.
8. **Three homes of Lefschetz fibrations.** `Symplectic/Lefschetz/` (part
   66) is about Lefschetz pencils and fibrations of closed symplectic
   four-manifolds over $\mathbb CP^1$, with $J$-holomorphic charts;
   `Complex/SteinLefschetz/` (part 79) is about holomorphic maps from a
   complex domain with corners onto the disc, with no symplectic form; and
   `Weinstein/Lefschetz/` (this part) is about abstract fibrations, which
   are no maps at all but a fibre and a list of spheres, and their total
   spaces, built from Weinstein handles. They share only the local model,
   and each folder sits with the structures it builds on, so they stay
   apart.

## Files and declarations

### `Geometry/Symplectic/Weinstein/Prod.lean`

The product of two Weinstein structures, on boundaryless manifolds $M$
and $N$: the form $\mathrm{pr}_1^*\omega+\mathrm{pr}_2^*\tau$, the product
field and the function $f\circ\mathrm{pr}_1+g\circ\mathrm{pr}_2$.

- `IsWeinsteinStructure.prod`: the product is a Weinstein structure. The
  form is symplectic (Tau Ceti's product forms of
  `Geometry/Symplectic/Manifold/Prod.lean`, pointwise the direct sums of
  `Geometry/Symplectic/Prod/Basic.lean`), the field is Liouville by
  `TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`
  and complete as a product of complete fields, the sum is proper and
  bounded below, generalized Morse as a sum where one factor is Morse
  (`IsGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd`,
  `Morse/BirthDeath/Prod.lean`), and
  the quantitative gradient-like inequality adds.
- The critical points of the sum, their Morse indices, and the sum of two
  Morse functions being Morse are Tau Ceti's
  `criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd`,
  `manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd` and
  `IsMorse.comp_fst_add_comp_snd_chartedSpaceProd`
  (`Geometry/Manifold/Morse/Prod.lean`); the file adds none of them.

### `Geometry/Symplectic/Weinstein/Lefschetz/Basic.lean`

- `IsVanishingCycle ω₀ X₀ f₀ L`, for
  `L : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M₀` and a Weinstein
  structure $(\omega_0,X_0,f_0)$, which the predicate includes: a smooth
  embedding (`Manifold.IsSmoothEmbedding`) into $\{f_0<0\}$ that is an
  exact Lagrangian map for $\theta=-\iota_{X_0}\omega_0$ with some
  primitive. API: `isVanishingCycle_iff`, `IsVanishingCycle.comp_orthogonal`
  (precomposition with an element of the orthogonal group keeps it),
  `IsVanishingCycle.exists_primitive`, and
  `IsVanishingCycle.primitive_unique` (two primitives differ by a
  constant for $k\ge1$, by Tau Ceti's
  `IsExactLagrangianMap.exists_eq_add_const`; for $k=0$ by any function on
  the two points).
- `OrthogonalReparamRel L L'`: $L'=L\circ A$ for an element $A$ of the
  orthogonal group; an equivalence relation
  (`orthogonalReparamRel_equivalence`).
- `IsAbstractWeinsteinLefschetzFibration ω₀ X₀ f₀ L`, for
  `L : Fin m → sphere … → M₀`: `IsWeinsteinStructure ω₀ X₀ f₀`,
  `TauCeti.IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k))) f₀`,
  `IsRegularValue … f₀ 0`, the critical points of $f_0$ lie in
  $\{f_0<0\}$, and each `L j` is a vanishing cycle. This is the milestone
  definition; its docstring ends with the line for `38Z5X` (`1JFZD@1`),
  saying that the total space is in `TotalSpace.lean`.
- `IsAbstractWeinsteinLefschetzFibration.isCompact_fibre`: the fibre
  $\{f_0\le0\}$ is compact.
- `IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_fibre` (for
  $k\ge1$) and
  `IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration_of_fibre`:
  the agreement with the plan's fibre, Decision 1.
- `isAbstractWeinsteinLefschetzFibration_dim_zero`: an example for $k=0$, a
  finite discrete $M_0$ with one cycle through two points; and
  `IsAbstractWeinsteinLefschetzFibration.of_isEmpty`, no cycles.

Uses: `Weinstein/Basic.lean`, `Weinstein/Completion.lean`; Tau Ceti's
`Lagrangian/Exact.lean`, `Geometry/Manifold/Morse/Basic.lean`, and its
scalar regular sublevels
(`Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean`).

### `Geometry/Symplectic/Weinstein/Lefschetz/Stabilization.lean`

For an abstract fibration, the Weinstein structure
$(\omega_0\oplus2\,dx\wedge dy,\ X_0+\tfrac12 z,\ f_0+|z|^2)$ on
$M_0\times\mathbb C$, its domain $W=\{f\le0\}$, and the Legendrian spheres
$\Lambda_j'$ in $\partial W$.

- `stdPlaneForm`, with `isWeinsteinStructure_stdPlane` (the case of
  `isWeinsteinStructure_constSmooth_norm_sq`) and
  `stdPlaneForm_circle`: on the circle of radius $\sqrt N$ the
  primitive is $N\,d\theta$.
- `LefschetzStabilization.form`, `LefschetzStabilization.field`,
  `LefschetzStabilization.function`, with their `_apply` lemmas, and
  `IsWeinsteinStructure.lefschetzStabilization`
  (from `IsWeinsteinStructure.prod`),
  `LefschetzStabilization.isMorse_function`,
  `LefschetzStabilization.criticalPoints_function` (the points
  $(p,0)$, $p$ critical for $f_0$) and
  `isRegularValue_stabilization_zero`.
- `IsAbstractWeinsteinLefschetzFibration.isWeinsteinDomain_stabilization`:
  the sublevel $\{f\le0\}$ is a compact Weinstein domain over
  `𝓡∂ (2 * k + 1 + 1)`, with a Morse function on its interior, by
  `IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`.
- `legendrianLift (L j) (h j) N j : sphere … → M₀ × ℂ`,
  $u\mapsto(L_j u,\sqrt N e^{i(2\pi j/m-h_j(u)/N)})$, and its theorems:
  it is a smooth embedding (`isSmoothEmbedding_legendrianLift`), the
  primitive $\lambda$ pulls back to zero along it
  (`mpullback_interior_legendrianLift`: through Tau Ceti's
  `TauCeti.SmoothForm.mpullback_prodMk_contactization` and
  `isHorizontalMap_contactization_iff` for $\theta=-\lambda_0/N$, composed
  with the map $(w,t)\mapsto(w,\sqrt Ne^{it})$, which pulls
  $\lambda_0+N\,d\theta$ back to $N(dt-\theta)$), $f>0$ on its image once
  $N>-\min f_0$ (`stabilizationFunction_legendrianLift_pos`), and for $N$
  large the angles of different $j$ lie in disjoint arcs
  (`exists_disjoint_range_legendrianLift`, from the boundedness of the
  $h_j$ on the compact sphere).
- `flowDown`: the point where the backward orbit of the stabilization field
  meets $\{f=0\}$, as `Flow.levelCrossingTime` of the flow with the library's
  `exists_nonpos_flow_apply_eq` and `mapsTo_flow_levelCrossingTime`
  (`Handle/AttachingSphere/Basic.lean`), applied on the bands
  $\{0\le f<c\}$, which are compact and hold no critical point, so that each
  backward orbit from $\{f\ge0\}$ reaches $\{f=0\}$; it is smooth where the
  orbit meets the level by `contMDiffOn_flow_levelCrossingTime_of_isRegularValue`
  (`Handle/StableDisc.lean`), at the regular value $0$.
- `attachingLegendrian L h N j := flowDown ∘ legendrianLift …`, as a map
  into the boundary of the domain, with
  `isSmoothEmbedding_attachingLegendrian`,
  `isHorizontalMap_attachingLegendrian` (horizontal for the kernel of the
  filling contact form `fillingContactForm`, the form of
  `exists_attachingSphere`: along the flow the primitive is multiplied by
  $e^t$, and $\lambda(X)=0$ kills the term of the varying time) and
  `pairwise_disjoint_range_attachingLegendrian`. For $k=0$ these are
  pairs of points on the boundary circles.
- `attachingLegendrian_comp_orthogonal`: precomposing $L_j$ with $A$
  precomposes the sphere with $A$, the primitive becoming $h_j\circ A$.

### `Geometry/Symplectic/Weinstein/Handle/Domain.lean`

Attaching critical Weinstein handles to a compact Weinstein domain
$(W,\sigma,Y,f,c)$ of dimension $2(k+1)$ along
`Λ : Fin m → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → W`, disjoint
smooth embeddings into $\partial W$, horizontal for the kernel of
`fillingContactForm`.

- `IsCriticalHandleAttachment σ Y f c Λ ω' X' F' c₀ c₁ e`: $(\omega',X',F')$
  is a Weinstein structure on a boundaryless $M'$ of dimension $2(k+1)$;
  $c_0<c_1$ are regular values, and $(\omega',X',F')$ is an elementary
  Weinstein cobordism between them (`IsElementaryWeinsteinCobordism`,
  `Handle/Cobordism.lean`); $e:W\to M'$ is a smooth embedding onto
  $\{F'\le c_0\}$, with $e^*\omega'=\sigma$, $de(Y)=X'\circ e$, mapping the critical points of $f$ onto those of
  $F'$ in $\{F'\le c_0\}$ with the same nondegeneracy and indices (the functions
  themselves need not correspond: the construction uses the completion,
  whose function differs from $f$ on a collar); the critical points of $F'$ in
  $\{c_0\le F'\le c_1\}$ are $m$ nondegenerate points $p_j$ of index $k+1$,
  indexed bijectively by `Fin m`; the stable set of $p_j$ meets
  $\{F'=c_0\}$ in $e(\Lambda_j(S^k))$; and $e\circ\Lambda_j$ is a
  smooth embedding that defines the same framing (`FramingRel`,
  `SmoothEmbedding/Framing.lean`) as a smooth embedding $\gamma_j$ that is an
  attaching sphere of $p_j$ at $c_0$ (`IsWeinsteinStructure.IsAttachingSphere`,
  `Handle/AttachingSphere/Parametrized.lean`):
  $u\mapsto\varphi_{\tau(u)}(D.\iota(s\,L u))$, carried down to the level
  along the flow $\varphi$, for a local stable disc $D$ at $p_j$, a
  continuous linear equivalence $L:\mathbb R^{k+1}\to E^s$ onto the stable
  subspace with $-H(Lu,Lu)=|u|^2$, $H$ the Hessian of $F'$ at $p_j$ in the
  chart at $p_j$ (`IsGradientLike.exists_continuousLinearEquiv_stableSubspace`),
  and $s>0$ with $s\,\|L\|<\rho'$ for a radius $\rho'\le D.\rho$ on
  which $-H\circ D.\pi$ decreases strictly along the forward orbits, with
  negative derivative, as in
  `LocalStableDisc.exists_forall_flow_strictAntiOn`, with $D.\iota(Lv)$,
  $|v|\le s$, in an open set whose points of the stable set lie on the
  disc, and with the sphere $D.\iota(s\,Lu)$ above $c_0$. With these choices
  the sphere is a level of a function decreasing along the orbits, so
  each orbit of the stable set crosses it once, and the carried-down map
  is an injective immersion onto the stable set on the level
  (`IsAttachingSphere.range_eq`). A linear isometry
  for the chart's norm does not do: in a skewed chart the orbits of the
  linearized field cross every small round sphere twice. The radius is
  small because the disc describes the stable set only near $p_j$. Two
  such $L$ differ by an orthogonal map of $\mathbb R^{k+1}$, which
  `FramingRel` allows. The new domain is
  $\{F'\le c_1\}$, a Weinstein domain by
  `isWeinsteinDomain_scalarRegularSublevel`.
- `IsCriticalHandleAttachment.isMorseOn`: if $f$ is Morse on the interior,
  so is $F'$ on $\{F'<c_1\}$.
- `IsCriticalHandleAttachment.comp_orthogonal`: the predicate for
  $\Lambda_j\circ A$ is the predicate for $\Lambda_j$.
- `IsWeinsteinDomain.exists_isCriticalHandleAttachment`: existence
  (`Handle/Glue.lean` builds it). This is Weinstein's theorem
  [Weinstein1991], not read; the docstring says that the construction
  follows Giroux–Pardon's account in §6 and Cieliebak–Eliashberg's
  standard handle.
- `IsCriticalHandleAttachment.areDeformationEquivalent`: uniqueness,
  Decision 5 (`Handle/Uniqueness.lean` proves it): for a smooth family of
  domains over $[0,1]$ and a Legendrian isotopy of the spheres, the new
  domains at the two ends are deformation equivalent; the docstring says
  how it differs from Giroux–Pardon's Lemma 6.6.

How it relates to the existing files: `Handle/Cobordism.lean` gives the
elementary cobordism that the predicate asks for,
`Handle/AttachingSphere/` the attaching spheres and their Legendrian
property, and `Handle/Attachment.lean` moves sublevels inside one
manifold along the Liouville flow; the uniqueness uses it to put two
attachments on one level. None of them builds a new manifold.

### `Geometry/Symplectic/Weinstein/Handle/Glue.lean`

The construction, in four steps, each a public lemma:

1. *Legendrian neighbourhoods.* Tau Ceti's
   `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_mpullback_eq_of_isLegendrianImmersion`
   (`TauCeti/Geometry/Contact/Legendrian/Germ.lean`) applied to $\Lambda_j$
   in $\partial W$ and to the attaching sphere of the standard handle of
   index $n$ (`modelHandle n 0 a b`, `modelHandleField n 0`,
   `Handle/Model.lean`; its sphere is in
   `range_modelDisc_inter_preimage_modelHandle_neg`) in its lower level
   gives a strict contactomorphism between neighbourhoods of the two
   spheres that carries one parametrization to the other. For $n=1$ the
   spheres are pairs of points on circles and the neighbourhoods are
   arcs, parametrized by the flow of the Reeb field; the step treats this
   case directly if the neighbourhood theorem needs positive dimension.
2. *Flow-out.* A strict contactomorphism between hypersurfaces transverse
   to two Liouville fields extends, by conjugating the flows, to a
   symplectomorphism between their flow-out sets that carries one field
   to the other (`exists_symplectomorph_flowOut`, in
   `Liouville/Collar.lean`; the flow-out charts are the Liouville collars
   of the two hypersurfaces on a common domain).
3. *Gluing.* The completion of $W$ minus the forward flow-out of closed
   neighbourhoods of the spheres, and an open piece of the handle, are
   glued along the open flow-out sets of step 2 with Tau Ceti's
   `TopCat.GlueData.chartedSpace` and `IsCompatible.isManifold`; the glued
   space is Hausdorff because the overlap is closed in each piece after
   the removal (`t2Space_glued` of the file). The forms and fields glue
   because step 2 carries one to the other.
4. *The function.* A function on the glued manifold, gradient-like for the
   glued field, with the critical points of $f$ and one point of index $n$
   for each sphere: on each piece the given function, and in the overlap a
   combination $\chi F+(1-\chi)G$ with $\chi$ a function of the Liouville
   time, increasing along the field, so that the quantitative gradient-like
   condition, convex in the function for a fixed field, holds
   (pointwise, as in the proof of `IsGradientLike.one_sub_smul_add_smul`,
   `Geometry/Manifold/Morse/GradientLike/Local.lean`) and the extra term
   $(F-G)\,d\chi(X)$ has a sign. The glued field is neither complete nor the function
   proper, so the sublevel $\{F'\le c_1\}$ is made a domain by
   `isWeinsteinDomain_scalarRegularSublevel_of_subset`, new in
   `Weinstein/Basic.lean`: the statement of
   `IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel` with the
   conditions of a Weinstein structure asked only on an open set that contains the sublevel.
   The $M'$ of the predicate is then the completion of that domain
   (`exists_isWeinsteinStructure_completion`), whose sublevel at the top
   level is the domain again (`preimage_Iic_completion_eq_range`).

### `Geometry/Symplectic/Weinstein/Handle/Uniqueness.lean`

The uniqueness of Decision 5. Along a family, steps 1–4 of `Glue.lean`
are done with parameters (Tau Ceti's Legendrian neighbourhoods are stated
for one embedding, so the file proves the parametric version by the same
route as the library's `LegendrianNeighborhood.lean`), giving a deformation
of the new domains. Two attachments for the same data are compared as
Giroux–Pardon do in the first part of the proof of Lemma 6.6: the
Liouville fields near the critical points are moved to the standard model
in a Darboux chart, then the stable discs are moved onto the cores, and
what is left is a homotopy of functions for a fixed field, convex by
`IsGradientLike.one_sub_smul_add_smul`; Weinstein homotopies become
deformations of domains by `IsWeinsteinHomotopy.exists_diffeotopy_preimage_Iic_eq`
(`Weinstein/SublevelIsotopy.lean`).

### `Geometry/Symplectic/Weinstein/Lefschetz/TotalSpace.lean`

- `IsTotalSpace ω₀ X₀ f₀ L (σ' Y' f' c')`: for some primitives $h_j$ and
  some admissible $N$ (`exists_disjoint_range_legendrianLift`), the domain
  $(W',\sigma',Y',f',c')$ is isomorphic to the new domain of an
  `IsCriticalHandleAttachment` of the stabilization along
  `attachingLegendrian L h N`.
- `IsAbstractWeinsteinLefschetzFibration.exists_isTotalSpace`: a total
  space exists, compact, of dimension $2(k+1)$, with a Morse function.
- `IsTotalSpace.areDeformationEquivalent`: two total spaces, for any
  choices of primitives, of $N$ and of the attachment, are deformation
  equivalent. Changing $h_j$ by a constant or $N$ along an interval moves
  the spheres by a Legendrian isotopy in the boundary of one domain, so
  `IsCriticalHandleAttachment.areDeformationEquivalent` applies.
- `isTotalSpace_congr_rel`: the predicate depends on each `L j` only
  through its `OrthogonalReparamRel` class.

The docstring of `IsAbstractWeinsteinLefschetzFibration` points here; the
three theorems together are the total space of `1JFZD@1`, and each of
their docstrings names the milestone line as a part of `38Z5X`.

### `Geometry/Symplectic/Weinstein/Lefschetz/CompleteConnection.lean`

Giroux–Pardon's Lemma 6.5. For a Stein Lefschetz fibration of part 79
(`Complex/SteinLefschetz/Basic.lean`) and a function $\phi$ as for a
Stein domain on its horizontal face, some convex increasing $g$ on $(-\infty,0)$ that
tends to $+\infty$ at $0$ makes the symplectic
connection of $\omega_{g(\phi)}$ on the regular part complete:
parallel transport along every smooth path in the disc is defined for all
times and gives diffeomorphisms of the regular fibres. The connection is
Tau Ceti's `IsEhresmannConnection` of the $\omega$-orthogonal complement of
$\ker d\pi$, with the library's parallel transport
(`Geometry/Manifold/Submersion/ParallelTransport/`, part 47); the estimate
is Giroux–Pardon's (6.6)–(6.9), with the splitting of (6.7) and
$\omega_{g(\phi)}=g'(\phi)\,\omega_\phi+g''(\phi)\,d^c\phi\wedge d\phi$.

### `Geometry/Symplectic/Weinstein/Lefschetz/Thimble.lean`

For a Stein Lefschetz fibration with $0$ a regular value and critical
values of distinct arguments, and $g$ from `CompleteConnection.lean`:

- the Lefschetz thimble of a critical point, the stable manifold of the
  Hamiltonian field of $\operatorname{Im}\log\pi$ for $\omega_{g(\phi)}$
  over the radius (Tau Ceti's stable manifold theorem,
  `Geometry/Manifold/Morse/Stable/`, and the library's local stable discs
  of `Handle/StableDisc.lean`), swept by radial parallel transport;
- `vanishingCycle`: its fibre over $0$, a parametrized sphere in the
  central fibre, with `isVanishingCycle_vanishingCycle`: an exact
  Lagrangian embedding for $-\iota\,\omega_{g(\phi_0)}$ (Lagrangian since
  transport is symplectic and the thimble is isotropic; exact since the
  fibre form has the primitive $d^cg(\phi_0)$ and the thimble is a disc).
  The parametrization comes from the stable manifold, and is defined up to
  the orthogonal group (`vanishingCycle_rel`).

### `Geometry/Symplectic/Weinstein/Lefschetz/SteinTotalSpace.lean`

Giroux–Pardon's Definition 6.4 and its comparison (6.1): the total space
built from a Stein Lefschetz fibration and exact Lagrangian spheres, one
in each of several boundary fibres over distinct points of the circle, as an `IsCriticalHandleAttachment` of the domain
$\{g(\phi)+\frac12(|\pi|^2-1)\le0\}$; the Legendrian isotopy of the lifts
from the rescaled limit; independence of the choices up to deformation;
and, for a product fibration $V_0\times D\to D$, a deformation equivalence
with the total space of the abstract fibration of `TotalSpace.lean`.

### `Geometry/Symplectic/Weinstein/Lefschetz/SmoothingDeformation.lean`

The deformation (6.2)–(6.3) of the proof of Proposition 6.2: the sublevels
$\{g(\phi)+\epsilon h(|\pi|/\delta)\le\epsilon\log\delta^{-1}\}$, with
$h(r)=\log r$ for $r\ge1$ and $\frac12(r^2-1)$ for $r\le1$ (smoothed; the
file fixes a $C^\infty$ version equal to these off a neighbourhood of
$r=1$ and convex), are deformation equivalent to the Weinstein domain of
the smoothing (part 79's `Smoothing.lean`), through the linear
interpolation with $g(\phi)+g(|\pi|^2-1)$; their critical points over the
outer annulus correspond to those of $\pi$, with stable manifolds that
converge to the thimbles as $\epsilon\to0$; and the cobordism above the
central part is a handle attachment in the sense of
`IsCriticalHandleAttachment` along spheres Legendrian isotopic to the
lifts of the vanishing cycles.

### `Geometry/Symplectic/Weinstein/Lefschetz/VanishingCycle.lean`

- `SteinLefschetzFibration.exists_isAbstractWeinsteinLefschetzFibration`:
  given a Stein Lefschetz fibration $\pi:V\to D$, any Stein domain $V_1$
  deformation equivalent to its smoothing, and a function $\phi_1$ on $V_1$
  that cuts out $V_1$ as for a Stein domain and is Morse, there are an abstract
  fibration and a total space of it deformation equivalent to
  $\mathcal W(V_1,\phi_1)$ (part 77's `Weinstein/OfSteinDomain.lean`).
  Milestone line for `YPP90` (`PKEGN@1`). The proof: Giroux–Pardon's proof
  of Proposition 6.2 (the files above), then the independence of
  $\mathcal W(V_1,\phi_1)$ of $(V_1,\phi_1)$ within the class, which is
  step 3 of the plan's proof of `V393T` and is proved here as
  `areDeformationEquivalent_ofSteinDomain_of_deformation` (a deformation of
  Stein domains with generalized Morse functions from part 77's
  `Morse/BirthDeath/Family.lean` gives one of Weinstein domains, by part
  77's `OfSteinDomain.lean`).

### `Geometry/Symplectic/Weinstein/Stein/Deformation.lean`

`IsWeinsteinDomain.exists_areDeformationEquivalent_ofSteinDomain`: every
compact Weinstein domain is deformation equivalent to $\mathcal W(V,\psi)$
for a Stein domain $V$ with a Morse function $\psi$. The route of
`DESIGN.md`, with Decision 6:

- *First half.* From the completion's
  `exists_isWeinsteinStructure_completion` $(\hat\omega,\hat Y,F)$ (its $F$
  differs from $f$ on a collar, `Completion.lean`), first the linear path
  from $f$ to $F|_W$ with the field fixed, gradient-like by
  `IsGradientLike.one_sub_smul_add_smul`. Then the finite homotopy of
  `exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset`,
  divided by $\kappa_t$ (`IsWeinsteinHomotopy.inv_smul`, new in
  `Weinstein/Homotopy.lean`: a smooth positive family of constants divides
  the forms of a Weinstein homotopy and keeps it one), and pulled back by
  `exists_diffeotopy_mpullback_inv_smul_eq` with
  `IsWeinsteinHomotopy.pullback_diffeotopy`. The result has fixed form and
  equals $(\sigma,Y,f)$ on $\{f>c_1\}$; it becomes a deformation of
  domains on $W$ through `IsWeinsteinHomotopy.exists_diffeotopy_preimage_Iic_eq`,
  whose compact-support hypothesis the pulled-back homotopy meets. This is
  chosen over an argument that the functions have no interior maximum,
  because the lemma exists.
- *Second half.* `IsWeinsteinDomain.exists_isSteinFunction_preimage_Iic_eq_range`
  (`Stein/Domain.lean`), which also returns the Stein structure
  of its call to `exists_isSteinStructureOn_top_smul` at the end of the
  finite homotopy. With `isWeinsteinHomotopy_one_sub_mul_add_mul` this
  joins the end of the first half to that Stein structure.
  `IsWeinsteinDomain.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq`
  is cited for the Stein domain rather than assembled again, and
  `isWeinsteinDomain_scalarRegularSublevel` brings the result back from
  the completion to a domain. The remaining step is `Level.lean`'s
  segment `mpullbackDCSegment Ψ hΨ φ ψ'`, with $\varphi$, $v$, $\Psi$ and
  $\psi$ from `IsWeinsteinStructure.exists_diffeomorph_mpullbackDCSegment`
  and $\psi'$ from the *Morse* step below. It is not made a Weinstein
  homotopy of the completion: `isWeinsteinHomotopy_mpullbackDCSegment`
  asks $\varphi$ and $\psi'$ to be strictly plurisubharmonic everywhere and
  every slice to be proper, bounded below and generalized Morse
  everywhere, with complete fields and a regular barrier, while $\psi'$ is
  controlled only near $V=\{\varphi\le v\}$ (above it,
  `BoundaryRescaling.lean` glues by a smoothed maximum with no bound on
  the Levi form). All slices have the sublevel $V$, so the segment is
  made a deformation of Weinstein domains instead, by part 77's criterion
  `IsSteinDomainFunction.weinsteinDeformationEquivalent_of_isRegularValue`
  (`Weinstein/OfSteinDomain.lean`), whose hypotheses are local near the
  sublevels.
  - *The family.* $F_s=(\varphi-v)+s\chi\,(\psi'-(\varphi-v))$ for
    $s\in\mathbb R$, where $\chi:M\to[0,1]$ is smooth, compactly
    supported, and $1$ on an open $U_1\supseteq V$ on which $\psi'$ is
    strictly plurisubharmonic (Mathlib's
    `exists_contMDiff_support_eq_eq_one_iff`; $V$ is compact since
    $\varphi$ is proper). On $U_1$, $F_s=(1-s)(\varphi-v)+s\psi'$, whose
    primitive pulls back along $\Psi$ to `mpullbackDCSegment Ψ hΨ φ ψ' s`
    (`mpullbackDCSegment_eq` with the constant $v$). So $\Psi$, which
    carries $\{\rho\le0\}$ onto $V$, is an `IsWeinsteinDomainIso` from
    the segment's slices on $\{\rho\le0\}$ to the domains of the $F_s$
    on $V$.
  - *Proper, and fixed off a compact set.* $F_0=\varphi-v$ is proper, as
    $\varphi$ is a Stein function, and $F_s=F_0$ off the support of
    $\chi$.
  - *The sublevel and the regular value.* For $s\in[0,1]$,
    $\{F_s\le0\}=V$ and $\{F_s=0\}=\{\varphi=v\}$. Off $V$,
    $F_s=(1-s\chi)(\varphi-v)+s\chi\psi'>0$, as $\psi'>0$ there
    ($\psi'\le0\iff\varphi\le v$, from the statement above and
    $\{\psi'\le0\}=\{\psi\le0\}$). On $\{\varphi<v\}$, $F_s<0$: the term
    $(1-s)(\varphi-v)$ is negative for $s<1$, and $\psi'$ for $s=1$
    ($\psi'=0\iff\varphi=v$). Along $\{\varphi=v\}$,
    $dF_s=(1-s+s\,e^{-\tau\circ\Psi^{-1}})\,d\varphi$, since
    $d\psi'=d\psi$ there; and $d\varphi\ne0$ there, since the critical
    points of $\varphi$ lie in $\{\rho<0\}$ and are fixed by $\Psi$, a time
    change of the flow of $X_\varphi$, which maps $\{\rho<0\}$ onto
    $\{\varphi<v\}$. So $0$ is a regular value of $F_s$.
  - *Plurisubharmonicity near the sublevel.* On $U_1$, for $s\in[0,1]$,
    $F_s$ is a convex
    combination of the strictly plurisubharmonic $\varphi$ and $\psi'$,
    minus a constant (`isManifoldStrictlyPlurisubharmonicAt_segment`).
  - *Generalized Morse near the sublevel.* The slices on $U_1$ are those
    of the *Morse* step below: generalized Morse on a neighbourhood of $V$
    for every $s$, with $\psi'$ Morse there.
  - *The ends.* $F_1=\psi'$ on $U_1$, so the end at $s=1$ is
    $\mathcal W(V,\psi')$ of the conclusion, which does not depend on the
    open set it is built on (part 77). The end at $s=0$ is
    $\mathcal W(V,\varphi-v)$, the regular sublevel at $v$ of the Stein
    structure on the completion and, through $\Psi$, the slice at $s=0$
    of the segment on $\{\rho\le0\}$, where the steps before it end.
    Part 77's design states the criterion with both ends Morse,
    and $\varphi$ is only generalized Morse. The criterion uses its ends
    only through `IsSteinDomainFunction.isWeinsteinDomain`, whose proof,
    like that of `isWeinsteinDomain_scalarRegularSublevel`, needs only
    the generalized Morse condition that `IsWeinsteinDomain` asks. This
    file uses the two statements of part 77 with generalized Morse ends,
    of which the Morse forms are special cases; part 77's design is asked
    to state them so.
  - Nothing is asked away from $U_1$: no properness, completeness or
    barrier, and no plurisubharmonicity of $\psi'$ there.
- *Morse.* The $\psi$ of `Domain.lean` has finitely many critical points
  on $W$ but need not be Morse: they are critical points of $\varphi$,
  which is only generalized Morse, so some may be birth–death points. So
  $\psi$ is replaced by a Morse function $\psi'=\psi+\epsilon h$ before
  the segment of the second half is formed, and the segment is
  `mpullbackDCSegment Ψ hΨ φ ψ'`. Part 77's `Morse/BirthDeath/Family.lean`
  is not used: it asks both ends of its family to be Morse, and the end
  $\varphi$ need not be. Instead $h$ unfolds each birth–death point of
  $\varphi$ in the direction that removes it, so that every slice of the
  segment is generalized Morse.
  - *What is used of $\psi$.* The construction of
    `BoundaryRescaling.lean` makes $\psi=a\varphi+b$, with $a>0$, on the
    open set $U$ below its collar, which contains every critical point of
    $\varphi$ in $\{\psi\le0\}$, and makes $\varphi$ and $\psi$ both
    increase along $X_\varphi$ = `dCLiouvilleField φ` on the collar
    $\{\psi\le0\}\setminus U$. Both
    `exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul` and
    `IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq` return
    this as `AffineNearCriticalPoints` (`BoundaryRescaling.lean`).
  - *The perturbation.* The birth–death points of $\varphi$ in
    $\{\psi\le0\}$ are finitely many. At each, $p$, take a
    `BirthDeathChart` of $\varphi$ with chart $e$, normal form $N$ and
    cubic coordinate vector $v_0$, restricted (`BirthDeathChart.restr`)
    to lie in $U$, the sources pairwise disjoint, and a covector $\mu$
    with $\mu v_0=1$.
    `OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul`
    gives a smooth $h_p$, supported in a compact $K_p$ inside the source,
    with $h_p=\mu\circ e$ near $p$; $h=\sum_p h_p$.
  - *The slices.* On $U$, $(1-s)\varphi+s\psi'=c(\varphi+\tau h)+sb$ with
    $c=1-s+sa>0$ and $\tau=s\epsilon/c\in[0,\tau_0]$,
    $\tau_0=\epsilon\max(1,1/a)$, so there the slices have the critical
    points of $\varphi+\tau h$, of the same kinds. Near each $p$ this reads
    $N+\tau\mu$ in the chart, which has no critical point for $\tau>0$
    (`BirthDeathChart.fderiv_normalForm_add_smul_apply_pos`). On the
    compact rest $A$ of $\bigcup_pK_p$, $d\varphi(X_\varphi)>0$, and
    `IsCompact.eventually_forall_mvfderiv_add_mul_apply_add_smul_pos`,
    with $l=0$, keeps $d(\varphi+\tau h)(X_\varphi)>0$ on $A$ for all
    $\tau\in[0,\tau_0]$ once $\epsilon$ is small. Off $\bigcup_pK_p$ the
    slices are $c\varphi+sb$ on $U$, with the nondegenerate critical
    points of $\varphi$ there, and have none on the collar, where both
    ends increase along $X_\varphi$. So on a neighbourhood of
    $\{\psi\le0\}$ the slice at $s=0$ is $\varphi$, generalized Morse, and
    every slice with $s>0$ has only the nondegenerate critical points of
    $\varphi$ off $\bigcup_pK_p$; in particular $\psi'$ is Morse there.
    This is the function half of the removal of a birth–death point in
    `Handle/Homotopy/BirthDeath.lean`; here the fields need no change,
    since each is the Liouville field of its slice.
  - *The other conditions.* Take $\epsilon$ small enough that also
    $\psi'<0$ on $\bigcup_pK_p$ and $\psi'$ is strictly plurisubharmonic at
    every point of $\{\psi\le0\}$; the second is a weak Whitney open
    condition by the argument of part 77's
    `isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt` for one
    function (Tau Ceti's
    `exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt`
    with `q = 0` on finitely many charts). Since $h$ vanishes off $U$,
    $\{\psi'\le0\}=\{\psi\le0\}$ and $\psi'=\psi$ near the collar, so $0$
    stays a regular value with $d\psi'=d\psi$ along the level: the
    boundary conditions that `Level.lean` checks for the segment hold for
    $\psi'$ as for $\psi$, its slices are strictly plurisubharmonic where
    $\varphi$ and $\psi'$ are, and part 77's
    `IsSteinDomainFunction.isWeinsteinDomain` applies to $\psi'$.

### `Geometry/Symplectic/Weinstein/Lefschetz/Existence.lean`

`IsWeinsteinDomain.exists_isAbstractWeinsteinLefschetzFibration`: for a
compact Weinstein domain $W$ over `𝓡∂ (2 * k + 1 + 1)`, there are an
abstract fibration of dimension $2(k+1)$ and a total space of it
deformation equivalent to $W$. Milestone line for `C0HHM` (`V393T@1`). The
proof is the plan's: `Stein/Deformation.lean`; part 79's theorem for Stein
domains (`SteinLefschetz/Existence.lean`) for a fibration whose smoothing
class contains a Stein domain deformation equivalent to $V$; step 3
(`areDeformationEquivalent_ofSteinDomain_of_deformation`); and
`VanishingCycle.lean`. A domain of odd dimension is empty, since its form
is nondegenerate (`isEmpty_of_odd` of this file, from Tau Ceti's
`TauCeti.SymplecticForm.even_finrank`, `Geometry/Symplectic/ExistsCompatible.lean`), and the empty domain is the total
space of the fibration with empty fibre; so the statement in dimension
$2(k+1)$ covers every Weinstein domain.

## What the part uses

- The library: `Weinstein/Basic.lean`, `Completion.lean`, `Homotopy.lean`,
  `Rescale.lean`, `SublevelIsotopy.lean`, `Flow.lean`, `Handle/Model.lean`,
  `Handle/Cobordism.lean`, `Handle/AttachingSphere/`,
  `Handle/Attachment.lean`, `Handle/StableDisc.lean`,
  `Stein/FiniteType.lean`, `Stein/Domain.lean`, `Stein/Level.lean`;
  `Geometry/Contact/LegendrianNeighborhood.lean`;
  `Geometry/Manifold/Morse/GradientLike/`;
  `Geometry/Manifold/Submersion/ParallelTransport/` (part 47).
- Other parts, not yet built: part 77 (`Weinstein/Deformation.lean`,
  `Weinstein/OfSteinDomain.lean`, `Morse/BirthDeath/Family.lean`, the Stein
  domains) and part 79 (`SteinLefschetz/Basic.lean`, `Smoothing.lean`,
  `Existence.lean`).
- Tau Ceti: `Geometry/Symplectic/Lagrangian/Exact.lean`,
  `Geometry/Contact/Contactization.lean`,
  `Geometry/Symplectic/Manifold/Prod.lean`, `Geometry/Symplectic/Prod/`,
  `Geometry/Manifold/Morse/Basic.lean` and `Morse/Prod.lean`,
  `Geometry/Manifold/Gluing/`, `Geometry/Manifold/Morse/Stable/`,
  `Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean`,
  `Geometry/Symplectic/Liouville/Flow/Out.lean`, and the Ehresmann
  connections under `Geometry/Manifold/Submersion/EhresmannConnection/`.
- Mathlib: spheres as manifolds (`Geometry/Manifold/Instances/Sphere.lean`),
  `Matrix.orthogonalGroup`.

## Building issues

In this order; an issue may start when those it names are merged,
including what it names of parts 77 and 79.

1. `Weinstein/Prod.lean`: products of Weinstein structures.
2. `Lefschetz/Basic.lean`: vanishing cycles, the predicate, the agreement
   theorems and the examples.
3. `Lefschetz/Stabilization.lean`, first half: the stabilization
   structure and domain. Needs 1, 2.
4. `Lefschetz/Stabilization.lean`, second half: the Legendrian lifts,
   `flowDown` and the spheres $\Lambda_j'$. Needs 3.
5. `Handle/Domain.lean`: the predicate and its lemmas, without the
   existence and uniqueness theorems.
6. `Handle/Glue.lean`, steps 1–2: Legendrian neighbourhoods of the two
   spheres and the flow-out symplectomorphism. Needs 5.
7. `Handle/Glue.lean`, steps 3–4, and
   `IsWeinsteinDomain.exists_isCriticalHandleAttachment`. Needs 6.
8. `Handle/Uniqueness.lean`, with the `ERRATA.md` entry it refines if the
   proof differs from Decision 5. Needs 7 and part 77's
   `Weinstein/Deformation.lean`.
9. `Lefschetz/TotalSpace.lean`. Needs 4, 7, 8, and part 77's
   `Weinstein/Deformation.lean`.
10. `IsWeinsteinHomotopy.inv_smul` and
    `exists_isSteinFunction_preimage_Iic_eq_range` returning its
    witnesses: a refactor issue of its own for `Stein/Domain.lean`.
11. `Stein/Level.lean`: `isWeinsteinHomotopy_mpullbackDCSegment`.
12. `Stein/Deformation.lean`. Needs 10, 11, part 77's
    `Weinstein/Deformation.lean` and `Weinstein/OfSteinDomain.lean` (with
    generalized Morse ends, *Second half*), and
    `exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul` and
    `IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq` returning
    the set where $\psi$ is affine in $\varphi$ (the *Morse* step): a
    refactor issue of its own for `BoundaryRescaling.lean` and
    `Stein/Level.lean`.
13. `Lefschetz/CompleteConnection.lean`. Needs part 79's `Basic.lean`.
14. `Lefschetz/Thimble.lean`. Needs 2, 13.
15. `Lefschetz/SteinTotalSpace.lean`. Needs 9, 14.
16. `Lefschetz/SmoothingDeformation.lean`. Needs 15, part 79's
    `Smoothing.lean` and part 77's `Weinstein/OfSteinDomain.lean`.
17. `Lefschetz/VanishingCycle.lean`. Needs 16 and part 77's
    `Weinstein/OfSteinDomain.lean` and `Morse/BirthDeath/Family.lean`.
18. `Lefschetz/Existence.lean`. Needs 12, 17 and part 79's
    `Existence.lean`.

Issues 13–16 follow a proof that Giroux–Pardon give in outline, with
limits as $\epsilon,\delta\to0$; each may need splitting again when it is
taken up.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and
  Weinstein domains*, Geom. Topol. 21 (2017), 963–997][GirouxPardon2017],
  arXiv:1411.6176v3
* [A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido
  Math. J. 20 (1991), 241–251][Weinstein1991]
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS
  Colloquium Publications 59, 2012][CieliebakEliashberg2012]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
