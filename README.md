# Singling Out Irreducible Components (MathOverflow 391224)

Lean 4 and Mathlib (`v4.35.0-rc2`) formalization and companion 26-page AMS paper resolving
[MathOverflow question 391224](https://mathoverflow.net/questions/391224) (posed and updated by
`H A Helfgott` on April 26, 2021).

## Mathematical Summary

For a field `k` and integer `n >= 0`, call a subset `V <= k^n` *defined in degree at most `D`* if
`V = Z(F)` is the common zero locus of a set `F` of `n`-variable polynomials of total degree at
most `D`. Given `V` of exact Zariski dimension `d` and a `d`-dimensional irreducible component
`V_0` of `V`, an algebraic set `W <= k^n` *singles out* `V_0` in `V` if `V_0` is the unique
`d`-dimensional irreducible component of `V cap W`. Question 391224 asks whether, after `D. Dona`
ruled out `O(n D)` via a family of curves in `A^3` requiring degree `(D - 1)^2`, there always
exists `W` defined by polynomials of degree `O(D^2)` or `O(n D^2)` singling out `V_0` in `V`
(equivalently up to `max(B, D)`, such that `W` itself has dimension `d` and unique `d`-dimensional
component `V_0`).

Working over an arbitrary algebraically closed field `k` of any characteristic, let
`Delta_k(n, d, D)` denote the worst-case minimum singling-out degree over all such pairs
`(V, V_0)`. We give a complete negative resolution of Question 391224 together with exact boundary
values and matching singly exponential codimension bounds across all triples `(n, d, D)`:

1. **Formulation equivalence and exact boundary classification**
   (`singling_out_formulation_equivalence`, `exact_boundary_and_hypersurface_classification`):
   over every field `k`, `DefinedInDegree B W` is equivalent to cutting `W` out by finitely many
   polynomials of total degree at most `B`, and intersection isolation agrees with standalone
   isolation up to `max(B, D)`. Over every algebraically closed field `k`, `Delta_k(n, d, 1) = 0`,
   `Delta_k(n, n, D) = 0`, `Delta_k(n, 0, D) = 1` for `n >= 1` and `D >= 2`, and
   `Delta_k(n, n - 1, D) = D - 1` for `n >= 2` and `D >= 1`.
2. **Characteristic-free weighted affine Bezout inequality and `D^{n - d} - 1` upper bound**
   (`weighted_affine_bezout`, `irreducible_cone_projection`, `sharp_singling_out_upper_bound`):
   via a self-contained characteristic-free development of homogenization, graded linear Noether
   normalization, affine-cone Krull dimension, the Hilbert-Serre theorem, graded prime filtration,
   and cone projection with no separability hypotheses, we prove
   `sum_{Z in Irr(V)} deg(Z) * D^{dim(Z)} <= D^n` and show that every top-dimensional component
   `V_0` is singled out in `V` by a single polynomial of total degree at most `D^{n - d} - 1` (and
   is cut out set-theoretically by finitely many polynomials of total degree at most
   `D^{n - d} - 1` whenever `V != V_0`). In particular, degree `D^2 - 1` always suffices for
   `n - d <= 2` and unconditionally for all `1 <= n <= 3`.
3. **Sharpened binomial lower bound, codimension sandwich, and refutations**
   (`binomial_family_exact_threshold`, `codimension_sandwich_and_refutations`,
   `not_mathoverflow_391224`): for all `d >= 1`, `n >= d + 2`, and `D >= 2` with `c = n - d`, the
   variety `V_{n, d, D} <= k^n` cut out by the `c` degree-`D` binomials
   `X_0^{D - 1} X_{c - 1} - X_c` and `X_j^D - X_{j - 1} X_c^{D - 1}` (`1 <= j <= c - 1`) decomposes
   over every field `k` as `F_{n, d} cup M_{n, d, D}`, and its monomial-cylinder component
   `M_{n, d, D}` has exact minimum singling-out degree `(D - 1)^2 * D^{n - d - 2} + 1`. Thus
   `(D - 1)^2 * D^{c - 2} + 1 <= Delta_k(n, d, D) <= D^c - 1` with gap strictly less than
   `2 * D^{c - 1}` and asymptotic ratio `1 - 2/D + O(D^{-2}) -> 1` as `D -> infinity` for fixed
   `c >= 2`. Setting `n = 4`, `d = 1`, and `D = 4 C + 4` refutes `C * (n D^2 + 1)` (and hence
   `O(D^2)` and `O(n D)`); setting `D = 2` and `d = 1` gives `Delta_k(n, 1, 2) >= 2^{n - 3} + 1`,
   refuting every bound `f(D) * (n^A + 1)`; and no bound `C * (n^A D^B + 1)` holds for any
   `A, B >= 0`.

## Repository Layout

- `Mathoverflow391224.lean` -- standalone universe-polymorphic formalization (7,794 lines, 7
  selective Mathlib imports, 18 public definitions, 8 exported theorems, and 179 private
  declarations in namespace `Mathoverflow391224`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- self-contained theorem-statement
  specification, solution re-export, and `comparator` configuration for all 8 exported theorems.
- `paper/mathoverflow_391224.tex`, `paper/mathoverflow_391224.pdf` -- companion 26-page AMS paper
  with line-indexed tables covering all public definitions, exported theorems, and principal
  internal lemmas.
- `formalization.yaml` -- `v0.4` formalization metadata and statement alignment table.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `docbuild/` -- Lake package and
  `doc-gen4` configuration pinned to `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/ci.yml` -- source hygiene checks, `formalization.yaml`
  validator and test suite, and continuous integration workflow.

## Exported Declarations

All public declarations live in namespace `Mathoverflow391224`:

| Declaration | Kind | Line | Description |
| :--- | :--- | :--- | :--- |
| `zeroLocus` | `def` | `#L51` | Affine zero locus `Z(F) <= k^n` of a set of polynomials |
| `IsAlgebraicSet` | `def` | `#L56` | Affine algebraic set `V = Z(F)` in `k^n` |
| `DefinedInDegree` | `def` | `#L61` | Algebraic set cut out by polynomials of total degree `<= D` |
| `IsIrredAlgebraic` | `def` | `#L67` | Nonempty Zariski-irreducible affine algebraic set in `k^n` |
| `IsIrredComponent` | `def` | `#L74` | Inclusion-maximal irreducible algebraic subset of `V` |
| `HasIrredChain` | `def` | `#L80` | Strictly increasing chain of `d + 1` irreducible subsets of `V` |
| `HasAlgDim` | `def` | `#L86` | Exact Zariski dimension `dim V = d` |
| `SinglesOut` | `def` | `#L91` | `V_0` is the unique `d`-dimensional component of `V cap W` |
| `SinglesOutStandalone` | `def` | `#L98` | Standalone degree-`B` isolation of `V_0` at dimension `d` |
| `homogenizePoly` | `def` | `#L106` | Homogenization of `f in k[X_0, ..., X_{n-1}]` to `k[Y_0, ..., Y_n]` |
| `projClosureIdeal` | `def` | `#L114` | Homogeneous projective closure ideal of `V <= k^n` |
| `projHilbertFn` | `def` | `#L120` | Projective Hilbert function `t -> dim_k (S_t / (P(V) cap S_t))` |
| `HasProjectiveDegree` | `def` | `#L129` | Normalized positive integer projective degree `delta` |
| `binomialExp` | `def` | `#L140` | Exponent sequence `e_j` (`0 <= j <= c`) of the binomial family |
| `binomialGenerators` | `def` | `#L148` | The `n - d` degree-`D` binomial generators of `V_{n, d, D}` |
| `binomialVariety` | `def` | `#L158` | Sharpened codimension-`(n - d)` binomial variety `V_{n, d, D}` |
| `flatComponent` | `def` | `#L162` | Coordinate `d`-plane component `F_{n, d}` |
| `monomialComponent` | `def` | `#L167` | Monomial-cylinder `d`-fold component `M_{n, d, D}` |
| `singling_out_formulation_equivalence` | `theorem` | `#L441` | Finite generation and intersection vs. standalone equivalence |
| `exact_boundary_and_hypersurface_classification` | `theorem` | `#L1556` | Exact thresholds for `D = 1`, `d = n`, `d = 0`, and `d = n - 1` |
| `weighted_affine_bezout` | `theorem` | `#L5392` | Weighted affine Bezout inequality and `deg(V_0) <= D^{n-d} - 1` |
| `irreducible_cone_projection` | `theorem` | `#L6714` | Characteristic-free degree-`deg(V_0)` separation and cut-out |
| `sharp_singling_out_upper_bound` | `theorem` | `#L6794` | Single-polynomial `D^{n-d} - 1` bound and `D^2 - 1` for `n - d <= 2` |
| `binomial_family_exact_threshold` | `theorem` | `#L7477` | Exact minimum singling-out degree `(D - 1)^2 * D^{n-d-2} + 1` |
| `codimension_sandwich_and_refutations` | `theorem` | `#L7575` | Two-sided sandwich, `n <= 3` bound, and general refutations |
| `not_mathoverflow_391224` | `theorem` | `#L7763` | Universal negative resolution of MathOverflow question 391224 |

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow391224.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

Every exported theorem is proved without `sorry`, `decide`, `native_decide`, heartbeat overrides,
or custom axioms, and depends only on `[propext, Classical.choice, Quot.sound]`.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
