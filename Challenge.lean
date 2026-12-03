module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow391224

/-- The affine zero locus in `k^n` of a set of multivariate polynomials. -/
def zeroLocus {k : Type*} [CommSemiring k] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) k)) : Set (Fin n → k) :=
  {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}

/-- An affine algebraic set in `k^n`. -/
def IsAlgebraicSet {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin n) k), V = zeroLocus F

/-- An affine algebraic set in `k^n` defined by polynomials of total degree at most `D`. -/
def DefinedInDegree {k : Type*} [CommSemiring k] {n : ℕ}
    (D : ℕ) (V : Set (Fin n → k)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin n) k),
    (∀ f ∈ F, f.totalDegree ≤ D) ∧ V = zeroLocus F

/-- A nonempty Zariski-irreducible affine algebraic set in `k^n`. -/
def IsIrredAlgebraic {k : Type*} [CommSemiring k] {n : ℕ}
    (Z : Set (Fin n → k)) : Prop :=
  Z.Nonempty ∧ IsAlgebraicSet Z ∧
    ∀ V₁ V₂ : Set (Fin n → k), IsAlgebraicSet V₁ → IsAlgebraicSet V₂ →
      Z ⊆ V₁ ∪ V₂ → Z ⊆ V₁ ∨ Z ⊆ V₂

/-- An irreducible component (maximal irreducible algebraic subset) of `V ⊆ k^n`. -/
def IsIrredComponent {k : Type*} [CommSemiring k] {n : ℕ}
    (Z V : Set (Fin n → k)) : Prop :=
  IsIrredAlgebraic Z ∧ Z ⊆ V ∧
    ∀ Z' : Set (Fin n → k), IsIrredAlgebraic Z' → Z ⊆ Z' → Z' ⊆ V → Z' = Z

/-- Existence of a strictly increasing chain of `d + 1` irreducible algebraic subsets of `V`. -/
def HasIrredChain {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) (d : ℕ) : Prop :=
  ∃ C : Fin (d + 1) → Set (Fin n → k),
    (∀ i : Fin (d + 1), IsIrredAlgebraic (C i) ∧ C i ⊆ V) ∧ StrictMono C

/-- `V ⊆ k^n` has exact Zariski dimension `d`. -/
def HasAlgDim {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) (d : ℕ) : Prop :=
  HasIrredChain V d ∧ ∀ m : ℕ, HasIrredChain V m → m ≤ d

/-- `W` singles out `V₀` as the unique `d`-dimensional irreducible component of `V ∩ W`. -/
def SinglesOut {k : Type*} [CommSemiring k] {n : ℕ}
    (V V₀ W : Set (Fin n → k)) (d : ℕ) : Prop :=
  IsIrredComponent V₀ (V ∩ W) ∧
    ∀ Z : Set (Fin n → k), IsIrredComponent Z (V ∩ W) → HasAlgDim Z d → Z = V₀

/-- Standalone degree-`B` isolation: `W` is defined in degree at most `B`, has exact Zariski
dimension `d`, and has `V₀` as its unique `d`-dimensional irreducible component. -/
def SinglesOutStandalone {k : Type*} [CommSemiring k] {n : ℕ}
    (B : ℕ) (V₀ W : Set (Fin n → k)) (d : ℕ) : Prop :=
  DefinedInDegree B W ∧ HasAlgDim W d ∧
    IsIrredComponent V₀ W ∧
    ∀ Z : Set (Fin n → k), IsIrredComponent Z W → HasAlgDim Z d → Z = V₀

/-- Homogenization of `f ∈ k[x_0, ..., x_{n-1}]` to degree `f.totalDegree` in
`k[x_0, x_1, ..., x_n]`, using variable `0` as the homogenizing coordinate. -/
noncomputable def homogenizePoly {k : Type*} [CommSemiring k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n + 1)) k :=
  ∑ α ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (Fin.cons (f.totalDegree - ∑ i : Fin n, α i) (fun i => α i)))
      (MvPolynomial.coeff α f)

/-- Homogeneous vanishing ideal in `k[x_0, ..., x_n]` of the projective closure of `V ⊆ k^n`. -/
noncomputable def projClosureIdeal {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) : Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span {F | ∃ f : MvPolynomial (Fin n) k,
    (∀ x ∈ V, MvPolynomial.eval x f = 0) ∧ F = homogenizePoly f}

/-- Projective Hilbert function `t ↦ dim_k (S_t / (P(V) ∩ S_t))` of `V ⊆ k^n`. -/
noncomputable def projHilbertFn (k : Type*) [Field k] {n : ℕ}
    (V : Set (Fin n → k)) (t : ℕ) : ℕ :=
  Module.finrank k
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k t ⧸
      ((projClosureIdeal V).restrictScalars k).comap
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k t).subtype)

/-- `V ⊆ k^n` has projective Hilbert polynomial of degree `d` and normalized positive integer
projective degree `δ = d! * [T^d] h_V(T)`. -/
def HasProjectiveDegree (k : Type*) [Field k] {n : ℕ}
    (V : Set (Fin n → k)) (d δ : ℕ) : Prop :=
  1 ≤ δ ∧ ∃ (p : Polynomial ℚ) (t₀ : ℕ),
    (∀ t : ℕ, t₀ ≤ t → (projHilbertFn k V t : ℚ) = p.eval (t : ℚ)) ∧
    (∀ j : ℕ, d < j → p.coeff j = 0) ∧
    (Nat.factorial d : ℚ) * p.coeff d = (δ : ℚ)

/-- Exponent sequence `e_j` (`0 ≤ j ≤ c`) of the sharpened codimension-`c` degree-`D` binomial
monomial curve: `e_0 = 1`, `e_j = (D - 1) * (D ^ (c - 1) - D ^ (c - 1 - j)) + 1` for
`1 ≤ j ≤ c - 1`, and `e_c = (D - 1) * D ^ (c - 1) + 1`, with minimum `e_1 =
(D - 1) ^ 2 * D ^ (c - 2) + 1` among `1 ≤ j ≤ c`. -/
def binomialExp (c D j : ℕ) : ℕ :=
  if j = 0 then 1
  else if j < c then (D - 1) * (D ^ (c - 1) - D ^ (c - 1 - j)) + 1
  else (D - 1) * D ^ (c - 1) + 1

/-- The `n - d` degree-`D` binomial generators cutting out `binomialVariety k n d D ⊆ k^n`
(`1 ≤ d`, `d + 2 ≤ n`, `D ≥ 2`): `X_0^{D-1} X_{c-1} - X_c` and `X_j^D - X_{j-1} X_c^{D-1}` for
`1 ≤ j ≤ c - 1`, where `c = n - d` and variables `X_{c+1}, ..., X_{n-1}` are free. -/
def binomialGenerators (k : Type*) [CommRing k] (n d D : ℕ) :
    Set (MvPolynomial (Fin n) k) :=
  {f | (∃ i0 ic1 ic : Fin n,
        i0.val = 0 ∧ ic1.val = n - d - 1 ∧ ic.val = n - d ∧
        f = MvPolynomial.X i0 ^ (D - 1) * MvPolynomial.X ic1 - MvPolynomial.X ic) ∨
      (∃ ij ij1 ic : Fin n,
        1 ≤ ij.val ∧ ij.val < n - d ∧ ij1.val + 1 = ij.val ∧ ic.val = n - d ∧
        f = MvPolynomial.X ij ^ D - MvPolynomial.X ij1 * MvPolynomial.X ic ^ (D - 1))}

/-- The sharpened codimension-`(n - d)` degree-`D` affine binomial variety `V_{n, d, D} ⊆ k^n`. -/
def binomialVariety (k : Type*) [CommRing k] (n d D : ℕ) : Set (Fin n → k) :=
  zeroLocus (binomialGenerators k n d D)

/-- The `d`-dimensional coordinate-flat component `{x ∈ k^n : x_1 = ... = x_{n-d} = 0}`. -/
def flatComponent (k : Type*) [CommRing k] (n d : ℕ) : Set (Fin n → k) :=
  {x | ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - d → x i = 0}

/-- The `d`-dimensional monomial-cylinder component
`{x ∈ k^n : x_j = x_0^{binomialExp (n - d) D j} for 1 ≤ j ≤ n - d}`. -/
def monomialComponent (k : Type*) [CommRing k] (n d D : ℕ) : Set (Fin n → k) :=
  {x | ∀ i0 i : Fin n, i0.val = 0 → 1 ≤ i.val → i.val ≤ n - d →
    x i = x i0 ^ binomialExp (n - d) D i.val}

/-- **Theorem 1 (Finite-generator reduction and equivalence of intersection vs. standalone
singling out).** Over every field `k`, `DefinedInDegree B W` is equivalent to cutting `W` out by a
finite family of polynomials of total degree at most `B`, and singling out a top-dimensional
irreducible component `V₀` of `V` via `V ∩ W` matches standalone isolation up to `max B D`. -/
theorem singling_out_formulation_equivalence (k : Type*) [Field k] (n : ℕ) :
    (∀ (B : ℕ) (W : Set (Fin n → k)),
      DefinedInDegree B W ↔
        ∃ G : Finset (MvPolynomial (Fin n) k),
          (∀ g ∈ G, g.totalDegree ≤ B) ∧ W = zeroLocus (G : Set (MvPolynomial (Fin n) k))) ∧
    (∀ (D B d : ℕ) (V V₀ W : Set (Fin n → k)),
      DefinedInDegree D V → HasAlgDim V d → IsIrredComponent V₀ V → HasAlgDim V₀ d →
        ((DefinedInDegree B W ∧ SinglesOut V V₀ W d →
            SinglesOutStandalone (max B D) V₀ (V ∩ W) d) ∧
         (SinglesOutStandalone B V₀ W d →
            DefinedInDegree B W ∧ SinglesOut V V₀ W d))) := by
  sorry

/-- **Theorem 2 (Exact boundary and codimension-one classification).** Over every algebraically
closed field `k` of any characteristic:
1. *(Linear equations, `D = 1`)* Every `d`-dimensional `V` defined in degree `1` is already
   irreducible (`V = V₀`) and singled out in degree `0` by `W = Set.univ`.
2. *(Full dimension, `d = n`)* Every `n`-dimensional `V` defined in degree `D` equals `Set.univ`
   (`V = V₀ = Set.univ`) and is singled out in degree `0`.
3. *(Isolated points, `d = 0`, `n ≥ 1`, `D ≥ 2`)* Every `0`-dimensional component `V₀` of a
   `0`-dimensional `V` is a singleton `{a}` cut out in degree `1` and also singled out in `V` by a
   single linear polynomial of total degree at most `1`, whereas degree `0` fails for every
   `n ≥ 1` and `D ≥ 2`.
4. *(Hypersurfaces, `d = n - 1`, `n ≥ 2`, `D ≥ 1`)* Every `(n - 1)`-dimensional component `V₀` of
   an `(n - 1)`-dimensional `V` defined in degree `D` is singled out by a single polynomial of
   total degree at most `D - 1` (and equals `zeroLocus {g}` with `g` irreducible of degree
   `≤ D - 1` whenever `V` has another `(n - 1)`-dimensional component), and for every `n ≥ 2` and
   `D ≥ 2` there is an explicit `V` defined in degree `D` whose component requires degree at least
   `D - 1`. -/
theorem exact_boundary_and_hypersurface_classification (k : Type*) [Field k] [IsAlgClosed k] :
    (∀ (n d : ℕ) (V V₀ : Set (Fin n → k)),
      DefinedInDegree 1 V → HasAlgDim V d → IsIrredComponent V₀ V →
        V = V₀ ∧ DefinedInDegree 0 (Set.univ : Set (Fin n → k)) ∧ SinglesOut V V₀ Set.univ d) ∧
    (∀ (n D : ℕ) (V V₀ : Set (Fin n → k)),
      DefinedInDegree D V → HasAlgDim V n → IsIrredComponent V₀ V →
        V = Set.univ ∧ V₀ = Set.univ ∧
        DefinedInDegree 0 (Set.univ : Set (Fin n → k)) ∧ SinglesOut V V₀ Set.univ n) ∧
    (∀ (n D : ℕ), 1 ≤ n → 2 ≤ D →
      (∀ V V₀ : Set (Fin n → k),
        DefinedInDegree D V → HasAlgDim V 0 → IsIrredComponent V₀ V → HasAlgDim V₀ 0 →
          (∃ a : Fin n → k, V₀ = {a}) ∧
          DefinedInDegree 1 V₀ ∧ SinglesOut V V₀ V₀ 0 ∧
          ∃ g : MvPolynomial (Fin n) k, g.totalDegree ≤ 1 ∧ SinglesOut V V₀ (zeroLocus {g}) 0) ∧
      (∃ V V₀ : Set (Fin n → k),
        DefinedInDegree D V ∧ HasAlgDim V 0 ∧ IsIrredComponent V₀ V ∧ HasAlgDim V₀ 0 ∧
        ∀ W : Set (Fin n → k), DefinedInDegree 0 W → ¬ SinglesOut V V₀ W 0)) ∧
    (∀ (n D : ℕ), 2 ≤ n → 1 ≤ D →
      (∀ V V₀ : Set (Fin n → k),
        DefinedInDegree D V → HasAlgDim V (n - 1) →
        IsIrredComponent V₀ V → HasAlgDim V₀ (n - 1) →
          ∃ g : MvPolynomial (Fin n) k,
            g.totalDegree ≤ D - 1 ∧ SinglesOut V V₀ (zeroLocus {g}) (n - 1)) ∧
      (2 ≤ D → ∃ V V₀ : Set (Fin n → k),
        DefinedInDegree D V ∧ HasAlgDim V (n - 1) ∧
        IsIrredComponent V₀ V ∧ HasAlgDim V₀ (n - 1) ∧
        ∀ (B : ℕ) (W : Set (Fin n → k)), DefinedInDegree B W →
          SinglesOut V V₀ W (n - 1) → D - 1 ≤ B)) := by
  sorry

/-- **Theorem 3 (Characteristic-free weighted affine Bezout inequality).** Over every algebraically
closed field `k` of any characteristic, if `1 ≤ D` and `V ⊆ k^n` is defined by polynomials of total
degree at most `D`, then the irreducible components of `V` form a finite set `comps` with
`V = ⋃ Z ∈ comps, Z`, every `Z ∈ comps` has a unique Zariski dimension `dimOf Z ≤ n` and a unique
positive integer projective degree `degOf Z ≥ 1`, and the dimension-weighted Bezout sum satisfies
`∑ Z ∈ comps, degOf Z * D ^ (dimOf Z) ≤ D ^ n`. In particular, whenever `V₀` is a `d`-dimensional
irreducible component of `V` and `V ≠ V₀`, we have `d < n`, `2 ≤ D`, and
`degOf V₀ ≤ D ^ (n - d) - 1`. -/
theorem weighted_affine_bezout (k : Type*) [Field k] [IsAlgClosed k]
    (n D : ℕ) (hD : 1 ≤ D) (V : Set (Fin n → k)) (hV : DefinedInDegree D V) :
    ∃ (comps : Finset (Set (Fin n → k))) (dimOf degOf : Set (Fin n → k) → ℕ),
      (∀ Z : Set (Fin n → k), Z ∈ comps ↔ IsIrredComponent Z V) ∧
      (V = ⋃ Z ∈ comps, Z) ∧
      (∀ Z ∈ comps, dimOf Z ≤ n ∧ HasAlgDim Z (dimOf Z) ∧
        (∀ d', HasAlgDim Z d' → d' = dimOf Z) ∧
        1 ≤ degOf Z ∧ HasProjectiveDegree k Z (dimOf Z) (degOf Z) ∧
        (∀ δ', HasProjectiveDegree k Z (dimOf Z) δ' → δ' = degOf Z)) ∧
      (∑ Z ∈ comps, degOf Z * D ^ (dimOf Z) ≤ D ^ n) ∧
      (∀ (V₀ : Set (Fin n → k)) (d : ℕ),
        IsIrredComponent V₀ V → HasAlgDim V₀ d → V ≠ V₀ →
          V₀ ∈ comps ∧ dimOf V₀ = d ∧ d < n ∧ 2 ≤ D ∧ degOf V₀ ≤ D ^ (n - d) - 1) := by
  sorry

/-- **Theorem 4 (Characteristic-free cone projection and Heintz degree-`deg(V₀)` cut-out).** Over
every algebraically closed field `k` of any characteristic, if `V₀ ⊆ k^n` is an irreducible
algebraic set of Zariski dimension `d` and projective degree `δ`, then:
1. For every point `q ∉ V₀`, there is a single polynomial `g` of total degree at most `δ`
   vanishing on `V₀` with `g(q) ≠ 0`.
2. For every finite set `bad` disjoint from `V₀`, there is a single polynomial `g` of total degree
   at most `δ` vanishing on `V₀` and nonvanishing at every point of `bad`.
3. `V₀` is cut out set-theoretically by a finite set `G` of polynomials of total degree at most
   `δ`. -/
theorem irreducible_cone_projection (k : Type*) [Field k] [IsAlgClosed k]
    {n d δ : ℕ} (V₀ : Set (Fin n → k))
    (hV₀ : IsIrredAlgebraic V₀) (hV₀d : HasAlgDim V₀ d)
    (hV₀deg : HasProjectiveDegree k V₀ d δ) :
    (∀ q : Fin n → k, q ∉ V₀ →
      ∃ g : MvPolynomial (Fin n) k,
        g.totalDegree ≤ δ ∧ V₀ ⊆ zeroLocus {g} ∧ MvPolynomial.eval q g ≠ 0) ∧
    (∀ bad : Finset (Fin n → k), (∀ q ∈ bad, q ∉ V₀) →
      ∃ g : MvPolynomial (Fin n) k,
        g.totalDegree ≤ δ ∧ V₀ ⊆ zeroLocus {g} ∧
        ∀ q ∈ bad, MvPolynomial.eval q g ≠ 0) ∧
    (∃ G : Finset (MvPolynomial (Fin n) k),
      (∀ g ∈ G, g.totalDegree ≤ δ) ∧
      V₀ = zeroLocus (G : Set (MvPolynomial (Fin n) k))) := by
  sorry

/-- **Theorem 5 (Sharp characteristic-free `D ^ (n - d) - 1` singling-out bound and affirmative
codimension-at-most-two `D ^ 2 - 1` theorem).** Over every algebraically closed field `k` of any
characteristic, for all `1 ≤ D`, all `n, d : ℕ`, and every `V, V₀ ⊆ k^n` with `DefinedInDegree D V`,
`HasAlgDim V d`, `IsIrredComponent V₀ V`, and `HasAlgDim V₀ d`:
1. There is a single polynomial `g` of total degree at most `D ^ (n - d) - 1` such that
   `SinglesOut V V₀ (zeroLocus {g}) d` (so `DefinedInDegree (D ^ (n - d) - 1) (zeroLocus {g})`
   holds unconditionally, including when `V = V₀`).
2. Whenever `V ≠ V₀`, we have `d < n`, `2 ≤ D`, and `V₀` itself is cut out set-theoretically by a
   finite set `G` of polynomials of total degree at most `D ^ (n - d) - 1` (yielding both
   `SinglesOut V V₀ V₀ d` and `SinglesOutStandalone (D ^ (n - d) - 1) V₀ V₀ d`).
3. Whenever `n - d ≤ 2` (in particular for all positive-dimensional components in `n ≤ 3`), `V₀`
   is singled out by a single polynomial of total degree at most `D ^ 2 - 1`. -/
theorem sharp_singling_out_upper_bound (k : Type*) [Field k] [IsAlgClosed k]
    (n D d : ℕ) (hD : 1 ≤ D) (V V₀ : Set (Fin n → k))
    (hV : DefinedInDegree D V) (hVd : HasAlgDim V d)
    (hV₀ : IsIrredComponent V₀ V) (hV₀d : HasAlgDim V₀ d) :
    (∃ g : MvPolynomial (Fin n) k,
      g.totalDegree ≤ D ^ (n - d) - 1 ∧ SinglesOut V V₀ (zeroLocus {g}) d) ∧
    (V ≠ V₀ →
      d < n ∧ 2 ≤ D ∧
      ∃ G : Finset (MvPolynomial (Fin n) k),
        (∀ g ∈ G, g.totalDegree ≤ D ^ (n - d) - 1) ∧
        V₀ = zeroLocus (G : Set (MvPolynomial (Fin n) k)) ∧
        V ∩ V₀ = V₀ ∧
        SinglesOut V V₀ V₀ d ∧
        SinglesOutStandalone (D ^ (n - d) - 1) V₀ V₀ d) ∧
    (n - d ≤ 2 →
      ∃ g : MvPolynomial (Fin n) k,
        g.totalDegree ≤ D ^ 2 - 1 ∧ SinglesOut V V₀ (zeroLocus {g}) d) := by
  sorry

/-- **Theorem 6 (Sharpened characteristic-free binomial family with exact singling-out degree
`(D - 1) ^ 2 * D ^ (n - d - 2) + 1`).** For all `n, d, D` with `1 ≤ d`, `d + 2 ≤ n`, and `2 ≤ D`:
1. Over every field `k` of any characteristic, `binomialVariety k n d D` equals
   `flatComponent k n d ∪ monomialComponent k n d D`.
2. Over every infinite field `k`, every polynomial vanishing on `monomialComponent k n d D` and
   nonvanishing at some point of `flatComponent k n d` has total degree at least
   `(D - 1) ^ 2 * D ^ (n - d - 2) + 1`.
3. Over every algebraically closed field `k`, `binomialVariety k n d D` is defined in degree `D`,
   has exact Zariski dimension `d` and two distinct `d`-dimensional irreducible components
   `flatComponent k n d` and `monomialComponent k n d D`, and `monomialComponent k n d D` has
   exact minimum singling-out degree `(D - 1) ^ 2 * D ^ (n - d - 2) + 1` (attained set-
   theoretically by a single binomial of that exact total degree). -/
theorem binomial_family_exact_threshold (k : Type*) [Field k] (n d D : ℕ)
    (hd : 1 ≤ d) (hn : d + 2 ≤ n) (hD : 2 ≤ D) :
    (binomialVariety k n d D = flatComponent k n d ∪ monomialComponent k n d D) ∧
    ([Infinite k] → ∀ f : MvPolynomial (Fin n) k,
      (∀ x ∈ monomialComponent k n d D, MvPolynomial.eval x f = 0) →
      (∃ x ∈ flatComponent k n d, MvPolynomial.eval x f ≠ 0) →
        (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ≤ f.totalDegree) ∧
    ([IsAlgClosed k] →
      DefinedInDegree D (binomialVariety k n d D) ∧
      HasAlgDim (binomialVariety k n d D) d ∧
      IsIrredComponent (flatComponent k n d) (binomialVariety k n d D) ∧
      HasAlgDim (flatComponent k n d) d ∧
      IsIrredComponent (monomialComponent k n d D) (binomialVariety k n d D) ∧
      HasAlgDim (monomialComponent k n d D) d ∧
      flatComponent k n d ≠ monomialComponent k n d D ∧
      (∃ g : MvPolynomial (Fin n) k,
        g.totalDegree = (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ∧
        binomialVariety k n d D ∩ zeroLocus {g} = monomialComponent k n d D ∧
        SinglesOut (binomialVariety k n d D) (monomialComponent k n d D) (zeroLocus {g}) d) ∧
      (∀ (B : ℕ) (W : Set (Fin n → k)),
        DefinedInDegree B W →
        SinglesOut (binomialVariety k n d D) (monomialComponent k n d D) W d →
          (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ≤ B)) := by
  sorry

/-- **Theorem 7 (Complete two-sided codimension sandwich, affirmative `n ≤ 3` theorem, and
refutations of all fixed-exponent and polynomial degree bounds).** Over every algebraically closed
field `k` of any characteristic:
1. *(Two-sided codimension-`c` sandwich with asymptotic leading constant `1`)* For all `1 ≤ d`,
   `d + 2 ≤ n`, and `2 ≤ D`, writing `c = n - d ≥ 2`, the worst-case singling-out degree lies in
   `[(D - 1) ^ 2 * D ^ (c - 2) + 1, D ^ c - 1]` (in particular `[2, 3]` for `c = 2, D = 2`), with
   strict lower-order gap `(D ^ c - 1) - ((D - 1) ^ 2 * D ^ (c - 2) + 1) < 2 * D ^ (c - 1)`.
2. *(Unconditional affirmative `D ^ 2 - 1` bound in ambient dimensions `n ≤ 3`)* For all
   `1 ≤ n ≤ 3`, `1 ≤ D`, every dimension `d` (including `d = 0`), and every `(V, V₀)`, `V₀` is
   singled out by a single polynomial of total degree at most `D ^ 2 - 1` (hence by `W` with
   `DefinedInDegree (D ^ 2 - 1) W`).
3. *(Arbitrary-`B` refutation in fixed ambient dimension `n = B + 3` and curve dimension `d = 1`)*
   For every `B : ℕ`, no constant `C : ℕ` allows singling out in degree `C * (D ^ B + 1)`.
4. *(Fixed-degree `D = 2` exponential lower bound `2 ^ (n - 3) + 1` refuting every `f(2) * (n^A+1)`
   for intersections of quadrics)* For every `f : ℕ → ℕ` and `A : ℕ`, there exist `n ≥ 3` and a
   curve `V ⊆ k^n` cut out by homogeneous-or-binomial quadrics whose component requires degree
   strictly larger than `f 2 * (n ^ A + 1)`.
5. *(Refutation of every two-variable polynomial bound `C * (n ^ A * D ^ B + 1)`)* For every
   `A, B : ℕ`, no constant `C : ℕ` allows singling out in degree `C * (n ^ A * D ^ B + 1)`. -/
theorem codimension_sandwich_and_refutations (k : Type*) [Field k] [IsAlgClosed k] :
    (∀ n d D : ℕ, 1 ≤ d → d + 2 ≤ n → 2 ≤ D →
      (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ≤ D ^ (n - d) - 1 ∧
      (D ^ (n - d) - 1) - ((D - 1) ^ 2 * D ^ (n - d - 2) + 1) < 2 * D ^ (n - d - 1) ∧
      (∀ V V₀ : Set (Fin n → k),
        DefinedInDegree D V → HasAlgDim V d → IsIrredComponent V₀ V → HasAlgDim V₀ d →
          ∃ g : MvPolynomial (Fin n) k,
            g.totalDegree ≤ D ^ (n - d) - 1 ∧
            DefinedInDegree (D ^ (n - d) - 1) (zeroLocus {g}) ∧
            SinglesOut V V₀ (zeroLocus {g}) d) ∧
      (∃ V V₀ : Set (Fin n → k),
        DefinedInDegree D V ∧ HasAlgDim V d ∧ IsIrredComponent V₀ V ∧ HasAlgDim V₀ d ∧
        ∀ (B : ℕ) (W : Set (Fin n → k)),
          DefinedInDegree B W → SinglesOut V V₀ W d →
            (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ≤ B)) ∧
    (∀ (n D d : ℕ) (V V₀ : Set (Fin n → k)),
      1 ≤ n → n ≤ 3 → 1 ≤ D →
      DefinedInDegree D V → HasAlgDim V d → IsIrredComponent V₀ V → HasAlgDim V₀ d →
        ∃ g : MvPolynomial (Fin n) k,
          g.totalDegree ≤ D ^ 2 - 1 ∧
          DefinedInDegree (D ^ 2 - 1) (zeroLocus {g}) ∧
          SinglesOut V V₀ (zeroLocus {g}) d) ∧
    (∀ B : ℕ, ¬ ∃ C : ℕ, ∀ (D : ℕ) (V V₀ : Set (Fin (B + 3) → k)),
      1 ≤ D → DefinedInDegree D V → HasAlgDim V 1 → IsIrredComponent V₀ V → HasAlgDim V₀ 1 →
        ∃ W : Set (Fin (B + 3) → k),
          DefinedInDegree (C * (D ^ B + 1)) W ∧ SinglesOut V V₀ W 1) ∧
    (∀ (f : ℕ → ℕ) (A : ℕ), ¬ ∀ (n : ℕ) (V V₀ : Set (Fin n → k)),
      1 ≤ n → DefinedInDegree 2 V → HasAlgDim V 1 → IsIrredComponent V₀ V → HasAlgDim V₀ 1 →
        ∃ W : Set (Fin n → k),
          DefinedInDegree (f 2 * (n ^ A + 1)) W ∧ SinglesOut V V₀ W 1) ∧
    (∀ A B : ℕ, ¬ ∃ C : ℕ, ∀ (n D d : ℕ) (V V₀ : Set (Fin n → k)),
      1 ≤ n → 1 ≤ D → DefinedInDegree D V → HasAlgDim V d →
      IsIrredComponent V₀ V → HasAlgDim V₀ d →
        ∃ W : Set (Fin n → k),
          DefinedInDegree (C * (n ^ A * D ^ B + 1)) W ∧ SinglesOut V V₀ W d) := by
  sorry

/-- **Theorem 8 (Refutation of H A Helfgott's `O(n D^2)` question over every algebraically closed
field, already in ambient dimension `n = 4` and curve dimension `d = 1`).** -/
theorem not_mathoverflow_391224 (k : Type*) [Field k] [IsAlgClosed k] :
    ¬ ∃ C : ℕ, ∀ (n D d : ℕ) (V V₀ : Set (Fin n → k)),
        1 ≤ n → 1 ≤ D →
        DefinedInDegree D V →
        HasAlgDim V d →
        IsIrredComponent V₀ V →
        HasAlgDim V₀ d →
        ∃ W : Set (Fin n → k),
          DefinedInDegree (C * (n * D ^ 2 + 1)) W ∧
          SinglesOut V V₀ W d := by
  sorry

end Mathoverflow391224

end
