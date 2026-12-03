module
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-!
# Singling out irreducible components: sharp codimension degree bounds and counterexamples

We resolve the open questions posed by H A Helfgott (https://mathoverflow.net/questions/391224)
on the degree of polynomial equations needed to single out a top-dimensional irreducible component
`V₀` of an affine algebraic set `V ⊆ 𝔸^n_k` defined by polynomials of total degree at most `D`,
and determine the sharp behavior across all triples `(n, d, D)` over an arbitrary algebraically
closed field `k` of any characteristic:

1. **Formulation equivalence and finite generation**: Singling out `V₀` as the unique
   `d`-dimensional irreducible component of `V ∩ W` in degree `B` and the standalone variant (in
   which `W` itself has dimension `d` and `V₀` as its unique `d`-dimensional component) agree up
   to `max B D`, and every degree-`B` algebraic set is cut out by finitely many polynomials of
   total degree at most `B`.
2. **Exact boundary and codimension-one thresholds**: Over every algebraically closed field `k`,
   the worst-case singling-out degree equals `0` when `D = 1` or `d = n`, equals `1` when `d = 0`
   and `D ≥ 2` (`n ≥ 1`), and equals `D - 1` when `d = n - 1` (`n ≥ 2`, `D ≥ 1`).
3. **Weighted affine Bezout inequality and generic cone projection**: Over every algebraically
   closed field `k`, every `V ⊆ 𝔸^n_k` defined in degree at most `D ≥ 1` has finitely many
   irreducible components and satisfies `∑_Z projDeg(Z) * D ^ (dim Z) ≤ D ^ n`; every irreducible
   `V₀` of dimension `d` and projective degree `δ` is set-theoretically cut out by finitely many
   polynomials of total degree at most `δ`; and every top-dimensional component `V₀` of `V` is
   singled out by a single polynomial of total degree at most `D ^ (n - d) - 1` (and set-
   theoretically cut out in degree at most `D ^ (n - d) - 1` whenever `V ≠ V₀`). In particular,
   for codimension `n - d ≤ 2` (including all of `𝔸^3_k`), degree `D ^ 2 - 1` always suffices.
4. **Sharpened binomial counterexamples and refutation of all polynomial and separable bounds**:
   For all `n ≥ 3`, `1 ≤ d ≤ n - 2`, and `D ≥ 2`, an explicit variety `V_{n, d, D} ⊆ 𝔸^n_k` cut
   out by `n - d` binomials of total degree `D` decomposes over every field `k` into two
   `d`-dimensional components whose monomial component has exact minimum singling-out degree
   `(D - 1) ^ 2 * D ^ (n - d - 2) + 1`, pinning the asymptotic constant `1` of `D ^ (n - d)` for
   every fixed codimension `c = n - d ≥ 2` and refuting `O(D^2)` and `O(n D^2)` already at `n = 4,
   d = 1`, every `f(D) * (n ^ A + 1)` already for quadrics `D = 2, d = 1`, and every two-variable
   polynomial bound `C * (n ^ A * D ^ B + 1)`.
-/

@[expose] public section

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

/-! ### Section 1: Affine algebraic sets, Nullstellensatz bridge, and Zariski dimension -/

section BasicAlgebraicSets

private lemma mem_zeroLocus_iff {k : Type*} [CommSemiring k] {n : ℕ}
    {F : Set (MvPolynomial (Fin n) k)} {x : Fin n → k} :
    x ∈ zeroLocus F ↔ ∀ f ∈ F, MvPolynomial.eval x f = 0 :=
  Iff.rfl

private lemma zeroLocus_empty {k : Type*} [CommSemiring k] {n : ℕ} :
    zeroLocus (∅ : Set (MvPolynomial (Fin n) k)) = Set.univ := by
  ext x; simp [zeroLocus]

private lemma zeroLocus_singleton_zero {k : Type*} [CommSemiring k] {n : ℕ} :
    zeroLocus ({(0 : MvPolynomial (Fin n) k)} : Set (MvPolynomial (Fin n) k)) = Set.univ := by
  ext x; simp [zeroLocus]

private lemma zeroLocus_singleton_one {k : Type*} [CommSemiring k] [Nontrivial k] {n : ℕ} :
    zeroLocus ({(1 : MvPolynomial (Fin n) k)} : Set (MvPolynomial (Fin n) k)) = ∅ := by
  ext x; simp [zeroLocus]

private lemma zeroLocus_union {k : Type*} [CommSemiring k] {n : ℕ}
    (F₁ F₂ : Set (MvPolynomial (Fin n) k)) :
    zeroLocus (F₁ ∪ F₂) = zeroLocus F₁ ∩ zeroLocus F₂ := by
  ext x
  exact ⟨fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩,
    fun ⟨h₁, h₂⟩ f hf => hf.elim (h₁ f) (h₂ f)⟩

private lemma zeroLocus_anti {k : Type*} [CommSemiring k] {n : ℕ}
    {F₁ F₂ : Set (MvPolynomial (Fin n) k)} (h : F₁ ⊆ F₂) :
    zeroLocus F₂ ⊆ zeroLocus F₁ :=
  fun _ hx f hf => hx f (h hf)

private lemma zeroLocus_mul_set {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    (F₁ F₂ : Set (MvPolynomial (Fin n) k)) :
    zeroLocus {h | ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, h = f₁ * f₂} = zeroLocus F₁ ∪ zeroLocus F₂ := by
  ext x
  constructor
  · intro h
    by_cases h₁ : ∀ f₁ ∈ F₁, MvPolynomial.eval x f₁ = 0
    · exact Or.inl h₁
    · right
      rcases not_forall.mp h₁ with ⟨f₁, hf₁'⟩
      rw [Classical.not_imp] at hf₁'
      intro f₂ hf₂
      have hm := h (f₁ * f₂) ⟨f₁, hf₁'.1, f₂, hf₂, rfl⟩
      rw [map_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hf₁'.2
  · rintro (h₁ | h₂) _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    · rw [map_mul, h₁ f₁ hf₁, zero_mul]
    · rw [map_mul, h₂ f₂ hf₂, mul_zero]

private lemma isAlgebraicSet_univ {k : Type*} [CommSemiring k] {n : ℕ} :
    IsAlgebraicSet (Set.univ : Set (Fin n → k)) :=
  ⟨∅, zeroLocus_empty.symm⟩

private lemma isAlgebraicSet_empty {k : Type*} [CommSemiring k] [Nontrivial k] {n : ℕ} :
    IsAlgebraicSet (∅ : Set (Fin n → k)) :=
  ⟨{1}, zeroLocus_singleton_one.symm⟩

private lemma isAlgebraicSet_inter {k : Type*} [CommSemiring k] {n : ℕ}
    {V₁ V₂ : Set (Fin n → k)} (h₁ : IsAlgebraicSet V₁) (h₂ : IsAlgebraicSet V₂) :
    IsAlgebraicSet (V₁ ∩ V₂) := by
  rcases h₁ with ⟨F₁, rfl⟩
  rcases h₂ with ⟨F₂, rfl⟩
  exact ⟨F₁ ∪ F₂, (zeroLocus_union F₁ F₂).symm⟩

private lemma isAlgebraicSet_union {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    {V₁ V₂ : Set (Fin n → k)} (h₁ : IsAlgebraicSet V₁) (h₂ : IsAlgebraicSet V₂) :
    IsAlgebraicSet (V₁ ∪ V₂) := by
  rcases h₁ with ⟨F₁, rfl⟩
  rcases h₂ with ⟨F₂, rfl⟩
  exact ⟨_, (zeroLocus_mul_set F₁ F₂).symm⟩

private lemma isAlgebraicSet_biUnion_finset {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    {ι : Type*} (s : Finset ι) (V : ι → Set (Fin n → k))
    (hV : ∀ i ∈ s, IsAlgebraicSet (V i)) :
    IsAlgebraicSet (⋃ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraicSet_empty
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isAlgebraicSet_union (hV a (Finset.mem_insert_self a s))
      (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

private lemma isIrredAlgebraic_subset_biUnion {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    {ι : Type*} {Z : Set (Fin n → k)} (hZ : IsIrredAlgebraic Z)
    (s : Finset ι) (V : ι → Set (Fin n → k)) (hV : ∀ i ∈ s, IsAlgebraicSet (V i))
    (hsub : Z ⊆ ⋃ i ∈ s, V i) :
    ∃ i ∈ s, Z ⊆ V i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hZ.1 with ⟨x, hx⟩
    exact False.elim (by simpa using hsub hx)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hsub
    have ha := hV a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, IsAlgebraicSet (V i) := fun i hi => hV i (Finset.mem_insert_of_mem hi)
    rcases hZ.2.2 _ _ ha (isAlgebraicSet_biUnion_finset s V hs) hsub with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih hs h2 with ⟨i, hi, hZi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hZi⟩

private lemma definedInDegree_zero_univ {k : Type*} [CommSemiring k] {n : ℕ} :
    DefinedInDegree 0 (Set.univ : Set (Fin n → k)) :=
  ⟨∅, fun _ h => h.elim, zeroLocus_empty.symm⟩

private lemma definedInDegree_isAlgebraicSet {k : Type*} [CommSemiring k] {n D : ℕ}
    {V : Set (Fin n → k)} (hV : DefinedInDegree D V) : IsAlgebraicSet V := by
  rcases hV with ⟨F, _, rfl⟩; exact ⟨F, rfl⟩

private lemma definedInDegree_mono {k : Type*} [CommSemiring k] {n D₁ D₂ : ℕ}
    {V : Set (Fin n → k)} (hV : DefinedInDegree D₁ V) (h : D₁ ≤ D₂) :
    DefinedInDegree D₂ V := by
  rcases hV with ⟨F, hF, rfl⟩
  exact ⟨F, fun f hf => (hF f hf).trans h, rfl⟩

private lemma definedInDegree_inter {k : Type*} [CommSemiring k] {n D₁ D₂ : ℕ}
    {V₁ V₂ : Set (Fin n → k)} (h₁ : DefinedInDegree D₁ V₁) (h₂ : DefinedInDegree D₂ V₂) :
    DefinedInDegree (max D₁ D₂) (V₁ ∩ V₂) := by
  rcases h₁ with ⟨F₁, hF₁, rfl⟩
  rcases h₂ with ⟨F₂, hF₂, rfl⟩
  refine ⟨F₁ ∪ F₂, ?_, (zeroLocus_union F₁ F₂).symm⟩
  rintro f (hf | hf)
  · exact (hF₁ f hf).trans (le_max_left _ _)
  · exact (hF₂ f hf).trans (le_max_right _ _)

private lemma definedInDegree_singleton {k : Type*} [CommSemiring k] {n D : ℕ}
    (g : MvPolynomial (Fin n) k) (hg : g.totalDegree ≤ D) :
    DefinedInDegree D (zeroLocus ({g} : Set (MvPolynomial (Fin n) k))) :=
  ⟨{g}, fun f hf => by rwa [Set.mem_singleton_iff.mp hf], rfl⟩

private lemma zeroLocus_eq_span {k : Type*} [Field k] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) k)) :
    zeroLocus F = MvPolynomial.zeroLocus k (Ideal.span F) := by
  rw [MvPolynomial.zeroLocus_span]
  ext x; simp [zeroLocus, MvPolynomial.aeval_eq_eval]

private lemma zeroLocus_eq_submodule_span {k : Type*} [Field k] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) k)) :
    zeroLocus F = zeroLocus (Submodule.span k F : Set (MvPolynomial (Fin n) k)) := by
  ext x
  refine ⟨fun hx f hf => ?_, fun hx f hf => hx f (Submodule.subset_span hf)⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · exact fun g hg => hx g hg
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro c a _ ha; rw [Algebra.smul_def, map_mul, ha, mul_zero]

/-- The `k`-subspace of `MvPolynomial (Fin n) k` of polynomials of total degree at most `B` is
finite-dimensional. -/
private lemma finiteDimensional_totalDegreeLE (k : Type*) [Field k] (n B : ℕ) :
    let U : Submodule k (MvPolynomial (Fin n) k) :=
      { carrier := {f | f.totalDegree ≤ B}
        add_mem' := fun ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
        zero_mem' := by simp
        smul_mem' := fun c f hf => by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf) }
    Module.Finite k U := by
  intro U
  let M : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  have hle : U ≤ Submodule.span k ((fun α => MvPolynomial.monomial α (1 : k)) '' (M : Set _)) := by
    intro f hf
    change f.totalDegree ≤ B at hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hαM : α ∈ M := by
      simp only [M, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨fun i => α i, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, by simp⟩
      have h1 : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ j : Fin n, α j ≤ B := by
        have := MvPolynomial.le_totalDegree hα
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        exact this.trans hf
      omega
    have hsm : MvPolynomial.monomial α (MvPolynomial.coeff α f) =
        MvPolynomial.coeff α f • MvPolynomial.monomial α (1 : k) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hαM, rfl⟩)
  have hfg_top : Module.Finite k
      (Submodule.span k
        ((fun α => MvPolynomial.monomial α (1 : k)) '' (M : Set (Fin n →₀ ℕ)))) :=
    Module.Finite.span_of_finite k
      (M.finite_toSet.image fun α => MvPolynomial.monomial α (1 : k))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma definedInDegree_iff_finset {k : Type*} [Field k] {n B : ℕ}
    {V : Set (Fin n → k)} :
    DefinedInDegree B V ↔
      ∃ G : Finset (MvPolynomial (Fin n) k),
        (∀ g ∈ G, g.totalDegree ≤ B) ∧ V = zeroLocus (G : Set (MvPolynomial (Fin n) k)) := by
  refine ⟨?_, fun ⟨G, hG, hV⟩ => ⟨G, fun g hg => hG g hg, hV⟩⟩
  rintro ⟨F, hF, rfl⟩
  let U : Submodule k (MvPolynomial (Fin n) k) :=
    { carrier := {f | f.totalDegree ≤ B}
      add_mem' := fun ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c f hf => by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf) }
  have hfin : Module.Finite k U := finiteDimensional_totalDegreeLE k n B
  have hnoeth : IsNoetherian k U := inferInstance
  let W : Submodule k (MvPolynomial (Fin n) k) := Submodule.span k F
  have hWU : W ≤ U := Submodule.span_le.mpr hF
  have hfg : (W.comap U.subtype).FG := hnoeth.noetherian _
  rcases hfg with ⟨S, hS⟩
  classical
  let G : Finset (MvPolynomial (Fin n) k) := S.image Subtype.val
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨u, _, rfl⟩
    exact u.2
  · have hcoe : (G : Set (MvPolynomial (Fin n) k)) = Subtype.val '' (S : Set U) :=
      Finset.coe_image
    have hspan : Submodule.span k (G : Set (MvPolynomial (Fin n) k)) = W := by
      have hmap := congrArg (Submodule.map U.subtype) hS
      rw [Submodule.map_span, Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr hWU] at hmap
      rwa [hcoe]
    have h1 : zeroLocus F = zeroLocus (W : Set (MvPolynomial (Fin n) k)) :=
      zeroLocus_eq_submodule_span (k := k) F
    have h2 : zeroLocus (G : Set (MvPolynomial (Fin n) k)) =
        zeroLocus (Submodule.span k (G : Set (MvPolynomial (Fin n) k)) :
          Set (MvPolynomial (Fin n) k)) :=
      zeroLocus_eq_submodule_span (k := k) (G : Set (MvPolynomial (Fin n) k))
    rw [h1, h2, hspan]

private lemma hasIrredChain_mono {k : Type*} [CommSemiring k] {n d : ℕ}
    {V₁ V₂ : Set (Fin n → k)} (h : V₁ ⊆ V₂) (hc : HasIrredChain V₁ d) :
    HasIrredChain V₂ d := by
  rcases hc with ⟨C, hC, hsm⟩
  exact ⟨C, fun i => ⟨(hC i).1, (hC i).2.trans h⟩, hsm⟩

private lemma hasAlgDim_unique {k : Type*} [CommSemiring k] {n d₁ d₂ : ℕ}
    {V : Set (Fin n → k)} (h₁ : HasAlgDim V d₁) (h₂ : HasAlgDim V d₂) : d₁ = d₂ :=
  le_antisymm (h₂.2 d₁ h₁.1) (h₁.2 d₂ h₂.1)

private lemma hasAlgDim_le_of_subset {k : Type*} [CommSemiring k] {n d₁ d₂ : ℕ}
    {V₁ V₂ : Set (Fin n → k)} (hsub : V₁ ⊆ V₂) (h₁ : HasAlgDim V₁ d₁) (h₂ : HasAlgDim V₂ d₂) :
    d₁ ≤ d₂ :=
  h₂.2 d₁ (hasIrredChain_mono hsub h₁.1)

private lemma hasAlgDim_sandwich {k : Type*} [CommSemiring k] {n d : ℕ}
    {V₀ U V : Set (Fin n → k)} (h₁ : V₀ ⊆ U) (h₂ : U ⊆ V)
    (hV₀ : HasAlgDim V₀ d) (hV : HasAlgDim V d) : HasAlgDim U d :=
  ⟨hasIrredChain_mono h₁ hV₀.1, fun m hm => hV.2 m (hasIrredChain_mono h₂ hm)⟩

private lemma isIrredComponent_of_subset {k : Type*} [CommSemiring k] {n : ℕ}
    {V₀ U V : Set (Fin n → k)} (hcomp : IsIrredComponent V₀ V) (hVU : V₀ ⊆ U) (hUV : U ⊆ V) :
    IsIrredComponent V₀ U :=
  ⟨hcomp.1, hVU, fun Z' hZ' h1 h2 => hcomp.2.2 Z' hZ' h1 (h2.trans hUV)⟩

private lemma singlesOut_self_univ {k : Type*} [CommSemiring k] {n d : ℕ}
    {V V₀ : Set (Fin n → k)} (hcomp : IsIrredComponent V₀ V)
    (huniq : ∀ Z : Set (Fin n → k), IsIrredComponent Z V → HasAlgDim Z d → Z = V₀) :
    SinglesOut V V₀ Set.univ d := by
  rw [SinglesOut, Set.inter_univ]
  exact ⟨hcomp, huniq⟩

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
  refine ⟨fun _ _ => definedInDegree_iff_finset, ?_⟩
  intro D B d V V₀ W hV hVd hV₀ hV₀d
  constructor
  · rintro ⟨hW, hso⟩
    exact ⟨Nat.max_comm D B ▸ definedInDegree_inter hV hW,
      hasAlgDim_sandwich hso.1.2.1 Set.inter_subset_left hV₀d hVd, hso.1, hso.2⟩
  · rintro ⟨hW, hWd, hV₀W, huniq⟩
    refine ⟨hW, isIrredComponent_of_subset hV₀W (Set.subset_inter hV₀.2.1 hV₀W.2.1)
      Set.inter_subset_right, ?_⟩
    intro Z hZ hZd
    have hZcompW : IsIrredComponent Z W := by
      refine ⟨hZ.1, hZ.2.1.trans Set.inter_subset_right, fun Z' hZ' hZZ' hZ'W => ?_⟩
      by_contra hne
      have hss : Z ⊂ Z' := lt_of_le_of_ne hZZ' (Ne.symm hne)
      rcases hZd.1 with ⟨C, hC, hsm⟩
      let C' : Fin (d + 2) → Set (Fin n → k) :=
        Fin.snoc (fun i : Fin (d + 1) => C i) Z'
      have hchain : HasIrredChain W (d + 1) := by
        refine ⟨C', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [C', Fin.snoc_last]; exact ⟨hZ', hZ'W⟩
          · intro j; simp only [C', Fin.snoc_castSucc]
            exact ⟨(hC j).1, (hC j).2.trans (hZZ'.trans hZ'W)⟩
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last i₂))
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro _
              simp only [C', Fin.snoc_castSucc, Fin.snoc_last]
              exact lt_of_le_of_lt (hC j₁).2 hss
            · intro hlt'
              simp only [C', Fin.snoc_castSucc]
              exact hsm (Fin.castSucc_lt_castSucc_iff.mp hlt')
      exact absurd (hWd.2 (d + 1) hchain) (by omega)
    exact huniq Z hZcompW hZd

end BasicAlgebraicSets

section NullstellensatzBridge

private lemma mem_vanishingIdeal_iff' {k : Type*} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} {f : MvPolynomial (Fin n) k} :
    f ∈ MvPolynomial.vanishingIdeal k V ↔ ∀ x ∈ V, MvPolynomial.eval x f = 0 := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  simp [MvPolynomial.aeval_eq_eval]

private lemma isAlgebraicSet_iff_zeroLocus_ideal {k : Type*} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} :
    IsAlgebraicSet V ↔ ∃ I : Ideal (MvPolynomial (Fin n) k), V = MvPolynomial.zeroLocus k I := by
  constructor
  · rintro ⟨F, rfl⟩; exact ⟨Ideal.span F, zeroLocus_eq_span F⟩
  · rintro ⟨I, rfl⟩; exact ⟨(I : Set _), by rw [zeroLocus_eq_span, Ideal.span_eq]⟩

private lemma zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet {k : Type*} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k V) = V := by
  rcases isAlgebraicSet_iff_zeroLocus_ideal.mp hV with ⟨I, rfl⟩
  apply Set.Subset.antisymm
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro f hf
    exact hx f (MvPolynomial.le_vanishingIdeal_zeroLocus (K := k) I hf)
  · exact MvPolynomial.zeroLocus_vanishingIdeal_le _

private lemma vanishingIdeal_eq_top_iff {k : Type*} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    MvPolynomial.vanishingIdeal k V = ⊤ ↔ V = ∅ := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact MvPolynomial.vanishingIdeal_empty⟩
  rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV, h]
  exact MvPolynomial.zeroLocus_top

private lemma hasAlgDim_nonempty {k : Type*} [CommSemiring k] {n : ℕ}
    {V : Set (Fin n → k)} {d : ℕ} (hd : HasAlgDim V d) : V.Nonempty := by
  rcases hd.1 with ⟨C, hC, _⟩
  exact (hC 0).1.1.mono (hC 0).2

private lemma hasAlgDim_union_max {k : Type*} [CommSemiring k] {n : ℕ}
    {V₁ V₂ : Set (Fin n → k)} {d₁ d₂ : ℕ}
    (h₁ : IsIrredAlgebraic V₁) (h₂ : IsIrredAlgebraic V₂)
    (hd₁ : HasAlgDim V₁ d₁) (hd₂ : HasAlgDim V₂ d₂) :
    HasAlgDim (V₁ ∪ V₂) (max d₁ d₂) := by
  refine ⟨?_, ?_⟩
  · rcases le_total d₁ d₂ with h | h
    · rw [max_eq_right h]; exact hasIrredChain_mono Set.subset_union_right hd₂.1
    · rw [max_eq_left h]; exact hasIrredChain_mono Set.subset_union_left hd₁.1
  · intro m ⟨C, hC, hsm⟩
    rcases (hC (Fin.last m)).1.2.2 V₁ V₂ h₁.2.1 h₂.2.1 (hC (Fin.last m)).2 with hL | hR
    · refine (hd₁.2 m ⟨C, fun i => ⟨(hC i).1, ?_⟩, hsm⟩).trans (le_max_left _ _)
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · exact hL
      · exact (hsm hlt).le.trans hL
    · refine (hd₂.2 m ⟨C, fun i => ⟨(hC i).1, ?_⟩, hsm⟩).trans (le_max_right _ _)
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · exact hR
      · exact (hsm hlt).le.trans hR

private lemma isIrredComponent_of_two {k : Type*} [CommSemiring k] {n : ℕ}
    {Z₁ Z₂ : Set (Fin n → k)}
    (h₁ : IsIrredAlgebraic Z₁) (h₂ : IsIrredAlgebraic Z₂)
    (hn12 : ¬ Z₁ ⊆ Z₂) (hn21 : ¬ Z₂ ⊆ Z₁) :
    IsIrredComponent Z₁ (Z₁ ∪ Z₂) ∧ IsIrredComponent Z₂ (Z₁ ∪ Z₂) := by
  refine ⟨⟨h₁, Set.subset_union_left, fun Z' hZ' h1 h2 => ?_⟩,
    ⟨h₂, Set.subset_union_right, fun Z' hZ' h1 h2 => ?_⟩⟩
  · rcases hZ'.2.2 Z₁ Z₂ h₁.2.1 h₂.2.1 h2 with hA | hB
    · exact Set.Subset.antisymm hA h1
    · exact (hn12 (h1.trans hB)).elim
  · rcases hZ'.2.2 Z₁ Z₂ h₁.2.1 h₂.2.1 h2 with hA | hB
    · exact (hn21 (h1.trans hA)).elim
    · exact Set.Subset.antisymm hB h1

variable {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}

private lemma zeroLocus_ideal_nonempty_of_ne_top {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I ≠ ⊤) : (MvPolynomial.zeroLocus k I).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hrad := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := k) (K := k) I
  rw [hemp, MvPolynomial.vanishingIdeal_empty] at hrad
  exact hI ((Ideal.radical_eq_top (I := I)).mp hrad.symm)

omit [IsAlgClosed k] in
private lemma isIrredAlgebraic_iff_isPrime {Z : Set (Fin n → k)} :
    IsIrredAlgebraic Z ↔ IsAlgebraicSet Z ∧ (MvPolynomial.vanishingIdeal k Z).IsPrime := by
  constructor
  · rintro ⟨hne, hZ, hirr⟩
    refine ⟨hZ, ?_⟩
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop => hne.ne_empty ((vanishingIdeal_eq_top_iff hZ).mp htop), ?_⟩
    intro f g hfg
    have hsub : Z ⊆ zeroLocus {f} ∪ zeroLocus {g} := by
      intro x hx
      have h0 := mem_vanishingIdeal_iff'.mp hfg x hx
      rw [map_mul] at h0
      rcases mul_eq_zero.mp h0 with hf | hg
      · exact Or.inl fun p hp => by rwa [Set.mem_singleton_iff.mp hp]
      · exact Or.inr fun p hp => by rwa [Set.mem_singleton_iff.mp hp]
    rcases hirr _ _ ⟨{f}, rfl⟩ ⟨{g}, rfl⟩ hsub with hf | hg
    · exact Or.inl (mem_vanishingIdeal_iff'.mpr fun x hx => hf hx f rfl)
    · exact Or.inr (mem_vanishingIdeal_iff'.mpr fun x hx => hg hx g rfl)
  · rintro ⟨hZ, hP⟩
    refine ⟨?_, hZ, ?_⟩
    · by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hP.ne_top ((vanishingIdeal_eq_top_iff hZ).mpr hemp)
    · intro V₁ V₂ hV₁ hV₂ hsub
      by_contra hnot
      have h1 : ¬ Z ⊆ V₁ := fun h => hnot (Or.inl h)
      have h2 : ¬ Z ⊆ V₂ := fun h => hnot (Or.inr h)
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV₁] at h1
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV₂] at h2
      rcases Set.not_subset.mp h1 with ⟨x₁, hx₁, hx₁n⟩
      rcases Set.not_subset.mp h2 with ⟨x₂, hx₂, hx₂n⟩
      rw [MvPolynomial.mem_zeroLocus_iff] at hx₁n hx₂n
      have hf₁ : ∃ f ∈ MvPolynomial.vanishingIdeal k V₁, MvPolynomial.eval x₁ f ≠ 0 := by
        by_contra hall
        exact hx₁n fun f hf => by
          rw [MvPolynomial.aeval_eq_eval]
          by_contra hne; exact hall ⟨f, hf, hne⟩
      have hf₂ : ∃ g ∈ MvPolynomial.vanishingIdeal k V₂, MvPolynomial.eval x₂ g ≠ 0 := by
        by_contra hall
        exact hx₂n fun g hg => by
          rw [MvPolynomial.aeval_eq_eval]
          by_contra hne; exact hall ⟨g, hg, hne⟩
      rcases hf₁ with ⟨f, hf, hfx⟩
      rcases hf₂ with ⟨g, hg, hgx⟩
      have hfg : f * g ∈ MvPolynomial.vanishingIdeal k Z := by
        rw [mem_vanishingIdeal_iff']
        intro x hx
        rw [map_mul]
        rcases hsub hx with hA | hB
        · rw [mem_vanishingIdeal_iff'.mp hf x hA, zero_mul]
        · rw [mem_vanishingIdeal_iff'.mp hg x hB, mul_zero]
      rcases hP.mem_or_mem hfg with hfZ | hgZ
      · exact hfx (mem_vanishingIdeal_iff'.mp hfZ x₁ hx₁)
      · exact hgx (mem_vanishingIdeal_iff'.mp hgZ x₂ hx₂)

private lemma isIrredAlgebraic_zeroLocus_prime (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] :
    IsIrredAlgebraic (MvPolynomial.zeroLocus k P) := by
  rw [isIrredAlgebraic_iff_isPrime]
  refine ⟨isAlgebraicSet_iff_zeroLocus_ideal.mpr ⟨P, rfl⟩, ?_⟩
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P]
  infer_instance

private lemma prime_zeroLocus_strictAnti {P Q : Ideal (MvPolynomial (Fin n) k)}
    [P.IsPrime] [Q.IsPrime] :
    MvPolynomial.zeroLocus k Q ⊂ MvPolynomial.zeroLocus k P ↔ P < Q := by
  constructor
  · intro hss
    have hle : P ≤ Q := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) P,
        ← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) Q]
      exact MvPolynomial.vanishingIdeal_anti_mono hss.le
    refine lt_of_le_of_ne hle fun heq => hss.ne (by rw [heq])
  · intro hlt
    refine lt_of_le_of_ne (MvPolynomial.zeroLocus_anti_mono hlt.le) fun heq => hlt.ne ?_
    have hvi := congrArg (MvPolynomial.vanishingIdeal k) heq
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) Q,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) P] at hvi
    exact hvi.symm

private lemma isIrredComponent_iff_minimalPrime {V Z : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    IsIrredComponent Z V ↔
      IsAlgebraicSet Z ∧
        MvPolynomial.vanishingIdeal k Z ∈ (MvPolynomial.vanishingIdeal k V).minimalPrimes := by
  constructor
  · rintro ⟨hZ, hZV, hmax⟩
    rcases isIrredAlgebraic_iff_isPrime.mp hZ with ⟨hZa, hZp⟩
    refine ⟨hZa, ⟨hZp, MvPolynomial.vanishingIdeal_anti_mono hZV⟩, ?_⟩
    rintro Q ⟨hQp, hQV⟩ hQZ
    have hZQ : Z ⊆ MvPolynomial.zeroLocus k Q := by
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa]
      exact MvPolynomial.zeroLocus_anti_mono hQZ
    have hQV' : MvPolynomial.zeroLocus k Q ⊆ V := by
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV]
      exact MvPolynomial.zeroLocus_anti_mono hQV
    have heq := hmax _ (isIrredAlgebraic_zeroLocus_prime (P := Q)) hZQ hQV'
    have hvi := congrArg (MvPolynomial.vanishingIdeal k) heq
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) Q] at hvi
    exact hvi.ge
  · rintro ⟨hZa, ⟨hZp, hZV⟩, hmin⟩
    have hZi : IsIrredAlgebraic Z := isIrredAlgebraic_iff_isPrime.mpr ⟨hZa, hZp⟩
    have hZV' : Z ⊆ V := by
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa,
        ← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV]
      exact MvPolynomial.zeroLocus_anti_mono hZV
    refine ⟨hZi, hZV', fun Z' hZ' hZZ' hZ'V => ?_⟩
    rcases isIrredAlgebraic_iff_isPrime.mp hZ' with ⟨hZ'a, hZ'p⟩
    have hle := hmin ⟨hZ'p, MvPolynomial.vanishingIdeal_anti_mono hZ'V⟩
      (MvPolynomial.vanishingIdeal_anti_mono hZZ')
    have heq : MvPolynomial.vanishingIdeal k Z' = MvPolynomial.vanishingIdeal k Z :=
      le_antisymm (MvPolynomial.vanishingIdeal_anti_mono hZZ') hle
    rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZ'a,
      ← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa, heq]

private lemma exists_irredComponent_superset {V Z : Set (Fin n → k)}
    (hV : IsAlgebraicSet V) (hZ : IsIrredAlgebraic Z) (hZV : Z ⊆ V) :
    ∃ W : Set (Fin n → k), IsIrredComponent W V ∧ Z ⊆ W := by
  rcases isIrredAlgebraic_iff_isPrime.mp hZ with ⟨hZa, _⟩
  have hle : MvPolynomial.vanishingIdeal k V ≤ MvPolynomial.vanishingIdeal k Z :=
    MvPolynomial.vanishingIdeal_anti_mono hZV
  rcases Ideal.exists_minimalPrimes_le hle with ⟨Q, hQmin, hQZ⟩
  have : Q.IsPrime := hQmin.1.1
  refine ⟨MvPolynomial.zeroLocus k Q, ?_, ?_⟩
  · rw [isIrredComponent_iff_minimalPrime hV]
    refine ⟨isAlgebraicSet_iff_zeroLocus_ideal.mpr ⟨Q, rfl⟩, ?_⟩
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) Q]
  · rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa]
    exact MvPolynomial.zeroLocus_anti_mono hQZ

private lemma isAlgebraicSet_singleton {k : Type*} [Field k] {n : ℕ} (x : Fin n → k) :
    DefinedInDegree 1 ({x} : Set (Fin n → k)) := by
  refine ⟨Set.range fun i : Fin n => MvPolynomial.X i - MvPolynomial.C (x i), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp [MvPolynomial.totalDegree_C]
  · ext y
    constructor
    · rintro rfl _ ⟨i, rfl⟩
      simp
    · intro h
      funext i
      have hi := h (MvPolynomial.X i - MvPolynomial.C (x i)) ⟨i, rfl⟩
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hi
      exact sub_eq_zero.mp hi

private lemma isIrredAlgebraic_singleton {k : Type*} [Field k] {n : ℕ} (x : Fin n → k) :
    IsIrredAlgebraic ({x} : Set (Fin n → k)) :=
  ⟨Set.singleton_nonempty x, definedInDegree_isAlgebraicSet (isAlgebraicSet_singleton x),
    fun _ _ _ _ h => (h rfl).imp Set.singleton_subset_iff.mpr Set.singleton_subset_iff.mpr⟩

private lemma exists_finset_irredComponents {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    ∃ comps : Finset (Set (Fin n → k)),
      (∀ Z : Set (Fin n → k), Z ∈ comps ↔ IsIrredComponent Z V) ∧
      V = ⋃ Z ∈ comps, Z := by
  classical
  have hfin : (MvPolynomial.vanishingIdeal k V).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) k) _
  refine ⟨hfin.toFinset.image (MvPolynomial.zeroLocus k), ?_, ?_⟩
  · intro Z
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have : Q.IsPrime := hQ.1.1
      rw [isIrredComponent_iff_minimalPrime hV]
      refine ⟨isAlgebraicSet_iff_zeroLocus_ideal.mpr ⟨Q, rfl⟩, ?_⟩
      rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (k := k) (K := k) Q]
    · intro hZc
      rcases (isIrredComponent_iff_minimalPrime hV).mp hZc with ⟨hZa, hmin⟩
      exact ⟨MvPolynomial.vanishingIdeal k Z, hmin,
        zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · intro hx
      rcases exists_irredComponent_superset hV (isIrredAlgebraic_singleton x)
          (Set.singleton_subset_iff.mpr hx) with ⟨W, hWc, hxW⟩
      rcases (isIrredComponent_iff_minimalPrime hV).mp hWc with ⟨hWa, hmin⟩
      exact ⟨W, ⟨MvPolynomial.vanishingIdeal k W, hmin,
        zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hWa⟩, hxW rfl⟩
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, hx⟩
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV]
      exact MvPolynomial.zeroLocus_anti_mono hQ.1.2 hx

/-- Exact equivalence between `HasIrredChain V d` and a length-`d` `LTSeries` in
`PrimeSpectrum (MvPolynomial (Fin n) k ⧸ vanishingIdeal k V)`. -/
private lemma hasIrredChain_iff_ltSeries {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) (d : ℕ) :
    HasIrredChain V d ↔
      Nonempty { s : LTSeries
        (PrimeSpectrum (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k V)) //
          s.length = d } := by
  set I := MvPolynomial.vanishingIdeal k V
  constructor
  · rintro ⟨C, hC, hsm⟩
    let P : Fin (d + 1) → Ideal (MvPolynomial (Fin n) k) :=
      fun i => MvPolynomial.vanishingIdeal k (C (Fin.rev i))
    have hPp : ∀ i, (P i).IsPrime :=
      fun i => (isIrredAlgebraic_iff_isPrime.mp (hC (Fin.rev i)).1).2
    have hPI : ∀ i, I ≤ P i :=
      fun i => MvPolynomial.vanishingIdeal_anti_mono (hC (Fin.rev i)).2
    let Q : Fin (d + 1) → PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I) :=
      fun i => ⟨(P i).map (Ideal.Quotient.mk I), by
        have := hPp i
        exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hPI i)⟩
    refine ⟨⟨{ length := d, toFun := Q, step := ?_ }, rfl⟩⟩
    intro i
    change (P i.castSucc).map (Ideal.Quotient.mk I) < (P i.succ).map (Ideal.Quotient.mk I)
    have hrev : Fin.rev i.succ < Fin.rev i.castSucc :=
      Fin.rev_lt_rev.mpr i.castSucc_lt_succ
    have hss : C (Fin.rev i.succ) ⊂ C (Fin.rev i.castSucc) := hsm hrev
    have hca := (isIrredAlgebraic_iff_isPrime.mp (hC (Fin.rev i.succ)).1).1
    have hcb := (isIrredAlgebraic_iff_isPrime.mp (hC (Fin.rev i.castSucc)).1).1
    have hPlt : P i.castSucc < P i.succ := by
      have hle : P i.castSucc ≤ P i.succ := MvPolynomial.vanishingIdeal_anti_mono hss.le
      refine lt_of_le_of_ne hle fun heq => hss.ne ?_
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hca,
        ← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hcb]
      exact congrArg (MvPolynomial.zeroLocus k) heq.symm
    have hcomap : ∀ j, ((P j).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P j := by
      intro j
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hPI j)]
    refine lt_of_le_of_ne (Ideal.map_mono hPlt.le) fun heq => hPlt.ne ?_
    rw [← hcomap i.castSucc, ← hcomap i.succ, heq]
  · rintro ⟨⟨s, rfl⟩⟩
    let P : Fin (s.length + 1) → Ideal (MvPolynomial (Fin n) k) :=
      fun i => (s (Fin.rev i)).asIdeal.comap (Ideal.Quotient.mk I)
    have hPp : ∀ i, (P i).IsPrime := fun i => (s (Fin.rev i)).isPrime.comap _
    have hPI : ∀ i, I ≤ P i := fun i x hx => by
      change Ideal.Quotient.mk I x ∈ (s (Fin.rev i)).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Ideal.zero_mem _
    refine ⟨fun i => MvPolynomial.zeroLocus k (P i), ?_, ?_⟩
    · intro i
      have : (P i).IsPrime := hPp i
      refine ⟨isIrredAlgebraic_zeroLocus_prime (P := P i), ?_⟩
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV]
      exact MvPolynomial.zeroLocus_anti_mono (hPI i)
    · intro i₁ i₂ hlt
      have : (P i₁).IsPrime := hPp i₁
      have : (P i₂).IsPrime := hPp i₂
      rw [prime_zeroLocus_strictAnti]
      have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hlt
      have hslt : (s (Fin.rev i₂)).asIdeal < (s (Fin.rev i₁)).asIdeal :=
        s.strictMono hrev
      refine lt_of_le_of_ne (Ideal.comap_mono hslt.le) fun heq => hslt.ne ?_
      have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) heq
      simpa [P, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using hmap

private lemma hasAlgDim_iff_ringKrullDim {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) (d : ℕ) :
    HasAlgDim V d ↔
      ringKrullDim (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k V) =
        (d : WithBot ℕ∞) := by
  set R := MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k V
  constructor
  · rintro ⟨hcd, hmax⟩
    rcases (hasIrredChain_iff_ltSeries hV d).mp hcd with ⟨⟨sd, hsd⟩⟩
    apply le_antisymm
    · refine iSup_le fun s => ?_
      have hm : s.length ≤ d :=
        hmax s.length ((hasIrredChain_iff_ltSeries hV s.length).mpr ⟨⟨s, rfl⟩⟩)
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hm)
    · rw [← hsd]
      exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) sd
  · intro hdim
    have hle : ringKrullDim R ≤ (d : WithBot ℕ∞) := hdim.le
    refine ⟨?_, ?_⟩
    · rw [hasIrredChain_iff_ltSeries hV d]
      by_contra hno
      have hlt : ∀ s : LTSeries (PrimeSpectrum R), s.length < d := by
        intro s
        by_contra hge'
        have hdle : d ≤ s.length := Nat.not_lt.mp hge'
        let tr : LTSeries (PrimeSpectrum R) :=
          { length := d
            toFun := fun i => s ⟨i.val, by omega⟩
            step := fun i => s.step ⟨i.val, by omega⟩ }
        exact hno ⟨⟨tr, rfl⟩⟩
      by_cases hd0 : d = 0
      · subst hd0
        have : IsEmpty (PrimeSpectrum R) :=
          ⟨fun p => Nat.not_lt_zero 0 (hlt (RelSeries.singleton _ p))⟩
        have hbot : ringKrullDim R = ⊥ := Order.krullDim_eq_bot
        rw [hbot] at hdim; exact absurd hdim (by simp)
      · have hle' : ringKrullDim R ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
          iSup_le fun s =>
            WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by have := hlt s; omega))
        rw [hdim] at hle'
        have : d ≤ d - 1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle')
        omega
    · intro m hm
      rcases (hasIrredChain_iff_ltSeries hV m).mp hm with ⟨⟨sm, hsm⟩⟩
      have hmle : (m : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
        rw [← hsm]
        exact (le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) sm).trans hle
      exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hmle)

private lemma ringKrullDim_mvPolynomial_fin (k : Type*) [Field k] (m : ℕ) :
    ringKrullDim (MvPolynomial (Fin m) k) = (m : WithBot ℕ∞) := by
  have hk0 : ringKrullDim k = 0 :=
    le_antisymm (Ring.krullDimLE_iff.mp (Ring.krullDimLE_zero_iff.mpr fun I hI => by
        rcases Ideal.eq_bot_or_top I with rfl | ht
        · exact Ideal.bot_isMaximal
        · exact (hI.ne_top ht).elim))
      ringKrullDim_nonneg_of_nontrivial
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hk0,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

private lemma exists_hasAlgDim_of_nonempty {V : Set (Fin n → k)}
    (hV : IsAlgebraicSet V) (hne : V.Nonempty) : ∃ d ≤ n, HasAlgDim V d := by
  set I := MvPolynomial.vanishingIdeal k V
  have hne_top : I ≠ ⊤ := fun h => hne.ne_empty ((vanishingIdeal_eq_top_iff hV).mp h)
  have : Nontrivial (MvPolynomial (Fin n) k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) k ⧸ I) :=
    ringKrullDim_nonneg_of_nontrivial
  have hn : ringKrullDim (MvPolynomial (Fin n) k ⧸ I) ≤ (n : WithBot ℕ∞) :=
    (ringKrullDim_quotient_le I).trans (ringKrullDim_mvPolynomial_fin k n).le
  cases hd : ringKrullDim (MvPolynomial (Fin n) k ⧸ I) with
  | bot => rw [hd] at h0; exact absurd h0 (by simp)
  | coe e =>
    cases e with
    | top => rw [hd] at hn; exact absurd (WithBot.coe_le_coe.mp hn) (by simp)
    | coe d =>
      rw [hd] at hn
      have hdn : d ≤ n := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hn)
      exact ⟨d, hdn, (hasAlgDim_iff_ringKrullDim hV d).mpr hd⟩

private lemma hasAlgDim_le_ambient {V : Set (Fin n → k)} {d : ℕ}
    (hV : IsAlgebraicSet V) (hd : HasAlgDim V d) : d ≤ n := by
  rcases exists_hasAlgDim_of_nonempty hV (hasAlgDim_nonempty hd) with ⟨d', hd'n, hd'⟩
  rwa [hasAlgDim_unique hd hd']

private lemma vanishingIdeal_univ_eq_bot (k : Type*) [Field k] [Infinite k] (m : ℕ) :
    MvPolynomial.vanishingIdeal k (Set.univ : Set (Fin m → k)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hev : ∀ x : Fin m → k, MvPolynomial.eval x f = 0 := by
    intro x
    have := MvPolynomial.mem_vanishingIdeal_iff.mp hf x trivial
    rwa [MvPolynomial.aeval_eq_eval] at this
  have hvan : ∀ (r : ℕ) (p : MvPolynomial (Fin r) k),
      (∀ x : Fin r → k, MvPolynomial.eval x p = 0) → p = 0 := by
    intro r
    induction r with
    | zero =>
      intro p hp
      have h0 := hp Fin.elim0
      rw [MvPolynomial.eq_C_of_isEmpty p] at h0 ⊢
      rw [MvPolynomial.eval_C] at h0
      rw [h0, map_zero]
    | succ r ih =>
      intro p hp
      apply (MvPolynomial.finSuccEquiv k r).injective
      rw [map_zero]
      apply Polynomial.ext
      intro d
      rw [Polynomial.coeff_zero]
      apply ih
      intro y
      have hpoly : Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv k r p) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _
          ((Set.infinite_univ (α := k)).mono fun t _ => by
            have hfse : ∀ q : MvPolynomial (Fin (r + 1)) k,
                (Polynomial.map (MvPolynomial.eval y)
                  (MvPolynomial.finSuccEquiv k r q)).eval t =
                MvPolynomial.eval (Fin.cons t y) q := fun q => by
              induction q using MvPolynomial.induction_on with
              | C c => simp [MvPolynomial.finSuccEquiv_apply]
              | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
              | mul_X q₁ i h₁ =>
                refine Fin.cases ?_ (fun j => ?_) i <;>
                  simp [map_mul, h₁, MvPolynomial.finSuccEquiv_X_zero,
                    MvPolynomial.finSuccEquiv_X_succ]
            change (Polynomial.map (MvPolynomial.eval y)
              (MvPolynomial.finSuccEquiv k r p)).eval t = 0
            rw [hfse]; exact hp (Fin.cons t y))
      simpa [Polynomial.coeff_map] using congrArg (fun q => Polynomial.coeff q d) hpoly
  exact hvan m f hev

private lemma hasAlgDim_univ : HasAlgDim (Set.univ : Set (Fin n → k)) n := by
  rw [hasAlgDim_iff_ringKrullDim isAlgebraicSet_univ n, vanishingIdeal_univ_eq_bot]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin n) k)),
    ringKrullDim_mvPolynomial_fin]

private lemma isIrredAlgebraic_univ : IsIrredAlgebraic (Set.univ : Set (Fin n → k)) := by
  rw [isIrredAlgebraic_iff_isPrime, vanishingIdeal_univ_eq_bot]
  exact ⟨isAlgebraicSet_univ, Ideal.isPrime_bot⟩

private lemma isIrredAlgebraic_strict_subset_dim_lt {k : Type*} [CommSemiring k] {n : ℕ}
    {Z₁ Z₂ : Set (Fin n → k)} {d₁ d₂ : ℕ}
    (hZ₂ : IsIrredAlgebraic Z₂) (hss : Z₁ ⊂ Z₂)
    (hd₁ : HasAlgDim Z₁ d₁) (hd₂ : HasAlgDim Z₂ d₂) : d₁ < d₂ := by
  rcases hd₁.1 with ⟨C, hC, hsm⟩
  let C' : Fin (d₁ + 2) → Set (Fin n → k) := Fin.snoc C Z₂
  have hc : HasIrredChain Z₂ (d₁ + 1) := by
    refine ⟨C', ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [C', Fin.snoc_last]; exact ⟨hZ₂, Set.Subset.rfl⟩
      · simp only [C', Fin.snoc_castSucc]; exact ⟨(hC j).1, (hC j).2.trans hss.le⟩
    · intro i₁ i₂
      refine Fin.lastCases (fun hlt => absurd hlt (not_lt_of_ge (Fin.le_last i₂))) (fun j₁ => ?_) i₁
      refine Fin.lastCases (fun _ => ?_) (fun j₂ hlt => ?_) i₂
      · simp only [C', Fin.snoc_castSucc, Fin.snoc_last]; exact lt_of_le_of_lt (hC j₁).2 hss
      · simp only [C', Fin.snoc_castSucc]; exact hsm (Fin.castSucc_lt_castSucc_iff.mp hlt)
  have := hd₂.2 (d₁ + 1) hc
  omega

private lemma eq_univ_of_hasAlgDim_self {V : Set (Fin n → k)}
    (hV : IsAlgebraicSet V) (hd : HasAlgDim V n) : V = Set.univ := by
  let _ := hV
  rcases hd.1 with ⟨C, hC, hsm⟩
  have hCn : HasAlgDim (C (Fin.last n)) n := by
    refine ⟨⟨C, fun i => ⟨(hC i).1, ?_⟩, hsm⟩,
      fun m hm => hasAlgDim_univ.2 m (hasIrredChain_mono (Set.subset_univ _) hm)⟩
    rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
    · exact Set.Subset.rfl
    · exact (hsm hlt).le
  by_contra hne
  have hss : C (Fin.last n) ⊂ Set.univ :=
    lt_of_le_of_ne (Set.subset_univ _) fun heq =>
      hne (Set.univ_subset_iff.mp (heq ▸ (hC (Fin.last n)).2))
  exact (Nat.lt_irrefl n)
    (isIrredAlgebraic_strict_subset_dim_lt isIrredAlgebraic_univ hss hCn hasAlgDim_univ)

private lemma hasAlgDim_of_algEquiv_mvPolynomial {Z : Set (Fin n → k)} (hZ : IsAlgebraicSet Z)
    (d : ℕ)
    (e : (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k Z) ≃ₐ[k]
      MvPolynomial (Fin d) k) :
    IsIrredAlgebraic Z ∧ HasAlgDim Z d := by
  have : IsDomain (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k Z) :=
    Function.Injective.isDomain e.toRingHom e.injective
  have hP : (MvPolynomial.vanishingIdeal k Z).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  refine ⟨isIrredAlgebraic_iff_isPrime.mpr ⟨hZ, hP⟩, ?_⟩
  rw [hasAlgDim_iff_ringKrullDim hZ d, ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    ringKrullDim_mvPolynomial_fin]

end NullstellensatzBridge

/-! ### Section 2: Finite-subspace avoidance and exact boundary / hypersurface classification -/

section BoundaryAndHypersurfaces

/-- Over an infinite field `k`, a `k`-vector space cannot be covered by finitely many proper
subspaces; equivalently, given finitely many nonzero linear functionals on `E`, some vector in `E`
is simultaneously outside all of their kernels. -/
private lemma exists_forall_map_ne_zero_of_infinite {k E ι : Type*} [Field k] [Infinite k]
    [AddCommGroup E] [Module k E] (s : Finset ι) (φ : ι → E →ₗ[k] k)
    (hne : ∀ i ∈ s, ∃ v : E, φ i v ≠ 0) :
    ∃ v : E, ∀ i ∈ s, φ i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    rcases ih (fun i hi => hne i (Finset.mem_insert_of_mem hi)) with ⟨u, hu⟩
    rcases hne a (Finset.mem_insert_self a s) with ⟨w, hw⟩
    by_cases hua : φ a u ≠ 0
    · exact ⟨u, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hua
        · exact hu i his⟩
    · have hua0 : φ a u = 0 := not_not.mp hua
      let bad : Finset k := insert 0 (s.image fun i => -(φ i u) * (φ i w)⁻¹)
      rcases Infinite.exists_notMem_finset bad with ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun h => ht (h ▸ Finset.mem_insert_self 0 _)
      refine ⟨u + t • w, fun i hi => ?_⟩
      rw [map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hua0, zero_add]; exact mul_ne_zero ht0 hw
      · intro h0
        by_cases hwi : φ i w = 0
        · rw [hwi, mul_zero, add_zero] at h0; exact hu i his h0
        · apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
          have h1 : t * φ i w = -(φ i u) := eq_neg_of_add_eq_zero_right h0
          calc -(φ i u) * (φ i w)⁻¹ = t * φ i w * (φ i w)⁻¹ := by rw [h1]
            _ = t := by rw [mul_assoc, mul_inv_cancel₀ hwi, mul_one]

/-- Simultaneous separation of a finite set of points from `V₀` by a single polynomial of total
degree at most `B`, derived from pointwise degree-`B` separation. -/
private lemma simultaneous_poly_separation {k : Type*} [Field k] [Infinite k] {n B : ℕ}
    {V₀ : Set (Fin n → k)} (bad : Finset (Fin n → k))
    (hpt : ∀ q ∈ bad, ∃ g : MvPolynomial (Fin n) k,
      g.totalDegree ≤ B ∧ V₀ ⊆ zeroLocus {g} ∧ MvPolynomial.eval q g ≠ 0) :
    ∃ g : MvPolynomial (Fin n) k,
      g.totalDegree ≤ B ∧ V₀ ⊆ zeroLocus {g} ∧ ∀ q ∈ bad, MvPolynomial.eval q g ≠ 0 := by
  let U : Submodule k (MvPolynomial (Fin n) k) :=
    { carrier := {g | g.totalDegree ≤ B ∧ V₀ ⊆ zeroLocus {g}}
      add_mem' := fun ⟨hd₁, hv₁⟩ ⟨hd₂, hv₂⟩ =>
        ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hd₁ hd₂),
          fun x hx _ hp => by
            rw [Set.mem_singleton_iff.mp hp, map_add, hv₁ hx _ rfl, hv₂ hx _ rfl, add_zero]⟩
      zero_mem' := ⟨by simp, fun _ _ _ hp => by rw [Set.mem_singleton_iff.mp hp, map_zero]⟩
      smul_mem' := fun c f ⟨hd, hv⟩ =>
        ⟨by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
            exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hd),
          fun x hx _ hp => by
            rw [Set.mem_singleton_iff.mp hp, Algebra.smul_def, map_mul, hv hx _ rfl, mul_zero]⟩ }
  let φ : (Fin n → k) → U →ₗ[k] k := fun q =>
    { toFun := fun u => MvPolynomial.eval q u.1
      map_add' := fun u₁ u₂ => map_add _ u₁.1 u₂.1
      map_smul' := fun c u => by
        change MvPolynomial.eval q (c • u.1) = c * MvPolynomial.eval q u.1
        rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C] }
  have hne : ∀ q ∈ bad, ∃ u : U, φ q u ≠ 0 := by
    intro q hq
    rcases hpt q hq with ⟨g, hgd, hgv, hgq⟩
    exact ⟨⟨g, hgd, hgv⟩, hgq⟩
  rcases exists_forall_map_ne_zero_of_infinite bad φ hne with ⟨u, hu⟩
  exact ⟨u.1, u.2.1, u.2.2, hu⟩

/-- Corrected helper: a polynomial `g` vanishing on `V₀` and not vanishing identically on any
other `d`-dimensional irreducible component of a `d`-dimensional algebraic set `V` singles out
`V₀`. -/
private lemma singlesOut_of_poly_sep {k : Type*} [Field k] [IsAlgClosed k] {n d : ℕ}
    {V V₀ : Set (Fin n → k)} (hV : IsAlgebraicSet V) (hVd : HasAlgDim V d)
    (hV₀ : IsIrredComponent V₀ V) (g : MvPolynomial (Fin n) k)
    (hg0 : V₀ ⊆ zeroLocus {g})
    (hsep : ∀ Z : Set (Fin n → k), IsIrredComponent Z V → HasAlgDim Z d → Z ≠ V₀ →
      ∃ q ∈ Z, MvPolynomial.eval q g ≠ 0) :
    SinglesOut V V₀ (zeroLocus {g}) d := by
  refine ⟨isIrredComponent_of_subset hV₀ (Set.subset_inter hV₀.2.1 hg0) Set.inter_subset_left, ?_⟩
  intro Z hZ hZd
  rcases exists_irredComponent_superset hV hZ.1 (hZ.2.1.trans Set.inter_subset_left) with
    ⟨W, hWc, hZW⟩
  by_cases hZW_eq : Z = W
  · subst hZW_eq
    by_contra hne
    rcases hsep Z hWc hZd hne with ⟨q, hqZ, hqg⟩
    exact hqg ((hZ.2.1 hqZ).2 g rfl)
  · exfalso
    have hss : Z ⊂ W := lt_of_le_of_ne hZW hZW_eq
    rcases exists_hasAlgDim_of_nonempty hWc.1.2.1 hWc.1.1 with ⟨dW, _, hdW⟩
    have hlt : d < dW := isIrredAlgebraic_strict_subset_dim_lt hWc.1 hss hZd hdW
    have hle : dW ≤ d := hasAlgDim_le_of_subset hWc.2.1 hdW hVd
    omega

/-- Every nonempty affine set cut out by polynomials of total degree at most `1` is irreducible
(as a nonempty affine linear subspace over an infinite field). -/
private lemma isIrredAlgebraic_of_definedInDegree_one {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {V : Set (Fin n → k)} (hV : DefinedInDegree 1 V) (hne : V.Nonempty) :
    IsIrredAlgebraic V := by
  rcases hV with ⟨F, hF, rfl⟩
  have haff : ∀ x y : Fin n → k, x ∈ zeroLocus F → y ∈ zeroLocus F →
      ∀ t : k, (fun i => x i + t * (y i - x i)) ∈ zeroLocus F := by
    intro x y hx hy t f hf
    have hdeg : f.totalDegree ≤ 1 := hF f hf
    have hf_decomp : f = MvPolynomial.C (MvPolynomial.coeff 0 f) +
        ∑ i : Fin n, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) f) *
          MvPolynomial.X i := by
      ext α
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hα0 : α = 0
      · subst hα0
        rw [if_pos rfl, Finset.sum_eq_zero, add_zero]
        intro i _; rw [if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero]
      · rw [if_neg (Ne.symm hα0), zero_add]
        by_cases hsupp : α ∈ f.support
        · have hsum : ∑ j : Fin n, α j ≤ 1 := by
            have := (MvPolynomial.le_totalDegree hsupp).trans hdeg
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          have hex : ∃ i₀ : Fin n, α = Finsupp.single i₀ 1 := by
            have hne' : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
              by_contra hall
              exact hα0 (Finsupp.ext fun i => not_not.mp fun h => hall ⟨i, h⟩)
            rcases hne' with ⟨i₀, hi₀⟩
            have hge : 1 ≤ α i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
            have h1 : α i₀ = 1 := le_antisymm
              ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)).trans hsum)
              hge
            refine ⟨i₀, Finsupp.ext fun j => ?_⟩
            by_cases hj : j = i₀
            · subst hj; simp [h1]
            · rw [Finsupp.single_eq_of_ne hj]
              by_contra hj0
              have hpair : α i₀ + α j ≤ ∑ l : Fin n, α l := by
                rw [← Finset.sum_pair (Ne.symm hj)]
                exact Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
              omega
          rcases hex with ⟨i₀, rfl⟩
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hne'
            rw [if_neg (fun h => hne' (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ i₀)).elim
        · have h0α : MvPolynomial.coeff α f = 0 := MvPolynomial.notMem_support_iff.mp hsupp
          rw [h0α, Finset.sum_eq_zero]
          intro i _
          by_cases heq : Finsupp.single i 1 = α
          · rw [if_pos heq, heq, h0α, zero_mul]
          · rw [if_neg heq, mul_zero]
    have heval : ∀ z : Fin n → k, MvPolynomial.eval z f = MvPolynomial.coeff 0 f +
        ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * z i := by
      intro z
      conv_lhs => rw [hf_decomp]
      simp [map_add, map_sum, map_mul]
    have hx0 := hx f hf; rw [heval] at hx0
    have hy0 := hy f hf; rw [heval] at hy0
    rw [heval]
    have hlin : MvPolynomial.coeff 0 f +
        ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * (x i + t * (y i - x i)) =
        (1 - t) * (MvPolynomial.coeff 0 f +
          ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * x i) +
        t * (MvPolynomial.coeff 0 f +
          ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * y i) := by
      have hs : ∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * (x i + t * (y i - x i)) =
          (1 - t) * (∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * x i) +
          t * (∑ i : Fin n, MvPolynomial.coeff (Finsupp.single i 1) f * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]; ring
    rw [hlin, hx0, hy0, mul_zero, mul_zero, add_zero]
  refine ⟨hne, ⟨F, rfl⟩, ?_⟩
  rintro V₁ V₂ ⟨F₁, rfl⟩ ⟨F₂, rfl⟩ hsub
  by_contra hnot
  rcases Set.not_subset.mp (fun h => hnot (Or.inl h)) with ⟨x, hx, hxn⟩
  rcases Set.not_subset.mp (fun h => hnot (Or.inr h)) with ⟨y, hy, hyn⟩
  have hf₁ : ∃ f₁ ∈ F₁, MvPolynomial.eval x f₁ ≠ 0 := by
    by_contra h; exact hxn fun f hf => not_not.mp fun hne' => h ⟨f, hf, hne'⟩
  have hf₂ : ∃ f₂ ∈ F₂, MvPolynomial.eval y f₂ ≠ 0 := by
    by_contra h; exact hyn fun f hf => not_not.mp fun hne' => h ⟨f, hf, hne'⟩
  rcases hf₁ with ⟨f₁, hf₁, hfx₁⟩
  rcases hf₂ with ⟨f₂, hf₂, hfy₂⟩
  let line : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X
  have hline_eval : ∀ (g : MvPolynomial (Fin n) k) (t : k),
      (line g).eval t = MvPolynomial.eval (fun i => x i + t * (y i - x i)) g := by
    intro g t
    induction g using MvPolynomial.induction_on with
    | C c => simp [line]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      simp only [line, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
  have hprod0 : line f₁ * line f₂ = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, Polynomial.eval_mul, hline_eval, hline_eval]
    rcases hsub (haff x y hx hy t) with h1 | h2
    · rw [h1 f₁ hf₁, zero_mul]
    · rw [h2 f₂ hf₂, mul_zero]
  rcases mul_eq_zero.mp hprod0 with h1 | h2
  · have := congrArg (Polynomial.eval 0) h1
    rw [Polynomial.eval_zero, hline_eval] at this
    simp only [zero_mul, add_zero] at this
    exact hfx₁ this
  · have := congrArg (Polynomial.eval 1) h2
    rw [Polynomial.eval_zero, hline_eval] at this
    simp only [one_mul, add_sub_cancel] at this
    exact hfy₂ this

/-- Every `0`-dimensional irreducible algebraic set over an algebraically closed field is a
singleton. -/
private lemma eq_singleton_of_hasAlgDim_zero {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    {Z : Set (Fin n → k)} (hZ : IsIrredAlgebraic Z) (hd : HasAlgDim Z 0) :
    ∃ a : Fin n → k, Z = {a} := by
  rcases hZ.1 with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  by_contra hne
  have hss : ({a} : Set (Fin n → k)) ⊂ Z :=
    lt_of_le_of_ne (Set.singleton_subset_iff.mpr ha) (Ne.symm hne)
  rcases exists_hasAlgDim_of_nonempty
      (definedInDegree_isAlgebraicSet (isAlgebraicSet_singleton a))
      (Set.singleton_nonempty a) with ⟨da, _, hda⟩
  have hlt := isIrredAlgebraic_strict_subset_dim_lt hZ hss hda hd
  omega

private lemma hasAlgDim_singleton {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (a : Fin n → k) : HasAlgDim ({a} : Set (Fin n → k)) 0 := by
  refine ⟨⟨fun _ => {a}, fun _ => ⟨isIrredAlgebraic_singleton a, Set.Subset.rfl⟩,
      fun i j h => absurd (show i.val < j.val from h) (by have := i.2; have := j.2; omega)⟩, ?_⟩
  intro m ⟨C, hC, hsm⟩
  by_contra hm
  have h01 : C 0 ⊂ C ⟨1, by omega⟩ :=
    hsm (show (0 : Fin (m + 1)).val < (⟨1, by omega⟩ : Fin (m + 1)).val by simp)
  have hc0 : C 0 = {a} :=
    Set.Subset.antisymm (hC 0).2 (by
      rcases (hC 0).1.1 with ⟨x, hx⟩
      rw [Set.mem_singleton_iff.mp ((hC 0).2 hx)] at hx
      exact Set.singleton_subset_iff.mpr hx)
  have hc1 : C ⟨1, by omega⟩ = {a} :=
    Set.Subset.antisymm (hC ⟨1, by omega⟩).2 (hc0 ▸ h01.le)
  exact h01.ne (hc0.trans hc1.symm)

/-- Every `(n - 1)`-dimensional irreducible algebraic set `Z ⊆ k^n` (`n ≥ 1`) has principal
vanishing ideal `Ideal.span {p}` for some irreducible `p : MvPolynomial (Fin n) k`. -/
private lemma principal_of_hasAlgDim_pred {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (hn : 1 ≤ n) {Z : Set (Fin n → k)} (hZ : IsIrredAlgebraic Z) (hd : HasAlgDim Z (n - 1)) :
    ∃ p : MvPolynomial (Fin n) k, Irreducible p ∧
      MvPolynomial.vanishingIdeal k Z = Ideal.span {p} ∧
      Z = zeroLocus {p} := by
  rcases isIrredAlgebraic_iff_isPrime.mp hZ with ⟨hZa, hP⟩
  let P : Ideal (MvPolynomial (Fin n) k) := MvPolynomial.vanishingIdeal k Z
  have : P.IsPrime := hP
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hZuniv : Z = Set.univ := by
      rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa]
      change MvPolynomial.zeroLocus k P = Set.univ
      rw [hbot, MvPolynomial.zeroLocus_bot]; rfl
    rw [hZuniv] at hd
    have := hasAlgDim_unique hd hasAlgDim_univ
    omega
  have hht : P.height = 1 := by
    apply le_antisymm
    · change P.height ≤ (1 : ℕ)
      rw [Ideal.height_le_iff]
      intro Q hQp hQP
      have hle0 : Q.height = 0 := by
        by_contra hQne0
        have hQ_ne_bot : Q ≠ ⊥ := fun hb => hQne0 (Ideal.height_eq_zero_iff_eq_bot.mpr hb)
        have hZQ : IsIrredAlgebraic (MvPolynomial.zeroLocus k Q) :=
          isIrredAlgebraic_zeroLocus_prime (P := Q)
        have hZ_ss_ZQ : Z ⊂ MvPolynomial.zeroLocus k Q := by
          rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa]
          exact prime_zeroLocus_strictAnti.mpr hQP
        have hZQ_ss_univ : MvPolynomial.zeroLocus k Q ⊂ Set.univ := by
          have hbot : (Set.univ : Set (Fin n → k)) =
              MvPolynomial.zeroLocus k (⊥ : Ideal (MvPolynomial (Fin n) k)) := by
            rw [MvPolynomial.zeroLocus_bot]; rfl
          rw [hbot]
          have : (⊥ : Ideal (MvPolynomial (Fin n) k)).IsPrime := Ideal.isPrime_bot
          exact prime_zeroLocus_strictAnti.mpr (bot_lt_iff_ne_bot.mpr hQ_ne_bot)
        rcases exists_hasAlgDim_of_nonempty hZQ.2.1 hZQ.1 with ⟨dQ, _, hdQ⟩
        have h1 : n - 1 < dQ := isIrredAlgebraic_strict_subset_dim_lt hZQ hZ_ss_ZQ hd hdQ
        have h2 : dQ < n := isIrredAlgebraic_strict_subset_dim_lt isIrredAlgebraic_univ
          hZQ_ss_univ hdQ hasAlgDim_univ
        omega
      rw [hle0]; exact zero_lt_one
    · by_contra hlt1
      have h0 : P.height = 0 := by
        cases hh : P.height with
        | top => rw [hh] at hlt1; exact (hlt1 le_top).elim
        | coe m =>
          rw [hh] at hlt1
          have hm0 : m = 0 := by
            have : ¬ (1 ≤ m) := fun h => hlt1 (ENat.natCast_le_natCast.mpr h)
            omega
          simp [hm0]
      exact hP_ne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  have : P.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht
  let p := Submodule.IsPrincipal.generator P
  have hPeq : P = Ideal.span {p} := (Ideal.span_singleton_generator P).symm
  have hp_ne : p ≠ 0 := fun h0 => hP_ne_bot (by rw [hPeq, h0, Ideal.span_singleton_zero])
  have hp_prime : Prime p := (Ideal.span_singleton_prime hp_ne).mp (hPeq ▸ hP)
  refine ⟨p, hp_prime.irreducible, hPeq, ?_⟩
  rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZa]
  change MvPolynomial.zeroLocus k P = zeroLocus {p}
  rw [hPeq, ← zeroLocus_eq_span]

/-- Total degree of a product of nonzero multivariate polynomials over a domain is additive. -/
private lemma totalDegree_mul_of_isDomain {k : Type*} [CommRing k] [IsDomain k] {σ : Type*}
    {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul f g)
  let df := f.totalDegree
  let dg := g.totalDegree
  have hcomp_ne : ∀ (q : MvPolynomial σ k), q ≠ 0 →
      MvPolynomial.homogeneousComponent q.totalDegree q ≠ 0 := by
    intro q hq h0
    rcases Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.mpr hq)
        (fun s : σ →₀ ℕ => s.sum fun _ e => e) with ⟨α, hα, hαeq⟩
    have hc : MvPolynomial.coeff α (MvPolynomial.homogeneousComponent q.totalDegree q) = 0 := by
      rw [h0, MvPolynomial.coeff_zero]
    have hdegα : Finsupp.degree α = q.totalDegree := hαeq.symm
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdegα] at hc
    exact (MvPolynomial.mem_support_iff.mp hα) hc
  have hdecomp : ∀ (q : MvPolynomial σ k),
      q = ∑ i ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent i q := by
    intro q; ext β; rw [MvPolynomial.coeff_sum]
    by_cases hβ : β ∈ q.support
    · have hle : Finsupp.degree β ≤ q.totalDegree := MvPolynomial.le_totalDegree hβ
      rw [Finset.sum_eq_single (Finsupp.degree β)]
      · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
      · intro i _ hne; rw [MvPolynomial.coeff_homogeneousComponent, if_neg (Ne.symm hne)]
      · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
    · have h0 : MvPolynomial.coeff β q = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0, Finset.sum_eq_zero]
      intro i _
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs
      · exact h0
      · rfl
  have hprod_ne : MvPolynomial.homogeneousComponent df f *
      MvPolynomial.homogeneousComponent dg g ≠ 0 :=
    mul_ne_zero (hcomp_ne f hf) (hcomp_ne g hg)
  have hprod_hom : (MvPolynomial.homogeneousComponent df f *
      MvPolynomial.homogeneousComponent dg g).IsHomogeneous (df + dg) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous df f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous dg g)
  have hcomp_eq : MvPolynomial.homogeneousComponent (df + dg) (f * g) =
      MvPolynomial.homogeneousComponent df f * MvPolynomial.homogeneousComponent dg g := by
    have hmul_sum : MvPolynomial.homogeneousComponent (df + dg) (f * g) =
        ∑ i ∈ Finset.range (df + 1), ∑ j ∈ Finset.range (dg + 1),
          MvPolynomial.homogeneousComponent (df + dg)
            (MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g) := by
      have hfg_sum : f * g =
          ∑ i ∈ Finset.range (df + 1), ∑ j ∈ Finset.range (dg + 1),
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g := by
        conv_lhs => rw [hdecomp f, hdecomp g]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hfg_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
    rw [hmul_sum, Finset.sum_eq_single df]
    · rw [Finset.sum_eq_single dg]
      · exact MvPolynomial.homogeneousComponent_eq_self hprod_hom
      · intro j hj hne; rw [Finset.mem_range] at hj
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous df f).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j g)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom, if_neg (by omega)]
      · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
    · intro i hi hne; rw [Finset.mem_range] at hi
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j g)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom, if_neg (by omega)]
    · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
  by_contra hlt
  have h0 : MvPolynomial.homogeneousComponent (df + dg) (f * g) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (df + dg) (f * g) (Nat.lt_of_not_ge hlt)
  exact hprod_ne (hcomp_eq.symm.trans h0)

private lemma totalDegree_pos_of_irreducible {k : Type*} [Field k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} (hp : Irreducible p) : 1 ≤ p.totalDegree := by
  by_contra h0
  have heq : p.totalDegree = 0 := by omega
  have hc : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    ext α; rw [MvPolynomial.coeff_C]
    by_cases hα : α = 0
    · simp [hα]
    · rw [if_neg (Ne.symm hα)]
      by_contra hne
      rcases Finsupp.ne_iff.mp hα with ⟨i, hi⟩
      exact hi ((MvPolynomial.totalDegree_eq_zero_iff (p := p)).mp heq α
        (MvPolynomial.mem_support_iff.mpr hne) i)
  have hc0 : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp.ne_zero (by rw [hc, h, map_zero])
  exact hp.not_isUnit (hc ▸ (IsUnit.mk0 _ hc0).map MvPolynomial.C)

/-- Graph hypersurface `X_{i1} - X_{i0}^m` (`i0 ≠ i1`, `m ≥ 0`) has irreducible `(n - 1)`-
dimensional zero locus with principal vanishing ideal `Ideal.span {X_{i1} - X_{i0}^m}`. -/
private lemma graph_hypersurface_irred_dim {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (i0 i1 : Fin n) (hne : i0 ≠ i1) (m : ℕ) :
    let p : MvPolynomial (Fin n) k := MvPolynomial.X i1 - MvPolynomial.X i0 ^ m
    let Z : Set (Fin n → k) := zeroLocus {p}
    IsIrredAlgebraic Z ∧ HasAlgDim Z (n - 1) ∧
      MvPolynomial.vanishingIdeal k Z = Ideal.span {p} ∧
      (1 ≤ m → p.totalDegree = m) := by
  intro p Z
  have hn2 : 2 ≤ n := by
    by_contra hlt; exact hne (Fin.ext (by omega))
  have hval_ne : i0.val ≠ i1.val := fun h => hne (Fin.ext h)
  let emb : Fin (n - 1) → Fin n := fun j =>
    if j.val < i1.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  let proj : ∀ i : Fin n, i ≠ i1 → Fin (n - 1) := fun i hi =>
    if hlt : i.val < i1.val then ⟨i.val, by have := i1.2; omega⟩
    else ⟨i.val - 1, by have := i.2; have : i.val ≠ i1.val := fun h => hi (Fin.ext h); omega⟩
  have hproj_emb : ∀ (j : Fin (n - 1)) (hj : emb j ≠ i1), proj (emb j) hj = j := by
    intro j hj
    ext; dsimp only [emb, proj]
    by_cases hlt : j.val < i1.val
    · simp [hlt]
    · have hlt' : ¬ (j.val + 1 < i1.val) := by omega
      simp [hlt, hlt']
  have hemb_ne : ∀ j : Fin (n - 1), emb j ≠ i1 := by
    intro j h; have hv := congrArg Fin.val h; dsimp only [emb] at hv
    by_cases hlt : j.val < i1.val
    · rw [if_pos hlt] at hv; change j.val = i1.val at hv; omega
    · rw [if_neg hlt] at hv; change j.val + 1 = i1.val at hv; omega
  have hemb_proj : ∀ (i : Fin n) (hi : i ≠ i1), emb (proj i hi) = i := by
    intro i hi
    have hv : i.val ≠ i1.val := fun h => hi (Fin.ext h)
    ext; dsimp only [emb, proj]
    by_cases hlt : i.val < i1.val
    · simp [hlt]
    · have hlt' : ¬ (i.val - 1 < i1.val) := by omega
      simp [hlt, hlt']; omega
  let j0 : Fin (n - 1) := proj i0 hne
  have hj0 : emb j0 = i0 := hemb_proj i0 hne
  let toQuot : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n - 1)) k :=
    MvPolynomial.aeval fun i =>
      if hi : i = i1 then MvPolynomial.X j0 ^ m else MvPolynomial.X (proj i hi)
  let fromSmall : MvPolynomial (Fin (n - 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun j => MvPolynomial.X (emb j)
  have htoQuot_emb : ∀ j : Fin (n - 1), toQuot (MvPolynomial.X (emb j)) = MvPolynomial.X j := by
    intro j
    simp only [toQuot, MvPolynomial.aeval_X, dif_neg (hemb_ne j), hproj_emb]
  have hcomp_id : toQuot.comp fromSmall = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun j => by simp [fromSmall, htoQuot_emb]
  have htoQuot_p : toQuot p = 0 := by
    have hi0q : toQuot (MvPolynomial.X i0) = MvPolynomial.X j0 := by
      rw [← hj0]; exact htoQuot_emb j0
    have hi1q : toQuot (MvPolynomial.X i1) = MvPolynomial.X j0 ^ m := by simp [toQuot]
    simp only [p, map_sub, map_pow, hi0q, hi1q, sub_self]
  have hmod : ∀ g : MvPolynomial (Fin n) k,
      g - fromSmall (toQuot g) ∈ Ideal.span ({p} : Set (MvPolynomial (Fin n) k)) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C _ => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [show g₁ + g₂ - fromSmall (toQuot (g₁ + g₂)) =
        (g₁ - fromSmall (toQuot g₁)) + (g₂ - fromSmall (toQuot g₂)) by
          simp only [map_add]; ring]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X g₁ i h₁ =>
      have hXi : MvPolynomial.X i - fromSmall (toQuot (MvPolynomial.X i)) ∈
          Ideal.span ({p} : Set (MvPolynomial (Fin n) k)) := by
        by_cases hi : i = i1
        · subst hi
          have : fromSmall (toQuot (MvPolynomial.X i)) = MvPolynomial.X i0 ^ m := by
            simp [toQuot, fromSmall, map_pow, hj0]
          rw [this]; exact Ideal.subset_span rfl
        · simp [toQuot, hi, fromSmall, hemb_proj]
      rw [show g₁ * MvPolynomial.X i - fromSmall (toQuot (g₁ * MvPolynomial.X i)) =
        (g₁ - fromSmall (toQuot g₁)) * MvPolynomial.X i +
        fromSmall (toQuot g₁) * (MvPolynomial.X i - fromSmall (toQuot (MvPolynomial.X i))) by
          simp only [map_mul]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h₁) (Ideal.mul_mem_left _ _ hXi)
  let qLift : (MvPolynomial (Fin n) k ⧸ Ideal.span {p}) →ₐ[k] MvPolynomial (Fin (n - 1)) k :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) toQuot fun a ha =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (show p ∈ RingHom.ker toQuot.toRingHom from htoQuot_p)) ha
  let qInv : MvPolynomial (Fin (n - 1)) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span {p}) :=
    (Ideal.Quotient.mkₐ k (Ideal.span {p})).comp fromSmall
  let equiv : (MvPolynomial (Fin n) k ⧸ Ideal.span {p}) ≃ₐ[k] MvPolynomial (Fin (n - 1)) k :=
    AlgEquiv.ofAlgHom qLift qInv
      (AlgHom.ext fun y => AlgHom.congr_fun hcomp_id y)
      (AlgHom.ext fun x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
        exact (Ideal.Quotient.eq.mpr (hmod f)).symm)
  have : IsDomain (MvPolynomial (Fin n) k ⧸ Ideal.span {p}) :=
    Function.Injective.isDomain equiv.toRingHom equiv.injective
  have : (Ideal.span ({p} : Set (MvPolynomial (Fin n) k))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hvi : MvPolynomial.vanishingIdeal k Z = Ideal.span {p} := by
    change MvPolynomial.vanishingIdeal k (zeroLocus {p}) = Ideal.span {p}
    rw [zeroLocus_eq_span]; exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  let qEq : (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k Z) ≃ₐ[k]
      (MvPolynomial (Fin n) k ⧸ Ideal.span {p}) :=
    Ideal.quotientEquivAlgOfEq k hvi
  rcases hasAlgDim_of_algEquiv_mvPolynomial ⟨{p}, rfl⟩ (n - 1) (qEq.trans equiv) with ⟨hZi, hZd⟩
  refine ⟨hZi, hZd, hvi, fun hm => ?_⟩
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hm
    · rw [MvPolynomial.totalDegree_X_pow]
  · have hcoeff : MvPolynomial.coeff (Finsupp.single i0 m) p = -1 := by
      have hne_s : Finsupp.single i1 1 ≠ Finsupp.single i0 m := fun h => by
        have := Finsupp.ext_iff.mp h i1
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
        exact one_ne_zero this
      rw [show p = MvPolynomial.monomial (Finsupp.single i1 1) 1 -
        MvPolynomial.monomial (Finsupp.single i0 m) 1 by
          change MvPolynomial.X i1 - MvPolynomial.X i0 ^ m = _
          rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial],
        MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, if_neg hne_s,
        MvPolynomial.coeff_monomial, if_pos rfl, zero_sub]
    have hmem : Finsupp.single i0 m ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr one_ne_zero)
    have := MvPolynomial.le_totalDegree hmem
    simpa using this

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) D = 1: V is irreducible, so V = V₀.
    intro n d V V₀ hV hVd hV₀
    have hVi : IsIrredAlgebraic V :=
      isIrredAlgebraic_of_definedInDegree_one hV (hasAlgDim_nonempty hVd)
    have hVV₀ : V = V₀ := hV₀.2.2 V hVi hV₀.2.1 Set.Subset.rfl
    refine ⟨hVV₀, definedInDegree_zero_univ, ?_⟩
    rw [SinglesOut, Set.inter_univ]
    exact ⟨hV₀, fun Z hZ _ => (hZ.2.2 V hVi hZ.2.1 Set.Subset.rfl).symm.trans hVV₀⟩
  · -- (2) d = n: V = univ = V₀.
    intro n D V V₀ hV hVn hV₀
    have hVu : V = Set.univ := eq_univ_of_hasAlgDim_self (definedInDegree_isAlgebraicSet hV) hVn
    have hV₀u : V₀ = Set.univ :=
      (hV₀.2.2 Set.univ isIrredAlgebraic_univ (Set.subset_univ _) (hVu ▸ Set.Subset.rfl)).symm
    refine ⟨hVu, hV₀u, definedInDegree_zero_univ, ?_⟩
    rw [SinglesOut, Set.inter_univ]
    exact ⟨hV₀, fun Z hZ _ =>
      (hZ.2.2 Set.univ isIrredAlgebraic_univ (Set.subset_univ _)
        (hVu ▸ Set.Subset.rfl)).symm.trans hV₀u.symm⟩
  · -- (3) d = 0, n ≥ 1, D ≥ 2: exact threshold 1.
    intro n D hn hD
    refine ⟨?_, ?_⟩
    · intro V V₀ hV hVd hV₀ hV₀d
      rcases eq_singleton_of_hasAlgDim_zero hV₀.1 hV₀d with ⟨a, rfl⟩
      have hdeg1 : DefinedInDegree 1 ({a} : Set (Fin n → k)) := isAlgebraicSet_singleton a
      have hso_self : SinglesOut V {a} {a} 0 := by
        have hint : V ∩ {a} = {a} := Set.inter_eq_right.mpr hV₀.2.1
        rw [SinglesOut, hint]
        refine ⟨⟨hV₀.1, Set.Subset.rfl, fun Z' _ h1 h2 => Set.Subset.antisymm h2 h1⟩,
          fun Z hZ _ => Set.Subset.antisymm hZ.2.1 ?_⟩
        rcases hZ.1.1 with ⟨y, hy⟩
        rw [Set.mem_singleton_iff.mp (hZ.2.1 hy)] at hy
        exact Set.singleton_subset_iff.mpr hy
      -- Single linear polynomial separating `a` from all other 0-dim components `{b}` of `V`.
      have hVa : IsAlgebraicSet V := definedInDegree_isAlgebraicSet hV
      rcases exists_finset_irredComponents hVa with ⟨comps, hcomps, _⟩
      classical
      let others : Finset (Set (Fin n → k)) := comps.erase {a}
      have hpt_other : ∀ Z ∈ others, ∃ b ∈ Z, b ≠ a := by
        intro Z hZ
        have hZc : IsIrredComponent Z V := (hcomps Z).mp (Finset.mem_of_mem_erase hZ)
        have hne : Z ≠ {a} := Finset.ne_of_mem_erase hZ
        by_contra hall
        apply hne
        apply Set.Subset.antisymm
        · intro b hb; rw [Set.mem_singleton_iff]
          by_contra hba; exact hall ⟨b, hb, hba⟩
        · rcases hZc.1.1 with ⟨b, hb⟩
          have hba : b = a := not_not.mp fun h => hall ⟨b, hb, h⟩
          subst hba; exact Set.singleton_subset_iff.mpr hb
      have hbad_ex : ∃ bad : Finset (Fin n → k),
          (∀ q ∈ bad, q ≠ a) ∧ ∀ Z ∈ others, ∃ q ∈ Z, q ∈ bad := by
        have hstep : ∀ s : Finset (Set (Fin n → k)), s ⊆ others →
            ∃ bad : Finset (Fin n → k), (∀ q ∈ bad, q ≠ a) ∧ ∀ Z ∈ s, ∃ q ∈ Z, q ∈ bad := by
          intro s
          refine Finset.induction_on s (fun _ => ⟨∅, by simp, by simp⟩) ?_
          intro Z₀ s _ ih hsub
          rcases ih (fun Z hZ => hsub (Finset.mem_insert_of_mem hZ)) with ⟨bad₀, hne₀, hall₀⟩
          rcases hpt_other Z₀ (hsub (Finset.mem_insert_self Z₀ s)) with ⟨b, hbZ, hba⟩
          refine ⟨insert b bad₀, ?_, ?_⟩
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hba
            · exact hne₀ q hq'
          · intro Z hZ
            rcases Finset.mem_insert.mp hZ with rfl | hZ'
            · exact ⟨b, hbZ, Finset.mem_insert_self b bad₀⟩
            · rcases hall₀ Z hZ' with ⟨q, hqZ, hqb⟩
              exact ⟨q, hqZ, Finset.mem_insert_of_mem hqb⟩
        exact hstep others Finset.Subset.rfl
      rcases hbad_ex with ⟨bad, hbad_ne, hbad_hit⟩
      have hlin_pt : ∀ q ∈ bad, ∃ g : MvPolynomial (Fin n) k,
          g.totalDegree ≤ 1 ∧ ({a} : Set (Fin n → k)) ⊆ zeroLocus {g} ∧
          MvPolynomial.eval q g ≠ 0 := by
        intro q hq
        have hqa : q ≠ a := hbad_ne q hq
        have hcoord : ∃ i : Fin n, q i ≠ a i := by
          by_contra hall; exact hqa (funext fun i => not_not.mp fun h => hall ⟨i, h⟩)
        rcases hcoord with ⟨i, hi⟩
        refine ⟨MvPolynomial.X i - MvPolynomial.C (a i), ?_, ?_, ?_⟩
        · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · simp [MvPolynomial.totalDegree_X]
          · simp [MvPolynomial.totalDegree_C]
        · intro y hy _ hp; rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hy]; simp
        · simp [sub_ne_zero, hi]
      rcases simultaneous_poly_separation bad hlin_pt with ⟨g, hgd, hga, hgbad⟩
      refine ⟨⟨a, rfl⟩, hdeg1, hso_self, g, hgd,
        singlesOut_of_poly_sep hVa hVd hV₀ g hga ?_⟩
      intro Z hZc _ hZne
      rcases hbad_hit Z (Finset.mem_erase.mpr ⟨hZne, (hcomps Z).mpr hZc⟩) with ⟨q, hqZ, hqb⟩
      exact ⟨q, hqZ, hgbad q hqb⟩
    · -- Lower bound 1: two points p₀ = 0 and p₁ = (1, 0, ..., 0).
      let i0 : Fin n := ⟨0, hn⟩
      let p0 : Fin n → k := fun _ => 0
      let p1 : Fin n → k := fun i => if i = i0 then 1 else 0
      have hp01 : p0 ≠ p1 := fun h => by
        have h0 := congrFun h i0
        simp only [p0, p1, ↓reduceIte] at h0
        exact zero_ne_one h0
      let F : Set (MvPolynomial (Fin n) k) :=
        insert (MvPolynomial.X i0 * (MvPolynomial.X i0 - 1))
          {f | ∃ i : Fin n, i ≠ i0 ∧ f = MvPolynomial.X i}
      have hVF : zeroLocus F = ({p0} : Set (Fin n → k)) ∪ {p1} := by
        ext x
        simp only [F, zeroLocus, Set.mem_insert_iff, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · intro h
          have h0 := h _ (Or.inl rfl)
          simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X, mul_eq_zero,
            sub_eq_zero] at h0
          have hrest : ∀ i : Fin n, i ≠ i0 → x i = 0 := fun i hi => by
            have hxi := h (MvPolynomial.X i) (Or.inr ⟨i, hi, rfl⟩)
            rwa [MvPolynomial.eval_X] at hxi
          rcases h0 with hx0 | hx1
          · left; funext i
            by_cases hi : i = i0
            · subst hi; exact hx0
            · exact hrest i hi
          · right; funext i
            by_cases hi : i = i0
            · subst hi; simp [p1, hx1]
            · simp [p1, hi, hrest i hi]
        · rintro (rfl | rfl) f (rfl | ⟨i, hi, rfl⟩)
          · simp [p0]
          · simp [p0]
          · simp [p1]
          · simp [p1, hi]
      have hdegD : DefinedInDegree D (zeroLocus F) := by
        refine ⟨F, ?_, rfl⟩
        rintro f (rfl | ⟨i, _, rfl⟩)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 : (MvPolynomial.X i0 : MvPolynomial (Fin n) k).totalDegree = 1 :=
            MvPolynomial.totalDegree_X i0
          have h2 : (MvPolynomial.X i0 - 1 : MvPolynomial (Fin n) k).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
          omega
        · rw [MvPolynomial.totalDegree_X]; omega
      have hV0d : HasAlgDim ({p0} : Set (Fin n → k)) 0 := hasAlgDim_singleton p0
      have hV1d : HasAlgDim ({p1} : Set (Fin n → k)) 0 := hasAlgDim_singleton p1
      have hVd : HasAlgDim (zeroLocus F) 0 := by
        rw [hVF]
        simpa using hasAlgDim_union_max (isIrredAlgebraic_singleton p0)
          (isIrredAlgebraic_singleton p1) hV0d hV1d
      have hcomps2 := isIrredComponent_of_two (isIrredAlgebraic_singleton p0)
        (isIrredAlgebraic_singleton p1)
        (fun h => hp01 (Set.mem_singleton_iff.mp (h rfl)))
        (fun h => hp01 (Set.mem_singleton_iff.mp (h rfl)).symm)
      refine ⟨zeroLocus F, {p0}, hdegD, hVd, hVF ▸ hcomps2.1, hV0d, ?_⟩
      rintro W ⟨FW, hFW, rfl⟩ hso
      have hp0W : p0 ∈ zeroLocus FW := (hso.1.2.1 rfl).2
      have hW_univ : zeroLocus FW = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true]
        intro f hf
        have hd0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (hFW f hf)
        have hfc : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
          ext α; rw [MvPolynomial.coeff_C]
          by_cases hα : α = 0
          · simp [hα]
          · rw [if_neg (Ne.symm hα)]
            by_contra hne
            rcases Finsupp.ne_iff.mp hα with ⟨i, hi⟩
            exact hi ((MvPolynomial.totalDegree_eq_zero_iff (p := f)).mp hd0 α
              (MvPolynomial.mem_support_iff.mpr hne) i)
        have h0 := hp0W f hf
        rw [hfc, MvPolynomial.eval_C] at h0 ⊢
        exact h0
      rw [SinglesOut, hW_univ, Set.inter_univ, hVF] at hso
      have heq : ({p1} : Set (Fin n → k)) = {p0} := hso.2 {p1} hcomps2.2 hV1d
      exact hp01 (Set.mem_singleton_iff.mp (heq ▸ rfl)).symm
  · -- (4) d = n - 1, n ≥ 2, D ≥ 1: exact threshold D - 1.
    intro n D hn hD
    refine ⟨?_, ?_⟩
    · intro V V₀ hV hVd hV₀ hV₀d
      by_cases hother : ∃ V₁ : Set (Fin n → k),
          IsIrredComponent V₁ V ∧ HasAlgDim V₁ (n - 1) ∧ V₁ ≠ V₀
      · rcases hother with ⟨V₁, hV₁, hV₁d, hV₁ne⟩
        rcases principal_of_hasAlgDim_pred (by omega) hV₀.1 hV₀d with ⟨p, hp_irr, hp_id, hp_zl⟩
        rcases principal_of_hasAlgDim_pred (by omega) hV₁.1 hV₁d with ⟨q, hq_irr, hq_id, hq_zl⟩
        rcases hV with ⟨F, hFD, hVF⟩
        -- Since dim V = n - 1 < n, V ≠ univ, so F contains some nonzero polynomial h.
        have hex_h : ∃ h ∈ F, h ≠ 0 := by
          by_contra hall
          have hVu : V = Set.univ := by
            rw [hVF]; ext x; simp only [zeroLocus, Set.mem_univ, iff_true]
            intro f hf
            have hf0 : f = 0 := not_not.mp fun hne => hall ⟨f, hf, hne⟩
            rw [hf0, map_zero]
          rw [hVu] at hVd
          have := hasAlgDim_unique hVd hasAlgDim_univ
          omega
        rcases hex_h with ⟨h, hhF, hh_ne⟩
        have hhp : p ∣ h := by
          rw [← Ideal.mem_span_singleton, ← hp_id, mem_vanishingIdeal_iff']
          intro x hx; have hxV := hV₀.2.1 hx; rw [hVF] at hxV; exact hxV h hhF
        have hhq : q ∣ h := by
          rw [← Ideal.mem_span_singleton, ← hq_id, mem_vanishingIdeal_iff']
          intro x hx; have hxV := hV₁.2.1 hx; rw [hVF] at hxV; exact hxV h hhF
        have hnot_assoc : ¬ Associated p q := by
          rintro ⟨u, rfl⟩
          apply hV₁ne
          have hu_ne : ∀ x : Fin n → k, MvPolynomial.eval x (↑u : MvPolynomial (Fin n) k) ≠ 0 :=
            fun x => (u.isUnit.map (MvPolynomial.eval x)).ne_zero
          rw [hp_zl, hq_zl]
          ext x
          exact ⟨fun h _ hf => by
              rw [Set.mem_singleton_iff.mp hf]
              have hm := h (p * ↑u) rfl
              rw [map_mul] at hm
              exact (mul_eq_zero.mp hm).resolve_right (hu_ne x),
            fun h _ hf => by
              rw [Set.mem_singleton_iff.mp hf, map_mul, h p rfl, zero_mul]⟩
        rcases hhp with ⟨r, rfl⟩
        have hqr' : q ∣ r := by
          have hq_pr : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
          rcases hq_pr.dvd_or_dvd hhq with ⟨w, hw⟩ | hqr''
          · exfalso
            have hwu : IsUnit w := (hp_irr.isUnit_or_isUnit hw).resolve_left hq_irr.not_isUnit
            rcases hwu with ⟨u', rfl⟩
            exact hnot_assoc (Associated.symm ⟨u', hw.symm⟩)
          · exact hqr''
        rcases hqr' with ⟨s, rfl⟩
        have hr_ne : q * s ≠ 0 := right_ne_zero_of_mul hh_ne
        have hs_ne : s ≠ 0 := right_ne_zero_of_mul hr_ne
        have hdeg_sum : p.totalDegree + q.totalDegree ≤ D := by
          have h1 := totalDegree_mul_of_isDomain hp_irr.ne_zero hr_ne
          have h2 := totalDegree_mul_of_isDomain hq_irr.ne_zero hs_ne
          have h3 := hFD (p * (q * s)) hhF
          omega
        have hq_pos : 1 ≤ q.totalDegree := totalDegree_pos_of_irreducible hq_irr
        refine ⟨p, by omega, ?_⟩
        have hint : V ∩ zeroLocus {p} = V₀ := by
          rw [← hp_zl]; exact Set.inter_eq_right.mpr hV₀.2.1
        rw [SinglesOut, hint]
        exact ⟨⟨hV₀.1, Set.Subset.rfl, fun Z' hZ' h1 h2 => Set.Subset.antisymm h2 h1⟩,
          fun Z hZ _ => hZ.2.2 V₀ hV₀.1 hZ.2.1 Set.Subset.rfl |> Eq.symm⟩
      · -- No other (n - 1)-dimensional component: take g = 0.
        refine ⟨0, by simp, ?_⟩
        rw [SinglesOut, zeroLocus_singleton_zero, Set.inter_univ]
        refine ⟨hV₀, fun Z hZ hZd => ?_⟩
        by_contra hne; exact hother ⟨Z, hZ, hZd, hne⟩
    · -- Matching lower bound D - 1 for n ≥ 2, D ≥ 2: V = zeroLocus {X 1 * (X 1 - X 0 ^ (D - 1))}.
      intro hD2
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      let p : MvPolynomial (Fin n) k := MvPolynomial.X i1 - MvPolynomial.X i0 ^ (D - 1)
      let q : MvPolynomial (Fin n) k := MvPolynomial.X i1
      rcases graph_hypersurface_irred_dim (k := k) i0 i1 h01 (D - 1) with
        ⟨hV₀i, hV₀d, hV₀_id, hp_deg⟩
      have hp_deg' : p.totalDegree = D - 1 := hp_deg (by omega)
      let q1 : MvPolynomial (Fin n) k := MvPolynomial.X i1 - MvPolynomial.X i0 ^ 0
      rcases graph_hypersurface_irred_dim (k := k) i0 i1 h01 0 with ⟨hV₁i, hV₁d, _, _⟩
      have hq1_deg : q1.totalDegree ≤ 1 := by
        simp only [q1, pow_zero]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      let V₀ : Set (Fin n → k) := zeroLocus {p}
      let V₁ : Set (Fin n → k) := zeroLocus {q1}
      let V : Set (Fin n → k) := zeroLocus {p * q1}
      have hV_union : V = V₀ ∪ V₁ := by
        ext x; simp [V, V₀, V₁, zeroLocus, map_mul, mul_eq_zero]
      have hV_deg : DefinedInDegree D V := by
        refine definedInDegree_singleton (p * q1) ?_
        refine (MvPolynomial.totalDegree_mul p q1).trans ?_
        rw [hp_deg']; omega
      have hn01 : ¬ V₀ ⊆ V₁ := by
        intro h
        let x0 : Fin n → k := fun _ => 0
        have hx0 : x0 ∈ V₀ := by
          intro f hf; rw [Set.mem_singleton_iff.mp hf]
          simp [p, x0, zero_pow (show D - 1 ≠ 0 by omega)]
        have hx1 := h hx0 q1 rfl
        simp [q1, x0] at hx1
      have hn10 : ¬ V₁ ⊆ V₀ := by
        intro h
        let x1 : Fin n → k := fun i => if i = i1 then 1 else 0
        have hx1 : x1 ∈ V₁ := by
          intro f hf; rw [Set.mem_singleton_iff.mp hf]; simp [q1, x1]
        have hx0 := h hx1 p rfl
        simp [p, x1, h01, zero_pow (show D - 1 ≠ 0 by omega)] at hx0
      have hcomps2 := isIrredComponent_of_two hV₀i hV₁i hn01 hn10
      have hVd : HasAlgDim V (n - 1) := by
        have hmax := hasAlgDim_union_max hV₀i hV₁i hV₀d hV₁d
        rw [max_self] at hmax
        rwa [hV_union]
      refine ⟨V, V₀, hV_deg, hVd, hV_union ▸ hcomps2.1, hV₀d, ?_⟩
      rintro B W ⟨FW, hFW, rfl⟩ hso
      have hnot_V1 : ¬ V₁ ⊆ zeroLocus FW := by
        intro hsub
        have hV1c : IsIrredComponent V₁ (V ∩ zeroLocus FW) :=
          isIrredComponent_of_subset (hV_union ▸ hcomps2.2)
            (Set.subset_inter (hV_union ▸ Set.subset_union_right) hsub) Set.inter_subset_left
        have heq := hso.2 V₁ hV1c hV₁d
        exact hn10 (heq ▸ Set.Subset.rfl)
      rcases Set.not_subset.mp hnot_V1 with ⟨y, hy, hyn⟩
      have hex_f : ∃ f ∈ FW, MvPolynomial.eval y f ≠ 0 := by
        by_contra hall; exact hyn fun f hf => not_not.mp fun hne => hall ⟨f, hf, hne⟩
      rcases hex_f with ⟨f, hfFW, hfy⟩
      have hf_ne : f ≠ 0 := fun h0 => hfy (by rw [h0, map_zero])
      have hpf : p ∣ f := by
        rw [← Ideal.mem_span_singleton, ← hV₀_id, mem_vanishingIdeal_iff']
        intro x hx; exact (hso.1.2.1 hx).2 f hfFW
      rcases hpf with ⟨r, rfl⟩
      have hp_ne : p ≠ 0 := left_ne_zero_of_mul hf_ne
      have hr_ne : r ≠ 0 := right_ne_zero_of_mul hf_ne
      have hdeg := totalDegree_mul_of_isDomain hp_ne hr_ne
      have hfB := hFW (p * r) hfFW
      rw [hp_deg'] at hdeg
      omega

end BoundaryAndHypersurfaces

/-! ### Section 3: Characteristic-free graded Hilbert-Bezout inequality -/

section GradedHilbertBezout

private noncomputable instance mvPolyGradedAlgebra {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

private lemma ufd_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} ⟨p, hpm, hpx⟩ => by
    rcases IsFractionRing.div_surjective (A := R) x with ⟨a, b, hb, rfl⟩
    have hdvd : ∀ (b : R), b ≠ 0 → ∀ a : R,
        Polynomial.eval₂ (algebraMap R (FractionRing R))
          (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) p = 0 →
        b ∣ a := fun b =>
      (wellFounded_dvdNotUnit (α := R)).induction
        (C := fun b => b ≠ 0 → ∀ a : R,
          Polynomial.eval₂ (algebraMap R (FractionRing R))
            (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) p = 0 →
          b ∣ a) b fun b ihb hb a hev => by
        by_cases hbu : IsUnit b
        · exact hbu.dvd
        · rcases WfDvdMonoid.exists_irreducible_factor hbu hb with ⟨π, hπi, b', rfl⟩
          have hπ_ne : π ≠ 0 := hπi.ne_zero
          have hb'_ne : b' ≠ 0 := right_ne_zero_of_mul hb
          set m := p.natDegree
          have hbm_ne : algebraMap R (FractionRing R) (π * b') ≠ 0 := fun h0 =>
            hb (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
          have hclear : algebraMap R (FractionRing R)
              (∑ j ∈ Finset.range (m + 1), p.coeff j * a ^ j * (π * b') ^ (m - j)) = 0 := by
            have hmul : Polynomial.eval₂ (algebraMap R (FractionRing R))
                (algebraMap R (FractionRing R) a /
                  algebraMap R (FractionRing R) (π * b')) p *
                (algebraMap R (FractionRing R) (π * b')) ^ m = 0 := by
              rw [hev, zero_mul]
            rw [← hmul, Polynomial.eval₂_eq_sum_range, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have hpow : (algebraMap R (FractionRing R) (π * b')) ^ m =
                (algebraMap R (FractionRing R) (π * b')) ^ j *
                (algebraMap R (FractionRing R) (π * b')) ^ (m - j) := by
              rw [← pow_add, show j + (m - j) = m by omega]
            have hbj : (algebraMap R (FractionRing R) (π * b')) ^ j ≠ 0 :=
              pow_ne_zero j hbm_ne
            rw [div_pow, hpow, map_mul, map_mul, map_pow, map_pow]
            exact (calc algebraMap R (FractionRing R) (p.coeff j) *
                  (algebraMap R (FractionRing R) a ^ j /
                    algebraMap R (FractionRing R) (π * b') ^ j) *
                  (algebraMap R (FractionRing R) (π * b') ^ j *
                    algebraMap R (FractionRing R) (π * b') ^ (m - j))
                = algebraMap R (FractionRing R) (p.coeff j) *
                  (algebraMap R (FractionRing R) a ^ j /
                    algebraMap R (FractionRing R) (π * b') ^ j *
                    algebraMap R (FractionRing R) (π * b') ^ j) *
                  algebraMap R (FractionRing R) (π * b') ^ (m - j) := by ring
              _ = algebraMap R (FractionRing R) (p.coeff j) *
                  algebraMap R (FractionRing R) a ^ j *
                  algebraMap R (FractionRing R) (π * b') ^ (m - j) := by
                  rw [div_mul_cancel₀ _ hbj]).symm
          have hsum0 : ∑ j ∈ Finset.range (m + 1),
              p.coeff j * a ^ j * (π * b') ^ (m - j) = 0 :=
            IsFractionRing.injective R (FractionRing R) (hclear.trans (map_zero _).symm)
          rw [Finset.sum_range_succ, show p.coeff m = 1 from hpm.leadingCoeff, one_mul,
            Nat.sub_self, pow_zero, mul_one] at hsum0
          have hπ_am : π ∣ a ^ m := by
            have hπ_low : π ∣ ∑ j ∈ Finset.range m,
                p.coeff j * a ^ j * (π * b') ^ (m - j) :=
              Finset.dvd_sum fun j hj => by
                rw [Finset.mem_range] at hj
                refine dvd_mul_of_dvd_right ?_ _
                rw [show m - j = (m - j - 1) + 1 by omega, pow_succ']
                exact dvd_mul_of_dvd_left (dvd_mul_right π b') _
            rcases hπ_low with ⟨w, hw⟩
            rw [hw] at hsum0
            exact ⟨-w, by linear_combination hsum0⟩
          rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi).dvd_of_dvd_pow
            hπ_am with ⟨a', rfl⟩
          have hπK : algebraMap R (FractionRing R) π ≠ 0 := fun h0 =>
            hπ_ne (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
          rw [map_mul, map_mul, mul_div_mul_left _ _ hπK] at hev
          exact mul_dvd_mul_left π
            (ihb b' ⟨hb'_ne, π, hπi.not_isUnit, mul_comm π b'⟩ hb'_ne a' hev)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases hdvd b hb0 a hpx with ⟨q, rfl⟩
    have hbK : algebraMap R (FractionRing R) b ≠ 0 := fun h0 =>
      hb0 (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
    exact ⟨q, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩

private lemma withRingHomAlg {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {P : Prop}
    (h : ∀ [Algebra A B], algebraMap A B = φ → P) : P :=
  @h φ.toAlgebra rfl

private lemma isHomogeneous_aeval_one {k : Type*} [CommSemiring k] {m₁ m₂ r : ℕ}
    {f : MvPolynomial (Fin m₁) k} (hf : f.IsHomogeneous r)
    (L : Fin m₁ → MvPolynomial (Fin m₂) k) (hL : ∀ i, (L i).IsHomogeneous 1) :
    (MvPolynomial.aeval L f).IsHomogeneous r := by
  simpa only [one_mul] using hf.aeval L hL

private lemma isHomogeneous_algHom {k : Type*} [CommSemiring k] {m₁ m₂ r : ℕ}
    (G : MvPolynomial (Fin m₁) k →ₐ[k] MvPolynomial (Fin m₂) k)
    {f : MvPolynomial (Fin m₁) k} (hf : f.IsHomogeneous r)
    (hG : ∀ i, (G (MvPolynomial.X i)).IsHomogeneous 1) :
    (G f).IsHomogeneous r := by
  have heq : G = MvPolynomial.aeval (fun i => G (MvPolynomial.X i)) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [heq]; exact isHomogeneous_aeval_one hf _ hG

private lemma finSuccEquiv_rename_succ {k : Type*} [CommSemiring k] {m : ℕ}
    (a : MvPolynomial (Fin m) k) :
    MvPolynomial.finSuccEquiv k m (MvPolynomial.rename Fin.succ a) = Polynomial.C a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, map_mul]

private noncomputable def dehomMap (k : Type*) [CommSemiring k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)

private noncomputable def truncExp {n : ℕ} (β : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => β i.succ

private noncomputable def liftExp {n : ℕ} (e : ℕ) (α : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (e - ∑ i : Fin n, α i) fun i => α i)

private lemma truncExp_apply {n : ℕ} (β : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    truncExp β i = β i.succ := by
  simp [truncExp]

private lemma liftExp_zero {n : ℕ} (e : ℕ) (α : Fin n →₀ ℕ) :
    liftExp e α 0 = e - ∑ i : Fin n, α i := by
  simp [liftExp]

private lemma liftExp_succ {n : ℕ} (e : ℕ) (α : Fin n →₀ ℕ) (i : Fin n) :
    liftExp e α i.succ = α i := by
  simp [liftExp]

private lemma truncExp_liftExp {n : ℕ} (e : ℕ) (α : Fin n →₀ ℕ) :
    truncExp (liftExp e α) = α := by
  ext i; simp [truncExp_apply, liftExp_succ]

private lemma finsupp_degree_eq_sum {m : ℕ} (α : Fin m →₀ ℕ) :
    α.degree = ∑ i : Fin m, α i := by
  change ∑ i ∈ α.support, α i = ∑ i : Fin m, α i
  rw [Finset.sum_subset (Finset.subset_univ _)]
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

private lemma finsupp_weight_one_eq_sum {m : ℕ} (α : Fin m →₀ ℕ) :
    (Finsupp.weight (1 : Fin m → ℕ)) α = ∑ i : Fin m, α i := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun i _ => by simp
  · intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]

private lemma liftExp_degree {n e : ℕ} {α : Fin n →₀ ℕ} (hle : ∑ i : Fin n, α i ≤ e) :
    (liftExp e α).degree = e := by
  rw [finsupp_degree_eq_sum, Fin.sum_univ_succ, liftExp_zero]
  simp only [liftExp_succ]
  omega

private lemma truncExp_inj_of_degree {n e : ℕ} {β₁ β₂ : Fin (n + 1) →₀ ℕ}
    (h₁ : (Finsupp.weight 1) β₁ = e) (h₂ : (Finsupp.weight 1) β₂ = e)
    (ht : truncExp β₁ = truncExp β₂) : β₁ = β₂ := by
  have hsucc : ∀ i : Fin n, β₁ i.succ = β₂ i.succ := fun i => by
    have := Finsupp.ext_iff.mp ht i
    simpa [truncExp_apply] using this
  rw [finsupp_weight_one_eq_sum, Fin.sum_univ_succ] at h₁ h₂
  have hsum : ∑ i : Fin n, β₁ i.succ = ∑ i : Fin n, β₂ i.succ :=
    Finset.sum_congr rfl fun i _ => hsucc i
  ext j
  refine Fin.cases ?_ hsucc j
  omega

private lemma homogenizePoly_isHomogeneous {k : Type*} [CommSemiring k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) : (homogenizePoly f).IsHomogeneous f.totalDegree := by
  change homogenizePoly f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k f.totalDegree
  unfold homogenizePoly
  refine Submodule.sum_mem _ fun α hα => ?_
  have hle : ∑ i : Fin n, α i ≤ f.totalDegree := by
    have h := MvPolynomial.le_totalDegree hα
    rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  exact MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff α f) (liftExp_degree hle)

private lemma dehomMap_monomial {k : Type*} [CommSemiring k] {n : ℕ}
    (β : Fin (n + 1) →₀ ℕ) (c : k) :
    dehomMap k n (MvPolynomial.monomial β c) = MvPolynomial.monomial (truncExp β) c := by
  unfold dehomMap
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (β.prod fun i e =>
      ((Fin.cons (1 : MvPolynomial (Fin n) k) MvPolynomial.X :
        Fin (n + 1) → MvPolynomial (Fin n) k) i) ^ e) =
      MvPolynomial.monomial (truncExp β) 1 := by
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_succ, Fin.cons_zero, one_pow, one_mul]
    simp only [Fin.cons_succ]
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset (truncExp β) (Finset.subset_univ _) _
        (fun _ _ => pow_zero _)]
    exact Finset.prod_congr rfl fun i _ => by rw [truncExp_apply]
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

private lemma dehomMap_homogenizePoly {k : Type*} [CommSemiring k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) : dehomMap k n (homogenizePoly f) = f := by
  unfold homogenizePoly
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change dehomMap k n (MvPolynomial.monomial (liftExp f.totalDegree α) (MvPolynomial.coeff α f)) = _
  rw [dehomMap_monomial, truncExp_liftExp]

private lemma dehomMap_totalDegree_le_of_isHomogeneous {k : Type*} [CommSemiring k] {n e : ℕ}
    {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous e) :
    (dehomMap k n F).totalDegree ≤ e := by
  have hsum : dehomMap k n F =
      ∑ β ∈ F.support, MvPolynomial.monomial (truncExp β) (MvPolynomial.coeff β F) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => dehomMap_monomial β _
  rw [hsum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hdeg : (Finsupp.weight 1) β = e := hF (MvPolynomial.mem_support_iff.mp hβ)
  rw [finsupp_weight_one_eq_sum, Fin.sum_univ_succ] at hdeg
  change ∑ i ∈ (truncExp β).support, truncExp β i ≤ e
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  simp only [truncExp_apply]
  omega

private lemma X_zero_pow_mul_homogenizePoly_dehomMap {k : Type*} [CommSemiring k] {n e : ℕ}
    {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous e) :
    MvPolynomial.X 0 ^ (e - (dehomMap k n F).totalDegree) *
      homogenizePoly (dehomMap k n F) = F := by
  set f := dehomMap k n F
  have hfe : f.totalDegree ≤ e := dehomMap_totalDegree_le_of_isHomogeneous hF
  have hf_sum : f = ∑ β ∈ F.support,
      MvPolynomial.monomial (truncExp β) (MvPolynomial.coeff β F) := by
    dsimp only [f]; conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ => dehomMap_monomial β _
  have hcoeff_f : ∀ α : Fin n →₀ ℕ, MvPolynomial.coeff α f =
      ∑ β ∈ F.support, if truncExp β = α then MvPolynomial.coeff β F else 0 := by
    intro α
    conv_lhs => rw [hf_sum]
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun β _ => MvPolynomial.coeff_monomial _ _ _
  have hcoeff_trunc : ∀ β ∈ F.support, MvPolynomial.coeff (truncExp β) f =
      MvPolynomial.coeff β F := by
    intro β hβ
    rw [hcoeff_f, Finset.sum_eq_single β]
    · simp
    · intro β' hβ' hne
      rw [if_neg]
      intro ht
      exact hne (truncExp_inj_of_degree
        (hF (MvPolynomial.mem_support_iff.mp hβ'))
        (hF (MvPolynomial.mem_support_iff.mp hβ)) ht)
    · intro hnm; exact (hnm hβ).elim
  classical
  have hsupp_eq : f.support = F.support.image truncExp := by
    ext α
    rw [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      rw [hcoeff_f] at hne
      have hex : ∃ β ∈ F.support,
          (if truncExp β = α then MvPolynomial.coeff β F else (0 : k)) ≠ 0 := by
        by_contra hall
        exact hne (Finset.sum_eq_zero (s := F.support)
          (f := fun β => if truncExp β = α then MvPolynomial.coeff β F else (0 : k))
          fun β hβ => not_not.mp fun h' => hall ⟨β, hβ, h'⟩)
      rcases hex with ⟨β, hβ, hne'⟩
      by_cases ht : truncExp β = α
      · exact ⟨β, hβ, ht⟩
      · simp [ht] at hne'
    · rintro ⟨β, hβ, rfl⟩
      rw [hcoeff_trunc β hβ]
      exact MvPolynomial.mem_support_iff.mp hβ
  have hinjOn : Set.InjOn truncExp (F.support : Set (Fin (n + 1) →₀ ℕ)) := fun β₁ h₁ β₂ h₂ ht =>
    truncExp_inj_of_degree
      (hF (MvPolynomial.mem_support_iff.mp h₁))
      (hF (MvPolynomial.mem_support_iff.mp h₂)) ht
  unfold homogenizePoly
  rw [hsupp_eq, Finset.sum_image hinjOn, Finset.mul_sum,
    MvPolynomial.X_pow_eq_monomial]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [hcoeff_trunc β hβ, MvPolynomial.monomial_mul, one_mul]
  have hdeg : (Finsupp.weight 1) β = e := hF (MvPolynomial.mem_support_iff.mp hβ)
  rw [finsupp_weight_one_eq_sum, Fin.sum_univ_succ] at hdeg
  have hle_f : ∑ i : Fin n, β i.succ ≤ f.totalDegree := by
    have hmem : truncExp β ∈ f.support := hsupp_eq ▸ Finset.mem_image_of_mem _ hβ
    have h := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
    simpa [truncExp_apply] using h
  refine congrArg (fun γ => MvPolynomial.monomial γ (MvPolynomial.coeff β F))
    (Finsupp.ext fun j => Fin.cases ?_ (fun i => ?_) j)
  · rw [Finsupp.add_apply, Finsupp.single_eq_same]
    have h0 := liftExp_zero f.totalDegree (truncExp β)
    dsimp only [liftExp] at h0
    rw [h0]
    simp only [truncExp_apply]
    omega
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), zero_add]
    simp [truncExp_apply]

private lemma homogenizePoly_mul_of_isDomain {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
    {f g : MvPolynomial (Fin n) k} (hf : f ≠ 0) (hg : g ≠ 0) :
    homogenizePoly (f * g) = homogenizePoly f * homogenizePoly g := by
  have hhom : (homogenizePoly f * homogenizePoly g).IsHomogeneous
      (f.totalDegree + g.totalDegree) :=
    (homogenizePoly_isHomogeneous f).mul (homogenizePoly_isHomogeneous g)
  have hdehom : dehomMap k n (homogenizePoly f * homogenizePoly g) = f * g := by
    rw [map_mul, dehomMap_homogenizePoly, dehomMap_homogenizePoly]
  have h := X_zero_pow_mul_homogenizePoly_dehomMap hhom
  rw [hdehom, totalDegree_mul_of_isDomain hf hg, Nat.sub_self, pow_zero, one_mul] at h
  exact h

private lemma projClosureIdeal_isHomogeneous {k : Type*} [CommSemiring k] {n : ℕ}
    (V : Set (Fin n → k)) :
    (projClosureIdeal V).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := by
  refine Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _ ?_
  rintro _ ⟨f, _, rfl⟩
  exact ⟨f.totalDegree, homogenizePoly_isHomogeneous f⟩

private lemma mem_projClosureIdeal_iff {k : Type*} [Field k] {n : ℕ}
    (V : Set (Fin n → k)) (F : MvPolynomial (Fin (n + 1)) k) :
    F ∈ projClosureIdeal V ↔
      ∀ e : ℕ, dehomMap k n (MvPolynomial.homogeneousComponent e F) ∈
        MvPolynomial.vanishingIdeal k V := by
  have hle : projClosureIdeal V ≤
      (MvPolynomial.vanishingIdeal k V).comap (dehomMap k n).toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    change dehomMap k n (homogenizePoly f) ∈ MvPolynomial.vanishingIdeal k V
    rw [dehomMap_homogenizePoly, mem_vanishingIdeal_iff']
    exact hf
  constructor
  · intro hF e
    exact hle (MvPolynomial.homogeneousComponent_mem_of_mem
      (projClosureIdeal_isHomogeneous V) hF e)
  · intro hall
    have hsum : F = ∑ e ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.homogeneousComponent e F := by
      simpa using (MvPolynomial.sum_homogeneousComponent F).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun e _ => ?_
    have he := X_zero_pow_mul_homogenizePoly_dehomMap
      (MvPolynomial.homogeneousComponent_isHomogeneous e F)
    rw [← he]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
    exact mem_vanishingIdeal_iff'.mp (hall e)

private lemma mem_projClosureIdeal_of_isHomogeneous {k : Type*} [Field k] {n e : ℕ}
    {V : Set (Fin n → k)} {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous e) :
    F ∈ projClosureIdeal V ↔ dehomMap k n F ∈ MvPolynomial.vanishingIdeal k V := by
  constructor
  · intro h
    have := (mem_projClosureIdeal_iff V F).mp h e
    rwa [MvPolynomial.homogeneousComponent_eq_self hF] at this
  · intro h
    rw [mem_projClosureIdeal_iff]
    intro i
    rw [MvPolynomial.homogeneousComponent_of_mem hF]
    split_ifs with hi
    · subst hi; exact h
    · simp

private lemma X_zero_notMem_projClosureIdeal {k : Type*} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} (hne : V.Nonempty) :
    MvPolynomial.X 0 ∉ projClosureIdeal V := by
  rw [mem_projClosureIdeal_of_isHomogeneous (MvPolynomial.isHomogeneous_X k _)]
  simp only [dehomMap, MvPolynomial.aeval_X, Fin.cons_zero]
  intro h1
  rcases hne with ⟨x, hx⟩
  have := mem_vanishingIdeal_iff'.mp h1 x hx
  simp at this

/-- Homogenization of any ideal `q` of `k[x_0, ..., x_{n-1}]` to a homogeneous ideal of
`k[x_0, ..., x_n]`. -/
private noncomputable def homogIdeal {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Ideal (MvPolynomial (Fin n) k)) : Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span {F | ∃ f ∈ q, F = homogenizePoly f}

private lemma projClosureIdeal_eq_homogIdeal {k : Type*} [Field k] {n : ℕ}
    (V : Set (Fin n → k)) :
    projClosureIdeal V = homogIdeal (MvPolynomial.vanishingIdeal k V) := by
  refine congrArg Ideal.span (Set.ext fun F => ?_)
  exact ⟨fun ⟨f, hf, hF⟩ => ⟨f, mem_vanishingIdeal_iff'.mpr hf, hF⟩,
    fun ⟨f, hf, hF⟩ => ⟨f, mem_vanishingIdeal_iff'.mp hf, hF⟩⟩

private lemma homogIdeal_isHomogeneous {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Ideal (MvPolynomial (Fin n) k)) :
    (homogIdeal q).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := by
  refine Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _ ?_
  rintro _ ⟨f, _, rfl⟩
  exact ⟨f.totalDegree, homogenizePoly_isHomogeneous f⟩

private lemma mem_homogIdeal_iff {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Ideal (MvPolynomial (Fin n) k)) (F : MvPolynomial (Fin (n + 1)) k) :
    F ∈ homogIdeal q ↔
      ∀ e : ℕ, dehomMap k n (MvPolynomial.homogeneousComponent e F) ∈ q := by
  have hle : homogIdeal q ≤ q.comap (dehomMap k n).toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    change dehomMap k n (homogenizePoly f) ∈ q
    rwa [dehomMap_homogenizePoly]
  constructor
  · intro hF e
    exact hle (MvPolynomial.homogeneousComponent_mem_of_mem (homogIdeal_isHomogeneous q) hF e)
  · intro hall
    have hsum : F = ∑ e ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.homogeneousComponent e F := by
      simpa using (MvPolynomial.sum_homogeneousComponent F).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [← X_zero_pow_mul_homogenizePoly_dehomMap
      (MvPolynomial.homogeneousComponent_isHomogeneous e F)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hall e, rfl⟩)

private lemma mem_homogIdeal_of_isHomogeneous {k : Type*} [CommSemiring k] {n e : ℕ}
    {q : Ideal (MvPolynomial (Fin n) k)} {F : MvPolynomial (Fin (n + 1)) k}
    (hF : F.IsHomogeneous e) :
    F ∈ homogIdeal q ↔ dehomMap k n F ∈ q := by
  rw [mem_homogIdeal_iff]
  constructor
  · intro h; simpa [MvPolynomial.homogeneousComponent_eq_self hF] using h e
  · intro h i
    rw [MvPolynomial.homogeneousComponent_of_mem hF]
    split_ifs
    · exact h
    · simp

private lemma homogIdeal_isPrime {k : Type*} [CommRing k] {n : ℕ}
    (q : Ideal (MvPolynomial (Fin n) k)) (hq : q.IsPrime) :
    (homogIdeal q).IsPrime ∧ MvPolynomial.X 0 ∉ homogIdeal q := by
  have hX0 : MvPolynomial.X 0 ∉ homogIdeal q := by
    rw [mem_homogIdeal_of_isHomogeneous (MvPolynomial.isHomogeneous_X k _)]
    simp only [dehomMap, MvPolynomial.aeval_X, Fin.cons_zero]
    exact fun h1 => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one)
  refine ⟨Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem (homogIdeal_isHomogeneous q)
    (fun htop => hX0 (htop ▸ Submodule.mem_top)) ?_, hX0⟩
  rintro F G ⟨eF, hF⟩ ⟨eG, hG⟩ hFG
  rw [mem_homogIdeal_of_isHomogeneous (hF.mul hG), map_mul] at hFG
  rw [mem_homogIdeal_of_isHomogeneous hF, mem_homogIdeal_of_isHomogeneous hG]
  exact hq.mem_or_mem hFG

private noncomputable def dehomIdeal {k : Type*} [CommSemiring k] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin (n + 1)) k)) : Ideal (MvPolynomial (Fin n) k) :=
  Q.map (dehomMap k n).toRingHom

private lemma dehomMap_surjective (k : Type*) [CommSemiring k] (n : ℕ) :
    Function.Surjective (dehomMap k n) := fun f =>
  ⟨homogenizePoly f, dehomMap_homogenizePoly f⟩

private lemma dehomIdeal_homogIdeal {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Ideal (MvPolynomial (Fin n) k)) :
    dehomIdeal (homogIdeal q) = q := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨f, hf, rfl⟩
    change dehomMap k n (homogenizePoly f) ∈ q
    rwa [dehomMap_homogenizePoly]
  · intro f hf
    rw [← dehomMap_homogenizePoly f]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨f, hf, rfl⟩)

/-- Auxiliary degree-lifting map `η : k[x_0, ..., x_n] →ₐ[k] (k[x_0, ..., x_{n-1}])[T]` sending
`X 0 ↦ T` and `X (i.succ) ↦ C (X i) * T`. -/
private noncomputable def conePolyMap (k : Type*) [CommSemiring k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  MvPolynomial.aeval (Fin.cons Polynomial.X fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private lemma conePolyMap_monomial {k : Type*} [CommSemiring k] {n : ℕ}
    (β : Fin (n + 1) →₀ ℕ) (c : k) :
    conePolyMap k n (MvPolynomial.monomial β c) =
      Polynomial.C (MvPolynomial.monomial (truncExp β) c) * Polynomial.X ^ β.degree := by
  unfold conePolyMap
  rw [MvPolynomial.aeval_monomial]
  have halg : (algebraMap k (Polynomial (MvPolynomial (Fin n) k))) c =
      Polynomial.C (MvPolynomial.C c) := rfl
  rw [halg,
    Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hCprod : (∏ i : Fin n,
      Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) k) ^ β i.succ)) =
      Polynomial.C (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ β i.succ) := by
    rw [map_prod]
  rw [hCprod]
  have h1 : ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ β i.succ =
      MvPolynomial.monomial (truncExp β) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset (truncExp β) (Finset.subset_univ _) _
        (fun _ _ => pow_zero _)]
    exact Finset.prod_congr rfl fun i _ => by rw [truncExp_apply]
  have h2 : Polynomial.X ^ β 0 *
      (Polynomial.C (MvPolynomial.monomial (truncExp β) (1 : k)) *
        Polynomial.X ^ (∑ i : Fin n, β i.succ)) =
      Polynomial.C (MvPolynomial.monomial (truncExp β) (1 : k)) * Polynomial.X ^ β.degree := by
    rw [finsupp_degree_eq_sum, Fin.sum_univ_succ, pow_add]
    ring
  rw [h1, h2, ← mul_assoc, ← Polynomial.C_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma conePolyMap_of_isHomogeneous {k : Type*} [CommSemiring k] {n e : ℕ}
    {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous e) :
    conePolyMap k n F = Polynomial.C (dehomMap k n F) * Polynomial.X ^ e := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hdeg : β.degree = e := by
    have h := hF (MvPolynomial.mem_support_iff.mp hβ)
    rwa [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum] at h
  rw [conePolyMap_monomial, dehomMap_monomial, hdeg]

private lemma conePolyMap_injective (k : Type*) [CommSemiring k] (n : ℕ) :
    Function.Injective (conePolyMap k n) := by
  intro F₁ F₂ heq
  ext β
  have hcoeff : ∀ F : MvPolynomial (Fin (n + 1)) k,
      MvPolynomial.coeff (truncExp β) ((conePolyMap k n F).coeff β.degree) =
        MvPolynomial.coeff β F := by
    intro F
    conv_lhs => rw [F.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    by_cases hβ : β ∈ F.support
    · rw [Finset.sum_eq_single β]
      · rw [conePolyMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl,
          mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hne
        rw [conePolyMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hd
        · rw [mul_one, MvPolynomial.coeff_monomial, if_neg]
          intro ht
          apply hne
          refine truncExp_inj_of_degree (e := γ.degree) ?_ ?_ ht
          · rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum]
          · rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum, hd]
        · simp
      · intro hnm; exact (hnm hβ).elim
    · rw [MvPolynomial.notMem_support_iff.mp hβ, Finset.sum_eq_zero]
      intro γ hγ
      have hne : γ ≠ β := fun h => hβ (h ▸ hγ)
      rw [conePolyMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hd
      · rw [mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro ht
        exact hne (truncExp_inj_of_degree (e := γ.degree)
          (by rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum])
          (by rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum, hd]) ht)
      · simp
  rw [← hcoeff F₁, ← hcoeff F₂, heq]

private lemma dehomIdeal_mem_of_isHomogeneous {k : Type*} [CommRing k] {n e : ℕ}
    {Q : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (hQh : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (hQp : Q.IsPrime) (hX0 : MvPolynomial.X 0 ∉ Q)
    {F : MvPolynomial (Fin (n + 1)) k} (hF : F.IsHomogeneous e) :
    dehomMap k n F ∈ dehomIdeal Q ↔ F ∈ Q := by
  refine ⟨?_, fun h => Ideal.mem_map_of_mem _ h⟩
  intro hmem
  rcases (Ideal.mem_map_iff_of_surjective _ (dehomMap_surjective k n)).mp hmem with ⟨H, hHQ, hHF⟩
  let M : ℕ := max e (H.totalDegree + 1)
  have hsumH : H = ∑ i ∈ Finset.range (H.totalDegree + 1),
      MvPolynomial.homogeneousComponent i H := by
    simpa using (MvPolynomial.sum_homogeneousComponent H).symm
  let H' : MvPolynomial (Fin (n + 1)) k :=
    ∑ i ∈ Finset.range (H.totalDegree + 1),
      MvPolynomial.X 0 ^ (M - i) * MvPolynomial.homogeneousComponent i H
  have hH'Q : H' ∈ Q := Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (MvPolynomial.homogeneousComponent_mem_of_mem hQh hHQ i)
  have heq : conePolyMap k n H' = conePolyMap k n (MvPolynomial.X 0 ^ (M - e) * F) := by
    have hR : (MvPolynomial.X 0 ^ (M - e) * F).IsHomogeneous M := by
      have := (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) (M - e)).mul hF
      rwa [show M - e + e = M by omega] at this
    rw [conePolyMap_of_isHomogeneous hR, map_mul, map_pow]
    have hX0d : dehomMap k n (MvPolynomial.X 0) = 1 := by simp [dehomMap]
    rw [hX0d, one_pow, one_mul, ← hHF]
    dsimp only [H']
    conv_rhs => rw [hsumH]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hiH : (MvPolynomial.X 0 ^ (M - i) * MvPolynomial.homogeneousComponent i H).IsHomogeneous
        M := by
      have := (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) (M - i)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous i H)
      rwa [show M - i + i = M by omega] at this
    rw [conePolyMap_of_isHomogeneous hiH, map_mul, map_pow, hX0d, one_pow, one_mul]
  have hprod : MvPolynomial.X 0 ^ (M - e) * F ∈ Q :=
    conePolyMap_injective k n heq ▸ hH'Q
  exact (hQp.mem_or_mem hprod).resolve_left fun hpow => hX0 (hQp.mem_of_pow_mem _ hpow)

private lemma homogIdeal_dehomIdeal {k : Type*} [CommRing k] {n : ℕ}
    {Q : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (hQh : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (hQp : Q.IsPrime) (hX0 : MvPolynomial.X 0 ∉ Q) :
    homogIdeal (dehomIdeal Q) = Q ∧ (dehomIdeal Q).IsPrime := by
  have heq : homogIdeal (dehomIdeal Q) = Q := by
    ext F
    rw [mem_homogIdeal_iff]
    constructor
    · intro hall
      have hsum : F = ∑ e ∈ Finset.range (F.totalDegree + 1),
          MvPolynomial.homogeneousComponent e F := by
        simpa using (MvPolynomial.sum_homogeneousComponent F).symm
      rw [hsum]
      exact Ideal.sum_mem _ fun e _ =>
        (dehomIdeal_mem_of_isHomogeneous hQh hQp hX0
          (MvPolynomial.homogeneousComponent_isHomogeneous e F)).mp (hall e)
    · intro hF e
      exact Ideal.mem_map_of_mem _ (MvPolynomial.homogeneousComponent_mem_of_mem hQh hF e)
  refine ⟨heq, ?_⟩
  have hne_top : dehomIdeal Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ dehomIdeal Q := htop ▸ Submodule.mem_top
    have h1' : dehomMap k n 1 ∈ dehomIdeal Q := by simpa using h1
    exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q
      ((dehomIdeal_mem_of_isHomogeneous hQh hQp hX0 (MvPolynomial.isHomogeneous_one _ k)).mp h1')
      isUnit_one)
  refine ⟨hne_top, fun {f g} hfg => ?_⟩
  have hfg' : dehomMap k n (homogenizePoly f * homogenizePoly g) ∈ dehomIdeal Q := by
    rwa [map_mul, dehomMap_homogenizePoly, dehomMap_homogenizePoly]
  have hmem := (dehomIdeal_mem_of_isHomogeneous hQh hQp hX0
    ((homogenizePoly_isHomogeneous f).mul (homogenizePoly_isHomogeneous g))).mp hfg'
  rcases hQp.mem_or_mem hmem with hf | hg
  · left; rw [← dehomMap_homogenizePoly f]; exact Ideal.mem_map_of_mem _ hf
  · right; rw [← dehomMap_homogenizePoly g]; exact Ideal.mem_map_of_mem _ hg

private lemma projClosureIdeal_isPrime {k : Type*} [Field k] {n : ℕ}
    {Z : Set (Fin n → k)} (hZ : IsIrredAlgebraic Z) :
    (projClosureIdeal Z).IsPrime ∧ MvPolynomial.X 0 ∉ projClosureIdeal Z := by
  rw [projClosureIdeal_eq_homogIdeal]
  exact homogIdeal_isPrime _ (isIrredAlgebraic_iff_isPrime.mp hZ).2

/-- The homogeneous irrelevant maximal ideal `⟨X_0, ..., X_{m-1}⟩` of `k[X_0, ..., X_{m-1}]`. -/
private noncomputable def irrelIdeal (k : Type*) [CommSemiring k] (m : ℕ) :
    Ideal (MvPolynomial (Fin m) k) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) k))

private lemma mem_irrelIdeal_iff {k : Type*} [CommSemiring k] {m : ℕ}
    (F : MvPolynomial (Fin m) k) :
    F ∈ irrelIdeal k m ↔ MvPolynomial.coeff 0 F = 0 := by
  have hev0 : ∀ G : MvPolynomial (Fin m) k, MvPolynomial.eval 0 G = MvPolynomial.coeff 0 G := by
    intro G; rw [MvPolynomial.eval_eq']
    simp only [Pi.zero_apply]
    by_cases h0 : (0 : Fin m →₀ ℕ) ∈ G.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ hne
        rcases Finsupp.ne_iff.mp hne with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
      · intro hnm; exact (hnm h0).elim
    · rw [MvPolynomial.notMem_support_iff.mp h0, Finset.sum_eq_zero]
      intro α hα
      have hne : α ≠ 0 := fun h => h0 (h ▸ hα)
      rcases Finsupp.ne_iff.mp hne with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  constructor
  · intro hF
    rw [← hev0]
    have hker : irrelIdeal k m ≤ RingHom.ker (MvPolynomial.eval (0 : Fin m → k)) :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
    exact hker hF
  · intro h0
    have hFs : F = ∑ α ∈ F.support,
        MvPolynomial.monomial α (MvPolynomial.coeff α F) := F.as_sum
    rw [hFs]
    refine Ideal.sum_mem _ fun α hα => ?_
    have hne : α ≠ 0 := fun h =>
      MvPolynomial.mem_support_iff.mp hα (h ▸ h0)
    rcases Finsupp.ne_iff.mp hne with ⟨i, hi⟩
    have hsub : MvPolynomial.monomial α (MvPolynomial.coeff α F) =
        MvPolynomial.monomial (α - Finsupp.single i 1) (MvPolynomial.coeff α F) *
          MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun γ => MvPolynomial.monomial γ (MvPolynomial.coeff α F))
        (Finsupp.ext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)).symm
      · simp [hj]
    rw [hsub]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma irrelIdeal_isHomogeneous_and_isPrime (k : Type*) [Field k] (m : ℕ) :
    (irrelIdeal k m).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) ∧
    (irrelIdeal k m).IsPrime := by
  refine ⟨Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _
      (by rintro _ ⟨i, rfl⟩; exact ⟨1, MvPolynomial.isHomogeneous_X k i⟩), ?_⟩
  have hker : irrelIdeal k m =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin m) k →+* k) := by
    ext F; exact mem_irrelIdeal_iff F
  rw [hker]
  exact RingHom.ker_isPrime _

private lemma homogeneous_le_irrelIdeal {k : Type*} [Field k] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) k)}
    (hIh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    (hne : I ≠ ⊤) : I ≤ irrelIdeal k m := by
  intro F hF
  rw [mem_irrelIdeal_iff]
  by_contra hc
  have h0 := MvPolynomial.homogeneousComponent_mem_of_mem hIh hF 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  exact hne (Ideal.eq_top_of_isUnit_mem I h0 ((IsUnit.mk0 _ hc).map MvPolynomial.C))

private lemma isHomogeneous_mem_irrelIdeal {k : Type*} [CommSemiring k] {m e : ℕ}
    {F : MvPolynomial (Fin m) k} (hF : F.IsHomogeneous e) (he : 1 ≤ e) :
    F ∈ irrelIdeal k m := by
  rw [mem_irrelIdeal_iff]
  exact hF.coeff_eq_zero (d := 0) (by simp; omega)

/-! #### Krull dimension under integral extensions and Graded Linear Noether Normalization -/

private lemma ringKrullDim_eq_of_isIntegral_of_injective {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim B = ringKrullDim A := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  apply le_antisymm
  · refine iSup_le fun s => ?_
    let s' : LTSeries (PrimeSpectrum A) :=
      { length := s.length
        toFun := fun i => ⟨(s i).asIdeal.comap (algebraMap A B), inferInstance⟩
        step := fun i => by
          have := (s i.castSucc).isPrime
          exact Ideal.IsIntegral.comap_lt_comap (R := A) (s.step i) }
    exact le_iSup (fun t : LTSeries (PrimeSpectrum A) => (t.length : WithBot ℕ∞)) s'
  · refine iSup_le fun s => ?_
    have hlift : ∀ (r : ℕ) (hr : r ≤ s.length),
        ∃ Q : Fin (r + 1) → PrimeSpectrum B,
          (∀ i : Fin (r + 1), (Q i).asIdeal.comap (algebraMap A B) =
            (s ⟨i.val, by omega⟩).asIdeal) ∧
          StrictMono Q := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hker0 : RingHom.ker (algebraMap A B) ≤ (s ⟨0, by omega⟩).asIdeal :=
          ((RingHom.injective_iff_ker_eq_bot _).mp hinj).le.trans bot_le
        rcases Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
          (s ⟨0, by omega⟩).asIdeal hker0 with ⟨Q₀, hQ₀p, hQ₀c⟩
        refine ⟨fun _ => ⟨Q₀, hQ₀p⟩, fun i => by simp [Fin.eq_zero i, hQ₀c], fun i j h => ?_⟩
        exact absurd (show i.val < j.val from h) (by omega)
      | succ r ih =>
        intro hr
        rcases ih (by omega) with ⟨Q, hQc, hQsm⟩
        have hlt_s : (s ⟨r, by omega⟩).asIdeal < (s ⟨r + 1, by omega⟩).asIdeal :=
          s.step ⟨r, by omega⟩
        have hle_c : Ideal.comap (algebraMap A B) (Q (Fin.last r)).asIdeal ≤
            (s ⟨r + 1, by omega⟩).asIdeal := by
          rw [hQc (Fin.last r)]; exact hlt_s.le
        rcases Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := A) (S := B)
          (s ⟨r + 1, by omega⟩).asIdeal (Q (Fin.last r)).asIdeal hle_c with
          ⟨Qtop, hQtop_le, hQtop_p, hQtop_c⟩
        have hQtop_lt : Q (Fin.last r) < ⟨Qtop, hQtop_p⟩ := by
          refine lt_of_le_of_ne hQtop_le fun heq => hlt_s.ne ?_
          have h1 := hQc (Fin.last r)
          simp only [Fin.val_last] at h1
          rw [← h1, ← hQtop_c, heq]
        let Q' : Fin (r + 2) → PrimeSpectrum B := Fin.snoc Q ⟨Qtop, hQtop_p⟩
        refine ⟨Q', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Q', Fin.snoc_last, Fin.val_last]; exact hQtop_c
          · simp only [Q', Fin.snoc_castSucc, Fin.val_castSucc]; exact hQc j
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last i₂))
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro _
              simp only [Q', Fin.snoc_castSucc, Fin.snoc_last]
              by_cases hj : j₁ = Fin.last r
              · subst hj; exact hQtop_lt
              · exact (hQsm (lt_of_le_of_ne (Fin.le_last j₁) hj)).trans hQtop_lt
            · intro hlt
              simp only [Q', Fin.snoc_castSucc]
              exact hQsm (Fin.castSucc_lt_castSucc_iff.mp hlt)
    rcases hlift s.length le_rfl with ⟨Q, _, hQsm⟩
    let sB : LTSeries (PrimeSpectrum B) :=
      { length := s.length, toFun := Q, step := fun i => hQsm (Fin.castSucc_lt_succ (i := i)) }
    exact le_iSup (fun t : LTSeries (PrimeSpectrum B) => (t.length : WithBot ℕ∞)) sB

private lemma ringKrullDim_eq_of_algHom_isIntegral {k A B : Type*} [CommRing k]
    [CommRing A] [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (hinj : Function.Injective φ) (hint : φ.toRingHom.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  refine withRingHomAlg φ.toRingHom fun halg => ?_
  have : Algebra.IsIntegral A B := ⟨fun x => by
    change RingHom.IsIntegralElem (algebraMap A B) x; rw [halg]; exact hint x⟩
  exact ringKrullDim_eq_of_isIntegral_of_injective (A := A) (B := B) (by rw [halg]; exact hinj)

/-- Linear homogeneous shear making any polynomial `f` of positive total degree `s` monic of
`X_0`-degree `s` under `finSuccEquiv`. -/
private lemma exists_linear_shear_monic {k : Type*} [Field k] [Infinite k] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) k} (hs : 1 ≤ f.totalDegree) :
    ∃ (τ : MvPolynomial (Fin (m + 1)) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k) (u : k),
      u ≠ 0 ∧
      (∀ i, (τ (MvPolynomial.X i)).IsHomogeneous 1) ∧
      (∀ i, (τ.symm (MvPolynomial.X i)).IsHomogeneous 1) ∧
      (MvPolynomial.finSuccEquiv k m (MvPolynomial.C u * τ f)).Monic ∧
      (MvPolynomial.finSuccEquiv k m (MvPolynomial.C u * τ f)).natDegree = f.totalDegree := by
  set s := f.totalDegree
  let H : MvPolynomial (Fin (m + 1)) k := MvPolynomial.homogeneousComponent s f
  have hH_ne : H ≠ 0 := by
    rcases Finset.exists_mem_eq_sup f.support
      (Finset.nonempty_of_ne_empty (by
        intro hemp
        have hf0 : f = 0 := MvPolynomial.support_eq_empty.mp hemp
        simp [s, hf0] at hs))
      (fun α => α.sum fun _ e => e) with ⟨α, hα, hαeq⟩
    intro h0
    have hc := congrArg (MvPolynomial.coeff α) h0
    have hdeg : α.degree = s := by
      have hs_eq : s = α.sum fun _ e => e := hαeq
      rw [hs_eq]; rfl
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg, MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hα hc
  have hex_c : ∃ c : Fin (m + 1) → k, MvPolynomial.eval c H ≠ 0 := by
    by_contra hall
    have hmem : H ∈ MvPolynomial.vanishingIdeal k (Set.univ : Set (Fin (m + 1) → k)) := by
      rw [mem_vanishingIdeal_iff']
      exact fun c _ => not_not.mp fun hne => hall ⟨c, hne⟩
    rw [vanishingIdeal_univ_eq_bot] at hmem
    exact hH_ne hmem
  rcases hex_c with ⟨c, hc⟩
  have hH_hom : H.IsHomogeneous s := MvPolynomial.homogeneousComponent_isHomogeneous s f
  have hex_i : ∃ i₀ : Fin (m + 1), c i₀ ≠ 0 := by
    by_contra hall
    have hc0 : c = 0 := funext fun i => not_not.mp fun hne => hall ⟨i, hne⟩
    subst hc0
    have hmem := isHomogeneous_mem_irrelIdeal hH_hom hs
    have hker : irrelIdeal k (m + 1) ≤ RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → k)) :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; change MvPolynomial.eval 0 _ = 0; simp)
    have h0 : MvPolynomial.eval 0 H = 0 := hker hmem
    exact hc h0
  rcases hex_i with ⟨i₀, hi₀⟩
  let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  let σ₁ : MvPolynomial (Fin (m + 1)) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k :=
    MvPolynomial.renameEquiv k sw
  let c' : Fin (m + 1) → k := c ∘ sw
  have hc'0 : c' 0 ≠ 0 := by simpa [c', sw] using hi₀
  have hev_σ₁ : MvPolynomial.eval c' (σ₁ H) = MvPolynomial.eval c H := by
    change MvPolynomial.eval (c ∘ sw) (MvPolynomial.rename sw H) = MvPolynomial.eval c H
    rw [MvPolynomial.eval_rename]
    have hsw : c' ∘ sw = c := funext fun i => by simp [c', sw]
    rw [hsw]
  let fwd : MvPolynomial (Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.C (c' 0) * MvPolynomial.X 0)
      fun j => MvPolynomial.X j.succ + MvPolynomial.C (c' j.succ) * MvPolynomial.X 0)
  let bwd : MvPolynomial (Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.C (c' 0)⁻¹ * MvPolynomial.X 0)
      fun j => MvPolynomial.X j.succ -
        MvPolynomial.C (c' j.succ * (c' 0)⁻¹) * MvPolynomial.X 0)
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.C (c' 0) * MvPolynomial.X 0 := by
    simp [fwd]
  have hfwd_s : ∀ j : Fin m, fwd (MvPolynomial.X j.succ) =
      MvPolynomial.X j.succ + MvPolynomial.C (c' j.succ) * MvPolynomial.X 0 := fun j => by
    simp [fwd]
  have hbwd_0 : bwd (MvPolynomial.X 0) = MvPolynomial.C (c' 0)⁻¹ * MvPolynomial.X 0 := by
    simp [bwd]
  have hbwd_s : ∀ j : Fin m, bwd (MvPolynomial.X j.succ) =
      MvPolynomial.X j.succ - MvPolynomial.C (c' j.succ * (c' 0)⁻¹) * MvPolynomial.X 0 :=
    fun j => by simp [bwd]
  have hfwd_C : ∀ a : k, fwd (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [fwd]
  have hbwd_C : ∀ a : k, bwd (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [bwd]
  have hfb : fwd.comp bwd = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hbwd_0, map_mul, hfwd_C, hfwd_0,
        ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc'0, map_one, one_mul]
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hbwd_s, map_sub, map_mul, hfwd_C, hfwd_s, hfwd_0,
        ← mul_assoc, ← MvPolynomial.C_mul, mul_assoc, inv_mul_cancel₀ hc'0, mul_one,
        add_sub_cancel_right]
  have hbf : bwd.comp fwd = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hfwd_0, map_mul, hbwd_C, hbwd_0,
        ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc'0, map_one, one_mul]
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hfwd_s, map_add, map_mul, hbwd_C, hbwd_s, hbwd_0,
        ← mul_assoc, ← MvPolynomial.C_mul, sub_add_cancel]
  let σ₂ : MvPolynomial (Fin (m + 1)) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k :=
    AlgEquiv.ofAlgHom fwd bwd hfb hbf
  let τ : MvPolynomial (Fin (m + 1)) k ≃ₐ[k] MvPolynomial (Fin (m + 1)) k := σ₁.trans σ₂
  have hfwd_hom : ∀ i : Fin (m + 1), (fwd (MvPolynomial.X i)).IsHomogeneous 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa [fwd] using MvPolynomial.isHomogeneous_C_mul_X (c' 0) (0 : Fin (m + 1))
    · simp only [fwd, MvPolynomial.aeval_X, Fin.cons_succ]
      exact (MvPolynomial.isHomogeneous_X k j.succ).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hbwd_hom : ∀ i : Fin (m + 1), (bwd (MvPolynomial.X i)).IsHomogeneous 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa [bwd] using MvPolynomial.isHomogeneous_C_mul_X (c' 0)⁻¹ (0 : Fin (m + 1))
    · simp only [bwd, MvPolynomial.aeval_X, Fin.cons_succ]
      exact (MvPolynomial.isHomogeneous_X k j.succ).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hτ_hom : ∀ i : Fin (m + 1), (τ (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    change (fwd (MvPolynomial.rename sw (MvPolynomial.X i))).IsHomogeneous 1
    rw [MvPolynomial.rename_X]; exact hfwd_hom (sw i)
  have hτs_hom : ∀ i : Fin (m + 1), (τ.symm (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    change (MvPolynomial.rename sw.symm (bwd (MvPolynomial.X i))).IsHomogeneous 1
    exact (hbwd_hom i).rename_isHomogeneous
  have hτ_pres : ∀ {r : ℕ} {g : MvPolynomial (Fin (m + 1)) k},
      g.IsHomogeneous r → (τ g).IsHomogeneous r := by
    intro r g hg
    exact isHomogeneous_algHom τ.toAlgHom hg hτ_hom
  have htop_deg : (τ f).totalDegree ≤ s := by
    have hfsum : f = ∑ r ∈ Finset.range (s + 1), MvPolynomial.homogeneousComponent r f := by
      simpa [s] using (MvPolynomial.sum_homogeneousComponent f).symm
    have hτsum : τ f = ∑ r ∈ Finset.range (s + 1), τ (MvPolynomial.homogeneousComponent r f) := by
      conv_lhs => rw [hfsum]; exact map_sum τ _ _
    rw [hτsum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    rw [Finset.mem_range] at hr
    exact (hτ_pres (MvPolynomial.homogeneousComponent_isHomogeneous r f)).totalDegree_le.trans
      (by omega)
  have hcoeff_lead : MvPolynomial.coeff (Finsupp.single 0 s) (τ f) = MvPolynomial.eval c H := by
    have hfsum : f = ∑ r ∈ Finset.range (s + 1), MvPolynomial.homogeneousComponent r f := by
      simpa [s] using (MvPolynomial.sum_homogeneousComponent f).symm
    have hτsum : τ f = ∑ r ∈ Finset.range (s + 1), τ (MvPolynomial.homogeneousComponent r f) := by
      conv_lhs => rw [hfsum]; exact map_sum τ _ _
    have hcs : MvPolynomial.coeff (Finsupp.single 0 s) (τ f) =
        MvPolynomial.coeff (Finsupp.single 0 s) (τ H) := by
      rw [hτsum, MvPolynomial.coeff_sum, Finset.sum_eq_single s]
      · intro r hr hne
        rw [Finset.mem_range] at hr
        exact (hτ_pres (MvPolynomial.homogeneousComponent_isHomogeneous r f)).coeff_eq_zero
          (by simp [Ne.symm hne])
      · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
    rw [hcs, ← hev_σ₁]
    have he10 : MvPolynomial.eval (Fin.cons 1 0) (τ H) = MvPolynomial.eval c' (σ₁ H) := by
      have hcomp : ∀ q : MvPolynomial (Fin (m + 1)) k,
          MvPolynomial.eval (Fin.cons (1 : k) 0)
            (MvPolynomial.aeval (Fin.cons (MvPolynomial.C (c' 0) * MvPolynomial.X 0)
              fun j => MvPolynomial.X j.succ + MvPolynomial.C (c' j.succ) * MvPolynomial.X 0) q) =
          MvPolynomial.eval c' q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X q₁ i h₁ =>
          simp only [map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.eval_X]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
      exact hcomp (σ₁ H)
    rw [← he10]
    have hτH : (τ H).IsHomogeneous s := hτ_pres hH_hom
    rw [MvPolynomial.eval_eq']
    by_cases hmem : Finsupp.single (0 : Fin (m + 1)) s ∈ (τ H).support
    · rw [Finset.sum_eq_single (Finsupp.single 0 s)]
      · rw [Fin.prod_univ_succ, Fin.cons_zero, one_pow, one_mul, Finset.prod_eq_one, mul_one]
        intro j _; simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
      · intro β hβ hne
        have hdeg : (Finsupp.weight 1) β = s := hτH (MvPolynomial.mem_support_iff.mp hβ)
        rw [finsupp_weight_one_eq_sum, Fin.sum_univ_succ] at hdeg
        have hex_j : ∃ j : Fin m, β j.succ ≠ 0 := by
          by_contra hall
          have h0j : ∀ j : Fin m, β j.succ = 0 := fun j => not_not.mp fun h => hall ⟨j, h⟩
          have hs0 : ∑ j : Fin m, β j.succ = 0 := Finset.sum_eq_zero fun j _ => h0j j
          apply hne; ext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp; omega
          · simp [h0j j, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
        rcases hex_j with ⟨j, hj⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j.succ), mul_zero]
        simp [zero_pow hj]
      · intro hnm; exact (hnm hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
      intro β hβ
      have hne : β ≠ Finsupp.single 0 s := fun h => hmem (h ▸ hβ)
      have hdeg : (Finsupp.weight 1) β = s := hτH (MvPolynomial.mem_support_iff.mp hβ)
      rw [finsupp_weight_one_eq_sum, Fin.sum_univ_succ] at hdeg
      have hex_j : ∃ j : Fin m, β j.succ ≠ 0 := by
        by_contra hall
        have h0j : ∀ j : Fin m, β j.succ = 0 := fun j => not_not.mp fun h => hall ⟨j, h⟩
        have hs0 : ∑ j : Fin m, β j.succ = 0 := Finset.sum_eq_zero fun j _ => h0j j
        apply hne; ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp; omega
        · simp [h0j j, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
      rcases hex_j with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j.succ), mul_zero]
      simp [zero_pow hj]
  let u : k := (MvPolynomial.eval c H)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hc
  let g : MvPolynomial (Fin (m + 1)) k := MvPolynomial.C u * τ f
  have hg_deg : g.totalDegree ≤ s :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa [MvPolynomial.totalDegree_C] using htop_deg)
  set p := MvPolynomial.finSuccEquiv k m g
  have hp_gt : ∀ j : ℕ, s < j → p.coeff j = 0 := by
    intro j hj
    ext α
    rw [MvPolynomial.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
    by_contra hne
    have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hg_deg
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_succ,
      Finsupp.cons_zero] at hle
    omega
  have hp_s : p.coeff s = 1 := by
    ext α
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_one]
    by_cases hα : α = 0
    · subst hα
      rw [if_pos rfl]
      have hcons : Finsupp.cons s (0 : Fin m →₀ ℕ) = Finsupp.single 0 s := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
      rw [hcons]
      simp only [g, MvPolynomial.coeff_C_mul, hcoeff_lead, u, inv_mul_cancel₀ hc]
    · rw [if_neg (Ne.symm hα)]
      by_contra hne
      rcases Finsupp.ne_iff.mp hα with ⟨j, hj⟩
      have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hg_deg
      rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_succ,
        Finsupp.cons_zero] at hle
      have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj
      have hj_le : α j ≤ ∑ i : Fin m, (Finsupp.cons s α) i.succ := by
        simpa using Finset.single_le_sum (f := fun i : Fin m => α i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
  have hp_deg : p.natDegree = s :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_gt)
      (by rw [hp_s]; exact one_ne_zero)
  have hp_monic : p.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, hp_s]
  exact ⟨τ, u, hu, hτ_hom, hτs_hom, hp_monic, hp_deg⟩

/-- If `P` contains `g` such that `finSuccEquiv k m g` is monic, then the quotient map induced by
`rename Fin.succ` is injective (on `P' = P.comap (rename Fin.succ)`) and integral. -/
private lemma integral_of_monic_finSuccEquiv_mem {k : Type*} [CommRing k] {m : ℕ}
    (P : Ideal (MvPolynomial (Fin (m + 1)) k))
    {g : MvPolynomial (Fin (m + 1)) k} (hgP : g ∈ P)
    (hmonic : (MvPolynomial.finSuccEquiv k m g).Monic) :
    let incl : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
      MvPolynomial.rename Fin.succ
    let P' : Ideal (MvPolynomial (Fin m) k) := P.comap incl.toRingHom
    let ι : (MvPolynomial (Fin m) k ⧸ P') →ₐ[k] (MvPolynomial (Fin (m + 1)) k ⧸ P) :=
      Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ k P).comp incl) fun _ ha =>
        Ideal.Quotient.eq_zero_iff_mem.mpr ha
    Function.Injective ι ∧ ι.toRingHom.IsIntegral := by
  intro incl P' ι
  have hinj : Function.Injective ι := by
    intro x y hxy
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    apply Ideal.Quotient.eq.mpr
    change incl (a - b) ∈ P
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hxy
  refine ⟨hinj, ?_⟩
  refine withRingHomAlg ι.toRingHom fun halg => ?_
  set p := MvPolynomial.finSuccEquiv k m g
  let q : Polynomial (MvPolynomial (Fin m) k ⧸ P') :=
    p.map (Ideal.Quotient.mk P')
  have hq_monic : q.Monic := hmonic.map _
  have hX0_eval : Polynomial.eval₂ ι.toRingHom (Ideal.Quotient.mk P (MvPolynomial.X 0)) q = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : ∀ r : Polynomial (MvPolynomial (Fin m) k),
        Polynomial.eval₂ (ι.toRingHom.comp (Ideal.Quotient.mk P'))
          (Ideal.Quotient.mk P (MvPolynomial.X 0)) r =
        Ideal.Quotient.mk P ((MvPolynomial.finSuccEquiv k m).symm r) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ => rw [Polynomial.eval₂_add, map_add, map_add, h₁, h₂]
      | monomial d a =>
        have hsymm_C : (MvPolynomial.finSuccEquiv k m).symm (Polynomial.C a) = incl a :=
          (MvPolynomial.finSuccEquiv k m).injective (by
            rw [AlgEquiv.apply_symm_apply]; exact (finSuccEquiv_rename_succ a).symm)
        have hsymm_X : (MvPolynomial.finSuccEquiv k m).symm Polynomial.X = MvPolynomial.X 0 :=
          (MvPolynomial.finSuccEquiv k m).injective (by
            rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero])
        rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, hsymm_C, hsymm_X, map_mul, map_pow]
        rfl
    rw [hcomp p, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hgP
  have hX0_int : IsIntegral (MvPolynomial (Fin m) k ⧸ P')
      (Ideal.Quotient.mk P (MvPolynomial.X 0)) :=
    ⟨q, hq_monic, by rw [halg]; exact hX0_eval⟩
  intro z
  rcases Ideal.Quotient.mk_surjective z with ⟨F, rfl⟩
  rw [← halg]
  change IsIntegral (MvPolynomial (Fin m) k ⧸ P') (Ideal.Quotient.mk P F)
  induction F using MvPolynomial.induction_on with
  | C a =>
    have heq : Ideal.Quotient.mk P (MvPolynomial.C a) =
        ι (Ideal.Quotient.mk P' (MvPolynomial.C a)) := by
      change _ = Ideal.Quotient.mk P (incl (MvPolynomial.C a))
      simp [incl]
    rw [heq]; change IsIntegral _ (ι.toRingHom _); rw [← halg]; exact isIntegral_algebraMap
  | add F₁ F₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | mul_X F₁ i h₁ =>
    rw [map_mul]
    refine h₁.mul ?_
    refine Fin.cases hX0_int (fun j => ?_) i
    have heq : Ideal.Quotient.mk P (MvPolynomial.X j.succ) =
        ι (Ideal.Quotient.mk P' (MvPolynomial.X j)) := by
      change _ = Ideal.Quotient.mk P (incl (MvPolynomial.X j))
      simp [incl]
    rw [heq]; change IsIntegral _ (ι.toRingHom _); rw [← halg]; exact isIntegral_algebraMap

/-- **Graded Linear Noether Normalization** over any infinite field `k`: for every homogeneous
prime ideal `P ⊂ k[X_0, ..., X_{m-1}]`, there exist `r ≤ m` and linear homogeneous forms
`L_0, ..., L_{r-1}` such that `k[Y_0, ..., Y_{r-1}] → k[X_0, ..., X_{m-1}] ⧸ P` (`Y_i ↦ L_i + P`)
is injective and integral (and hence `ringKrullDim (k[X] ⧸ P) = r`). -/
private lemma graded_linear_noether_normalization {k : Type*} [Field k] [Infinite k] :
    ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) k)),
      P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) →
      P.IsPrime →
      ∃ (r : ℕ) (L : Fin r → MvPolynomial (Fin m) k),
        r ≤ m ∧
        (∀ i : Fin r, (L i).IsHomogeneous 1) ∧
        Function.Injective ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)) ∧
        ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)).toRingHom.IsIntegral := by
  intro m
  induction m with
  | zero =>
    intro P _ hPp
    refine ⟨0, Fin.elim0, le_rfl, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro f₁ f₂ heq
      rw [MvPolynomial.eq_C_of_isEmpty f₁, MvPolynomial.eq_C_of_isEmpty f₂] at heq ⊢
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at heq
      have hmem : MvPolynomial.C (MvPolynomial.coeff 0 f₁ -
          MvPolynomial.coeff 0 f₂) ∈ P := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp heq
      by_cases h0 : MvPolynomial.coeff 0 f₁ - MvPolynomial.coeff 0 f₂ = 0
      · rw [sub_eq_zero.mp h0]
      · exact (hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hmem
          ((IsUnit.mk0 _ h0).map MvPolynomial.C))).elim
    · intro z
      rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
      rw [MvPolynomial.eq_C_of_isEmpty f]
      let ψ0 := ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval Fin.elim0)).toRingHom
      have h0 : Ideal.Quotient.mk P (MvPolynomial.C (MvPolynomial.coeff 0 f)) =
          ψ0 (MvPolynomial.C (MvPolynomial.coeff 0 f)) := by
        change _ = Ideal.Quotient.mk P (MvPolynomial.aeval Fin.elim0 _)
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [h0]; exact RingHom.isIntegralElem_map (f := ψ0)
  | succ m ih =>
    intro P hPh hPp
    by_cases hbot : P = ⊥
    · subst hbot
      refine ⟨m + 1, MvPolynomial.X, le_rfl, MvPolynomial.isHomogeneous_X k, ?_, ?_⟩
      · intro f₁ f₂ heq
        have haev : ∀ f : MvPolynomial (Fin (m + 1)) k,
            MvPolynomial.aeval (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k) f =
              f := MvPolynomial.aeval_X_left_apply
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, haev] at heq
        exact sub_eq_zero.mp (Ideal.Quotient.eq.mp heq)
      · intro z
        rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩
        let ψ1 := ((Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial (Fin (m + 1)) k))).comp
          (MvPolynomial.aeval MvPolynomial.X)).toRingHom
        have h1 : Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin (m + 1)) k)) f = ψ1 f :=
          congrArg (Ideal.Quotient.mk ⊥) (MvPolynomial.aeval_X_left_apply f).symm
        rw [h1]; exact RingHom.isIntegralElem_map (f := ψ1)
    · rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨f₀, hf₀P, hf₀_ne⟩
      have hs : 1 ≤ f₀.totalDegree := by
        by_contra h0
        have hd0 : f₀.totalDegree = 0 := by omega
        have hfc : f₀ = MvPolynomial.C (MvPolynomial.coeff 0 f₀) := by
          ext α; rw [MvPolynomial.coeff_C]
          by_cases hα : α = 0
          · simp [hα]
          · rw [if_neg (Ne.symm hα)]
            by_contra hne
            rcases Finsupp.ne_iff.mp hα with ⟨i, hi⟩
            exact hi ((MvPolynomial.totalDegree_eq_zero_iff (p := f₀)).mp hd0 α
              (MvPolynomial.mem_support_iff.mpr hne) i)
        have hc0 : MvPolynomial.coeff 0 f₀ ≠ 0 := fun h => hf₀_ne (by rw [hfc, h, map_zero])
        exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hf₀P
          (hfc ▸ (IsUnit.mk0 _ hc0).map MvPolynomial.C))
      rcases exists_linear_shear_monic hs with ⟨τ, u, _, hτ_hom, hτs_hom, hmon, _⟩
      let P₁ : Ideal (MvPolynomial (Fin (m + 1)) k) := P.map τ.toRingHom
      have hP₁p : P₁.IsPrime :=
        Ideal.map_isPrime_of_equiv τ.toRingEquiv
      have hP₁h : P₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) := by
        intro d G hG
        rcases (Ideal.mem_map_iff_of_surjective _ τ.surjective).mp hG with ⟨F, hFP, rfl⟩
        have hFsum : F = ∑ i ∈ Finset.range (F.totalDegree + 1),
            MvPolynomial.homogeneousComponent i F := by
          simpa using (MvPolynomial.sum_homogeneousComponent F).symm
        have hτsum : τ F = ∑ i ∈ Finset.range (F.totalDegree + 1),
            τ (MvPolynomial.homogeneousComponent i F) := by
          conv_lhs => rw [hFsum]; exact map_sum τ _ _
        have hdec : (DirectSum.decompose
            (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (τ F) d :
            MvPolynomial (Fin (m + 1)) k) =
            MvPolynomial.homogeneousComponent d (τ F) :=
          MvPolynomial.decomposition.decompose'_apply (τ F) d
        rw [hdec, hτsum, map_sum]
        refine Ideal.sum_mem _ fun i _ => ?_
        have hhi : (τ (MvPolynomial.homogeneousComponent i F)).IsHomogeneous i :=
          isHomogeneous_algHom τ.toAlgHom
            (MvPolynomial.homogeneousComponent_isHomogeneous i F) hτ_hom
        rw [MvPolynomial.homogeneousComponent_of_mem hhi]
        split_ifs
        · exact Ideal.mem_map_of_mem _ (MvPolynomial.homogeneousComponent_mem_of_mem hPh hFP i)
        · exact Ideal.zero_mem _
      have hgP₁ : MvPolynomial.C u * τ f₀ ∈ P₁ :=
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hf₀P)
      let incl : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
        MvPolynomial.rename Fin.succ
      let P' : Ideal (MvPolynomial (Fin m) k) := P₁.comap incl.toRingHom
      have hP'p : P'.IsPrime := hP₁p.comap incl.toRingHom
      have hP'h : P'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) := by
        intro d G hG
        have hGi : incl G ∈ P₁ := hG
        have hmem := MvPolynomial.homogeneousComponent_mem_of_mem hP₁h hGi d
        rw [← MvPolynomial.rename_homogeneousComponent (φ := Fin.succ) d G] at hmem
        have hdec : (DirectSum.decompose
            (MvPolynomial.homogeneousSubmodule (Fin m) k) G d : MvPolynomial (Fin m) k) =
            MvPolynomial.homogeneousComponent d G :=
          MvPolynomial.decomposition.decompose'_apply G d
        change incl _ ∈ P₁; rwa [hdec]
      rcases integral_of_monic_finSuccEquiv_mem P₁ hgP₁ hmon with ⟨hι_inj, hι_int⟩
      let ι : (MvPolynomial (Fin m) k ⧸ P') →ₐ[k] (MvPolynomial (Fin (m + 1)) k ⧸ P₁) :=
        Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ k P₁).comp incl) fun _ ha =>
          Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rcases ih P' hP'h hP'p with ⟨r, L', hrm, hL'h, hφ'_inj, hφ'_int⟩
      let L : Fin r → MvPolynomial (Fin (m + 1)) k := fun j => τ.symm (incl (L' j))
      have hLh : ∀ j : Fin r, (L j).IsHomogeneous 1 := fun j => by
        have h1 : (incl (L' j)).IsHomogeneous 1 := (hL'h j).rename_isHomogeneous
        exact isHomogeneous_algHom τ.symm.toAlgHom h1 hτs_hom
      let qτ : (MvPolynomial (Fin (m + 1)) k ⧸ P₁) ≃ₐ[k] (MvPolynomial (Fin (m + 1)) k ⧸ P) :=
        AlgEquiv.ofAlgHom
          (Ideal.Quotient.liftₐ P₁ ((Ideal.Quotient.mkₐ k P).comp τ.symm.toAlgHom) fun a ha => by
            rcases (Ideal.mem_map_iff_of_surjective _ τ.surjective).mp ha with ⟨b, hb, rfl⟩
            simp [Ideal.Quotient.eq_zero_iff_mem.mpr hb])
          (Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ k P₁).comp τ.toAlgHom) fun a ha =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
          (AlgHom.ext fun x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
            change Ideal.Quotient.mk P (τ.symm (τ a)) = Ideal.Quotient.mk P a
            rw [AlgEquiv.symm_apply_apply])
          (AlgHom.ext fun x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
            change Ideal.Quotient.mk P₁ (τ (τ.symm a)) = Ideal.Quotient.mk P₁ a
            rw [AlgEquiv.apply_symm_apply])
      let φ' : MvPolynomial (Fin r) k →ₐ[k] (MvPolynomial (Fin m) k ⧸ P') :=
        (Ideal.Quotient.mkₐ k P').comp (MvPolynomial.aeval L')
      have hcomp_eq : (Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L) =
          qτ.toAlgHom.comp (ι.comp φ') :=
        MvPolynomial.algHom_ext fun j => by
          simp only [φ', ι, qτ, L, AlgHom.comp_apply, MvPolynomial.aeval_X,
            Ideal.Quotient.mkₐ_eq_mk]
          rfl
      refine ⟨r, L, by omega, hLh, ?_, ?_⟩
      · rw [hcomp_eq]
        exact qτ.injective.comp (hι_inj.comp hφ'_inj)
      · rw [hcomp_eq]
        have h12 : (ι.comp φ').toRingHom.IsIntegral :=
          RingHom.IsIntegral.trans φ'.toRingHom ι.toRingHom hφ'_int hι_int
        have hq : qτ.toAlgHom.toRingHom.IsIntegral :=
          RingHom.isIntegral_of_surjective _ qτ.surjective
        exact RingHom.IsIntegral.trans (ι.comp φ').toRingHom qτ.toAlgHom.toRingHom h12 hq

/-- Every homogeneous prime `P ⊂ k[X_0, ..., X_{m-1}]` has finite natural Krull dimension
`ringKrullDim (k[X] ⧸ P) = r` equal to the number of variables of its Graded Linear Noether
Normalization. -/
private lemma ringKrullDim_quotient_noether {k : Type*} [Field k] [Infinite k] {m r : ℕ}
    {P : Ideal (MvPolynomial (Fin m) k)} (hPp : P.IsPrime)
    {L : Fin r → MvPolynomial (Fin m) k}
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)))
    (hint : ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)).toRingHom.IsIntegral) :
    ringKrullDim (MvPolynomial (Fin m) k ⧸ P) = (r : WithBot ℕ∞) := by
  have : IsDomain (MvPolynomial (Fin m) k ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hPp
  rw [ringKrullDim_eq_of_algHom_isIntegral _ hinj hint, ringKrullDim_mvPolynomial_fin]

/-- Strict inclusion `P < Q` of primes in a domain quotient strictly drops finite Krull dimension:
for any `P < Q` homogeneous primes, `ringKrullDim (S ⧸ Q) < ringKrullDim (S ⧸ P)`. -/
private lemma ringKrullDim_quotient_strictAnti {k : Type*} [Field k] [Infinite k] {m rP rQ : ℕ}
    {P Q : Ideal (MvPolynomial (Fin m) k)} (hPQ : P < Q)
    (hdP : ringKrullDim (MvPolynomial (Fin m) k ⧸ P) = (rP : WithBot ℕ∞))
    (hdQ : ringKrullDim (MvPolynomial (Fin m) k ⧸ Q) = (rQ : WithBot ℕ∞))
    (hPp : P.IsPrime) (hQp : Q.IsPrime) : rQ < rP := by
  have hle : (rQ + 1 : ℕ) ≤ rP := by
    have hex : ∃ s : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k ⧸ Q)), s.length = rQ := by
      by_contra hall
      by_cases hr0 : rQ = 0
      · subst hr0
        have : IsDomain (MvPolynomial (Fin m) k ⧸ Q) :=
          (Ideal.Quotient.isDomain_iff_prime Q).mpr hQp
        let s0 : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k ⧸ Q)) :=
          { length := 0, toFun := (fun _ => ⟨⊥, Ideal.isPrime_bot⟩),
            step := (fun i => Fin.elim0 i) }
        exact hall ⟨s0, rfl⟩
      · have hlt : ringKrullDim (MvPolynomial (Fin m) k ⧸ Q) ≤ ((rQ - 1 : ℕ) : WithBot ℕ∞) := by
          refine iSup_le fun s => ?_
          have hne : s.length ≠ rQ := fun h => hall ⟨s, h⟩
          have hs_le : (s.length : WithBot ℕ∞) ≤ (rQ : WithBot ℕ∞) :=
            hdQ ▸ le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k ⧸ Q)) =>
              (t.length : WithBot ℕ∞)) s
          have hsn : s.length ≤ rQ := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hs_le)
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
        rw [hdQ] at hlt
        have hn : rQ ≤ rQ - 1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hlt)
        omega
    rcases hex with ⟨s, hlen⟩
    let liftQ : Fin (rQ + 1) → Ideal (MvPolynomial (Fin m) k) := fun i =>
      (s (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.comap (Ideal.Quotient.mk Q)
    have hlp : ∀ i, (liftQ i).IsPrime := fun i =>
      (s (Fin.cast (congrArg (· + 1) hlen.symm) i)).isPrime.comap _
    have hQl : ∀ i, Q ≤ liftQ i := fun i x hx => by
      simp only [liftQ, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        Submodule.zero_mem]
    let chain : Fin (rQ + 2) → PrimeSpectrum (MvPolynomial (Fin m) k ⧸ P) :=
      Fin.cons ⟨P.map (Ideal.Quotient.mk P), by
          rw [Ideal.map_quotient_self]
          have : IsDomain (MvPolynomial (Fin m) k ⧸ P) :=
            (Ideal.Quotient.isDomain_iff_prime P).mpr hPp
          exact Ideal.isPrime_bot⟩
        fun i => ⟨(liftQ i).map (Ideal.Quotient.mk P), by
          have := hlp i
          exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hPQ.le.trans (hQl i))⟩
    have hcomapP : ∀ (J : Ideal (MvPolynomial (Fin m) k)), P ≤ J →
        (J.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = J := fun J hJ => by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJ]
    let t : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k ⧸ P)) :=
      { length := rQ + 1
        toFun := chain
        step := fun i => Fin.cases (by
            have hPlt : P < liftQ (0 : Fin (rQ + 1)) := lt_of_lt_of_le hPQ (hQl 0)
            refine lt_of_le_of_ne (Ideal.map_mono hPlt.le) fun heq => hPlt.ne ?_
            rw [← hcomapP P le_rfl, ← hcomapP (liftQ (0 : Fin (rQ + 1))) hPlt.le, heq])
          (fun j => by
            have hstep : s ⟨j.val, by omega⟩ < s ⟨j.val + 1, by omega⟩ :=
              s.step ⟨j.val, by have := j.2; omega⟩
            have hlt_l : liftQ j.castSucc < liftQ j.succ := by
              refine lt_of_le_of_ne (Ideal.comap_mono hstep.le) fun heq => hstep.ne ?_
              have hmap := congrArg (Ideal.map (Ideal.Quotient.mk Q)) heq
              rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
                Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
              exact PrimeSpectrum.ext hmap
            refine lt_of_le_of_ne (Ideal.map_mono hlt_l.le) fun heq => hlt_l.ne ?_
            rw [← hcomapP _ (hPQ.le.trans (hQl j.castSucc)),
              ← hcomapP _ (hPQ.le.trans (hQl j.succ)), heq]) i }
    have htle : ((rQ + 1 : ℕ) : WithBot ℕ∞) ≤ (rP : WithBot ℕ∞) :=
      hdP ▸ le_iSup (fun u : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) k ⧸ P)) =>
        (u.length : WithBot ℕ∞)) t
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp htle)
  omega

/-- For any nonzero non-unit `h ∈ k[Y_0, ..., Y_d]` over an infinite field `k`,
`ringKrullDim (k[Y_0, ..., Y_d] ⧸ Ideal.span {h}) = d`. -/
private lemma ringKrullDim_quotient_span_singleton {k : Type*} [Field k] [Infinite k] {d : ℕ}
    {h : MvPolynomial (Fin (d + 1)) k} (h_irr : Irreducible h) :
    ringKrullDim (MvPolynomial (Fin (d + 1)) k ⧸ Ideal.span {h}) = (d : WithBot ℕ∞) := by
  have hs : 1 ≤ h.totalDegree := totalDegree_pos_of_irreducible h_irr
  rcases exists_linear_shear_monic hs with ⟨τ, u, hu, _, _, hmon, hdeg⟩
  set g := MvPolynomial.C u * τ h
  let P₁ : Ideal (MvPolynomial (Fin (d + 1)) k) := Ideal.span {g}
  have hmap : (Ideal.span ({h} : Set (MvPolynomial (Fin (d + 1)) k))).map τ.toRingHom = P₁ := by
    rw [Ideal.map_span, Set.image_singleton]
    apply le_antisymm
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have : τ h = MvPolynomial.C u⁻¹ * g := by
        simp only [g, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      change τ h ∈ P₁
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
  have hP_prime : (Ideal.span ({h} : Set (MvPolynomial (Fin (d + 1)) k))).IsPrime :=
    Ideal.span_singleton_prime h_irr.ne_zero |>.mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h_irr)
  have hP₁_prime : P₁.IsPrime := hmap ▸ Ideal.map_isPrime_of_equiv τ.toRingEquiv
  have : IsDomain (MvPolynomial (Fin (d + 1)) k ⧸ P₁) :=
    (Ideal.Quotient.isDomain_iff_prime P₁).mpr hP₁_prime
  let incl : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
    MvPolynomial.rename Fin.succ
  have hcomap_bot : P₁.comap incl.toRingHom = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    change incl a ∈ Ideal.span {g} at ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, hq⟩
    by_contra ha_ne
    have hfe := congrArg (MvPolynomial.finSuccEquiv k d) hq
    rw [map_mul, show MvPolynomial.finSuccEquiv k d (incl a) = Polynomial.C a from
      finSuccEquiv_rename_succ a] at hfe
    have hq_ne : MvPolynomial.finSuccEquiv k d q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfe
      exact ha_ne (Polynomial.C_injective (hfe.trans Polynomial.C_0.symm))
    have hnd := congrArg Polynomial.natDegree hfe
    rw [Polynomial.natDegree_C, hmon.natDegree_mul' hq_ne, hdeg] at hnd
    omega
  rcases integral_of_monic_finSuccEquiv_mem P₁ (Ideal.subset_span rfl) hmon with ⟨hι_inj, hι_int⟩
  let P' : Ideal (MvPolynomial (Fin d) k) := P₁.comap incl.toRingHom
  let ι : (MvPolynomial (Fin d) k ⧸ P') →ₐ[k] (MvPolynomial (Fin (d + 1)) k ⧸ P₁) :=
    Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ k P₁).comp incl) fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hdim₁ : ringKrullDim (MvPolynomial (Fin (d + 1)) k ⧸ P₁) = (d : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_algHom_isIntegral ι hι_inj hι_int, show P' = ⊥ from hcomap_bot,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mvPolynomial_fin]
  let qeq : (MvPolynomial (Fin (d + 1)) k ⧸ Ideal.span {h}) ≃+*
      (MvPolynomial (Fin (d + 1)) k ⧸ P₁) :=
    RingEquiv.ofBijective
      (Ideal.Quotient.lift (Ideal.span {h}) ((Ideal.Quotient.mk P₁).comp τ.toRingHom)
        fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap ▸ Ideal.mem_map_of_mem _ ha))
      ⟨fun x y hxy => by
          rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
          rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
          apply Ideal.Quotient.eq.mpr
          have hm : τ (a - b) ∈ (Ideal.span {h}).map τ.toRingHom := by
            rw [hmap, map_sub]; exact Ideal.Quotient.eq.mp hxy
          rcases (Ideal.mem_map_iff_of_surjective _ τ.surjective).mp hm with ⟨c, hc, hce⟩
          exact τ.injective hce ▸ hc,
        fun y => by
          rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
          exact ⟨Ideal.Quotient.mk _ (τ.symm b), by simp⟩⟩
  rw [ringKrullDim_eq_of_ringEquiv qeq, hdim₁]

/-- **Unmixedness of minimal primes of a homogeneous hypersurface slice** of a homogeneous prime
`P ⊂ k[X_0, ..., X_{m-1}]` with `ringKrullDim (S ⧸ P) = d + 1`: every
`Q ∈ (P ⊔ Ideal.span {G}).minimalPrimes` (`G ∉ P`, `G` homogeneous of degree `e ≥ 1`) is
homogeneous and satisfies `ringKrullDim (S ⧸ Q) = d`. -/
private lemma minimalPrimes_homogeneous_hypersurface_unmixed {k : Type*} [Field k] [Infinite k]
    {m d e : ℕ} {P : Ideal (MvPolynomial (Fin m) k)}
    (hPh : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    (hPp : P.IsPrime)
    (hdP : ringKrullDim (MvPolynomial (Fin m) k ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞))
    {G : MvPolynomial (Fin m) k} (hGh : G.IsHomogeneous e) (_he : 1 ≤ e) (hGP : G ∉ P)
    {Q : Ideal (MvPolynomial (Fin m) k)} (hQ : Q ∈ (P ⊔ Ideal.span {G}).minimalPrimes) :
    Q.IsPrime ∧
    Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) ∧
    ringKrullDim (MvPolynomial (Fin m) k ⧸ Q) = (d : WithBot ℕ∞) := by
  have hQp : Q.IsPrime := hQ.1.1
  have hIh : (P ⊔ Ideal.span {G}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) :=
    hPh.sup (Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _
        (by rintro _ rfl; exact ⟨e, hGh⟩))
  have hQh : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) := by
    let Qc := Q.homogeneousCore (MvPolynomial.homogeneousSubmodule (Fin m) k)
    have hQc_p : Qc.toIdeal.IsPrime := hQp.homogeneousCore
    have hle1 : P ⊔ Ideal.span {G} ≤ Qc.toIdeal := by
      rw [← hIh.toIdeal_homogeneousCore_eq_self]
      exact Ideal.homogeneousCore_mono _ hQ.1.2
    have hle2 : Qc.toIdeal ≤ Q := Q.toIdeal_homogeneousCore_le _
    have heq : Qc.toIdeal = Q := le_antisymm hle2 (hQ.2 ⟨hQc_p, hle1⟩ hle2)
    rw [← heq]; exact Qc.isHomogeneous
  refine ⟨hQp, hQh, ?_⟩
  rcases graded_linear_noether_normalization m P hPh hPp with ⟨r, L, _, _, hinj, hint⟩
  have hdim_r := ringKrullDim_quotient_noether hPp hinj hint
  have hrd : r = d + 1 := by
    rw [hdP] at hdim_r
    exact Nat.cast_injective (WithBot.coe_injective hdim_r.symm)
  subst hrd
  set A := MvPolynomial (Fin (d + 1)) k
  set B := MvPolynomial (Fin m) k ⧸ P
  have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime P).mpr hPp
  let φ : A →ₐ[k] B := (Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)
  refine withRingHomAlg φ.toRingHom fun halg => ?_
  have : Algebra.IsIntegral A B := ⟨fun x => by
    change RingHom.IsIntegralElem (algebraMap A B) x; rw [halg]; exact hint x⟩
  have hinj' : Function.Injective (algebraMap A B) := by rw [halg]; exact hinj
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj'
  have : IsIntegrallyClosed A := ufd_isIntegrallyClosed A
  have : Algebra.HasGoingDown A B := inferInstance
  let qB : Ideal B := Q.map (Ideal.Quotient.mk P)
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hqB_p : qB.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ)
  have hqB_ht : qB.height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hQ
  have hqB_ne : qB ≠ ⊥ := by
    intro hbot
    have hGQ : G ∈ Q := hQ.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hmk : Ideal.Quotient.mk P G ∈ qB := Ideal.mem_map_of_mem _ hGQ
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk
    exact hGP hmk
  let pA : Ideal A := qB.under A
  have hpA_p : pA.IsPrime := inferInstance
  have hpA_ne : pA ≠ ⊥ := Ideal.under_ne_bot A hqB_ne
  have hht_eq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown pA qB
  have hpA_le1 : pA.height ≤ 1 := (le_self_add.trans hht_eq.symm.le).trans hqB_ht
  have hpA_ht1 : pA.height = 1 := by
    refine le_antisymm hpA_le1 ?_
    by_contra hlt
    have h0 : pA.height = 0 := by
      cases hh : pA.height with
      | top => rw [hh] at hpA_le1; exact absurd hpA_le1 (by simp)
      | coe t =>
        rw [hh] at hlt
        have ht0 : t = 0 := by
          have : ¬ (1 ≤ t) := fun h1 => hlt (ENat.natCast_le_natCast.mpr h1)
          omega
        simp [ht0]
    exact hpA_ne (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  have : pA.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hpA_ht1
  let h : A := Submodule.IsPrincipal.generator pA
  have hpA_span : pA = Ideal.span {h} := (Submodule.IsPrincipal.span_singleton_generator pA).symm
  have hh_ne : h ≠ 0 := fun h0 => hpA_ne (by rw [hpA_span, h0, Set.singleton_zero, Ideal.span_zero])
  have hh_irr : Irreducible h := by
    have hpr : Prime h := (Ideal.span_singleton_prime hh_ne).mp (hpA_span ▸ hpA_p)
    exact hpr.irreducible
  have : IsDomain (B ⧸ qB) := (Ideal.Quotient.isDomain_iff_prime qB).mpr hqB_p
  have hfaith : FaithfulSMul (A ⧸ pA) (B ⧸ qB) := inferInstance
  have hinj_q : Function.Injective (algebraMap (A ⧸ pA) (B ⧸ qB)) :=
    (faithfulSMul_iff_algebraMap_injective (A ⧸ pA) (B ⧸ qB)).mp hfaith
  have hdim_qB : ringKrullDim (B ⧸ qB) = (d : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_isIntegral_of_injective (A := A ⧸ pA) (B := B ⧸ qB) hinj_q,
      hpA_span, ringKrullDim_quotient_span_singleton hh_irr]
  let dquot : (B ⧸ qB) ≃+* (MvPolynomial (Fin m) k ⧸ Q) :=
    RingEquiv.ofBijective
      (Ideal.Quotient.lift qB
        (Ideal.Quotient.lift P (Ideal.Quotient.mk Q)
          fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hPQ ha))
        fun x hx => by
          rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx with
            ⟨a, ha, rfl⟩
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      ⟨fun x y hxy => by
          rcases Ideal.Quotient.mk_surjective x with ⟨x', rfl⟩
          rcases Ideal.Quotient.mk_surjective y with ⟨y', rfl⟩
          rcases Ideal.Quotient.mk_surjective x' with ⟨a, rfl⟩
          rcases Ideal.Quotient.mk_surjective y' with ⟨b, rfl⟩
          apply Ideal.Quotient.eq.mpr
          rw [← map_sub]
          exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hxy),
        fun z => by
          rcases Ideal.Quotient.mk_surjective z with ⟨a, rfl⟩
          exact ⟨Ideal.Quotient.mk qB (Ideal.Quotient.mk P a), rfl⟩⟩
  have hdeq : ringKrullDim (B ⧸ qB) = ringKrullDim (MvPolynomial (Fin m) k ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv dquot
  rw [← hdeq, hdim_qB]

/-- Exact projective-cone Krull dimension: for any homogeneous prime `P ⊂ k[X_0, ..., X_n]` with
`X_0 ∉ P` and `ringKrullDim (k[X_0, ..., X_{n-1}] ⧸ dehomIdeal P) = d`,
`ringKrullDim (k[X_0, ..., X_n] ⧸ P) = d + 1`. -/
private lemma ringKrullDim_quotient_homogPrime_eq_succ {k : Type*} [Field k] [Infinite k]
    {n d : ℕ} {P : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (hPh : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (hPp : P.IsPrime) (hX0 : MvPolynomial.X 0 ∉ P)
    (hd : ringKrullDim (MvPolynomial (Fin n) k ⧸ dehomIdeal P) = (d : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  rcases homogIdeal_dehomIdeal hPh hPp hX0 with ⟨hP_eq, hqp⟩
  rcases graded_linear_noether_normalization (n + 1) P hPh hPp with ⟨r, L, _, _, hinj, hint⟩
  have hdimP : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ P) = (r : WithBot ℕ∞) :=
    ringKrullDim_quotient_noether hPp hinj hint
  suffices h : r = d + 1 by rw [h] at hdimP; exact hdimP
  apply le_antisymm
  · -- Upper bound `r ≤ d + 1`: pick a length-`r` prime chain over `P` avoiding `X 0` and lift via
    -- `conePolyMap` to `(k[X_0, ..., X_{n-1}] ⧸ dehomIdeal P)[T]`, which has Krull dim `d + 1`.
    set A := MvPolynomial (Fin r) k
    set B := MvPolynomial (Fin (n + 1)) k ⧸ P
    have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime P).mpr hPp
    let φ : A →ₐ[k] B := (Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)
    refine withRingHomAlg φ.toRingHom fun halg => ?_
    have : Algebra.IsIntegral A B := ⟨fun x => by
      change RingHom.IsIntegralElem (algebraMap A B) x; rw [halg]; exact hint x⟩
    have hinj' : Function.Injective (algebraMap A B) := by rw [halg]; exact hinj
    have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj'
    let x0 : B := Ideal.Quotient.mk P (MvPolynomial.X 0)
    have hx0_ne : x0 ≠ 0 := fun h => hX0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
    -- Extract a nonzero `g0 ∈ A` dividing `x0` in `B` (`φ g0 ∈ Ideal.span {x0}`).
    have hex_g0 : ∃ g0 : A, g0 ≠ 0 ∧ φ g0 ∈ Ideal.span ({x0} : Set B) := by
      rcases (Algebra.IsIntegral.isIntegral x0 : IsIntegral A x0) with ⟨p, hpm, hpev⟩
      have hmin : ∀ (m : ℕ) (p : Polynomial A), p.natDegree = m → p.Monic →
          Polynomial.eval₂ φ.toRingHom x0 p = 0 →
          ∃ g0 : A, g0 ≠ 0 ∧ φ g0 ∈ Ideal.span ({x0} : Set B) := by
        intro m
        induction m with
        | zero =>
          intro p hdm hpm hpev
          rw [Polynomial.eq_one_of_monic_natDegree_zero hpm hdm, Polynomial.eval₂_one] at hpev
          exact (one_ne_zero hpev).elim
        | succ m ih =>
          intro p hdm hpm hpev
          by_cases hc0 : p.coeff 0 = 0
          · let p₁ : Polynomial A := p.divX
            have hp_eq : p = Polynomial.X * p₁ := by
              have h := Polynomial.X_mul_divX_add p
              rw [hc0, map_zero, add_zero] at h
              exact h.symm
            have hpev₁ : Polynomial.eval₂ φ.toRingHom x0 p₁ = 0 := by
              rw [hp_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hpev
              exact (mul_eq_zero.mp hpev).resolve_left hx0_ne
            have hdeg₁ : p₁.natDegree = m := by
              dsimp only [p₁]
              rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hdm]; omega
            have hmon₁ : p₁.Monic := by
              rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg₁, Polynomial.coeff_divX,
                show m + 1 = p.natDegree from hdm.symm]
              exact hpm.leadingCoeff
            exact ih p₁ hdeg₁ hmon₁ hpev₁
          · refine ⟨p.coeff 0, hc0, ?_⟩
            have h := hpev
            rw [← Polynomial.X_mul_divX_add p, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              Polynomial.eval₂_X, Polynomial.eval₂_C] at h
            have hfg : φ (p.coeff 0) = x0 * (-Polynomial.eval₂ φ.toRingHom x0 p.divX) := by
              change φ.toRingHom (p.coeff 0) = _; linear_combination h
            rw [hfg]
            exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      exact hmin p.natDegree p rfl hpm (by rwa [← halg])
    rcases hex_g0 with ⟨g0, hg0_ne, hg0_dvd⟩
    have hex_c : ∃ c : Fin r → k, MvPolynomial.eval c g0 ≠ 0 := by
      by_contra hall
      have hm : g0 ∈ MvPolynomial.vanishingIdeal k (Set.univ : Set (Fin r → k)) := by
        rw [mem_vanishingIdeal_iff']
        exact fun c _ => not_not.mp fun hne => hall ⟨c, hne⟩
      rw [vanishingIdeal_univ_eq_bot] at hm
      exact hg0_ne hm
    rcases hex_c with ⟨c, hc⟩
    -- Build strict chain `pA 0 < pA 1 < ... < pA r` in `A` with `g0 ∉ pA r`.
    let pA : Fin (r + 1) → Ideal A := fun s =>
      Ideal.span {f : A | ∃ i : Fin r, i.val < s.val ∧ f = MvPolynomial.X i - MvPolynomial.C (c i)}
    have hpA_ker : ∀ s : Fin (r + 1), pA s = RingHom.ker
        (MvPolynomial.aeval (fun i : Fin r =>
          if i.val < s.val then MvPolynomial.C (c i)
          else MvPolynomial.X i) : A →ₐ[k] A).toRingHom := by
      intro s
      let πs : A →ₐ[k] A := MvPolynomial.aeval fun i : Fin r =>
        if i.val < s.val then MvPolynomial.C (c i) else MvPolynomial.X i
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, his, rfl⟩
        change πs (MvPolynomial.X i - MvPolynomial.C (c i)) = 0
        rw [map_sub, MvPolynomial.aeval_X, if_pos his, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, sub_self]
      · intro f hf
        have hmod : ∀ g : A, g - πs g ∈ pA s := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a => dsimp only [πs]; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
              sub_self]; exact Ideal.zero_mem _
          | add g₁ g₂ h₁ h₂ =>
            rw [show g₁ + g₂ - πs (g₁ + g₂) = (g₁ - πs g₁) + (g₂ - πs g₂) by
              simp only [map_add]; ring]
            exact Ideal.add_mem _ h₁ h₂
          | mul_X g₁ i h₁ =>
            have hXi : MvPolynomial.X i - πs (MvPolynomial.X i) ∈ pA s := by
              have hπX : πs (MvPolynomial.X i) =
                  if i.val < s.val then MvPolynomial.C (c i) else MvPolynomial.X i :=
                MvPolynomial.aeval_X _ i
              rw [hπX]
              split_ifs with his
              · exact Ideal.subset_span ⟨i, his, rfl⟩
              · rw [sub_self]; exact Ideal.zero_mem _
            rw [show g₁ * MvPolynomial.X i - πs (g₁ * MvPolynomial.X i) =
              (g₁ - πs g₁) * MvPolynomial.X i +
                πs g₁ * (MvPolynomial.X i - πs (MvPolynomial.X i)) by
                simp only [map_mul]; ring]
            exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h₁) (Ideal.mul_mem_left _ _ hXi)
        have h0 : πs f = 0 := hf
        simpa [h0] using hmod f
    have hpA_prime : ∀ s : Fin (r + 1), (pA s).IsPrime := fun s => by
      rw [hpA_ker s]; exact RingHom.ker_isPrime _
    have hpA_lt : ∀ i : Fin r, pA i.castSucc < pA i.succ := fun i => by
      refine lt_of_le_of_ne (Ideal.span_mono fun f ⟨j, hj, hf⟩ =>
        ⟨j, lt_trans hj (Nat.lt_succ_self i.val), hf⟩) fun heq => ?_
      have hmem : MvPolynomial.X i - MvPolynomial.C (c i) ∈ pA i.castSucc :=
        heq ▸ Ideal.subset_span ⟨i, by simp, rfl⟩
      rw [hpA_ker i.castSucc] at hmem
      change (MvPolynomial.aeval (fun j : Fin r =>
        if j.val < i.val then MvPolynomial.C (c j) else MvPolynomial.X j))
        (MvPolynomial.X i - MvPolynomial.C (c i)) = 0 at hmem
      simp only [map_sub, MvPolynomial.aeval_X, lt_irrefl, ↓reduceIte,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hmem
      have h1 := congrArg (MvPolynomial.eval (fun j => if j = i then c i + 1 else 0)) hmem
      simp at h1
    have hg0_not : g0 ∉ pA (Fin.last r) := fun hmem => by
      have hker : pA (Fin.last r) ≤ RingHom.ker (MvPolynomial.eval c) :=
        Ideal.span_le.mpr (by
          rintro _ ⟨i, _, rfl⟩; change MvPolynomial.eval c _ = 0; simp [map_sub])
      exact hc (hker hmem)
    -- Lift `pA` by Going-Up to `qB 0 < ... < qB r` in `B`.
    have hlift : ∀ (t : ℕ) (ht : t ≤ r),
        ∃ qB : Fin (t + 1) → PrimeSpectrum B,
          (∀ i : Fin (t + 1), (qB i).asIdeal.comap (algebraMap A B) = pA ⟨i.val, by omega⟩) ∧
          StrictMono qB := by
      intro t
      induction t with
      | zero =>
        intro ht
        let s0 : Fin (r + 1) := ⟨0, by omega⟩
        have : (pA s0).IsPrime := hpA_prime s0
        have hker0 : RingHom.ker (algebraMap A B) ≤ pA s0 :=
          ((RingHom.injective_iff_ker_eq_bot _).mp hinj').le.trans bot_le
        rcases Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
          (pA s0) hker0 with ⟨q₀, hq₀p, hq₀c⟩
        dsimp only [s0] at hq₀c
        exact ⟨fun _ => ⟨q₀, hq₀p⟩, fun i => by simp [Fin.eq_zero i, hq₀c],
          fun i j h => absurd (show i.val < j.val from h) (by omega)⟩
      | succ t iht =>
        intro ht
        rcases iht (by omega) with ⟨qB, hqc, hqsm⟩
        let st1 : Fin (r + 1) := ⟨t + 1, by omega⟩
        have : (pA st1).IsPrime := hpA_prime st1
        have hlt_p : pA ⟨t, by omega⟩ < pA st1 := hpA_lt ⟨t, by omega⟩
        have hle_c : (qB (Fin.last t)).asIdeal.comap (algebraMap A B) ≤ pA st1 := by
          rw [hqc (Fin.last t)]; exact hlt_p.le
        rcases Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := A) (S := B)
          (pA st1) (qB (Fin.last t)).asIdeal hle_c with ⟨qtop, hqtle, hqtp, hqtc⟩
        have hqtlt : qB (Fin.last t) < ⟨qtop, hqtp⟩ :=
          lt_of_le_of_ne hqtle fun heq => hlt_p.ne (by
            have h1 := hqc (Fin.last t); simp only [Fin.val_last] at h1
            rw [← h1, ← hqtc, heq])
        refine ⟨Fin.snoc qB ⟨qtop, hqtp⟩, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
          · dsimp only [st1] at hqtc; simp [hqtc]
          · simp [hqc j]
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last i₂))
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              by_cases hj : j₁ = Fin.last t
              · subst hj; exact hqtlt
              · exact (hqsm (lt_of_le_of_ne (Fin.le_last j₁) hj)).trans hqtlt
            · intro hlt
              simp only [Fin.snoc_castSucc]
              exact hqsm (Fin.castSucc_lt_castSucc_iff.mp hlt)
    rcases hlift r le_rfl with ⟨qB, hqc, hqsm⟩
    let Qs : Fin (r + 1) → Ideal (MvPolynomial (Fin (n + 1)) k) :=
      fun i => (qB i).asIdeal.comap (Ideal.Quotient.mk P)
    have hQs_p : ∀ i, (Qs i).IsPrime := fun i => (qB i).isPrime.comap _
    have hQs_P : ∀ i, P ≤ Qs i := fun i a ha => by
      change Ideal.Quotient.mk P a ∈ (qB i).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Submodule.zero_mem _
    have hQs_lt : ∀ i : Fin r, Qs i.castSucc < Qs i.succ := fun i => by
      have hstep := hqsm (Fin.castSucc_lt_succ (i := i))
      refine lt_of_le_of_ne (Ideal.comap_mono hstep.le) fun heq => hstep.ne ?_
      have hm := congrArg (Ideal.map (Ideal.Quotient.mk P)) heq
      rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hm
      exact PrimeSpectrum.ext hm
    have hQs_X0 : ∀ i, MvPolynomial.X 0 ∉ Qs i := fun i hmem => by
      have hle : Qs i ≤ Qs (Fin.last r) := by
        by_cases hi : i = Fin.last r
        · subst hi; exact le_rfl
        · exact Ideal.comap_mono (hqsm (lt_of_le_of_ne (Fin.le_last i) hi)).le
      have hx0_mem : x0 ∈ (qB (Fin.last r)).asIdeal := hle hmem
      have hφg : φ g0 ∈ (qB (Fin.last r)).asIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx0_mem) hg0_dvd
      have hg_mem : g0 ∈ (qB (Fin.last r)).asIdeal.comap (algebraMap A B) := by
        rw [Ideal.mem_comap, halg]; exact hφg
      rw [hqc (Fin.last r)] at hg_mem
      exact hg0_not hg_mem
    -- Every `h ∈ (MvPolynomial (Fin n) k)[X]` satisfies `X^M * h = conePolyMap H` for some `M, H`.
    have hcone_reach : ∀ h : Polynomial (MvPolynomial (Fin n) k),
        ∃ (M : ℕ) (H : MvPolynomial (Fin (n + 1)) k),
          Polynomial.X ^ M * h = conePolyMap k n H := by
      intro h
      let M : ℕ := (Finset.range (h.natDegree + 1)).sup fun j => (h.coeff j).totalDegree
      let H : MvPolynomial (Fin (n + 1)) k :=
        ∑ j ∈ Finset.range (h.natDegree + 1),
          MvPolynomial.X 0 ^ (M - (h.coeff j).totalDegree + j) * homogenizePoly (h.coeff j)
      refine ⟨M, H, ?_⟩
      dsimp only [H]
      rw [map_sum]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : (h.coeff j).totalDegree ≤ M :=
        Finset.le_sup (f := fun t => (h.coeff t).totalDegree) hj
      have hhom : (MvPolynomial.X 0 ^ (M - (h.coeff j).totalDegree + j) *
          homogenizePoly (h.coeff j)).IsHomogeneous (M + j) := by
        have := (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin (n + 1))
          (M - (h.coeff j).totalDegree + j)).mul (homogenizePoly_isHomogeneous (h.coeff j))
        rwa [show M - (h.coeff j).totalDegree + j + (h.coeff j).totalDegree = M + j by omega]
          at this
      rw [conePolyMap_of_isHomogeneous hhom, map_mul, map_pow,
        show dehomMap k n (MvPolynomial.X 0) = 1 by simp [dehomMap],
        one_pow, one_mul, dehomMap_homogenizePoly, pow_add]
      ring
    have hcone_X0 : conePolyMap k n (MvPolynomial.X 0) = Polynomial.X := by simp [conePolyMap]
    let tilde : Fin (r + 1) → Ideal (Polynomial (MvPolynomial (Fin n) k)) := fun i =>
      { carrier := {h | ∃ (M : ℕ) (H : MvPolynomial (Fin (n + 1)) k),
          H ∈ Qs i ∧ Polynomial.X ^ M * h = conePolyMap k n H}
        zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
        add_mem' := fun {h₁ h₂} ⟨M₁, H₁, hH₁, he₁⟩ ⟨M₂, H₂, hH₂, he₂⟩ =>
          ⟨max M₁ M₂,
            MvPolynomial.X 0 ^ (max M₁ M₂ - M₁) * H₁ + MvPolynomial.X 0 ^ (max M₁ M₂ - M₂) * H₂,
            Ideal.add_mem _ (Ideal.mul_mem_left _ _ hH₁) (Ideal.mul_mem_left _ _ hH₂), by
              rw [map_add, map_mul, map_mul, map_pow, map_pow, hcone_X0, ← he₁, ← he₂, mul_add,
                ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
                show max M₁ M₂ - M₁ + M₁ = max M₁ M₂ by omega,
                show max M₁ M₂ - M₂ + M₂ = max M₁ M₂ by omega]⟩
        smul_mem' := fun a {h} ⟨M, H, hH, he⟩ => by
          rcases hcone_reach a with ⟨Ma, Ha, hea⟩
          refine ⟨Ma + M, Ha * H, Ideal.mul_mem_left _ _ hH, ?_⟩
          change Polynomial.X ^ (Ma + M) * (a * h) = _
          rw [map_mul, ← hea, ← he, pow_add]; ring }
    have htilde_comap : ∀ i H, conePolyMap k n H ∈ tilde i ↔ H ∈ Qs i := by
      intro i H
      refine ⟨fun ⟨M, H', hH', he⟩ => ?_, fun hH => ⟨0, H, hH, by simp⟩⟩
      rw [← hcone_X0, ← map_pow, ← map_mul] at he
      have hm : MvPolynomial.X 0 ^ M * H ∈ Qs i := conePolyMap_injective k n he ▸ hH'
      exact ((hQs_p i).mem_or_mem hm).resolve_left
        fun hp => hQs_X0 i ((hQs_p i).mem_of_pow_mem _ hp)
    have htilde_prime : ∀ i, (tilde i).IsPrime := fun i => by
      refine ⟨fun htop => ?_, fun {h₁ h₂} ⟨M, H, hH, he⟩ => ?_⟩
      · have h1 : conePolyMap k n 1 ∈ tilde i := htop ▸ Submodule.mem_top
        exact (hQs_p i).ne_top (Ideal.eq_top_of_isUnit_mem _ ((htilde_comap i 1).mp h1) isUnit_one)
      · rcases hcone_reach h₁ with ⟨M₁, H₁, he₁⟩
        rcases hcone_reach h₂ with ⟨M₂, H₂, he₂⟩
        have heq : conePolyMap k n (H₁ * H₂ * MvPolynomial.X 0 ^ M) =
            conePolyMap k n (H * MvPolynomial.X 0 ^ (M₁ + M₂)) := by
          simp only [map_mul, map_pow, hcone_X0, ← he₁, ← he₂, ← he, pow_add]; ring
        have hm : H₁ * H₂ * MvPolynomial.X 0 ^ M ∈ Qs i :=
          conePolyMap_injective k n heq ▸ Ideal.mul_mem_right _ _ hH
        have hm12 : H₁ * H₂ ∈ Qs i := ((hQs_p i).mem_or_mem hm).resolve_right
          fun hp => hQs_X0 i ((hQs_p i).mem_of_pow_mem _ hp)
        rcases (hQs_p i).mem_or_mem hm12 with h1 | h2
        · exact Or.inl ⟨M₁, H₁, h1, he₁⟩
        · exact Or.inr ⟨M₂, H₂, h2, he₂⟩
    let πP : Polynomial (MvPolynomial (Fin n) k) →+*
        Polynomial (MvPolynomial (Fin n) k ⧸ dehomIdeal P) :=
      Polynomial.mapRingHom (Ideal.Quotient.mk (dehomIdeal P))
    have hπP_surj : Function.Surjective πP :=
      Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    have hker_le : ∀ i, RingHom.ker πP ≤ tilde i := by
      intro i h hh
      rw [Polynomial.as_sum_range_C_mul_X_pow h]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
      have hcj : h.coeff j ∈ dehomIdeal P := by
        have h0 := congrArg (fun q => Polynomial.coeff q j) hh
        simp only [πP, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hhomP : homogenizePoly (h.coeff j) ∈ P := by
        rw [← hP_eq, mem_homogIdeal_of_isHomogeneous (homogenizePoly_isHomogeneous _),
          dehomMap_homogenizePoly]
        exact hcj
      refine ⟨(h.coeff j).totalDegree, homogenizePoly (h.coeff j), hQs_P i hhomP, ?_⟩
      rw [conePolyMap_of_isHomogeneous (homogenizePoly_isHomogeneous _),
        dehomMap_homogenizePoly, mul_comm]
    let polyChain : LTSeries
        (PrimeSpectrum (Polynomial (MvPolynomial (Fin n) k ⧸ dehomIdeal P))) :=
      { length := r
        toFun := fun i => ⟨(tilde i).map πP, by
          have := htilde_prime i
          exact Ideal.map_isPrime_of_surjective hπP_surj (hker_le i)⟩
        step := fun i => by
          have hle : tilde i.castSucc ≤ tilde i.succ := fun h ⟨M, H, hH, he⟩ =>
            ⟨M, H, (hQs_lt i).le hH, he⟩
          have hlt : tilde i.castSucc < tilde i.succ := by
            refine lt_of_le_of_ne hle fun heq => (hQs_lt i).ne ?_
            ext H
            rw [← htilde_comap i.castSucc, ← htilde_comap i.succ, heq]
          have hcm : ∀ j, ((tilde j).map πP).comap πP = tilde j := fun j => by
            rw [Ideal.comap_map_of_surjective _ hπP_surj, ← RingHom.ker_eq_comap_bot,
              sup_eq_left.mpr (hker_le j)]
          refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
          rw [← hcm i.castSucc, ← hcm i.succ, heq] }
    have hdim_poly : ringKrullDim (Polynomial (MvPolynomial (Fin n) k ⧸ dehomIdeal P)) =
        ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Polynomial.ringKrullDim_of_isNoetherianRing, hd]
      rfl
    have hle_dim : (r : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
      hdim_poly ▸ le_iSup
        (fun s : LTSeries (PrimeSpectrum (Polynomial (MvPolynomial (Fin n) k ⧸ dehomIdeal P))) =>
          (s.length : WithBot ℕ∞)) polyChain
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle_dim)
  · -- Lower bound `d + 1 ≤ r`: lift a length-`d` chain in `S n ⧸ dehomIdeal P` via `homogIdeal`
    -- and append `irrelIdeal k (n + 1)`.
    have hex_s : ∃ s : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k ⧸ dehomIdeal P)),
        s.length = d := by
      by_contra hall
      by_cases hd0 : d = 0
      · subst hd0
        have : IsDomain (MvPolynomial (Fin n) k ⧸ dehomIdeal P) :=
          (Ideal.Quotient.isDomain_iff_prime _).mpr hqp
        let s0 : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k ⧸ dehomIdeal P)) :=
          { length := 0, toFun := (fun _ => ⟨⊥, Ideal.isPrime_bot⟩),
            step := (fun i => Fin.elim0 i) }
        exact hall ⟨s0, rfl⟩
      · have hle : ringKrullDim (MvPolynomial (Fin n) k ⧸ dehomIdeal P) ≤
            ((d - 1 : ℕ) : WithBot ℕ∞) := by
          refine iSup_le fun s => ?_
          have hne : s.length ≠ d := fun h => hall ⟨s, h⟩
          have hs_le : (s.length : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
            hd ▸ le_iSup
              (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k ⧸ dehomIdeal P)) =>
                (t.length : WithBot ℕ∞)) s
          have hsn : s.length ≤ d := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hs_le)
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
        rw [hd] at hle
        have := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)
        omega
    rcases hex_s with ⟨s, hlen⟩
    let qs : Fin (d + 1) → Ideal (MvPolynomial (Fin n) k) :=
      fun i => (s (Fin.cast (congrArg (· + 1) hlen.symm) i)).asIdeal.comap
        (Ideal.Quotient.mk (dehomIdeal P))
    have hqs_p : ∀ i, (qs i).IsPrime := fun i =>
      (s (Fin.cast (congrArg (· + 1) hlen.symm) i)).isPrime.comap _
    have hqs_le : ∀ i, P ≤ homogIdeal (qs i) := fun i => by
      rw [← hP_eq]
      refine Ideal.span_mono ?_
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨f, ?_, rfl⟩
      simp only [qs, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
        Submodule.zero_mem]
    have hirr := irrelIdeal_isHomogeneous_and_isPrime k (n + 1)
    have hPirr : P ≤ irrelIdeal k (n + 1) := homogeneous_le_irrelIdeal hPh hPp.ne_top
    let hs : Fin (d + 2) → Ideal (MvPolynomial (Fin (n + 1)) k) :=
      Fin.snoc (fun i => homogIdeal (qs i)) (irrelIdeal k (n + 1))
    have hhs_p : ∀ i, (hs i).IsPrime := fun i =>
      Fin.lastCases (by simpa [hs] using hirr.2)
        (fun j => by simpa [hs] using (homogIdeal_isPrime _ (hqs_p j)).1) i
    have hhs_P : ∀ i, P ≤ hs i := fun i =>
      Fin.lastCases (by simpa [hs] using hPirr) (fun j => by simpa [hs] using hqs_le j) i
    have hhs_lt : ∀ i : Fin (d + 1), hs i.castSucc < hs i.succ := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show hs (Fin.last d).castSucc = homogIdeal (qs (Fin.last d)) by simp [hs],
          show hs (Fin.last d).succ = irrelIdeal k (n + 1) by rw [Fin.succ_last]; simp [hs]]
        have h1 := homogIdeal_isPrime _ (hqs_p (Fin.last d))
        refine lt_of_le_of_ne
          (homogeneous_le_irrelIdeal (homogIdeal_isHomogeneous _) h1.1.ne_top)
          fun heq => h1.2 (heq.symm ▸ Ideal.subset_span ⟨0, rfl⟩)
      · have h1 : hs j.castSucc.castSucc = homogIdeal (qs j.castSucc) := by
          simp [hs]
        have h2 : hs j.castSucc.succ = homogIdeal (qs j.succ) := by
          dsimp only [hs]; rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        rw [h1, h2]
        have hstep : s ⟨j.val, by have := j.2; omega⟩ < s ⟨j.val + 1, by have := j.2; omega⟩ :=
          s.step ⟨j.val, by have := j.2; omega⟩
        have hqlt : qs j.castSucc < qs j.succ := by
          refine lt_of_le_of_ne (Ideal.comap_mono hstep.le) fun heq => hstep.ne ?_
          have hm := congrArg (Ideal.map (Ideal.Quotient.mk (dehomIdeal P))) heq
          rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hm
          exact PrimeSpectrum.ext hm
        refine lt_of_le_of_ne (Ideal.span_mono fun _ ⟨f, hf, hF⟩ => ⟨f, hqlt.le hf, hF⟩)
          fun heq => hqlt.ne ?_
        rw [← dehomIdeal_homogIdeal (qs j.castSucc), ← dehomIdeal_homogIdeal (qs j.succ), heq]
    have hcm : ∀ i, ((hs i).map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = hs i :=
      fun i => by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hhs_P i)]
    let lowChain : LTSeries (PrimeSpectrum (MvPolynomial (Fin (n + 1)) k ⧸ P)) :=
      { length := d + 1
        toFun := fun i => ⟨(hs i).map (Ideal.Quotient.mk P), by
          have := hhs_p i
          exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hhs_P i)⟩
        step := fun i =>
          lt_of_le_of_ne (Ideal.map_mono (hhs_lt i).le) fun heq => (hhs_lt i).ne
            (by rw [← hcm i.castSucc, ← hcm i.succ, heq]) }
    have hle_r : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
      hdimP ▸ le_iSup
        (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin (n + 1)) k ⧸ P)) =>
          (t.length : WithBot ℕ∞)) lowChain
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle_r)

/-! #### Binomial-basis polynomials, Hilbert-Serre theorem, and graded prime filtration -/

private noncomputable def binomPoly (r : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial r : ℚ)⁻¹) *
    ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma binomPoly_eval_nat (r t : ℕ) :
    (binomPoly r).eval (t : ℚ) = (Nat.choose t r : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hfac_ne : (Nat.factorial r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [inv_mul_eq_iff_eq_mul₀ hfac_ne, mul_comm]
  have hdesc : ∀ s t : ℕ,
      ∏ j ∈ Finset.range s, ((t : ℚ) - (j : ℚ)) = (Nat.choose t s : ℚ) * (Nat.factorial s : ℚ) := by
    intro s
    induction s with
    | zero => intro t; simp
    | succ s ih =>
      intro t
      rw [Finset.prod_range_succ, ih t]
      by_cases hlt : t < s
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · have hsub : ((t : ℚ) - (s : ℚ)) = ((t - s : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]
        have hnat : Nat.choose t s * (t - s) = Nat.choose t (s + 1) * (s + 1) := by
          have := Nat.choose_succ_right_eq t s
          linarith
        have hq : (Nat.choose t s : ℚ) * ((t - s : ℕ) : ℚ) =
            (Nat.choose t (s + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
        calc (Nat.choose t s : ℚ) * (s.factorial : ℚ) * ((t - s : ℕ) : ℚ)
            = ((Nat.choose t s : ℚ) * ((t - s : ℕ) : ℚ)) * (s.factorial : ℚ) := by ring
          _ = (Nat.choose t (s + 1) : ℚ) *
                (((s + 1 : ℕ) : ℚ) * (s.factorial : ℚ)) := by
              rw [hq]; ring
  have hpeq : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℚ)).eval (t : ℚ)) =
      ∏ j ∈ Finset.range r, ((t : ℚ) - (j : ℚ)) :=
    Finset.prod_congr rfl fun j _ => by simp
  exact hpeq.trans (hdesc r t)

private lemma binomPoly_natDegree_and_lead (r : ℕ) :
    (binomPoly r).natDegree = r ∧
    (∀ j : ℕ, r < j → (binomPoly r).coeff j = 0) ∧
    (Nat.factorial r : ℚ) * (binomPoly r).coeff r = 1 := by
  have hmon : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg_p : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℚ))).natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    have h1 : ∀ j ∈ Finset.range r,
        (Polynomial.X - Polynomial.C (j : ℚ)).natDegree = 1 :=
      fun j _ => Polynomial.natDegree_X_sub_C (j : ℚ)
    rw [Finset.sum_congr rfl h1]; simp
  have hc_ne : ((Nat.factorial r : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hdeg : (binomPoly r).natDegree = r := by
    unfold binomPoly
    rw [Polynomial.natDegree_C_mul hc_ne, hdeg_p]
  refine ⟨hdeg, fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ?_⟩
  unfold binomPoly
  have hlc : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℚ))).coeff r = 1 := by
    have := hmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg_p] at this
  rw [Polynomial.coeff_C_mul, hlc, mul_one,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]

private lemma rat_poly_eq_of_eventually_eq {p q : Polynomial ℚ} {t₀ : ℕ}
    (h : ∀ t : ℕ, t₀ ≤ t → p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q ?_
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((t₀ + n : ℕ) : ℚ))
    (fun a b hab => by
      have : t₀ + a = t₀ + b := Nat.cast_injective hab
      omega)
    fun n => h (t₀ + n) (by omega)

private noncomputable def shiftPoly (p : Polynomial ℚ) (c : ℚ) : Polynomial ℚ :=
  p.comp (Polynomial.X + Polynomial.C c)

private lemma shiftPoly_eval (p : Polynomial ℚ) (c x : ℚ) :
    (shiftPoly p c).eval x = p.eval (x + c) := by
  simp [shiftPoly, Polynomial.eval_comp]

private lemma shiftPoly_coeff_preserve {p : Polynomial ℚ} {d : ℕ}
    (hgt : ∀ j : ℕ, d < j → p.coeff j = 0) (c : ℚ) :
    (∀ j : ℕ, d < j → (shiftPoly p c).coeff j = 0) ∧
    (shiftPoly p c).coeff d = p.coeff d := by
  have hnd : p.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hlin_deg : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hlin_mon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
  have hsum : shiftPoly p c = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff i) * (Polynomial.X + Polynomial.C c) ^ i := by
    unfold shiftPoly
    have hps' : p = ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hnd)
    conv_lhs => rw [hps']
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hpow_deg : ∀ i : ℕ, ((Polynomial.X + Polynomial.C c) ^ i).natDegree = i := fun i => by
    rw [hlin_mon.natDegree_pow, hlin_deg, mul_one]
  have hpow_zero : ∀ i j : ℕ, i < j → ((Polynomial.X + Polynomial.C c) ^ i).coeff j = 0 :=
    fun i j hij => Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpow_deg]; exact hij)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, hpow_zero i j (by omega), mul_zero]
  · rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · have hcd : ((Polynomial.X + Polynomial.C c) ^ d).coeff d = 1 := by
        have hm := (hlin_mon.pow d).leadingCoeff
        rwa [Polynomial.leadingCoeff, hpow_deg] at hm
      rw [Polynomial.coeff_C_mul, hcd, mul_one]
    · intro i hi hne; rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul, hpow_zero i d (by omega), mul_zero]
    · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim

private lemma binomPoly_forward_diff (r : ℕ) :
    shiftPoly (binomPoly (r + 1)) 1 - binomPoly (r + 1) = binomPoly r := by
  refine rat_poly_eq_of_eventually_eq (t₀ := 0) fun t _ => ?_
  rw [Polynomial.eval_sub, shiftPoly_eval, show (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) by push_cast; ring,
    binomPoly_eval_nat, binomPoly_eval_nat, binomPoly_eval_nat, Nat.choose_succ_succ]
  push_cast; ring

/-- Every `q : Polynomial ℚ` admits a discrete antidifference `P : Polynomial ℚ` with
`P(T + 1) - P(T) = q(T)`. -/
private lemma exists_discrete_antidiff (q : Polynomial ℚ) :
    ∃ P : Polynomial ℚ, shiftPoly P 1 - P = q := by
  have haux : ∀ (d : ℕ) (q : Polynomial ℚ), (∀ j : ℕ, d < j → q.coeff j = 0) →
      ∃ P : Polynomial ℚ, shiftPoly P 1 - P = q := by
    intro d
    induction d with
    | zero =>
      intro q hq
      have hq_eq : q = Polynomial.C (q.coeff 0) * binomPoly 0 := by
        ext j
        by_cases hj : j = 0
        · subst hj
          have hb0 : binomPoly 0 = 1 := by simp [binomPoly]
          rw [hb0, mul_one, Polynomial.coeff_C_zero]
        · rw [hq j (by omega), Polynomial.coeff_C_mul,
            (binomPoly_natDegree_and_lead 0).2.1 j (by omega), mul_zero]
      refine ⟨Polynomial.C (q.coeff 0) * binomPoly 1, ?_⟩
      conv_rhs => rw [hq_eq]
      rw [← binomPoly_forward_diff 0]
      unfold shiftPoly
      simp only [Polynomial.mul_comp, Polynomial.C_comp]
      ring
    | succ d ih =>
      intro q hq
      let c : ℚ := (Nat.factorial (d + 1) : ℚ) * q.coeff (d + 1)
      let q' : Polynomial ℚ := q - Polynomial.C c * binomPoly (d + 1)
      have hq' : ∀ j : ℕ, d < j → q'.coeff j = 0 := by
        intro j hj
        by_cases hje : j = d + 1
        · subst hje
          simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hcb : c * (binomPoly (d + 1)).coeff (d + 1) = q.coeff (d + 1) := by
            dsimp only [c]
            rw [mul_comm _ (q.coeff _), mul_assoc,
              (binomPoly_natDegree_and_lead (d + 1)).2.2, mul_one]
          rw [hcb, sub_self]
        · simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            hq j (by omega), (binomPoly_natDegree_and_lead (d + 1)).2.1 j (by omega),
            mul_zero, sub_self]
      rcases ih q' hq' with ⟨P', hP'⟩
      refine ⟨P' + Polynomial.C c * binomPoly (d + 2), ?_⟩
      have hbd := binomPoly_forward_diff (d + 1)
      have hsh : shiftPoly (P' + Polynomial.C c * binomPoly (d + 2)) 1 -
            (P' + Polynomial.C c * binomPoly (d + 2)) =
          (shiftPoly P' 1 - P') +
            Polynomial.C c * (shiftPoly (binomPoly (d + 2)) 1 - binomPoly (d + 2)) := by
        unfold shiftPoly
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
        ring
      rw [hsh, hP', hbd]
      simp [q']
  exact haux q.natDegree q fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj

/-- Integer-valuedness forces `d! * p.coeff d` to be an integer. -/
private lemma normLead_is_int_of_eventually_int :
    ∀ (d : ℕ) (p : Polynomial ℚ) (t₀ : ℕ),
      (∀ j : ℕ, d < j → p.coeff j = 0) →
      (∀ t : ℕ, t₀ ≤ t → ∃ z : ℤ, p.eval (t : ℚ) = (z : ℚ)) →
      ∃ z : ℤ, (Nat.factorial d : ℚ) * p.coeff d = (z : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro p t₀ hgt hint
    have hpc : p = Polynomial.C (p.coeff 0) := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp
      · rw [hgt j (by omega), Polynomial.coeff_C, if_neg hj]
    rcases hint t₀ le_rfl with ⟨z, hz⟩
    rw [hpc, Polynomial.eval_C] at hz
    exact ⟨z, by simpa using hz⟩
  | succ d ih =>
    intro p t₀ hgt hint
    let q : Polynomial ℚ := shiftPoly p 1 - p
    have hq_gt : ∀ j : ℕ, d < j → q.coeff j = 0 := by
      intro j hj
      by_cases hje : j = d + 1
      · subst hje
        simp only [q, Polynomial.coeff_sub, (shiftPoly_coeff_preserve hgt 1).2, sub_self]
      · simp only [q, Polynomial.coeff_sub,
          (shiftPoly_coeff_preserve hgt 1).1 j (by omega), hgt j (by omega), sub_self]
    have hq_int : ∀ t : ℕ, t₀ ≤ t → ∃ z : ℤ, q.eval (t : ℚ) = (z : ℚ) := by
      intro t ht
      rcases hint t ht with ⟨z₁, hz₁⟩
      rcases hint (t + 1) (by omega) with ⟨z₂, hz₂⟩
      refine ⟨z₂ - z₁, ?_⟩
      simp only [q, Polynomial.eval_sub, shiftPoly_eval,
        show (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) by push_cast; ring, hz₁, hz₂, Int.cast_sub]
    -- Also relate `d! * q.coeff d = (d + 1)! * p.coeff (d + 1)`.
    let c : ℚ := (Nat.factorial (d + 1) : ℚ) * p.coeff (d + 1)
    let r : Polynomial ℚ := p - Polynomial.C c * binomPoly (d + 1)
    have hr_gt : ∀ j : ℕ, d < j → r.coeff j = 0 := by
      intro j hj
      by_cases hje : j = d + 1
      · subst hje
        simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hcb : c * (binomPoly (d + 1)).coeff (d + 1) = p.coeff (d + 1) := by
          dsimp only [c]
          rw [mul_comm _ (p.coeff _), mul_assoc,
            (binomPoly_natDegree_and_lead (d + 1)).2.2, mul_one]
        rw [hcb, sub_self]
      · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hgt j (by omega),
          (binomPoly_natDegree_and_lead (d + 1)).2.1 j (by omega), mul_zero, sub_self]
    have hq_eq : q = (shiftPoly r 1 - r) + Polynomial.C c * binomPoly d := by
      have hp_eq : p = r + Polynomial.C c * binomPoly (d + 1) := by simp [r]
      have hsh : shiftPoly p 1 - p = (shiftPoly r 1 - r) +
          Polynomial.C c * (shiftPoly (binomPoly (d + 1)) 1 - binomPoly (d + 1)) := by
        conv_lhs => rw [hp_eq]
        unfold shiftPoly
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
        ring
      dsimp only [q]; rw [hsh, binomPoly_forward_diff]
    have hqd : (Nat.factorial d : ℚ) * q.coeff d = c := by
      rw [hq_eq, Polynomial.coeff_add, Polynomial.coeff_sub,
        (shiftPoly_coeff_preserve hr_gt 1).2, sub_self, zero_add, Polynomial.coeff_C_mul,
        ← mul_assoc, mul_comm (Nat.factorial d : ℚ) c, mul_assoc,
        (binomPoly_natDegree_and_lead d).2.2, mul_one]
    rcases ih q t₀ hq_gt hq_int with ⟨z, hz⟩
    rw [hqd] at hz
    exact ⟨z, hz⟩

/-- Exact degree and normalized leading coefficient of `p(T) - p(T - e)`. -/
private lemma diff_shift_coeff {p : Polynomial ℚ} {d : ℕ}
    (hgt : ∀ j : ℕ, d + 1 < j → p.coeff j = 0) (e : ℕ) :
    let q : Polynomial ℚ := p - shiftPoly p (-(e : ℚ))
    (∀ j : ℕ, d < j → q.coeff j = 0) ∧
    (Nat.factorial d : ℚ) * q.coeff d =
      (e : ℚ) * ((Nat.factorial (d + 1) : ℚ) * p.coeff (d + 1)) := by
  intro q
  let c : ℚ := (Nat.factorial (d + 1) : ℚ) * p.coeff (d + 1)
  let r : Polynomial ℚ := p - Polynomial.C c * binomPoly (d + 1)
  have hr_gt : ∀ j : ℕ, d < j → r.coeff j = 0 := by
    intro j hj
    by_cases hje : j = d + 1
    · subst hje
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hcb : c * (binomPoly (d + 1)).coeff (d + 1) = p.coeff (d + 1) := by
        dsimp only [c]
        rw [mul_comm _ (p.coeff _), mul_assoc,
          (binomPoly_natDegree_and_lead (d + 1)).2.2, mul_one]
      rw [hcb, sub_self]
    · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hgt j (by omega),
        (binomPoly_natDegree_and_lead (d + 1)).2.1 j (by omega), mul_zero, sub_self]
  have htel : binomPoly (d + 1) - shiftPoly (binomPoly (d + 1)) (-(e : ℚ)) =
      ∑ s ∈ Finset.range e, shiftPoly (binomPoly d) (-((s + 1 : ℕ) : ℚ)) := by
    induction e with
    | zero =>
      refine rat_poly_eq_of_eventually_eq (t₀ := 0) fun t _ => ?_
      simp [shiftPoly_eval]
    | succ e ih =>
      refine rat_poly_eq_of_eventually_eq (t₀ := 0) fun t _ => ?_
      rw [Finset.sum_range_succ, Polynomial.eval_add]
      have hih := congrArg (Polynomial.eval (t : ℚ)) ih
      rw [← hih]
      have hbd := congrArg (Polynomial.eval ((t : ℚ) - ((e + 1 : ℕ) : ℚ)))
        (binomPoly_forward_diff d)
      simp only [Polynomial.eval_sub, shiftPoly_eval, Nat.cast_succ] at hbd ⊢
      have h1 : (t : ℚ) - ((e : ℚ) + 1) + 1 = (t : ℚ) + -(e : ℚ) := by ring
      have h2 : (t : ℚ) - ((e : ℚ) + 1) = (t : ℚ) + -((e : ℚ) + 1) := by ring
      rw [h1, h2] at hbd
      linarith
  have hq_eq : q = (r - shiftPoly r (-(e : ℚ))) +
      Polynomial.C c * ∑ s ∈ Finset.range e, shiftPoly (binomPoly d) (-((s + 1 : ℕ) : ℚ)) := by
    rw [← htel]
    have hp_eq : p = r + Polynomial.C c * binomPoly (d + 1) := by simp [r]
    dsimp only [q]
    conv_lhs => rw [hp_eq]
    unfold shiftPoly
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
    ring
  have hbd_gt := (binomPoly_natDegree_and_lead d).2.1
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hq_eq, Polynomial.coeff_add, Polynomial.coeff_sub,
      hr_gt j hj, (shiftPoly_coeff_preserve hr_gt _).1 j hj, sub_self, zero_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_zero, mul_zero]
    intro s _
    exact (shiftPoly_coeff_preserve hbd_gt _).1 j hj
  · rw [hq_eq, Polynomial.coeff_add, Polynomial.coeff_sub,
      (shiftPoly_coeff_preserve hr_gt _).2, sub_self, zero_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hsum : (∑ s ∈ Finset.range e,
        (shiftPoly (binomPoly d) (-((s + 1 : ℕ) : ℚ))).coeff d) =
        (e : ℚ) * (binomPoly d).coeff d := by
      simp only [(shiftPoly_coeff_preserve hbd_gt _).2, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hsum]
    calc (Nat.factorial d : ℚ) * (c * ((e : ℚ) * (binomPoly d).coeff d))
        = (e : ℚ) * c * ((Nat.factorial d : ℚ) * (binomPoly d).coeff d) := by ring
      _ = (e : ℚ) * c := by rw [(binomPoly_natDegree_and_lead d).2.2, mul_one]

/-- A polynomial over `ℚ` that is eventually nonnegative on `ℕ` and of degree at most `d` has
`0 ≤ p.coeff d`. -/
private lemma coeff_nonneg_of_eventually_nonneg {p : Polynomial ℚ} {d t₀ : ℕ}
    (hgt : ∀ j : ℕ, d < j → p.coeff j = 0)
    (hnn : ∀ t : ℕ, t₀ ≤ t → 0 ≤ p.eval (t : ℚ)) :
    0 ≤ p.coeff d := by
  by_contra hneg
  have hlt : p.coeff d < 0 := lt_of_not_ge hneg
  by_cases hd0 : d = 0
  · subst hd0
    have hpc : p = Polynomial.C (p.coeff 0) := by
      ext j; by_cases hj : j = 0
      · subst hj; simp
      · rw [hgt j (by omega), Polynomial.coeff_C, if_neg hj]
    have := hnn t₀ le_rfl
    rw [hpc, Polynomial.eval_C] at this
    linarith
  · let M : ℚ := ∑ j ∈ Finset.range d, |p.coeff j|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
    let a : ℚ := -p.coeff d
    have ha_pos : 0 < a := neg_pos.mpr hlt
    rcases exists_nat_gt (max (max (t₀ : ℚ) 1) ((M + 1) / a)) with ⟨t, ht⟩
    have ht_t0 : t₀ ≤ t := by
      have : (t₀ : ℚ) < (t : ℚ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht
      exact_mod_cast this.le
    have ht_1 : (1 : ℚ) ≤ (t : ℚ) := ((le_max_right _ _).trans (le_max_left _ _)).trans ht.le
    have ht_M : M + 1 < a * (t : ℚ) := by
      have : (M + 1) / a < (t : ℚ) := (le_max_right _ _).trans_lt ht
      rw [div_lt_iff₀ ha_pos] at this; linarith
    have hev : p.eval (t : ℚ) =
        p.coeff d * (t : ℚ) ^ d + ∑ j ∈ Finset.range d, p.coeff j * (t : ℚ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (n := d + 1)
          (lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) (by omega)),
        Finset.sum_range_succ, add_comm]
    have hlow_le : ∑ j ∈ Finset.range d, p.coeff j * (t : ℚ) ^ j ≤ M * (t : ℚ) ^ (d - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow : (t : ℚ) ^ j ≤ (t : ℚ) ^ (d - 1) :=
        pow_le_pow_right₀ ht_1 (by omega)
      have hpow_nn : 0 ≤ (t : ℚ) ^ j := pow_nonneg (by linarith) _
      calc p.coeff j * (t : ℚ) ^ j
          ≤ |p.coeff j| * (t : ℚ) ^ j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hpow_nn
        _ ≤ |p.coeff j| * (t : ℚ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    have hpd : p.coeff d * (t : ℚ) ^ d = -(a * (t : ℚ)) * (t : ℚ) ^ (d - 1) := by
      have hd_eq : (t : ℚ) ^ d = (t : ℚ) * (t : ℚ) ^ (d - 1) := by
        conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ']
      rw [hd_eq]; dsimp only [a]; ring
    have hpow_pos : 0 < (t : ℚ) ^ (d - 1) := pow_pos (by linarith) _
    have hneg_ev : p.eval (t : ℚ) < 0 := by
      rw [hev, hpd]
      have h1 : (-(a * (t : ℚ)) + M) * (t : ℚ) ^ (d - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hpow_pos
      linarith
    linarith [hnn t ht_t0]

private lemma coeff_le_of_eventually_le {p q : Polynomial ℚ} {d t₀ : ℕ}
    (hp : ∀ j : ℕ, d < j → p.coeff j = 0)
    (hq : ∀ j : ℕ, d < j → q.coeff j = 0)
    (hle : ∀ t : ℕ, t₀ ≤ t → p.eval (t : ℚ) ≤ q.eval (t : ℚ)) :
    p.coeff d ≤ q.coeff d := by
  have h := coeff_nonneg_of_eventually_nonneg (p := q - p) (d := d) (t₀ := t₀)
    (fun j hj => by rw [Polynomial.coeff_sub, hq j hj, hp j hj, sub_self])
    (fun t ht => by rw [Polynomial.eval_sub]; linarith [hle t ht])
  rw [Polynomial.coeff_sub] at h
  linarith

/-! #### Graded Hilbert function and exact sequences -/

private noncomputable def gradedHilbertFn (k : Type*) [Field k] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) : ℕ :=
  Module.finrank k
    (MvPolynomial.homogeneousSubmodule (Fin m) k t ⧸
      (I.restrictScalars k).comap (MvPolynomial.homogeneousSubmodule (Fin m) k t).subtype)

private lemma projHilbertFn_eq_gradedHilbertFn (k : Type*) [Field k] {n : ℕ}
    (V : Set (Fin n → k)) (t : ℕ) :
    projHilbertFn k V t = gradedHilbertFn k (projClosureIdeal V) t := rfl

private lemma finiteDimensional_homogeneousSubmodule (k : Type*) [Field k] (m t : ℕ) :
    Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin m) k t) := by
  let U : Submodule k (MvPolynomial (Fin m) k) :=
    { carrier := {f | f.totalDegree ≤ t}
      add_mem' := fun ha hb => (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c f hf => by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf) }
  have : Module.Finite k U := finiteDimensional_totalDegreeLE k m t
  have hle : MvPolynomial.homogeneousSubmodule (Fin m) k t ≤ U := fun f hf =>
    (show f.IsHomogeneous t from hf).totalDegree_le
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Exact dimension `C(t + d, d)` of `homogeneousSubmodule (Fin (d + 1)) k t`. -/
private lemma finrank_homogeneousSubmodule_succ (k : Type*) [Field k] (d t : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k t) =
      Nat.choose (t + d) d := by
  let degSet : ∀ m s : ℕ, Finset (Fin m →₀ ℕ) := fun m s =>
    ((Fintype.piFinset fun _ : Fin m => Finset.range (s + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α => α.degree = s
  have hmem_deg : ∀ m s (α : Fin m →₀ ℕ), α ∈ degSet m s ↔ α.degree = s := by
    intro m s α
    simp only [degSet, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
      Equiv.toEmbedding_apply, and_iff_right_iff_imp]
    intro hdeg
    refine ⟨α, fun i => ?_, by simp⟩
    have hle : α i ≤ ∑ j : Fin m, α j :=
      Finset.single_le_sum (f := fun j : Fin m => α j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [← finsupp_degree_eq_sum, hdeg] at hle
    omega
  have hcard : ∀ d s : ℕ, (degSet (d + 1) s).card = Nat.choose (s + d) d := by
    intro d
    induction d with
    | zero =>
      intro s
      rw [Nat.add_zero, Nat.choose_zero_right]
      have heq : degSet 1 s = {Finsupp.single 0 s} := by
        ext α; rw [hmem_deg, Finset.mem_singleton]
        constructor
        · intro hd
          rw [finsupp_degree_eq_sum, Fin.sum_univ_one] at hd
          refine Finsupp.ext fun i => ?_
          rw [Fin.eq_zero i, hd, Finsupp.single_eq_same]
        · rintro rfl; simp
      rw [heq, Finset.card_singleton]
    | succ d ih =>
      intro s
      induction s with
      | zero =>
        rw [Nat.zero_add, Nat.choose_self]
        have heq : degSet (d + 2) 0 = {0} := by
          ext α; rw [hmem_deg, Finset.mem_singleton, Finsupp.degree_eq_zero_iff]
        rw [heq, Finset.card_singleton]
      | succ s ihs =>
        -- Partition by `α 0 = 0` (bijects with `degSet (d + 1) (s + 1)`) vs `α 0 ≥ 1`
        -- (bijects with `degSet (d + 2) s`).
        have hpart := (Finset.card_filter_add_card_filter_not
          (s := degSet (d + 2) (s + 1)) (p := fun α => α 0 = 0)).symm
        have hc1 : ((degSet (d + 2) (s + 1)).filter fun α => α 0 = 0).card =
            (degSet (d + 1) (s + 1)).card := by
          refine Finset.card_bij (fun α _ => truncExp α) ?_ ?_ ?_
          · intro α hα
            simp only [Finset.mem_filter, hmem_deg] at hα ⊢
            rcases hα with ⟨hd, h0⟩
            rw [finsupp_degree_eq_sum, Fin.sum_univ_succ, h0, zero_add] at hd
            rw [finsupp_degree_eq_sum]
            simpa [truncExp_apply] using hd
          · intro α₁ h₁ α₂ h₂ ht
            simp only [Finset.mem_filter, hmem_deg] at h₁ h₂
            refine truncExp_inj_of_degree (e := s + 1) ?_ ?_ ht
            · rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum, h₁.1]
            · rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum, h₂.1]
          · intro β hβ
            rw [hmem_deg] at hβ
            let α : Fin (d + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons 0 β)
            refine ⟨α, ?_, ?_⟩
            · simp only [Finset.mem_filter, hmem_deg]
              refine ⟨?_, by simp [α]⟩
              rw [finsupp_degree_eq_sum, Fin.sum_univ_succ]
              simpa [α, ← finsupp_degree_eq_sum] using hβ
            · refine Finsupp.ext fun i => ?_; simp [truncExp_apply, α]
        have hc2 : ((degSet (d + 2) (s + 1)).filter fun α => ¬ α 0 = 0).card =
            (degSet (d + 2) s).card := by
          refine Finset.card_bij (fun α _ => α - Finsupp.single 0 1) ?_ ?_ ?_
          · intro α hα
            simp only [Finset.mem_filter, hmem_deg] at hα ⊢
            rcases hα with ⟨hd, h0⟩
            rw [finsupp_degree_eq_sum, Fin.sum_univ_succ] at hd ⊢
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), Nat.sub_zero]
            omega
          · intro α₁ h₁ α₂ h₂ heq
            simp only [Finset.mem_filter] at h₁ h₂
            ext i
            have hi := Finsupp.ext_iff.mp heq i
            refine Fin.cases ?_ (fun j => ?_) i
            · have h0 := Finsupp.ext_iff.mp heq 0
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
              have : 1 ≤ α₁ 0 := Nat.one_le_iff_ne_zero.mpr h₁.2
              have : 1 ≤ α₂ 0 := Nat.one_le_iff_ne_zero.mpr h₂.2
              omega
            · have hj := Finsupp.ext_iff.mp heq j.succ
              simpa [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] using hj
          · intro β hβ
            rw [hmem_deg] at hβ
            refine ⟨β + Finsupp.single 0 1, ?_, ?_⟩
            · simp only [Finset.mem_filter, hmem_deg]
              refine ⟨?_, by simp⟩
              rw [finsupp_degree_eq_sum, Fin.sum_univ_succ] at hβ ⊢
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), add_zero]
              omega
            · refine Finsupp.ext fun i => ?_; simp
        have h1 : s + 1 + d = s + d + 1 := by omega
        have h2 : s + (d + 1) = s + d + 1 := by omega
        have h3 : s + 1 + (d + 1) = (s + d + 1) + 1 := by omega
        rw [hpart, hc1, hc2, ih (s + 1), ihs, h1, h2, h3,
          Nat.choose_succ_succ (s + d + 1) d, add_comm]
  -- Linear isomorphism `(degSet (d + 1) t → k) ≃ₗ[k] homogeneousSubmodule (Fin (d + 1)) k t`.
  set H := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k t
  let e : (↥(degSet (d + 1) t) → k) ≃ₗ[k] H :=
    { toFun := fun v => ⟨∑ α : ↥(degSet (d + 1) t), MvPolynomial.monomial α.1 (v α),
        Submodule.sum_mem _ fun α _ =>
          MvPolynomial.isHomogeneous_monomial _ ((hmem_deg _ _ _).mp α.2)⟩
      map_add' := fun v₁ v₂ => Subtype.ext (by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, Submodule.coe_add])
      map_smul' := fun c v => Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul_of_tower,
          Finset.smul_sum, MvPolynomial.smul_monomial])
      invFun := fun f α => MvPolynomial.coeff α.1 f.1
      left_inv := fun v => funext fun α => by
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne; exact if_neg fun h => hne (Subtype.ext h)
        · intro hnm; exact (hnm (Finset.mem_univ α)).elim
      right_inv := fun f => Subtype.ext (by
        ext β
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hβ : β.degree = t
        · let β' : ↥(degSet (d + 1) t) := ⟨β, (hmem_deg _ _ _).mpr hβ⟩
          rw [Finset.sum_eq_single β']
          · simp [β']
          · intro α _ hne; exact if_neg fun h => hne (Subtype.ext h)
          · intro hnm; exact (hnm (Finset.mem_univ β')).elim
        · rw [Finset.sum_eq_zero]
          · symm; exact (show f.1.IsHomogeneous t from f.2).coeff_eq_zero hβ
          · intro α _
            exact if_neg fun h => hβ (by rw [← h]; exact (hmem_deg _ _ _).mp α.2)) }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hcard]

private lemma gradedHilbertFn_bot_succ (k : Type*) [Field k] (d t : ℕ) :
    gradedHilbertFn k (⊥ : Ideal (MvPolynomial (Fin (d + 1)) k)) t = Nat.choose (t + d) d := by
  unfold gradedHilbertFn
  have hbot : ((⊥ : Ideal (MvPolynomial (Fin (d + 1)) k)).restrictScalars k).comap
      (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k t).subtype = ⊥ := by
    ext x; simp
  rw [hbot, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot _ rfl),
    finrank_homogeneousSubmodule_succ]

private lemma gradedHilbertFn_top (k : Type*) [Field k] {m : ℕ} (t : ℕ) :
    gradedHilbertFn k (⊤ : Ideal (MvPolynomial (Fin m) k)) t = 0 := by
  unfold gradedHilbertFn
  have htop : ((⊤ : Ideal (MvPolynomial (Fin m) k)).restrictScalars k).comap
      (MvPolynomial.homogeneousSubmodule (Fin m) k t).subtype = ⊤ := by
    ext x; simp
  rw [htop]
  have : Subsingleton (MvPolynomial.homogeneousSubmodule (Fin m) k t ⧸
      (⊤ : Submodule k (MvPolynomial.homogeneousSubmodule (Fin m) k t))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

private def colonSingle {R : Type*} [CommSemiring R] (I : Ideal R) (a : R) : Ideal R where
  carrier := {x | a * x ∈ I}
  add_mem' {x y} hx hy := by
    change a * (x + y) ∈ I; rw [mul_add]; exact I.add_mem hx hy
  zero_mem' := by change a * 0 ∈ I; rw [mul_zero]; exact I.zero_mem
  smul_mem' r {x} hx := by
    change a * (r * x) ∈ I; rw [show a * (r * x) = r * (a * x) by ring]
    exact I.mul_mem_left r hx

private lemma le_colonSingle {R : Type*} [CommSemiring R] (I : Ideal R) (a : R) :
    I ≤ colonSingle I a := fun _ hx => I.mul_mem_left a hx

private lemma colonSingle_eq_self_of_isPrime {R : Type*} [CommSemiring R]
    {P : Ideal R} (hP : P.IsPrime) {a : R} (ha : a ∉ P) :
    colonSingle P a = P :=
  le_antisymm (fun _ hx => (hP.mem_or_mem hx).resolve_left ha) (le_colonSingle P a)

private lemma homogeneousComponent_mul_of_isHomogeneous_left {k : Type*} [CommSemiring k]
    {m e : ℕ} {a : MvPolynomial (Fin m) k} (ha : a.IsHomogeneous e)
    (x : MvPolynomial (Fin m) k) (t : ℕ) :
    MvPolynomial.homogeneousComponent (t + e) (a * x) =
      a * MvPolynomial.homogeneousComponent t x := by
  have hx : x = ∑ i ∈ Finset.range (x.totalDegree + 1), MvPolynomial.homogeneousComponent i x := by
    simpa using (MvPolynomial.sum_homogeneousComponent x).symm
  conv_lhs => rw [hx]
  rw [Finset.mul_sum, map_sum]
  by_cases ht : t < x.totalDegree + 1
  · rw [Finset.sum_eq_single t]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (by simpa [add_comm] using ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous t x))
    · intro i _ hne
      have hhi := ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous i x)
      rw [MvPolynomial.homogeneousComponent_of_mem hhi, if_neg (by omega)]
    · intro hnm; exact (hnm (Finset.mem_range.mpr ht)).elim
  · have h0x : MvPolynomial.homogeneousComponent t x = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero t x (by omega)
    rw [h0x, mul_zero, Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi
    have hhi := ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous i x)
    rw [MvPolynomial.homogeneousComponent_of_mem hhi, if_neg (by omega)]

private lemma colonSingle_isHomogeneous {k : Type*} [CommSemiring k] {m e : ℕ}
    {I : Ideal (MvPolynomial (Fin m) k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    {a : MvPolynomial (Fin m) k} (ha : a.IsHomogeneous e) :
    (colonSingle I a).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) := by
  intro t x hx
  have hdec : (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin m) k) x t : MvPolynomial (Fin m) k) =
      MvPolynomial.homogeneousComponent t x :=
    MvPolynomial.decomposition.decompose'_apply x t
  change a * _ ∈ I; rw [hdec]
  rw [← homogeneousComponent_mul_of_isHomogeneous_left ha x t]
  exact MvPolynomial.homogeneousComponent_mem_of_mem hI hx (t + e)

/-- Exact sequence identity on graded Hilbert functions for multiplication by a degree-`e`
homogeneous polynomial `a`. -/
private lemma gradedHilbertFn_mul_exact {k : Type*} [Field k] {m e : ℕ}
    {I : Ideal (MvPolynomial (Fin m) k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k))
    {a : MvPolynomial (Fin m) k} (ha : a.IsHomogeneous e) (t : ℕ) :
    gradedHilbertFn k I (t + e) =
      gradedHilbertFn k (I ⊔ Ideal.span {a}) (t + e) +
      gradedHilbertFn k (colonSingle I a) t := by
  set Ht := MvPolynomial.homogeneousSubmodule (Fin m) k t
  set Hte := MvPolynomial.homogeneousSubmodule (Fin m) k (t + e)
  let N_I : Submodule k Hte := (I.restrictScalars k).comap Hte.subtype
  let N_sup : Submodule k Hte := ((I ⊔ Ideal.span {a}).restrictScalars k).comap Hte.subtype
  let N_col : Submodule k Ht := ((colonSingle I a).restrictScalars k).comap Ht.subtype
  have hle : N_I ≤ N_sup := fun _ hx => Ideal.mem_sup_left hx
  have : Module.Finite k Hte := finiteDimensional_homogeneousSubmodule k m (t + e)
  have : Module.Finite k (Hte ⧸ N_I) := Module.Finite.quotient k N_I
  let π : (Hte ⧸ N_I) →ₗ[k] (Hte ⧸ N_sup) := Submodule.factor hle
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
  have hπ_range : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ_surj
  let mulRaw : Ht →ₗ[k] Hte :=
    { toFun := fun x => ⟨a * x.1, by
        have hm := ha.mul (show x.1.IsHomogeneous t from x.2)
        rwa [add_comm] at hm⟩
      map_add' := fun x y => Subtype.ext (mul_add a x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Algebra.smul_def]
        ring) }
  let μ : (Ht ⧸ N_col) →ₗ[k] (Hte ⧸ N_I) :=
    Submodule.liftQ N_col ((Submodule.mkQ N_I).comp mulRaw) fun x hx =>
      (Submodule.Quotient.mk_eq_zero N_I).mpr hx
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rcases Submodule.Quotient.mk_surjective N_col z with ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N_col).mpr ((Submodule.Quotient.mk_eq_zero N_I).mp hz)
  have hker_eq : LinearMap.ker π = LinearMap.range μ := by
    ext z
    rcases Submodule.Quotient.mk_surjective N_I z with ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Submodule.Quotient.mk y = (0 : Hte ⧸ N_sup) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hy
      change y.1 ∈ I ⊔ Ideal.span {a} at hy
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨u, huI, v, hvA, huv⟩
      rcases Ideal.mem_span_singleton.mp hvA with ⟨r, rfl⟩
      have hcomp := congrArg (MvPolynomial.homogeneousComponent (t + e)) huv
      rw [MvPolynomial.homogeneousComponent_eq_self (show y.1.IsHomogeneous (t + e) from y.2),
        map_add, homogeneousComponent_mul_of_isHomogeneous_left ha r t] at hcomp
      let rt : Ht := ⟨MvPolynomial.homogeneousComponent t r,
        MvPolynomial.homogeneousComponent_isHomogeneous t r⟩
      refine ⟨Submodule.Quotient.mk rt, ?_⟩
      change Submodule.Quotient.mk (mulRaw rt) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      change a * rt.1 - y.1 ∈ I
      have heq : a * rt.1 - y.1 = -MvPolynomial.homogeneousComponent (t + e) u := by
        dsimp only [rt]; linear_combination hcomp
      rw [heq]
      exact I.neg_mem (MvPolynomial.homogeneousComponent_mem_of_mem hI huI (t + e))
    · rintro ⟨w, hw⟩
      rcases Submodule.Quotient.mk_surjective N_col w with ⟨x, rfl⟩
      have hsub : a * x.1 - y.1 ∈ I := (Submodule.Quotient.eq N_I).mp hw
      have hy_eq : y.1 = -(a * x.1 - y.1) + a * x.1 := by ring
      change y.1 ∈ I ⊔ Ideal.span {a}
      rw [hy_eq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (I.neg_mem hsub))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩))
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ_range, finrank_top, hker_eq, LinearMap.finrank_range_of_inj hμ_inj] at hrk
  exact hrk.symm

/-- Dropping `X_0` identifies `gradedHilbertFn k (I ⊔ (X 0)) t` with the graded Hilbert function of
`I.map (aeval (Fin.cons 0 X))` in one fewer variable. -/
private lemma gradedHilbertFn_mod_X_zero {k : Type*} [Field k] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin (m + 1)) k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)) :
    ∃ J : Ideal (MvPolynomial (Fin m) k),
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) ∧
      ∀ t : ℕ, gradedHilbertFn k (I ⊔ Ideal.span {MvPolynomial.X 0}) t =
        gradedHilbertFn k J t := by
  let ev0 : MvPolynomial (Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin m) k :=
    MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
  let incl : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + 1)) k :=
    MvPolynomial.rename Fin.succ
  have hev0_incl : ∀ g : MvPolynomial (Fin m) k, ev0 (incl g) = g := fun g => by
    change (ev0.comp incl) g = AlgHom.id k _ g
    congr 1; ext j; simp [ev0, incl]
  have hmod_X0 : ∀ F : MvPolynomial (Fin (m + 1)) k,
      F - incl (ev0 F) ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (m + 1)) k)) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp [ev0, incl]
    | add F₁ F₂ h₁ h₂ =>
      rw [show F₁ + F₂ - incl (ev0 (F₁ + F₂)) = (F₁ - incl (ev0 F₁)) + (F₂ - incl (ev0 F₂)) by
        simp only [map_add]; ring]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X F₁ i h₁ =>
      have hXi : MvPolynomial.X i - incl (ev0 (MvPolynomial.X i)) ∈
          Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (m + 1)) k)) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [ev0, incl]
        · simp [ev0, incl]
      rw [show F₁ * MvPolynomial.X i - incl (ev0 (F₁ * MvPolynomial.X i)) =
        (F₁ - incl (ev0 F₁)) * MvPolynomial.X i +
          incl (ev0 F₁) * (MvPolynomial.X i - incl (ev0 (MvPolynomial.X i))) by
          simp only [map_mul]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h₁) (Ideal.mul_mem_left _ _ hXi)
  have hev0_hom : ∀ {s : ℕ} {F : MvPolynomial (Fin (m + 1)) k},
      F.IsHomogeneous s → (ev0 F).IsHomogeneous s := by
    intro s F hF
    refine isHomogeneous_algHom ev0 hF fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ev0] using MvPolynomial.isHomogeneous_zero (Fin m) k 1
    · simpa [ev0] using MvPolynomial.isHomogeneous_X k j
  let J : Ideal (MvPolynomial (Fin m) k) := I.map ev0.toRingHom
  have hev0_surj : Function.Surjective ev0 := fun g => ⟨incl g, hev0_incl g⟩
  have hJh : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) := by
    intro s g hg
    rcases (Ideal.mem_map_iff_of_surjective _ hev0_surj).mp hg with ⟨F, hFI, rfl⟩
    have hFsum : F = ∑ i ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.homogeneousComponent i F := by
      simpa using (MvPolynomial.sum_homogeneousComponent F).symm
    have hesum : ev0 F = ∑ i ∈ Finset.range (F.totalDegree + 1),
        ev0 (MvPolynomial.homogeneousComponent i F) := by
      conv_lhs => rw [hFsum]; exact map_sum ev0 _ _
    have hdec : (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin m) k) (ev0 F) s : MvPolynomial (Fin m) k) =
        MvPolynomial.homogeneousComponent s (ev0 F) :=
      MvPolynomial.decomposition.decompose'_apply (ev0 F) s
    rw [hdec, hesum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [MvPolynomial.homogeneousComponent_of_mem
      (hev0_hom (MvPolynomial.homogeneousComponent_isHomogeneous i F))]
    split_ifs
    · exact Ideal.mem_map_of_mem _ (MvPolynomial.homogeneousComponent_mem_of_mem hI hFI i)
    · exact Ideal.zero_mem _
  have hmem_iff : ∀ F : MvPolynomial (Fin (m + 1)) k,
      F ∈ I ⊔ Ideal.span {MvPolynomial.X 0} ↔ ev0 F ∈ J := by
    intro F
    constructor
    · intro hF
      rw [Submodule.mem_sup] at hF
      rcases hF with ⟨u, huI, v, hvX, rfl⟩
      rcases Ideal.mem_span_singleton.mp hvX with ⟨r, rfl⟩
      have hv0 : ev0 (MvPolynomial.X 0 * r) = 0 := by simp [ev0]
      rw [map_add, hv0, add_zero]
      exact Ideal.mem_map_of_mem _ huI
    · intro hJ
      rcases (Ideal.mem_map_iff_of_surjective _ hev0_surj).mp hJ with ⟨u, huI, hue⟩
      have h1 : F - incl (ev0 F) ∈ Ideal.span ({MvPolynomial.X 0} : Set _) := hmod_X0 F
      have h2 : u - incl (ev0 u) ∈ Ideal.span ({MvPolynomial.X 0} : Set _) := hmod_X0 u
      rw [hue] at h2
      have hFeq : F = u + ((F - incl (ev0 F)) - (u - incl (ev0 F))) := by ring
      rw [hFeq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left huI)
        (Ideal.mem_sup_right (Ideal.sub_mem _ h1 h2))
  refine ⟨J, hJh, fun t => ?_⟩
  set H1 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k t
  set H0 := MvPolynomial.homogeneousSubmodule (Fin m) k t
  let N1 : Submodule k H1 :=
    ((I ⊔ Ideal.span {MvPolynomial.X 0}).restrictScalars k).comap H1.subtype
  let N0 : Submodule k H0 := (J.restrictScalars k).comap H0.subtype
  let f10 : H1 →ₗ[k] H0 :=
    { toFun := fun x => ⟨ev0 x.1, hev0_hom x.2⟩
      map_add' := fun x y => Subtype.ext (map_add ev0 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (AlgHom.map_smul_of_tower ev0 c x.1) }
  let f01 : H0 →ₗ[k] H1 :=
    { toFun := fun y => ⟨incl y.1, (show y.1.IsHomogeneous t from y.2).rename_isHomogeneous⟩
      map_add' := fun x y => Subtype.ext (map_add incl x.1 y.1)
      map_smul' := fun c y => Subtype.ext (AlgHom.map_smul_of_tower incl c y.1) }
  let e : (H1 ⧸ N1) ≃ₗ[k] (H0 ⧸ N0) :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ N1 ((Submodule.mkQ N0).comp f10) fun x hx =>
        (Submodule.Quotient.mk_eq_zero N0).mpr ((hmem_iff x.1).mp hx))
      (Submodule.liftQ N0 ((Submodule.mkQ N1).comp f01) fun y hy =>
        (Submodule.Quotient.mk_eq_zero N1).mpr ((hmem_iff (incl y.1)).mpr (by
          rwa [hev0_incl])))
      (LinearMap.ext fun z => by
        rcases Submodule.Quotient.mk_surjective N0 z with ⟨y, rfl⟩
        exact congrArg (Submodule.Quotient.mk (p := N0)) (Subtype.ext (hev0_incl y.1)))
      (LinearMap.ext fun z => by
        rcases Submodule.Quotient.mk_surjective N1 z with ⟨x, rfl⟩
        apply (Submodule.Quotient.eq N1).mpr
        have hsub : incl (ev0 x.1) - x.1 = -(x.1 - incl (ev0 x.1)) := by ring
        change incl (ev0 x.1) - x.1 ∈ I ⊔ Ideal.span {MvPolynomial.X 0}
        rw [hsub]
        exact Submodule.neg_mem _ (Ideal.mem_sup_right (hmod_X0 x.1)))
  exact e.finrank_eq

/-- **Hilbert-Serre theorem** for every homogeneous ideal `I ⊂ k[X_0, ..., X_{m-1}]`. -/
private lemma exists_hilbert_poly (k : Type*) [Field k] :
    ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) k)),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) →
      ∃ (p : Polynomial ℚ) (t₀ : ℕ),
        ∀ t : ℕ, t₀ ≤ t → (gradedHilbertFn k I t : ℚ) = p.eval (t : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro I _
    refine ⟨0, 1, fun t ht => ?_⟩
    rw [Polynomial.eval_zero, Nat.cast_eq_zero]
    have hbot : MvPolynomial.homogeneousSubmodule (Fin 0) k t = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      have hf' : f.IsHomogeneous t := hf
      ext α
      have hα : α = 0 := Subsingleton.elim _ _
      subst hα
      rw [MvPolynomial.coeff_zero]
      exact hf'.coeff_eq_zero (by simp; omega)
    unfold gradedHilbertFn
    have : Subsingleton (MvPolynomial.homogeneousSubmodule (Fin 0) k t) :=
      ⟨fun x y => Subtype.ext (by
        have hx : x.1 ∈ (⊥ : Submodule k (MvPolynomial (Fin 0) k)) := hbot ▸ x.2
        have hy : y.1 ∈ (⊥ : Submodule k (MvPolynomial (Fin 0) k)) := hbot ▸ y.2
        rw [Submodule.mem_bot] at hx hy
        rw [hx, hy])⟩
    exact Module.finrank_zero_of_subsingleton
  | succ m ih =>
    intro I hI
    have hwf : WellFounded
        (fun A B : Ideal (MvPolynomial (Fin (m + 1)) k) => B < A) :=
      (inferInstance : IsNoetherianRing (MvPolynomial (Fin (m + 1)) k)).wf
    exact hwf.induction (C := fun I =>
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) →
      ∃ (p : Polynomial ℚ) (t₀ : ℕ),
        ∀ t : ℕ, t₀ ≤ t → (gradedHilbertFn k I t : ℚ) = p.eval (t : ℚ))
      I (fun I ihI hI => by
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X k 0
    have hexact : ∀ t : ℕ, gradedHilbertFn k I (t + 1) =
        gradedHilbertFn k (I ⊔ Ideal.span {MvPolynomial.X 0}) (t + 1) +
        gradedHilbertFn k (colonSingle I (MvPolynomial.X 0)) t :=
      gradedHilbertFn_mul_exact hI hX0
    rcases gradedHilbertFn_mod_X_zero hI with ⟨J, hJh, hJeq⟩
    rcases ih J hJh with ⟨p₁, t₁, hp₁⟩
    set Icol := colonSingle I (MvPolynomial.X 0)
    have hle : I ≤ Icol := le_colonSingle I _
    by_cases heq : I = Icol
    · rcases exists_discrete_antidiff (shiftPoly p₁ 1) with ⟨P, hP⟩
      let c : ℚ := (gradedHilbertFn k I t₁ : ℚ) - P.eval (t₁ : ℚ)
      refine ⟨P + Polynomial.C c, t₁, fun t ht => ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = t₁ + s := ⟨t - t₁, by omega⟩
      induction s with
      | zero => simp [c]
      | succ s ihs =>
        have hstep := hexact (t₁ + s)
        rw [← heq, hJeq] at hstep
        have hstep_q : (gradedHilbertFn k I (t₁ + s + 1) : ℚ) =
            p₁.eval ((t₁ + s + 1 : ℕ) : ℚ) + (gradedHilbertFn k I (t₁ + s) : ℚ) := by
          rw [hstep, Nat.cast_add, hp₁ (t₁ + s + 1) (by omega)]
        have hPev := congrArg (Polynomial.eval ((t₁ + s : ℕ) : ℚ)) hP
        simp only [Polynomial.eval_sub, shiftPoly_eval] at hPev
        have h1s : t₁ + (s + 1) = t₁ + s + 1 := by omega
        rw [h1s, hstep_q, ihs (by omega)]
        simp only [Polynomial.eval_add, Polynomial.eval_C,
          show ((t₁ + s + 1 : ℕ) : ℚ) = ((t₁ + s : ℕ) : ℚ) + 1 by push_cast; ring]
        linarith
    · have hlt : I < Icol := lt_of_le_of_ne hle heq
      have hcol_h := colonSingle_isHomogeneous hI hX0
      rcases ihI Icol hlt hcol_h with ⟨p₂, t₂, hp₂⟩
      refine ⟨p₁ + shiftPoly p₂ (-1), max t₁ t₂ + 1, fun t ht => ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hstep := hexact s
      rw [hJeq] at hstep
      rw [hstep, Nat.cast_add, hp₁ (s + 1) (by omega), hp₂ s (by omega),
        Polynomial.eval_add, shiftPoly_eval,
        show ((s + 1 : ℕ) : ℚ) + -1 = (s : ℚ) by push_cast; ring]) hI

/-- **Graded Prime Filtration**: every homogeneous ideal `I` admits a finite list of shifted
homogeneous primes `(Q, s)` with `I ≤ Q` whose graded Hilbert functions sum to `gradedHilbertFn I`
for large `t`, and in which every minimal prime of `I` appears at least once. -/
private lemma graded_prime_filtration {k : Type*} [Field k] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k)) :
    ∃ (L : List (Ideal (MvPolynomial (Fin m) k) × ℕ)) (t₀ : ℕ),
      (∀ p ∈ L, I ≤ p.1 ∧ p.1.IsPrime ∧
        p.1.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k)) ∧
      (∀ t : ℕ, t₀ ≤ t →
        gradedHilbertFn k I t = (L.map fun p => gradedHilbertFn k p.1 (t - p.2)).sum) ∧
      (∀ Q ∈ I.minimalPrimes, ∃ s : ℕ, (Q, s) ∈ L) := by
  have hwf : WellFounded (fun A B : Ideal (MvPolynomial (Fin m) k) => B < A) :=
    (inferInstance : IsNoetherianRing (MvPolynomial (Fin m) k)).wf
  exact hwf.induction (C := fun I =>
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) →
    ∃ (L : List (Ideal (MvPolynomial (Fin m) k) × ℕ)) (t₀ : ℕ),
      (∀ p ∈ L, I ≤ p.1 ∧ p.1.IsPrime ∧
        p.1.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k)) ∧
      (∀ t : ℕ, t₀ ≤ t →
        gradedHilbertFn k I t = (L.map fun p => gradedHilbertFn k p.1 (t - p.2)).sum) ∧
      (∀ Q ∈ I.minimalPrimes, ∃ s : ℕ, (Q, s) ∈ L)) I (fun I ih hI => by
  by_cases htop : I = ⊤
  · subst htop
    refine ⟨[], 0, by simp, fun t _ => by simp [gradedHilbertFn_top], ?_⟩
    intro Q hQ; exact (hQ.1.1.ne_top (top_le_iff.mp hQ.1.2)).elim
  · by_cases hpr : I.IsPrime
    · refine ⟨[(I, 0)], 0, ?_, fun t _ => by simp, ?_⟩
      · intro p hp; rw [List.mem_singleton] at hp; subst hp; exact ⟨le_rfl, hpr, hI⟩
      · intro Q hQ
        have hQI : Q = I := le_antisymm (hQ.2 ⟨hpr, le_rfl⟩ hQ.1.2) hQ.1.2
        subst hQI; exact ⟨0, List.mem_singleton_self _⟩
    · have hex : ∃ (e : ℕ) (a b : MvPolynomial (Fin m) k),
          a.IsHomogeneous e ∧ a ∉ I ∧ b ∉ I ∧ a * b ∈ I := by
        by_contra hall
        apply hpr
        refine Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem hI htop ?_
        rintro a b ⟨ea, ha⟩ _ hab
        by_contra hnor
        rw [not_or] at hnor
        exact hall ⟨ea, a, b, ha, hnor.1, hnor.2, hab⟩
      rcases hex with ⟨e, a, b, ha, haI, hbI, hab⟩
      let I₁ := I ⊔ Ideal.span {a}
      let I₂ := colonSingle I a
      have hI₁_lt : I < I₁ := lt_of_le_of_ne le_sup_left fun heq =>
        haI (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hI₂_lt : I < I₂ := lt_of_le_of_ne (le_colonSingle I a) fun heq =>
        hbI (heq.symm ▸ hab)
      have hI₁_h : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) :=
        hI.sup (Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _
        (by rintro _ rfl; exact ⟨e, ha⟩))
      have hI₂_h := colonSingle_isHomogeneous hI ha
      rcases ih I₁ hI₁_lt hI₁_h with ⟨L₁, t₁, hL₁_props, hL₁_sum, hL₁_min⟩
      rcases ih I₂ hI₂_lt hI₂_h with ⟨L₂, t₂, hL₂_props, hL₂_sum, hL₂_min⟩
      let L := L₁ ++ L₂.map fun p => (p.1, p.2 + e)
      refine ⟨L, max t₁ (t₂ + e), ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp₁ | hp₂
        · rcases hL₁_props p hp₁ with ⟨hle, hp', hh'⟩
          exact ⟨hI₁_lt.le.trans hle, hp', hh'⟩
        · rcases List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
          rcases hL₂_props q hq with ⟨hle, hp', hh'⟩
          exact ⟨hI₂_lt.le.trans hle, hp', hh'⟩
      · intro t ht
        have hexact := gradedHilbertFn_mul_exact hI ha (t - e)
        rw [show t - e + e = t by omega] at hexact
        rw [hexact, hL₁_sum t (by omega), hL₂_sum (t - e) (by omega)]
        simp only [L, List.map_append, List.sum_append, List.map_map]
        congr 2
        refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply, show t - e - q.2 = t - (q.2 + e) by omega]
      · intro Q hQ
        by_cases haQ : a ∈ Q
        · have hQ₁ : Q ∈ I₁.minimalPrimes :=
            ⟨⟨hQ.1.1, sup_le hQ.1.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haQ))⟩,
              fun R hR hRQ => hQ.2 ⟨hR.1, le_sup_left.trans hR.2⟩ hRQ⟩
          rcases hL₁_min Q hQ₁ with ⟨s, hs⟩
          exact ⟨s, List.mem_append_left _ hs⟩
        · have hI₂Q : I₂ ≤ Q := fun x hx => (hQ.1.1.mem_or_mem (hQ.1.2 hx)).resolve_left haQ
          have hQ₂ : Q ∈ I₂.minimalPrimes :=
            ⟨⟨hQ.1.1, hI₂Q⟩, fun R hR hRQ => hQ.2 ⟨hR.1, hI₂_lt.le.trans hR.2⟩ hRQ⟩
          rcases hL₂_min Q hQ₂ with ⟨s, hs⟩
          exact ⟨s + e, List.mem_append_right _ (List.mem_map.mpr ⟨(Q, s), hs, rfl⟩)⟩) hI

/-- Exact degree and positive integer normalized leading coefficient of the Hilbert polynomial of
every homogeneous prime ideal `P ⊂ k[X_0, ..., X_{m-1}]` over an infinite field `k`. -/
private lemma hilbert_poly_homogeneous_prime {k : Type*} [Field k] [Infinite k] :
    ∀ (r m : ℕ) (P : Ideal (MvPolynomial (Fin m) k)),
      P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) →
      P.IsPrime →
      ringKrullDim (MvPolynomial (Fin m) k ⧸ P) = (r : WithBot ℕ∞) →
      (r = 0 → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → gradedHilbertFn k P t = 0) ∧
      (∀ d : ℕ, r = d + 1 →
        ∃ (p : Polynomial ℚ) (t₀ δ : ℕ),
          1 ≤ δ ∧
          (∀ t : ℕ, t₀ ≤ t → (gradedHilbertFn k P t : ℚ) = p.eval (t : ℚ)) ∧
          (∀ j : ℕ, d < j → p.coeff j = 0) ∧
          (Nat.factorial d : ℚ) * p.coeff d = (δ : ℚ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ihr =>
    intro m P hPh hPp hdP
    have hr0_case : r = 0 → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → gradedHilbertFn k P t = 0 := by
      rintro rfl
      have hirr := irrelIdeal_isHomogeneous_and_isPrime k m
      have hle : P ≤ irrelIdeal k m := homogeneous_le_irrelIdeal hPh hPp.ne_top
      have heq : P = irrelIdeal k m := by
        by_contra hne
        have hlt : P < irrelIdeal k m := lt_of_le_of_ne hle hne
        rcases graded_linear_noether_normalization m (irrelIdeal k m) hirr.1 hirr.2 with
          ⟨rI, _, _, _, hinjI, hintI⟩
        have hdI := ringKrullDim_quotient_noether hirr.2 hinjI hintI
        have := ringKrullDim_quotient_strictAnti hlt hdP hdI hPp hirr.2
        omega
      subst heq
      refine ⟨1, fun t ht => ?_⟩
      unfold gradedHilbertFn
      have htop : (((irrelIdeal k m).restrictScalars k).comap
          (MvPolynomial.homogeneousSubmodule (Fin m) k t).subtype) = ⊤ := by
        ext x; simp only [Submodule.mem_top, iff_true]
        exact isHomogeneous_mem_irrelIdeal x.2 ht
      rw [htop]
      have : Subsingleton (MvPolynomial.homogeneousSubmodule (Fin m) k t ⧸
          (⊤ : Submodule k (MvPolynomial.homogeneousSubmodule (Fin m) k t))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    refine ⟨hr0_case, fun d hrd => ?_⟩
    subst hrd
    rcases exists_hilbert_poly k m P hPh with ⟨p, t₀, hp⟩
    rcases graded_linear_noether_normalization m P hPh hPp with ⟨r', L, _, hLh, hinj, hint⟩
    have hdr' := ringKrullDim_quotient_noether hPp hinj hint
    have hr'eq : r' = d + 1 := Nat.cast_injective (WithBot.coe_injective (hdr'.symm.trans hdP))
    subst hr'eq
    -- Pick linear form `ℓ = L 0 ∉ P` and control `P ⊔ (ℓ)` via `graded_prime_filtration` + `ihr`.
    let ℓ : MvPolynomial (Fin m) k := L 0
    have hℓ_hom : ℓ.IsHomogeneous 1 := hLh 0
    have hℓ_not : ℓ ∉ P := fun hmem => by
      have h0 : ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)) (MvPolynomial.X 0) =
          ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)) 0 := by
        simp [ℓ, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
      exact MvPolynomial.X_ne_zero (0 : Fin (d + 1)) (hinj h0)
    have hcol : colonSingle P ℓ = P := colonSingle_eq_self_of_isPrime hPp hℓ_not
    let I₁ := P ⊔ Ideal.span {ℓ}
    have hI₁_h : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) k) :=
      hPh.sup (Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _
        (by rintro _ rfl; exact ⟨1, hℓ_hom⟩))
    rcases graded_prime_filtration I₁ hI₁_h with ⟨listQ, tF, hlist_props, hlist_sum, _⟩
    -- Every `(Q, s) ∈ listQ` has `P < Q`, hence `ringKrullDim (S ⧸ Q) = rQ ≤ d`.
    have hdiff_poly : ∃ (q : Polynomial ℚ) (t₁ : ℕ),
        (∀ t : ℕ, t₁ ≤ t → (gradedHilbertFn k I₁ t : ℚ) = q.eval (t : ℚ)) ∧
        (d = 0 → q = 0) ∧
        (∀ j : ℕ, d ≤ j → q.coeff j = 0) := by
      have hlist_ind : ∀ sub : List (Ideal (MvPolynomial (Fin m) k) × ℕ),
          (∀ x ∈ sub, x ∈ listQ) →
          ∃ (q : Polynomial ℚ) (t₁ : ℕ),
            (∀ t : ℕ, t₁ ≤ t →
              ((sub.map fun x => gradedHilbertFn k x.1 (t - x.2)).sum : ℚ) = q.eval (t : ℚ)) ∧
            (d = 0 → q = 0) ∧
            (∀ j : ℕ, d ≤ j → q.coeff j = 0) := by
        intro sub
        induction sub with
        | nil => intro _; exact ⟨0, 0, by simp, fun _ => rfl, by simp⟩
        | cons x xs ihxs =>
          intro hsub
          rcases ihxs (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) with
            ⟨q₂, t₂, hq₂_ev, hq₂_z, hq₂_c⟩
          rcases hlist_props x (hsub x (List.mem_cons_self ..)) with ⟨hI₁x, hxp, hxh⟩
          have hPx : P < x.1 := lt_of_le_of_ne (le_sup_left.trans hI₁x) fun heq =>
            hℓ_not (heq.symm ▸ hI₁x (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          rcases graded_linear_noether_normalization m x.1 hxh hxp with
            ⟨rx, _, _, _, hinjx, hintx⟩
          have hdrx := ringKrullDim_quotient_noether hxp hinjx hintx
          have hrx_lt : rx < d + 1 :=
            ringKrullDim_quotient_strictAnti hPx hdP hdrx hPp hxp
          have hihx := ihr rx hrx_lt m x.1 hxh hxp hdrx
          by_cases hrx0 : rx = 0
          · rcases hihx.1 hrx0 with ⟨tx, htx⟩
            refine ⟨q₂, max t₂ (tx + x.2), fun t ht => ?_, hq₂_z, hq₂_c⟩
            simp only [List.map_cons, List.sum_cons, htx (t - x.2) (by omega), zero_add,
              hq₂_ev t (by omega)]
          · obtain ⟨dx, rfl⟩ : ∃ dx, rx = dx + 1 := ⟨rx - 1, by omega⟩
            rcases hihx.2 dx rfl with ⟨px, tx, _, _, hpx_ev, hpx_gt, _⟩
            let q₁ := shiftPoly px (-(x.2 : ℚ))
            have hq₁_gt := (shiftPoly_coeff_preserve hpx_gt (-(x.2 : ℚ))).1
            refine ⟨q₁ + q₂, max t₂ (tx + x.2), fun t ht => ?_,
              fun hd0 => by omega, fun j hj => ?_⟩
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add,
                hpx_ev (t - x.2) (by omega), hq₂_ev t (by omega), Polynomial.eval_add,
                q₁, shiftPoly_eval]
              congr 2
              rw [Nat.cast_sub (by omega)]; ring
            · rw [Polynomial.coeff_add, hq₁_gt j (by omega), hq₂_c j hj, add_zero]
      rcases hlist_ind listQ (fun _ h => h) with ⟨q, t₁, hq_ev, hq_z, hq_c⟩
      exact ⟨q, max tF t₁, fun t ht => by rw [hlist_sum t (by omega), hq_ev t (by omega)],
        hq_z, hq_c⟩
    rcases hdiff_poly with ⟨q, t₁, hq_ev, hq_z, hq_c⟩
    -- Therefore `shiftPoly p 1 - p = shiftPoly q 1`, giving `∀ j > d, p.coeff j = 0`.
    have hp_diff : shiftPoly p 1 - p = shiftPoly q 1 := by
      refine rat_poly_eq_of_eventually_eq (t₀ := max t₀ t₁) fun t ht => ?_
      have hex := gradedHilbertFn_mul_exact hPh hℓ_hom t
      rw [hcol] at hex
      rw [Polynomial.eval_sub, shiftPoly_eval, shiftPoly_eval,
        show (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) by push_cast; ring,
        ← hp (t + 1) (by omega), ← hp t (by omega), ← hq_ev (t + 1) (by omega), hex]
      push_cast; ring
    have hp_gt : ∀ j : ℕ, d < j → p.coeff j = 0 := by
      by_contra hex_j
      have hdeg_gt : d < p.natDegree := by
        by_contra hle
        exact hex_j fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hlead_ne : p.coeff p.natDegree ≠ 0 := fun h0 => by
        have : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
        simp [this] at hdeg_gt
      obtain ⟨k', hk'⟩ : ∃ k', p.natDegree = k' + 1 := ⟨p.natDegree - 1, by omega⟩
      have hgt_p : ∀ j : ℕ, k' + 1 < j → p.coeff j = 0 := fun j hj =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hds := (diff_shift_coeff (p := shiftPoly p 1) (d := k')
        ((shiftPoly_coeff_preserve hgt_p 1).1) 1).2
      have hsh_cancel : shiftPoly (shiftPoly p 1) (-(1 : ℚ)) = p := by
        refine rat_poly_eq_of_eventually_eq (t₀ := 0) fun t _ => by simp [shiftPoly_eval]
      simp only [Nat.cast_one, one_mul, hsh_cancel, (shiftPoly_coeff_preserve hgt_p 1).2,
        hp_diff] at hds
      have hq_zero : (shiftPoly q 1).coeff k' = 0 := by
        by_cases hd0 : d = 0
        · rw [hq_z hd0]; simp [shiftPoly]
        · have hq_gt' : ∀ j : ℕ, d - 1 < j → q.coeff j = 0 := fun j hj => hq_c j (by omega)
          exact (shiftPoly_coeff_preserve hq_gt' 1).1 k' (by omega)
      rw [hq_zero, mul_zero] at hds
      have hfac_ne : (Nat.factorial (k' + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact hlead_ne (hk' ▸ (mul_eq_zero.mp hds.symm).resolve_left hfac_ne)
    -- Lower bound `Nat.choose (t + d) d ≤ gradedHilbertFn k P t` from injective `L`-evaluation.
    have hlow : ∀ t : ℕ, Nat.choose (t + d) d ≤ gradedHilbertFn k P t := by
      intro t
      rw [← finrank_homogeneousSubmodule_succ k d t]
      set HA := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k t
      set HS := MvPolynomial.homogeneousSubmodule (Fin m) k t
      let NP : Submodule k HS := (P.restrictScalars k).comap HS.subtype
      have : Module.Finite k HS := finiteDimensional_homogeneousSubmodule k m t
      have : Module.Finite k (HS ⧸ NP) := Module.Finite.quotient k NP
      let emb : HA →ₗ[k] (HS ⧸ NP) :=
        { toFun := fun f => Submodule.Quotient.mk
            ⟨MvPolynomial.aeval L f.1, isHomogeneous_aeval_one f.2 L hLh⟩
          map_add' := fun f g => by
            rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ f.1 g.1)
          map_smul' := fun c f => by
            rw [← Submodule.Quotient.mk_smul]; congr 1
            exact Subtype.ext (AlgHom.map_smul_of_tower _ c f.1) }
      have hemb_inj : Function.Injective emb := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro f hf
        have hmem : MvPolynomial.aeval L f.1 ∈ P :=
          (Submodule.Quotient.mk_eq_zero NP).mp hf
        have h0 : ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)) f.1 =
            ((Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L)) 0 := by
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        exact Subtype.ext (hinj h0)
      exact LinearMap.finrank_le_finrank_of_injective hemb_inj
    -- Compare normalized degree-`d` leading coefficients: `1 ≤ d! * p.coeff d`, and it is an int.
    let bPoly := shiftPoly (binomPoly d) (d : ℚ)
    have hb_gt := (shiftPoly_coeff_preserve (binomPoly_natDegree_and_lead d).2.1 (d : ℚ)).1
    have hb_lead := (shiftPoly_coeff_preserve (binomPoly_natDegree_and_lead d).2.1 (d : ℚ)).2
    have hcoeff_ge : (binomPoly d).coeff d ≤ p.coeff d := by
      rw [← hb_lead]
      refine coeff_le_of_eventually_le hb_gt hp_gt (t₀ := t₀) fun t ht => ?_
      rw [← hp t ht]
      have hbev : bPoly.eval (t : ℚ) = (Nat.choose (t + d) d : ℚ) := by
        simp only [bPoly, shiftPoly_eval,
          show (t : ℚ) + (d : ℚ) = ((t + d : ℕ) : ℚ) by push_cast; ring,
          binomPoly_eval_nat]
      rw [hbev]
      exact_mod_cast hlow t
    have hlead_ge1 : (1 : ℚ) ≤ (Nat.factorial d : ℚ) * p.coeff d := by
      rw [← (binomPoly_natDegree_and_lead d).2.2]
      exact mul_le_mul_of_nonneg_left hcoeff_ge (Nat.cast_nonneg _)
    rcases normLead_is_int_of_eventually_int d p t₀ hp_gt
      (fun t ht => ⟨(gradedHilbertFn k P t : ℤ), by rw [← hp t ht]; simp⟩) with ⟨z, hz⟩
    have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hlead_ge1)
    let δ : ℕ := z.toNat
    have hδ1 : 1 ≤ δ := by omega
    have hδz : (δ : ℚ) = (z : ℚ) := by
      have : (δ : ℤ) = z := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    exact ⟨p, t₀, δ, hδ1, hp, hp_gt, hδz ▸ hz⟩

/-- Uniqueness of projective degree `HasProjectiveDegree k V d δ`. -/
private lemma hasProjectiveDegree_unique {k : Type*} [Field k] {n d δ₁ δ₂ : ℕ}
    {V : Set (Fin n → k)}
    (h₁ : HasProjectiveDegree k V d δ₁) (h₂ : HasProjectiveDegree k V d δ₂) :
    δ₁ = δ₂ := by
  rcases h₁ with ⟨_, p₁, t₁, hev₁, _, hl₁⟩
  rcases h₂ with ⟨_, p₂, t₂, hev₂, _, hl₂⟩
  have hp : p₁ = p₂ := rat_poly_eq_of_eventually_eq (t₀ := max t₁ t₂) fun t ht => by
    rw [← hev₁ t (by omega), ← hev₂ t (by omega)]
  subst hp
  exact Nat.cast_injective (R := ℚ) (hl₁.symm.trans hl₂)

/-- Existence of `HasProjectiveDegree k Z d δ` for every `d`-dimensional irreducible algebraic set
`Z ⊆ k^n` over an algebraically closed field `k`. -/
private lemma exists_hasProjectiveDegree {k : Type*} [Field k] [IsAlgClosed k] {n d : ℕ}
    {Z : Set (Fin n → k)} (hZ : IsIrredAlgebraic Z) (hd : HasAlgDim Z d) :
    ∃ δ : ℕ, HasProjectiveDegree k Z d δ := by
  have hPh := projClosureIdeal_isHomogeneous Z
  rcases projClosureIdeal_isPrime hZ with ⟨hPp, hX0⟩
  have hdehom : dehomIdeal (projClosureIdeal Z) = MvPolynomial.vanishingIdeal k Z := by
    rw [projClosureIdeal_eq_homogIdeal, dehomIdeal_homogIdeal]
  have hd_aff : ringKrullDim (MvPolynomial (Fin n) k ⧸ dehomIdeal (projClosureIdeal Z)) =
      (d : WithBot ℕ∞) := by
    rw [hdehom]; exact (hasAlgDim_iff_ringKrullDim hZ.2.1 d).mp hd
  have hdP := ringKrullDim_quotient_homogPrime_eq_succ hPh hPp hX0 hd_aff
  rcases (hilbert_poly_homogeneous_prime (d + 1) (n + 1) (projClosureIdeal Z) hPh hPp hdP).2 d rfl
    with ⟨p, t₀, δ, hδ1, hev, hgt, hlead⟩
  exact ⟨δ, hδ1, p, t₀, hev, hgt, hlead⟩

/-- Full affine space `Set.univ : Set (Fin n → k)` has projective degree `1`. -/
private lemma hasProjectiveDegree_univ (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    HasProjectiveDegree k (Set.univ : Set (Fin n → k)) n 1 := by
  have hbot : projClosureIdeal (Set.univ : Set (Fin n → k)) = ⊥ := by
    rw [projClosureIdeal_eq_homogIdeal, vanishingIdeal_univ_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro F hF
    rw [mem_homogIdeal_iff] at hF
    have hsum : F = ∑ e ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.homogeneousComponent e F := by
      simpa using (MvPolynomial.sum_homogeneousComponent F).symm
    rw [hsum]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h0 : dehomMap k n (MvPolynomial.homogeneousComponent e F) = 0 := hF e
    have := X_zero_pow_mul_homogenizePoly_dehomMap
      (MvPolynomial.homogeneousComponent_isHomogeneous e F)
    rw [h0] at this
    have hh0 : homogenizePoly (0 : MvPolynomial (Fin n) k) = 0 := by simp [homogenizePoly]
    rw [hh0, mul_zero] at this
    exact this.symm
  let p : Polynomial ℚ := shiftPoly (binomPoly n) (n : ℚ)
  have hsh := shiftPoly_coeff_preserve (binomPoly_natDegree_and_lead n).2.1 (n : ℚ)
  refine ⟨le_rfl, p, 0, fun t _ => ?_, hsh.1, ?_⟩
  · rw [projHilbertFn_eq_gradedHilbertFn, hbot, gradedHilbertFn_bot_succ]
    simp only [p, shiftPoly_eval,
      show (t : ℚ) + (n : ℚ) = ((t + n : ℕ) : ℚ) by push_cast; ring,
      binomPoly_eval_nat]
  · rw [hsh.2, (binomPoly_natDegree_and_lead n).2.2, Nat.cast_one]

/-- **Affine hypersurface Bezout step**: if `Z ⊆ k^n` is irreducible algebraic of dimension
`d ≥ 1` and projective degree `δ`, and `f ∈ k[x_0, ..., x_{n-1}]` has `1 ≤ f.totalDegree` and does
not vanish identically on `Z`, then `Z ∩ zeroLocus {f}` is a finite union of `(d - 1)`-dimensional
irreducible algebraic sets `W ∈ Ws` whose projective degrees satisfy
`∑ W ∈ Ws, deg(W) ≤ f.totalDegree * δ`. -/
private lemma affine_hypersurface_bezout_step {k : Type*} [Field k] [IsAlgClosed k]
    {n d δ : ℕ} (hd1 : 1 ≤ d) {Z : Set (Fin n → k)}
    (hZ : IsIrredAlgebraic Z) (hZd : HasAlgDim Z d) (hZdeg : HasProjectiveDegree k Z d δ)
    {f : MvPolynomial (Fin n) k} (hfe : 1 ≤ f.totalDegree)
    (hnot : ¬ Z ⊆ zeroLocus {f}) :
    ∃ (Ws : Finset (Set (Fin n → k))) (degW : Set (Fin n → k) → ℕ),
      (Z ∩ zeroLocus {f} = ⋃ W ∈ Ws, W) ∧
      (∀ W ∈ Ws, IsIrredAlgebraic W ∧ HasAlgDim W (d - 1) ∧
        HasProjectiveDegree k W (d - 1) (degW W)) ∧
      ∑ W ∈ Ws, degW W ≤ f.totalDegree * δ := by
  set e := f.totalDegree
  set P := projClosureIdeal Z
  have hPh := projClosureIdeal_isHomogeneous Z
  rcases projClosureIdeal_isPrime hZ with ⟨hPp, hPX0⟩
  have hdehomP : dehomIdeal P = MvPolynomial.vanishingIdeal k Z := by
    dsimp only [P]; rw [projClosureIdeal_eq_homogIdeal, dehomIdeal_homogIdeal]
  have hdP : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞) :=
    ringKrullDim_quotient_homogPrime_eq_succ hPh hPp hPX0
      (hdehomP ▸ (hasAlgDim_iff_ringKrullDim hZ.2.1 d).mp hZd)
  let G : MvPolynomial (Fin (n + 1)) k := homogenizePoly f
  have hGh : G.IsHomogeneous e := homogenizePoly_isHomogeneous f
  have hf_not : f ∉ MvPolynomial.vanishingIdeal k Z := fun hmem =>
    hnot fun x hx _ hf' => by
      rw [Set.mem_singleton_iff.mp hf']
      exact mem_vanishingIdeal_iff'.mp hmem x hx
  have hGP : G ∉ P := by
    rw [mem_projClosureIdeal_of_isHomogeneous hGh, dehomMap_homogenizePoly]
    exact hf_not
  -- Compute normalized degree-`(d - 1)` coefficient of `I := P ⊔ Ideal.span {G}` as `e * δ`.
  let I := P ⊔ Ideal.span {G}
  have hIh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    hPh.sup (Ideal.homogeneous_span (𝒜 := MvPolynomial.homogeneousSubmodule _ k) _
        (by rintro _ rfl; exact ⟨e, hGh⟩))
  have hcol : colonSingle P G = P := colonSingle_eq_self_of_isPrime hPp hGP
  rcases hZdeg with ⟨_, pP, tP, hpP_ev, hpP_gt, hpP_lead⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let pI : Polynomial ℚ := pP - shiftPoly pP (-(e : ℚ))
  have hpI_ev : ∀ t : ℕ, tP + e ≤ t → (gradedHilbertFn k I t : ℚ) = pI.eval (t : ℚ) := by
    intro t ht
    have hex := gradedHilbertFn_mul_exact hPh hGh (t - e)
    rw [show t - e + e = t by omega, hcol] at hex
    simp only [pI, Polynomial.eval_sub, shiftPoly_eval,
      show (t : ℚ) + -(e : ℚ) = ((t - e : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; ring,
      ← hpP_ev t (by omega), ← hpP_ev (t - e) (by omega),
      projHilbertFn_eq_gradedHilbertFn, hex]
    push_cast; ring
  rcases diff_shift_coeff (p := pP) (d := d') hpP_gt e with ⟨hpI_gt, hpI_lead⟩
  rw [hpP_lead] at hpI_lead
  -- Apply `graded_prime_filtration` to `I`.
  rcases graded_prime_filtration I hIh with ⟨L, tF, hL_props, hL_sum, hL_min⟩
  -- For every homogeneous prime `Q` with `I ≤ Q`, associate its `d'`-th normalized lead (a `ℕ`).
  have hQ_poly : ∀ Q : Ideal (MvPolynomial (Fin (n + 1)) k),
      I ≤ Q → Q.IsPrime →
      Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) →
      ∃ (pQ : Polynomial ℚ) (tQ cQ : ℕ),
        (∀ t : ℕ, tQ ≤ t → (gradedHilbertFn k Q t : ℚ) = pQ.eval (t : ℚ)) ∧
        (∀ j : ℕ, d' < j → pQ.coeff j = 0) ∧
        (Nat.factorial d' : ℚ) * pQ.coeff d' = (cQ : ℚ) ∧
        (Q ∈ I.minimalPrimes → 1 ≤ cQ) := by
    intro Q hIQ hQp hQh
    have hPQ : P < Q := lt_of_le_of_ne (le_sup_left.trans hIQ) fun heq =>
      hGP (heq.symm ▸ hIQ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    rcases graded_linear_noether_normalization (n + 1) Q hQh hQp with ⟨rQ, _, _, _, hinjQ, hintQ⟩
    have hdrQ := ringKrullDim_quotient_noether hQp hinjQ hintQ
    have hrQ_lt : rQ < d' + 2 :=
      ringKrullDim_quotient_strictAnti hPQ hdP hdrQ hPp hQp
    have hhp := hilbert_poly_homogeneous_prime rQ (n + 1) Q hQh hQp hdrQ
    by_cases hrQ0 : rQ = 0
    · rcases hhp.1 hrQ0 with ⟨tQ, htQ⟩
      refine ⟨0, tQ, 0, fun t ht => by simp [htQ t ht], by simp, by simp, fun hmin => ?_⟩
      have hunm := (minimalPrimes_homogeneous_hypersurface_unmixed
        hPh hPp hdP hGh hfe hGP hmin).2.2
      rw [hdrQ, hrQ0] at hunm
      have : 0 = d' + 1 := Nat.cast_injective (WithBot.coe_injective hunm)
      omega
    · obtain ⟨dQ, rfl⟩ : ∃ dQ, rQ = dQ + 1 := ⟨rQ - 1, by omega⟩
      rcases hhp.2 dQ rfl with ⟨pQ, tQ, δQ, hδQ1, hpQ_ev, hpQ_gt, hpQ_lead⟩
      by_cases hdeq : dQ = d'
      · subst hdeq
        exact ⟨pQ, tQ, δQ, hpQ_ev, hpQ_gt, hpQ_lead, fun _ => hδQ1⟩
      · have hlt' : dQ < d' := by omega
        refine ⟨pQ, tQ, 0, hpQ_ev, fun j hj => hpQ_gt j (by omega),
          by rw [hpQ_gt d' hlt', mul_zero, Nat.cast_zero], fun hmin => ?_⟩
        have hunm := (minimalPrimes_homogeneous_hypersurface_unmixed
          hPh hPp hdP hGh hfe hGP hmin).2.2
        rw [hdrQ] at hunm
        have : dQ + 1 = d' + 1 := Nat.cast_injective (WithBot.coe_injective hunm)
        omega
  -- Inductively compute the sum of degree-`d'` normalized leading coefficients along `L`.
  classical
  let cOf : Ideal (MvPolynomial (Fin (n + 1)) k) → ℕ := fun Q =>
    sSup {c : ℕ | ∃ (pQ : Polynomial ℚ) (tQ : ℕ),
      (∀ t : ℕ, tQ ≤ t → (gradedHilbertFn k Q t : ℚ) = pQ.eval (t : ℚ)) ∧
      (Nat.factorial d' : ℚ) * pQ.coeff d' = (c : ℚ)}
  have hcOf_eq : ∀ {Q : Ideal (MvPolynomial (Fin (n + 1)) k)}
      {pQ : Polynomial ℚ} {tQ cQ : ℕ},
      (∀ t : ℕ, tQ ≤ t → (gradedHilbertFn k Q t : ℚ) = pQ.eval (t : ℚ)) →
      (Nat.factorial d' : ℚ) * pQ.coeff d' = (cQ : ℚ) →
      cOf Q = cQ := by
    intro Q pQ tQ cQ hev hlead
    have hset : {c : ℕ | ∃ (p' : Polynomial ℚ) (t' : ℕ),
        (∀ t : ℕ, t' ≤ t → (gradedHilbertFn k Q t : ℚ) = p'.eval (t : ℚ)) ∧
        (Nat.factorial d' : ℚ) * p'.coeff d' = (c : ℚ)} = {cQ} := by
      ext c; rw [Set.mem_singleton_iff]
      refine ⟨fun ⟨p', t', hev', hl'⟩ => ?_, fun hc => hc ▸ ⟨pQ, tQ, hev, hlead⟩⟩
      have hp : p' = pQ := rat_poly_eq_of_eventually_eq (t₀ := max tQ t') fun t ht => by
        rw [← hev' t (by omega), ← hev t (by omega)]
      subst hp
      exact Nat.cast_injective (R := ℚ) (hl'.symm.trans hlead)
    dsimp only [cOf]; rw [hset, csSup_singleton]
  have hL_lead_eq : (L.map fun x => cOf x.1).sum = e * δ := by
    have hsub_poly : ∀ sub : List (Ideal (MvPolynomial (Fin (n + 1)) k) × ℕ),
        (∀ x ∈ sub, x ∈ L) →
        ∃ (pS : Polynomial ℚ) (tS : ℕ),
          (∀ t : ℕ, tS ≤ t →
            ((sub.map fun x => gradedHilbertFn k x.1 (t - x.2)).sum : ℚ) = pS.eval (t : ℚ)) ∧
          (∀ j : ℕ, d' < j → pS.coeff j = 0) ∧
          (Nat.factorial d' : ℚ) * pS.coeff d' = ((sub.map fun x => cOf x.1).sum : ℚ) := by
      intro sub
      induction sub with
      | nil => intro _; exact ⟨0, 0, by simp, by simp, by simp⟩
      | cons x xs ihxs =>
        intro hsub
        rcases ihxs (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) with
          ⟨p₂, t₂, hp₂_ev, hp₂_gt, hp₂_lead⟩
        rcases hL_props x (hsub x (List.mem_cons_self ..)) with ⟨hIx, hxp, hxh⟩
        rcases hQ_poly x.1 hIx hxp hxh with ⟨p₁, t₁, c₁, hp₁_ev, hp₁_gt, hp₁_lead, _⟩
        have hc₁ : cOf x.1 = c₁ := hcOf_eq hp₁_ev hp₁_lead
        let p₁s := shiftPoly p₁ (-(x.2 : ℚ))
        have hsh := shiftPoly_coeff_preserve hp₁_gt (-(x.2 : ℚ))
        refine ⟨p₁s + p₂, max t₂ (t₁ + x.2), fun t ht => ?_,
          fun j hj => by rw [Polynomial.coeff_add, hsh.1 j hj, hp₂_gt j hj, add_zero], ?_⟩
        · simp only [List.map_cons, List.sum_cons, Nat.cast_add,
            hp₁_ev (t - x.2) (by omega), hp₂_ev t (by omega), Polynomial.eval_add,
            p₁s, shiftPoly_eval]
          congr 2; rw [Nat.cast_sub (by omega)]; ring
        · simp only [List.map_cons, List.sum_cons, Nat.cast_add,
            Polynomial.coeff_add, mul_add, hp₂_lead, hc₁]
          rw [show p₁s.coeff d' = p₁.coeff d' from hsh.2, hp₁_lead]
    rcases hsub_poly L (fun _ h => h) with ⟨pS, tS, hpS_ev, _, hpS_lead⟩
    have hp_eq : pS = pI := rat_poly_eq_of_eventually_eq (t₀ := max (tP + e) (max tF tS))
      fun t ht => by
        rw [← hpS_ev t (by omega), ← hL_sum t (by omega), hpI_ev t (by omega)]
    rw [hp_eq, hpI_lead, ← Nat.cast_mul] at hpS_lead
    exact Nat.cast_injective (R := ℚ) hpS_lead.symm
  -- Bound the sum over the `Finset` of distinct first components of `L`, hence over minimal primes
  -- of `I` not containing `X_0`.
  let Qfin : Finset (Ideal (MvPolynomial (Fin (n + 1)) k)) :=
    (L.map Prod.fst).toFinset
  have hfin_le_list : ∀ sub : List (Ideal (MvPolynomial (Fin (n + 1)) k)),
      ∑ Q ∈ sub.toFinset, cOf Q ≤ (sub.map cOf).sum := by
    intro sub
    induction sub with
    | nil => simp
    | cons Q Qs ihQ =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hmem : Q ∈ Qs.toFinset
      · rw [Finset.insert_eq_of_mem hmem]; omega
      · rw [Finset.sum_insert hmem]; omega
  have hQfin_le : ∑ Q ∈ Qfin, cOf Q ≤ e * δ := by
    have h := hfin_le_list (L.map Prod.fst)
    rw [List.map_map] at h
    exact h.trans hL_lead_eq.le
  let Maff : Finset (Ideal (MvPolynomial (Fin (n + 1)) k)) :=
    Qfin.filter fun Q => Q ∈ I.minimalPrimes ∧ MvPolynomial.X 0 ∉ Q
  have hMaff_le : ∑ Q ∈ Maff, cOf Q ≤ e * δ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Qfin)
      fun _ _ _ => Nat.zero_le _).trans hQfin_le
  -- Map `Q ∈ Maff` injectively to `W(Q) := MvPolynomial.zeroLocus k (dehomIdeal Q)`.
  let Wof : Ideal (MvPolynomial (Fin (n + 1)) k) → Set (Fin n → k) :=
    fun Q => MvPolynomial.zeroLocus k (dehomIdeal Q)
  have hMaff_props : ∀ Q ∈ Maff,
      projClosureIdeal (Wof Q) = Q ∧
      IsIrredAlgebraic (Wof Q) ∧
      HasAlgDim (Wof Q) d' ∧
      HasProjectiveDegree k (Wof Q) d' (cOf Q) := by
    intro Q hQ
    have hQ' := (Finset.mem_filter.mp hQ).2
    rcases minimalPrimes_homogeneous_hypersurface_unmixed hPh hPp hdP hGh hfe hGP hQ'.1 with
      ⟨hQp, hQh, hdQ⟩
    rcases homogIdeal_dehomIdeal hQh hQp hQ'.2 with ⟨hQ_hom, hdehom_p⟩
    have : (dehomIdeal Q).IsPrime := hdehom_p
    have hvi : MvPolynomial.vanishingIdeal k (Wof Q) = dehomIdeal Q :=
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (dehomIdeal Q)
    have hpci : projClosureIdeal (Wof Q) = Q := by
      rw [projClosureIdeal_eq_homogIdeal, hvi, hQ_hom]
    have hWi : IsIrredAlgebraic (Wof Q) := isIrredAlgebraic_zeroLocus_prime (P := dehomIdeal Q)
    rcases exists_hasAlgDim_of_nonempty hWi.2.1 hWi.1 with ⟨dW, _, hdW⟩
    have hdW_kr : ringKrullDim (MvPolynomial (Fin n) k ⧸ dehomIdeal Q) = (dW : WithBot ℕ∞) := by
      rw [← hvi]; exact (hasAlgDim_iff_ringKrullDim hWi.2.1 dW).mp hdW
    have hdQ' := ringKrullDim_quotient_homogPrime_eq_succ hQh hQp hQ'.2 hdW_kr
    have hdW_eq : dW = d' := by
      have heq := hdQ'.symm.trans hdQ
      have : dW + 1 = d' + 1 := Nat.cast_injective (WithBot.coe_injective heq)
      omega
    subst hdW_eq
    rcases hQ_poly Q hQ'.1.1.2 hQp hQh with ⟨pQ, tQ, cQ, hpQ_ev, hpQ_gt, hpQ_lead, hpQ_pos⟩
    have hcQ : cOf Q = cQ := hcOf_eq hpQ_ev hpQ_lead
    refine ⟨hpci, hWi, hdW, ?_⟩
    rw [hcQ]
    refine ⟨hpQ_pos hQ'.1, pQ, tQ, fun t ht => ?_, hpQ_gt, hpQ_lead⟩
    rw [projHilbertFn_eq_gradedHilbertFn, hpci, hpQ_ev t ht]
  let Ws : Finset (Set (Fin n → k)) := Maff.image Wof
  let degW : Set (Fin n → k) → ℕ := fun W => cOf (projClosureIdeal W)
  have hinjOn : Set.InjOn Wof (Maff : Set (Ideal (MvPolynomial (Fin (n + 1)) k))) :=
    fun Q₁ h₁ Q₂ h₂ heq => by
      rw [← (hMaff_props Q₁ h₁).1, ← (hMaff_props Q₂ h₂).1, heq]
  refine ⟨Ws, degW, ?_, ?_, ?_⟩
  · -- `Z ∩ zeroLocus {f} = ⋃ W ∈ Ws, W`.
    apply Set.Subset.antisymm
    · rintro x ⟨hxZ, hxf⟩
      -- Maximal ideal `𝔪_x = ker (eval x)` contains `I(Z) ⊔ (f)`, hence contains a minimal prime
      -- `q` of `I(Z) ⊔ (f)`, whose `homogIdeal q` is in `Maff` with `x ∈ Wof (homogIdeal q)`.
      let mx : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (MvPolynomial.eval x)
      have hmx_p : mx.IsPrime := RingHom.ker_isPrime _
      let J : Ideal (MvPolynomial (Fin n) k) :=
        MvPolynomial.vanishingIdeal k Z ⊔ Ideal.span {f}
      have hJmx : J ≤ mx := sup_le
        (fun g hg => mem_vanishingIdeal_iff'.mp hg x hxZ)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hxf f rfl)))
      rcases Ideal.exists_minimalPrimes_le hJmx with ⟨q, hq_min, hq_mx⟩
      let Q := homogIdeal q
      rcases homogIdeal_isPrime q hq_min.1.1 with ⟨hQp, hQX0⟩
      have hIQ : I ≤ Q := sup_le
        (by
          dsimp only [P]; rw [projClosureIdeal_eq_homogIdeal]
          exact Ideal.span_mono fun _ ⟨g, hg, hF⟩ => ⟨g, le_sup_left.trans hq_min.1.2 hg, hF⟩)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.subset_span ⟨f, hq_min.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)), rfl⟩)))
      have hQ_min : Q ∈ I.minimalPrimes := by
        refine ⟨⟨hQp, hIQ⟩, fun R hR hRQ => ?_⟩
        have hRX0 : MvPolynomial.X 0 ∉ R := fun hm => hQX0 (hRQ hm)
        let Rc := (R.homogeneousCore (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).toIdeal
        have hRc_p : Rc.IsPrime := hR.1.homogeneousCore
        have hRc_h : Rc.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
          (R.homogeneousCore _).isHomogeneous
        have hRc_le : Rc ≤ R := R.toIdeal_homogeneousCore_le _
        have hIRc : I ≤ Rc := by
          rw [← hIh.toIdeal_homogeneousCore_eq_self]
          exact Ideal.homogeneousCore_mono _ hR.2
        have hRcX0 : MvPolynomial.X 0 ∉ Rc := fun hm => hRX0 (hRc_le hm)
        rcases homogIdeal_dehomIdeal hRc_h hRc_p hRcX0 with ⟨hRc_eq, hdRc_p⟩
        have hJdRc : J ≤ dehomIdeal Rc := sup_le
          (by
            rw [← hdehomP]
            exact Ideal.map_mono (le_sup_left.trans hIRc))
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
            rw [← dehomMap_homogenizePoly f]
            exact Ideal.mem_map_of_mem _ (hIRc (Ideal.mem_sup_right (Ideal.subset_span rfl))))))
        have hdRc_q : dehomIdeal Rc ≤ q := by
          rw [← dehomIdeal_homogIdeal q]
          exact Ideal.map_mono (hRc_le.trans hRQ)
        have hq_le : q ≤ dehomIdeal Rc := hq_min.2 ⟨hdRc_p, hJdRc⟩ hdRc_q
        calc Q = homogIdeal q := rfl
          _ ≤ homogIdeal (dehomIdeal Rc) :=
            Ideal.span_mono fun _ ⟨g, hg, hF⟩ => ⟨g, hq_le hg, hF⟩
          _ = Rc := hRc_eq
          _ ≤ R := hRc_le
      rcases hL_min Q hQ_min with ⟨s, hs⟩
      have hQMaff : Q ∈ Maff := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(Q, s), hs, rfl⟩), hQ_min, hQX0⟩
      refine Set.mem_iUnion₂.mpr ⟨Wof Q, Finset.mem_image_of_mem _ hQMaff, ?_⟩
      change x ∈ MvPolynomial.zeroLocus k (dehomIdeal Q)
      rw [dehomIdeal_homogIdeal, MvPolynomial.mem_zeroLocus_iff]
      intro g hg
      rw [MvPolynomial.aeval_eq_eval]
      exact hq_mx hg
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨_, hW, hxW⟩
      rcases Finset.mem_image.mp hW with ⟨Q, hQM, rfl⟩
      have hIQ : I ≤ Q := (Finset.mem_filter.mp hQM).2.1.1.2
      rw [MvPolynomial.mem_zeroLocus_iff] at hxW
      refine ⟨?_, fun g hg => ?_⟩
      · rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hZ.2.1,
          MvPolynomial.mem_zeroLocus_iff]
        intro g hg
        rw [← hdehomP] at hg
        exact hxW g (Ideal.map_mono (le_sup_left.trans hIQ) hg)
      · rw [Set.mem_singleton_iff.mp hg, ← MvPolynomial.aeval_eq_eval]
        refine hxW f ?_
        rw [← dehomMap_homogenizePoly f]
        exact Ideal.mem_map_of_mem _ (hIQ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨Q, hQM, rfl⟩
    rcases hMaff_props Q hQM with ⟨hpci, hWi, hdW, hdegQ⟩
    exact ⟨hWi, hdW, by dsimp only [degW]; rwa [hpci]⟩
  · rw [Finset.sum_image hinjOn]
    have heq : ∑ Q ∈ Maff, degW (Wof Q) = ∑ Q ∈ Maff, cOf Q :=
      Finset.sum_congr rfl fun Q hQ => by dsimp only [degW]; rw [(hMaff_props Q hQ).1]
    rw [heq]
    exact hMaff_le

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
  classical
  rcases hV with ⟨F, hFD, hVF⟩
  -- Iterative hypersurface slicing terminated by `μ(L) = ∑ (Z, d, δ) ∈ L, δ * (D + 1) ^ d`.
  let entryValid : Set (Fin n → k) × ℕ × ℕ → Prop := fun t =>
    IsIrredAlgebraic t.1 ∧ t.2.1 ≤ n ∧ HasAlgDim t.1 t.2.1 ∧ HasProjectiveDegree k t.1 t.2.1 t.2.2
  let weight : List (Set (Fin n → k) × ℕ × ℕ) → ℕ :=
    fun L => (L.map fun t => t.2.2 * (D + 1) ^ t.2.1).sum
  let bezSum : List (Set (Fin n → k) × ℕ × ℕ) → ℕ :=
    fun L => (L.map fun t => t.2.2 * D ^ t.2.1).sum
  have hslice : ∀ (μ : ℕ) (L : List (Set (Fin n → k) × ℕ × ℕ)),
      weight L = μ →
      (∀ t ∈ L, entryValid t) →
      (V ⊆ ⋃ t ∈ L, t.1) →
      bezSum L ≤ D ^ n →
      ∃ L' : List (Set (Fin n → k) × ℕ × ℕ),
        (∀ t ∈ L', entryValid t ∧ t.1 ⊆ V) ∧
        (V = ⋃ t ∈ L', t.1) ∧
        bezSum L' ≤ D ^ n := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro L hμ hval hcov hbez
      by_cases hall : ∀ t ∈ L, t.1 ⊆ V
      · refine ⟨L, fun t ht => ⟨hval t ht, hall t ht⟩,
          Set.Subset.antisymm hcov (Set.iUnion₂_subset fun t ht => hall t ht), hbez⟩
      · -- Split `L = L₁ ++ t₀ :: L₂` at an entry `t₀` with `¬ t₀.1 ⊆ V`.
        have hsplit : ∃ (L₁ L₂ : List (Set (Fin n → k) × ℕ × ℕ))
            (t₀ : Set (Fin n → k) × ℕ × ℕ),
            L = L₁ ++ t₀ :: L₂ ∧ ¬ t₀.1 ⊆ V := by
          clear hμ hval hcov hbez
          induction L with
          | nil => exact (hall (by simp)).elim
          | cons t ts ihts =>
            by_cases ht : t.1 ⊆ V
            · have hts : ¬ ∀ u ∈ ts, u.1 ⊆ V := fun hts =>
                hall fun u hu => by
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact ht
                  · exact hts u hu'
              rcases ihts hts with ⟨L₁, L₂, t₀, heq, hnt⟩
              exact ⟨t :: L₁, L₂, t₀, by rw [heq]; rfl, hnt⟩
            · exact ⟨[], ts, t, rfl, ht⟩
        rcases hsplit with ⟨L₁, L₂, ⟨Z₀, d₀, δ₀⟩, rfl, hnotV⟩
        have ht₀_mem : (Z₀, d₀, δ₀) ∈ L₁ ++ (Z₀, d₀, δ₀) :: L₂ := by simp
        rcases hval _ ht₀_mem with ⟨hZ₀i, hd₀n, hZ₀d, hZ₀deg⟩
        have hδ₀_pos : 1 ≤ δ₀ := hZ₀deg.1
        have hex_f : ∃ f ∈ F, ¬ Z₀ ⊆ zeroLocus {f} := by
          by_contra hno
          apply hnotV
          rw [hVF]
          intro x hx f hf
          have hsub : Z₀ ⊆ zeroLocus {f} := not_not.mp fun hn => hno ⟨f, hf, hn⟩
          exact hsub hx f rfl
        rcases hex_f with ⟨f, hfF, hnotf⟩
        have hfD : f.totalDegree ≤ D := hFD f hfF
        by_cases hdrop : d₀ = 0 ∨ f.totalDegree = 0
        · -- `Z₀ ∩ zeroLocus {f} = ∅`, so simply delete `(Z₀, d₀, δ₀)`.
          have hdisj : Z₀ ∩ zeroLocus {f} = ∅ := by
            rcases hdrop with hd0 | hfd0
            · subst hd0
              rcases eq_singleton_of_hasAlgDim_zero hZ₀i hZ₀d with ⟨a, rfl⟩
              ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false, not_and]
              rintro rfl hxf
              exact hnotf fun y hy => by rwa [Set.mem_singleton_iff.mp hy]
            · have hfc : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
                ext α; rw [MvPolynomial.coeff_C]
                by_cases hα : α = 0
                · simp [hα]
                · rw [if_neg (Ne.symm hα)]
                  by_contra hne
                  rcases Finsupp.ne_iff.mp hα with ⟨i, hi⟩
                  exact hi ((MvPolynomial.totalDegree_eq_zero_iff (p := f)).mp hfd0 α
                    (MvPolynomial.mem_support_iff.mpr hne) i)
              have hc_ne : MvPolynomial.coeff 0 f ≠ 0 := fun h0 =>
                hnotf fun x _ g hg => by
                  rw [Set.mem_singleton_iff.mp hg, hfc, h0, map_zero, map_zero]
              ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ hxf
              have h0 := hxf f rfl
              rw [hfc, MvPolynomial.eval_C] at h0
              exact hc_ne h0
          let Lnew := L₁ ++ L₂
          have hw_lt : weight Lnew < μ := by
            rw [← hμ]
            simp only [Lnew, weight, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons]
            have hpos : 1 ≤ δ₀ * (D + 1) ^ d₀ :=
              Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
            omega
          refine ih (weight Lnew) hw_lt Lnew rfl
            (fun t ht => hval t (by
              rcases List.mem_append.mp ht with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
            (fun x hxV => ?_)
            (by
              simp only [Lnew, bezSum, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons] at hbez ⊢
              omega)
          rcases Set.mem_iUnion₂.mp (hcov hxV) with ⟨t, ht, hxt⟩
          rcases List.mem_append.mp ht with h1 | h2
          · exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_left _ h1, hxt⟩
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exfalso
              have hxf : x ∈ zeroLocus {f} := fun g hg => by
                rw [Set.mem_singleton_iff.mp hg]
                have hxF := hxV; rw [hVF] at hxF; exact hxF f hfF
              exact Set.notMem_empty x (hdisj ▸ ⟨hxt, hxf⟩)
            · exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_right _ h2', hxt⟩
        · -- `1 ≤ d₀` and `1 ≤ f.totalDegree ≤ D`: replace `(Z₀, d₀, δ₀)` by `Ws`.
          have hd₀1 : 1 ≤ d₀ := by omega
          have hfe1 : 1 ≤ f.totalDegree := by omega
          rcases affine_hypersurface_bezout_step hd₀1 hZ₀i hZ₀d hZ₀deg hfe1 hnotf with
            ⟨Ws, degW, hWs_eq, hWs_props, hWs_sum⟩
          have hWs_sumD : ∑ W ∈ Ws, degW W ≤ D * δ₀ :=
            hWs_sum.trans (Nat.mul_le_mul_right δ₀ hfD)
          let mid : List (Set (Fin n → k) × ℕ × ℕ) :=
            Ws.toList.map fun W => (W, d₀ - 1, degW W)
          let Lnew := L₁ ++ mid ++ L₂
          have hmid_w : weight mid < δ₀ * (D + 1) ^ d₀ := by
            have heq : weight mid = (∑ W ∈ Ws, degW W) * (D + 1) ^ (d₀ - 1) := by
              simp only [weight, mid, List.map_map]
              have h1 : (Ws.toList.map fun W => degW W * (D + 1) ^ (d₀ - 1)).sum =
                  (Ws.toList.map degW).sum * (D + 1) ^ (d₀ - 1) := by
                induction Ws.toList with
                | nil => simp
                | cons a as iha => simp [iha, add_mul]
              change (Ws.toList.map fun W => degW W * (D + 1) ^ (d₀ - 1)).sum = _
              have hsum_tl : (Ws.toList.map degW).sum = ∑ W ∈ Ws, degW W := by
                rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList]; rfl
              rw [h1, hsum_tl]
            rw [heq]
            have hpow_pos : 1 ≤ (D + 1) ^ (d₀ - 1) :=
              Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
            calc (∑ W ∈ Ws, degW W) * (D + 1) ^ (d₀ - 1)
                ≤ (D * δ₀) * (D + 1) ^ (d₀ - 1) := Nat.mul_le_mul_right _ hWs_sumD
              _ < ((D + 1) * δ₀) * (D + 1) ^ (d₀ - 1) := by
                  refine Nat.mul_lt_mul_of_pos_right ?_ (by omega)
                  nlinarith
              _ = δ₀ * (D + 1) ^ d₀ := by
                  conv_rhs => rw [show d₀ = d₀ - 1 + 1 by omega, pow_succ']
                  ring
          have hmid_b : bezSum mid ≤ δ₀ * D ^ d₀ := by
            have heq : bezSum mid = (∑ W ∈ Ws, degW W) * D ^ (d₀ - 1) := by
              simp only [bezSum, mid, List.map_map]
              have h1 : (Ws.toList.map fun W => degW W * D ^ (d₀ - 1)).sum =
                  (Ws.toList.map degW).sum * D ^ (d₀ - 1) := by
                induction Ws.toList with
                | nil => simp
                | cons a as iha => simp [iha, add_mul]
              change (Ws.toList.map fun W => degW W * D ^ (d₀ - 1)).sum = _
              have hsum_tl : (Ws.toList.map degW).sum = ∑ W ∈ Ws, degW W := by
                rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList]; rfl
              rw [h1, hsum_tl]
            rw [heq]
            calc (∑ W ∈ Ws, degW W) * D ^ (d₀ - 1)
                ≤ (D * δ₀) * D ^ (d₀ - 1) := Nat.mul_le_mul_right _ hWs_sumD
              _ = δ₀ * D ^ d₀ := by
                  conv_rhs => rw [show d₀ = d₀ - 1 + 1 by omega, pow_succ']
                  ring
          have hw_lt : weight Lnew < μ := by
            rw [← hμ]
            simp only [Lnew, weight, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons] at hmid_w ⊢
            omega
          have hb_le : bezSum Lnew ≤ D ^ n := by
            simp only [Lnew, bezSum, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons] at hmid_b hbez ⊢
            omega
          refine ih (weight Lnew) hw_lt Lnew rfl ?_ ?_ hb_le
          · intro t ht
            dsimp only [Lnew] at ht; rw [List.append_assoc] at ht
            rcases List.mem_append.mp ht with h1 | h2
            · exact hval t (List.mem_append_left _ h1)
            · rcases List.mem_append.mp h2 with hm | h2'
              · rcases List.mem_map.mp hm with ⟨W, hW, rfl⟩
                rcases hWs_props W (Finset.mem_toList.mp hW) with ⟨hWi, hWd, hWdeg⟩
                exact ⟨hWi, (Nat.sub_le d₀ 1).trans hd₀n, hWd, hWdeg⟩
              · exact hval t (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
          · intro x hxV
            rcases Set.mem_iUnion₂.mp (hcov hxV) with ⟨t, ht, hxt⟩
            rcases List.mem_append.mp ht with h1 | h2
            · exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_left _ (List.mem_append_left _ h1),
                hxt⟩
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · have hxf : x ∈ zeroLocus {f} := fun g hg => by
                  rw [Set.mem_singleton_iff.mp hg]
                  have hxF := hxV; rw [hVF] at hxF; exact hxF f hfF
                have hxU : x ∈ ⋃ W ∈ Ws, W := hWs_eq ▸ ⟨hxt, hxf⟩
                rcases Set.mem_iUnion₂.mp hxU with ⟨W, hW, hxW⟩
                exact Set.mem_iUnion₂.mpr ⟨(W, d₀ - 1, degW W),
                  List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨W, Finset.mem_toList.mpr hW, rfl⟩)), hxW⟩
              · exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_right _ h2', hxt⟩
  let L0 : List (Set (Fin n → k) × ℕ × ℕ) := [(Set.univ, n, 1)]
  rcases hslice (weight L0) L0 rfl
    (by
      intro t ht; rw [List.mem_singleton] at ht; subst ht
      exact ⟨isIrredAlgebraic_univ, le_rfl, hasAlgDim_univ, hasProjectiveDegree_univ k n⟩)
    (fun x _ => Set.mem_iUnion₂.mpr ⟨(Set.univ, n, 1), List.mem_singleton_self _, trivial⟩)
    (by simp [L0, bezSum]) with ⟨L', hL'_val, hL'_eq, hL'_bez⟩
  -- Define canonical `dimOf`/`degOf` and extract maximal elements of `(L'.map Prod.fst).toFinset`.
  let dimOf : Set (Fin n → k) → ℕ := fun Z => sSup {d : ℕ | HasAlgDim Z d}
  let degOf : Set (Fin n → k) → ℕ := fun Z => sSup {δ : ℕ | HasProjectiveDegree k Z (dimOf Z) δ}
  have hdimOf_eq : ∀ {Z d}, HasAlgDim Z d → dimOf Z = d := fun {Z d} hd => by
    have hs : {d' : ℕ | HasAlgDim Z d'} = {d} := by
      ext d'; exact ⟨fun h => hasAlgDim_unique h hd, fun h => h ▸ hd⟩
    dsimp only [dimOf]; rw [hs, csSup_singleton]
  have hdegOf_eq : ∀ {Z d δ}, HasAlgDim Z d → HasProjectiveDegree k Z d δ → degOf Z = δ :=
    fun {Z d δ} hd hdeg => by
      have hdm : dimOf Z = d := hdimOf_eq hd
      have hs : {δ' : ℕ | HasProjectiveDegree k Z (dimOf Z) δ'} = {δ} := by
        ext δ'; rw [hdm]
        exact ⟨fun h => hasProjectiveDegree_unique h hdeg, fun h => h ▸ hdeg⟩
      dsimp only [degOf]; rw [hs, csSup_singleton]
  let S : Finset (Set (Fin n → k)) := (L'.map Prod.fst).toFinset
  have hS_props : ∀ Z ∈ S, IsIrredAlgebraic Z ∧ Z ⊆ V ∧ dimOf Z ≤ n ∧
      HasAlgDim Z (dimOf Z) ∧ 1 ≤ degOf Z ∧ HasProjectiveDegree k Z (dimOf Z) (degOf Z) := by
    intro Z hZ
    rcases List.mem_map.mp (List.mem_toFinset.mp hZ) with ⟨⟨Z', d, δ⟩, ht, rfl⟩
    rcases hL'_val _ ht with ⟨⟨hZi, hdn, hZd, hZdeg⟩, hZV⟩
    have hdm := hdimOf_eq hZd
    have hdg := hdegOf_eq hZd hZdeg
    refine ⟨hZi, hZV, hdm ▸ hdn, hdm ▸ hZd, hdg ▸ hZdeg.1, ?_⟩
    rw [hdm, hdg]; exact hZdeg
  have hS_bez : ∑ Z ∈ S, degOf Z * D ^ (dimOf Z) ≤ D ^ n := by
    have hle : ∀ sub : List (Set (Fin n → k) × ℕ × ℕ),
        (∀ t ∈ sub, t ∈ L') →
        ∑ Z ∈ (sub.map Prod.fst).toFinset, degOf Z * D ^ (dimOf Z) ≤ bezSum sub := by
      intro sub
      induction sub with
      | nil => intro _; simp [bezSum]
      | cons t ts ihts =>
        intro hsub
        have hih := ihts (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        rcases hL'_val t (hsub t (List.mem_cons_self ..)) with ⟨⟨_, _, htd, htdeg⟩, _⟩
        have hdm := hdimOf_eq htd
        have hdg := hdegOf_eq htd htdeg
        simp only [List.map_cons, List.toFinset_cons, bezSum, List.sum_cons] at hih ⊢
        by_cases hm : t.1 ∈ (ts.map Prod.fst).toFinset
        · rw [Finset.insert_eq_of_mem hm]; omega
        · rw [Finset.sum_insert hm, hdm, hdg]; omega
    exact (hle L' fun _ h => h).trans hL'_bez
  have hS_max : ∀ Z ∈ S, ∃ M ∈ S, Z ⊆ M ∧ ∀ Z' ∈ S, M ⊆ Z' → M = Z' := by
    intro Z hZ
    have hstep : ∀ (k' : ℕ) (Z : Set (Fin n → k)), Z ∈ S → n - dimOf Z = k' →
        ∃ M ∈ S, Z ⊆ M ∧ ∀ Z' ∈ S, M ⊆ Z' → M = Z' := by
      intro k'
      induction k' using Nat.strong_induction_on with
      | h k' ihk =>
        intro Z hZ hk'
        by_cases hmax : ∀ Z' ∈ S, Z ⊆ Z' → Z = Z'
        · exact ⟨Z, hZ, Set.Subset.rfl, hmax⟩
        · have hex : ∃ Z' ∈ S, Z ⊂ Z' := by
            by_contra hall
            exact hmax fun Z' hZ' hsub =>
              by_contra fun hne => hall ⟨Z', hZ', lt_of_le_of_ne hsub hne⟩
          rcases hex with ⟨Z', hZ', hss⟩
          rcases hS_props Z hZ with ⟨_, _, hdn, hdZ, _, _⟩
          rcases hS_props Z' hZ' with ⟨hZ'i, _, hdn', hdZ', _, _⟩
          have hlt : dimOf Z < dimOf Z' :=
            isIrredAlgebraic_strict_subset_dim_lt hZ'i hss hdZ hdZ'
          rcases ihk (n - dimOf Z') (by omega) Z' hZ' rfl with ⟨M, hM, hZ'M, hMm⟩
          exact ⟨M, hM, hss.le.trans hZ'M, hMm⟩
    exact hstep (n - dimOf Z) Z hZ rfl
  let comps : Finset (Set (Fin n → k)) := S.filter fun Z => ∀ Z' ∈ S, Z ⊆ Z' → Z = Z'
  have hV_union_S : V = ⋃ Z ∈ S, Z := by
    rw [hL'_eq]; ext x
    simp only [Set.mem_iUnion, S, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨t, ht, hx⟩ => ⟨t.1, ⟨t, ht, rfl⟩, hx⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, hx⟩ => ⟨t, ht, hx⟩⟩
  have hZ_in_some : ∀ Z : Set (Fin n → k), IsIrredAlgebraic Z → Z ⊆ V → ∃ Z' ∈ S, Z ⊆ Z' := by
    intro Z hZi hZV
    have hcov' : Z ⊆ ⋃ Z' ∈ S, Z' := hV_union_S ▸ hZV
    have hfin : ∀ T : Finset (Set (Fin n → k)), (∀ Z' ∈ T, IsAlgebraicSet Z') →
        Z ⊆ ⋃ Z' ∈ T, Z' → ∃ Z' ∈ T, Z ⊆ Z' := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · intro _ hsub
        rcases hZi.1 with ⟨x, hx⟩
        have := hsub hx; simp at this
      · intro A T _ ihT halg hsub
        have hA : IsAlgebraicSet A := halg A (Finset.mem_insert_self A T)
        have hTU : IsAlgebraicSet (⋃ Z' ∈ T, Z') := by
          have hunion_alg : ∀ U : Finset (Set (Fin n → k)),
              (∀ Z' ∈ U, IsAlgebraicSet Z') → IsAlgebraicSet (⋃ Z' ∈ U, Z') := fun U =>
            Finset.induction_on U (fun _ => by simpa using isAlgebraicSet_empty)
              fun B T' _ ih' hU => by
                rw [Finset.set_biUnion_insert]
                exact isAlgebraicSet_union (hU B (Finset.mem_insert_self B T'))
                  (ih' fun C hC => hU C (Finset.mem_insert_of_mem hC))
          exact hunion_alg T fun C hC => halg C (Finset.mem_insert_of_mem hC)
        rw [Finset.set_biUnion_insert] at hsub
        rcases hZi.2.2 A (⋃ Z' ∈ T, Z') hA hTU hsub with hZA | hZT
        · exact ⟨A, Finset.mem_insert_self A T, hZA⟩
        · rcases ihT (fun B hB => halg B (Finset.mem_insert_of_mem hB)) hZT with ⟨B, hB, hZB⟩
          exact ⟨B, Finset.mem_insert_of_mem hB, hZB⟩
    exact hfin S (fun Z' hZ' => (hS_props Z' hZ').1.2.1) hcov'
  have hcomps_iff : ∀ Z : Set (Fin n → k), Z ∈ comps ↔ IsIrredComponent Z V := by
    intro Z
    simp only [comps, Finset.mem_filter]
    constructor
    · rintro ⟨hZS, hmax⟩
      rcases hS_props Z hZS with ⟨hZi, hZV, _⟩
      refine ⟨hZi, hZV, fun W hWi hZW hWV => ?_⟩
      rcases hZ_in_some W hWi hWV with ⟨Z', hZ'S, hWZ'⟩
      have heq : Z = Z' := hmax Z' hZ'S (hZW.trans hWZ')
      exact Set.Subset.antisymm (heq.symm ▸ hWZ') hZW
    · rintro ⟨hZi, hZV, hmaxV⟩
      rcases hZ_in_some Z hZi hZV with ⟨Z₁, hZ₁S, hZZ₁⟩
      rcases hS_max Z₁ hZ₁S with ⟨M, hMS, hZ₁M, hMmax⟩
      have heq : Z = M :=
        (hmaxV M (hS_props M hMS).1 (hZZ₁.trans hZ₁M) (hS_props M hMS).2.1).symm
      subst heq
      exact ⟨hMS, hMmax⟩
  have hcomps_union : V = ⋃ Z ∈ comps, Z := by
    apply Set.Subset.antisymm
    · rw [hV_union_S]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨Z, hZS, hxZ⟩
      rcases hS_max Z hZS with ⟨M, hMS, hZM, hMmax⟩
      exact Set.mem_iUnion₂.mpr ⟨M, Finset.mem_filter.mpr ⟨hMS, hMmax⟩, hZM hxZ⟩
    · exact Set.iUnion₂_subset fun Z hZ => ((hcomps_iff Z).mp hZ).2.1
  have hcomps_bez : ∑ Z ∈ comps, degOf Z * D ^ (dimOf Z) ≤ D ^ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      fun _ _ _ => Nat.zero_le _).trans hS_bez
  refine ⟨comps, dimOf, degOf, hcomps_iff, hcomps_union, ?_, hcomps_bez, ?_⟩
  · intro Z hZ
    rcases hS_props Z (Finset.mem_of_mem_filter Z hZ) with
      ⟨_, _, hdn, hdZ, hdeg1, hdegZ⟩
    exact ⟨hdn, hdZ, fun d' hd' => hasAlgDim_unique hd' hdZ,
      hdeg1, hdegZ, fun δ' hδ' => hasProjectiveDegree_unique hδ' hdegZ⟩
  · intro V₀ d hV₀c hV₀d hVne
    have hV₀m : V₀ ∈ comps := (hcomps_iff V₀).mpr hV₀c
    rcases hS_props V₀ (Finset.mem_of_mem_filter V₀ hV₀m) with
      ⟨_, _, hdn, hdV₀, hdeg1, _⟩
    have hdm : dimOf V₀ = d := hasAlgDim_unique hdV₀ hV₀d
    -- Since `V ≠ V₀` and `V = ⋃ Z ∈ comps, Z`, there is some `V₁ ∈ comps` with `V₁ ≠ V₀`.
    have hex_other : ∃ V₁ ∈ comps, V₁ ≠ V₀ := by
      by_contra hall
      apply hVne
      apply Set.Subset.antisymm _ hV₀c.2.1
      rw [hcomps_union]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨Z, hZc, hxZ⟩
      have hZV₀ : Z = V₀ := not_not.mp fun hne => hall ⟨Z, hZc, hne⟩
      rwa [hZV₀] at hxZ
    rcases hex_other with ⟨V₁, hV₁m, hV₁ne⟩
    rcases hS_props V₁ (Finset.mem_of_mem_filter V₁ hV₁m) with ⟨_, _, _, _, hdeg1', _⟩
    have hpair : ({V₀, V₁} : Finset (Set (Fin n → k))) ⊆ comps := by
      intro Z hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    have hsum2 : degOf V₀ * D ^ d + degOf V₁ * D ^ (dimOf V₁) ≤ D ^ n := by
      have h := (Finset.sum_le_sum_of_subset_of_nonneg hpair
        fun _ _ _ => Nat.zero_le _).trans hcomps_bez
      rw [Finset.sum_pair hV₁ne.symm, hdm] at h
      exact h
    have hV₁_pos : 1 ≤ degOf V₁ * D ^ (dimOf V₁) :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    have hstrict : degOf V₀ * D ^ d < D ^ (n - d) * D ^ d := by
      rw [← pow_add, show n - d + d = n by omega]
      omega
    have hdeg_lt : degOf V₀ < D ^ (n - d) := by
      by_contra hge
      have := Nat.mul_le_mul_right (D ^ d) (Nat.le_of_not_lt hge)
      omega
    have hdn_lt : d < n := by
      by_contra hge
      have hdeq : n - d = 0 := by omega
      rw [hdeq, pow_zero] at hdeg_lt
      omega
    have hD2 : 2 ≤ D := by
      by_contra hlt2
      have hD1 : D = 1 := by omega
      rw [hD1, one_pow] at hdeg_lt
      omega
    exact ⟨hV₀m, hdm, hdn_lt, hD2, by omega⟩

end GradedHilbertBezout

/-! ### Section 4: Characteristic-free cone projection and sharp `D ^ (n - d) - 1` upper bound -/

section ConeProjectionAndSharpBounds

/-- A polynomial `R ∈ (MvPolynomial (Fin m) k)[X]` is total-homogeneous of degree `M` when
variable `X` has weight `1` and each variable of `MvPolynomial (Fin m) k` has weight `1`. -/
private def IsTotalHomog {k : Type*} [CommSemiring k] {m : ℕ}
    (M : ℕ) (R : Polynomial (MvPolynomial (Fin m) k)) : Prop :=
  (∀ j : ℕ, M < j → R.coeff j = 0) ∧
  ∀ j : ℕ, j ≤ M → (R.coeff j).IsHomogeneous (M - j)

/-- Weighted homogeneous part of total degree `s` of `R ∈ (MvPolynomial (Fin m) k)[X]`. -/
private noncomputable def totHomPart {k : Type*} [CommSemiring k] {m : ℕ}
    (s : ℕ) (R : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial (MvPolynomial (Fin m) k) :=
  ∑ j ∈ Finset.range (s + 1),
    Polynomial.C (MvPolynomial.homogeneousComponent (s - j) (R.coeff j)) * Polynomial.X ^ j

private lemma coeff_totHomPart {k : Type*} [CommSemiring k] {m : ℕ}
    (s j : ℕ) (R : Polynomial (MvPolynomial (Fin m) k)) :
    (totHomPart s R).coeff j =
      if j ≤ s then MvPolynomial.homogeneousComponent (s - j) (R.coeff j) else 0 := by
  unfold totHomPart
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ s
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; exact if_neg (Ne.symm hne)
    · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hj, Finset.sum_eq_zero]
    intro i hi; rw [Finset.mem_range] at hi
    exact if_neg (by omega)

private lemma totHomPart_mul {k : Type*} [CommSemiring k] {m : ℕ}
    (s : ℕ) (R₁ R₂ : Polynomial (MvPolynomial (Fin m) k)) :
    totHomPart s (R₁ * R₂) =
      ∑ a ∈ Finset.range (s + 1), totHomPart a R₁ * totHomPart (s - a) R₂ := by
  ext j α
  rw [coeff_totHomPart, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  by_cases hj : j ≤ s
  · rw [if_pos hj, MvPolynomial.coeff_homogeneousComponent]
    by_cases hα : α.degree = s - j
    · rw [if_pos hα, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
      -- Match both sides to the sum over `j₁ ≤ j` and `α₁ + α₂ = α` with `j₁ + deg α₁ = a`.
      have hR : ∑ a ∈ Finset.range (s + 1),
            MvPolynomial.coeff α ((totHomPart a R₁ * totHomPart (s - a) R₂).coeff j) =
          ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal α,
            MvPolynomial.coeff q.1 (R₁.coeff p.1) * MvPolynomial.coeff q.2 (R₂.coeff p.2) := by
        have hswap : ∀ a ∈ Finset.range (s + 1),
            MvPolynomial.coeff α ((totHomPart a R₁ * totHomPart (s - a) R₂).coeff j) =
            ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal α,
              if p.1 + q.1.degree = a then
                MvPolynomial.coeff q.1 (R₁.coeff p.1) * MvPolynomial.coeff q.2 (R₂.coeff p.2)
              else 0 := by
          intro a ha; rw [Finset.mem_range] at ha
          rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_antidiagonal] at hq
          have hdeg_add : q.1.degree + q.2.degree = s - j := by
            rw [← map_add, hq, hα]
          rw [coeff_totHomPart, coeff_totHomPart]
          by_cases hcond : p.1 + q.1.degree = a
          · have hp1 : p.1 ≤ a := by omega
            have hp2 : p.2 ≤ s - a := by omega
            rw [if_pos hcond, if_pos hp1, if_pos hp2,
              MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
              if_pos (by omega), if_pos (by omega)]
          · rw [if_neg hcond]
            by_cases hp1 : p.1 ≤ a
            · rw [if_pos hp1]
              by_cases hp2 : p.2 ≤ s - a
              · rw [if_pos hp2, MvPolynomial.coeff_homogeneousComponent,
                  if_neg (by omega), zero_mul]
              · rw [if_neg hp2, MvPolynomial.coeff_zero, mul_zero]
            · rw [if_neg hp1, MvPolynomial.coeff_zero, zero_mul]
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_antidiagonal] at hq
        have hdeg_add : q.1.degree + q.2.degree = s - j := by rw [← map_add, hq, hα]
        rw [Finset.sum_eq_single (p.1 + q.1.degree)]
        · simp
        · intro a _ hne; exact if_neg hne.symm
        · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
      rw [hR]
      exact Finset.sum_congr rfl fun p _ => MvPolynomial.coeff_mul _ _ α
    · rw [if_neg hα, Finset.sum_eq_zero]
      intro a ha; rw [Finset.mem_range] at ha
      rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero]
      intro p hp; rw [Finset.mem_antidiagonal] at hp
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
      intro q hq; rw [Finset.mem_antidiagonal] at hq
      have hdeg_sum : q.1.degree + q.2.degree ≠ s - j := by rwa [← map_add, hq]
      rw [coeff_totHomPart, coeff_totHomPart]
      by_cases hp1 : p.1 ≤ a
      · rw [if_pos hp1]
        by_cases hp2 : p.2 ≤ s - a
        · rw [if_pos hp2, MvPolynomial.coeff_homogeneousComponent,
            MvPolynomial.coeff_homogeneousComponent]
          by_cases hd1 : q.1.degree = a - p.1
          · rw [if_pos hd1, if_neg (by omega), mul_zero]
          · rw [if_neg hd1, zero_mul]
        · rw [if_neg hp2, MvPolynomial.coeff_zero, mul_zero]
      · rw [if_neg hp1, MvPolynomial.coeff_zero, zero_mul]
  · rw [if_neg hj, MvPolynomial.coeff_zero, Finset.sum_eq_zero]
    intro a ha; rw [Finset.mem_range] at ha
    rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero]
    intro p hp; rw [Finset.mem_antidiagonal] at hp
    rw [coeff_totHomPart, coeff_totHomPart]
    by_cases hp1 : p.1 ≤ a
    · rw [if_neg (show ¬ p.2 ≤ s - a by omega), mul_zero, MvPolynomial.coeff_zero]
    · rw [if_neg hp1, zero_mul, MvPolynomial.coeff_zero]

private lemma exists_totHomPart_ne_zero {k : Type*} [CommSemiring k] {m : ℕ}
    {R : Polynomial (MvPolynomial (Fin m) k)} (hR : R ≠ 0) :
    ∃ B : ℕ, (∀ s : ℕ, B < s → totHomPart s R = 0) ∧
      ∃ s ≤ B, totHomPart s R ≠ 0 := by
  let B : ℕ := R.natDegree +
    (Finset.range (R.natDegree + 1)).sup fun j => (R.coeff j).totalDegree
  have hvan : ∀ s : ℕ, B < s → totHomPart s R = 0 := by
    intro s hs
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_zero, coeff_totHomPart]
    split_ifs with hj
    · by_cases hjd : j ≤ R.natDegree
      · have hle : (R.coeff j).totalDegree ≤
            (Finset.range (R.natDegree + 1)).sup fun i => (R.coeff i).totalDegree :=
          Finset.le_sup (f := fun i => (R.coeff i).totalDegree)
            (Finset.mem_range.mpr (by omega))
        exact MvPolynomial.homogeneousComponent_eq_zero (s - j) (R.coeff j) (by omega)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · rfl
  refine ⟨B, hvan, ?_⟩
  have hex_j : ∃ j : ℕ, R.coeff j ≠ 0 := by
    by_contra hall
    exact hR (Polynomial.ext fun j => not_not.mp fun hne => hall ⟨j, hne⟩)
  rcases hex_j with ⟨j, hj⟩
  have hex_α : ∃ α : Fin m →₀ ℕ, MvPolynomial.coeff α (R.coeff j) ≠ 0 := by
    by_contra hall
    exact hj (MvPolynomial.ext (R.coeff j) (0 : MvPolynomial (Fin m) k) fun α => by
      rw [MvPolynomial.coeff_zero]; exact not_not.mp fun hne => hall ⟨α, hne⟩)
  rcases hex_α with ⟨α, hα⟩
  have hne_part : totHomPart (j + α.degree) R ≠ 0 := fun h0 => by
    have hc := congrArg (fun p => MvPolynomial.coeff α (p.coeff j)) h0
    simp only [Polynomial.coeff_zero, MvPolynomial.coeff_zero, coeff_totHomPart,
      show j ≤ j + α.degree by omega, ↓reduceIte,
      show j + α.degree - j = α.degree by omega,
      MvPolynomial.coeff_homogeneousComponent] at hc
    exact hα hc
  have hle_B : j + α.degree ≤ B := by
    by_contra hgt; exact hne_part (hvan _ (by omega))
  exact ⟨j + α.degree, hle_B, hne_part⟩

private lemma isTotalHomog_of_only_part {k : Type*} [CommSemiring k] {m M : ℕ}
    {R : Polynomial (MvPolynomial (Fin m) k)}
    (honly : ∀ s : ℕ, s ≠ M → totHomPart s R = 0) :
    IsTotalHomog M R := by
  have hcoeff_zero : ∀ j (α : Fin m →₀ ℕ), j + α.degree ≠ M →
      MvPolynomial.coeff α (R.coeff j) = 0 := by
    intro j α hne
    have h0 := congrArg (fun p => MvPolynomial.coeff α (p.coeff j)) (honly (j + α.degree) hne)
    simpa [coeff_totHomPart, show j ≤ j + α.degree by omega,
      show j + α.degree - j = α.degree by omega, MvPolynomial.coeff_homogeneousComponent] using h0
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · ext α; rw [MvPolynomial.coeff_zero]; exact hcoeff_zero j α (by omega)
  · intro α hα
    rw [finsupp_weight_one_eq_sum, ← finsupp_degree_eq_sum]
    by_contra hne
    exact hα (hcoeff_zero j α (by omega))

/-- Every monic factor of a monic total-homogeneous polynomial is itself total-homogeneous of
degree equal to its `natDegree`. -/
private lemma isTotalHomog_of_mul_isTotalHomog {k : Type*} [Field k] {m M : ℕ}
    {R₁ R₂ : Polynomial (MvPolynomial (Fin m) k)}
    (h₁ : R₁.Monic) (h₂ : R₂.Monic) (hprod : IsTotalHomog M (R₁ * R₂)) :
    IsTotalHomog R₁.natDegree R₁ ∧ IsTotalHomog R₂.natDegree R₂ := by
  have hpart_prod : ∀ s : ℕ, s ≠ M → totHomPart s (R₁ * R₂) = 0 := by
    intro s hs; ext j; rw [Polynomial.coeff_zero, coeff_totHomPart]
    split_ifs with hj
    · by_cases hjM : j ≤ M
      · rw [MvPolynomial.homogeneousComponent_of_mem (hprod.2 j hjM), if_neg (by omega)]
      · rw [hprod.1 j (by omega), map_zero]
    · rfl
  classical
  have hex_minmax : ∀ R : Polynomial (MvPolynomial (Fin m) k), R ≠ 0 →
      ∃ smin smax : ℕ, smin ≤ smax ∧
        totHomPart smin R ≠ 0 ∧ totHomPart smax R ≠ 0 ∧
        (∀ s : ℕ, s < smin → totHomPart s R = 0) ∧
        (∀ s : ℕ, smax < s → totHomPart s R = 0) := by
    intro R hR
    rcases exists_totHomPart_ne_zero hR with ⟨B, hB, s₀, hs₀B, hs₀⟩
    let S : Finset ℕ := (Finset.range (B + 1)).filter fun s => totHomPart s R ≠ 0
    have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs₀⟩⟩
    let smin := S.min' hSne
    let smax := S.max' hSne
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    refine ⟨smin, smax, Finset.min'_le S smax (Finset.max'_mem S hSne),
      hmin_mem.2, hmax_mem.2, ?_, ?_⟩
    · intro s hs; by_contra hne
      have hsB : s ≤ B := by by_contra hgt; exact hne (hB s (by omega))
      have : smin ≤ s := Finset.min'_le S s
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
      omega
    · intro s hs; by_contra hne
      have hsB : s ≤ B := by by_contra hgt; exact hne (hB s (by omega))
      have : s ≤ smax := Finset.le_max' S s
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
      omega
  rcases hex_minmax R₁ h₁.ne_zero with ⟨a₁, b₁, hab₁, ha₁, hb₁, hlt_a₁, hgt_b₁⟩
  rcases hex_minmax R₂ h₂.ne_zero with ⟨a₂, b₂, hab₂, ha₂, hb₂, hlt_a₂, hgt_b₂⟩
  have hmin_ne : totHomPart (a₁ + a₂) (R₁ * R₂) ≠ 0 := by
    rw [totHomPart_mul, Finset.sum_eq_single a₁]
    · rw [show a₁ + a₂ - a₁ = a₂ by omega]; exact mul_ne_zero ha₁ ha₂
    · intro a ha hne; rw [Finset.mem_range] at ha
      by_cases hlt : a < a₁
      · rw [hlt_a₁ a hlt, zero_mul]
      · rw [hlt_a₂ (a₁ + a₂ - a) (by omega), mul_zero]
    · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
  have hmax_ne : totHomPart (b₁ + b₂) (R₁ * R₂) ≠ 0 := by
    rw [totHomPart_mul, Finset.sum_eq_single b₁]
    · rw [show b₁ + b₂ - b₁ = b₂ by omega]; exact mul_ne_zero hb₁ hb₂
    · intro a ha hne; rw [Finset.mem_range] at ha
      by_cases hgt : b₁ < a
      · rw [hgt_b₁ a hgt, zero_mul]
      · rw [hgt_b₂ (b₁ + b₂ - a) (by omega), mul_zero]
    · intro hnm; exact (hnm (Finset.mem_range.mpr (by omega))).elim
  have hminM : a₁ + a₂ = M := not_not.mp fun hne => hmin_ne (hpart_prod _ hne)
  have hmaxM : b₁ + b₂ = M := not_not.mp fun hne => hmax_ne (hpart_prod _ hne)
  have heq₁ : a₁ = b₁ := by omega
  have heq₂ : a₂ = b₂ := by omega
  have hlead_ne : ∀ (R : Polynomial (MvPolynomial (Fin m) k)), R.Monic →
      totHomPart R.natDegree R ≠ 0 := fun R hRm h0 => by
    have hc := congrArg (fun p => p.coeff R.natDegree) h0
    simp only [Polynomial.coeff_zero, coeff_totHomPart, le_rfl, ↓reduceIte, Nat.sub_self] at hc
    have h1 : R.coeff R.natDegree = 1 := hRm.leadingCoeff
    rw [h1, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ k)] at hc
    exact one_ne_zero hc
  have hd₁ : a₁ = R₁.natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlead_ne R₁ h₁ (hgt_b₁ _ (by omega))
    · exact hlead_ne R₁ h₁ (hlt_a₁ _ hgt)
  have hd₂ : a₂ = R₂.natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlead_ne R₂ h₂ (hgt_b₂ _ (by omega))
    · exact hlead_ne R₂ h₂ (hlt_a₂ _ hgt)
  refine ⟨isTotalHomog_of_only_part fun s hs => ?_, isTotalHomog_of_only_part fun s hs => ?_⟩
  · rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact hlt_a₁ s (by omega)
    · exact hgt_b₁ s (by omega)
  · rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact hlt_a₂ s (by omega)
    · exact hgt_b₂ s (by omega)

/-- Given a monic total-homogeneous polynomial `Q ∈ (MvPolynomial (Fin m) k)[X]` mapped to `0` by a
ring homomorphism `ψ` into an integral domain `B` (with `1 ≤ Q.natDegree`), `Q` has a monic
irreducible total-homogeneous factor `G₀` of positive degree with `ψ G₀ = 0`. -/
private lemma exists_monic_irred_totalHomog_in_ker {k B : Type*} [Field k]
    [CommRing B] [IsDomain B] {m : ℕ}
    (ψ : Polynomial (MvPolynomial (Fin m) k) →+* B) :
    ∀ (M : ℕ) (Q : Polynomial (MvPolynomial (Fin m) k)),
      1 ≤ M → Q.Monic → Q.natDegree = M → IsTotalHomog M Q → ψ Q = 0 →
      ∃ (e : ℕ) (G₀ : Polynomial (MvPolynomial (Fin m) k)),
        1 ≤ e ∧ e ≤ M ∧ G₀.Monic ∧ G₀.natDegree = e ∧ Irreducible G₀ ∧
        IsTotalHomog e G₀ ∧ ψ G₀ = 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro Q hM1 hQm hQd hQh hQ0
    by_cases hirr : Irreducible Q
    · exact ⟨M, Q, hM1, le_rfl, hQm, hQd, hirr, hQh, hQ0⟩
    · have hnu : ¬ IsUnit Q := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hfac : ∃ R₁ R₂, Q = R₁ * R₂ ∧ ¬ IsUnit R₁ ∧ ¬ IsUnit R₂ := by
        by_contra hall
        exact hirr ⟨hnu, fun {a b} hab => by
          by_contra hnor; rw [not_or] at hnor
          exact hall ⟨a, b, hab, hnor.1, hnor.2⟩⟩
      rcases hfac with ⟨R₁, R₂, hQeq, hnu₁, hnu₂⟩
      have hR₁_ne : R₁ ≠ 0 := fun h0 => hQm.ne_zero (by rw [hQeq, h0, zero_mul])
      have hR₂_ne : R₂ ≠ 0 := fun h0 => hQm.ne_zero (by rw [hQeq, h0, mul_zero])
      have hlc : R₁.leadingCoeff * R₂.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hQeq, hQm.leadingCoeff]
      let u : (MvPolynomial (Fin m) k)ˣ :=
        { val := R₁.leadingCoeff, inv := R₂.leadingCoeff,
          val_inv := hlc, inv_val := mul_comm R₂.leadingCoeff R₁.leadingCoeff ▸ hlc }
      let R₁' := Polynomial.C (↑u⁻¹ : MvPolynomial (Fin m) k) * R₁
      let R₂' := Polynomial.C (↑u : MvPolynomial (Fin m) k) * R₂
      have hQeq' : Q = R₁' * R₂' := by
        dsimp only [R₁', R₂']
        calc Q = R₁ * R₂ := hQeq
          _ = Polynomial.C (↑u⁻¹ * ↑u : MvPolynomial (Fin m) k) * (R₁ * R₂) := by
              rw [Units.inv_mul, map_one, one_mul]
          _ = Polynomial.C (↑u⁻¹) * R₁ * (Polynomial.C (↑u) * R₂) := by
              rw [Polynomial.C_mul]; ring
      have hR₁'m : R₁'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact Units.inv_mul u
      have hR₂'m : R₂'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact Units.mul_inv u
      have hd₁_pos : 1 ≤ R₁'.natDegree := by
        by_contra h0
        have heq1 := Polynomial.eq_one_of_monic_natDegree_zero hR₁'m (by omega)
        have hR₁_eq : R₁ = Polynomial.C (↑u) := by
          calc R₁ = Polynomial.C (↑u * ↑u⁻¹ : MvPolynomial (Fin m) k) * R₁ := by
                rw [Units.mul_inv, map_one, one_mul]
            _ = Polynomial.C (↑u) * R₁' := by rw [Polynomial.C_mul, mul_assoc]
            _ = Polynomial.C (↑u) := by rw [heq1, mul_one]
        exact hnu₁ (hR₁_eq ▸ u.isUnit.map Polynomial.C)
      have hd₂_pos : 1 ≤ R₂'.natDegree := by
        by_contra h0
        have heq1 := Polynomial.eq_one_of_monic_natDegree_zero hR₂'m (by omega)
        have hR₂_eq : R₂ = Polynomial.C (↑u⁻¹) := by
          calc R₂ = Polynomial.C (↑u⁻¹ * ↑u : MvPolynomial (Fin m) k) * R₂ := by
                rw [Units.inv_mul, map_one, one_mul]
            _ = Polynomial.C (↑u⁻¹) * R₂' := by rw [Polynomial.C_mul, mul_assoc]
            _ = Polynomial.C (↑u⁻¹) := by rw [heq1, mul_one]
        exact hnu₂ (hR₂_eq ▸ u⁻¹.isUnit.map Polynomial.C)
      have hd_sum : R₁'.natDegree + R₂'.natDegree = M := by
        rw [← Polynomial.natDegree_mul hR₁'m.ne_zero hR₂'m.ne_zero, ← hQeq', hQd]
      rcases isTotalHomog_of_mul_isTotalHomog hR₁'m hR₂'m (hQeq' ▸ hQh) with ⟨hth₁, hth₂⟩
      rw [hQeq', map_mul] at hQ0
      rcases mul_eq_zero.mp hQ0 with h0₁ | h0₂
      · rcases ih R₁'.natDegree (by omega) R₁' hd₁_pos hR₁'m rfl hth₁ h0₁ with
          ⟨e, G₀, he1, heM, hm', hd', hi', hth', hψ'⟩
        exact ⟨e, G₀, he1, by omega, hm', hd', hi', hth', hψ'⟩
      · rcases ih R₂'.natDegree (by omega) R₂' hd₂_pos hR₂'m rfl hth₂ h0₂ with
          ⟨e, G₀, he1, heM, hm', hd', hi', hth', hψ'⟩
        exact ⟨e, G₀, he1, by omega, hm', hd', hi', hth', hψ'⟩

/-- Gauss's lemma degree-minimality: if `A` is a UFD, `φ : A →+* B` is injective into a domain `B`,
`ψ : A[X] →+* B` extends `φ`, and `G₀ ∈ A[X]` is monic irreducible with `ψ G₀ = 0`, then no nonzero
polynomial `H ∈ A[X]` of degree strictly smaller than `G₀.natDegree` satisfies `ψ H = 0`. -/
private lemma eq_zero_of_natDegree_lt_of_monic_irred_ker {A B : Type*}
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B] [IsDomain B]
    (φ : A →+* B) (hinj : Function.Injective φ) (x : B)
    {G₀ : Polynomial A} (hGm : G₀.Monic) (hGi : Irreducible G₀)
    (hG0 : Polynomial.eval₂ φ x G₀ = 0)
    {H : Polynomial A} (hlt : H.natDegree < G₀.natDegree)
    (hH0 : Polynomial.eval₂ φ x H = 0) : H = 0 := by
  by_contra hH_ne
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  have : IsIntegrallyClosed A := ufd_isIntegrallyClosed A
  have hGK_irr : Irreducible (G₀.map ι) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hGm).mp hGi
  have hHK_ne : H.map ι ≠ 0 := fun h0 =>
    hH_ne (Polynomial.map_injective ι hι_inj (h0.trans (Polynomial.map_zero ι).symm))
  have hnot_dvd : ¬ G₀.map ι ∣ H.map ι := fun hdvd => by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hHK_ne
    rw [hGm.natDegree_map ι] at hle
    have hHle := Polynomial.natDegree_map_le (f := ι) (p := H)
    omega
  have hcop : IsCoprime (G₀.map ι) (H.map ι) :=
    hGK_irr.coprime_iff_not_dvd.mpr hnot_dvd
  rcases hcop with ⟨uK, vK, huv⟩
  rcases IsLocalization.integerNormalization_spec (nonZeroDivisors A) uK with ⟨su, hsuM, hsu⟩
  rcases IsLocalization.integerNormalization_spec (nonZeroDivisors A) vK with ⟨sv, hsvM, hsv⟩
  let uA : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) uK
  let vA : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) vK
  let sA : A := su * sv
  have hsA_ne : sA ≠ 0 :=
    mul_ne_zero (nonZeroDivisors.ne_zero hsuM) (nonZeroDivisors.ne_zero hsvM)
  have hsmul_u : uA.map ι = Polynomial.C (ι su) * uK := by
    simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using hsu
  have hsmul_v : vA.map ι = Polynomial.C (ι sv) * vK := by
    simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using hsv
  have heqK : (Polynomial.C sv * uA * G₀ + Polynomial.C su * vA * H).map ι =
      (Polynomial.C sA).map ι := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hsmul_u, hsmul_v,
      sA, map_mul]
    have h1 : Polynomial.C (ι sv) * (Polynomial.C (ι su) * uK) * G₀.map ι +
        Polynomial.C (ι su) * (Polynomial.C (ι sv) * vK) * H.map ι =
        Polynomial.C (ι su) * Polynomial.C (ι sv) * (uK * G₀.map ι + vK * H.map ι) := by
      ring
    rw [h1, huv, mul_one]
  have heqA := Polynomial.map_injective ι hι_inj heqK
  have hev := congrArg (Polynomial.eval₂ φ x) heqA
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    hG0, hH0, mul_zero, add_zero] at hev
  exact hsA_ne (hinj (hev.symm.trans (map_zero φ).symm))

/-- Pointwise separation at the origin `0 ∉ V₁` in degree at most the projective degree `δ`. -/
private lemma cone_projection_at_origin {k : Type*} [Field k] [IsAlgClosed k]
    {n d δ : ℕ} {V₁ : Set (Fin n → k)}
    (hV₁ : IsIrredAlgebraic V₁) (hV₁d : HasAlgDim V₁ d)
    (hV₁deg : HasProjectiveDegree k V₁ d δ) (h0_not : (0 : Fin n → k) ∉ V₁) :
    ∃ g : MvPolynomial (Fin n) k,
      g.totalDegree ≤ δ ∧ V₁ ⊆ zeroLocus {g} ∧ MvPolynomial.eval 0 g ≠ 0 := by
  -- Step 1: Exhibit a homogeneous polynomial `F ∈ P = projClosureIdeal V₁` monic in `X_0`.
  set P := projClosureIdeal V₁
  have hPh := projClosureIdeal_isHomogeneous V₁
  rcases projClosureIdeal_isPrime hV₁ with ⟨hPp, hPX0⟩
  have hdehomP : dehomIdeal P = MvPolynomial.vanishingIdeal k V₁ := by
    dsimp only [P]; rw [projClosureIdeal_eq_homogIdeal, dehomIdeal_homogIdeal]
  have hdP : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ P) = ((d + 1 : ℕ) : WithBot ℕ∞) :=
    ringKrullDim_quotient_homogPrime_eq_succ hPh hPp hPX0
      (hdehomP ▸ (hasAlgDim_iff_ringKrullDim hV₁.2.1 d).mp hV₁d)
  have hex_f : ∃ f ∈ MvPolynomial.vanishingIdeal k V₁, MvPolynomial.eval 0 f ≠ 0 := by
    by_contra hall
    apply h0_not
    rw [← zeroLocus_vanishingIdeal_eq_of_isAlgebraicSet hV₁.2.1, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    rw [MvPolynomial.aeval_eq_eval]
    exact not_not.mp fun hne => hall ⟨f, hf, hne⟩
  rcases hex_f with ⟨f₀, hf₀I, hf₀_0⟩
  have hc0_eq : MvPolynomial.coeff 0 f₀ = MvPolynomial.eval 0 f₀ := by
    rw [MvPolynomial.eval_eq']
    by_cases hm : (0 : Fin n →₀ ℕ) ∈ f₀.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ hne
        rcases Finsupp.ne_iff.mp hne with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
      · intro hnm; exact (hnm hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, Finset.sum_eq_zero]
      intro α hα
      rcases Finsupp.ne_iff.mp (show α ≠ 0 from fun h => hm (h ▸ hα)) with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  have hc0_ne : MvPolynomial.coeff 0 f₀ ≠ 0 := hc0_eq.symm ▸ hf₀_0
  let f₁ : MvPolynomial (Fin n) k := MvPolynomial.C (MvPolynomial.coeff 0 f₀)⁻¹ * f₀
  have hf₁I : f₁ ∈ MvPolynomial.vanishingIdeal k V₁ := Ideal.mul_mem_left _ _ hf₀I
  have hf₁_c0 : MvPolynomial.coeff 0 f₁ = 1 := by
    simp [f₁, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0_ne]
  set N := f₁.totalDegree
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hd0 : f₁.totalDegree = 0 := by omega
    have hf1_eq : f₁ = 1 := by
      ext α; rw [MvPolynomial.coeff_one]
      by_cases hα : α = 0
      · subst hα; simp [hf₁_c0]
      · rw [if_neg (Ne.symm hα)]
        by_contra hne
        rcases Finsupp.ne_iff.mp hα with ⟨i, hi⟩
        exact hi ((MvPolynomial.totalDegree_eq_zero_iff (p := f₁)).mp hd0 α
          (MvPolynomial.mem_support_iff.mpr hne) i)
    rcases hV₁.1 with ⟨x, hx⟩
    have := mem_vanishingIdeal_iff'.mp (hf1_eq ▸ hf₁I) x hx
    simp at this
  let F : MvPolynomial (Fin (n + 1)) k := homogenizePoly f₁
  have hFh : F.IsHomogeneous N := homogenizePoly_isHomogeneous f₁
  have hFP : F ∈ P := by
    rw [mem_projClosureIdeal_of_isHomogeneous hFh, dehomMap_homogenizePoly]; exact hf₁I
  have hF_mon : (MvPolynomial.finSuccEquiv k n F).Monic := by
    have hgt : ∀ j : ℕ, N < j → (MvPolynomial.finSuccEquiv k n F).coeff j = 0 := by
      intro j hj; ext α
      rw [MvPolynomial.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hFh.coeff_eq_zero (by
        rw [finsupp_degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]; omega)
    have hN_c : (MvPolynomial.finSuccEquiv k n F).coeff N = 1 := by
      ext α; rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_one]
      by_cases hα : α = 0
      · subst hα; rw [if_pos rfl]
        have hcons : Finsupp.cons N (0 : Fin n →₀ ℕ) = liftExp N 0 := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i
          · simp [liftExp_zero]
          · simp [liftExp_succ]
        rw [hcons]; unfold F homogenizePoly
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
        · change MvPolynomial.coeff (liftExp N 0) (MvPolynomial.monomial (liftExp N 0) _) = 1
          rw [MvPolynomial.coeff_monomial, if_pos rfl, hf₁_c0]
        · intro α' _ hne
          change MvPolynomial.coeff (liftExp N 0) (MvPolynomial.monomial (liftExp N α') _) = 0
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hne (by rw [← truncExp_liftExp N α', ← truncExp_liftExp N 0, heq])
        · intro hnm; exact (hnm (MvPolynomial.mem_support_iff.mpr (by rw [hf₁_c0]; simp))).elim
      · rw [if_neg (Ne.symm hα)]
        rcases Finsupp.ne_iff.mp hα with ⟨j, hj⟩
        exact hFh.coeff_eq_zero (by
          rw [finsupp_degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
          have hj1 : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj
          have : α j ≤ ∑ i : Fin n, (Finsupp.cons N α) i.succ := by
            simpa using Finset.single_le_sum (f := fun i : Fin n => α i)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega)
    have hnd : (MvPolynomial.finSuccEquiv k n F).natDegree = N :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) (by rw [hN_c]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hN_c]
  -- Step 2: Graded Linear Noether Normalization on `P' = P.comap (rename Fin.succ)`.
  let incl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.rename Fin.succ
  let P' : Ideal (MvPolynomial (Fin n) k) := P.comap incl.toRingHom
  have hP'p : P'.IsPrime := hPp.comap incl.toRingHom
  have hP'h : P'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
    intro s g hg
    have hgi : incl g ∈ P := hg
    have hmem := MvPolynomial.homogeneousComponent_mem_of_mem hPh hgi s
    rw [← MvPolynomial.rename_homogeneousComponent (φ := Fin.succ) s g] at hmem
    have hdec : (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin n) k) g s : MvPolynomial (Fin n) k) =
        MvPolynomial.homogeneousComponent s g :=
      MvPolynomial.decomposition.decompose'_apply g s
    change incl _ ∈ P; rwa [hdec]
  rcases integral_of_monic_finSuccEquiv_mem P hFP hF_mon with ⟨hι_inj, hι_int⟩
  let ι : (MvPolynomial (Fin n) k ⧸ P') →ₐ[k] (MvPolynomial (Fin (n + 1)) k ⧸ P) :=
    Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ k P).comp incl) fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rcases graded_linear_noether_normalization n P' hP'h hP'p with
    ⟨r, L, _, hLh, hφ'_inj, hφ'_int⟩
  let L1 : Fin r → MvPolynomial (Fin (n + 1)) k := fun i => incl (L i)
  have hL1h : ∀ i : Fin r, (L1 i).IsHomogeneous 1 := fun i => (hLh i).rename_isHomogeneous
  let φ : MvPolynomial (Fin r) k →ₐ[k] (MvPolynomial (Fin (n + 1)) k ⧸ P) :=
    (Ideal.Quotient.mkₐ k P).comp (MvPolynomial.aeval L1)
  have hφ_eq : φ = ι.comp ((Ideal.Quotient.mkₐ k P').comp (MvPolynomial.aeval L)) :=
    MvPolynomial.algHom_ext fun i => by
      simp only [φ, ι, L1, AlgHom.comp_apply, MvPolynomial.aeval_X,
        Ideal.Quotient.mkₐ_eq_mk]
      rfl
  have hφ_inj : Function.Injective φ := hφ_eq ▸ hι_inj.comp hφ'_inj
  have hφ_int : φ.toRingHom.IsIntegral := by
    rw [hφ_eq]
    exact RingHom.IsIntegral.trans _ ι.toRingHom hφ'_int hι_int
  have hdr := ringKrullDim_quotient_noether hPp hφ_inj hφ_int
  have hreq : r = d + 1 := Nat.cast_injective (WithBot.coe_injective (hdr.symm.trans hdP))
  subst hreq
  -- Step 3: Take a monic relation of `mk (X 0)` over `A = MvPolynomial (Fin (d + 1)) k`, extract
  -- its top total-homogeneous part, and pass to a monic irreducible total-homogeneous factor `G₀`.
  set A := MvPolynomial (Fin (d + 1)) k
  set B := MvPolynomial (Fin (n + 1)) k ⧸ P
  have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime P).mpr hPp
  let x0 : B := Ideal.Quotient.mk P (MvPolynomial.X 0)
  rcases hφ_int x0 with ⟨Q₀, hQ₀m, hQ₀_ev⟩
  set M := Q₀.natDegree
  have hM1 : 1 ≤ M := by
    by_contra h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQ₀m (by omega), Polynomial.eval₂_one] at hQ₀_ev
    exact one_ne_zero hQ₀_ev
  let liftPoly : Polynomial A → MvPolynomial (Fin (n + 1)) k := fun R =>
    ∑ j ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.aeval L1 (R.coeff j) * MvPolynomial.X 0 ^ j
  have hmk_liftPoly : ∀ R : Polynomial A,
      Ideal.Quotient.mk P (liftPoly R) = Polynomial.eval₂ φ.toRingHom x0 R := by
    intro R
    dsimp only [liftPoly]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow R]
    simp only [map_sum, Polynomial.eval₂_finsetSum, map_mul, map_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl
  have hQ₀_mem : liftPoly Q₀ ∈ P :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((hmk_liftPoly Q₀).trans hQ₀_ev)
  let Qhom : Polynomial A := totHomPart M Q₀
  have hQhom_m : Qhom.Monic ∧ Qhom.natDegree = M := by
    have hgt : ∀ j : ℕ, M < j → Qhom.coeff j = 0 := fun j hj => by
      rw [coeff_totHomPart, if_neg (by omega)]
    have hMc : Qhom.coeff M = 1 := by
      rw [coeff_totHomPart, if_pos le_rfl, Nat.sub_self,
        show Q₀.coeff M = 1 from hQ₀m.leadingCoeff,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ k)]
    have hnd : Qhom.natDegree = M :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) (by rw [hMc]; exact one_ne_zero)
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hMc], hnd⟩
  have hQhom_th : IsTotalHomog M Qhom := by
    refine ⟨fun j hj => by rw [coeff_totHomPart, if_neg (by omega)], fun j hj => ?_⟩
    rw [coeff_totHomPart, if_pos hj]
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have haev_homComp : ∀ (s : ℕ) (a : A),
      MvPolynomial.homogeneousComponent s (MvPolynomial.aeval L1 a) =
        MvPolynomial.aeval L1 (MvPolynomial.homogeneousComponent s a) := by
    intro s a
    have hasum : a = ∑ i ∈ Finset.range (a.totalDegree + 1),
        MvPolynomial.homogeneousComponent i a := by
      simpa using (MvPolynomial.sum_homogeneousComponent a).symm
    conv_lhs => rw [hasum]
    rw [map_sum, map_sum]
    by_cases hs : s < a.totalDegree + 1
    · rw [Finset.sum_eq_single s]
      · exact MvPolynomial.homogeneousComponent_eq_self
          (isHomogeneous_aeval_one
            (MvPolynomial.homogeneousComponent_isHomogeneous s a) L1 hL1h)
      · intro i _ hne
        rw [MvPolynomial.homogeneousComponent_of_mem
          (isHomogeneous_aeval_one
            (MvPolynomial.homogeneousComponent_isHomogeneous i a) L1 hL1h),
          if_neg (Ne.symm hne)]
      · intro hnm; exact (hnm (Finset.mem_range.mpr hs)).elim
    · rw [MvPolynomial.homogeneousComponent_eq_zero s a (by omega), map_zero, Finset.sum_eq_zero]
      intro i hi; rw [Finset.mem_range] at hi
      rw [MvPolynomial.homogeneousComponent_of_mem
        (isHomogeneous_aeval_one
          (MvPolynomial.homogeneousComponent_isHomogeneous i a) L1 hL1h), if_neg (by omega)]
  have hQhom_lift : liftPoly Qhom = MvPolynomial.homogeneousComponent M (liftPoly Q₀) := by
    dsimp only [liftPoly]
    rw [hQhom_m.2, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_totHomPart, if_pos (by omega), mul_comm (MvPolynomial.aeval L1 (Q₀.coeff j)),
      show M = (M - j) + j by omega,
      homogeneousComponent_mul_of_isHomogeneous_left
        (MvPolynomial.isHomogeneous_X_pow (0 : Fin (n + 1)) j),
      show M - j + j - j = M - j by omega, haev_homComp, mul_comm]
  have hQhom_ev : Polynomial.eval₂ φ.toRingHom x0 Qhom = 0 := by
    rw [← hmk_liftPoly, hQhom_lift]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (MvPolynomial.homogeneousComponent_mem_of_mem hPh hQ₀_mem M)
  let ψ : Polynomial A →+* B := Polynomial.eval₂RingHom φ.toRingHom x0
  rcases exists_monic_irred_totalHomog_in_ker ψ M Qhom hM1 hQhom_m.1 hQhom_m.2 hQhom_th hQhom_ev
    with ⟨e, G₀, he1, _, hGm, hGd, hGi, hGth, hG0⟩
  -- Step 4: Hockey-stick dimension bound `e ≤ δ`.
  have hlow_e : ∀ t : ℕ, e ≤ t →
      ∑ j ∈ Finset.range e, Nat.choose (t - j + d) d ≤ projHilbertFn k V₁ t := by
    intro t ht
    let Dom := ∀ j : Fin e, MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k (t - j.val)
    set HS := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k t
    let NP : Submodule k HS := (P.restrictScalars k).comap HS.subtype
    have : Module.Finite k HS := finiteDimensional_homogeneousSubmodule k (n + 1) t
    have : Module.Finite k (HS ⧸ NP) := Module.Finite.quotient k NP
    have : ∀ j : Fin e,
        Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k (t - j.val)) :=
      fun j => finiteDimensional_homogeneousSubmodule k (d + 1) (t - j.val)
    have hterm_hom : ∀ (j : Fin e)
        (a : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k (t - j.val)),
        (MvPolynomial.aeval L1 a.1 * MvPolynomial.X 0 ^ j.val).IsHomogeneous t := by
      intro j a
      have h1 := (isHomogeneous_aeval_one a.2 L1 hL1h).mul
        (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) j.val)
      have := j.2
      rwa [show t - j.val + j.val = t by omega] at h1
    let emb : Dom →ₗ[k] (HS ⧸ NP) :=
      { toFun := fun v => Submodule.Quotient.mk
          ⟨∑ j : Fin e, MvPolynomial.aeval L1 (v j).1 * MvPolynomial.X 0 ^ j.val,
            Submodule.sum_mem _ fun j _ => hterm_hom j (v j)⟩
        map_add' := fun v₁ v₂ => by
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
          change ∑ j : Fin e, MvPolynomial.aeval L1 (v₁ j + v₂ j).1 * MvPolynomial.X 0 ^ j.val =
            (∑ j : Fin e, MvPolynomial.aeval L1 (v₁ j).1 * MvPolynomial.X 0 ^ j.val) +
            (∑ j : Fin e, MvPolynomial.aeval L1 (v₂ j).1 * MvPolynomial.X 0 ^ j.val)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Submodule.coe_add, map_add, add_mul]
        map_smul' := fun c v => by
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          change ∑ j : Fin e, MvPolynomial.aeval L1 (c • v j).1 * MvPolynomial.X 0 ^ j.val =
            c • ∑ j : Fin e, MvPolynomial.aeval L1 (v j).1 * MvPolynomial.X 0 ^ j.val
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Submodule.coe_smul_of_tower, AlgHom.map_smul_of_tower, smul_mul_assoc] }
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hmem : ∑ j : Fin e, MvPolynomial.aeval L1 (v j).1 * MvPolynomial.X 0 ^ j.val ∈ P :=
        (Submodule.Quotient.mk_eq_zero NP).mp hv
      let H : Polynomial A := ∑ j : Fin e, Polynomial.C (v j).1 * Polynomial.X ^ j.val
      have hH_ev : Polynomial.eval₂ φ.toRingHom x0 H = 0 := by
        dsimp only [H]
        simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_sum] at hq
        rw [← hq]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]; rfl
      have hH_lt : H.natDegree < G₀.natDegree := by
        rw [hGd]
        refine lt_of_le_of_lt
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
          (show e - 1 < e by omega)
        dsimp only [H]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.2; omega)
      have hH0 : H = 0 :=
        eq_zero_of_natDegree_lt_of_monic_irred_ker φ.toRingHom hφ_inj x0 hGm hGi hG0 hH_lt hH_ev
      funext i; apply Subtype.ext
      have hci := congrArg (fun p => p.coeff i.val) hH0
      simp only [H, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hci
      rw [Finset.sum_eq_single i] at hci
      · rw [if_pos rfl] at hci; exact hci
      · intro j _ hne; exact if_neg fun h => hne (Fin.ext h.symm)
      · intro hnm; exact (hnm (Finset.mem_univ i)).elim
    have hfr := LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hdom_fr : Module.finrank k Dom = ∑ j ∈ Finset.range e, Nat.choose (t - j + d) d := by
      rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => finrank_homogeneousSubmodule_succ k d (t - j.val)
    rwa [hdom_fr] at hfr
  have he_le : e ≤ δ := by
    rcases hV₁deg with ⟨_, p, t₀, hp_ev, hp_gt, hp_lead⟩
    let q : Polynomial ℚ :=
      ∑ j ∈ Finset.range e, shiftPoly (binomPoly d) ((d : ℚ) - (j : ℚ))
    have hbd := binomPoly_natDegree_and_lead d
    have hq_gt : ∀ i : ℕ, d < i → q.coeff i = 0 := fun i hi => by
      simp only [q, Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => (shiftPoly_coeff_preserve hbd.2.1 _).1 i hi
    have hq_lead : (Nat.factorial d : ℚ) * q.coeff d = (e : ℚ) := by
      simp only [q, Polynomial.finsetSum_coeff, (shiftPoly_coeff_preserve hbd.2.1 _).2,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (Nat.factorial d : ℚ) * ((e : ℚ) * (binomPoly d).coeff d)
          = (e : ℚ) * ((Nat.factorial d : ℚ) * (binomPoly d).coeff d) := by ring
        _ = (e : ℚ) := by rw [hbd.2.2, mul_one]
    have hcle : q.coeff d ≤ p.coeff d :=
      coeff_le_of_eventually_le hq_gt hp_gt (t₀ := max e t₀) fun t ht => by
        rw [← hp_ev t (by omega)]
        have hqev : q.eval (t : ℚ) =
            (∑ j ∈ Finset.range e, Nat.choose (t - j + d) d : ℚ) := by
          simp only [q, Polynomial.eval_finsetSum, shiftPoly_eval]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have harg : (t : ℚ) + ((d : ℚ) - (j : ℚ)) = ((t - j + d : ℕ) : ℚ) := by
            rw [Nat.cast_add, Nat.cast_sub (by omega)]; ring
          rw [harg, binomPoly_eval_nat]
        rw [hqev]
        exact_mod_cast hlow_e t (by omega)
    have hq_le : (e : ℚ) ≤ (δ : ℚ) := by
      rw [← hq_lead, ← hp_lead]
      exact mul_le_mul_of_nonneg_left hcle (Nat.cast_nonneg _)
    exact_mod_cast hq_le
  -- Step 5: Dehomogenize `GS = liftPoly G₀ ∈ P` (homogeneous of degree `e`) to obtain `g`.
  let GS : MvPolynomial (Fin (n + 1)) k := liftPoly G₀
  have hGS_P : GS ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp ((hmk_liftPoly G₀).trans hG0)
  have hGS_hom : GS.IsHomogeneous e := by
    dsimp only [GS, liftPoly]
    rw [hGd]
    change _ ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k e
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 := (isHomogeneous_aeval_one (hGth.2 j (by omega)) L1 hL1h).mul
      (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) j)
    rwa [show e - j + j = e by omega] at h1
  let g : MvPolynomial (Fin n) k := dehomMap k n GS
  have hg_deg : g.totalDegree ≤ δ := (dehomMap_totalDegree_le_of_isHomogeneous hGS_hom).trans he_le
  have hg_van : V₁ ⊆ zeroLocus {g} := by
    have hgI : g ∈ MvPolynomial.vanishingIdeal k V₁ :=
      (mem_projClosureIdeal_of_isHomogeneous hGS_hom).mp hGS_P
    intro x hx _ hf
    rw [Set.mem_singleton_iff.mp hf]
    exact mem_vanishingIdeal_iff'.mp hgI x hx
  have hg_0 : MvPolynomial.eval 0 g = 1 := by
    have hdehom_L1 : ∀ i : Fin (d + 1), dehomMap k n (L1 i) = L i := fun i => by
      change (dehomMap k n).comp incl (L i) = AlgHom.id k _ (L i)
      congr 1; ext j; simp [dehomMap, incl]
    have hdehom_aev : ∀ a : A, dehomMap k n (MvPolynomial.aeval L1 a) = MvPolynomial.aeval L a :=
      fun a => by
        change ((dehomMap k n).comp (MvPolynomial.aeval L1)) a = MvPolynomial.aeval L a
        congr 1; ext i; simp [hdehom_L1]
    have hX0d : dehomMap k n (MvPolynomial.X 0) = 1 := by simp [dehomMap]
    dsimp only [g, GS, liftPoly]
    rw [hGd, map_sum, map_sum, Finset.sum_range_succ]
    have htop : MvPolynomial.eval 0
        (dehomMap k n (MvPolynomial.aeval L1 (G₀.coeff e) * MvPolynomial.X 0 ^ e)) = 1 := by
      have hce : G₀.coeff e = 1 := by rw [← hGd]; exact hGm.leadingCoeff
      simp [hce, hX0d]
    have hrest : ∑ j ∈ Finset.range e, MvPolynomial.eval 0
        (dehomMap k n (MvPolynomial.aeval L1 (G₀.coeff j) * MvPolynomial.X 0 ^ j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_mul, map_pow, hX0d, one_pow, mul_one, hdehom_aev]
      have hhom : (MvPolynomial.aeval L (G₀.coeff j)).IsHomogeneous (e - j) :=
        isHomogeneous_aeval_one (hGth.2 j (by omega)) L hLh
      have hmem := isHomogeneous_mem_irrelIdeal hhom (by omega)
      have hker : irrelIdeal k n ≤ RingHom.ker (MvPolynomial.eval (0 : Fin n → k)) :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; change MvPolynomial.eval 0 _ = 0; simp)
      exact hker hmem
    rw [hrest, htop, zero_add]
  exact ⟨g, hg_deg, hg_van, by rw [hg_0]; exact one_ne_zero⟩

/-- Translation invariance of `IsIrredAlgebraic`, `HasAlgDim`, and `HasProjectiveDegree`. -/
private lemma translate_preserves_irred_dim_deg {k : Type*} [Field k] {n d δ : ℕ}
    {V₀ : Set (Fin n → k)} (q : Fin n → k)
    (hV₀ : IsIrredAlgebraic V₀) (hV₀d : HasAlgDim V₀ d)
    (hV₀deg : HasProjectiveDegree k V₀ d δ) :
    let V₁ : Set (Fin n → k) := {x | x + q ∈ V₀}
    IsIrredAlgebraic V₁ ∧ HasAlgDim V₁ d ∧ HasProjectiveDegree k V₁ d δ := by
  intro V₁
  let sh : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (q i)
  let shInv : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (q i)
  have hev_sh : ∀ (x : Fin n → k) (f : MvPolynomial (Fin n) k),
      MvPolynomial.eval x (sh f) = MvPolynomial.eval (x + q) f := fun x f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [sh]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, hf]; simp [sh]
  have hev_shInv : ∀ (x : Fin n → k) (f : MvPolynomial (Fin n) k),
      MvPolynomial.eval x (shInv f) = MvPolynomial.eval (x - q) f := fun x f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [shInv]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, hf]; simp [shInv]
  have hsh_alg : ∀ {S : Set (Fin n → k)}, IsAlgebraicSet S →
      IsAlgebraicSet {x | x + q ∈ S} := by
    rintro S ⟨F, rfl⟩
    refine ⟨sh '' F, ?_⟩
    ext x
    exact ⟨fun hx f hf => by rcases hf with ⟨f₀, hf₀, rfl⟩; rw [hev_sh]; exact hx f₀ hf₀,
      fun hx f hf => by rw [← hev_sh]; exact hx (sh f) ⟨f, hf, rfl⟩⟩
  have hshInv_alg : ∀ {S : Set (Fin n → k)}, IsAlgebraicSet S →
      IsAlgebraicSet {x | x - q ∈ S} := by
    rintro S ⟨F, rfl⟩
    refine ⟨shInv '' F, ?_⟩
    ext x
    exact ⟨fun hx f hf => by rcases hf with ⟨f₀, hf₀, rfl⟩; rw [hev_shInv]; exact hx f₀ hf₀,
      fun hx f hf => by rw [← hev_shInv]; exact hx (shInv f) ⟨f, hf, rfl⟩⟩
  have hsh_irred : ∀ {S : Set (Fin n → k)}, IsIrredAlgebraic S →
      IsIrredAlgebraic {x | x + q ∈ S} := by
    intro S ⟨⟨x₀, hx₀⟩, hSa, hSi⟩
    refine ⟨⟨x₀ - q, by simpa using hx₀⟩, hsh_alg hSa, fun A B hA hB hsub => ?_⟩
    rcases hSi {y | y - q ∈ A} {y | y - q ∈ B} (hshInv_alg hA) (hshInv_alg hB)
      (fun y hy => by
        have : y - q ∈ A ∪ B := hsub (show (y - q) + q ∈ S by simpa using hy)
        exact this) with h1 | h2
    · left; intro x hx; have := h1 (show x + q ∈ S from hx); simpa using this
    · right; intro x hx; have := h2 (show x + q ∈ S from hx); simpa using this
  have hshInv_irred : ∀ {S : Set (Fin n → k)}, IsIrredAlgebraic S →
      IsIrredAlgebraic {x | x - q ∈ S} := by
    intro S ⟨⟨x₀, hx₀⟩, hSa, hSi⟩
    refine ⟨⟨x₀ + q, by simpa using hx₀⟩, hshInv_alg hSa, fun A B hA hB hsub => ?_⟩
    rcases hSi {y | y + q ∈ A} {y | y + q ∈ B} (hsh_alg hA) (hsh_alg hB)
      (fun y hy => hsub (show (y + q) - q ∈ S by simpa using hy)) with h1 | h2
    · left; intro x hx; have := h1 (show x - q ∈ S from hx); simpa using this
    · right; intro x hx; have := h2 (show x - q ∈ S from hx); simpa using this
  have hV₁d : HasAlgDim V₁ d := by
    refine ⟨?_, fun m ⟨C, hC, hsm⟩ => hV₀d.2 m ⟨fun i => {y | y - q ∈ C i},
      fun i => ⟨hshInv_irred (hC i).1, fun y hy => by
        have := (hC i).2 hy; simpa [V₁] using this⟩,
      fun i j hij => lt_of_le_of_ne (fun y hy => (hsm hij).le hy) fun heq => (hsm hij).ne (by
        ext x; have := Set.ext_iff.mp heq (x + q); simpa using this)⟩⟩
    rcases hV₀d.1 with ⟨C, hC, hsm⟩
    exact ⟨fun i => {x | x + q ∈ C i},
      fun i => ⟨hsh_irred (hC i).1, fun x hx => (hC i).2 hx⟩,
      fun i j hij => lt_of_le_of_ne (fun x hx => (hsm hij).le hx) fun heq => (hsm hij).ne (by
        ext y; have := Set.ext_iff.mp heq (y - q); simpa using this)⟩
  -- Degree-preserving homogeneous automorphism `Tq` of `k[X_0, ..., X_n]`.
  let tfwd : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0)
      fun i => MvPolynomial.X i.succ + MvPolynomial.C (q i) * MvPolynomial.X 0)
  let tbwd : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0)
      fun i => MvPolynomial.X i.succ - MvPolynomial.C (q i) * MvPolynomial.X 0)
  have htf_hom : ∀ {t : ℕ} {F : MvPolynomial (Fin (n + 1)) k},
      F.IsHomogeneous t → (tfwd F).IsHomogeneous t := fun {t F} hF =>
    isHomogeneous_algHom tfwd hF fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [tfwd] using MvPolynomial.isHomogeneous_X k (0 : Fin (n + 1))
      · simpa [tfwd] using (MvPolynomial.isHomogeneous_X k j.succ).add
          (MvPolynomial.isHomogeneous_C_mul_X (q j) 0)
  have htb_hom : ∀ {t : ℕ} {F : MvPolynomial (Fin (n + 1)) k},
      F.IsHomogeneous t → (tbwd F).IsHomogeneous t := fun {t F} hF =>
    isHomogeneous_algHom tbwd hF fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [tbwd] using MvPolynomial.isHomogeneous_X k (0 : Fin (n + 1))
      · simpa [tbwd] using (MvPolynomial.isHomogeneous_X k j.succ).sub
          (MvPolynomial.isHomogeneous_C_mul_X (q j) 0)
  have htfb : ∀ F, tfwd (tbwd F) = F := fun F => by
    change (tfwd.comp tbwd) F = AlgHom.id k _ F
    congr 1
    refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [tfwd, tbwd]
  have htbf : ∀ F, tbwd (tfwd F) = F := fun F => by
    change (tbwd.comp tfwd) F = AlgHom.id k _ F
    congr 1
    refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [tfwd, tbwd]
  have hdehom_tf : ∀ F, dehomMap k n (tfwd F) = sh (dehomMap k n F) := fun F => by
    change ((dehomMap k n).comp tfwd) F = (sh.comp (dehomMap k n)) F
    congr 1; refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i <;>
      simp [dehomMap, tfwd, sh]
  have hdehom_tb : ∀ F, dehomMap k n (tbwd F) = shInv (dehomMap k n F) := fun F => by
    change ((dehomMap k n).comp tbwd) F = (shInv.comp (dehomMap k n)) F
    congr 1; refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i <;>
      simp [dehomMap, tbwd, shInv]
  have hhilb_eq : ∀ t : ℕ, projHilbertFn k V₁ t = projHilbertFn k V₀ t := by
    intro t
    set H := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k t
    let N0 : Submodule k H := ((projClosureIdeal V₀).restrictScalars k).comap H.subtype
    let N1 : Submodule k H := ((projClosureIdeal V₁).restrictScalars k).comap H.subtype
    let l01 : H →ₗ[k] H :=
      { toFun := fun x => ⟨tfwd x.1, htf_hom x.2⟩
        map_add' := fun x y => Subtype.ext (map_add tfwd x.1 y.1)
        map_smul' := fun c x => Subtype.ext (AlgHom.map_smul_of_tower tfwd c x.1) }
    let l10 : H →ₗ[k] H :=
      { toFun := fun x => ⟨tbwd x.1, htb_hom x.2⟩
        map_add' := fun x y => Subtype.ext (map_add tbwd x.1 y.1)
        map_smul' := fun c x => Subtype.ext (AlgHom.map_smul_of_tower tbwd c x.1) }
    let e : (H ⧸ N1) ≃ₗ[k] (H ⧸ N0) :=
      LinearEquiv.ofLinearMap
        (Submodule.liftQ N1 ((Submodule.mkQ N0).comp l10) fun x hx => by
          apply (Submodule.Quotient.mk_eq_zero N0).mpr
          change tbwd x.1 ∈ projClosureIdeal V₀
          rw [mem_projClosureIdeal_of_isHomogeneous (htb_hom x.2), hdehom_tb,
            mem_vanishingIdeal_iff']
          have hx' : dehomMap k n x.1 ∈ MvPolynomial.vanishingIdeal k V₁ :=
            (mem_projClosureIdeal_of_isHomogeneous x.2).mp hx
          intro y hy
          rw [hev_shInv]
          exact mem_vanishingIdeal_iff'.mp hx' (y - q) (by simpa [V₁] using hy))
        (Submodule.liftQ N0 ((Submodule.mkQ N1).comp l01) fun x hx => by
          apply (Submodule.Quotient.mk_eq_zero N1).mpr
          change tfwd x.1 ∈ projClosureIdeal V₁
          rw [mem_projClosureIdeal_of_isHomogeneous (htf_hom x.2), hdehom_tf,
            mem_vanishingIdeal_iff']
          have hx' : dehomMap k n x.1 ∈ MvPolynomial.vanishingIdeal k V₀ :=
            (mem_projClosureIdeal_of_isHomogeneous x.2).mp hx
          intro y hy
          rw [hev_sh]
          exact mem_vanishingIdeal_iff'.mp hx' (y + q) hy)
        (LinearMap.ext fun z => by
          rcases Submodule.Quotient.mk_surjective N0 z with ⟨x, rfl⟩
          exact congrArg (Submodule.Quotient.mk (p := N0)) (Subtype.ext (htbf x.1)))
        (LinearMap.ext fun z => by
          rcases Submodule.Quotient.mk_surjective N1 z with ⟨x, rfl⟩
          exact congrArg (Submodule.Quotient.mk (p := N1)) (Subtype.ext (htfb x.1)))
    exact e.finrank_eq
  refine ⟨hsh_irred hV₀, hV₁d, ?_⟩
  rcases hV₀deg with ⟨hδ1, p, t₀, hev, hgt, hlead⟩
  exact ⟨hδ1, p, t₀, fun t ht => by rw [hhilb_eq, hev t ht], hgt, hlead⟩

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
  have hpt : ∀ q : Fin n → k, q ∉ V₀ →
      ∃ g : MvPolynomial (Fin n) k,
        g.totalDegree ≤ δ ∧ V₀ ⊆ zeroLocus {g} ∧ MvPolynomial.eval q g ≠ 0 := by
    intro q hq
    rcases translate_preserves_irred_dim_deg q hV₀ hV₀d hV₀deg with ⟨hV₁, hV₁d, hV₁deg⟩
    have h0_not : (0 : Fin n → k) ∉ {x : Fin n → k | x + q ∈ V₀} := by simpa using hq
    rcases cone_projection_at_origin hV₁ hV₁d hV₁deg h0_not with ⟨g₁, hg₁_deg, hg₁_van, hg₁_0⟩
    let shInv : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
      MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (q i)
    have hev : ∀ (x : Fin n → k) (f : MvPolynomial (Fin n) k),
        MvPolynomial.eval x (shInv f) = MvPolynomial.eval (x - q) f := fun x f => by
      induction f using MvPolynomial.induction_on with
      | C a => simp [shInv]
      | add f h hf hh => simp [map_add, hf, hh]
      | mul_X f i hf => rw [map_mul, map_mul, hf]; simp [shInv]
    let g := shInv g₁
    have hg_deg : g.totalDegree ≤ g₁.totalDegree := by
      have hsum : g = ∑ α ∈ g₁.support,
          shInv (MvPolynomial.monomial α (MvPolynomial.coeff α g₁)) := by
        dsimp only [g]; conv_lhs => rw [g₁.as_sum]; exact map_sum shInv _ _
      rw [hsum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hα)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hlin : (MvPolynomial.X i - MvPolynomial.C (q i)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (by rw [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_C]))
      exact (Nat.mul_le_mul_left (α i) hlin).trans (by simp)
    refine ⟨g, hg_deg.trans hg₁_deg, ?_, ?_⟩
    · intro x hx _ hf
      rw [Set.mem_singleton_iff.mp hf, hev]
      exact hg₁_van (show (x - q) + q ∈ V₀ by simpa using hx) g₁ rfl
    · rw [hev, sub_self]; exact hg₁_0
  have hfin : ∀ bad : Finset (Fin n → k), (∀ q ∈ bad, q ∉ V₀) →
      ∃ g : MvPolynomial (Fin n) k,
        g.totalDegree ≤ δ ∧ V₀ ⊆ zeroLocus {g} ∧
        ∀ q ∈ bad, MvPolynomial.eval q g ≠ 0 :=
    fun bad hbad => simultaneous_poly_separation bad fun q hq => hpt q (hbad q hq)
  refine ⟨hpt, hfin, ?_⟩
  have hdef : DefinedInDegree δ V₀ := by
    let F : Set (MvPolynomial (Fin n) k) := {g | g.totalDegree ≤ δ ∧ V₀ ⊆ zeroLocus {g}}
    refine ⟨F, fun g hg => hg.1, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx g hg; exact hg.2 hx g rfl
    · intro x hx
      by_contra hnot
      rcases hpt x hnot with ⟨g, hgd, hgv, hgx⟩
      exact hgx (hx g ⟨hgd, hgv⟩)
  exact definedInDegree_iff_finset.mp hdef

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
  rcases weighted_affine_bezout k n D hD V hV with
    ⟨comps, dimOf, degOf, hcomps, _, hprops, _, hstrict⟩
  have hsingle : ∃ g : MvPolynomial (Fin n) k,
      g.totalDegree ≤ D ^ (n - d) - 1 ∧ SinglesOut V V₀ (zeroLocus {g}) d := by
    by_cases hVV₀ : V = V₀
    · refine ⟨0, by simp, ?_⟩
      rw [SinglesOut, zeroLocus_singleton_zero, Set.inter_univ]
      exact ⟨hV₀, fun Z hZ _ =>
        (hZ.2.2 V (hVV₀ ▸ hV₀.1) hZ.2.1 Set.Subset.rfl).symm.trans hVV₀⟩
    · rcases hstrict V₀ d hV₀ hV₀d hVV₀ with ⟨hV₀m, hdm, _, _, hdeg_le⟩
      have hdegV₀ : HasProjectiveDegree k V₀ d (degOf V₀) :=
        hdm ▸ (hprops V₀ hV₀m).2.2.2.2.1
      classical
      let others := comps.erase V₀
      have hpt_out : ∀ Z ∈ others, ∃ q ∈ Z, q ∉ V₀ := by
        intro Z hZ
        have hZc : IsIrredComponent Z V := (hcomps Z).mp (Finset.mem_of_mem_erase hZ)
        have hne : Z ≠ V₀ := Finset.ne_of_mem_erase hZ
        have hnsub : ¬ Z ⊆ V₀ := fun hsub =>
          hne (hZc.2.2 V₀ hV₀.1 hsub hV₀.2.1).symm
        exact Set.not_subset.mp hnsub
      have hbad_ex : ∃ bad : Finset (Fin n → k),
          (∀ q ∈ bad, q ∉ V₀) ∧ ∀ Z ∈ others, ∃ q ∈ Z, q ∈ bad := by
        have hstep : ∀ s : Finset (Set (Fin n → k)), s ⊆ others →
            ∃ bad : Finset (Fin n → k), (∀ q ∈ bad, q ∉ V₀) ∧ ∀ Z ∈ s, ∃ q ∈ Z, q ∈ bad := by
          intro s
          refine Finset.induction_on s (fun _ => ⟨∅, by simp, by simp⟩) ?_
          intro Z₀ s _ ih hsub
          rcases ih (fun Z hZ => hsub (Finset.mem_insert_of_mem hZ)) with ⟨b₀, hn₀, ha₀⟩
          rcases hpt_out Z₀ (hsub (Finset.mem_insert_self Z₀ s)) with ⟨q₀, hq₀Z, hq₀n⟩
          refine ⟨insert q₀ b₀, ?_, ?_⟩
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hq₀n
            · exact hn₀ q hq'
          · intro Z hZ
            rcases Finset.mem_insert.mp hZ with rfl | hZ'
            · exact ⟨q₀, hq₀Z, Finset.mem_insert_self q₀ b₀⟩
            · rcases ha₀ Z hZ' with ⟨q, hqZ, hqb⟩
              exact ⟨q, hqZ, Finset.mem_insert_of_mem hqb⟩
        exact hstep others Finset.Subset.rfl
      rcases hbad_ex with ⟨bad, hbad_out, hbad_hit⟩
      rcases (irreducible_cone_projection k V₀ hV₀.1 hV₀d hdegV₀).2.1 bad hbad_out with
        ⟨g, hgd, hgv, hgbad⟩
      refine ⟨g, hgd.trans hdeg_le,
        singlesOut_of_poly_sep (definedInDegree_isAlgebraicSet hV) hVd hV₀ g hgv ?_⟩
      intro Z hZc _ hZne
      rcases hbad_hit Z (Finset.mem_erase.mpr ⟨hZne, (hcomps Z).mpr hZc⟩) with ⟨q, hqZ, hqb⟩
      exact ⟨q, hqZ, hgbad q hqb⟩
  refine ⟨hsingle, ?_, ?_⟩
  · intro hVV₀
    rcases hstrict V₀ d hV₀ hV₀d hVV₀ with ⟨hV₀m, hdm, hdn_lt, hD2, hdeg_le⟩
    have hdegV₀ : HasProjectiveDegree k V₀ d (degOf V₀) :=
      hdm ▸ (hprops V₀ hV₀m).2.2.2.2.1
    rcases (irreducible_cone_projection k V₀ hV₀.1 hV₀d hdegV₀).2.2 with ⟨G, hG, hV₀G⟩
    have hGB : ∀ g ∈ G, g.totalDegree ≤ D ^ (n - d) - 1 := fun g hg => (hG g hg).trans hdeg_le
    have hint : V ∩ V₀ = V₀ := Set.inter_eq_right.mpr hV₀.2.1
    have hself_comp : IsIrredComponent V₀ V₀ :=
      ⟨hV₀.1, Set.Subset.rfl, fun Z _ h1 h2 => Set.Subset.antisymm h2 h1⟩
    have hself_uniq : ∀ Z, IsIrredComponent Z V₀ → HasAlgDim Z d → Z = V₀ :=
      fun Z hZ _ => (hZ.2.2 V₀ hV₀.1 hZ.2.1 Set.Subset.rfl).symm
    have hso : SinglesOut V V₀ V₀ d := by
      rw [SinglesOut, hint]; exact ⟨hself_comp, hself_uniq⟩
    have hstand : SinglesOutStandalone (D ^ (n - d) - 1) V₀ V₀ d :=
      ⟨⟨G, fun g hg => hGB g hg, hV₀G⟩, hV₀d, hself_comp, hself_uniq⟩
    exact ⟨hdn_lt, hD2, G, hGB, hV₀G, hint, hso, hstand⟩
  · intro hcod
    rcases hsingle with ⟨g, hgd, hso⟩
    have hpow : D ^ (n - d) ≤ D ^ 2 := Nat.pow_le_pow_right hD hcod
    exact ⟨g, hgd.trans (by omega), hso⟩

end ConeProjectionAndSharpBounds

/-! ### Section 5: Sharpened binomial family, complete codimension sandwich, and refutations -/

section BinomialFamily

private lemma binomialExp_zero (c D : ℕ) : binomialExp c D 0 = 1 := rfl

private lemma binomialExp_one {c D : ℕ} (hc : 2 ≤ c) (hD : 2 ≤ D) :
    binomialExp c D 1 = (D - 1) ^ 2 * D ^ (c - 2) + 1 := by
  have h1c : 1 < c := by omega
  simp only [binomialExp, one_ne_zero, if_false, if_pos h1c]
  have hpow : D ^ (c - 1) = D * D ^ (c - 2) := by
    rw [← pow_succ', show c - 2 + 1 = c - 1 by omega]
  have hsub_idx : c - 1 - 1 = c - 2 := by omega
  rw [hsub_idx, hpow]
  have hle : D ^ (c - 2) ≤ D * D ^ (c - 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hsub : D * D ^ (c - 2) - D ^ (c - 2) = (D - 1) * D ^ (c - 2) := by
    rw [Nat.sub_mul, one_mul]
  rw [hsub, sq, mul_assoc]

private lemma binomialExp_last (c D : ℕ) (hc : 1 ≤ c) :
    binomialExp c D c = (D - 1) * D ^ (c - 1) + 1 := by
  simp [binomialExp, show c ≠ 0 by omega]

private lemma binomialExp_pos (c D j : ℕ) : 1 ≤ binomialExp c D j := by
  unfold binomialExp
  split_ifs <;> omega

private lemma binomialExp_ge_one_idx {c D j : ℕ} (hc : 2 ≤ c) (hD : 2 ≤ D)
    (hj1 : 1 ≤ j) (hjc : j ≤ c) :
    binomialExp c D 1 ≤ binomialExp c D j := by
  have h1c : 1 < c := by omega
  by_cases hjlt : j < c
  · simp only [binomialExp, one_ne_zero, show j ≠ 0 by omega, if_false, if_pos h1c, if_pos hjlt]
    have hpow : D ^ (c - 1 - j) ≤ D ^ (c - 1 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : D ^ (c - 1) - D ^ (c - 1 - 1) ≤ D ^ (c - 1) - D ^ (c - 1 - j) :=
      Nat.sub_le_sub_left hpow _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub) 1
  · have hj_eq : j = c := by omega
    subst hj_eq
    simp only [binomialExp, one_ne_zero, show j ≠ 0 by omega, if_false, if_pos h1c,
      lt_irrefl, if_false]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) 1

private lemma binomialExp_eq_first {c D : ℕ} (hc : 2 ≤ c) (hD : 2 ≤ D) :
    (D - 1) + binomialExp c D (c - 1) = binomialExp c D c := by
  have hlt : c - 1 < c := by omega
  have hne : c - 1 ≠ 0 := by omega
  have hsub : c - 1 - (c - 1) = 0 := by omega
  simp only [binomialExp, hne, show c ≠ 0 by omega, if_false, if_pos hlt, lt_irrefl, hsub,
    pow_zero]
  have hpow : 1 ≤ D ^ (c - 1) := Nat.one_le_pow _ _ (by omega)
  zify [hpow, show 1 ≤ D by omega]
  ring

private lemma binomialExp_eq_step {c D j : ℕ} (hc : 2 ≤ c) (hD : 2 ≤ D)
    (hj1 : 1 ≤ j) (hjlt : j < c) :
    D * binomialExp c D j = binomialExp c D (j - 1) + (D - 1) * binomialExp c D c := by
  rw [binomialExp_last c D (by omega)]
  have hjne : j ≠ 0 := by omega
  have hLHS : binomialExp c D j = (D - 1) * (D ^ (c - 1) - D ^ (c - 1 - j)) + 1 := by
    simp [binomialExp, hjne, hjlt]
  rw [hLHS]
  by_cases hj1' : j = 1
  · subst hj1'
    simp only [Nat.sub_self, binomialExp_zero]
    have hle : D ^ (c - 1 - 1) ≤ D ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdpow : D * D ^ (c - 1 - 1) = D ^ (c - 1) := by
      rw [← pow_succ', show c - 1 - 1 + 1 = c - 1 by omega]
    zify [hle, show 1 ≤ D by omega]
    linear_combination -(D - 1 : ℤ) * (by exact_mod_cast hdpow :
      (D : ℤ) * (D : ℤ) ^ (c - 1 - 1) = (D : ℤ) ^ (c - 1))
  · have hjm_ne : j - 1 ≠ 0 := by omega
    have hjm_lt : j - 1 < c := by omega
    have hRHS : binomialExp c D (j - 1) =
        (D - 1) * (D ^ (c - 1) - D ^ (c - 1 - (j - 1))) + 1 := by
      simp [binomialExp, hjm_ne, hjm_lt]
    rw [hRHS]
    have hle1 : D ^ (c - 1 - j) ≤ D ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : D ^ (c - 1 - (j - 1)) ≤ D ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdpow : D * D ^ (c - 1 - j) = D ^ (c - 1 - (j - 1)) := by
      rw [← pow_succ', show c - 1 - j + 1 = c - 1 - (j - 1) by omega]
    zify [hle1, hle2, show 1 ≤ D by omega]
    linear_combination -(D - 1 : ℤ) * (by exact_mod_cast hdpow :
      (D : ℤ) * (D : ℤ) ^ (c - 1 - j) = (D : ℤ) ^ (c - 1 - (j - 1)))

/-- Over every field `k` of every characteristic (with no roots-of-unity assumption), the
set-theoretic zero locus of `binomialGenerators k n d D` decomposes into `flatComponent k n d`
union `monomialComponent k n d D`. -/
private lemma binomialVariety_eq_union (k : Type*) [Field k] {n d D : ℕ}
    (hd : 1 ≤ d) (hn : d + 2 ≤ n) (hD : 2 ≤ D) :
    binomialVariety k n d D = flatComponent k n d ∪ monomialComponent k n d D := by
  set c := n - d
  have hc2 : 2 ≤ c := by omega
  have hcn : c < n := by omega
  let idx : ∀ j, j ≤ c → Fin n := fun j hj => ⟨j, by omega⟩
  ext x
  constructor
  · intro hx
    have heq0 : x (idx 0 (by omega)) ^ (D - 1) * x (idx (c - 1) (by omega)) =
        x (idx c le_rfl) := by
      have h0 := hx _ (Or.inl ⟨idx 0 (by omega), idx (c - 1) (by omega), idx c le_rfl,
        rfl, rfl, rfl, rfl⟩)
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X] at h0
      exact sub_eq_zero.mp h0
    have heqj : ∀ (j : ℕ) (hj : j < c), 1 ≤ j →
        x (idx j hj.le) ^ D = x (idx (j - 1) (by omega)) * x (idx c le_rfl) ^ (D - 1) := by
      intro j hj hj1
      have h0 := hx _ (Or.inr ⟨idx j hj.le, idx (j - 1) (by omega), idx c le_rfl,
        hj1, hj, by change j - 1 + 1 = j; omega, rfl, rfl⟩)
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X] at h0
      exact sub_eq_zero.mp h0
    by_cases hxc : x (idx c le_rfl) = 0
    · left
      intro i hi1 hic
      by_cases hlt : i.val < c
      · have hfi : i = idx i.val hlt.le := Fin.ext rfl
        rw [hfi]
        have hj := heqj i.val hlt hi1
        rw [hxc, zero_pow (by omega), mul_zero] at hj
        exact eq_zero_of_pow_eq_zero hj
      · have hci : i.val = c := by omega
        have hfi : i = idx c le_rfl := Fin.ext hci
        rw [hfi, hxc]
    · right
      have hx0 : x (idx 0 (by omega)) ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega), zero_mul] at heq0
        exact hxc heq0.symm
      set t := x (idx 0 (by omega))
      let u : ℕ → k := fun j =>
        if hj : j ≤ c then x (idx j hj) * (t ^ binomialExp c D j)⁻¹ else 1
      have hx_eq : ∀ (j : ℕ) (hj : j ≤ c), x (idx j hj) = u j * t ^ binomialExp c D j := by
        intro j hj
        simp only [u, dif_pos hj, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]
      have hu0 : u 0 = 1 := by
        have h0c : 0 ≤ c := Nat.zero_le c
        simp only [u, dif_pos h0c, binomialExp_zero, pow_one]
        exact mul_inv_cancel₀ hx0
      have huc_ne : u c ≠ 0 := by
        simp only [u, dif_pos (le_refl c)]
        exact mul_ne_zero hxc (inv_ne_zero (pow_ne_zero _ hx0))
      have huc1 : u (c - 1) = u c := by
        have h := heq0
        rw [hx_eq (c - 1) (by omega), hx_eq c le_rfl] at h
        have hrw : t ^ (D - 1) * (u (c - 1) * t ^ binomialExp c D (c - 1)) =
            u (c - 1) * t ^ ((D - 1) + binomialExp c D (c - 1)) := by
          rw [pow_add]; ring
        rw [hrw, binomialExp_eq_first hc2 hD] at h
        exact mul_right_cancel₀ (pow_ne_zero _ hx0) h
      have hu_step : ∀ j < c, 1 ≤ j → u j ^ D = u (j - 1) * u c ^ (D - 1) := by
        intro j hj hj1
        have h := heqj j hj hj1
        rw [hx_eq j hj.le, hx_eq (j - 1) (by omega), hx_eq c le_rfl] at h
        have hL : (u j * t ^ binomialExp c D j) ^ D =
            u j ^ D * t ^ (D * binomialExp c D j) := by
          rw [mul_pow, ← pow_mul, mul_comm (binomialExp c D j) D]
        have hR : u (j - 1) * t ^ binomialExp c D (j - 1) *
              (u c * t ^ binomialExp c D c) ^ (D - 1) =
            (u (j - 1) * u c ^ (D - 1)) *
              t ^ (binomialExp c D (j - 1) + (D - 1) * binomialExp c D c) := by
          rw [mul_pow, ← pow_mul, mul_comm (binomialExp c D c) (D - 1), pow_add]; ring
        rw [hL, hR, binomialExp_eq_step hc2 hD hj1 hj] at h
        exact mul_right_cancel₀ (pow_ne_zero _ hx0) h
      have hu_all : ∀ s ≤ c - 2, u (c - 1 - s) = u c := by
        intro s hs
        induction s with
        | zero => simpa using huc1
        | succ s ih =>
          have ih' := ih (by omega)
          have hst := hu_step (c - 1 - s) (by omega) (by omega)
          rw [ih', show c - 1 - s - 1 = c - 1 - (s + 1) by omega] at hst
          have hpowD : u c ^ D = u c * u c ^ (D - 1) := by
            rw [← pow_succ', show D - 1 + 1 = D by omega]
          rw [hpowD] at hst
          exact (mul_right_cancel₀ (pow_ne_zero _ huc_ne) hst).symm
      have hu1 : u 1 = u c := by
        have h1 := hu_all (c - 2) le_rfl
        rwa [show c - 1 - (c - 2) = 1 by omega] at h1
      have huc_one : u c = 1 := by
        have hst := hu_step 1 (by omega) le_rfl
        simp only [Nat.sub_self] at hst
        rw [hu1, hu0, one_mul] at hst
        have hpowD : u c ^ D = u c * u c ^ (D - 1) := by
          rw [← pow_succ', show D - 1 + 1 = D by omega]
        rw [hpowD] at hst
        have hst' : u c * u c ^ (D - 1) = 1 * u c ^ (D - 1) := by rwa [one_mul]
        exact mul_right_cancel₀ (pow_ne_zero _ huc_ne) hst'
      intro i0 i hi0 hi1 hic
      have hfi0 : i0 = idx 0 (by omega) := Fin.ext hi0
      have hfi : i = idx i.val hic := Fin.ext rfl
      rw [hfi0, hfi, hx_eq i.val hic]
      have hui : u i.val = 1 := by
        by_cases hlt : i.val < c
        · have hi' := hu_all (c - 1 - i.val) (by omega)
          rw [show c - 1 - (c - 1 - i.val) = i.val by omega] at hi'
          exact hi'.trans huc_one
        · rw [show i.val = c by omega, huc_one]
      rw [hui, one_mul]
  · rintro (hflat | hmon) f hf
    · rcases hf with ⟨i0, ic1, ic, _, hic1, hic, rfl⟩ | ⟨ij, ij1, ic, hij1, hijlt, _, hic, rfl⟩
      · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
        rw [hflat ic1 (by omega) (by omega), hflat ic (by omega) (by omega), mul_zero, sub_self]
      · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
        rw [hflat ij hij1 (by omega), hflat ic (by omega) (by omega),
          zero_pow (by omega), zero_pow (by omega), mul_zero, sub_self]
    · rcases hf with ⟨i0, ic1, ic, hi0, hic1, hic, rfl⟩ |
          ⟨ij, ij1, ic, hij1, hijlt, hij1v, hic, rfl⟩
      · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
        rw [hmon i0 ic1 hi0 (by omega) (by omega), hmon i0 ic hi0 (by omega) (by omega),
          hic1, hic, ← pow_add, binomialExp_eq_first hc2 hD, sub_self]
      · simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
        let i0 : Fin n := idx 0 (by omega)
        have h1 : x ij = x i0 ^ binomialExp c D ij.val := hmon i0 ij rfl hij1 (by omega)
        have h2 : x ic = x i0 ^ binomialExp c D c := by
          have h2' := hmon i0 ic rfl (by omega) (by omega)
          rwa [hic] at h2'
        have h3 : x ij1 = x i0 ^ binomialExp c D (ij.val - 1) := by
          by_cases h0 : ij1.val = 0
          · have hf0 : ij1 = i0 := Fin.ext h0
            have hsub0 : ij.val - 1 = 0 := by omega
            rw [hf0, hsub0, binomialExp_zero, pow_one]
          · have hsub : ij1.val = ij.val - 1 := by omega
            rw [hmon i0 ij1 rfl (by omega) (by omega), hsub]
        rw [h1, h2, h3, ← pow_mul, ← pow_mul, ← pow_add,
          mul_comm (binomialExp c D ij.val) D, mul_comm (binomialExp c D c) (D - 1),
          binomialExp_eq_step hc2 hD hij1 hijlt, sub_self]

private lemma binomialVariety_definedInDegree (k : Type*) [Field k] {n d D : ℕ}
    (hD : 2 ≤ D) : DefinedInDegree D (binomialVariety k n d D) := by
  refine ⟨binomialGenerators k n d D, ?_, rfl⟩
  rintro f (⟨i0, ic1, ic, _, _, _, rfl⟩ | ⟨ij, ij1, ic, _, _, _, _, rfl⟩)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X]; omega
    · rw [MvPolynomial.totalDegree_X]; omega
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]; omega

/-- Over every infinite field `k`, every polynomial vanishing on `monomialComponent k n d D` and
not vanishing identically on `flatComponent k n d` has total degree at least
`(D - 1) ^ 2 * D ^ (n - d - 2) + 1`. -/
private lemma binomial_poly_separation_lower_bound (k : Type*) [Field k] [Infinite k]
    {n d D : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n) (hD : 2 ≤ D)
    (f : MvPolynomial (Fin n) k)
    (hvan : ∀ x ∈ monomialComponent k n d D, MvPolynomial.eval x f = 0)
    (hnon : ∃ x ∈ flatComponent k n d, MvPolynomial.eval x f ≠ 0) :
    (D - 1) ^ 2 * D ^ (n - d - 2) + 1 ≤ f.totalDegree := by
  set c := n - d
  have hc2 : 2 ≤ c := by omega
  rcases hnon with ⟨x₀, hx₀_flat, hx₀_ne⟩
  let gMap : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i =>
      if i.val = 0 then Polynomial.X
      else if i.val ≤ c then 0
      else Polynomial.C (x₀ i)
  let hMap : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i =>
      if i.val = 0 then Polynomial.X
      else if i.val ≤ c then Polynomial.X ^ binomialExp c D i.val
      else Polynomial.C (x₀ i)
  have hg_eval : (gMap f).eval (x₀ ⟨0, by omega⟩) = MvPolynomial.eval x₀ f := by
    have : ∀ p : MvPolynomial (Fin n) k,
        (gMap p).eval (x₀ ⟨0, by omega⟩) = MvPolynomial.eval x₀ p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [gMap]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.eval_mul, hp, gMap, MvPolynomial.aeval_X,
          MvPolynomial.eval_X]
        congr 1
        by_cases h0 : i.val = 0
        · rw [if_pos h0, Polynomial.eval_X]; congr 1; exact (Fin.ext h0).symm
        · rw [if_neg h0]
          by_cases hle : i.val ≤ c
          · rw [if_pos hle, Polynomial.eval_zero, hx₀_flat i (by omega) hle]
          · rw [if_neg hle, Polynomial.eval_C]
    exact this f
  have hg_ne : gMap f ≠ 0 := fun h0 => hx₀_ne (by rw [← hg_eval, h0, Polynomial.eval_zero])
  have hh_zero : hMap f = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    let xt : Fin n → k := fun i =>
      if i.val = 0 then t
      else if i.val ≤ c then t ^ binomialExp c D i.val
      else x₀ i
    have hxt : xt ∈ monomialComponent k n d D := by
      intro i0 i hi0 hi1 hic
      have hne0 : i.val ≠ 0 := by omega
      have hlec : i.val ≤ c := hic
      simp only [xt, hi0, hne0, hlec, ↓reduceIte, c]
    have hev : ∀ p : MvPolynomial (Fin n) k, (hMap p).eval t = MvPolynomial.eval xt p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [hMap]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.eval_mul, hp, hMap, MvPolynomial.aeval_X,
          MvPolynomial.eval_X, xt]
        congr 1
        split_ifs <;> simp
    rw [hev]; exact hvan xt hxt
  -- Compare low-degree coefficients `r < binomialExp c D 1` of `gMap f` and `hMap f`.
  have hlow : ∀ r < binomialExp c D 1, (gMap f).coeff r = (hMap f).coeff r := by
    intro r hr
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 1
    by_cases hmid : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ c → α i = 0
    · congr 1
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases hle : i.val ≤ c
        · simp [hmid i (by omega) hle]
        · simp [h0, hle]
    · have hex : ∃ i₁ : Fin n, 1 ≤ i₁.val ∧ i₁.val ≤ c ∧ 1 ≤ α i₁ := by
        by_contra hall
        exact hmid fun i h1 h2 =>
          Nat.eq_zero_of_not_pos fun hp => hall ⟨i, h1, h2, hp⟩
      rcases hex with ⟨i₁, hi₁_1, hi₁_c, hα₁⟩
      have hg0 : (α.prod fun i e =>
          (if i.val = 0 then (Polynomial.X : Polynomial k)
           else if i.val ≤ c then 0
           else Polynomial.C (x₀ i)) ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (i := i₁) (Finsupp.mem_support_iff.mpr (by omega)) ?_
        rw [if_neg (by omega), if_pos hi₁_c, zero_pow (by omega)]
      rw [hg0, Polynomial.coeff_zero]
      -- In hMap, the product equals C prod_tail * X ^ E with E ≥ binomialExp c D i₁ > r.
      let E : ℕ := ∑ i : Fin n,
        if i.val = 0 then α i
        else if i.val ≤ c then α i * binomialExp c D i.val
        else 0
      let aTail : k := ∏ i : Fin n,
        if i.val = 0 then 1 else if i.val ≤ c then 1 else x₀ i ^ α i
      have hprod_eq : (α.prod fun i e =>
          (if i.val = 0 then (Polynomial.X : Polynomial k)
           else if i.val ≤ c then Polynomial.X ^ binomialExp c D i.val
           else Polynomial.C (x₀ i)) ^ e) = Polynomial.C aTail * Polynomial.X ^ E := by
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hfac : ∀ i : Fin n,
            (if i.val = 0 then (Polynomial.X : Polynomial k)
             else if i.val ≤ c then Polynomial.X ^ binomialExp c D i.val
             else Polynomial.C (x₀ i)) ^ α i =
            Polynomial.C (if i.val = 0 then 1 else if i.val ≤ c then 1 else x₀ i ^ α i) *
              Polynomial.X ^ (if i.val = 0 then α i
                else if i.val ≤ c then α i * binomialExp c D i.val else 0) := by
          intro i
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases hle : i.val ≤ c
            · simp [h0, hle, ← pow_mul, mul_comm]
            · simp [h0, hle, map_pow]
        simp_rw [hfac]
        rw [Finset.prod_mul_distrib]
        dsimp only [aTail, E]
        rw [map_prod, Finset.prod_pow_eq_pow_sum]
      have hE_ge : binomialExp c D 1 ≤ E := by
        let term : Fin n → ℕ := fun i =>
          if i.val = 0 then α i
          else if i.val ≤ c then α i * binomialExp c D i.val else 0
        have hterm : binomialExp c D i₁ ≤ term i₁ := by
          dsimp only [term]
          rw [if_neg (by omega), if_pos hi₁_c]
          exact Nat.le_mul_of_pos_left _ (by omega)
        have hsum : term i₁ ≤ E :=
          Finset.single_le_sum (f := term) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₁)
        exact (binomialExp_ge_one_idx hc2 hD hi₁_1 hi₁_c).trans (hterm.trans hsum)
      rw [hprod_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hdeg_g : (gMap f).natDegree ≤ f.totalDegree := by
    have hgf : gMap f =
        ∑ α ∈ f.support, gMap (MvPolynomial.monomial α (MvPolynomial.coeff α f)) := by
      conv_lhs => rw [f.as_sum]
      exact map_sum gMap _ _
    rw [hgf]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα => ?_)
    change (gMap (MvPolynomial.monomial α (MvPolynomial.coeff α f))).natDegree ≤ f.totalDegree
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hα)
    refine (Polynomial.natDegree_pow_le).trans ?_
    split_ifs
    · simp
    · simp
    · simp
  have hge : binomialExp c D 1 ≤ (gMap f).natDegree := by
    by_contra hlt
    apply hg_ne; ext r
    rw [Polynomial.coeff_zero]
    by_cases hr : r < binomialExp c D 1
    · rw [hlow r hr, hh_zero, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← binomialExp_one hc2 hD]
  exact hge.trans hdeg_g

/-- Over every algebraically closed field `k`, a polynomial-graph cylinder
`{x ∈ k^n : ∀ i, 1 ≤ i.val ≤ n - d → x i = φ i (x 0)}` (`1 ≤ d`, `d ≤ n`) is irreducible of
exact Zariski dimension `d`. -/
private lemma graph_cylinder_irred_dim {k : Type*} [Field k] [IsAlgClosed k] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (φ : ℕ → Polynomial k) :
    let Z : Set (Fin n → k) :=
      {x | ∀ i0 i : Fin n, i0.val = 0 → 1 ≤ i.val → i.val ≤ n - d → x i = (φ i.val).eval (x i0)}
    IsIrredAlgebraic Z ∧ HasAlgDim Z d := by
  intro Z
  set c := n - d
  let i0 : Fin n := ⟨0, by omega⟩
  let genSet : Set (MvPolynomial (Fin n) k) :=
    {f | ∃ i : Fin n, 1 ≤ i.val ∧ i.val ≤ c ∧
      f = MvPolynomial.X i - Polynomial.aeval (MvPolynomial.X i0) (φ i.val)}
  have hZ_eq : Z = zeroLocus genSet := by
    ext x
    simp only [Z, genSet, zeroLocus]
    have haev : ∀ p : Polynomial k,
        MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i0) p) = p.eval (x i0) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial r a => simp [map_mul, map_pow]
    constructor
    · rintro hx _ ⟨i, hi1, hic, rfl⟩
      rw [map_sub, MvPolynomial.eval_X, haev, hx i0 i rfl hi1 hic, sub_self]
    · intro hx i0' i hi0' hi1 hic
      have hfi : i0' = i0 := Fin.ext hi0'
      rw [hfi]
      have h0 := hx _ ⟨i, hi1, hic, rfl⟩
      rw [map_sub, MvPolynomial.eval_X, haev] at h0
      exact sub_eq_zero.mp h0
  -- Build isomorphism `MvPolynomial (Fin n) k ⧸ Ideal.span genSet ≃ₐ[k] MvPolynomial (Fin d) k`.
  let emb : Fin d → Fin n := fun s =>
    if s.val = 0 then i0 else ⟨c + s.val, by omega⟩
  let toSmall : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin d) k :=
    MvPolynomial.aeval fun i =>
      if i.val = 0 then MvPolynomial.X ⟨0, hd⟩
      else if i.val ≤ c then Polynomial.aeval (MvPolynomial.X ⟨0, hd⟩) (φ i.val)
      else MvPolynomial.X ⟨i.val - c, by omega⟩
  let fromSmall : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun s => MvPolynomial.X (emb s)
  have hcomp_id : toSmall.comp fromSmall = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromSmall, toSmall, MvPolynomial.aeval_X, emb]
    by_cases hs0 : s.val = 0
    · rw [if_pos hs0]; simp only [i0, if_true]; congr 1; exact (Fin.ext hs0).symm
    · rw [if_neg hs0]
      have hne0 : c + s.val ≠ 0 := by omega
      have hnle : ¬ (c + s.val ≤ c) := by omega
      simp only [hne0, hnle, if_false]
      congr 1; ext; change c + s.val - c = s.val; omega
  have hfrom_poly : ∀ p : Polynomial k,
      fromSmall (Polynomial.aeval (MvPolynomial.X ⟨0, hd⟩) p) =
        Polynomial.aeval (MvPolynomial.X i0) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial r a =>
      have hX0 : fromSmall (MvPolynomial.X ⟨0, hd⟩) = MvPolynomial.X i0 := by
        simp [fromSmall, emb]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
        AlgHom.commutes, hX0, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hgen_ker : ∀ f ∈ genSet, toSmall f = 0 := by
    rintro _ ⟨i, hi1, hic, rfl⟩
    rw [map_sub, MvPolynomial.aeval_X, if_neg (by omega), if_pos hic]
    have : toSmall (Polynomial.aeval (MvPolynomial.X i0) (φ i.val)) =
        Polynomial.aeval (MvPolynomial.X ⟨0, hd⟩) (φ i.val) := by
      induction (φ i.val) using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial r a =>
        have hX0 : toSmall (MvPolynomial.X i0) = MvPolynomial.X ⟨0, hd⟩ := by simp [toSmall, i0]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
          AlgHom.commutes, hX0, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [this, sub_self]
  have hmod : ∀ g : MvPolynomial (Fin n) k, g - fromSmall (toSmall g) ∈ Ideal.span genSet := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [show g₁ + g₂ - fromSmall (toSmall (g₁ + g₂)) =
        (g₁ - fromSmall (toSmall g₁)) + (g₂ - fromSmall (toSmall g₂)) by
          simp only [map_add]; ring]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X g₁ i h₁ =>
      have hXi : MvPolynomial.X i - fromSmall (toSmall (MvPolynomial.X i)) ∈ Ideal.span genSet := by
        simp only [toSmall, MvPolynomial.aeval_X]
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]
          have hfi : i = i0 := Fin.ext hi0
          simp [fromSmall, emb, hfi]
        · rw [if_neg hi0]
          by_cases hic : i.val ≤ c
          · rw [if_pos hic, hfrom_poly]
            exact Ideal.subset_span ⟨i, by omega, hic, rfl⟩
          · rw [if_neg hic]
            simp only [fromSmall, MvPolynomial.aeval_X, emb, show i.val - c ≠ 0 by omega, if_false]
            have hcv : c + (i.val - c) = i.val := by omega
            have hfi : (⟨c + (i.val - c), by omega⟩ : Fin n) = i := Fin.ext hcv
            rw [hfi, sub_self]; exact Ideal.zero_mem _
      rw [show g₁ * MvPolynomial.X i - fromSmall (toSmall (g₁ * MvPolynomial.X i)) =
        (g₁ - fromSmall (toSmall g₁)) * MvPolynomial.X i +
        fromSmall (toSmall g₁) * (MvPolynomial.X i - fromSmall (toSmall (MvPolynomial.X i))) by
          simp only [map_mul]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h₁) (Ideal.mul_mem_left _ _ hXi)
  let qLift : (MvPolynomial (Fin n) k ⧸ Ideal.span genSet) →ₐ[k] MvPolynomial (Fin d) k :=
    Ideal.Quotient.liftₐ (Ideal.span genSet) toSmall fun a ha =>
      Ideal.span_le.mpr (fun f hf => show f ∈ RingHom.ker toSmall.toRingHom from hgen_ker f hf) ha
  let qInv : MvPolynomial (Fin d) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span genSet) :=
    (Ideal.Quotient.mkₐ k (Ideal.span genSet)).comp fromSmall
  have hleft : ∀ x, qInv (qLift x) = x := by
    intro x; rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
    symm; exact Ideal.Quotient.eq.mpr (hmod g)
  have hright : ∀ y, qLift (qInv y) = y := fun y => AlgHom.congr_fun hcomp_id y
  let equiv : (MvPolynomial (Fin n) k ⧸ Ideal.span genSet) ≃ₐ[k] MvPolynomial (Fin d) k :=
    AlgEquiv.ofAlgHom qLift qInv (AlgHom.ext hright) (AlgHom.ext hleft)
  have : IsDomain (MvPolynomial (Fin n) k ⧸ Ideal.span genSet) :=
    Function.Injective.isDomain equiv.toRingHom equiv.injective
  have : (Ideal.span genSet).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hvi : MvPolynomial.vanishingIdeal k Z = Ideal.span genSet := by
    rw [hZ_eq, zeroLocus_eq_span]; exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  let qEq : (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k Z) ≃ₐ[k]
      (MvPolynomial (Fin n) k ⧸ Ideal.span genSet) :=
    Ideal.quotientEquivAlgOfEq k hvi
  exact hasAlgDim_of_algEquiv_mvPolynomial ⟨genSet, hZ_eq⟩ d (qEq.trans equiv)

private lemma flat_and_monomial_components_props {k : Type*} [Field k] [IsAlgClosed k]
    {n d D : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n) (hD : 2 ≤ D) :
    DefinedInDegree D (binomialVariety k n d D) ∧
    HasAlgDim (binomialVariety k n d D) d ∧
    IsIrredComponent (flatComponent k n d) (binomialVariety k n d D) ∧
    HasAlgDim (flatComponent k n d) d ∧
    IsIrredComponent (monomialComponent k n d D) (binomialVariety k n d D) ∧
    HasAlgDim (monomialComponent k n d D) d ∧
    flatComponent k n d ≠ monomialComponent k n d D := by
  have hflat_eq : flatComponent k n d =
      {x | ∀ i0 i : Fin n, i0.val = 0 → 1 ≤ i.val → i.val ≤ n - d →
        x i = ((0 : Polynomial k)).eval (x i0)} := by
    ext x
    simp only [flatComponent, Polynomial.eval_zero]
    exact ⟨fun h _ i _ h1 h2 => h i h1 h2, fun h i h1 h2 => h ⟨0, by omega⟩ i rfl h1 h2⟩
  have hmon_eq : monomialComponent k n d D =
      {x | ∀ i0 i : Fin n, i0.val = 0 → 1 ≤ i.val → i.val ≤ n - d →
        x i = (Polynomial.X ^ binomialExp (n - d) D i.val : Polynomial k).eval (x i0)} := by
    ext x; simp [monomialComponent]
  rcases graph_cylinder_irred_dim (k := k) (n := n) (d := d) hd (by omega) (fun _ => 0) with
    ⟨hFi, hFd⟩
  rw [← hflat_eq] at hFi hFd
  rcases graph_cylinder_irred_dim (k := k) (n := n) (d := d) hd (by omega)
      (fun j => Polynomial.X ^ binomialExp (n - d) D j) with ⟨hMi, hMd⟩
  rw [← hmon_eq] at hMi hMd
  have h1le : 1 ≤ n - d := by omega
  have hnFM : ¬ flatComponent k n d ⊆ monomialComponent k n d D := by
    intro h
    let x1 : Fin n → k := fun i => if i.val = 0 then 1 else 0
    have hxF : x1 ∈ flatComponent k n d := fun i h1 _ => if_neg (by omega)
    have hxM := h hxF ⟨0, by omega⟩ ⟨1, by omega⟩ rfl le_rfl h1le
    simp [x1] at hxM
  have hnMF : ¬ monomialComponent k n d D ⊆ flatComponent k n d := by
    intro h
    let y1 : Fin n → k := fun _ => 1
    have hyM : y1 ∈ monomialComponent k n d D := fun _ _ _ _ _ => by simp [y1]
    have hyF := h hyM ⟨1, by omega⟩ le_rfl h1le
    exact one_ne_zero hyF
  have hunion := binomialVariety_eq_union k hd hn hD
  have hcomps := isIrredComponent_of_two hFi hMi hnFM hnMF
  have hVd : HasAlgDim (binomialVariety k n d D) d := by
    rw [hunion]; simpa using hasAlgDim_union_max hFi hMi hFd hMd
  exact ⟨binomialVariety_definedInDegree k hD, hVd, hunion ▸ hcomps.1, hFd,
    hunion ▸ hcomps.2, hMd, fun h => hnFM h.le⟩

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
  refine ⟨binomialVariety_eq_union k hd hn hD,
    fun f hv hn' => binomial_poly_separation_lower_bound k hd hn hD f hv hn',
    fun [IsAlgClosed k] => ?_⟩
  rcases flat_and_monomial_components_props (k := k) hd hn hD with
    ⟨hVdeg, hVd, hFc, hFd, hMc, hMd, hFMne⟩
  refine ⟨hVdeg, hVd, hFc, hFd, hMc, hMd, hFMne, ?_, ?_⟩
  · -- Upper bound attained by single binomial X_1 - X_0^{e_1}.
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    set e1 := (D - 1) ^ 2 * D ^ (n - d - 2) + 1
    let g : MvPolynomial (Fin n) k := MvPolynomial.X i1 - MvPolynomial.X i0 ^ e1
    have hg_deg : g.totalDegree = e1 :=
      (graph_hypersurface_irred_dim (k := k) i0 i1 h01 e1).2.2.2 (by omega)
    have he1_eq : binomialExp (n - d) D 1 = e1 := binomialExp_one (by omega) hD
    have hint : binomialVariety k n d D ∩ zeroLocus {g} = monomialComponent k n d D := by
      rw [binomialVariety_eq_union k hd hn hD]
      apply Set.Subset.antisymm
      · rintro x ⟨hxF | hxM, hxg⟩
        · have h0 := hxg g rfl
          simp only [g, map_sub, map_pow, MvPolynomial.eval_X] at h0
          have h1le : 1 ≤ n - d := by omega
          have hx1 : x i1 = 0 := hxF i1 le_rfl h1le
          rw [hx1, zero_sub, neg_eq_zero] at h0
          have hx0 : x i0 = 0 := eq_zero_of_pow_eq_zero h0
          intro i0' i hi0' hi1 hic
          have hf0 : i0' = i0 := Fin.ext hi0'
          rw [hf0, hx0, hxF i hi1 hic, zero_pow]
          have := binomialExp_pos (n - d) D i.val; omega
        · exact hxM
      · intro x hxM
        have h1le : 1 ≤ n - d := by omega
        refine ⟨Or.inr hxM, fun f hf => ?_⟩
        rw [Set.mem_singleton_iff.mp hf]
        simp only [g, map_sub, map_pow, MvPolynomial.eval_X]
        rw [hxM i0 i1 rfl le_rfl h1le, show i1.val = 1 from rfl, he1_eq, sub_self]
    refine ⟨g, hg_deg, hint, ?_⟩
    rw [SinglesOut, hint]
    exact ⟨⟨hMc.1, Set.Subset.rfl, fun Z' _ h1 h2 => Set.Subset.antisymm h2 h1⟩,
      fun Z hZ _ => (hZ.2.2 _ hMc.1 hZ.2.1 Set.Subset.rfl).symm⟩
  · -- Lower bound for every W defined in degree B singling out monomialComponent.
    rintro B W ⟨FW, hFW, rfl⟩ hso
    have hnot_F : ¬ flatComponent k n d ⊆ zeroLocus FW := by
      intro hsub
      have hFc' : IsIrredComponent (flatComponent k n d)
          (binomialVariety k n d D ∩ zeroLocus FW) :=
        isIrredComponent_of_subset hFc (Set.subset_inter hFc.2.1 hsub) Set.inter_subset_left
      exact hFMne (hso.2 _ hFc' hFd)
    rcases Set.not_subset.mp hnot_F with ⟨y, hyF, hyn⟩
    have hex : ∃ f ∈ FW, MvPolynomial.eval y f ≠ 0 := by
      by_contra hall; exact hyn fun f hf => not_not.mp fun hne => hall ⟨f, hf, hne⟩
    rcases hex with ⟨f, hfFW, hfy⟩
    have hvan : ∀ x ∈ monomialComponent k n d D, MvPolynomial.eval x f = 0 :=
      fun x hx => (hso.1.2.1 hx).2 f hfFW
    exact (binomial_poly_separation_lower_bound k hd hn hD f hvan ⟨y, hyF, hfy⟩).trans (hFW f hfFW)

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Complete two-sided codimension sandwich and `< 2 * D ^ (c - 1)` error gap.
    intro n d D hd hn hD
    set c := n - d
    have hc2 : 2 ≤ c := by omega
    obtain ⟨m, hcm⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
    obtain ⟨t, hDt⟩ : ∃ t, D = t + 2 := ⟨D - 2, by omega⟩
    have hpm : 1 ≤ (t + 2) ^ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero m (by omega))
    have hdiff : D ^ c = (D - 1) ^ 2 * D ^ (c - 2) + (2 * t + 3) * (t + 2) ^ m := by
      rw [hcm, hDt, show m + 2 - 2 = m by omega, show t + 2 - 1 = t + 1 by omega,
        pow_add]
      ring
    have htwo : 2 * D ^ (c - 1) = (2 * t + 4) * (t + 2) ^ m := by
      rw [hcm, hDt, show m + 2 - 1 = m + 1 by omega, pow_succ']
      ring
    have hge3 : 3 ≤ (2 * t + 3) * (t + 2) ^ m := by nlinarith
    have hlt_2 : (2 * t + 3) * (t + 2) ^ m < (2 * t + 4) * (t + 2) ^ m := by nlinarith
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro V V₀ hV hVd hV₀ hV₀d
      rcases (sharp_singling_out_upper_bound k n D d (by omega) V V₀ hV hVd hV₀ hV₀d).1 with
        ⟨g, hgd, hso⟩
      exact ⟨g, hgd, ⟨{g}, fun h hh => (Set.mem_singleton_iff.mp hh) ▸ hgd, rfl⟩, hso⟩
    · rcases (binomial_family_exact_threshold k n d D hd hn hD).2.2 with
        ⟨hVdeg, hVd, _, _, hMc, hMd, _, _, hlow⟩
      exact ⟨binomialVariety k n d D, monomialComponent k n d D, hVdeg, hVd, hMc, hMd, hlow⟩
  · -- (2) Unconditional affirmative `D ^ 2 - 1` in ambient dimensions `1 ≤ n ≤ 3`.
    intro n D d V V₀ hn1 hn3 hD hV hVd hV₀ hV₀d
    by_cases hD1 : D = 1
    · subst hD1
      rcases (exact_boundary_and_hypersurface_classification k).1 n d V V₀ hV hVd hV₀ with
        ⟨_, _, hso⟩
      refine ⟨0, by simp, ⟨{0}, by simp, rfl⟩, ?_⟩
      rwa [zeroLocus_singleton_zero]
    · have hD2 : 2 ≤ D := by omega
      by_cases hd0 : d = 0
      · subst hd0
        rcases ((exact_boundary_and_hypersurface_classification k).2.2.1 n D hn1 hD2).1
          V V₀ hV hVd hV₀ hV₀d with ⟨_, _, _, g, hgd, hso⟩
        have h1le : 1 ≤ D ^ 2 - 1 := by
          have : 4 ≤ D ^ 2 := by nlinarith
          omega
        exact ⟨g, hgd.trans h1le,
          ⟨{g}, fun h hh => (Set.mem_singleton_iff.mp hh) ▸ hgd.trans h1le, rfl⟩, hso⟩
      · rcases (sharp_singling_out_upper_bound k n D d hD V V₀ hV hVd hV₀ hV₀d).2.2 (by omega)
          with ⟨g, hgd, hso⟩
        exact ⟨g, hgd, ⟨{g}, fun h hh => (Set.mem_singleton_iff.mp hh) ▸ hgd, rfl⟩, hso⟩
  · -- (3) Refutation of `C * (D ^ B + 1)` at fixed `n = B + 3, d = 1`.
    intro B ⟨C, hC⟩
    let D : ℕ := 2 * C + 4
    have hD2 : 2 ≤ D := by omega
    rcases (binomial_family_exact_threshold k (B + 3) 1 D le_rfl (by omega) hD2).2.2 with
      ⟨hVdeg, hVd, _, _, hMc, hMd, _, _, hlow⟩
    rcases hC D (binomialVariety k (B + 3) 1 D) (monomialComponent k (B + 3) 1 D)
      (by omega) hVdeg hVd hMc hMd with ⟨W, hWdeg, hWso⟩
    have hge := hlow (C * (D ^ B + 1)) W hWdeg hWso
    rw [show B + 3 - 1 - 2 = B by omega] at hge
    have hDB_pos : 1 ≤ D ^ B := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero B (by omega))
    have hD1 : D - 1 = 2 * C + 3 := by omega
    have hsq : 2 * C + 1 ≤ (D - 1) ^ 2 := by rw [hD1]; nlinarith
    have hgt : C * (D ^ B + 1) < (D - 1) ^ 2 * D ^ B + 1 := by
      have hmul : (2 * C + 1) * D ^ B ≤ (D - 1) ^ 2 * D ^ B := Nat.mul_le_mul_right _ hsq
      nlinarith
    omega
  · -- (4) Fixed-degree `D = 2` quadrics: `2 ^ (n - 3) + 1` beats `f 2 * (n ^ A + 1)`.
    intro f A hall
    -- Elementary doubling bound: `n ≤ 2 ^ k` for `n = 2 ^ k`, and `2 ^ (m - 3) > M * (m ^ A + 1)`
    -- at `m = 2 ^ s` for sufficiently large `s`.
    let M : ℕ := f 2 + 1
    have h2pow : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
      intro t; induction t with
      | zero => simp
      | succ t iht => rw [pow_succ']; omega
    let s : ℕ := 2 * (A + 1) * (M + 4)
    let n : ℕ := 2 ^ s
    have hs_ge : 8 ≤ s := by dsimp only [s]; nlinarith
    have hn_ge : 3 ≤ n := by
      have := h2pow s; dsimp only [n]; omega
    rcases (binomial_family_exact_threshold k n 1 2 le_rfl (by omega) le_rfl).2.2 with
      ⟨hVdeg, hVd, _, _, hMc, hMd, _, _, hlow⟩
    rcases hall n (binomialVariety k n 1 2) (monomialComponent k n 1 2)
      (by omega) hVdeg hVd hMc hMd with ⟨W, hWdeg, hWso⟩
    have hge := hlow (f 2 * (n ^ A + 1)) W hWdeg hWso
    simp only [show 2 - 1 = 1 from rfl, one_pow, one_mul] at hge
    -- Show `f 2 * (n ^ A + 1) < 2 ^ (n - 3) + 1`.
    have hM_le : M ≤ 2 ^ M := (by omega : M ≤ M + 1).trans (h2pow M)
    have hnA : n ^ A = 2 ^ (s * A) := by dsimp only [n]; rw [← pow_mul]
    have hrhs_le : f 2 * (n ^ A + 1) ≤ 2 ^ (M + s * A + 1) := by
      have h1 : n ^ A + 1 ≤ 2 * 2 ^ (s * A) := by
        rw [hnA]
        have : 1 ≤ 2 ^ (s * A) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
        omega
      calc f 2 * (n ^ A + 1)
          ≤ M * (2 * 2 ^ (s * A)) := Nat.mul_le_mul (by dsimp only [M]; omega) h1
        _ ≤ 2 ^ M * (2 * 2 ^ (s * A)) := Nat.mul_le_mul_right _ hM_le
        _ = 2 ^ (M + s * A + 1) := by rw [pow_add, pow_add, pow_one]; ring
    -- Bound `M + s * A + 1 < n - 3` via `2 ^ (2 * u * v) = 2 ^ (u * v) * 2 ^ (u * v)`.
    let u : ℕ := A + 1
    let v : ℕ := M + 4
    have hs_eq : s = 2 * u * v := rfl
    have hn_lb : (u * v + 1) * (u * v + 1) ≤ n := by
      have heq : n = 2 ^ (u * v) * 2 ^ (u * v) := by
        dsimp only [n]; rw [← pow_add, hs_eq]; congr 1; ring
      rw [heq]
      exact Nat.mul_le_mul (h2pow (u * v)) (h2pow (u * v))
    have hexp_le : M + s * A + 1 < n - 3 := by
      have hquad : M + s * A + 1 + 4 ≤ (u * v + 1) * (u * v + 1) := by
        rw [hs_eq]
        have hu1 : 1 ≤ u := by dsimp only [u]; omega
        have hv4 : 4 ≤ v := by dsimp only [v]; omega
        have h2 : 2 * u * v * A ≤ 2 * (u * v) * u := by
          have hAu : A < u := by dsimp only [u]; omega
          have h0 : 0 ≤ u * v := Nat.zero_le _
          nlinarith
        have h3 : 4 * u ≤ u * v := by nlinarith
        have h4 : 2 * (u * v) * u + u * v ≤ (u * v) * (u * v) := by nlinarith
        have h5 : v ≤ u * v := by nlinarith
        have hvM : M + 4 = v := rfl
        nlinarith
      omega
    have hpow_lt : 2 ^ (M + s * A + 1) < 2 ^ (n - 3) :=
      Nat.pow_lt_pow_right (by omega) hexp_le
    have : f 2 * (n ^ A + 1) < 2 ^ (n - 3) := lt_of_le_of_lt hrhs_le hpow_lt
    rw [show n - 1 - 2 = n - 3 by omega] at hge
    omega
  · -- (5) Refutation of `C * (n ^ A * D ^ B + 1)` for all `A, B : ℕ`, already at `n = B + 3`.
    intro A B ⟨C, hC⟩
    refine (?_ : ¬ ∃ C' : ℕ, ∀ (D : ℕ) (V V₀ : Set (Fin (B + 3) → k)),
      1 ≤ D → DefinedInDegree D V → HasAlgDim V 1 → IsIrredComponent V₀ V → HasAlgDim V₀ 1 →
        ∃ W : Set (Fin (B + 3) → k),
          DefinedInDegree (C' * (D ^ B + 1)) W ∧ SinglesOut V V₀ W 1)
      ⟨C * (B + 3) ^ A, fun D V V₀ hD hV hVd hV₀ hV₀d => ?_⟩
    · intro ⟨C', hC'⟩
      let D : ℕ := 2 * C' + 4
      rcases (binomial_family_exact_threshold k (B + 3) 1 D le_rfl (by omega) (by omega)).2.2 with
        ⟨hVdeg, hVd, _, _, hMc, hMd, _, _, hlow⟩
      rcases hC' D _ _ (by omega) hVdeg hVd hMc hMd with ⟨W, hWdeg, hWso⟩
      have hge := hlow (C' * (D ^ B + 1)) W hWdeg hWso
      rw [show B + 3 - 1 - 2 = B by omega] at hge
      have hDB_pos : 1 ≤ D ^ B := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero B (by omega))
      have hsq : 2 * C' + 1 ≤ (D - 1) ^ 2 := by
        rw [show D - 1 = 2 * C' + 3 by omega]; nlinarith
      have hmul : (2 * C' + 1) * D ^ B ≤ (D - 1) ^ 2 * D ^ B := Nat.mul_le_mul_right _ hsq
      nlinarith
    · rcases hC (B + 3) D 1 V V₀ (by omega) hD hV hVd hV₀ hV₀d with ⟨W, hWdeg, hWso⟩
      have hnA_pos : 1 ≤ (B + 3) ^ A := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero A (by omega))
      refine ⟨W, definedInDegree_mono hWdeg ?_, hWso⟩
      calc C * ((B + 3) ^ A * D ^ B + 1)
          ≤ C * ((B + 3) ^ A * D ^ B + (B + 3) ^ A) :=
            Nat.mul_le_mul_left C (by omega)
        _ = C * (B + 3) ^ A * (D ^ B + 1) := by ring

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
  rintro ⟨C, hC⟩
  let D : ℕ := 4 * C + 4
  have hD2 : 2 ≤ D := by omega
  rcases (binomial_family_exact_threshold k 4 1 D le_rfl (by omega) hD2).2.2 with
    ⟨hVdeg, hVd, _, _, hMc, hMd, _, _, hlow⟩
  rcases hC 4 D 1 (binomialVariety k 4 1 D) (monomialComponent k 4 1 D)
      (by omega) (by omega) hVdeg hVd hMc hMd with ⟨W, hWdeg, hWso⟩
  have hge := hlow (C * (4 * D ^ 2 + 1)) W hWdeg hWso
  have hsub : D - 1 = 4 * C + 3 := by omega
  simp only [show 4 - 1 - 2 = 1 from rfl, pow_one, hsub] at hge
  have hlt : C * (4 * D ^ 2 + 1) < (4 * C + 3) ^ 2 * D + 1 := by
    have hexp : (4 * C + 3) ^ 2 * (4 * C + 4) + 1 =
        C * (4 * (4 * C + 4) ^ 2 + 1) + (32 * C ^ 2 + 67 * C + 37) := by ring
    dsimp only [D]
    omega
  omega

end BinomialFamily

end Mathoverflow391224

end
