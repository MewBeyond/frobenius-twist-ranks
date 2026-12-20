import Twists.Reciprocity
import Twists.PrimeSets

open Finset Real

namespace Twist

/-- Normalized Euler data of a curve and its prime twists. All prime
arguments are natural numbers. The trace on a good prime is divided by
its square root. The first index of each power sum is the Euler prime. -/
structure Curve where
  level : ℕ → ℕ
  trace : ℕ → ℝ
  first : ℕ → ℕ → ℝ
  second : ℕ → ℕ → ℝ
  rank : ℕ → ℕ
  algebraic : ℕ → ℕ
  finiteSha : ℕ → Prop
  baseRoot : ℤ
  root : ℕ → ℤ

structure Local (w : Window) (E : Curve) : Prop where
  conductor : ∀ p ∈ w.sample, E.level p = w.N * p^2
  hasse : ∀ i : ℕ, Nat.Prime i → 5 ≤ i → ¬i ∣ w.N → |E.trace i| ≤ 2
  twist : ∀ p ∈ w.sample, ∀ i : ℕ, Nat.Prime i → 5 ≤ i → ¬i ∣ w.N → i ≠ p →
    E.first i p = (symbol (star p) i : ℝ) * E.trace i
  square : ∀ p ∈ w.sample, ∀ i : ℕ, Nat.Prime i → 5 ≤ i → ¬i ∣ w.N → i ≠ p →
    E.second i p = E.first i p ^ 2 - 2
  bad : ∀ p ∈ w.sample, ∀ i : ℕ, Nat.Prime i → 5 ≤ i → i ∣ w.N →
    |E.first i p| ≤ 2 ∧ |E.second i p| ≤ 2

noncomputable def edgeWeight (u : ℝ) (i : ℕ) := (1-log i/u) * (log i / √i)

noncomputable def coeff (E : Curve) (u : ℝ) (i : ℕ) := E.trace i * edgeWeight u i

noncomputable def sqWeight (u : ℝ) (i : ℕ) := log i * taper u i

noncomputable def U (E : Curve) (i : ℕ) := E.trace i ^ 2 - 1

noncomputable def squares (w : Window) (E : Curve) (u : ℝ) :=
  ∑ i ∈ good w.N (u/2), (1-U E i) * sqWeight u i

/-- P3(1) through the triangular explicit formula, before any splitting
between good and bad primes or any removal of coordinates. -/
def Explicit (P : Params) (w : Window) (E : Curve) : Prop :=
  ∀ p ∈ w.sample, ∀ u : ℝ, 1 ≤ u → u < w.T →
    E.rank p * u ≤ log (E.level p)
      - 2 * (∑ i ∈ primes u, E.first i p * edgeWeight u i)
      - 2 * (∑ i ∈ primes (u/2), E.second i p * sqWeight u i) + P.K

noncomputable def allGood (N : ℕ) (v : ℝ) :=
  (range (⌊v⌋₊ + 1)).filter fun i => Nat.Prime i ∧ ¬i ∣ N

noncomputable def symSum (w : Window) (E : Curve) (v : ℝ) :=
  ∑ i ∈ allGood w.N v, U E i * log i

/-- The good-prime estimate derived in the paper from P3(2). -/
def Symmetric (P : Params) (w : Window) (E : Curve) : Prop :=
  ∀ v : ℝ, 2 ≤ v → |symSum w E v| ≤
    P.K * √v * log (2 * w.N * v)^2

structure RootLaw (w : Window) (E : Curve) : Prop where
  formula : ∀ p ∈ w.sample,
    E.root p = E.baseRoot * ((-1 : ℤ)^((p-1)/2) * symbol w.N p)
  equation : ∀ p ∈ w.sample, (-1 : ℤ)^E.rank p = E.root p

def Force (w : Window) (E : Curve) (e : ℤ) : Prop :=
  ∀ p ∈ w.sample, E.baseRoot * symbol (-(w.N : ℤ)) p = e

def WeakBSD (w : Window) (E : Curve) : Prop :=
  ∀ p ∈ w.sample, E.algebraic p = E.rank p

def GZK (w : Window) (E : Curve) : Prop :=
  ∀ p ∈ w.sample, E.rank p = 1 → E.algebraic p = 1 ∧ E.finiteSha p

end Twist
