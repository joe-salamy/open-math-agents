import OMAStatements.S_oeis_a001043
import Mathlib

/-!
# Reduction `oeis-a001043.R3`

Zhi-Wei Sun's conjecture (OEIS A001043) says that for even `m` every positive rational, and for
odd `m > 1` every positive rational with odd denominator, is a finite sum of distinct unit
fractions whose denominators are sums of `m` consecutive primes.

This reduction does not split the statement by the parity of `m` (that is `R1`, whose two
hypotheses are the two conjuncts themselves). It splits it along the two inputs that the
Egyptian-fraction argument uses: a general combinatorial criterion for a set of denominators, and
the arithmetic of the block sums.

* `H1`, `H2`: the criterion. If `A` is a set of positive integers, is unbounded, has divergent
  reciprocal sum, and some element of `A` is a multiple of every positive integer `n`, then every
  positive rational is a finite sum of distinct `1 / a` with `a in A`; `H2` is the same for a set
  of odd denominators and targets of odd denominator.

  This is the shape of the classical criterion for restricted-denominator Egyptian fractions.
  The published case is Eppstein, Egyptian fractions with denominators from sequences closed
  under doubling, J. Integer Seq. 24 (2021) 21.8.8 (arXiv:2109.12217), Theorem 1: a set that is
  closed under doubling and productive (contains a multiple of every positive integer)
  represents every rational below the sum of its reciprocals, by an elementary binary-remainder
  argument; Graham, On finite sums of unit fractions, Proc. London Math. Soc. (3) 14 (1964)
  193-207, is the classical source for such criteria. In Eppstein's proof doubling-closure is used
  only to place the denominators `2^(k-a) * m` and `2^(k-b) * m * y` produced by the binary
  expansion inside the set. The sets of block sums of consecutive primes are **not** closed under
  doubling, so that proof does not apply to them, and `H1`, `H2` drop doubling-closure and keep
  only divergence and productivity. That general form is *not* a consequence of the published
  theorem: it is exactly the combinatorial lemma this reduction isolates, and it is the hypothesis
  a proof of the conjecture has to establish (or replace by something stronger that the block sums
  do satisfy).

* `H3`, `H4`: the arithmetic facts about the block sums themselves. They are unbounded, their
  reciprocal sum diverges, and for every `n` some block sum is divisible by `n`. For odd `m` the
  block starting at the prime `2` is dropped, so every denominator used is odd, and only odd `n`
  are needed. None of this is in Mathlib; the divisibility half is what the literature on sums of
  consecutive primes supplies, and it is the concrete arithmetic problem left over.

Neither the density statement nor the divisibility statement is proved here. What is proved is
that the conjecture follows from them and the criterion, with no further number theory: the two
helpers below supply positivity and oddness of the block sums.
-/

namespace OMA.R_oeis_a001043_R3

open OMA.S_oeis_a001043

/-- Completeness criterion, unrestricted denominators. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ a ∈ A, 0 < a) →
      (∀ N : ℕ, ∃ a ∈ A, N < a) →
        (∀ n : ℕ, 0 < n → ∃ a ∈ A, n ∣ a) →
          (∀ B : ℝ, ∃ F : Finset ℕ,
              (∀ a ∈ F, a ∈ A) ∧ B < ∑ a ∈ F, (1 : ℝ) / (a : ℝ)) →
            ∀ q : ℚ, 0 < q →
              ∃ D : Finset ℕ, (∀ d ∈ D, d ∈ A) ∧ ∑ d ∈ D, (1 : ℚ) / (d : ℚ) = q

/-- The same criterion for a set of odd denominators, with targets of odd denominator. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ a ∈ A, 0 < a ∧ Odd a) →
      (∀ N : ℕ, ∃ a ∈ A, N < a) →
        (∀ n : ℕ, 0 < n → Odd n → ∃ a ∈ A, n ∣ a) →
          (∀ B : ℝ, ∃ F : Finset ℕ,
              (∀ a ∈ F, a ∈ A) ∧ B < ∑ a ∈ F, (1 : ℝ) / (a : ℝ)) →
            ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
              ∃ D : Finset ℕ,
                (∀ e ∈ D, e ∈ A) ∧ ∑ e ∈ D, (1 : ℚ) / (e : ℚ) = (c : ℚ) / (d : ℚ)

/-- The arithmetic facts about the block sums, even `m`. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
    (∀ N : ℕ, ∃ k : ℕ, N < primeBlockSum m k) ∧
      (∀ B : ℝ, ∃ F : Finset ℕ,
          (∀ a ∈ F, ∃ k : ℕ, a = primeBlockSum m k) ∧
            B < ∑ a ∈ F, (1 : ℝ) / (a : ℝ)) ∧
        (∀ n : ℕ, 0 < n → ∃ k : ℕ, n ∣ primeBlockSum m k)

/-- The arithmetic facts about the odd block sums, odd `m`; the block starting at `2` is dropped
so that every denominator used is odd. -/
def H4 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m →
    (∀ N : ℕ, ∃ k : ℕ, N < primeBlockSum m (k + 1)) ∧
      (∀ B : ℝ, ∃ F : Finset ℕ,
          (∀ a ∈ F, ∃ k : ℕ, a = primeBlockSum m (k + 1)) ∧
            B < ∑ a ∈ F, (1 : ℝ) / (a : ℝ)) ∧
        (∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, n ∣ primeBlockSum m (k + 1))

/-- A block sum of a nonempty block of primes is positive. -/
private lemma blockSum_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < primeBlockSum m k := by
  unfold primeBlockSum
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hm)
  refine Finset.sum_pos (fun i _ => ?_) hne
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + i)).pos

/-- A prime with index at least one is odd. -/
private lemma nth_prime_odd {j : ℕ} (hj : 0 < j) : Odd (Nat.nth Nat.Prime j) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hzero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hne : Nat.nth Nat.Prime j ≠ 2 := by
    intro h
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j := hmono hj
    omega
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).odd_of_ne_two hne

/-- A block of `m` consecutive primes that does not start at `2` has odd sum when `m` is odd. -/
private lemma blockSum_odd {m : ℕ} (hodd : Odd m) (k : ℕ) :
    Odd (primeBlockSum m (k + 1)) := by
  have hterm : ∀ i : ℕ, ∃ c : ℕ, Nat.nth Nat.Prime (k + 1 + i) = 2 * c + 1 := fun i =>
    nth_prime_odd (by omega)
  choose g hg using hterm
  have hcongr : primeBlockSum m (k + 1) = ∑ i ∈ Finset.range m, (2 * g i + 1) := by
    unfold primeBlockSum
    exact Finset.sum_congr rfl fun i _ => hg i
  have harith : ∑ i ∈ Finset.range m, (2 * g i + 1) = 2 * (∑ i ∈ Finset.range m, g i) + m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.mul_sum]
  rw [hcongr, harith]
  obtain ⟨t, ht⟩ := hodd
  refine ⟨(∑ i ∈ Finset.range m, g i) + t, ?_⟩
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a001043.main := by
  intro hEven hOdd hArith hArithOdd
  constructor
  · intro m hm hmEven q hq
    obtain ⟨hunb, hdiv, hdvd⟩ := hArith m hm hmEven
    obtain ⟨D, hD, hsum⟩ := hEven (fun a => ∃ k : ℕ, a = primeBlockSum m k)
      (fun a ha => by
        obtain ⟨k, rfl⟩ := ha
        exact blockSum_pos hm k)
      (fun N => by
        obtain ⟨k, hk⟩ := hunb N
        exact ⟨primeBlockSum m k, ⟨k, rfl⟩, hk⟩)
      (fun n hn => by
        obtain ⟨k, hk⟩ := hdvd n hn
        exact ⟨primeBlockSum m k, ⟨k, rfl⟩, hk⟩)
      hdiv q hq
    exact ⟨D, fun d hd => by
      obtain ⟨k, hk⟩ := hD d hd
      subst hk
      exact ⟨blockSum_pos hm k, ⟨k, rfl⟩⟩, hsum⟩
  · intro m hm1 hmOdd c d hc hd hdodd
    obtain ⟨hunb, hdiv, hdvd⟩ := hArithOdd m hm1 hmOdd
    obtain ⟨D, hD, hsum⟩ := hOdd (fun a => ∃ k : ℕ, a = primeBlockSum m (k + 1))
      (fun a ha => by
        obtain ⟨k, rfl⟩ := ha
        exact ⟨blockSum_pos (by omega) (k + 1), blockSum_odd hmOdd k⟩)
      (fun N => by
        obtain ⟨k, hk⟩ := hunb N
        exact ⟨primeBlockSum m (k + 1), ⟨k, rfl⟩, hk⟩)
      (fun n hn hno => by
        obtain ⟨k, hk⟩ := hdvd n hn hno
        exact ⟨primeBlockSum m (k + 1), ⟨k, rfl⟩, hk⟩)
      hdiv c d hc hd hdodd
    exact ⟨D, fun e he => by
      obtain ⟨k, hk⟩ := hD e he
      subst hk
      exact ⟨blockSum_pos (by omega) (k + 1), ⟨k + 1, rfl⟩⟩, hsum⟩

end OMA.R_oeis_a001043_R3
