import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R5

-- Step Erdos366.erdos_366.variants.weaker.R5.H1: hypothesis H1 of reduction Erdos366.erdos_366.variants.weaker.R5
-- Credit: @joe-salamy
-- If n*(n+1) = D*z^6 and every prime p of D with p^3 not dividing D divides z, then n and n+1
-- are both 3-full: a deficient prime of n would have to lie in D and in z at once.

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R5.H1 := by
  intro D z n hD hz hn he hh
  have hD0 : D ≠ 0 := hD.ne'
  have hz0 : z ≠ 0 := hz.ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hn1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hsplit : ∀ p : ℕ, n.factorization p + (n + 1).factorization p
      = D.factorization p + 6 * z.factorization p := by
    intro p
    have h1 : (n * (n + 1)).factorization p
        = n.factorization p + (n + 1).factorization p := by
      rw [Nat.factorization_mul hn0 hn1]
      rfl
    have h2 : (D * z ^ 6).factorization p = D.factorization p + 6 * z.factorization p := by
      rw [Nat.factorization_mul hD0 (pow_ne_zero 6 hz0), Nat.factorization_pow]
      simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h3 : (n * (n + 1)).factorization p = (D * z ^ 6).factorization p := by rw [he]
    rw [h1, h2] at h3
    exact h3
  have hpos : ∀ (m p : ℕ), 0 < m → p.Prime → p ∣ m → 0 < m.factorization p := by
    intro m p hm hpp hpd
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases (Nat.factorization_eq_zero_iff m p).mp h0 with h | h | h
    · exact h hpp
    · exact h hpd
    · exact hm.ne' h
  have hcop : ∀ p : ℕ, p.Prime → ¬ (p ∣ n ∧ p ∣ n + 1) := by
    intro p hpp h
    have h1 : p ∣ (n + 1) - n := Nat.dvd_sub h.2 h.1
    have h2 : p ∣ 1 := by simpa using h1
    exact hpp.ne_one (Nat.dvd_one.mp h2)
  -- generic core: p prime, p | a, p does not divide b, a*b.factorization, conclude 3 <= a.factorization p
  have core : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ n + 1 → 3 ≤ n.factorization p := by
    intro p hpp hpn hpn1
    by_contra hlt
    push Not at hlt
    have hf0 : (n + 1).factorization p = 0 := by
      rcases (Nat.factorization_eq_zero_iff (n + 1) p).mpr (Or.inr (Or.inl hpn1)) with h
      exact h
    have hp1 : 0 < n.factorization p := hpos n p hn hpp hpn
    have hs := hsplit p
    rw [hf0, Nat.add_zero] at hs
    -- hs : n.factorization p = D.factorization p + 6 * z.factorization p
    have hzfac : z.factorization p = 0 := by omega
    have hDfac : 0 < D.factorization p := by omega
    have hDdvd : p ∣ D := Nat.dvd_of_factorization_pos (by omega)
    have hnotcube : ¬ p ^ 3 ∣ D := by
      intro hc
      have h3 := (hpp.pow_dvd_iff_le_factorization hD0).mp hc
      omega
    have hzdiv : p ∣ z := hh p (hpp.mem_primeFactors hDdvd hD0) hnotcube
    have : 0 < z.factorization p := hpos z p hz hpp hzdiv
    omega
  have core' : ∀ p : ℕ, p.Prime → p ∣ n + 1 → ¬ p ∣ n → 3 ≤ (n + 1).factorization p := by
    intro p hpp hpn1 hpn
    by_contra hlt
    push Not at hlt
    have hf0 : n.factorization p = 0 := by
      rcases (Nat.factorization_eq_zero_iff n p).mpr (Or.inr (Or.inl hpn)) with h
      exact h
    have hp1 : 0 < (n + 1).factorization p := hpos (n + 1) p (by omega) hpp hpn1
    have hs := hsplit p
    rw [hf0, Nat.zero_add] at hs
    have hzfac : z.factorization p = 0 := by omega
    have hDfac : 0 < D.factorization p := by omega
    have hDdvd : p ∣ D := Nat.dvd_of_factorization_pos (by omega)
    have hnotcube : ¬ p ^ 3 ∣ D := by
      intro hc
      have h3 := (hpp.pow_dvd_iff_le_factorization hD0).mp hc
      omega
    have hzdiv : p ∣ z := hh p (hpp.mem_primeFactors hDdvd hD0) hnotcube
    have : 0 < z.factorization p := hpos z p hz hpp hzdiv
    omega
  constructor
  · intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    exact (hpp.pow_dvd_iff_le_factorization hn0).mpr
      (core p hpp hpd (fun h => hcop p hpp ⟨hpd, h⟩))
  · intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    exact (hpp.pow_dvd_iff_le_factorization hn1).mpr
      (core' p hpp hpd (fun h => hcop p hpp ⟨h, hpd⟩))
