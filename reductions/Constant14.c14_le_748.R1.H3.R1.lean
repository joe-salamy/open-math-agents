import OMAReductions.R_Constant14_c14_le_748_R1

-- Reduction Constant14.c14_le_748.R1.H3.R1 of step Constant14.c14_le_748.R1.H3
-- Credit: @joe-salamy

/-!
# Reduction `Constant14.c14_le_748.R1.H3.R1`

Splits `OMA.R_Constant14_c14_le_748_R1.H3` (O'Rear's 748-state `𝗭𝗙`-proof-enumerating machine
together with a Hilbert–Bernays–Löb provability predicate) along its two mathematically distinct
halves, keeping the only link between them as an explicit hypothesis:

* `H1`: the **machine half**. There is a 748-state two-symbol Turing machine `M` whose halting
  yields a `𝗭𝗙`-derivation of `⊥` (O'Rear's enumerator, plus the internal step
  halting configuration → `𝗭𝗙 ⊢ ⊥`). This is machine data: the frozen transition table, its
  startup, and the arithmetized reflection of a found proof.
* `H2`: the **proof-theoretic half, independent of any machine**. There is a formula
  `P : SetTheorySentence → SetTheorySentence` satisfying the Hilbert–Bernays–Löb derivability
  conditions (D1)–(D3) and carrying a Gödel fixed point `G 🡘 ∼P G`. This is the arithmetization of
  `𝗭𝗙`-provability alone.
* `H3`: the **reflection link**. For any machine satisfying `H1`'s correctness half and any
  predicate satisfying `H2`'s derivability conditions, `𝗭𝗙` derives
  `∼halts M 🡒 ∼P ⊥` (non-halting of the enumerator implies consistency). The machine half is
  repeated as a premise because the implication is false for a machine that provably halts.

`main` assembles `H3` by choosing the machine from `H1` and the predicate from `H2`; since `H3`'s
statement only needs one machine and one predicate, the split loses nothing.

Credit: @joe-salamy
-/

namespace OMA.R_Constant14_c14_le_748_R1_H3_R1

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory Constant14

/-- The machine half of `H3`: a 748-state binary machine whose halting configuration yields a
`𝗭𝗙`-derivation of `⊥`. -/
def H1 : Prop :=
  ∃ M : BusyBeaver.Machine (Fin 2) (Fin 748), M.IsHalting → Entailment.Provable 𝗭𝗙 ⊥

/-- The machine-free half of `H3`: a `𝗭𝗙` provability predicate with the Hilbert–Bernays–Löb
derivability conditions and a Gödel fixed point. -/
def H2 : Prop :=
  ∃ P : SetTheorySentence → SetTheorySentence,
    (∀ φ, Entailment.Provable 𝗭𝗙 φ → Entailment.Provable 𝗭𝗙 (P φ)) ∧
    (∀ φ ψ, Entailment.Provable 𝗭𝗙 (P (φ 🡒 ψ) 🡒 (P φ 🡒 P ψ))) ∧
    (∀ φ, Entailment.Provable 𝗭𝗙 (P φ 🡒 P (P φ))) ∧
    (∃ G, Entailment.Provable 𝗭𝗙 (G 🡘 ∼P G))

/-- The reflection link of `H3`: non-halting of a machine that is `H1`-correct implies, inside
`𝗭𝗙`, the consistency statement `∼P ⊥`. -/
def H3 : Prop :=
  ∀ (M : BusyBeaver.Machine (Fin 2) (Fin 748)) (P : SetTheorySentence → SetTheorySentence),
    (M.IsHalting → Entailment.Provable 𝗭𝗙 ⊥) →
    (∀ φ, Entailment.Provable 𝗭𝗙 φ → Entailment.Provable 𝗭𝗙 (P φ)) →
    (∀ φ ψ, Entailment.Provable 𝗭𝗙 (P (φ 🡒 ψ) 🡒 (P φ 🡒 P ψ))) →
    (∀ φ, Entailment.Provable 𝗭𝗙 (P φ 🡒 P (P φ))) →
    (∃ G, Entailment.Provable 𝗭𝗙 (G 🡘 ∼P G)) →
    Entailment.Provable 𝗭𝗙 (∼Constant14.halts M 🡒 ∼P ⊥)

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_le_748_R1.H3 := by
  rintro ⟨M, hM⟩ ⟨P, hD1, hD2, hD3, hG⟩ hR
  exact ⟨M, P, hM, hD1, hD2, hD3, hG, hR M P hM hD1 hD2 hD3 hG⟩

end OMA.R_Constant14_c14_le_748_R1_H3_R1
