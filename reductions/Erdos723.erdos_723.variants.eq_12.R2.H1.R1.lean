import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2

/-!
# Five MOLS of order twelve, and the completion that would give the plane

The parent step is the nine-MOLS hypothesis of the order-twelve net reduction
R2.  Existence of nine MOLS is unknown and is equivalent to the plane itself.
The largest number of MOLS of order twelve known to exist is five (Johnson,
Dulmage and Mendelsohn, 1961), and nobody has found six.  This reduction puts
the existence side of the net chain on that literature frontier: it asks for
five MOLS, which are known, together with the completion of any five MOLS of
order twelve to a net of degree eleven, which is the open core.

H1 has an explicit witness, so it is a step that the kernel can check: a
transversal design TD(7,12), equivalently five MOLS of order twelve, is
tabulated and each of the ten pairwise orthogonalities is a finite check.

H2 is where the difficulty sits.  R. H. Bruck, Finite nets II, Pacific J.
Math. 13 (1963), Theorem 4.3, completes every net of order twelve whose
deficiency is at most two, so the largest degree the literature completes from
is eleven; completing from degree five is exactly the open part of this route.
-/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1

/-- Five mutually orthogonal Latin squares of order twelve. -/
def H1 : Prop :=
  ∃ f : Fin 5 → Fin 12 × Fin 12 → Fin 12,
    ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x))

/-- Every net of order twelve and degree five completes to a net of degree eleven. -/
def H2 : Prop :=
  ∀ f : Fin 5 → Fin 12 × Fin 12 → Fin 12,
    (∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x))) →
    ∃ g : Fin 11 → Fin 12 × Fin 12 → Fin 12,
      (∀ i j, i ≠ j → Function.Injective (fun x => (g i x, g j x))) ∧
      ∀ i : Fin 5, g (Fin.castLE (by norm_num : 5 ≤ 11) i) = f i

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R2.H1 := by
  rintro ⟨f, hf⟩ extend
  obtain ⟨g, hg, -⟩ := extend f hf
  exact ⟨g, hg⟩

end OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1
