module

public import Wowii189

/-!
# Solutions for `Wowii189Challenge`

Discharges all six theorems in `Challenge.lean` using only Lean core and Mathlib.
-/

@[expose] public section

namespace Wowii189Challenge

open SimpleGraph

/-- Any cut-vertex `c` in a nontrivial connected finite simple graph `G` satisfying
`max_v distEven(v) ≤ 1 + σ(G)` leaves at most `2` connected components upon deletion. -/
theorem card_connectedComponent_induce_compl_le_two {α : Type*} [Fintype α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (fun v : α => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0)
    (c : α) [Fintype (G.induce {v : α | v ≠ c}).ConnectedComponent] :
    Fintype.card (G.induce {v : α | v ≠ c}).ConnectedComponent ≤ 2 :=
  Wowii189.card_connectedComponent_induce_compl_le_two G h hσ c

/-- Every nontrivial connected finite simple graph `G` satisfying
`max_v distEven(v) ≤ 1 + σ(G)` and `σ(G) = 1` has at most `4` vertices. -/
theorem card_le_four_of_sigma_eq_one {α : Type*} [Fintype α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (fun v : α => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0)
    (h1 : ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0 = 1) :
    Fintype.card α ≤ 4 :=
  Wowii189.card_le_four_of_sigma_eq_one G h hσ h1

/-- Every nontrivial connected finite simple graph `G` satisfying
`max_v distEven(v) ≤ 1 + σ(G)` and `σ(G) = 1` admits a Hamiltonian path. -/
theorem conjecture189_of_sigma_eq_one {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (fun v : α => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0)
    (h1 : ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0 = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Wowii189.conjecture189_of_sigma_eq_one G h hσ h1

/-- Every nontrivial connected finite simple graph `G` satisfying
`max_v distEven(v) ≤ 1 + σ(G)`, possessing a cut-vertex, and having `δ(G) ≥ σ(G)`
admits a Hamiltonian path. -/
theorem conjecture189_of_cutVertex_of_minDegree_ge {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (fun v : α => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).getD 1 0)
    (hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected)
    (hmin : ∀ v : α, ((Finset.univ.val.map fun u : α => G.degree u).sort (· ≤ ·)).getD 1 0 ≤ G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Wowii189.conjecture189_of_cutVertex_of_minDegree_ge G h hσ hcut hmin

/-- Sharpness at `+1`: for every `t ≥ 1`, there exists a connected diameter-`3` non-traceable
graph on `2t + 4` vertices with `σ(G) = t` and `max_v distEven(v) = 2 + σ(G)`. -/
theorem conjecture189_sharp_diam3_family (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin (2 * t + 4))) (_ : DecidableRel G.Adj),
      G.Connected ∧
      ((Finset.univ.val.map fun v : Fin (2 * t + 4) => G.degree v).sort (· ≤ ·)).getD 1 0 = t ∧
      (Finset.univ.image (fun v : Fin (2 * t + 4) => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image ⟨(0 : Fin (2 * t + 4)), Finset.mem_univ _⟩ _) =
        2 + ((Finset.univ.val.map fun v : Fin (2 * t + 4) => G.degree v).sort (· ≤ ·)).getD 1 0 ∧
      G.ediam = 3 ∧
      ¬ ∃ a b : Fin (2 * t + 4), ∃ p : G.Walk a b, p.IsHamiltonian :=
  Wowii189.conjecture189_sharp_diam3_family t ht

/-- Super-Dirac obstruction: for every `t ≥ 1`, there exists a connected graph on `Fin 10 × Fin t`
satisfying `max_v distEven(v) ≤ 1 + σ(G)` with `σ(G) = 4t - 1` and
`|V| = 2σ(G) + (2t + 2)` (`|V| / σ → 5/2`). -/
theorem conjecture189_super_dirac_obstruction (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin 10 × Fin t)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      ((Finset.univ.val.map fun v : Fin 10 × Fin t => G.degree v).sort (· ≤ ·)).getD 1 0 = 4 * t - 1 ∧
      (Finset.univ.image (fun v : Fin 10 × Fin t => open scoped Classical in
        (Finset.univ.filter fun w => Even (G.dist v w)).card)).max'
        (Finset.Nonempty.image ⟨(0, ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤
        1 + ((Finset.univ.val.map fun v : Fin 10 × Fin t => G.degree v).sort (· ≤ ·)).getD 1 0 ∧
      Fintype.card (Fin 10 × Fin t) =
        2 * ((Finset.univ.val.map fun v : Fin 10 × Fin t => G.degree v).sort (· ≤ ·)).getD 1 0 +
          (2 * t + 2) :=
  Wowii189.conjecture189_super_dirac_obstruction t ht

end Wowii189Challenge
