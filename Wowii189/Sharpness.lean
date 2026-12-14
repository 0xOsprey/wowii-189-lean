module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Wowii189.Defs

/-!
# Sharpness and Extremal Obstructions for WOWII Conjecture 189

Proves:
- `not_traceable_of_three_components`: general 1-cut non-traceability obstruction.
- Theorem 4 (`conjecture189_sharp_diam3_family`): an infinite diameter-$3$ family on $2t+4$
  vertices with $\sigma(G) = t$ and $\max_v \operatorname{dist}_{\mathrm{even}}(v) = \sigma(G) + 2$
  that is non-traceable for every $t \ge 1$, proving the inequality
  $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ is sharp to within $+1$
  for all $\sigma(G) \ge 1$.
- Theorem 5 (`conjecture189_super_dirac_obstruction`): an infinite $10t$-vertex diameter-$3$
  blow-up family satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$
  with $\sigma(G) = 4t - 1$ and $|V(G)| = 2\sigma(G) + (2t + 2)$, strictly exceeding the
  $C_7[K_t]$ ($|V| \approx \frac{7}{3}\sigma$) Dirac/Ore gap up to ratio $|V|/\sigma \to 5/2$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section OneCutNonTraceable

variable {α : Type*} [DecidableEq α]

private lemma reachable_induce_of_walk_not_mem_tail {G : SimpleGraph α} {c : α} :
    ∀ {r b : α} (q : G.Walk r b), r = c → c ∉ q.support.tail →
      ∀ u v : α, u ∈ q.support.tail → v ∈ q.support.tail →
        ∃ (hu : u ≠ c) (hv : v ≠ c),
          (G.induce {x : α | x ≠ c}).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, u, _, hu, _ => by simp at hu
  | r, b, .cons (v := y) hry q, hrc, hnt, u, v, hu, hv => by
      subst hrc
      rw [Walk.support_cons, List.tail_cons] at hnt hu hv
      have hsub : ∀ z ∈ q.support, z ≠ r := fun z hz hzr => hnt (hzr ▸ hz)
      have hu_ne : u ≠ r := hsub u hu
      have hv_ne : v ≠ r := hsub v hv
      have hy_ne : y ≠ r := hsub y q.start_mem_support
      have h_qu : (G.induce {x : α | x ≠ r}).Reachable ⟨y, hy_ne⟩ ⟨u, hu_ne⟩ :=
        ⟨(q.takeUntil u hu).induce {x : α | x ≠ r} fun z hz =>
          hsub z (q.support_takeUntil_subset_support hu hz)⟩
      have h_qv : (G.induce {x : α | x ≠ r}).Reachable ⟨y, hy_ne⟩ ⟨v, hv_ne⟩ :=
        ⟨(q.takeUntil v hv).induce {x : α | x ≠ r} fun z hz =>
          hsub z (q.support_takeUntil_subset_support hv hz)⟩
      exact ⟨hu_ne, hv_ne, h_qu.symm.trans h_qv⟩

theorem not_traceable_of_three_components
    (G : SimpleGraph α) (c : α) (x₁ x₂ x₃ : {v : α // v ≠ c})
    (h₁₂ : (G.induce {v : α | v ≠ c}).connectedComponentMk x₁ ≠
           (G.induce {v : α | v ≠ c}).connectedComponentMk x₂)
    (h₁₃ : (G.induce {v : α | v ≠ c}).connectedComponentMk x₁ ≠
           (G.induce {v : α | v ≠ c}).connectedComponentMk x₃)
    (h₂₃ : (G.induce {v : α | v ≠ c}).connectedComponentMk x₂ ≠
           (G.induce {v : α | v ≠ c}).connectedComponentMk x₃) :
    ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hc : c ∈ p.support := hp.mem_support c
  let p₁ := p.takeUntil c hc
  let p₂ := p.dropUntil c hc
  have hsplit : p₁.append p₂ = p := Walk.take_spec p hc
  have hnod : p.support.Nodup := hp.isPath.support_nodup
  have hsupp_split : p.support = p₁.support.dropLast ++ (c :: p₂.support.tail) := by
    conv_lhs => rw [← hsplit]
    rw [Walk.support_append_eq_support_dropLast_append, Walk.cons_tail_support]
  have hnod_drop : (c :: p₁.support.dropLast).Nodup := by
    have hnod1 : p.support.Nodup := hnod
    rw [hsupp_split, List.nodup_append] at hnod1
    refine List.nodup_cons.mpr ⟨?_, hnod1.1⟩
    intro hc1
    exact hnod1.2.2 c hc1 c List.mem_cons_self rfl
  have hnod_tail2 : (c :: p₂.support.tail).Nodup := by
    have hnod2 : p.support.Nodup := hnod
    rw [hsupp_split, List.nodup_append] at hnod2
    exact hnod2.2.1
  have hdrop : p₁.support = p₁.support.dropLast ++ [c] :=
    (Walk.dropLast_support_concat p₁).symm
  have hc_nt1 : c ∉ p₁.reverse.support.tail := by
    rw [Walk.support_reverse, hdrop, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.tail_cons, List.mem_reverse]
    exact (List.nodup_cons.mp hnod_drop).1
  have hc_nt2 : c ∉ p₂.support.tail := (List.nodup_cons.mp hnod_tail2).1
  have in_drop_iff_in_tail_rev : ∀ w : α, w ∈ p₁.support.dropLast ↔ w ∈ p₁.reverse.support.tail := by
    intro w
    conv_rhs =>
      rw [Walk.support_reverse, hdrop, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.tail_cons, List.mem_reverse]
  have mem_half : ∀ x : {v : α // v ≠ c},
      x.1 ∈ p₁.reverse.support.tail ∨ x.1 ∈ p₂.support.tail := by
    intro x
    have hx_supp := hp.mem_support x.1
    rw [hsupp_split, List.mem_append, List.mem_cons] at hx_supp
    rcases hx_supp with hx1 | hx_c | hx2
    · exact Or.inl ((in_drop_iff_in_tail_rev x.1).mp hx1)
    · exact (x.2 hx_c).elim
    · exact Or.inr hx2
  have same_comp_of_both_left : ∀ u v : {v : α // v ≠ c},
      u.1 ∈ p₁.reverse.support.tail → v.1 ∈ p₁.reverse.support.tail →
      (G.induce {w : α | w ≠ c}).connectedComponentMk u =
      (G.induce {w : α | w ≠ c}).connectedComponentMk v := by
    intro u v hu hv
    obtain ⟨_, _, hr⟩ := reachable_induce_of_walk_not_mem_tail p₁.reverse rfl hc_nt1 u.1 v.1 hu hv
    exact ConnectedComponent.eq.mpr (by simpa using hr)
  have same_comp_of_both_right : ∀ u v : {v : α // v ≠ c},
      u.1 ∈ p₂.support.tail → v.1 ∈ p₂.support.tail →
      (G.induce {w : α | w ≠ c}).connectedComponentMk u =
      (G.induce {w : α | w ≠ c}).connectedComponentMk v := by
    intro u v hu hv
    obtain ⟨_, _, hr⟩ := reachable_induce_of_walk_not_mem_tail p₂ rfl hc_nt2 u.1 v.1 hu hv
    exact ConnectedComponent.eq.mpr (by simpa using hr)
  rcases mem_half x₁ with h1 | h1 <;>
  rcases mem_half x₂ with h2 | h2 <;>
  rcases mem_half x₃ with h3 | h3
  · exact h₁₂ (same_comp_of_both_left x₁ x₂ h1 h2)
  · exact h₁₂ (same_comp_of_both_left x₁ x₂ h1 h2)
  · exact h₁₃ (same_comp_of_both_left x₁ x₃ h1 h3)
  · exact h₂₃ (same_comp_of_both_right x₂ x₃ h2 h3)
  · exact h₂₃ (same_comp_of_both_left x₂ x₃ h2 h3)
  · exact h₁₃ (same_comp_of_both_right x₁ x₃ h1 h3)
  · exact h₁₂ (same_comp_of_both_right x₁ x₂ h1 h2)
  · exact h₁₂ (same_comp_of_both_right x₁ x₂ h1 h2)

end OneCutNonTraceable

section SharpDiam3Family

private lemma card_filter_range_fin (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.1 ∧ v.1 < b).card = b - a := by
  let f : Fin (b - a) → Fin n := fun j => ⟨a + j.1, by omega⟩
  have hinj : Function.Injective f := fun x y hxy => by
    simp only [f, Fin.ext_iff] at hxy
    exact Fin.ext (by omega)
  have himg : Finset.univ.image f = Finset.univ.filter fun v : Fin n => a ≤ v.1 ∧ v.1 < b := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, f]
    constructor
    · rintro ⟨j, hj⟩
      have hjlt := j.isLt
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v.1 - a, by omega⟩, by simp; omega⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

def sharpRel (t u v : ℕ) : Prop :=
  (u = 0 ∧ 1 ≤ v ∧ v ≤ t + 2) ∨
  (2 ≤ u ∧ u < v ∧ v ≤ t + 1) ∨
  (u = t + 2 ∧ t + 3 ≤ v) ∨
  (t + 3 ≤ u ∧ u < v)

instance (t u v : ℕ) : Decidable (sharpRel t u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def sharpGraph (t : ℕ) : SimpleGraph (Fin (2 * t + 4)) where
  Adj u v := sharpRel t u.1 v.1 ∨ sharpRel t v.1 u.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> rcases h with ⟨h0, h1, _⟩ | ⟨_, hlt, _⟩ | ⟨ht, h3⟩ | ⟨_, hlt⟩ <;> omega⟩

instance (t : ℕ) : DecidableRel (sharpGraph t).Adj :=
  fun u v => inferInstanceAs (Decidable (sharpRel t u.1 v.1 ∨ sharpRel t v.1 u.1))

private lemma sharpGraph_adj_0_iff {t : ℕ} (v : Fin (2 * t + 4)) :
    (sharpGraph t).Adj 0 v ↔ 1 ≤ v.1 ∧ v.1 ≤ t + 2 := by
  change sharpRel t 0 v.1 ∨ sharpRel t v.1 0 ↔ 1 ≤ v.1 ∧ v.1 ≤ t + 2
  constructor
  · intro h
    rcases h with h | h <;>
      rcases h with ⟨_, h1, h2⟩ | ⟨h2, hlt, hle⟩ | ⟨ht, h3⟩ | ⟨ht, hlt⟩ <;> omega
  · rintro ⟨h1, h2⟩
    exact Or.inl (Or.inl ⟨rfl, h1, h2⟩)

private lemma sharpGraph_adj_1_iff {t : ℕ} (v : Fin (2 * t + 4)) :
    (sharpGraph t).Adj 1 v ↔ v.1 = 0 := by
  have hv := v.isLt
  simp only [sharpGraph, Fin.val_one, sharpRel]
  omega

private lemma sharpGraph_adj_bridge_iff {t : ℕ} (v : Fin (2 * t + 4)) :
    (sharpGraph t).Adj ⟨t + 2, by omega⟩ v ↔ v.1 = 0 ∨ t + 3 ≤ v.1 := by
  change sharpRel t (t + 2) v.1 ∨ sharpRel t v.1 (t + 2) ↔ v.1 = 0 ∨ t + 3 ≤ v.1
  constructor
  · intro h
    rcases h with h | h <;>
      rcases h with ⟨h0, h1, h2⟩ | ⟨h2, hlt, hle⟩ | ⟨ht, h3⟩ | ⟨ht, hlt⟩ <;> omega
  · rintro (hv0 | h3)
    · exact Or.inr (Or.inl ⟨hv0, by omega, le_rfl⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))

private lemma sharpGraph_adj_cliqueA_iff {t : ℕ} {u : Fin (2 * t + 4)}
    (hu1 : 2 ≤ u.1) (hu2 : u.1 ≤ t + 1) (v : Fin (2 * t + 4)) :
    (sharpGraph t).Adj u v ↔ v ≠ u ∧ (v.1 = 0 ∨ (2 ≤ v.1 ∧ v.1 ≤ t + 1)) := by
  have hv := v.isLt
  simp only [sharpGraph, sharpRel, ne_eq, Fin.ext_iff]
  omega

private lemma sharpGraph_adj_cliqueB_iff {t : ℕ} {u : Fin (2 * t + 4)}
    (hu : t + 3 ≤ u.1) (v : Fin (2 * t + 4)) :
    (sharpGraph t).Adj u v ↔ v ≠ u ∧ t + 2 ≤ v.1 := by
  have hv := v.isLt
  have hu' := u.isLt
  simp only [sharpGraph, sharpRel, ne_eq, Fin.ext_iff]
  omega

theorem sharpGraph_connected {t : ℕ} (_ht : 1 ≤ t) : (sharpGraph t).Connected := by
  have hreach0 : ∀ v : Fin (2 * t + 4), (sharpGraph t).Reachable 0 v := by
    intro v
    by_cases hv0 : v.1 = 0
    · rw [show v = 0 from Fin.ext hv0]
    · by_cases hv1 : v.1 ≤ t + 2
      · exact SimpleGraph.Adj.reachable ((sharpGraph_adj_0_iff v).mpr ⟨by omega, hv1⟩)
      · have h0b : (sharpGraph t).Adj 0 ⟨t + 2, by omega⟩ :=
          (sharpGraph_adj_0_iff _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hbv : (sharpGraph t).Adj ⟨t + 2, by omega⟩ v :=
          (sharpGraph_adj_bridge_iff v).mpr (Or.inr (by omega))
        exact h0b.reachable.trans hbv.reachable
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private lemma sharpGraph_degree_1 {t : ℕ} : (sharpGraph t).degree 1 = 1 := by
  have hset : (sharpGraph t).neighborFinset 1 = {0} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, sharpGraph_adj_1_iff, Fin.ext_iff]
    rfl
  rw [← (sharpGraph t).card_neighborFinset_eq_degree, hset, Finset.card_singleton]

private lemma sharpGraph_degree_0 {t : ℕ} : (sharpGraph t).degree 0 = t + 2 := by
  have hset : (sharpGraph t).neighborFinset 0 =
      Finset.univ.filter fun v : Fin (2 * t + 4) => 1 ≤ v.1 ∧ v.1 < t + 3 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      sharpGraph_adj_0_iff]
    omega
  rw [← (sharpGraph t).card_neighborFinset_eq_degree, hset, card_filter_range_fin _ 1 (t + 3) (by omega) (by omega)]
  omega

private lemma sharpGraph_degree_bridge {t : ℕ} :
    (sharpGraph t).degree ⟨t + 2, by omega⟩ = t + 2 := by
  let b : Fin (2 * t + 4) := ⟨t + 2, by omega⟩
  let R : Finset (Fin (2 * t + 4)) :=
    Finset.univ.filter fun v : Fin (2 * t + 4) => t + 3 ≤ v.1 ∧ v.1 < 2 * t + 4
  have hset : (sharpGraph t).neighborFinset b = insert 0 R := by
    ext v
    have hv := v.isLt
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, sharpGraph_adj_bridge_iff, Fin.ext_iff, Fin.val_zero, b, R]
    omega
  have h0n : (0 : Fin (2 * t + 4)) ∉ R := by simp [R]
  rw [← (sharpGraph t).card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem h0n,
    card_filter_range_fin _ (t + 3) (2 * t + 4) (by omega) le_rfl]
  omega

private lemma sharpGraph_degree_cliqueA {t : ℕ} {u : Fin (2 * t + 4)}
    (hu1 : 2 ≤ u.1) (hu2 : u.1 ≤ t + 1) : (sharpGraph t).degree u = t := by
  let R : Finset (Fin (2 * t + 4)) :=
    Finset.univ.filter fun v : Fin (2 * t + 4) => 2 ≤ v.1 ∧ v.1 < t + 2
  have hset : (sharpGraph t).neighborFinset u = (insert 0 R).erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and, sharpGraph_adj_cliqueA_iff hu1 hu2,
      Fin.ext_iff, Fin.val_zero, R]
    omega
  have huS : u ∈ insert (0 : Fin (2 * t + 4)) R := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, R]
    right; omega
  have h0n : (0 : Fin (2 * t + 4)) ∉ R := by simp [R]
  rw [← (sharpGraph t).card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem huS,
    Finset.card_insert_of_notMem h0n, card_filter_range_fin _ 2 (t + 2) (by omega) (by omega)]
  omega

private lemma sharpGraph_degree_cliqueB {t : ℕ} {u : Fin (2 * t + 4)}
    (hu : t + 3 ≤ u.1) : (sharpGraph t).degree u = t + 1 := by
  let S : Finset (Fin (2 * t + 4)) :=
    Finset.univ.filter fun v : Fin (2 * t + 4) => t + 2 ≤ v.1 ∧ v.1 < 2 * t + 4
  have hset : (sharpGraph t).neighborFinset u = S.erase u := by
    ext v
    have hv := v.isLt
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, sharpGraph_adj_cliqueB_iff hu, S]
    omega
  have huS : u ∈ S := by
    have := u.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    omega
  rw [← (sharpGraph t).card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem huS,
    card_filter_range_fin _ (t + 2) (2 * t + 4) (by omega) le_rfl]
  omega

theorem sharpGraph_sigma {t : ℕ} (ht : 1 ≤ t) : secondSmallestDegree (sharpGraph t) = t := by
  have : Nontrivial (Fin (2 * t + 4)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine secondSmallestDegree_eq_of_counts (sharpGraph t) (d := t) ?_ ?_
  · have hsub : (Finset.univ.filter fun v : Fin (2 * t + 4) => (sharpGraph t).degree v < t) ⊆ {1} := by
      intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_singleton, Fin.ext_iff]
      by_contra hv1
      have hv1' : v.1 ≠ 1 := hv1
      have hge : t ≤ (sharpGraph t).degree v := by
        by_cases hv0 : v.1 = 0
        · rw [show v = 0 from Fin.ext hv0, sharpGraph_degree_0]; omega
        · by_cases hvA : v.1 ≤ t + 1
          · rw [sharpGraph_degree_cliqueA (by omega) hvA]
          · by_cases hvb : v.1 = t + 2
            · rw [show v = ⟨t + 2, by omega⟩ from Fin.ext hvb, sharpGraph_degree_bridge]; omega
            · rw [sharpGraph_degree_cliqueB (by omega)]; omega
      omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · have hv1 : (1 : Fin (2 * t + 4)) ∈
        Finset.univ.filter fun v : Fin (2 * t + 4) => (sharpGraph t).degree v ≤ t := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sharpGraph_degree_1]
      exact ht
    have hv2 : (⟨2, by omega⟩ : Fin (2 * t + 4)) ∈
        Finset.univ.filter fun v : Fin (2 * t + 4) => (sharpGraph t).degree v ≤ t := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sharpGraph_degree_cliqueA (by dsimp only; omega) (by dsimp only; omega)]
    have hne : (1 : Fin (2 * t + 4)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    exact Finset.one_lt_card.mpr ⟨_, hv1, _, hv2, hne⟩

private lemma sharpGraph_dist_0 {t : ℕ} (ht : 1 ≤ t) (v : Fin (2 * t + 4)) :
    (sharpGraph t).dist 0 v = if v.1 = 0 then 0 else if v.1 ≤ t + 2 then 1 else 2 := by
  have hconn := sharpGraph_connected ht
  split_ifs with hv0 hv1
  · rw [show v = 0 from Fin.ext hv0, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((sharpGraph_adj_0_iff v).mpr ⟨by omega, hv1⟩)
  · have hle2 : (sharpGraph t).dist 0 v ≤ 2 := by
      have h0b : (sharpGraph t).Adj 0 ⟨t + 2, by omega⟩ :=
        (sharpGraph_adj_0_iff _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hbv : (sharpGraph t).Adj ⟨t + 2, by omega⟩ v :=
        (sharpGraph_adj_bridge_iff v).mpr (Or.inr (by omega))
      simpa using SimpleGraph.dist_le (Walk.cons h0b (Walk.cons hbv .nil))
    have hne0 : (sharpGraph t).dist 0 v ≠ 0 := by
      have h0 : (0 : Fin (2 * t + 4)).1 = 0 := rfl
      simp only [ne_eq, hconn.dist_eq_zero_iff, Fin.ext_iff, h0]
      omega
    have hne1 : (sharpGraph t).dist 0 v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj, sharpGraph_adj_0_iff]
      omega
    omega

private lemma sharpGraph_dist_1 {t : ℕ} (ht : 1 ≤ t) (v : Fin (2 * t + 4)) :
    (sharpGraph t).dist 1 v =
      if v.1 = 1 then 0 else if v.1 = 0 then 1 else if v.1 ≤ t + 2 then 2 else 3 := by
  have hconn := sharpGraph_connected ht
  have h10 : (sharpGraph t).Adj 1 0 := (sharpGraph_adj_1_iff 0).mpr rfl
  have htri : (sharpGraph t).dist 1 v ≤ 1 + (sharpGraph t).dist 0 v := by
    simpa [SimpleGraph.dist_eq_one_iff_adj.mpr h10] using
      hconn.dist_triangle (u := 1) (v := 0) (w := v)
  have hlhs : ∀ p : (sharpGraph t).Walk 1 v, v.1 ≠ 1 →
      (sharpGraph t).dist 0 v + 1 ≤ p.length := by
    intro p hv1
    cases p with
    | nil => exact (hv1 rfl).elim
    | @cons _ w _ h1w q =>
        rw [sharpGraph_adj_1_iff] at h1w
        have hw0 : w = 0 := Fin.ext h1w
        subst hw0
        have hq := SimpleGraph.dist_le q
        simp only [Walk.length_cons]
        omega
  split_ifs with hv1 hv0 hv2
  · rw [show v = 1 from Fin.ext hv1, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (by rw [sharpGraph_adj_1_iff]; exact hv0)
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 v
    have hge := hlhs p hv1
    have hd0 := sharpGraph_dist_0 ht v
    have hv0' : v.1 ≠ 0 := hv0
    simp only [hv0', ↓reduceIte, hv2] at hd0
    omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 v
    have hge := hlhs p hv1
    have hd0 := sharpGraph_dist_0 ht v
    have hv0' : v.1 ≠ 0 := hv0
    simp only [hv0', ↓reduceIte, hv2] at hd0
    omega

private lemma sharpGraph_dist_bridge {t : ℕ} (ht : 1 ≤ t) (v : Fin (2 * t + 4)) :
    (sharpGraph t).dist ⟨t + 2, by omega⟩ v =
      if v.1 = t + 2 then 0 else if v.1 = 0 ∨ t + 3 ≤ v.1 then 1 else 2 := by
  have hconn := sharpGraph_connected ht
  let b : Fin (2 * t + 4) := ⟨t + 2, by omega⟩
  change (sharpGraph t).dist b v = _
  split_ifs with hvb hvb_adj
  · rw [show v = b from Fin.ext hvb, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((sharpGraph_adj_bridge_iff v).mpr hvb_adj)
  · have hle2 : (sharpGraph t).dist b v ≤ 2 := by
      have hb0 : (sharpGraph t).Adj b 0 := (sharpGraph_adj_bridge_iff 0).mpr (Or.inl rfl)
      have h0v : (sharpGraph t).Adj 0 v := (sharpGraph_adj_0_iff v).mpr (by omega)
      simpa using SimpleGraph.dist_le (Walk.cons hb0 (Walk.cons h0v .nil))
    have hne0 : (sharpGraph t).dist b v ≠ 0 := by
      simp only [ne_eq, hconn.dist_eq_zero_iff, Fin.ext_iff, b]
      omega
    have hne1 : (sharpGraph t).dist b v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj, sharpGraph_adj_bridge_iff, b]
      exact hvb_adj
    omega

private lemma sharpGraph_dist_cliqueA {t : ℕ} (ht : 1 ≤ t) {u : Fin (2 * t + 4)}
    (hu1 : 2 ≤ u.1) (hu2 : u.1 ≤ t + 1) (v : Fin (2 * t + 4)) :
    (sharpGraph t).dist u v =
      if v = u then 0 else if v.1 = 0 ∨ (2 ≤ v.1 ∧ v.1 ≤ t + 1) then 1
      else if v.1 = 1 ∨ v.1 = t + 2 then 2 else 3 := by
  have hconn := sharpGraph_connected ht
  have hu0 : (sharpGraph t).Adj u 0 := (sharpGraph_adj_cliqueA_iff hu1 hu2 0).mpr
    ⟨fun h => by simp [Fin.ext_iff] at h; omega, Or.inl rfl⟩
  split_ifs with hvu hv1 hv2
  · rw [hvu, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((sharpGraph_adj_cliqueA_iff hu1 hu2 v).mpr ⟨hvu, hv1⟩)
  · have hle2 : (sharpGraph t).dist u v ≤ 2 := by
      have h0v : (sharpGraph t).Adj 0 v := (sharpGraph_adj_0_iff v).mpr (by omega)
      simpa using SimpleGraph.dist_le (Walk.cons hu0 (Walk.cons h0v .nil))
    have hne0 : (sharpGraph t).dist u v ≠ 0 := by
      simp only [ne_eq, hconn.dist_eq_zero_iff]; exact fun h => hvu h.symm
    have hne1 : (sharpGraph t).dist u v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj, sharpGraph_adj_cliqueA_iff hu1 hu2]
      intro h; exact hv1 h.2
    omega
  · have hle3 : (sharpGraph t).dist u v ≤ 3 := by
      have h0b : (sharpGraph t).Adj 0 ⟨t + 2, by omega⟩ :=
        (sharpGraph_adj_0_iff _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hbv : (sharpGraph t).Adj ⟨t + 2, by omega⟩ v :=
        (sharpGraph_adj_bridge_iff v).mpr (Or.inr (by omega))
      simpa using SimpleGraph.dist_le (Walk.cons hu0 (Walk.cons h0b (Walk.cons hbv .nil)))
    have hv_gt : t + 3 ≤ v.1 := by omega
    have hge3 : 3 ≤ (sharpGraph t).dist u v := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      suffices h3 : 3 ≤ p.length by omega
      cases p with
      | nil => exact (hvu rfl).elim
      | @cons _ w₁ _ huw₁ q₁ =>
          rw [sharpGraph_adj_cliqueA_iff hu1 hu2] at huw₁
          cases q₁ with
          | nil => exfalso; omega
          | @cons _ w₂ _ hw₁w₂ q₂ =>
              cases q₂ with
              | nil =>
                  have hw₁_le : w₁.1 = 0 ∨ (2 ≤ w₁.1 ∧ w₁.1 ≤ t + 1) := huw₁.2
                  exfalso
                  rcases hw₁_le with hw0 | ⟨hwA1, hwA2⟩
                  · have hw1_eq : w₁ = 0 := Fin.ext hw0
                    rw [hw1_eq] at hw₁w₂
                    have h0v := (sharpGraph_adj_0_iff v).mp hw₁w₂
                    omega
                  · have hAv := (sharpGraph_adj_cliqueA_iff hwA1 hwA2 v).mp hw₁w₂
                    omega
              | cons _ _ => simp [Walk.length_cons]
    omega

private lemma sharpGraph_dist_cliqueB {t : ℕ} (ht : 1 ≤ t) {u : Fin (2 * t + 4)}
    (hu : t + 3 ≤ u.1) (v : Fin (2 * t + 4)) :
    (sharpGraph t).dist u v =
      if v = u then 0 else if t + 2 ≤ v.1 then 1 else if v.1 = 0 then 2 else 3 := by
  have hconn := sharpGraph_connected ht
  let b : Fin (2 * t + 4) := ⟨t + 2, by omega⟩
  have hub : (sharpGraph t).Adj u b := (sharpGraph_adj_cliqueB_iff hu b).mpr
    ⟨fun h => by simp [b, Fin.ext_iff] at h; omega, by simp [b]⟩
  have hb0 : (sharpGraph t).Adj b 0 := (sharpGraph_adj_bridge_iff 0).mpr (Or.inl rfl)
  split_ifs with hvu hv1 hv0
  · rw [hvu, SimpleGraph.dist_self]
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((sharpGraph_adj_cliqueB_iff hu v).mpr ⟨hvu, hv1⟩)
  · have hle2 : (sharpGraph t).dist u v ≤ 2 := by
      rw [show v = 0 from Fin.ext hv0]
      simpa using SimpleGraph.dist_le (Walk.cons hub (Walk.cons hb0 .nil))
    have hne0 : (sharpGraph t).dist u v ≠ 0 := by
      simp only [ne_eq, hconn.dist_eq_zero_iff]; exact fun h => hvu h.symm
    have hne1 : (sharpGraph t).dist u v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj, sharpGraph_adj_cliqueB_iff hu]
      intro h; exact hv1 h.2
    omega
  · have hle3 : (sharpGraph t).dist u v ≤ 3 := by
      have h0v : (sharpGraph t).Adj 0 v := (sharpGraph_adj_0_iff v).mpr (by omega)
      simpa using SimpleGraph.dist_le (Walk.cons hub (Walk.cons hb0 (Walk.cons h0v .nil)))
    have hge3 : 3 ≤ (sharpGraph t).dist u v := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      suffices h3 : 3 ≤ p.length by omega
      cases p with
      | nil => exact (hvu rfl).elim
      | @cons _ w₁ _ huw₁ q₁ =>
          rw [sharpGraph_adj_cliqueB_iff hu] at huw₁
          cases q₁ with
          | nil => exfalso; omega
          | @cons _ w₂ _ hw₁w₂ q₂ =>
              cases q₂ with
              | nil =>
                  exfalso
                  by_cases hw₁b : w₁.1 = t + 2
                  · have hw1_eq : w₁ = ⟨t + 2, by omega⟩ := Fin.ext hw₁b
                    rw [hw1_eq] at hw₁w₂
                    have hbv := (sharpGraph_adj_bridge_iff v).mp hw₁w₂
                    omega
                  · have hBv := (sharpGraph_adj_cliqueB_iff (by omega) v).mp hw₁w₂
                    omega
              | cons _ _ => simp [Walk.length_cons]
    omega

theorem sharpGraph_distEven_max {t : ℕ} (ht : 1 ≤ t) :
    (Finset.univ.image (distEven (sharpGraph t))).max'
      (Finset.Nonempty.image Finset.univ_nonempty _) = t + 2 := by
  classical
  have hde0 : distEven (sharpGraph t) 0 = t + 2 := by
    unfold distEven
    let R : Finset (Fin (2 * t + 4)) :=
      Finset.univ.filter fun v : Fin (2 * t + 4) => t + 3 ≤ v.1 ∧ v.1 < 2 * t + 4
    have hfilt : (Finset.univ.filter fun v : Fin (2 * t + 4) => Even ((sharpGraph t).dist 0 v)) =
        insert 0 R := by
      ext v
      have hv := v.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        sharpGraph_dist_0 ht v, Fin.ext_iff, Fin.val_zero, R]
      split_ifs with hv0 hv1
      · simp [hv0]
      · simp [Nat.not_even_one, hv0]; omega
      · simp [show Even 2 from ⟨1, rfl⟩]; omega
    have h0n : (0 : Fin (2 * t + 4)) ∉ R := by simp [R]
    rw [hfilt, Finset.card_insert_of_notMem h0n,
      card_filter_range_fin _ (t + 3) (2 * t + 4) (by omega) le_rfl]
    omega
  have hle : ∀ u : Fin (2 * t + 4), distEven (sharpGraph t) u ≤ t + 2 := by
    intro u
    by_cases hu0 : u.1 = 0
    · rw [show u = 0 from Fin.ext hu0, hde0]
    · by_cases hu1 : u.1 = 1
      · rw [show u = 1 from Fin.ext hu1]
        unfold distEven
        let R : Finset (Fin (2 * t + 4)) :=
          Finset.univ.filter fun v : Fin (2 * t + 4) => 2 ≤ v.1 ∧ v.1 < t + 3
        have hsub : (Finset.univ.filter fun v : Fin (2 * t + 4) => Even ((sharpGraph t).dist 1 v)) ⊆
            insert 1 R := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sharpGraph_dist_1 ht v] at hv
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, Fin.val_one, R]
          split_ifs at hv with hv1 hv0 hv2
          · exact Or.inl hv1
          · exact (Nat.not_even_one hv).elim
          · exact Or.inr ⟨by omega, by omega⟩
          · exact ((by decide : ¬ Even 3) hv).elim
        have h1n : (1 : Fin (2 * t + 4)) ∉ R := by simp [R]
        calc
          _ ≤ (insert (1 : Fin (2 * t + 4)) R).card := Finset.card_le_card hsub
          _ = R.card + 1 := Finset.card_insert_of_notMem h1n
          _ = t + 2 := by rw [card_filter_range_fin _ 2 (t + 3) (by omega) (by omega)]; omega
      · by_cases huA : u.1 ≤ t + 1
        · unfold distEven
          have hsub : (Finset.univ.filter fun v : Fin (2 * t + 4) => Even ((sharpGraph t).dist u v)) ⊆
              {u, 1, ⟨t + 2, by omega⟩} := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              sharpGraph_dist_cliqueA ht (by omega) huA v] at hv
            simp only [Finset.mem_insert, Finset.mem_singleton]
            split_ifs at hv with hvu hv1 hv2
            · exact Or.inl hvu
            · exact (Nat.not_even_one hv).elim
            · rcases hv2 with hv1' | hvb'
              · right; left; exact Fin.ext hv1'
              · right; right; exact Fin.ext hvb'
            · exact ((by decide : ¬ Even 3) hv).elim
          calc
            _ ≤ ({u, (1 : Fin (2 * t + 4)), ⟨t + 2, by omega⟩} : Finset _).card :=
              Finset.card_le_card hsub
            _ ≤ 3 := by
              refine le_trans (Finset.card_insert_le _ _) ?_
              refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
              simp
            _ ≤ t + 2 := by omega
        · by_cases hub : u.1 = t + 2
          · rw [show u = ⟨t + 2, by omega⟩ from Fin.ext hub]
            unfold distEven
            let R : Finset (Fin (2 * t + 4)) :=
              Finset.univ.filter fun v : Fin (2 * t + 4) => 1 ≤ v.1 ∧ v.1 < t + 2
            have hsub : (Finset.univ.filter fun v : Fin (2 * t + 4) =>
                Even ((sharpGraph t).dist ⟨t + 2, by omega⟩ v)) ⊆
                insert ⟨t + 2, by omega⟩ R := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, sharpGraph_dist_bridge ht v] at hv
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, R]
              split_ifs at hv with hvb hbadj
              · exact Or.inl hvb
              · exact (Nat.not_even_one hv).elim
              · exact Or.inr ⟨by omega, by omega⟩
            have hbn : (⟨t + 2, by omega⟩ : Fin (2 * t + 4)) ∉ R := by simp [R]
            calc
              _ ≤ (insert (⟨t + 2, by omega⟩ : Fin (2 * t + 4)) R).card := Finset.card_le_card hsub
              _ = R.card + 1 := Finset.card_insert_of_notMem hbn
              _ = t + 2 := by rw [card_filter_range_fin _ 1 (t + 2) (by omega) (by omega)]; omega
          · unfold distEven
            have hsub : (Finset.univ.filter fun v : Fin (2 * t + 4) => Even ((sharpGraph t).dist u v)) ⊆
                {u, 0} := by
              intro v hv
              have hdv := sharpGraph_dist_cliqueB ht (u := u) (by omega) v
              have hev : Even ((sharpGraph t).dist u v) := (Finset.mem_filter.mp hv).2
              rw [hdv] at hev
              rw [Finset.mem_insert, Finset.mem_singleton]
              by_cases hvu : v = u
              · exact Or.inl hvu
              · by_cases hv1 : t + 2 ≤ v.1
                · simp only [hvu, hv1, ↓reduceIte] at hev
                  exact (Nat.not_even_one hev).elim
                · by_cases hv0 : v.1 = 0
                  · exact Or.inr (Fin.ext hv0)
                  · simp only [hvu, hv1, hv0, ↓reduceIte] at hev
                    exact ((by decide : ¬ Even 3) hev).elim
            calc
              _ ≤ ({u, (0 : Fin (2 * t + 4))} : Finset _).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
              _ ≤ t + 2 := by omega
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    exact hle u
  · rw [← hde0]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))

theorem sharpGraph_ediam {t : ℕ} (ht : 1 ≤ t) : (sharpGraph t).ediam = 3 := by
  have hconn := sharpGraph_connected ht
  have hdist_le3 : ∀ u v : Fin (2 * t + 4), (sharpGraph t).dist u v ≤ 3 := by
    intro u v
    by_cases hu0 : u.1 = 0
    · rw [show u = 0 from Fin.ext hu0, sharpGraph_dist_0 ht v]; split_ifs <;> omega
    · by_cases hu1 : u.1 = 1
      · rw [show u = 1 from Fin.ext hu1, sharpGraph_dist_1 ht v]; split_ifs <;> omega
      · by_cases huA : u.1 ≤ t + 1
        · rw [sharpGraph_dist_cliqueA ht (by omega) huA v]; split_ifs <;> omega
        · by_cases hub : u.1 = t + 2
          · rw [show u = ⟨t + 2, by omega⟩ from Fin.ext hub, sharpGraph_dist_bridge ht v]
            split_ifs <;> omega
          · rw [sharpGraph_dist_cliqueB ht (by omega) v]; split_ifs <;> omega
  have hle3 : (sharpGraph t).ediam ≤ 3 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hdist_le3 u v)
  have hge3 : (3 : ℕ∞) ≤ (sharpGraph t).ediam := by
    have h3 : (sharpGraph t).dist 1 ⟨t + 3, by omega⟩ = 3 := by
      rw [sharpGraph_dist_1 ht ⟨t + 3, by omega⟩]
      have h1 : t + 3 ≠ 1 := by omega
      have h0 : t + 3 ≠ 0 := by omega
      have h2 : ¬ (t + 3 ≤ t + 2) := by omega
      simp [h1, h2]
    calc
      (3 : ℕ∞) = ((sharpGraph t).dist 1 ⟨t + 3, by omega⟩ : ℕ∞) := by rw [h3]; rfl
      _ = (sharpGraph t).edist 1 ⟨t + 3, by omega⟩ := (hconn 1 _).coe_dist_eq_edist
      _ ≤ (sharpGraph t).ediam := SimpleGraph.edist_le_ediam
  exact le_antisymm hle3 hge3

theorem sharpGraph_not_traceable {t : ℕ} (ht : 1 ≤ t) :
    ¬ ∃ a b : Fin (2 * t + 4), ∃ p : (sharpGraph t).Walk a b, p.IsHamiltonian := by
  let H := (sharpGraph t).induce {v : Fin (2 * t + 4) | v ≠ 0}
  let x₁ : {v : Fin (2 * t + 4) // v ≠ 0} := ⟨1, by simp⟩
  let x₂ : {v : Fin (2 * t + 4) // v ≠ 0} := ⟨⟨2, by omega⟩, by simp [Fin.ext_iff]⟩
  let x₃ : {v : Fin (2 * t + 4) // v ≠ 0} := ⟨⟨t + 2, by omega⟩, by simp [Fin.ext_iff]⟩
  have hcomp : ∀ u v : {v : Fin (2 * t + 4) // v ≠ 0}, H.Reachable u v →
      (u.1.1 = 1 ↔ v.1.1 = 1) ∧ (u.1.1 ≤ t + 1 ↔ v.1.1 ≤ t + 1) := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact ⟨Iff.rfl, Iff.rfl⟩
    | @cons u' z _ huz _ ih =>
        have hstep : (u'.1.1 = 1 ↔ z.1.1 = 1) ∧ (u'.1.1 ≤ t + 1 ↔ z.1.1 ≤ t + 1) := by
          have hadj : (sharpGraph t).Adj u'.1 z.1 := huz
          have hu0 : u'.1.1 ≠ 0 := fun h0 => u'.2 (Fin.ext h0)
          have hz0 : z.1.1 ≠ 0 := fun h0 => z.2 (Fin.ext h0)
          simp only [sharpGraph, sharpRel] at hadj
          omega
        exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
  refine not_traceable_of_three_components (sharpGraph t) 0 x₁ x₂ x₃ ?_ ?_ ?_
  · intro heq
    have hc := (hcomp x₁ x₂ (ConnectedComponent.eq.mp heq)).1
    simp [x₁, x₂] at hc
  · intro heq
    have hc := (hcomp x₁ x₃ (ConnectedComponent.eq.mp heq)).1
    simp [x₁, x₃] at hc
  · intro heq
    have hc := (hcomp x₂ x₃ (ConnectedComponent.eq.mp heq)).2
    simp [x₂, x₃] at hc; omega

theorem conjecture189_sharp_diam3_family (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin (2 * t + 4))) (_ : DecidableRel G.Adj),
      G.Connected ∧
      secondSmallestDegree G = t ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨(0 : Fin (2 * t + 4)), Finset.mem_univ _⟩ _) = 2 + secondSmallestDegree G ∧
      G.ediam = 3 ∧
      ¬ ∃ a b : Fin (2 * t + 4), ∃ p : G.Walk a b, p.IsHamiltonian :=
  ⟨sharpGraph t, inferInstance, sharpGraph_connected ht, sharpGraph_sigma ht,
    by rw [sharpGraph_distEven_max ht, sharpGraph_sigma ht]; omega,
    sharpGraph_ediam ht, sharpGraph_not_traceable ht⟩

end SharpDiam3Family

section SuperDiracObstruction

def baseAdjBool (i j : Fin 10) : Bool :=
  (i.1 == 0 && (j.1 == 3 || j.1 == 5 || j.1 == 6 || j.1 == 7 || j.1 == 8 || j.1 == 9)) ||
  (j.1 == 0 && (i.1 == 3 || i.1 == 5 || i.1 == 6 || i.1 == 7 || i.1 == 8 || i.1 == 9)) ||
  (i.1 == 1 && (j.1 == 4 || j.1 == 6 || j.1 == 9)) ||
  (j.1 == 1 && (i.1 == 4 || i.1 == 6 || i.1 == 9)) ||
  (i.1 == 2 && (j.1 == 4 || j.1 == 6 || j.1 == 9)) ||
  (j.1 == 2 && (i.1 == 4 || i.1 == 6 || i.1 == 9)) ||
  (i.1 == 3 && (j.1 == 5 || j.1 == 8)) || (j.1 == 3 && (i.1 == 5 || i.1 == 8)) ||
  (i.1 == 4 && (j.1 == 6 || j.1 == 9)) || (j.1 == 4 && (i.1 == 6 || i.1 == 9)) ||
  (i.1 == 5 && (j.1 == 7 || j.1 == 8)) || (j.1 == 5 && (i.1 == 7 || i.1 == 8)) ||
  (i.1 == 6 && (j.1 == 8 || j.1 == 9)) || (j.1 == 6 && (i.1 == 8 || i.1 == 9)) ||
  (i.1 == 7 && j.1 == 8) || (j.1 == 7 && i.1 == 8) ||
  (i.1 == 8 && j.1 == 9) || (j.1 == 8 && i.1 == 9)

private lemma baseAdjBool_symm : ∀ i j : Fin 10, baseAdjBool i j = baseAdjBool j i := by
  decide

private lemma baseAdjBool_irrefl : ∀ i : Fin 10, baseAdjBool i i = false := by
  decide

def baseGraph10 : SimpleGraph (Fin 10) where
  Adj i j := baseAdjBool i j = true
  symm := ⟨fun _ _ h => by rw [baseAdjBool_symm]; exact h⟩
  loopless := ⟨fun i h => by simp [baseAdjBool_irrefl] at h⟩

instance : DecidableRel baseGraph10.Adj :=
  fun i j => inferInstanceAs (Decidable (baseAdjBool i j = true))

private lemma baseGraph10_adj_iff (i j : Fin 10) : baseGraph10.Adj i j ↔ baseAdjBool i j = true :=
  Iff.rfl

def superBlowup (t : ℕ) : SimpleGraph (Fin 10 × Fin t) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ baseGraph10.Adj u.1 v.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t : ℕ) : DecidableRel (superBlowup t).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ baseGraph10.Adj u.1 v.1)))

private lemma superBlowup_adj_iff {t : ℕ} (u v : Fin 10 × Fin t) :
    (superBlowup t).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ baseAdjBool u.1 v.1 = true) := by
  simp only [superBlowup, baseGraph10]

def baseDist (i j : Fin 10) : ℕ :=
  if i = j then 0
  else if baseAdjBool i j then 1
  else if (List.finRange 10).any (fun k : Fin 10 => baseAdjBool i k && baseAdjBool k j) then 2
  else 3

private lemma baseDist_diam3 : ∀ i j : Fin 10,
    baseDist i j = 0 ∧ i = j ∨
    baseDist i j = 1 ∧ baseAdjBool i j = true ∨
    baseDist i j = 2 ∧ (∃ k : Fin 10, baseAdjBool i k = true ∧ baseAdjBool k j = true) ∨
    baseDist i j = 3 ∧ (∃ k l : Fin 10, baseAdjBool i k = true ∧ baseAdjBool k l = true ∧ baseAdjBool l j = true) := by
  decide

private lemma baseDist_lower : ∀ i j k : Fin 10,
    baseAdjBool i k = true → baseDist k j + 1 ≥ baseDist i j := by
  decide

private lemma baseAdjBool_card_ge3 :
    ∀ i : Fin 10, 3 ≤ (Finset.univ.filter fun j : Fin 10 => baseAdjBool i j = true).card := by
  decide

private lemma baseAdjBool_card_eq3_ge2 :
    2 ≤ (Finset.univ.filter fun i : Fin 10 =>
      (Finset.univ.filter fun j : Fin 10 => baseAdjBool i j = true).card ≤ 3).card := by
  decide

private lemma baseDist_even_le4 :
    ∀ i : Fin 10, (Finset.univ.filter fun j : Fin 10 => baseDist i j % 2 = 0).card ≤ 4 := by
  decide

private lemma baseDist_le_walk_length {t : ℕ} :
    ∀ {u v : Fin 10 × Fin t} (p : (superBlowup t).Walk u v),
      baseDist u.1 v.1 ≤ p.length
  | u, _, .nil => by simp [baseDist]
  | u, v, .cons (v := w) huw q => by
      have ih := baseDist_le_walk_length q
      rcases (superBlowup_adj_iff u w).mp huw |>.2 with hsame | hadj
      · rw [hsame]
        simp only [Walk.length_cons]
        omega
      · have hlow := baseDist_lower u.1 v.1 w.1 hadj
        simp only [Walk.length_cons]
        omega

private lemma superBlowup_connected {t : ℕ} (ht : 1 ≤ t) :
    (superBlowup t).Connected := by
  have : Nonempty (Fin 10 × Fin t) := ⟨(0, ⟨0, ht⟩)⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact .refl _
  by_cases h1 : u.1 = v.1
  · exact SimpleGraph.Adj.reachable ((superBlowup_adj_iff u v).mpr ⟨huv, Or.inl h1⟩)
  rcases baseDist_diam3 u.1 v.1 with ⟨_, hsame⟩ | ⟨_, hadj⟩ | ⟨_, k, hik, hkj⟩ | ⟨_, k, l, hik, hkl, hlj⟩
  · exact (h1 hsame).elim
  · exact SimpleGraph.Adj.reachable ((superBlowup_adj_iff u v).mpr ⟨huv, Or.inr hadj⟩)
  · let wk : Fin 10 × Fin t := (k, ⟨0, ht⟩)
    have hne1 : u ≠ wk := fun h => by
      have heq := congrArg Prod.fst h
      simp only [wk] at heq
      rw [heq] at hik
      simp [baseAdjBool_irrefl] at hik
    have hne2 : wk ≠ v := fun h => by
      have heq := congrArg Prod.fst h
      simp only [wk] at heq
      rw [← heq] at hkj
      simp [baseAdjBool_irrefl] at hkj
    exact (SimpleGraph.Adj.reachable ((superBlowup_adj_iff u wk).mpr ⟨hne1, Or.inr hik⟩)).trans
      (SimpleGraph.Adj.reachable ((superBlowup_adj_iff wk v).mpr ⟨hne2, Or.inr hkj⟩))
  · let wk : Fin 10 × Fin t := (k, ⟨0, ht⟩)
    let wl : Fin 10 × Fin t := (l, ⟨0, ht⟩)
    have hne1 : u ≠ wk := fun h => by
      have heq := congrArg Prod.fst h; simp only [wk] at heq
      rw [heq] at hik; simp [baseAdjBool_irrefl] at hik
    have hne2 : wk ≠ wl := fun h => by
      have heq := congrArg Prod.fst h; simp only [wk, wl] at heq
      rw [heq] at hkl; simp [baseAdjBool_irrefl] at hkl
    have hne3 : wl ≠ v := fun h => by
      have heq := congrArg Prod.fst h; simp only [wl] at heq
      rw [← heq] at hlj; simp [baseAdjBool_irrefl] at hlj
    exact (SimpleGraph.Adj.reachable ((superBlowup_adj_iff u wk).mpr ⟨hne1, Or.inr hik⟩)).trans
      ((SimpleGraph.Adj.reachable ((superBlowup_adj_iff wk wl).mpr ⟨hne2, Or.inr hkl⟩)).trans
        (SimpleGraph.Adj.reachable ((superBlowup_adj_iff wl v).mpr ⟨hne3, Or.inr hlj⟩)))

private lemma superBlowup_dist_of_fst_ne {t : ℕ} (ht : 1 ≤ t)
    {u v : Fin 10 × Fin t} (hne : u.1 ≠ v.1) :
    (superBlowup t).dist u v = baseDist u.1 v.1 := by
  have hconn := superBlowup_connected ht
  have hlow : baseDist u.1 v.1 ≤ (superBlowup t).dist u v := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]
    exact baseDist_le_walk_length p
  have huv : u ≠ v := fun h => hne (congrArg Prod.fst h)
  have hup : (superBlowup t).dist u v ≤ baseDist u.1 v.1 := by
    rcases baseDist_diam3 u.1 v.1 with ⟨_, hsame⟩ | ⟨hd, hadj⟩ | ⟨hd, k, hik, hkj⟩ | ⟨hd, k, l, hik, hkl, hlj⟩
    · exact (hne hsame).elim
    · rw [hd]
      exact SimpleGraph.dist_le (Walk.cons ((superBlowup_adj_iff u v).mpr ⟨huv, Or.inr hadj⟩) .nil)
    · rw [hd]
      let wk : Fin 10 × Fin t := (k, ⟨0, ht⟩)
      have hne1 : u ≠ wk := fun h => by
        have heq := congrArg Prod.fst h; simp only [wk] at heq
        rw [heq] at hik; simp [baseAdjBool_irrefl] at hik
      have hne2 : wk ≠ v := fun h => by
        have heq := congrArg Prod.fst h; simp only [wk] at heq
        rw [← heq] at hkj; simp [baseAdjBool_irrefl] at hkj
      simpa using SimpleGraph.dist_le (Walk.cons ((superBlowup_adj_iff u wk).mpr ⟨hne1, Or.inr hik⟩)
        (Walk.cons ((superBlowup_adj_iff wk v).mpr ⟨hne2, Or.inr hkj⟩) .nil))
    · rw [hd]
      let wk : Fin 10 × Fin t := (k, ⟨0, ht⟩)
      let wl : Fin 10 × Fin t := (l, ⟨0, ht⟩)
      have hne1 : u ≠ wk := fun h => by
        have heq := congrArg Prod.fst h; simp only [wk] at heq
        rw [heq] at hik; simp [baseAdjBool_irrefl] at hik
      have hne2 : wk ≠ wl := fun h => by
        have heq := congrArg Prod.fst h; simp only [wk, wl] at heq
        rw [heq] at hkl; simp [baseAdjBool_irrefl] at hkl
      have hne3 : wl ≠ v := fun h => by
        have heq := congrArg Prod.fst h; simp only [wl] at heq
        rw [← heq] at hlj; simp [baseAdjBool_irrefl] at hlj
      simpa using SimpleGraph.dist_le
        (Walk.cons ((superBlowup_adj_iff u wk).mpr ⟨hne1, Or.inr hik⟩)
          (Walk.cons ((superBlowup_adj_iff wk wl).mpr ⟨hne2, Or.inr hkl⟩)
            (Walk.cons ((superBlowup_adj_iff wl v).mpr ⟨hne3, Or.inr hlj⟩) .nil)))
  omega

private lemma superBlowup_degree {t : ℕ} (u : Fin 10 × Fin t) :
    (superBlowup t).degree u =
      (t - 1) + (Finset.univ.filter fun j : Fin 10 => baseAdjBool u.1 j = true).card * t := by
  let S₁ : Finset (Fin 10 × Fin t) :=
    (Finset.univ.filter fun v : Fin 10 × Fin t => v.1 = u.1).erase u
  let S₂ : Finset (Fin 10 × Fin t) :=
    Finset.univ.filter fun v : Fin 10 × Fin t => baseAdjBool u.1 v.1 = true
  have hset : (superBlowup t).neighborFinset u = S₁ ∪ S₂ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, superBlowup_adj_iff, Finset.mem_union, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvu, hfst | hadj⟩
      · left; exact ⟨hvu.symm, hfst.symm⟩
      · right; exact hadj
    · rintro (⟨hvu, hfst⟩ | hadj)
      · exact ⟨hvu.symm, Or.inl hfst.symm⟩
      · refine ⟨fun he => ?_, Or.inr hadj⟩
        subst he
        simp [baseAdjBool_irrefl] at hadj
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hf := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₁).2).2
    have ha := (Finset.mem_filter.mp hv₂).2
    rw [hf] at ha
    simp [baseAdjBool_irrefl] at ha
  have hS₁_card : S₁.card = t - 1 := by
    let g : Fin t → Fin 10 × Fin t := fun y => (u.1, y)
    have hbij : Finset.univ.image g = Finset.univ.filter fun v : Fin 10 × Fin t => v.1 = u.1 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.ext_iff, g]
      constructor
      · rintro ⟨y, h, _⟩; exact h.symm
      · intro h; exact ⟨v.2, h.symm, rfl⟩
    have hcard_eq : (Finset.univ.filter fun v : Fin 10 × Fin t => v.1 = u.1).card = t := by
      rw [← hbij, Finset.card_image_of_injective _ (fun a b hab => by
        simp only [g, Prod.ext_iff] at hab; exact hab.2)]
      simp
    have hu_mem : u ∈ Finset.univ.filter fun v : Fin 10 × Fin t => v.1 = u.1 := by simp
    rw [Finset.card_erase_of_mem hu_mem, hcard_eq]
  have hS₂_card : S₂.card =
      (Finset.univ.filter fun j : Fin 10 => baseAdjBool u.1 j = true).card * t := by
    let N := Finset.univ.filter fun j : Fin 10 => baseAdjBool u.1 j = true
    have hprod : N ×ˢ (Finset.univ : Finset (Fin t)) = S₂ := by
      ext v
      simp [N, S₂]
    rw [← hprod, Finset.card_product, Finset.card_fin]
  rw [← (superBlowup t).card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdisj,
    hS₁_card, hS₂_card]

theorem conjecture189_super_dirac_obstruction (t : ℕ) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin 10 × Fin t)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      secondSmallestDegree G = 4 * t - 1 ∧
      (Finset.univ.image (distEven G)).max'
        (Finset.Nonempty.image ⟨(0, ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤ 1 + secondSmallestDegree G ∧
      Fintype.card (Fin 10 × Fin t) = 2 * secondSmallestDegree G + (2 * t + 2) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have : Nontrivial (Fin 10 × Fin t) := by
    refine ⟨⟨(0, ⟨0, ht⟩), (1, ⟨0, ht⟩), ?_⟩⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
  have hconn := superBlowup_connected ht
  have hsig : secondSmallestDegree (superBlowup t) = 4 * t - 1 := by
    refine secondSmallestDegree_eq_of_counts (superBlowup t) (d := 4 * t - 1) ?_ ?_
    · have hem : (Finset.univ.filter fun u : Fin 10 × Fin t =>
          (superBlowup t).degree u < 4 * t - 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hlt := (Finset.mem_filter.mp hu).2
        rw [superBlowup_degree u] at hlt
        have hge3 := baseAdjBool_card_ge3 u.1
        have hmul : 3 * t ≤ (Finset.univ.filter fun j : Fin 10 => baseAdjBool u.1 j = true).card * t :=
          Nat.mul_le_mul_right t hge3
        omega
      rw [hem]
      simp
    · obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp baseAdjBool_card_eq3_ge2
      let u₁ : Fin 10 × Fin t := (i₁, ⟨0, ht⟩)
      let u₂ : Fin 10 × Fin t := (i₂, ⟨0, ht⟩)
      have hu₁ : u₁ ∈ Finset.univ.filter fun u : Fin 10 × Fin t =>
          (superBlowup t).degree u ≤ 4 * t - 1 := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [superBlowup_degree u₁]
        have hle3 := (Finset.mem_filter.mp hi₁).2
        have hmul : (Finset.univ.filter fun j : Fin 10 => baseAdjBool i₁ j = true).card * t ≤ 3 * t :=
          Nat.mul_le_mul_right t hle3
        change (t - 1) + (Finset.univ.filter fun j : Fin 10 => baseAdjBool i₁ j = true).card * t ≤ 4 * t - 1
        omega
      have hu₂ : u₂ ∈ Finset.univ.filter fun u : Fin 10 × Fin t =>
          (superBlowup t).degree u ≤ 4 * t - 1 := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [superBlowup_degree u₂]
        have hle3 := (Finset.mem_filter.mp hi₂).2
        have hmul : (Finset.univ.filter fun j : Fin 10 => baseAdjBool i₂ j = true).card * t ≤ 3 * t :=
          Nat.mul_le_mul_right t hle3
        change (t - 1) + (Finset.univ.filter fun j : Fin 10 => baseAdjBool i₂ j = true).card * t ≤ 4 * t - 1
        omega
      have hu₁₂ : u₁ ≠ u₂ := fun h => hi₁₂ (congrArg Prod.fst h)
      exact Finset.one_lt_card.mpr ⟨_, hu₁, _, hu₂, hu₁₂⟩
  have hde_le : (Finset.univ.image (distEven (superBlowup t))).max'
      (Finset.Nonempty.image ⟨(0, ⟨0, ht⟩), Finset.mem_univ _⟩ _) ≤ 1 + secondSmallestDegree (superBlowup t) := by
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hsig]
    unfold distEven
    let E_cl : Finset (Fin 10) := (Finset.univ.filter fun j : Fin 10 => baseDist u.1 j % 2 = 0).erase u.1
    have hu_in : u.1 ∈ Finset.univ.filter fun j : Fin 10 => baseDist u.1 j % 2 = 0 := by
      simp [baseDist]
    have hE_cl_card : E_cl.card ≤ 3 := by
      have h4 := baseDist_even_le4 u.1
      have h1 := Finset.card_erase_add_one hu_in
      change E_cl.card + 1 = (Finset.univ.filter fun j : Fin 10 => baseDist u.1 j % 2 = 0).card at h1
      omega
    have hsub : (Finset.univ.filter fun v : Fin 10 × Fin t => Even ((superBlowup t).dist u v)) ⊆
        insert u (E_cl ×ˢ (Finset.univ : Finset (Fin t))) := by
      intro v hv
      have hev := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_insert, Finset.mem_product, Finset.mem_erase, Finset.mem_filter]
      by_cases huv : v = u
      · exact Or.inl huv
      · by_cases hfst : v.1 = u.1
        · exfalso
          have hadj : (superBlowup t).Adj u v := ⟨fun h => huv h.symm, Or.inl hfst.symm⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hev
          exact Nat.not_even_one hev
        · right
          refine ⟨⟨hfst, Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          rw [superBlowup_dist_of_fst_ne ht (Ne.symm hfst)] at hev
          exact Nat.even_iff.mp hev
    calc
      (Finset.univ.filter fun v : Fin 10 × Fin t => Even ((superBlowup t).dist u v)).card
          ≤ (insert u (E_cl ×ˢ (Finset.univ : Finset (Fin t)))).card := Finset.card_le_card hsub
      _ ≤ (E_cl ×ˢ (Finset.univ : Finset (Fin t))).card + 1 := Finset.card_insert_le _ _
      _ = E_cl.card * t + 1 := by rw [Finset.card_product, Finset.card_fin]
      _ ≤ 3 * t + 1 := by
        have := Nat.mul_le_mul_right t hE_cl_card
        omega
      _ ≤ 1 + (4 * t - 1) := by omega
  refine ⟨superBlowup t, inferInstance, hconn, hsig, hde_le, ?_⟩
  rw [hsig, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

end SuperDiracObstruction

end Wowii189
