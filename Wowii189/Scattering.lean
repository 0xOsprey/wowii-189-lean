module

public import Wowii189.ComponentBounds

/-!
# Universal Vertex-Cut and Scattering-Number Obstructions

Provides vertex-cut and scattering obstructions valid across general $\sigma(G)$ on branch
`feat/full-resolution`:

1. `not_cut_singleton_components_ge_card_add_one`: no vertex cut $S$ ($|S| = s \ge 1$) of a
   connected WOWII 189 graph with a vertex outside $S \cup X$ can have a set $X$ of $s + 1$
   singleton components whose vertices all have degree $\ge \sigma(G)$.
2. `cut_touch_deg_sum_bound`: if a vertex $v \in S$ touches $k \ge 2$ pairwise disjoint
   $S$-separated components $C_0, \dots, C_{k-1}$ at $u_i \in C_i$, then
   $$(k - 1) \sum_{i=0}^{k-1} (1 + \deg_{C_i}(u_i)) \le (2k - 1)\sigma(G).$$
3. `not_two_cut_four_components`: for all $\sigma(G) \ge 4$ and $\delta(G) \ge 2$, no $2$-cut
   has a vertex touching $4$ distinct components.
4. `not_three_cut_five_components_of_sigma_ge_five` and
   `not_three_cut_four_touch_of_sigma_ge_ten`: $3$-cut obstructions for $\sigma(G) \ge 5$
   and $\sigma(G) \ge 10$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section Scattering

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma mem_secondNeighbors_of_dist_eq_two
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected) {u v : α}
    (hd : G.dist u v = 2) : v ∈ secondNeighbors G u := by
  have hne : v ≠ u := by
    intro heq
    subst heq
    simp at hd
  have hnadj : ¬ G.Adj u v := by
    intro hadj
    have hd1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u v
  rw [hd] at hq
  match q with
  | .nil => simp at hq
  | .cons _ .nil => simp at hq
  | .cons h1 (.cons h2 .nil) =>
      exact mem_secondNeighbors.mpr ⟨hne, hnadj, _, h1, h2⟩
  | .cons _ (.cons _ (.cons _ _)) => simp at hq

private lemma degree_le_at_most_one_of_disjoint_reps [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (C : Fin k → Finset α) (hC_pair : ∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j))
    (u : Fin k → α) (hu_mem : ∀ i : Fin k, u i ∈ C i) :
    ∀ i j : Fin k, i ≠ j →
      G.degree (u i) < secondSmallestDegree G →
      secondSmallestDegree G ≤ G.degree (u j) := by
  classical
  intro i j hij hlt_i
  by_contra hlt_j
  have hne_u : u i ≠ u j := fun heq =>
    Finset.disjoint_left.mp (hC_pair i j hij) (hu_mem i) (heq ▸ hu_mem j)
  have hsub : ({u i, u j} : Finset α) ⊆
      Finset.univ.filter fun x : α => G.degree x < secondSmallestDegree G := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt_j⟩
  have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
  rw [Finset.card_pair hne_u] at hc
  omega

private lemma sum_ge_of_at_most_one_low {k a b σ : ℕ} (hk : 1 ≤ k) (hba : b ≤ a)
    {f g : Fin k → ℕ}
    (hlow : ∀ i j : Fin k, i ≠ j → g i < σ → σ ≤ g j)
    (ha : ∀ i : Fin k, σ ≤ g i → a ≤ f i)
    (hb : ∀ i : Fin k, b ≤ f i) :
    (k - 1) * a + b ≤ ∑ i : Fin k, f i := by
  classical
  by_cases hex : ∃ i₀ : Fin k, g i₀ < σ
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₀)]
    have hlow_erase : ∀ i ∈ Finset.univ.erase i₀, a ≤ f i := fun i hi =>
      ha i (hlow i₀ i (Finset.mem_erase.mp hi).1.symm hi₀)
    have hsum_erase : (k - 1) * a ≤ ∑ i ∈ Finset.univ.erase i₀, f i := by
      calc (k - 1) * a
          = (Finset.univ.erase i₀).card * a := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        _ = ∑ _i ∈ Finset.univ.erase i₀, a := (Finset.sum_const a).symm
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, f i := Finset.sum_le_sum hlow_erase
    have hfi₀ := hb i₀
    omega
  · have hall : ∀ i : Fin k, a ≤ f i := fun i => ha i (Nat.le_of_not_lt fun hlt => hex ⟨i, hlt⟩)
    have hsum : k * a ≤ ∑ i : Fin k, f i := by
      calc k * a
          = (Finset.univ : Finset (Fin k)).card * a := by rw [Finset.card_univ, Fintype.card_fin]
        _ = ∑ _i : Fin k, a := (Finset.sum_const a).symm
        _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum fun i _ => hall i
    have hsplit : k * a = (k - 1) * a + a := by
      calc k * a = (k - 1 + 1) * a := by congr 1; omega
        _ = (k - 1) * a + a := by rw [add_mul, one_mul]
    omega

/-- **Theorem 1 (Universal Singleton-Cut Obstruction)**: For all $s \ge 1$ and $\sigma \ge 1$,
no connected WOWII 189 graph has a vertex cut $S$ of size $s$ and a set $X$ of $s + 1$
singleton components of degree $\ge \sigma(G)$ when $V(G) \setminus (S \cup X) \ne \emptyset$. -/
theorem not_cut_singleton_components_ge_card_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (S X : Finset α) (hS_ne : S.Nonempty) (hdisj : Disjoint X S)
    (hX_card : S.card + 1 ≤ X.card)
    (hN_sub : ∀ u ∈ X, ∀ w : α, G.Adj u w → w ∈ S)
    (hdeg : ∀ u ∈ X, secondSmallestDegree G ≤ G.degree u)
    (hz : ∃ z : α, z ∉ S ∧ z ∉ X) : False := by
  classical
  have _ := hS_ne
  let σ := secondSmallestDegree G
  have hσ_pos : 1 ≤ σ := secondSmallestDegree_pos_of_connected G h
  have hdeg_eq : ∀ u ∈ X, G.degree u = ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
    intro u hu
    have hfilt : G.neighborFinset u = S.filter (fun v => G.Adj u v) := by
      ext v
      simp only [G.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun huv => ⟨hN_sub u hu v huv, huv⟩, fun ⟨_, huv⟩ => huv⟩
    rw [← G.card_neighborFinset_eq_degree, hfilt, Finset.card_filter]
  have hnv_eq : ∀ v ∈ S, ((G.neighborFinset v).filter fun u => u ∈ X).card =
      ∑ u ∈ X, if G.Adj v u then 1 else 0 := by
    intro v _
    have hfilt : (G.neighborFinset v).filter (fun u => u ∈ X) = X.filter (fun u => G.Adj v u) := by
      ext u
      simp only [Finset.mem_filter, G.mem_neighborFinset, and_comm]
    rw [hfilt, Finset.card_filter]
  have hdouble : ∑ v ∈ S, ((G.neighborFinset v).filter fun u => u ∈ X).card =
      ∑ u ∈ X, G.degree u := by
    rw [Finset.sum_congr rfl hnv_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hdeg_eq u hu]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  have hsum_lb : (S.card + 1) * σ ≤ ∑ v ∈ S, ((G.neighborFinset v).filter fun u => u ∈ X).card := by
    rw [hdouble]
    calc (S.card + 1) * σ
        ≤ X.card * σ := Nat.mul_le_mul_right σ hX_card
      _ = ∑ _u ∈ X, σ := (Finset.sum_const σ).symm
      _ ≤ ∑ u ∈ X, G.degree u := Finset.sum_le_sum fun u hu => hdeg u hu
  have hex_v : ∃ v ∈ S, σ + 1 ≤ ((G.neighborFinset v).filter fun u => u ∈ X).card := by
    by_contra hnone
    push Not at hnone
    have hsum_ub : ∑ v ∈ S, ((G.neighborFinset v).filter fun u => u ∈ X).card ≤ S.card * σ := by
      calc ∑ v ∈ S, ((G.neighborFinset v).filter fun u => u ∈ X).card
          ≤ ∑ _v ∈ S, σ := Finset.sum_le_sum fun v hv => Nat.lt_succ_iff.mp (hnone v hv)
        _ = S.card * σ := Finset.sum_const σ
    rw [add_mul, one_mul] at hsum_lb
    omega
  obtain ⟨v, hvS, hv_card⟩ := hex_v
  let NvX := (G.neighborFinset v).filter fun u => u ∈ X
  have hNvX_pos : 0 < NvX.card := by
    dsimp only [NvX, σ] at hv_card ⊢
    omega
  obtain ⟨u, hu_NvX⟩ := Finset.card_pos.mp hNvX_pos
  have huX : u ∈ X := (Finset.mem_filter.mp hu_NvX).2
  have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu_NvX).1
  have hsub_N2 : NvX.erase u ⊆ secondNeighbors G u := by
    intro u' hu'
    have hu'_ne : u' ≠ u := (Finset.mem_erase.mp hu').1
    have hu'_mem := (Finset.mem_erase.mp hu').2
    have hu'X : u' ∈ X := (Finset.mem_filter.mp hu'_mem).2
    have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (Finset.mem_filter.mp hu'_mem).1
    have hnadj : ¬ G.Adj u u' := fun hadj =>
      Finset.disjoint_left.mp hdisj hu'X (hN_sub u huX u' hadj)
    exact mem_secondNeighbors.mpr ⟨hu'_ne, hnadj, v, huv.symm, hvu'⟩
  have hcard_erase : σ ≤ (NvX.erase u).card := by
    rw [Finset.card_erase_of_mem hu_NvX]
    change σ + 1 ≤ NvX.card at hv_card
    omega
  have hN2_le := card_secondNeighbors_le_sigma G h hσ u
  have hN2_eq : NvX.erase u = secondNeighbors G u :=
    Finset.eq_of_subset_of_card_le hsub_N2 (by omega)
  have hN2_card : (secondNeighbors G u).card = secondSmallestDegree G := by
    have := congrArg Finset.card hN2_eq
    dsimp only [σ] at hcard_erase hN2_le
    omega
  have hecc := ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ hN2_card
  obtain ⟨z, hzS, hzX⟩ := hz
  have hzu : z ≠ u := fun heq => hzX (heq ▸ huX)
  have hpos_dist : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
  have hne1 : G.dist u z ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    intro hadj
    exact hzS (hN_sub u huX z hadj)
  have hne2 : G.dist u z ≠ 2 := by
    intro hd2
    have hz_N2 : z ∈ secondNeighbors G u := mem_secondNeighbors_of_dist_eq_two h hd2
    rw [← hN2_eq] at hz_N2
    exact hzX (Finset.mem_filter.mp (Finset.mem_erase.mp hz_N2).2).2
  have hd3 : G.dist u z = 3 := by
    have hle3 := hecc z
    omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u z
  have hq3 : q.length = 3 := hq.trans hd3
  let w₂ := q.getVert 2
  have hw₂_d2 : G.dist u w₂ = 2 := dist_getVert_of_shortest hq (by omega)
  have hw₂_N2 : w₂ ∈ secondNeighbors G u := mem_secondNeighbors_of_dist_eq_two h hw₂_d2
  rw [← hN2_eq] at hw₂_N2
  have hw₂_X : w₂ ∈ X := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂_N2).2).2
  have hw₂_z : G.Adj w₂ z := by
    have hadj := q.adj_getVert_succ (i := 2) (by omega)
    have h3 : q.getVert 3 = z := by rw [← hq3, Walk.getVert_length]
    exact h3 ▸ hadj
  exact hzS (hN_sub w₂ hw₂_X z hw₂_z)

/-- **Theorem 2 (Universal Component-Cut Degree Bound)**: If $v \in S$ touches $k \ge 2$
pairwise disjoint $S$-separated sets $C_0, \dots, C_{k-1}$ at $u_i \in C_i$, then
$$(k - 1) \sum_{i=0}^{k-1} (1 + \deg_{C_i}(u_i)) \le (2k - 1)\sigma(G).$$ -/
theorem cut_touch_deg_sum_bound [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (S : Finset α) {v : α} (hv : v ∈ S)
    {k : ℕ} (hk : 2 ≤ k) (C : Fin k → Finset α)
    (hC_disj_S : ∀ i : Fin k, Disjoint (C i) S)
    (hC_pair : ∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j : Fin k, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin k → α) (hu_mem : ∀ i : Fin k, u i ∈ C i) (hu_adj : ∀ i : Fin k, G.Adj v (u i)) :
    (k - 1) * ∑ i : Fin k, (1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card) ≤
      (2 * k - 1) * secondSmallestDegree G := by
  classical
  let A : Fin k → Finset α := fun i => (G.neighborFinset v).filter fun w => w ∈ C i
  let B : Fin k → Finset α := fun i => (secondNeighbors G v).filter fun w => w ∈ C i
  have hstep1 : ∀ i : Fin k,
      1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card ≤ (A i).card + (B i).card := by
    intro i
    have hsub : insert (u i) ((G.neighborFinset (u i)).filter fun w => w ∈ C i) ⊆ A i ∪ B i := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v (u i)).mpr (hu_adj i), hu_mem i⟩)
      · have hw_nbr : G.Adj (u i) w :=
          (G.mem_neighborFinset (u i) w).mp (Finset.mem_filter.mp hw').1
        have hw_C : w ∈ C i := (Finset.mem_filter.mp hw').2
        have hw_ne_v : w ≠ v := fun heq =>
          Finset.disjoint_left.mp (hC_disj_S i) hw_C (heq ▸ hv)
        by_cases hvw : G.Adj v w
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hw_C⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hw_ne_v, hvw, u i, hu_adj i, hw_nbr⟩, hw_C⟩)
    have hnot : u i ∉ (G.neighborFinset (u i)).filter fun w => w ∈ C i := fun hm =>
      ((G.mem_neighborFinset (u i) (u i)).mp (Finset.mem_filter.mp hm).1).ne rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, add_comm] at hc
    exact hc.trans (Finset.card_union_le (A i) (B i))
  have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) B := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun w hwi hwj =>
      Finset.disjoint_left.mp (hC_pair i j hij)
        (Finset.mem_filter.mp hwi).2 (Finset.mem_filter.mp hwj).2
  have hstep2 : ∑ i : Fin k, (B i).card ≤ secondSmallestDegree G := by
    rw [← Finset.card_biUnion hB_disj]
    have hsub : Finset.univ.biUnion B ⊆ secondNeighbors G v := by
      intro w hw
      obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hwi).1
    exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ v)
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun w hwi hwj =>
      Finset.disjoint_left.mp (hC_pair i j hij)
        (Finset.mem_filter.mp hwi).2 (Finset.mem_filter.mp hwj).2
  have hstep3 : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, (A j).card ≤ secondSmallestDegree G := by
    intro i
    have hdisj_i : Set.PairwiseDisjoint (Finset.univ.erase i) A := fun j _ l _ hjl =>
      hA_disj (Finset.mem_univ j) (Finset.mem_univ l) hjl
    rw [← Finset.card_biUnion hdisj_i]
    have hsub : (Finset.univ.erase i).biUnion A ⊆ secondNeighbors G (u i) := by
      intro w hw
      obtain ⟨j, hj_er, hwj⟩ := Finset.mem_biUnion.mp hw
      have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_filter.mp hwj).1
      have hwC : w ∈ C j := (Finset.mem_filter.mp hwj).2
      have hw_ne_ui : w ≠ u i := fun heq =>
        Finset.disjoint_left.mp (hC_pair j i hji) hwC (heq ▸ hu_mem i)
      have hnadj : ¬ G.Adj (u i) w := fun hadj =>
        hC_no_edge i j hji.symm (u i) (hu_mem i) w hwC hadj
      exact mem_secondNeighbors.mpr ⟨hw_ne_ui, hnadj, v, (hu_adj i).symm, hvw⟩
    exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ (u i))
  have hstep4 : (k - 1) * ∑ j : Fin k, (A j).card ≤ k * secondSmallestDegree G := by
    have hsum_er : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, (A j).card) + (A i).card = ∑ j : Fin k, (A j).card :=
      fun i => Finset.sum_erase_add Finset.univ (fun j => (A j).card) (Finset.mem_univ i)
    have htot : ∑ i : Fin k, ((∑ j ∈ Finset.univ.erase i, (A j).card) + (A i).card) =
        k * ∑ j : Fin k, (A j).card := by
      calc ∑ i : Fin k, ((∑ j ∈ Finset.univ.erase i, (A j).card) + (A i).card)
          = ∑ _i : Fin k, ∑ j : Fin k, (A j).card := Finset.sum_congr rfl fun i _ => hsum_er i
        _ = k * ∑ j : Fin k, (A j).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib] at htot
    have hsum_le : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (A j).card ≤ k * secondSmallestDegree G := by
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (A j).card
          ≤ ∑ _i : Fin k, secondSmallestDegree G := Finset.sum_le_sum fun i _ => hstep3 i
        _ = k * secondSmallestDegree G := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsplit : k * ∑ j : Fin k, (A j).card =
        (k - 1) * ∑ j : Fin k, (A j).card + ∑ j : Fin k, (A j).card := by
      calc k * ∑ j : Fin k, (A j).card
          = (k - 1 + 1) * ∑ j : Fin k, (A j).card := by congr 1; omega
        _ = (k - 1) * ∑ j : Fin k, (A j).card + ∑ j : Fin k, (A j).card := by
            rw [add_mul, one_mul]
    omega
  calc (k - 1) * ∑ i : Fin k, (1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card)
      ≤ (k - 1) * ∑ i : Fin k, ((A i).card + (B i).card) :=
        Nat.mul_le_mul_left (k - 1) (Finset.sum_le_sum fun i _ => hstep1 i)
    _ = (k - 1) * ∑ i : Fin k, (A i).card + (k - 1) * ∑ i : Fin k, (B i).card := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ k * secondSmallestDegree G + (k - 1) * secondSmallestDegree G :=
        Nat.add_le_add hstep4 (Nat.mul_le_mul_left (k - 1) hstep2)
    _ = (2 * k - 1) * secondSmallestDegree G := by
        rw [← add_mul, show k + (k - 1) = 2 * k - 1 by omega]

lemma deg_eq_comp_add_cut {G : SimpleGraph α} [DecidableRel G.Adj]
    {C_i S : Finset α} {u : α} (hdisj : Disjoint C_i S)
    (hnbrs : ∀ w : α, G.Adj u w → w ∈ C_i ∨ w ∈ S) :
    G.degree u = ((G.neighborFinset u).filter fun w => w ∈ C_i).card +
      ((G.neighborFinset u).filter fun w => w ∈ S).card := by
  classical
  have hpart : G.neighborFinset u =
      ((G.neighborFinset u).filter fun w => w ∈ C_i) ∪
      ((G.neighborFinset u).filter fun w => w ∈ S) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
    constructor
    · intro huw
      rcases hnbrs w huw with hwC | hwS
      · exact Or.inl ⟨huw, hwC⟩
      · exact Or.inr ⟨huw, hwS⟩
    · rintro (⟨huw, _⟩ | ⟨huw, _⟩) <;> exact huw
  have hdisj_f : Disjoint ((G.neighborFinset u).filter fun w => w ∈ C_i)
      ((G.neighborFinset u).filter fun w => w ∈ S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  conv_lhs => rw [← G.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj_f]

private lemma comp_card_lb_of_cut {G : SimpleGraph α} [DecidableRel G.Adj]
    {C_i S : Finset α} {u : α} {s_max : ℕ}
    (hdisj : Disjoint C_i S) (hS_card : S.card ≤ s_max)
    (hnbrs : ∀ w : α, G.Adj u w → w ∈ C_i ∨ w ∈ S)
    {d : ℕ} (hd : d ≤ G.degree u) :
    d ≤ ((G.neighborFinset u).filter fun w => w ∈ C_i).card + s_max := by
  have hdeg := deg_eq_comp_add_cut hdisj hnbrs
  have hS_le : ((G.neighborFinset u).filter fun w => w ∈ S).card ≤ S.card :=
    Finset.card_le_card fun _ hw => (Finset.mem_filter.mp hw).2
  omega

/-- **Theorem 3**: For all $\sigma(G) \ge 4$ and $\delta(G) \ge 2$, no $2$-vertex cut $S$
has a vertex $v \in S$ touching $4$ distinct $S$-separated components. -/
theorem not_two_cut_four_components [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    (hδ : ∀ x : α, 2 ≤ G.degree x)
    (S : Finset α) (hS_card : S.card ≤ 2) {v : α} (hv : v ∈ S)
    (C : Fin 4 → Finset α)
    (hC_disj_S : ∀ i : Fin 4, Disjoint (C i) S)
    (hC_pair : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin 4 → α) (hu_mem : ∀ i : Fin 4, u i ∈ C i) (hu_adj : ∀ i : Fin 4, G.Adj v (u i))
    (hu_nbrs : ∀ i : Fin 4, ∀ w : α, G.Adj (u i) w → w ∈ C i ∨ w ∈ S) : False := by
  let σ := secondSmallestDegree G
  have hbound := cut_touch_deg_sum_bound G h hσ S hv (by omega : 2 ≤ 4) C hC_disj_S hC_pair
    hC_no_edge u hu_mem hu_adj
  have hlow := degree_le_at_most_one_of_disjoint_reps G C hC_pair u hu_mem
  have ha : ∀ i : Fin 4, σ ≤ G.degree (u i) →
      σ - 1 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun i hi => by
    have hlb := comp_card_lb_of_cut (hC_disj_S i) hS_card (hu_nbrs i) hi
    omega
  have hb : ∀ i : Fin 4,
      1 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun i => by
    have := hδ (u i)
    omega
  have hsum := sum_ge_of_at_most_one_low (k := 4) (a := σ - 1) (b := 1) (σ := σ)
    (by omega) (by omega) hlow ha hb
  dsimp only [σ] at hsum hσ4
  omega

/-- **Theorem 4a**: For all $\sigma(G) \ge 5$, no $3$-vertex cut $S$ has a vertex $v \in S$
touching $5$ distinct $S$-separated components. -/
theorem not_three_cut_five_components_of_sigma_ge_five [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (S : Finset α) (hS_card : S.card ≤ 3) {v : α} (hv : v ∈ S)
    (C : Fin 5 → Finset α)
    (hC_disj_S : ∀ i : Fin 5, Disjoint (C i) S)
    (hC_pair : ∀ i j : Fin 5, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j : Fin 5, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin 5 → α) (hu_mem : ∀ i : Fin 5, u i ∈ C i) (hu_adj : ∀ i : Fin 5, G.Adj v (u i))
    (hu_nbrs : ∀ i : Fin 5, ∀ w : α, G.Adj (u i) w → w ∈ C i ∨ w ∈ S) : False := by
  let σ := secondSmallestDegree G
  have hbound := cut_touch_deg_sum_bound G h hσ S hv (by omega : 2 ≤ 5) C hC_disj_S hC_pair
    hC_no_edge u hu_mem hu_adj
  have hlow := degree_le_at_most_one_of_disjoint_reps G C hC_pair u hu_mem
  have ha : ∀ i : Fin 5, σ ≤ G.degree (u i) →
      σ - 2 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun i hi => by
    have hlb := comp_card_lb_of_cut (hC_disj_S i) hS_card (hu_nbrs i) hi
    omega
  have hb : ∀ i : Fin 5,
      0 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun _ => Nat.zero_le _
  have hsum := sum_ge_of_at_most_one_low (k := 5) (a := σ - 2) (b := 0) (σ := σ)
    (by omega) (by omega) hlow ha hb
  dsimp only [σ] at hsum hσ5
  omega

/-- **Theorem 4b**: For all $\sigma(G) \ge 10$, no $3$-vertex cut $S$ has a vertex $v \in S$
touching $4$ distinct $S$-separated components. -/
theorem not_three_cut_four_touch_of_sigma_ge_ten [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ10 : 10 ≤ secondSmallestDegree G)
    (S : Finset α) (hS_card : S.card ≤ 3) {v : α} (hv : v ∈ S)
    (C : Fin 4 → Finset α)
    (hC_disj_S : ∀ i : Fin 4, Disjoint (C i) S)
    (hC_pair : ∀ i j : Fin 4, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin 4 → α) (hu_mem : ∀ i : Fin 4, u i ∈ C i) (hu_adj : ∀ i : Fin 4, G.Adj v (u i))
    (hu_nbrs : ∀ i : Fin 4, ∀ w : α, G.Adj (u i) w → w ∈ C i ∨ w ∈ S) : False := by
  let σ := secondSmallestDegree G
  have hbound := cut_touch_deg_sum_bound G h hσ S hv (by omega : 2 ≤ 4) C hC_disj_S hC_pair
    hC_no_edge u hu_mem hu_adj
  have hlow := degree_le_at_most_one_of_disjoint_reps G C hC_pair u hu_mem
  have ha : ∀ i : Fin 4, σ ≤ G.degree (u i) →
      σ - 2 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun i hi => by
    have hlb := comp_card_lb_of_cut (hC_disj_S i) hS_card (hu_nbrs i) hi
    omega
  have hb : ∀ i : Fin 4,
      0 ≤ 1 + ((G.neighborFinset (u i)).filter fun w => w ∈ C i).card := fun _ => Nat.zero_le _
  have hsum := sum_ge_of_at_most_one_low (k := 4) (a := σ - 2) (b := 0) (σ := σ)
    (by omega) (by omega) hlow ha hb
  dsimp only [σ] at hsum hσ10
  omega

/-- **Theorem 5a (Tight-Touch Vertex Cap)**: No vertex `v ∈ S` can touch `σ(G) + 1` pairwise
disjoint `S`-separated components when there is at least one vertex `z` outside `S` and all of
those components. -/
theorem not_extra_vertex_of_touch_sigma_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (S : Finset α) {v : α} (hv : v ∈ S)
    (C : Fin (secondSmallestDegree G + 1) → Finset α)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin (secondSmallestDegree G + 1) → α)
    (hu_mem : ∀ i, u i ∈ C i) (hu_adj : ∀ i, G.Adj v (u i))
    (hu_nbrs : ∀ i, ∀ w : α, G.Adj (u i) w → w ∈ C i ∨ w ∈ S)
    {z : α} (hzS : z ∉ S) (hzC : ∀ i, z ∉ C i) : False := by
  classical
  have _ := hv
  have _ := hC_disj_S
  let σ := secondSmallestDegree G
  let i₀ : Fin (secondSmallestDegree G + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let u₀ := u i₀
  have hu_inj : Function.Injective u := by
    intro i j heq
    by_contra hij
    exact Finset.disjoint_left.mp (hC_pair i j hij) (hu_mem i) (heq ▸ hu_mem j)
  let T : Finset α := (Finset.univ.erase i₀).image u
  have hT_card : T.card = σ := by
    rw [Finset.card_image_of_injOn (fun i _ j _ heq => hu_inj heq),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    dsimp only [σ]
    omega
  have hT_sub : T ⊆ secondNeighbors G u₀ := by
    intro w hw
    obtain ⟨j, hj_er, rfl⟩ := Finset.mem_image.mp hw
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj_er).1
    have hne : u j ≠ u₀ := fun heq => hji (hu_inj heq)
    have hnadj : ¬ G.Adj u₀ (u j) :=
      hC_no_edge i₀ j hji.symm u₀ (hu_mem i₀) (u j) (hu_mem j)
    exact mem_secondNeighbors.mpr ⟨hne, hnadj, v, (hu_adj i₀).symm, hu_adj j⟩
  have hN2_le := card_secondNeighbors_le_sigma G h hσ u₀
  have hT_eq : T = secondNeighbors G u₀ :=
    Finset.eq_of_subset_of_card_le hT_sub (by dsimp only [σ] at hT_card; omega)
  have hN2_card : (secondNeighbors G u₀).card = secondSmallestDegree G := by
    rw [← hT_eq, hT_card]
  have hecc := ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ hN2_card z
  have hzu₀ : z ≠ u₀ := fun heq => hzC i₀ (heq ▸ hu_mem i₀)
  have hpos : 0 < G.dist u₀ z := h.pos_dist_of_ne hzu₀.symm
  have hne1 : G.dist u₀ z ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    intro hadj
    rcases hu_nbrs i₀ z hadj with hz_Ci | hz_S
    · exact hzC i₀ hz_Ci
    · exact hzS hz_S
  have hne2 : G.dist u₀ z ≠ 2 := by
    intro hd2
    have hz_N2 : z ∈ secondNeighbors G u₀ := mem_secondNeighbors_of_dist_eq_two h hd2
    rw [← hT_eq] at hz_N2
    obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hz_N2
    exact hzC j (hj_eq ▸ hu_mem j)
  have hd3 : G.dist u₀ z = 3 := by omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u₀ z
  have hq3 : q.length = 3 := hq.trans hd3
  let w₂ := q.getVert 2
  have hw₂_d2 : G.dist u₀ w₂ = 2 := dist_getVert_of_shortest hq (by omega)
  have hw₂_N2 : w₂ ∈ secondNeighbors G u₀ := mem_secondNeighbors_of_dist_eq_two h hw₂_d2
  rw [← hT_eq] at hw₂_N2
  obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hw₂_N2
  have hw₂_z : G.Adj w₂ z := by
    have hadj := q.adj_getVert_succ (i := 2) (by omega)
    have h3 : q.getVert 3 = z := by rw [← hq3, Walk.getVert_length]
    exact h3 ▸ hadj
  have hj_z : G.Adj (u j) z := hj_eq ▸ hw₂_z
  rcases hu_nbrs j z hj_z with hz_Cj | hz_S
  · exact hzC j hz_Cj
  · exact hzS hz_S

/-- **Theorem 5b (Tight-Touch Bound)**: If `v ∈ S` touches `k` pairwise disjoint
`S`-separated components and there exists a vertex `z` outside `S` and all `k` components,
then `k ≤ σ(G)`. -/
theorem touch_count_le_sigma_of_extra_vertex [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (S : Finset α) {v : α} (hv : v ∈ S)
    {k : ℕ} (C : Fin k → Finset α)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_no_edge : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y)
    (u : Fin k → α)
    (hu_mem : ∀ i, u i ∈ C i) (hu_adj : ∀ i, G.Adj v (u i))
    (hu_nbrs : ∀ i, ∀ w : α, G.Adj (u i) w → w ∈ C i ∨ w ∈ S)
    {z : α} (hzS : z ∉ S) (hzC : ∀ i, z ∉ C i) :
    k ≤ secondSmallestDegree G := by
  by_contra hlt
  have hle : secondSmallestDegree G + 1 ≤ k := by omega
  let f : Fin (secondSmallestDegree G + 1) → Fin k := Fin.castLE hle
  have hf_inj : Function.Injective f := Fin.castLE_injective hle
  exact not_extra_vertex_of_touch_sigma_add_one G h hσ S hv
    (fun i => C (f i)) (fun i => hC_disj_S (f i))
    (fun i j hij => hC_pair (f i) (f j) (hf_inj.ne hij))
    (fun i j hij => hC_no_edge (f i) (f j) (hf_inj.ne hij))
    (fun i => u (f i)) (fun i => hu_mem (f i)) (fun i => hu_adj (f i))
    (fun i => hu_nbrs (f i)) hzS (fun i => hzC (f i))

section MinimalScatteringCut

/-- A graph has a scattering-`≥ 2` vertex cut of size `s` if there is a `Finset` `S` of
cardinality `s` and `s + 2` pairwise disjoint nonempty sets disjoint from `S` with no edge
leaving any set except into `S`. -/
def HasScatteringCut (G : SimpleGraph α) (s : ℕ) : Prop :=
  ∃ (S : Finset α) (C : Fin (s + 2) → Finset α),
    S.card = s ∧
    (∀ i, (C i).Nonempty) ∧
    (∀ i, Disjoint (C i) S) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)

omit [Fintype α] [DecidableEq α] in
/-- If a graph has some scattering-`≥ 2` cut, then it has a minimum-size one. -/
theorem exists_min_scattering_cut (G : SimpleGraph α)
    (hcut : ∃ s : ℕ, HasScatteringCut G s) :
    ∃ s : ℕ, HasScatteringCut G s ∧ ∀ s' < s, ¬ HasScatteringCut G s' := by
  classical
  exact ⟨Nat.find hcut, Nat.find_spec hcut, fun s' hs' => Nat.find_min hcut hs'⟩

/-- **Minimal Scattering-Cut Touch Expansion**: In a minimum-size scattering-`≥ 2` cut `(S, C)`,
every nonempty proper subset `U ⊂ S` must touch at least `|U| + 2` of the components `C i`. -/
theorem min_scattering_cut_subset_touch_ge
    (G : SimpleGraph α) [DecidableRel G.Adj] {s : ℕ}
    {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {U : Finset α} (hU_sub : U ⊆ S) (hU_ne : U.Nonempty) (hU_neq : U ≠ S) :
    U.card + 2 ≤
      (Finset.univ.filter fun i : Fin (s + 2) => ∃ u ∈ U, ∃ w ∈ C i, G.Adj u w).card := by
  let M := Finset.univ.filter fun i : Fin (s + 2) => ∃ u ∈ U, ∃ w ∈ C i, G.Adj u w
  by_contra hlt
  have hM_le : M.card ≤ U.card + 1 := by
    dsimp only [M]
    omega
  classical
  have hU_ssub : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, hU_neq⟩
  have hU_lt : U.card < s := hS_card ▸ Finset.card_lt_card hU_ssub
  have hU_pos : 0 < U.card := Finset.card_pos.mpr hU_ne
  let S' := S \ U
  let s' := S'.card
  have hs'_eq : s' = s - U.card := by
    dsimp only [s', S']
    rw [Finset.card_sdiff_of_subset hU_sub, hS_card]
  have hs'_lt : s' < s := by omega
  let R := (Finset.univ : Finset (Fin (s + 2))) \ M
  have hR_card : s' + 1 ≤ R.card := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
    omega
  let C_extra := Finset.univ \ (S' ∪ R.biUnion C)
  have hC_extra_ne : C_extra.Nonempty := by
    obtain ⟨u, hu⟩ := hU_ne
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu_mem => ?_⟩⟩
    rcases Finset.mem_union.mp hu_mem with hu_S' | hu_bi
    · exact (Finset.mem_sdiff.mp hu_S').2 hu
    · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu_bi
      exact Finset.disjoint_left.mp (hC_disj_S i) hui (hU_sub hu)
  have hR_disj_S' : ∀ i ∈ R, Disjoint (C i) S' := by
    intro i _
    exact (hC_disj_S i).mono_right Finset.sdiff_subset
  have hR_nbrs : ∀ i ∈ R, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S' := by
    intro i hi x hx y hxy
    have hi_nM : i ∉ M := (Finset.mem_sdiff.mp hi).2
    rcases hC_nbrs i x hx y hxy with hy_Ci | hy_S
    · exact Or.inl hy_Ci
    · by_cases hy_U : y ∈ U
      · exact False.elim (hi_nM (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, y, hy_U, x, hx, hxy.symm⟩))
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy_S, hy_U⟩)
  have hC_extra_disj_S' : Disjoint C_extra S' := by
    rw [Finset.disjoint_left]
    intro x hx hxS'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxS')
  have hC_extra_disj_R : ∀ i ∈ R, Disjoint C_extra (C i) := by
    intro i hi
    rw [Finset.disjoint_left]
    intro x hx hxCi
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hxCi⟩))
  have hC_extra_nbrs : ∀ x ∈ C_extra, ∀ y : α, G.Adj x y → y ∈ C_extra ∨ y ∈ S' := by
    intro x hx y hxy
    by_cases hyS' : y ∈ S'
    · exact Or.inr hyS'
    · refine Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hy_mem => ?_⟩)
      rcases Finset.mem_union.mp hy_mem with hy_S'_bad | hy_bi
      · exact hyS' hy_S'_bad
      · obtain ⟨i, hiR, hy_Ci⟩ := Finset.mem_biUnion.mp hy_bi
        rcases hR_nbrs i hiR y hy_Ci x hxy.symm with hx_Ci | hx_S'
        · exact Finset.disjoint_left.mp (hC_extra_disj_R i hiR) hx hx_Ci
        · exact Finset.disjoint_left.mp hC_extra_disj_S' hx hx_S'
  let g := R.orderEmbOfFin rfl
  let f : Fin (s' + 1) → Fin (s + 2) := fun k => g (Fin.castLE hR_card k)
  have hf_inj : Function.Injective f := g.injective.comp (Fin.castLE_injective hR_card)
  have hf_mem : ∀ k, f k ∈ R := fun k => R.orderEmbOfFin_mem rfl _
  let C' : Fin (s' + 2) → Finset α := fun k =>
    if hk : k.val < s' + 1 then C (f ⟨k.val, hk⟩) else C_extra
  have hcut' : HasScatteringCut G s' := by
    refine ⟨S', C', rfl, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [C']
      split_ifs with hk
      · exact hC_ne _
      · exact hC_extra_ne
    · intro k
      dsimp only [C']
      split_ifs with hk
      · exact hR_disj_S' _ (hf_mem _)
      · exact hC_extra_disj_S'
    · intro i j hij
      dsimp only [C']
      split_ifs with hi hj hj
      · apply hC_pair
        intro heq
        have hidx := congrArg Fin.val (hf_inj heq)
        apply hij
        ext
        exact hidx
      · exact (hC_extra_disj_R _ (hf_mem _)).symm
      · exact hC_extra_disj_R _ (hf_mem _)
      · exfalso
        apply hij
        ext
        omega
    · intro k x hx y hxy
      dsimp only [C'] at hx ⊢
      split_ifs at hx ⊢ with hk
      · exact hR_nbrs _ (hf_mem _) x hx y hxy
      · exact hC_extra_nbrs x hx y hxy
  exact hmin s' hs'_lt hcut'

/-- In a minimum scattering-`≥ 2` cut `(S, C)` with `|S| ≥ 2`, every vertex `x ∈ S` touches at
least `3` components `C i`. -/
theorem min_scattering_cut_vertex_touch_ge_three
    (G : SimpleGraph α) [DecidableRel G.Adj] {s : ℕ} (hs : 2 ≤ s)
    {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {x : α} (hx : x ∈ S) :
    3 ≤ (Finset.univ.filter fun i : Fin (s + 2) => ∃ w ∈ C i, G.Adj x w).card := by
  classical
  have hU_sub : ({x} : Finset α) ⊆ S := Finset.singleton_subset_iff.mpr hx
  have hU_neq : ({x} : Finset α) ≠ S := by
    intro heq
    have := congrArg Finset.card heq
    rw [Finset.card_singleton, hS_card] at this
    omega
  have hge := min_scattering_cut_subset_touch_ge G hS_card hC_ne hC_disj_S hC_pair hC_nbrs hmin
    hU_sub (Finset.singleton_nonempty x) hU_neq
  rw [Finset.card_singleton] at hge
  refine hge.trans (Finset.card_le_card fun i hi => ?_)
  obtain ⟨u, hu, w, hw, hadj⟩ := (Finset.mem_filter.mp hi).2
  rw [Finset.mem_singleton] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hw, hu ▸ hadj⟩

omit [Fintype α] [DecidableEq α] in
private lemma exists_walk_exit_mem_S {G : SimpleGraph α} {C S : Finset α}
    (hC_nbrs : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y ∈ S) :
    ∀ {z u : α}, G.Walk z u → z ∈ C → u ∉ C → ∃ x ∈ C, ∃ y ∈ S, G.Adj x y
  | _, _, .nil, hz, hu => False.elim (hu hz)
  | z, u, .cons (v := m) hzm p', hz, hu => by
      by_cases hm : m ∈ C
      · exact exists_walk_exit_mem_S hC_nbrs p' hm hu
      · rcases hC_nbrs z hz m hzm with hmC | hmS
        · exact False.elim (hm hmC)
        · exact ⟨z, hz, m, hmS, hzm⟩

/-- **Minimum Scattering-Cut Attachment Cap**: In a nontrivial connected WOWII 189 graph, for a
minimum scattering-`≥ 2` cut `(S, C)`, every vertex `v ∈ C r` touching `S` has strictly fewer than
`σ(G)` neighbors in `S`: `(G.neighborFinset v ∩ S).card + 1 ≤ σ(G)`. -/
theorem min_scattering_cut_degS_lt_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {s : ℕ} {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {r : Fin (s + 2)} {v : α} (hv : v ∈ C r)
    (hU_ne : (G.neighborFinset v ∩ S).Nonempty) :
    (G.neighborFinset v ∩ S).card + 1 ≤ secondSmallestDegree G := by
  classical
  let U := G.neighborFinset v ∩ S
  let M_other := (Finset.univ.erase r).filter fun q : Fin (s + 2) =>
    ∃ y ∈ U, ∃ w ∈ C q, G.Adj y w
  have hM_other_ge : U.card + 1 ≤ M_other.card := by
    by_cases hUS : U = S
    · have hM_eq : M_other = Finset.univ.erase r := by
        ext q
        constructor
        · intro hq
          exact (Finset.mem_filter.mp hq).1
        · intro hq
          refine Finset.mem_filter.mpr ⟨hq, ?_⟩
          have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
          obtain ⟨z, hz⟩ := hC_ne q
          have hv_nmem : v ∉ C q := Finset.disjoint_left.mp (hC_pair r q hqr.symm) hv
          obtain ⟨p, _⟩ := h.exists_walk_length_eq_dist z v
          obtain ⟨w, hw, y, hyS, hwy⟩ := exists_walk_exit_mem_S (hC_nbrs q) p hz hv_nmem
          have hyU : y ∈ U := hUS.symm ▸ hyS
          exact ⟨y, hyU, w, hw, hwy.symm⟩
      rw [hM_eq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      have hU_card : U.card = s := by rw [hUS, hS_card]
      omega
    · let M := Finset.univ.filter fun i : Fin (s + 2) => ∃ u ∈ U, ∃ w ∈ C i, G.Adj u w
      have hM_ge := min_scattering_cut_subset_touch_ge G hS_card hC_ne hC_disj_S hC_pair hC_nbrs
        hmin Finset.inter_subset_right hU_ne hUS
      have hM_sub : M ⊆ insert r M_other := by
        intro q hq
        by_cases hqr : q = r
        · subst hqr; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqr, Finset.mem_univ q⟩,
              (Finset.mem_filter.mp hq).2⟩)
      have hc1 := Finset.card_le_card hM_sub
      have hc2 := Finset.card_insert_le r M_other
      dsimp only [M, M_other, U] at hM_ge hc1 hc2 ⊢
      omega
  have hM_le_N2 : M_other.card ≤ (secondNeighbors G v).card := by
    have hwit : ∀ q : Fin (s + 2), ∃ w : α,
        (q ∈ M_other → w ∈ C q ∧ w ∈ secondNeighbors G v) := by
      intro q
      by_cases hq : q ∈ M_other
      · have hqr : q ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        obtain ⟨y, hyU, w, hwCq, hyw⟩ := (Finset.mem_filter.mp hq).2
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hyU).1
        have hw_ne_v : w ≠ v := fun heq =>
          Finset.disjoint_left.mp (hC_pair r q hqr.symm) hv (heq ▸ hwCq)
        have hnvw : ¬ G.Adj v w := by
          intro hadj
          rcases hC_nbrs r v hv w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair r q hqr.symm) hwCr hwCq
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact ⟨w, fun _ => ⟨hwCq, mem_secondNeighbors.mpr ⟨hw_ne_v, hnvw, y, hvy, hyw⟩⟩⟩
      · exact ⟨v, fun h => False.elim (hq h)⟩
    choose w hw using hwit
    refine Finset.card_le_card_of_injOn w
      (fun q hq => (hw q hq).2)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        by_contra hne
        exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hw q₁ hq₁).1 (heq ▸ (hw q₂ hq₂).1))
  have hN2_le := card_secondNeighbors_le_sigma G h hσ v
  dsimp only [U] at hM_other_ge
  omega

/-- Corollary: in a minimum scattering-`≥ 2` cut `(S, C)` of a connected WOWII 189 graph, any
vertex `v ∈ C r` with `G.degree v ≥ σ(G)` and `(G.neighborFinset v ∩ S).Nonempty` forces
`2 ≤ (C r).card` (no singleton high-degree boundary components). -/
theorem min_scattering_cut_comp_card_ge_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {s : ℕ} {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {r : Fin (s + 2)} {v : α} (hv : v ∈ C r)
    (hU_ne : (G.neighborFinset v ∩ S).Nonempty)
    (hdeg : secondSmallestDegree G ≤ G.degree v) :
    2 ≤ (C r).card := by
  classical
  have hdegS := min_scattering_cut_degS_lt_sigma G h hσ hS_card hC_ne hC_disj_S hC_pair hC_nbrs
    hmin hv hU_ne
  have hsub : G.neighborFinset v ⊆ (C r).erase v ∪ (G.neighborFinset v ∩ S) := by
    intro y hy
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    rcases hC_nbrs r v hv y hvy with hyC | hyS
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvy.ne.symm, hyC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
  have hc1 := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hc1
  have hc2 := Finset.card_union_le ((C r).erase v) (G.neighborFinset v ∩ S)
  rw [Finset.card_erase_of_mem hv] at hc2
  have hpos : 1 ≤ (C r).card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

end MinimalScatteringCut

end Scattering

end Wowii189
