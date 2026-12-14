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

omit [Fintype α] [DecidableEq α] in
private lemma exists_walk_exit_mem_S_support {G : SimpleGraph α} {C S : Finset α}
    (hC_nbrs : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y ∈ S) :
    ∀ {z u : α} (p : G.Walk z u), z ∈ C → u ∉ C →
      ∃ x ∈ C, ∃ y ∈ S, G.Adj x y ∧ y ∈ p.support
  | _, _, .nil, hz, hu => False.elim (hu hz)
  | z, u, .cons (v := m) hzm p', hz, hu => by
      by_cases hm : m ∈ C
      · obtain ⟨x, hx, y, hy, hxy, hys⟩ :=
          exists_walk_exit_mem_S_support hC_nbrs p' hm hu
        exact ⟨x, hx, y, hy, hxy, by simp [Walk.support_cons, hys]⟩
      · rcases hC_nbrs z hz m hzm with hmC | hmS
        · exact False.elim (hm hmC)
        · exact ⟨z, hz, m, hmS, hzm, by simp [Walk.support_cons]⟩

omit [Fintype α] [DecidableEq α] in
/-- In a `2`-connected graph (connected with no cut-vertex), every scattering-`≥ 2` cut `(S, C)`
has separator size `|S| ≥ 2`. -/
theorem scattering_cut_size_ge_two_of_no_cut
    (G : SimpleGraph α) (h : G.Connected)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {s : ℕ} {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S) :
    2 ≤ s := by
  classical
  by_contra hlt
  have hs_le1 : s ≤ 1 := by omega
  let i₀ : Fin (s + 2) := ⟨0, by omega⟩
  let i₁ : Fin (s + 2) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  obtain ⟨u, hu⟩ := hC_ne i₀
  obtain ⟨v, hv⟩ := hC_ne i₁
  have hv_nC0 : v ∉ C i₀ := Finset.disjoint_left.mp (hC_pair i₁ i₀ hi01.symm) hv
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs_le1 with rfl | rfl
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS_card
    obtain ⟨p⟩ := h u v
    obtain ⟨_, _, y, hyS, _, _⟩ := exists_walk_exit_mem_S_support (hC_nbrs i₀) p hu hv_nC0
    simp [hS_emp] at hyS
  · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hS_card
    have hcS : c ∈ S := by rw [hc_eq]; exact Finset.mem_singleton_self c
    have hu_ne : u ≠ c := fun heq => Finset.disjoint_left.mp (hC_disj_S i₀) hu (heq ▸ hcS)
    have hv_ne : v ≠ c := fun heq => Finset.disjoint_left.mp (hC_disj_S i₁) hv (heq ▸ hcS)
    obtain ⟨q⟩ := (hno_cut c) ⟨u, hu_ne⟩ ⟨v, hv_ne⟩
    let f : G.induce {x : α | x ≠ c} →g G := ⟨Subtype.val, fun hadj => hadj⟩
    let p : G.Walk u v := q.map f
    obtain ⟨_, _, y, hyS, _, hyp⟩ := exists_walk_exit_mem_S_support (hC_nbrs i₀) p hu hv_nC0
    have hyc : y = c := by rw [hc_eq] at hyS; exact Finset.mem_singleton.mp hyS
    have hcp : c ∈ p.support := hyc ▸ hyp
    rw [Walk.support_map] at hcp
    obtain ⟨⟨z, hz⟩, -, hzc⟩ := List.mem_map.mp hcp
    exact hz hzc

omit [Fintype α] [DecidableEq α] in
/-- In a `2`-connected graph, every component `C r` of a scattering-`≥ 2` cut `(S, C)` is
touched by at least `2` vertices of `S`. -/
theorem scattering_cut_comp_touch_ge_two_of_no_cut
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {s : ℕ} {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (r : Fin (s + 2)) :
    2 ≤ (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card := by
  let Sr := S.filter fun x => ∃ v ∈ C r, G.Adj x v
  classical
  let r' : Fin (s + 2) := if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hrr' : r ≠ r' := by
    dsimp only [r']
    split_ifs with hr
    · intro heq; rw [hr] at heq; simp at heq
    · exact fun heq => hr heq
  obtain ⟨u, hu⟩ := hC_ne r
  obtain ⟨v, hv⟩ := hC_ne r'
  have hv_nCr : v ∉ C r := Finset.disjoint_left.mp (hC_pair r' r hrr'.symm) hv
  have hSr_pos : 0 < Sr.card := by
    obtain ⟨p⟩ := h u v
    obtain ⟨w, hw, y, hyS, hwy, _⟩ := exists_walk_exit_mem_S_support (hC_nbrs r) p hu hv_nCr
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, w, hw, hwy.symm⟩⟩
  by_contra hlt
  change ¬ 2 ≤ Sr.card at hlt
  have hSr_one : Sr.card = 1 := by omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hSr_one
  have hcSr : c ∈ Sr := by rw [hc_eq]; exact Finset.mem_singleton_self c
  have hcS : c ∈ S := (Finset.mem_filter.mp hcSr).1
  have hu_ne : u ≠ c := fun heq => Finset.disjoint_left.mp (hC_disj_S r) hu (heq ▸ hcS)
  have hv_ne : v ≠ c := fun heq => Finset.disjoint_left.mp (hC_disj_S r') hv (heq ▸ hcS)
  obtain ⟨q⟩ := (hno_cut c) ⟨u, hu_ne⟩ ⟨v, hv_ne⟩
  let f : G.induce {x : α | x ≠ c} →g G := ⟨Subtype.val, fun hadj => hadj⟩
  let p : G.Walk u v := q.map f
  obtain ⟨w, hw, y, hyS, hwy, hyp⟩ := exists_walk_exit_mem_S_support (hC_nbrs r) p hu hv_nCr
  have hySr : y ∈ Sr := Finset.mem_filter.mpr ⟨hyS, w, hw, hwy.symm⟩
  have hyc : y = c := by rw [hc_eq] at hySr; exact Finset.mem_singleton.mp hySr
  have hcp : c ∈ p.support := hyc ▸ hyp
  rw [Walk.support_map] at hcp
  obtain ⟨⟨z, hz⟩, -, hzc⟩ := List.mem_map.mp hcp
  exact hz hzc

private theorem min_scattering_cut_touch_core [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {s : ℕ} (hs : 2 ≤ s) {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {x : α} (hx : x ∈ S)
    (T_x T' : Finset (Fin (s + 2)))
    (hTx_eq : ∀ r : Fin (s + 2), r ∈ T_x ↔ ∃ v ∈ C r, G.Adj x v)
    (hT'_sub : T' ⊆ T_x)
    (hT'_card : 3 ≤ T'.card)
    (hB_card : (T_x \ T').card ≤ 1)
    (hT'_deg : ∀ r ∈ T', ∃ v ∈ C r, G.Adj x v ∧ secondSmallestDegree G ≤ G.degree v) :
    secondSmallestDegree G + 3 ≤ 3 * s := by
  classical
  let σ := secondSmallestDegree G
  let B := T_x \ T'
  let t' := T'.card
  let b := B.card
  have hv_wit : ∀ r : Fin (s + 2), ∃ w : α,
      r ∈ T' → w ∈ C r ∧ G.Adj x w ∧ σ ≤ G.degree w := by
    intro r
    by_cases hr : r ∈ T'
    · obtain ⟨w, hwC, hxw, hdw⟩ := hT'_deg r hr
      exact ⟨w, fun _ => ⟨hwC, hxw, hdw⟩⟩
    · exact ⟨x, fun h => False.elim (hr h)⟩
  choose v hv using hv_wit
  let A : Fin (s + 2) → Finset α := fun r => (G.neighborFinset x).filter fun w => w ∈ C r
  let N : Fin (s + 2) → Finset α := fun r => (secondNeighbors G x).filter fun w => w ∈ C r
  let d : Fin (s + 2) → ℕ := fun r => (G.neighborFinset (v r) ∩ S).card
  have hA_pos : ∀ r ∈ T_x, (A r).Nonempty := by
    intro r hr
    obtain ⟨w, hwC, hxw⟩ := (hTx_eq r).mp hr
    exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hwC⟩⟩
  have hd_bounds : ∀ r ∈ T', 1 ≤ d r ∧ d r ≤ s := by
    intro r hr
    have hvr := hv r hr
    have hx_mem : x ∈ G.neighborFinset (v r) ∩ S :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (v r) x).mpr hvr.2.1.symm, hx⟩
    have h1 : 1 ≤ d r := Finset.card_pos.mpr ⟨x, hx_mem⟩
    have h2 : d r ≤ s := by
      calc d r ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        _ = s := hS_card
    exact ⟨h1, h2⟩
  have ha : ∀ r ∈ T', σ + 1 ≤ (A r).card + (N r).card + d r := by
    intro r hr
    obtain ⟨hvC, hxv, hvdeg⟩ := hv r hr
    let VCr := (G.neighborFinset (v r)).filter fun w => w ∈ C r
    have hsub1 : insert (v r) VCr ⊆ A r ∪ N r := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x (v r)).mpr hxv, hvC⟩)
      · have hvw : G.Adj (v r) w := (G.mem_neighborFinset (v r) w).mp (Finset.mem_filter.mp hw').1
        have hwC : w ∈ C r := (Finset.mem_filter.mp hw').2
        have hwx : w ≠ x := fun heq => Finset.disjoint_left.mp (hC_disj_S r) hwC (heq ▸ hx)
        by_cases hxw : G.Adj x w
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hwC⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨mem_secondNeighbors.mpr ⟨hwx, hxw, v r, hxv, hvw⟩, hwC⟩)
    have hv_nmem : v r ∉ VCr := fun hm =>
      ((G.mem_neighborFinset (v r) (v r)).mp (Finset.mem_filter.mp hm).1).ne rfl
    have hc1 := Finset.card_le_card hsub1
    rw [Finset.card_insert_of_notMem hv_nmem] at hc1
    have hc2 := Finset.card_union_le (A r) (N r)
    have hsub2 : G.neighborFinset (v r) ⊆ VCr ∪ (G.neighborFinset (v r) ∩ S) := by
      intro w hw
      have hvw : G.Adj (v r) w := (G.mem_neighborFinset (v r) w).mp hw
      rcases hC_nbrs r (v r) hvC w hvw with hwC | hwS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwC⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
    have hc3 := Finset.card_le_card hsub2
    rw [G.card_neighborFinset_eq_degree] at hc3
    have hc4 := Finset.card_union_le VCr (G.neighborFinset (v r) ∩ S)
    dsimp only [d]
    omega
  have hN_disj : Set.PairwiseDisjoint (T' : Set (Fin (s + 2))) N := by
    intro r₁ _ r₂ _ hr12
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
      Finset.disjoint_left.mp (hC_pair r₁ r₂ hr12)
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hb : ∑ r ∈ T', (N r).card ≤ σ := by
    rw [← Finset.card_biUnion hN_disj]
    have hsub : T'.biUnion N ⊆ secondNeighbors G x := by
      intro w hw
      obtain ⟨r, _, hwr⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hwr).1
    exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x)
  have hc : t' * (σ + 1) ≤ (∑ r ∈ T', (A r).card) + σ + ∑ r ∈ T', d r := by
    have hsum := Finset.sum_le_sum fun r hr => ha r hr
    rw [Finset.sum_const, smul_eq_mul] at hsum
    change t' * (σ + 1) ≤ ∑ r ∈ T', ((A r).card + (N r).card + d r) at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    omega
  have hTx_card : T_x.card = t' + b := by
    have := Finset.card_sdiff_add_card_eq_card hT'_sub
    dsimp only [B, t', b]
    omega
  have hd_ineq : ∀ r ∈ T',
      (∑ q ∈ T'.erase r, (A q).card) + b + (d r + 2 - (t' + b)) ≤ σ := by
    intro r hr
    obtain ⟨hvC, hxv, _⟩ := hv r hr
    let U := G.neighborFinset (v r) ∩ S
    let M := Finset.univ.filter fun q : Fin (s + 2) => ∃ y ∈ U, ∃ w ∈ C q, G.Adj y w
    have hxU : x ∈ U := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (v r) x).mpr hxv.symm, hx⟩
    have hM_ge : U.card + 2 ≤ M.card := by
      by_cases hUS : U = S
      · have hM_eq : M = Finset.univ := by
          ext q
          refine ⟨fun _ => Finset.mem_univ q, fun hq => Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
          by_cases hqr : q = r
          · exact ⟨x, hxU, v r, hqr ▸ hvC, hxv⟩
          · obtain ⟨z, hz⟩ := hC_ne q
            have hv_nCq : v r ∉ C q := Finset.disjoint_left.mp (hC_pair r q (Ne.symm hqr)) hvC
            obtain ⟨p⟩ := h z (v r)
            obtain ⟨w, hw, y, hyS, hwy, _⟩ := exists_walk_exit_mem_S_support (hC_nbrs q) p hz hv_nCq
            exact ⟨y, hUS.symm ▸ hyS, w, hw, hwy.symm⟩
        rw [hM_eq, Finset.card_univ, Fintype.card_fin]
        have hU_eq : U.card = s := by rw [hUS, hS_card]
        omega
      · have hM_ge' := min_scattering_cut_subset_touch_ge G hS_card hC_ne hC_disj_S hC_pair
          hC_nbrs hmin Finset.inter_subset_right ⟨x, hxU⟩ hUS
        have hM_eq : M = Finset.univ.filter (fun q : Fin (s + 2) =>
            ∃ y ∈ G.neighborFinset (v r) ∩ S, ∃ w ∈ C q, G.Adj y w) := by
          ext q; simp [M, U]
        rw [hM_eq]
        exact hM_ge'
    have hTx_sub_M : T_x ⊆ M := by
      intro q hq
      obtain ⟨w, hwC, hxw⟩ := (hTx_eq q).mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, x, hxU, w, hwC, hxw⟩
    let M_extra := M \ T_x
    have hMex_ge : d r + 2 - (t' + b) ≤ M_extra.card := by
      have hcard := Finset.card_sdiff_add_card_eq_card hTx_sub_M
      dsimp only [M_extra, d, U] at hcard hM_ge ⊢
      omega
    let w_B : B → Finset α := fun q => A q.1
    have hB_wit : ∀ q : Fin (s + 2), ∃ w : α,
        q ∈ B → w ∈ C q ∧ w ∈ secondNeighbors G (v r) := by
      intro q
      by_cases hqB : q ∈ B
      · have hqTx : q ∈ T_x := (Finset.mem_sdiff.mp hqB).1
        have hq_nT' : q ∉ T' := (Finset.mem_sdiff.mp hqB).2
        have hqr : q ≠ r := fun heq => hq_nT' (heq ▸ hr)
        obtain ⟨w, hwA⟩ := hA_pos q hqTx
        have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hwA).1
        have hwCq : w ∈ C q := (Finset.mem_filter.mp hwA).2
        have hw_ne : w ≠ v r := fun heq =>
          Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
        have hnvw : ¬ G.Adj (v r) w := by
          intro hadj
          rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact ⟨w, fun _ => ⟨hwCq, mem_secondNeighbors.mpr ⟨hw_ne, hnvw, x, hxv.symm, hxw⟩⟩⟩
      · exact ⟨v r, fun h => False.elim (hqB h)⟩
    choose wB hwB using hB_wit
    have hMex_wit : ∀ q : Fin (s + 2), ∃ w : α,
        q ∈ M_extra → w ∈ C q ∧ w ∈ secondNeighbors G (v r) := by
      intro q
      by_cases hqM : q ∈ M_extra
      · have hq_in := (Finset.mem_sdiff.mp hqM).1
        have hq_nTx := (Finset.mem_sdiff.mp hqM).2
        have hqr : q ≠ r := fun heq => hq_nTx (heq ▸ hT'_sub hr)
        obtain ⟨y, hyU, w, hwCq, hyw⟩ := (Finset.mem_filter.mp hq_in).2
        have hvy : G.Adj (v r) y := (G.mem_neighborFinset (v r) y).mp (Finset.mem_inter.mp hyU).1
        have hw_ne : w ≠ v r := fun heq =>
          Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
        have hnvw : ¬ G.Adj (v r) w := by
          intro hadj
          rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact ⟨w, fun _ => ⟨hwCq, mem_secondNeighbors.mpr ⟨hw_ne, hnvw, y, hvy, hyw⟩⟩⟩
      · exact ⟨v r, fun h => False.elim (hqM h)⟩
    choose wM hwM using hMex_wit
    let S₁ : Finset α := (T'.erase r).biUnion A
    let S₂ : Finset α := B.image wB
    let S₃ : Finset α := M_extra.image wM
    have hS₁_card : S₁.card = ∑ q ∈ T'.erase r, (A q).card := by
      refine Finset.card_biUnion ?_
      intro q₁ _ q₂ _ hq12
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
        Finset.disjoint_left.mp (hC_pair q₁ q₂ hq12)
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    have hS₂_card : S₂.card = b := by
      refine Finset.card_image_of_injOn ?_
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwB q₁ hq₁).1 (heq ▸ (hwB q₂ hq₂).1)
    have hS₃_card : S₃.card = M_extra.card := by
      refine Finset.card_image_of_injOn ?_
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwM q₁ hq₁).1 (heq ▸ (hwM q₂ hq₂).1)
    have hS₁_sub_N2 : S₁ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hq_er, hwAq⟩ := Finset.mem_biUnion.mp hw
      have hqr : q ≠ r := (Finset.mem_erase.mp hq_er).1
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hwAq).1
      have hwCq : w ∈ C q := (Finset.mem_filter.mp hwAq).2
      have hw_ne : w ≠ v r := fun heq =>
        Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
      have hnvw : ¬ G.Adj (v r) w := by
        intro hadj
        rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
        · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
        · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
      exact mem_secondNeighbors.mpr ⟨hw_ne, hnvw, x, hxv.symm, hxw⟩
    have hS₂_sub_N2 : S₂ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hw
      exact (hwB q hqB).2
    have hS₃_sub_N2 : S₃ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hqM, rfl⟩ := Finset.mem_image.mp hw
      exact (hwM q hqM).2
    have hS₁₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨q₁, hq₁, hwAq₁⟩ := Finset.mem_biUnion.mp hw₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (heq ▸ (Finset.mem_erase.mp hq₁).2)
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne)
        (Finset.mem_filter.mp hwAq₁).2 (hwB q₂ hq₂).1
    have hS₁₃ : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₃
      obtain ⟨q₁, hq₁, hwAq₁⟩ := Finset.mem_biUnion.mp hw₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hw₃
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (hT'_sub (heq ▸ (Finset.mem_erase.mp hq₁).2))
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne)
        (Finset.mem_filter.mp hwAq₁).2 (hwM q₂ hq₂).1
    have hS₂₃ : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro w hw₂ hw₃
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hw₂
      obtain ⟨q₂, hq₂, hweq⟩ := Finset.mem_image.mp hw₃
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (heq ▸ (Finset.mem_sdiff.mp hq₁).1)
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwB q₁ hq₁).1 (hweq ▸ (hwM q₂ hq₂).1)
    have hunion_sub : S₁ ∪ (S₂ ∪ S₃) ⊆ secondNeighbors G (v r) :=
      Finset.union_subset hS₁_sub_N2 (Finset.union_subset hS₂_sub_N2 hS₃_sub_N2)
    have hcard_le := (Finset.card_le_card hunion_sub).trans (card_secondNeighbors_le_sigma G h hσ (v r))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS₁₂, hS₁₃⟩),
      Finset.card_union_of_disjoint hS₂₃, hS₁_card, hS₂_card, hS₃_card] at hcard_le
    omega
  have hsum_er_eq : ∑ r ∈ T', ∑ q ∈ T'.erase r, (A q).card = (t' - 1) * ∑ q ∈ T', (A q).card := by
    have hstep : ∀ r ∈ T', (∑ q ∈ T'.erase r, (A q).card) + (A r).card = ∑ q ∈ T', (A q).card :=
      fun r hr => Finset.sum_erase_add T' (fun q => (A q).card) hr
    have hsum1 := Finset.sum_congr rfl hstep
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
    change (∑ r ∈ T', ∑ q ∈ T'.erase r, (A q).card) + ∑ r ∈ T', (A r).card =
      t' * ∑ q ∈ T', (A q).card at hsum1
    have hsplit : t' * ∑ q ∈ T', (A q).card =
        (t' - 1) * ∑ q ∈ T', (A q).card + ∑ q ∈ T', (A q).card := by
      calc t' * ∑ q ∈ T', (A q).card
          = (t' - 1 + 1) * ∑ q ∈ T', (A q).card := by congr 1; omega
        _ = (t' - 1) * ∑ q ∈ T', (A q).card + ∑ q ∈ T', (A q).card := by rw [add_mul, one_mul]
    omega
  have he : (t' - 1) * (∑ r ∈ T', (A r).card) + t' * b + ∑ r ∈ T', (d r + 2 - (t' + b)) ≤ t' * σ := by
    have hsum := Finset.sum_le_sum fun r hr => hd_ineq r hr
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, hsum_er_eq] at hsum
    exact hsum
  have hsumD_le : ∑ r ∈ T', d r ≤ t' * s := by
    calc ∑ r ∈ T', d r ≤ ∑ _r ∈ T', s := Finset.sum_le_sum fun r hr => (hd_bounds r hr).2
      _ = t' * s := by rw [Finset.sum_const, smul_eq_mul]
  let SumA := ∑ r ∈ T', (A r).card
  let SumD := ∑ r ∈ T', d r
  let SumEx := ∑ r ∈ T', (d r + 2 - (t' + b))
  by_cases ht3 : t' = 3
  · have hT_3 : T'.card = 3 := ht3
    have hc' : 3 * (σ + 1) ≤ SumA + σ + SumD := by
      dsimp only [SumA, SumD]; rw [← ht3]; exact hc
    have he' : 2 * SumA + 3 * b + SumEx ≤ 3 * σ := by
      have h2t : 2 = t' - 1 := by omega
      calc 2 * SumA + 3 * b + SumEx
          = (t' - 1) * SumA + t' * b + SumEx := by rw [← h2t]; simp [ht3]
        _ ≤ t' * σ := he
        _ = 3 * σ := by rw [ht3]
    have hD' : SumD ≤ 3 * s := by
      dsimp only [SumD]; rw [← ht3]; exact hsumD_le
    dsimp only [σ] at hc' he'
    by_cases hb0 : b = 0
    · have hD_ex : SumD ≤ SumEx + 3 := by
        have hpt : ∀ r ∈ T', d r ≤ (d r + 2 - (t' + b)) + 1 := fun r hr => by
          have := (hd_bounds r hr).1
          omega
        have hs1 := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hT_3] at hs1
        dsimp only [SumD, SumEx]
        omega
      omega
    · have hb_le : b ≤ 1 := hB_card
      have hb1 : b = 1 := by omega
      have hD_ex : 2 * SumD ≤ SumEx + 3 * (s + 2) := by
        have hpt : ∀ r ∈ T', 2 * d r ≤ (d r + 2 - (t' + b)) + (s + 2) := fun r hr => by
          have := (hd_bounds r hr).2
          omega
        have hs1 := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hT_3] at hs1
        dsimp only [SumD, SumEx]
        omega
      omega
  · have ht4 : 4 ≤ t' := by omega
    by_contra hbad
    have h3s : 3 * s ≤ σ + 2 := by omega
    let k := t' - 1
    have hk3 : 3 ≤ k := by omega
    have htk : t' = k + 1 := by omega
    have hA_ub : k * SumA ≤ t' * σ := by
      dsimp only [k, SumA]
      omega
    have hc1 : t' * σ + t' ≤ SumA + σ + t' * s := by
      have htc : t' * (σ + 1) = t' * σ + t' := by ring
      dsimp only [SumA]
      omega
    have hc_mul : k * (t' * σ + t') ≤ k * SumA + k * σ + k * (t' * s) := by
      calc k * (t' * σ + t')
          ≤ k * (SumA + σ + t' * s) := Nat.mul_le_mul_left k hc1
        _ = k * SumA + k * σ + k * (t' * s) := by ring
    have hcomb : 3 * k * (t' * σ + t') ≤ 3 * t' * σ + 3 * k * σ + k * t' * (3 * s) := by
      have h1 : 3 * k * (t' * σ + t') ≤ 3 * (k * SumA + k * σ + k * (t' * s)) := by
        calc 3 * k * (t' * σ + t')
            = 3 * (k * (t' * σ + t')) := by ring
          _ ≤ 3 * (k * SumA + k * σ + k * (t' * s)) := Nat.mul_le_mul_left 3 hc_mul
      have h2 : 3 * (k * SumA) ≤ 3 * (t' * σ) := Nat.mul_le_mul_left 3 hA_ub
      linarith
    have hpoly : 3 * k * (t' * σ + t') ≤ 3 * t' * σ + 3 * k * σ + k * t' * (σ + 2) :=
      hcomb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k * t') h3s) _)
    rw [htk] at hpoly
    nlinarith

/-- **Universal Small-Scattering Obstruction**: In any nontrivial `2`-connected graph $G$
satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$, no separator of
size $s$ with $3s \le \sigma(G) + 2$ can leave $s + 2$ nonempty components. -/
theorem not_hasScatteringCut_of_three_mul_le_sigma_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {s : ℕ} (hs : 3 * s ≤ secondSmallestDegree G + 2) :
    ¬ HasScatteringCut G s := by
  classical
  intro hcut
  obtain ⟨s₀, ⟨S, C, hS_card, hC_ne, hC_disj_S, hC_pair, hC_nbrs⟩, hmin⟩ :=
    exists_min_scattering_cut G ⟨s, hcut⟩
  have hs₀_le : s₀ ≤ s := by
    by_contra hgt
    exact hmin s (Nat.lt_of_not_le hgt) hcut
  have hs₀_ge2 : 2 ≤ s₀ :=
    scattering_cut_size_ge_two_of_no_cut G h hno_cut hS_card hC_ne hC_disj_S hC_pair hC_nbrs
  have h3s₀ : 3 * s₀ ≤ secondSmallestDegree G + 2 := by omega
  let σ := secondSmallestDegree G
  let T : α → Finset (Fin (s₀ + 2)) := fun x =>
    Finset.univ.filter fun r : Fin (s₀ + 2) => ∃ v ∈ C r, G.Adj x v
  by_cases hgood : ∃ x ∈ S, ∀ r ∈ T x, ∃ v ∈ C r, G.Adj x v ∧ σ ≤ G.degree v
  · obtain ⟨x, hxS, hgood_x⟩ := hgood
    have hTx_ge3 : 3 ≤ (T x).card := by
      have hge := min_scattering_cut_vertex_touch_ge_three G hs₀_ge2 hS_card hC_ne hC_disj_S
        hC_pair hC_nbrs hmin hxS
      have hT_eq : T x = Finset.univ.filter (fun i : Fin (s₀ + 2) => ∃ w ∈ C i, G.Adj x w) := by
        ext i; simp [T]
      rw [hT_eq]
      exact hge
    have hB_emp : (T x \ T x).card ≤ 1 := by simp
    have hbad := min_scattering_cut_touch_core G h hσ hs₀_ge2 hS_card hC_ne hC_disj_S hC_pair
      hC_nbrs hmin hxS (T x) (T x) (fun r => by simp [T]) Finset.Subset.rfl hTx_ge3 hB_emp hgood_x
    omega
  · push Not at hgood
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀S⟩ := hS_ne
    obtain ⟨r₀, hr₀T, hr₀_lt⟩ := hgood x₀ hx₀S
    obtain ⟨w, hwCr₀, hx₀w⟩ := (Finset.mem_filter.mp hr₀T).2
    have hw_deg : G.degree w < σ := hr₀_lt w hwCr₀ hx₀w
    have hall_bad : ∀ x ∈ S, r₀ ∈ T x := by
      intro x hxS
      obtain ⟨r, hrT, hr_lt⟩ := hgood x hxS
      obtain ⟨w', hw'Cr, hxw'⟩ := (Finset.mem_filter.mp hrT).2
      have hw'_deg : G.degree w' < σ := hr_lt w' hw'Cr hxw'
      have hw'_eq : w' = w := by
        by_contra hne
        have hsub : ({w, w'} : Finset α) ⊆ Finset.univ.filter fun z => G.degree z < σ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_deg⟩
        have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
        rw [Finset.card_pair (Ne.symm hne)] at hc
        omega
      have hr_eq : r = r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hC_pair r r₀ hne) hw'Cr (hw'_eq ▸ hwCr₀)
      exact hr_eq ▸ hrT
    have hhigh_other : ∀ r : Fin (s₀ + 2), r ≠ r₀ → ∀ v ∈ C r, σ ≤ G.degree v := by
      intro r hrr₀ v hvCr
      by_contra hlt_v
      have hvw : v = w := by
        by_contra hne
        have hsub : ({w, v} : Finset α) ⊆ Finset.univ.filter fun z => G.degree z < σ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt_v⟩
        have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
        rw [Finset.card_pair (Ne.symm hne)] at hc
        omega
      exact Finset.disjoint_left.mp (hC_pair r r₀ hrr₀) hvCr (hvw ▸ hwCr₀)
    let R' : Finset (Fin (s₀ + 2)) := Finset.univ.erase r₀
    have hR'_card : R'.card = s₀ + 1 := by
      dsimp only [R']
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hdouble :
        ∑ x ∈ S, ((T x).erase r₀).card =
          ∑ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card := by
      have hL : ∀ x ∈ S, ((T x).erase r₀).card =
          ∑ r ∈ R', if ∃ v ∈ C r, G.Adj x v then 1 else 0 := by
        intro x _
        have hfilt : (T x).erase r₀ = R'.filter (fun r => ∃ v ∈ C r, G.Adj x v) := by
          ext r
          simp only [T, R', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [hfilt, Finset.card_filter]
      have hR : ∀ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card =
          ∑ x ∈ S, if ∃ v ∈ C r, G.Adj x v then 1 else 0 := by
        intro r _
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    have hsum_lb : 2 * s₀ + 2 ≤ ∑ x ∈ S, ((T x).erase r₀).card := by
      rw [hdouble]
      calc 2 * s₀ + 2
          = R'.card * 2 := by rw [hR'_card]; omega
        _ = ∑ _r ∈ R', 2 := (Finset.sum_const 2).symm
        _ ≤ ∑ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hge := scattering_cut_comp_touch_ge_two_of_no_cut G h hno_cut hC_ne hC_disj_S
              hC_pair hC_nbrs r
            convert hge
    have hex_x : ∃ x ∈ S, 3 ≤ ((T x).erase r₀).card := by
      by_contra hnone
      push Not at hnone
      have hsum_ub : ∑ x ∈ S, ((T x).erase r₀).card ≤ 2 * s₀ := by
        calc ∑ x ∈ S, ((T x).erase r₀).card
            ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x hx => Nat.lt_succ_iff.mp (hnone x hx)
          _ = S.card * 2 := Finset.sum_const 2
          _ = 2 * s₀ := by rw [hS_card]; ring
      omega
    obtain ⟨x, hxS, hx_ge3⟩ := hex_x
    have hB_le1 : (T x \ (T x).erase r₀).card ≤ 1 := by
      have hsub : T x \ (T x).erase r₀ ⊆ {r₀} := by
        intro r hr
        have hm := Finset.mem_sdiff.mp hr
        by_contra hne
        exact hm.2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hm.1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton r₀).le
    have hT'_deg : ∀ r ∈ (T x).erase r₀, ∃ v ∈ C r, G.Adj x v ∧ σ ≤ G.degree v := by
      intro r hr
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have hrT : r ∈ T x := (Finset.mem_erase.mp hr).2
      obtain ⟨v, hvCr, hxv⟩ := (Finset.mem_filter.mp hrT).2
      exact ⟨v, hvCr, hxv, hhigh_other r hne v hvCr⟩
    have hbad := min_scattering_cut_touch_core G h hσ hs₀_ge2 hS_card hC_ne hC_disj_S hC_pair
      hC_nbrs hmin hxS (T x) ((T x).erase r₀) (fun r => by simp [T])
      (Finset.erase_subset r₀ (T x)) hx_ge3 hB_le1 hT'_deg
    omega

/-- Corollary: for all `σ(G) ≥ 4`, no `2`-connected WOWII 189 graph has a `2`-scattering cut. -/
theorem not_hasScatteringCut_two_of_sigma_ge_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ4 : 4 ≤ secondSmallestDegree G) :
    ¬ HasScatteringCut G 2 :=
  not_hasScatteringCut_of_three_mul_le_sigma_add_two G h hσ hno_cut (by omega)

/-- Corollary: for all `σ(G) ≥ 7`, no `2`-connected WOWII 189 graph has a `3`-scattering cut. -/
theorem not_hasScatteringCut_three_of_sigma_ge_seven [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ7 : 7 ≤ secondSmallestDegree G) :
    ¬ HasScatteringCut G 3 :=
  not_hasScatteringCut_of_three_mul_le_sigma_add_two G h hσ hno_cut (by omega)

end MinimalScatteringCut

end Scattering

end Wowii189
