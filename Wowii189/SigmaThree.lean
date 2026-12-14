module

public import Wowii189.CutVertexFull
public import Wowii189.DiamTwo
public import Wowii189.OrderBound
public import Wowii189.OrderTwoSigmaAddThree
public import Wowii189.SecondNeighborhood

/-!
# Complete $\sigma(G) = 3$ Resolution of WOWII Conjecture 189

Proves `conjecture189_of_sigma_eq_three` unconditionally on branch `feat/full-resolution`:
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and $\sigma(G) = 3$
admits a Hamiltonian path.

## Proof
1. Reduce to $2$-connected $G$ of order $|V(G)| \ge 10$ (via `conjecture189_of_cutVertex` and
   `conjecture189_of_card_le_two_sigma_add_three`).
2. For a longest path $P = p_0 p_1 \cdots p_L$, prove that every connected component $H$ of
   $G - V(P)$ has size $|H| = 1$ (`complComp_card_eq_one_of_sigma_three`), using the universal
   second-neighborhood and component-attachment bounds from `SecondNeighborhood.lean`.
3. Consequently every $w \notin V(P)$ satisfies $N(w) \subseteq V(P)$, hence $\deg(w) < 3$ and
   therefore $\deg(w) = 2$. Since at most one vertex can have degree $< 3$, $|V(G) \setminus V(P)| = 1$.
4. By `card_le_three_sigma_add_one_of_exists_degree_two`, $|V(G)| \le 10$, forcing $|V(G)| = 10$
   and $L = 8$, with unique outside vertex $w_0$ of degree $2$ and $|N_2(w_0)| \le 3$.
5. This pins $N(w_0) = \{p_i, p_{i+2}\}$ ($1 \le i \le 5$) and $N_2(w_0) = \{p_{i-1}, p_{i+1}, p_{i+3}\}$,
   reducing by path reversal to $i \in \{1, 2, 3\}$, each eliminated by Pósa cycle-cross
   and `secondNeighbors` counting (`case_L8_i_le_three`).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SigmaThree

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma two_le_degree_of_two_connected_s3 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hcard3 : 3 ≤ Fintype.card α)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (v : α) : 2 ≤ G.degree v := by
  have hpos : 0 < G.degree v := h.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hcard1 : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree]; exact hdeg1
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
  have hvc : v ≠ c := by
    have hcmem : c ∈ G.neighborFinset v := by rw [hc_eq]; exact Finset.mem_singleton_self c
    exact G.ne_of_adj ((G.mem_neighborFinset v c).mp hcmem)
  have hex_w : ∃ w : α, w ≠ v ∧ w ≠ c := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset α) ⊆ {v, c} := fun x _ => by
      by_cases hxv : x = v
      · simp [hxv]
      · simp [hnone x hxv]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_pair hvc] at hcard_le
    omega
  obtain ⟨w, hwv, hwc⟩ := hex_w
  obtain ⟨q⟩ := (h2conn c).preconnected ⟨v, hvc⟩ ⟨w, hwc⟩
  match q with
  | .nil => exact hwv rfl
  | .cons (v := x) hvx _ =>
      have hadj : G.Adj v x.1 := hvx
      have hx_mem : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hadj
      rw [hc_eq, Finset.mem_singleton] at hx_mem
      exact x.2 hx_mem

/-- Every connected component of `G - V(P)` has size `1` when `σ(G) = 3`. -/
private lemma complComp_card_eq_one_of_sigma_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : secondSmallestDegree G = 3)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support) :
    (complComp G p w₀).card = 1 := by
  classical
  let H := complComp G p w₀
  have hw₀_H : w₀ ∈ H := mem_complComp_self G hw₀
  by_contra hne1
  have hcard1 : 1 ≤ H.card := Finset.card_pos.mpr ⟨w₀, hw₀_H⟩
  dsimp only [H] at hcard1
  have hcard2 : 2 ≤ H.card := by dsimp only [H]; omega
  obtain ⟨w₁, hw₁_H, w₂, hw₂_H, hw₁₂, hbd₁, hbd₂⟩ :=
    two_boundary_verts_of_two_connected G h h2conn hw₀ hcard2
  obtain ⟨w, hw_H, w_other, hw_other_H, hw_ne_other, hdeg_w, ⟨x₀, hx₀_supp, hwx₀⟩,
      ⟨y_other, hy_supp, hw_other_y⟩⟩ :
      ∃ w ∈ H, ∃ w_other ∈ H, w ≠ w_other ∧ 3 ≤ G.degree w ∧
        (∃ x ∈ p.support, G.Adj w x) ∧ (∃ y ∈ p.support, G.Adj w_other y) := by
    by_cases h1 : 3 ≤ G.degree w₁
    · exact ⟨w₁, hw₁_H, w₂, hw₂_H, hw₁₂, h1, hbd₁, hbd₂⟩
    · have h2 : 3 ≤ G.degree w₂ := by
        by_contra h2lt
        have hsub : ({w₁, w₂} : Finset α) ⊆
            Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hw₁₂] at hc
        have hlt1 := card_degree_lt_sigma_le_one G
        omega
      exact ⟨w₂, hw₂_H, w₁, hw₁_H, hw₁₂.symm, h2, hbd₂, hbd₁⟩
  have hw_nmem : w ∉ p.support := complComp_disjoint_support hw_H

  -- Helper: if `S ⊆ N_2(w) ∩ V(P)` has card 3 and no `z ∈ H ∩ N(w)` touches `S`, `False`.
  have absurd_of_three_N2_on_path :
      ∀ S : Finset α, S ⊆ secondNeighbors G w ∩ p.support.toFinset → S.card = 3 →
        (∀ z ∈ H, G.Adj w z → ∀ v ∈ S, ¬ G.Adj z v) → False := by
    intro S hS_sub hS_card hno_adj
    have hS_N2 : S ⊆ secondNeighbors G w := hS_sub.trans Finset.inter_subset_left
    have hN2_le : (secondNeighbors G w).card ≤ 3 := by
      have := card_secondNeighbors_le_sigma G h hσ w; omega
    have hS_eq : S = secondNeighbors G w :=
      Finset.eq_of_subset_of_card_le hS_N2 (by omega)
    have hall_adj : ∀ z ∈ H, z ≠ w → G.Adj w z := by
      intro z hz_H hzw
      let Good : ℕ → Prop := fun d => ∃ q : G.Walk w z, q.length = d ∧ ∀ u ∈ q.support, u ∉ p.support
      have hex_d : ∃ d, Good d := by
        obtain ⟨q, _, hq⟩ := exists_disjoint_path_of_mem_complComp hw_H hz_H
        exact ⟨q.length, q, rfl, hq⟩
      let dmin := Nat.find hex_d
      obtain ⟨q, hq_len, hq_disj⟩ := Nat.find_spec hex_d
      have hd_pos : 1 ≤ dmin := by
        by_contra h0
        have hd0 : dmin = 0 := by omega
        have hql0 : q.length = 0 := by omega
        cases q with
        | nil => exact hzw rfl
        | cons _ _ => simp at hql0
      by_cases hd1 : dmin = 1
      · have hq_len1 : q.length = 1 := by omega
        have hstep := q.adj_getVert_succ (i := 0) (by omega)
        have hq0 : q.getVert 0 = w := Walk.getVert_zero q
        have hq1 : q.getVert 1 = z := by rw [← hq_len1, Walk.getVert_length q]
        simpa [hq0, hq1] using hstep
      · have hd2 : 2 ≤ dmin := by omega
        have hq_ge2 : 2 ≤ q.length := by omega
        obtain ⟨_, hw_u1, q_tail, _, hqtail_len, _, _, hget_tail⟩ :=
          walk_split_at_path q 0 (by omega)
        have hqtail_ge1 : 1 ≤ q_tail.length := by omega
        obtain ⟨_, hu1_u2, q₂, _, hq₂_len, _, _, hget₂⟩ :=
          walk_split_at_path q_tail 0 (by omega)
        let u₁ := q.getVert 1
        let u₂ := q.getVert 2
        have hstep1 : q_tail.getVert 0 = u₁ := by
          rw [Walk.getVert_zero]
        have hstep2 : q_tail.getVert 1 = u₂ := by
          have := hget_tail 1 (by omega)
          simpa using this
        have hwu₁ : G.Adj w u₁ := by
          have h0 := q.adj_getVert_succ (i := 0) (by omega)
          rwa [Walk.getVert_zero] at h0
        have hu₁u₂ : G.Adj u₁ u₂ := by
          have h1 := q.adj_getVert_succ (i := 1) (by omega)
          exact h1
        have hu₂_nmem : u₂ ∉ p.support := hq_disj u₂ (Walk.getVert_mem_support q 2)
        have hu₂_nS : u₂ ∉ S := fun hm =>
          hu₂_nmem (List.mem_toFinset.mp (Finset.mem_inter.mp (hS_sub hm)).2)
        have hu₂_sub_disj : ∀ t ∈ q₂.support, t ∉ p.support := by
          intro t ht
          obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp ht
          have ht_tail : t = q_tail.getVert (0 + 1 + k) := by
            rw [← hk_eq]; exact hget₂ k hk_le
          have ht_q : t = q.getVert (0 + 1 + (0 + 1 + k)) := by
            rw [ht_tail]; exact hget_tail (0 + 1 + k) (by omega)
          rw [ht_q]
          exact hq_disj _ (Walk.getVert_mem_support q _)
        have hu₂_q₂ : q_tail.getVert (0 + 1) = u₂ := hstep2
        have hu₂_ne_w : u₂ ≠ w := by
          intro heq
          have hlt : q₂.length < dmin := by omega
          have hmin_spec := Nat.find_min hex_d hlt
          let q₂' : G.Walk w z := q₂.copy (hu₂_q₂.trans heq) rfl
          refine hmin_spec ⟨q₂', by simp [q₂', Walk.length_copy], fun t ht => ?_⟩
          rw [Walk.support_copy] at ht
          exact hu₂_sub_disj t ht
        have hnw_u₂ : ¬ G.Adj w u₂ := by
          intro hadj
          let q₂' : G.Walk u₂ z := q₂.copy hu₂_q₂ rfl
          have hlt : (Walk.cons hadj q₂').length < dmin := by
            simp only [Walk.length_cons, q₂', Walk.length_copy]
            omega
          have hmin_spec := Nat.find_min hex_d hlt
          refine hmin_spec ⟨Walk.cons hadj q₂', rfl, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hw_nmem
          · rw [Walk.support_copy] at ht'
            exact hu₂_sub_disj t ht'
        have hu₂_N2 : u₂ ∈ secondNeighbors G w :=
          mem_secondNeighbors.mpr ⟨hu₂_ne_w, hnw_u₂, u₁, hwu₁, hu₁u₂⟩
        rw [← hS_eq] at hu₂_N2
        exact absurd hu₂_N2 hu₂_nS
    have hww_other : G.Adj w w_other := hall_adj w_other hw_other_H hw_ne_other.symm
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp
    have hw_other_k : G.Adj w_other (p.getVert k) := hk_eq ▸ hw_other_y
    have hw_other_nmem : w_other ∉ p.support := complComp_disjoint_support hw_other_H
    have hk0 : k ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw_other_nmem
        ((h0 ▸ Walk.getVert_zero p) ▸ hw_other_k)
    have hkL : k ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw_other_nmem
        ((hL ▸ Walk.getVert_length p) ▸ hw_other_k)
    by_cases hwk : G.Adj w (p.getVert k)
    · have hsub_att : ({w, w_other} : Finset α) ⊆ H.filter fun u => G.Adj u (p.getVert k) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨hw_H, hwk⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨hw_other_H, hw_other_k⟩
      have hc2 := Finset.card_le_card hsub_att
      rw [Finset.card_pair hw_ne_other] at hc2
      have hbd := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
        hp_pos hw₀ (by omega : 0 < k) (by omega : k < p.length) ⟨w, hw_H, hwk⟩
      dsimp only [H] at hc2
      omega
    · have hy_ne_w : p.getVert k ≠ w := fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p k)
      have hy_N2 : p.getVert k ∈ secondNeighbors G w :=
        mem_secondNeighbors.mpr ⟨hy_ne_w, hwk, w_other, hww_other, hw_other_k⟩
      rw [← hS_eq] at hy_N2
      exact hno_adj w_other hw_other_H hww_other (p.getVert k) hy_N2 hw_other_k

  -- Count neighbors of `w` on `P`
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx₀_supp
  have hI_ne : I.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₀_eq ▸ hwx₀⟩⟩
  have hI_card_pos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hI_le2 : I.card ≤ 2 := by
    have h1 := card_secondNeighbors_on_path_ge_deg_add_one hmax hp hlen hw_nmem hI_ne
    have h2 : ((secondNeighbors G w) ∩ p.support.toFinset).card ≤ (secondNeighbors G w).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h3 := card_secondNeighbors_le_sigma G h hσ w
    dsimp only [I] at *
    omega
  have hI_cases : I.card = 2 ∨ I.card = 1 := by omega
  rcases hI_cases with hI2 | hI1
  · let imax := I.max' hI_ne
    have himax_mem : imax ∈ I := Finset.max'_mem I hI_ne
    have himax_lt : imax < p.length := (hI_bounds imax himax_mem).2
    have himax_adj : G.Adj w (p.getVert imax) := (Finset.mem_filter.mp himax_mem).2
    let predImg := I.image fun i => p.getVert (i - 1)
    have hp_imax1_nmem : p.getVert (imax + 1) ∉ predImg := by
      intro hmem
      obtain ⟨i, hiI, heq⟩ := Finset.mem_image.mp hmem
      have hi_le : i ≤ imax := Finset.le_max' I i hiI
      have hi_b := hI_bounds i hiI
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hpred_card : predImg.card = I.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i hi
      have hj_b := hI_bounds j hj
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    let S := insert (p.getVert (imax + 1)) predImg
    have hS_sub : S ⊆ secondNeighbors G w ∩ p.support.toFinset := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv_pred
      · have hv_supp : p.getVert (imax + 1) ∈ p.support := Walk.getVert_mem_support p _
        have hvw : p.getVert (imax + 1) ≠ w := fun heq => hw_nmem (heq ▸ hv_supp)
        have hnadj : ¬ G.Adj w (p.getVert (imax + 1)) :=
          longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem himax_lt himax_adj
        exact Finset.mem_inter.mpr
          ⟨mem_secondNeighbors.mpr
            ⟨hvw, hnadj, p.getVert imax, himax_adj, p.adj_getVert_succ himax_lt⟩,
           List.mem_toFinset.mpr hv_supp⟩
      · obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hv_pred
        have hi_b := hI_bounds i hiI
        have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
        have hv_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
        have hvw : p.getVert (i - 1) ≠ w := fun heq => hw_nmem (heq ▸ hv_supp)
        have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
          intro hadj
          have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem (by omega) hadj
          have hstep : i - 1 + 1 = i := by omega
          exact hbad (hstep ▸ hwi)
        have hpath_edge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have h := p.adj_getVert_succ (i := i - 1) (by omega)
          have hstep : i - 1 + 1 = i := by omega
          exact (hstep ▸ h).symm
        exact Finset.mem_inter.mpr
          ⟨mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert i, hwi, hpath_edge⟩,
           List.mem_toFinset.mpr hv_supp⟩
    have hS_card : S.card = 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hp_imax1_nmem, hpred_card, hI2]
    refine absurd_of_three_N2_on_path S hS_sub hS_card ?_
    intro z hz_H hwz v hvS
    have hwz_path : (Walk.cons hwz .nil : G.Walk w z).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hwz.ne])
    have hwz_disj : ∀ u ∈ (Walk.cons hwz .nil : G.Walk w z).support, u ∉ p.support := by
      intro u hu
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hw_nmem
      · exact complComp_disjoint_support hz_H
    rcases Finset.mem_insert.mp hvS with rfl | hv_pred
    · exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hwz_path hwz_disj
        himax_lt himax_adj
    · obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hv_pred
      have hi_b := hI_bounds i hiI
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
      intro hzi1
      have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hwz_path.reverse
        (fun u hu => hwz_disj u (by rw [Walk.support_reverse, List.mem_reverse] at hu; exact hu))
        (by omega : i - 1 < p.length) hzi1
      have hstep : i - 1 + 1 = i := by omega
      exact hbad (hstep ▸ hwi)
  · -- I.card = 1: unique neighbor p_i on P
    obtain ⟨i, hI_eq⟩ := Finset.card_eq_one.mp hI1
    have hiI : i ∈ I := by rw [hI_eq]; exact Finset.mem_singleton_self i
    have hi_b := hI_bounds i hiI
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hwn_unique : ∀ v ∈ p.support, G.Adj w v → v = p.getVert i := by
      intro v hv_supp hwv
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
      have hjI : j ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_eq ▸ hwv⟩
      rw [hI_eq, Finset.mem_singleton] at hjI
      rw [← hj_eq, hjI]
    have h_nbr_H : G.neighborFinset w ⊆ insert (p.getVert i) (H.filter fun z => G.Adj w z) := by
      intro u hu
      have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
      by_cases hu_supp : u ∈ p.support
      · rw [hwn_unique u hu_supp hwu]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨complComp_adj_mem hw_H hu_supp hwu, hwu⟩)
    have h_Hnbr_ge2 : 2 ≤ (H.filter fun z => G.Adj w z).card := by
      have hc := Finset.card_le_card h_nbr_H
      rw [G.card_neighborFinset_eq_degree] at hc
      have hi_le := Finset.card_insert_le (p.getVert i) (H.filter fun z => G.Adj w z)
      omega
    have h_Hnbr_sub_N2 : H.filter (fun z => G.Adj w z) ⊆
        secondNeighbors G (p.getVert i) \ p.support.toFinset := by
      intro z hz
      have hz_H : z ∈ H := (Finset.mem_filter.mp hz).1
      have hwz : G.Adj w z := (Finset.mem_filter.mp hz).2
      have hz_nmem : z ∉ p.support := complComp_disjoint_support hz_H
      have hzne : z ≠ p.getVert i := fun heq => hz_nmem (heq ▸ Walk.getVert_mem_support p i)
      have hnadj : ¬ G.Adj (p.getVert i) z := by
        intro hiz
        have hsub_att : ({w, z} : Finset α) ⊆ H.filter fun u => G.Adj u (p.getVert i) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨hw_H, hwi⟩
          · rw [Finset.mem_singleton.mp hu']
            exact Finset.mem_filter.mpr ⟨hz_H, hiz.symm⟩
        have hc2 := Finset.card_le_card hsub_att
        rw [Finset.card_pair hwz.ne] at hc2
        have hbd := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
          hp_pos hw₀ (by omega : 0 < i) hi_b.2 ⟨w, hw_H, hwi⟩
        dsimp only [H] at hc2
        omega
      exact Finset.mem_sdiff.mpr
        ⟨mem_secondNeighbors.mpr ⟨hzne, hnadj, w, hwi.symm, hwz⟩,
         fun hm => hz_nmem (List.mem_toFinset.mp hm)⟩
    have hP_le1 : ((secondNeighbors G (p.getVert i)) ∩ p.support.toFinset).card ≤ 1 := by
      have hdisj : Disjoint (secondNeighbors G (p.getVert i) \ p.support.toFinset)
          (secondNeighbors G (p.getVert i) ∩ p.support.toFinset) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hsub_tot : (secondNeighbors G (p.getVert i) \ p.support.toFinset) ∪
          (secondNeighbors G (p.getVert i) ∩ p.support.toFinset) ⊆ secondNeighbors G (p.getVert i) :=
        Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
      have hc_part := Finset.card_le_card hsub_tot
      rw [Finset.card_union_of_disjoint hdisj] at hc_part
      have hc_N2 := card_secondNeighbors_le_sigma G h hσ (p.getVert i)
      have hc_sdiff := Finset.card_le_card h_Hnbr_sub_N2
      omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter fun z => G.Adj w z).card)
    have hz₀_H : z₀ ∈ H := (Finset.mem_filter.mp hz₀).1
    have hwz₀ : G.Adj w z₀ := (Finset.mem_filter.mp hz₀).2
    have hi_mid := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen
      hw_nmem (complComp_disjoint_support hz₀_H) hwz₀ (by omega) hwi
    have hnot_both : ¬ ((∃ l < i, ¬ G.Adj (p.getVert i) (p.getVert l)) ∧
        (∃ r, i < r ∧ r ≤ p.length ∧ ¬ G.Adj (p.getVert i) (p.getVert r))) := by
      rintro ⟨hl, hr⟩
      have hge2 := card_secondNeighbors_on_path_ge_two_of_nonadj_both_sides hp hi_b.1 hi_b.2 hl hr
      omega
    have hno_wz_S : ∀ z ∈ H, G.Adj w z →
        ∀ v ∈ ({p.getVert 0, p.getVert (i - 1), p.getVert (i + 1), p.getVert p.length} : Finset α),
          ¬ G.Adj z v := by
      intro z hz_H hwz v hv
      have hz_nmem : z ∉ p.support := complComp_disjoint_support hz_H
      have hwz_path : (Walk.cons hwz .nil : G.Walk w z).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hwz.ne])
      have hwz_disj : ∀ u ∈ (Walk.cons hwz .nil : G.Walk w z).support, u ∉ p.support := by
        intro u hu
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hw_nmem
        · exact hz_nmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · rw [Walk.getVert_zero]
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hz_nmem
      · intro hzm
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hwz_path.reverse
          (fun u hu => hwz_disj u (by rw [Walk.support_reverse, List.mem_reverse] at hu; exact hu))
          (by omega : i - 1 < p.length) hzm
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      · exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hwz_path hwz_disj
          hi_b.2 hwi
      · rw [Walk.getVert_length]
        exact longestPath_not_adj_end_of_not_mem hmax hp hlen hz_nmem
    have hwn_0 : ¬ G.Adj w (p.getVert 0) :=
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw_nmem ∘
        (by rw [Walk.getVert_zero]; exact id)
    have hwn_L : ¬ G.Adj w (p.getVert p.length) :=
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw_nmem ∘
        (by rw [Walk.getVert_length]; exact id)
    have hwn_im1 : ¬ G.Adj w (p.getVert (i - 1)) := by
      intro hadj
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem (by omega) hadj
      have hstep : i - 1 + 1 = i := by omega
      exact hbad (hstep ▸ hwi)
    have hwn_ip1 : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem hi_b.2 hwi
    rw [not_and_or] at hnot_both
    rcases hnot_both with hl_all | hr_all
    · push Not at hl_all
      let S : Finset α := {p.getVert 0, p.getVert (i - 1), p.getVert (i + 1)}
      have hd01 : p.getVert 0 ≠ p.getVert (i - 1) := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hd02 : p.getVert 0 ≠ p.getVert (i + 1) := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hd12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hS_card : S.card = 3 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hd01, hd02⟩), Finset.card_pair hd12]
      have hS_sub : S ⊆ secondNeighbors G w ∩ p.support.toFinset := by
        intro v hv
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p 0),
               hwn_0, p.getVert i, hwi, hl_all 0 (by omega)⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p 0)⟩
        · have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
            have h := p.adj_getVert_succ (i := i - 1) (by omega)
            have hstep : i - 1 + 1 = i := by omega
            exact (hstep ▸ h).symm
          exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p (i - 1)),
               hwn_im1, p.getVert i, hwi, hpe⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p (i - 1))⟩
        · exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p (i + 1)),
               hwn_ip1, p.getVert i, hwi, p.adj_getVert_succ hi_b.2⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p (i + 1))⟩
      exact absurd_of_three_N2_on_path S hS_sub hS_card fun z hz hwz v hv =>
        hno_wz_S z hz hwz v (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
    · push Not at hr_all
      let S : Finset α := {p.getVert (i - 1), p.getVert (i + 1), p.getVert p.length}
      have hd12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hd1L : p.getVert (i - 1) ≠ p.getVert p.length := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) le_rfl heq; omega
      have hd2L : p.getVert (i + 1) ≠ p.getVert p.length := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) le_rfl heq; omega
      have hS_card : S.card = 3 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hd12, hd1L⟩), Finset.card_pair hd2L]
      have hS_sub : S ⊆ secondNeighbors G w ∩ p.support.toFinset := by
        intro v hv
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
            have h := p.adj_getVert_succ (i := i - 1) (by omega)
            have hstep : i - 1 + 1 = i := by omega
            exact (hstep ▸ h).symm
          exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p (i - 1)),
               hwn_im1, p.getVert i, hwi, hpe⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p (i - 1))⟩
        · exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p (i + 1)),
               hwn_ip1, p.getVert i, hwi, p.adj_getVert_succ hi_b.2⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p (i + 1))⟩
        · exact Finset.mem_inter.mpr
            ⟨mem_secondNeighbors.mpr
              ⟨fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p p.length),
               hwn_L, p.getVert i, hwi, hr_all p.length hi_b.2 le_rfl⟩,
             List.mem_toFinset.mpr (Walk.getVert_mem_support p p.length)⟩
      exact absurd_of_three_N2_on_path S hS_sub hS_card fun z hz hwz v hv =>
        hno_wz_S z hz hwz v (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)

/-- Eliminates `L = 8`, `W = {w₀}`, `deg(w₀) = 2`, `N(w₀) = {p_i, p_{i+2}}` for `1 ≤ i ≤ 3`. -/
private lemma case_L8_i_le_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : secondSmallestDegree G = 3)
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ 8)
    {a b w₀ : α} (p : G.Walk a b) (hp : p.IsPath) (hlen : p.length = 8)
    (hw₀ : w₀ ∉ p.support)
    (huniv : insert w₀ p.support.toFinset = Finset.univ)
    (hdegP : ∀ v ∈ p.support, 3 ≤ G.degree v)
    (hdeg_w : G.degree w₀ = 2)
    (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hwi : G.Adj w₀ (p.getVert i)) (hwi2 : G.Adj w₀ (p.getVert (i + 2)))
    (hN2_eq : secondNeighbors G w₀ =
      {p.getVert (i - 1), p.getVert (i + 1), p.getVert (i + 3)}) : False := by
  classical
  have hwn_sub : ∀ x : α, G.Adj w₀ x → x = p.getVert i ∨ x = p.getVert (i + 2) := by
    intro x hwx
    by_contra hnone
    push Not at hnone
    have hdiff : p.getVert i ≠ p.getVert (i + 2) := fun heq => by
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hsub : ({p.getVert i, p.getVert (i + 2), x} : Finset α) ⊆ G.neighborFinset w₀ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (G.mem_neighborFinset w₀ _).mpr hwi
      · exact (G.mem_neighborFinset w₀ _).mpr hwi2
      · exact (G.mem_neighborFinset w₀ _).mpr hwx
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hdiff, Ne.symm hnone.1]),
      Finset.card_pair (Ne.symm hnone.2), G.card_neighborFinset_eq_degree, hdeg_w] at hc
    omega
  have h_nbr_i_sub : ∀ u ∈ ({p.getVert i, p.getVert (i + 2)} : Finset α), ∀ x : α, G.Adj u x →
      x ∈ ({w₀, p.getVert (i - 1), p.getVert i, p.getVert (i + 1),
        p.getVert (i + 2), p.getVert (i + 3)} : Finset α) := by
    intro u hu x hux
    have hwu : G.Adj w₀ u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hwi
      · exact hwi2
    by_cases hxw : x = w₀
    · simp [hxw]
    · by_cases hwx : G.Adj w₀ x
      · rcases hwn_sub x hwx with rfl | rfl <;> simp
      · have hx_N2 : x ∈ secondNeighbors G w₀ :=
          mem_secondNeighbors.mpr ⟨hxw, hwx, u, hwu, hux⟩
        rw [hN2_eq] at hx_N2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_N2 ⊢
        tauto
  let A : Finset (Fin 8) := Finset.univ.filter fun j => G.Adj a (p.getVert (j.1 + 1))
  let B : Finset (Fin 8) := Finset.univ.filter fun j => G.Adj b (p.getVert j.1)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have ha' : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkA).2
    have hb' : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkB).2
    obtain ⟨a', b', q, hq_path, hq_len⟩ :=
      exists_longer_path_of_cycle_cross p hp hw₀ (Walk.getVert_mem_support p i) hwi
        (by omega : k.1 < p.length) hb' ha'
    have hle := hmax a' b' q hq_path
    omega
  have hA_card_ge : 3 ≤ A.card := by
    have hdeg_a : 3 ≤ G.degree a := hdegP a p.start_mem_support
    have hbij : A.card = G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => p.getVert (j.1 + 1)) ?_ ?_ ?_
      · intro j hj
        exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        ext
        exact Nat.succ_inj.mp (getVert_inj_of_isPath hp (by omega) (by omega) heq)
      · intro v hv
        have hav : G.Adj a v := (G.mem_neighborFinset a v).mp hv
        have hv_ne_w : v ≠ w₀ := fun heq =>
          longestPath_not_adj_start_of_not_mem hmax hp hlen hw₀ (heq ▸ hav).symm
        have hv_supp : v ∈ p.support := by
          have := huniv ▸ Finset.mem_univ v
          rw [Finset.mem_insert, List.mem_toFinset] at this
          exact this.resolve_left hv_ne_w
        obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
        have hk0 : k ≠ 0 := by
          intro h0; subst h0
          rw [Walk.getVert_zero] at hk_eq
          exact hav.ne hk_eq
        refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hstep : k - 1 + 1 = k := by omega
          rw [hstep, hk_eq]; exact hav
        · have hstep : k - 1 + 1 = k := by omega
          rw [hstep, hk_eq]
    omega
  have hB_card_ge : 3 ≤ B.card := by
    have hdeg_b : 3 ≤ G.degree b := hdegP b p.end_mem_support
    have hbij : B.card = G.degree b := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => p.getVert j.1) ?_ ?_ ?_
      · intro j hj
        exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        ext
        exact getVert_inj_of_isPath hp (by omega) (by omega) heq
      · intro v hv
        have hbv : G.Adj b v := (G.mem_neighborFinset b v).mp hv
        have hv_ne_w : v ≠ w₀ := fun heq =>
          longestPath_not_adj_end_of_not_mem hmax hp hlen hw₀ (heq ▸ hbv).symm
        have hv_supp : v ∈ p.support := by
          have := huniv ▸ Finset.mem_univ v
          rw [Finset.mem_insert, List.mem_toFinset] at this
          exact this.resolve_left hv_ne_w
        obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
        have hk8 : k ≠ 8 := by
          intro h8; subst h8
          rw [← hlen, Walk.getVert_length] at hk_eq
          exact hbv.ne hk_eq
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_eq ▸ hbv⟩, hk_eq⟩
    omega
  have ha_step : (⟨0, by omega⟩ : Fin 8) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  have hnab : ¬ G.Adj a b := by
    intro hab
    have hb0 : (⟨0, by omega⟩ : Fin 8) ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Walk.getVert_zero] using hab.symm
    exact Finset.disjoint_left.mp hAB_disj ha_step hb0
  have ha_n8 : ¬ G.Adj a (p.getVert 8) := by
    intro hadj
    rw [← hlen, Walk.getVert_length] at hadj
    exact hnab hadj
  have hb_n0 : ¬ G.Adj b (p.getVert 0) := by
    intro hadj
    rw [Walk.getVert_zero] at hadj
    exact hnab hadj.symm
  have hi_eq2_3_of : i = 2 ∨ i = 3 →
      ¬ G.Adj a (p.getVert i) ∧ ¬ G.Adj a (p.getVert (i + 2)) ∧
      ¬ G.Adj b (p.getVert i) ∧ ¬ G.Adj b (p.getVert (i + 2)) := by
    intro hi23
    have hb_eq : b = p.getVert 8 := (hlen ▸ Walk.getVert_length p).symm
    have ha_eq : a = p.getVert 0 := (Walk.getVert_zero p).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hadj
      have hmem := h_nbr_i_sub (p.getVert i) (by simp) a hadj.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.start_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
    · intro hadj
      have hmem := h_nbr_i_sub (p.getVert (i + 2)) (by simp) a hadj.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.start_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (ha_eq.symm.trans h1); omega
    · intro hadj
      have hmem := h_nbr_i_sub (p.getVert i) (by simp) b hadj.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.end_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
    · intro hadj
      have hmem := h_nbr_i_sub (p.getVert (i + 2)) (by simp) b hadj.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.end_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
  have ha_nip1 : ¬ G.Adj a (p.getVert (i + 1)) :=
    longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw₀ (by omega) hwi
  have ha_nip3 : ¬ G.Adj a (p.getVert (i + 3)) :=
    longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw₀ (by omega) hwi2
  have hb_nim1 : ¬ G.Adj b (p.getVert (i - 1)) :=
    longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw₀ hi1 (by omega) hwi
  have hb_nip1 : ¬ G.Adj b (p.getVert (i + 1)) := by
    have h := longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw₀
      (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ p.length) hwi2
    simpa [Nat.add_sub_cancel] using h

  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · -- Case i = 1: N(w₀) = {p_1, p_3}, N_2(w₀) = {p_0, p_2, p_4}
    have hb_n1 : ¬ G.Adj b (p.getVert 1) := by
      intro hadj
      have hmem := h_nbr_i_sub (p.getVert 1) (by simp) b hadj.symm
      have hb_eq : b = p.getVert 8 := (hlen ▸ Walk.getVert_length p).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.end_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
    have hb_n3 : ¬ G.Adj b (p.getVert 3) := by
      intro hadj
      have hmem := h_nbr_i_sub (p.getVert 3) (by simp) b hadj.symm
      have hb_eq : b = p.getVert 8 := (hlen ▸ Walk.getVert_length p).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1 | h1 | h1 | h1
      · exact hw₀ p.end_mem_support
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
      · have := getVert_inj_of_isPath hp (by omega) (by omega) (hb_eq.symm.trans h1); omega
    let Mid : Finset (Fin 8) := {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
    have hB_sub : B ⊆ insert ⟨7, by omega⟩ Mid := by
      intro k hk
      have hbk : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hbk
      · exact absurd hbk hb_n0
      · exact absurd hbk hb_n1
      · exact absurd hbk hb_nip1
      · exact absurd hbk hb_n3
      · simp [Mid]
      · simp [Mid]
      · simp [Mid]
      · simp [Mid]
    have hA_sub : A ⊆ {⟨0, by omega⟩, ⟨2, by omega⟩} ∪ Mid := by
      intro k hk
      have hak : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hak
      · simp
      · exact absurd hak ha_nip1
      · simp
      · exact absurd hak ha_nip3
      · simp [Mid]
      · simp [Mid]
      · simp [Mid]
      · exact absurd hak ha_n8
    have hBM_ge2 : 2 ≤ (B ∩ Mid).card := by
      have hsub : B ⊆ insert ⟨7, by omega⟩ (B ∩ Mid) := by
        intro x hx
        have hx' := hB_sub hx
        rcases Finset.mem_insert.mp hx' with rfl | hxM
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxM⟩)
      have hc := Finset.card_le_card hsub
      have hli := Finset.card_insert_le (⟨7, by omega⟩ : Fin 8) (B ∩ Mid)
      omega
    have hMid_card : Mid.card ≤ 3 := by
      dsimp only [Mid]
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le (⟨5, by omega⟩ : Fin 8) {⟨6, by omega⟩}
      rw [Finset.card_singleton] at this
      omega
    have hAB_Mid_disj : Disjoint (A ∩ Mid) (B ∩ Mid) :=
      hAB_disj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hAM_le1 : (A ∩ Mid).card ≤ 1 := by
      have hsub : (A ∩ Mid) ∪ (B ∩ Mid) ⊆ Mid :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hAB_Mid_disj] at hc
      omega
    have hAM_eq1 : (A ∩ Mid).card = 1 ∧ (⟨2, by omega⟩ : Fin 8) ∈ A := by
      have hsub : A ⊆ insert ⟨0, by omega⟩ (insert ⟨2, by omega⟩ (A ∩ Mid)) := by
        intro x hx
        have hx' := hA_sub hx
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with (rfl | rfl) | hxM
        · simp
        · simp
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxM⟩))
      have hc := Finset.card_le_card hsub
      have h1 := Finset.card_insert_le (⟨0, by omega⟩ : Fin 8) (insert ⟨2, by omega⟩ (A ∩ Mid))
      have h2 := Finset.card_insert_le (⟨2, by omega⟩ : Fin 8) (A ∩ Mid)
      have hAM1 : (A ∩ Mid).card = 1 := by omega
      have h2_mem : (⟨2, by omega⟩ : Fin 8) ∈ A := by
        by_contra hn2
        have hsub' : A ⊆ insert ⟨0, by omega⟩ (A ∩ Mid) := by
          intro x hx
          have hx' := hA_sub hx
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with (rfl | rfl) | hxM
          · simp
          · exact absurd hx hn2
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxM⟩)
        have hc' := Finset.card_le_card hsub'
        have h1' := Finset.card_insert_le (⟨0, by omega⟩ : Fin 8) (A ∩ Mid)
        omega
      exact ⟨hAM1, h2_mem⟩
    obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hAM_eq1.1
    have hm_in : m ∈ A ∩ Mid := by rw [hm_eq]; exact Finset.mem_singleton_self m
    have hm_A : m ∈ A := (Finset.mem_inter.mp hm_in).1
    have hm_Mid : m ∈ Mid := (Finset.mem_inter.mp hm_in).2
    have hm_unique : ∀ k ∈ Mid, k ∈ A → k = m := by
      intro k hkM hkA
      have hmem : k ∈ A ∩ Mid := Finset.mem_inter.mpr ⟨hkA, hkM⟩
      rw [hm_eq, Finset.mem_singleton] at hmem
      exact hmem
    obtain ⟨z, hz_N2, hz_idx⟩ :
        ∃ z : α, z ∈ secondNeighbors G a ∧ (z = p.getVert 5 ∨ z = p.getVert 6) := by
      have hm_cases : m = ⟨4, by omega⟩ ∨ m = ⟨5, by omega⟩ ∨ m = ⟨6, by omega⟩ := by
        simpa [Mid] using hm_Mid
      rcases hm_cases with rfl | rfl | rfl
      · have ha5 : G.Adj a (p.getVert 5) := (Finset.mem_filter.mp hm_A).2
        have hna6 : ¬ G.Adj a (p.getVert 6) := by
          intro ha6
          have hmemA : (⟨5, by omega⟩ : Fin 8) ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha6⟩
          have heq := hm_unique ⟨5, by omega⟩ (by simp [Mid]) hmemA
          have hv := congrArg Fin.val heq
          simp at hv
        have hne : p.getVert 6 ≠ a := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans (Walk.getVert_zero p).symm)
          omega
        refine ⟨p.getVert 6, mem_secondNeighbors.mpr ⟨hne, hna6, p.getVert 5, ha5, ?_⟩, Or.inr rfl⟩
        exact p.adj_getVert_succ (i := 5) (by omega)
      · have ha6 : G.Adj a (p.getVert 6) := (Finset.mem_filter.mp hm_A).2
        have hna5 : ¬ G.Adj a (p.getVert 5) := by
          intro ha5
          have hmemA : (⟨4, by omega⟩ : Fin 8) ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha5⟩
          have heq := hm_unique ⟨4, by omega⟩ (by simp [Mid]) hmemA
          have hv := congrArg Fin.val heq
          simp at hv
        have hne : p.getVert 5 ≠ a := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans (Walk.getVert_zero p).symm)
          omega
        refine ⟨p.getVert 5, mem_secondNeighbors.mpr ⟨hne, hna5, p.getVert 6, ha6, ?_⟩, Or.inl rfl⟩
        exact (p.adj_getVert_succ (i := 5) (by omega)).symm
      · have ha7 : G.Adj a (p.getVert 7) := (Finset.mem_filter.mp hm_A).2
        have hna6 : ¬ G.Adj a (p.getVert 6) := by
          intro ha6
          have hmemA : (⟨5, by omega⟩ : Fin 8) ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha6⟩
          have heq := hm_unique ⟨5, by omega⟩ (by simp [Mid]) hmemA
          have hv := congrArg Fin.val heq
          simp at hv
        have hne : p.getVert 6 ≠ a := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans (Walk.getVert_zero p).symm)
          omega
        refine ⟨p.getVert 6, mem_secondNeighbors.mpr ⟨hne, hna6, p.getVert 7, ha7, ?_⟩, Or.inr rfl⟩
        exact (p.adj_getVert_succ (i := 6) (by omega)).symm
    have ha1 : G.Adj a (p.getVert 1) := (Finset.mem_filter.mp ha_step).2
    have ha3 : G.Adj a (p.getVert 3) := (Finset.mem_filter.mp hAM_eq1.2).2
    have hw_N2 : w₀ ∈ secondNeighbors G a := by
      have hne : w₀ ≠ a := fun heq => hw₀ (heq ▸ p.start_mem_support)
      have hna : ¬ G.Adj a w₀ := fun hadj =>
        longestPath_not_adj_start_of_not_mem hmax hp hlen hw₀ hadj.symm
      exact mem_secondNeighbors.mpr ⟨hne, hna, p.getVert 1, ha1, hwi.symm⟩
    have hp2_N2 : p.getVert 2 ∈ secondNeighbors G a := by
      have hne : p.getVert 2 ≠ a := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans (Walk.getVert_zero p).symm)
        omega
      exact mem_secondNeighbors.mpr
        ⟨hne, ha_nip1, p.getVert 1, ha1, p.adj_getVert_succ (i := 1) (by omega)⟩
    have hp4_N2 : p.getVert 4 ∈ secondNeighbors G a := by
      have hne : p.getVert 4 ≠ a := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans (Walk.getVert_zero p).symm)
        omega
      exact mem_secondNeighbors.mpr
        ⟨hne, ha_nip3, p.getVert 3, ha3, p.adj_getVert_succ (i := 3) (by omega)⟩
    have hw_n2 : w₀ ≠ p.getVert 2 := fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p 2)
    have hw_n4 : w₀ ≠ p.getVert 4 := fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p 4)
    have hw_nz : w₀ ≠ z := by
      rcases hz_idx with rfl | rfl <;> exact fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _)
    have hp2_n4 : p.getVert 2 ≠ p.getVert 4 := fun heq => by
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hp2_nz : p.getVert 2 ≠ z := by
      rcases hz_idx with rfl | rfl <;> intro heq <;>
        exact absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
    have hp4_nz : p.getVert 4 ≠ z := by
      rcases hz_idx with rfl | rfl <;> intro heq <;>
        exact absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
    have hsub4 : ({w₀, p.getVert 2, p.getVert 4, z} : Finset α) ⊆ secondNeighbors G a := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hw_N2
      · exact hp2_N2
      · exact hp4_N2
      · exact hz_N2
    have hc4 := Finset.card_le_card hsub4
    rw [Finset.card_insert_of_notMem (by simp [hw_n2, hw_n4, hw_nz]),
      Finset.card_insert_of_notMem (by simp [hp2_n4, hp2_nz]),
      Finset.card_pair hp4_nz] at hc4
    have hN2_le := card_secondNeighbors_le_sigma G h hσ a
    omega
  · -- Case i = 2: N(w₀) = {p_2, p_4}, N_2(w₀) = {p_1, p_3, p_5}
    obtain ⟨ha_n2, ha_n4, hb_n2, hb_n4⟩ := hi_eq2_3_of (Or.inl rfl)
    have hA_sub : A ⊆ {⟨0, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
      intro k hk
      have hak : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hak
      · simp
      · exact absurd hak ha_n2
      · exact absurd hak ha_nip1
      · exact absurd hak ha_n4
      · exact absurd hak ha_nip3
      · simp
      · simp
      · exact absurd hak ha_n8
    have hA_eq : A = {⟨0, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
      refine Finset.eq_of_subset_of_card_le hA_sub ?_
      have hle : ({⟨0, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 8)).card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le (⟨5, by omega⟩ : Fin 8) {⟨6, by omega⟩}
        rw [Finset.card_singleton] at this
        omega
      omega
    have h5_nB : (⟨5, by omega⟩ : Fin 8) ∉ B :=
      Finset.disjoint_left.mp hAB_disj (by rw [hA_eq]; simp)
    have h6_nB : (⟨6, by omega⟩ : Fin 8) ∉ B :=
      Finset.disjoint_left.mp hAB_disj (by rw [hA_eq]; simp)
    have hB_sub : B ⊆ {⟨7, by omega⟩} := by
      intro k hk
      have hbk : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hbk
      · exact absurd hbk hb_n0
      · exact absurd hbk hb_nim1
      · exact absurd hbk hb_n2
      · exact absurd hbk hb_nip1
      · exact absurd hbk hb_n4
      · exact absurd hk h5_nB
      · exact absurd hk h6_nB
      · simp
    have hB_le1 := Finset.card_le_card hB_sub
    rw [Finset.card_singleton] at hB_le1
    omega
  · -- Case i = 3: N(w₀) = {p_3, p_5}, N_2(w₀) = {p_2, p_4, p_6}
    obtain ⟨ha_n3, ha_n5, hb_n3, hb_n5⟩ := hi_eq2_3_of (Or.inr rfl)
    have hA_sub : A ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩} := by
      intro k hk
      have hak : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hak
      · simp
      · simp
      · exact absurd hak ha_n3
      · exact absurd hak ha_nip1
      · exact absurd hak ha_n5
      · exact absurd hak ha_nip3
      · simp
      · exact absurd hak ha_n8
    have hA_eq : A = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩} := by
      refine Finset.eq_of_subset_of_card_le hA_sub ?_
      have hle : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 8)).card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le (⟨1, by omega⟩ : Fin 8) {⟨6, by omega⟩}
        rw [Finset.card_singleton] at this
        omega
      omega
    have hB_sub : B ⊆ {⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} := by
      intro k hk
      have hbk : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hk).2
      fin_cases k <;> dsimp at hbk
      · exact absurd hbk hb_n0
      · simp
      · exact absurd hbk hb_nim1
      · exact absurd hbk hb_n3
      · exact absurd hbk hb_nip1
      · exact absurd hbk hb_n5
      · simp
      · simp
    have hB_eq : B = {⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} := by
      refine Finset.eq_of_subset_of_card_le hB_sub ?_
      have hle : ({⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} : Finset (Fin 8)).card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le (⟨6, by omega⟩ : Fin 8) {⟨7, by omega⟩}
        rw [Finset.card_singleton] at this
        omega
      omega
    exact Finset.disjoint_left.mp hAB_disj
      (show (⟨1, by omega⟩ : Fin 8) ∈ A by rw [hA_eq]; simp)
      (show (⟨1, by omega⟩ : Fin 8) ∈ B by rw [hB_eq]; simp)

/-- Every nontrivial connected WOWII 189 graph with `σ(G) = 3` admits a Hamiltonian path. -/
theorem conjecture189_of_sigma_eq_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : secondSmallestDegree G = 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected
  · exact conjecture189_of_cutVertex G h hσ hcut
  · push Not at hcut
    by_cases hsmall : Fintype.card α ≤ 2 * secondSmallestDegree G + 3
    · exact conjecture189_of_card_le_two_sigma_add_three G h hσ hsmall
    · have hcard10 : 10 ≤ Fintype.card α := by omega
      have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
        fun v => two_le_degree_of_two_connected_s3 G h (by omega) hcut v
      by_contra hnoham
      let Good : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
      let L := Nat.findGreatest Good (Fintype.card α)
      obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
      have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
      have hLgood : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
      have hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
        intro a' b' q hq_path
        have hq_le : q.length + 1 ≤ Fintype.card α := by
          simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
        exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
      obtain ⟨a, b, p, hp, hlen⟩ := hLgood
      have hL_ge1 : 1 ≤ L := by
        have hpos : 0 < G.degree v₀ := h.preconnected.degree_pos_of_nontrivial v₀
        have hcard_pos : 0 < (G.neighborFinset v₀).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hpos
        obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hcard_pos
        have hadj : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁
        have hq : (Walk.cons hadj .nil : G.Walk v₀ v₁).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
        exact hmax_L v₀ v₁ (Walk.cons hadj .nil) hq
      have hp_pos : 1 ≤ p.length := by omega
      have hex_miss : ∃ w : α, w ∉ p.support := by
        by_contra hnone
        push Not at hnone
        exact hnoham ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp hnone⟩
      obtain ⟨w₀, hw₀⟩ := hex_miss
      have h_out_deg : ∀ w : α, w ∉ p.support → G.degree w < 3 := by
        intro w hw
        have hc1 := complComp_card_eq_one_of_sigma_three G h hσ hσ3 hcut hmax_L hp hlen hp_pos hw
        have hN_on : ∀ v : α, G.Adj w v → v ∈ p.support := by
          intro v hwv
          by_contra hv_nmem
          have hw_H : w ∈ complComp G p w := mem_complComp_self G hw
          have hv_H : v ∈ complComp G p w := complComp_adj_mem hw_H hv_nmem hwv
          have hsub : ({w, v} : Finset α) ⊆ complComp G p w := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hw_H
            · rw [Finset.mem_singleton.mp hu']; exact hv_H
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hwv.ne, hc1] at h2
          omega
        have := degree_lt_sigma_of_neighbors_on_path G h hσ hmax_L hp hlen hw hN_on
        omega
      have hw₀_lt3 : G.degree w₀ < 3 := h_out_deg w₀ hw₀
      have hw₀_deg2 : G.degree w₀ = 2 := by have := hmin2 w₀; omega
      have hunique_out : ∀ w : α, w ∉ p.support → w = w₀ := by
        intro w hw
        by_contra hne
        have hsub : ({w₀, w} : Finset α) ⊆
            Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := h_out_deg w hw; omega⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne)] at hc
        have hlt1 := card_degree_lt_sigma_le_one G
        omega
      have hdegP : ∀ v ∈ p.support, 3 ≤ G.degree v := by
        intro v hv
        have hv_ne : v ≠ w₀ := fun heq => hw₀ (heq ▸ hv)
        by_contra hv_lt
        have hsub : ({w₀, v} : Finset α) ⊆
            Finset.univ.filter fun x => G.degree x < secondSmallestDegree G := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hv_ne.symm] at hc
        have hlt1 := card_degree_lt_sigma_le_one G
        omega
      have huniv : insert w₀ p.support.toFinset = Finset.univ := by
        ext v
        simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_univ, iff_true]
        by_cases hv : v ∈ p.support
        · exact Or.inr hv
        · exact Or.inl (hunique_out v hv)
      have hcard_le10 : Fintype.card α ≤ 10 := by
        simpa [hσ3] using
          card_le_three_sigma_add_one_of_exists_degree_two G h hσ (by omega) ⟨w₀, hw₀_deg2⟩
      have hcard_eq10 : Fintype.card α = 10 := by omega
      have hsupp_card : p.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
      have hw₀_ns : w₀ ∉ p.support.toFinset := by simpa using hw₀
      have hcard_ins := congr_arg Finset.card huniv
      rw [Finset.card_insert_of_notMem hw₀_ns, hsupp_card, Finset.card_univ, hcard_eq10] at hcard_ins
      have hL8 : L = 8 := by omega
      have hlen8 : p.length = 8 := by omega
      have hmax8 : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ 8 := by
        intro a' b' q hq; have := hmax_L a' b' q hq; omega
      have hN_on : ∀ v : α, G.Adj w₀ v → v ∈ p.support := by
        intro v hwv
        by_contra hv_ns
        exact hwv.ne (hunique_out v hv_ns).symm
      let I := (Finset.range 9).filter fun k => G.Adj w₀ (p.getVert k)
      have hI_card : I.card = 2 := by
        rw [← hw₀_deg2, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun k _ => p.getVert k) ?_ ?_ ?_
        · intro k hk
          exact (G.mem_neighborFinset w₀ _).mpr (Finset.mem_filter.mp hk).2
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ ≤ p.length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1; omega
          have hk₂' : k₂ ≤ p.length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1; omega
          exact getVert_inj_of_isPath hp hk₁' hk₂' heq
        · intro v hv
          have hwv : G.Adj w₀ v := (G.mem_neighborFinset w₀ v).mp hv
          obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hN_on v hwv)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_eq ▸ hwv⟩, hk_eq⟩
      obtain ⟨i, j, hij, hI_eq⟩ := Finset.card_eq_two.mp hI_card
      obtain ⟨i, j, hi0, hij_lt, hj8, hI_eq_ord⟩ :
          ∃ i j : ℕ, 0 < i ∧ i < j ∧ j < 8 ∧ I = {i, j} := by
        have hiI : i ∈ I := by rw [hI_eq]; simp
        have hjI : j ∈ I := by rw [hI_eq]; simp
        have hi_range : i ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiI).1)
        have hj_range : j ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjI).1)
        have hi_adj : G.Adj w₀ (p.getVert i) := (Finset.mem_filter.mp hiI).2
        have hj_adj : G.Adj w₀ (p.getVert j) := (Finset.mem_filter.mp hjI).2
        have hi0' : 0 < i := by
          by_contra h0; have : i = 0 := by omega
          subst this; rw [Walk.getVert_zero] at hi_adj
          exact longestPath_not_adj_start_of_not_mem hmax8 hp hlen8 hw₀ hi_adj
        have hj0' : 0 < j := by
          by_contra h0; have : j = 0 := by omega
          subst this; rw [Walk.getVert_zero] at hj_adj
          exact longestPath_not_adj_start_of_not_mem hmax8 hp hlen8 hw₀ hj_adj
        have hi8' : i < 8 := by
          by_contra h8; have hi8 : i = 8 := by omega
          have hi_adj8 : G.Adj w₀ (p.getVert p.length) := by rw [hlen8, ← hi8]; exact hi_adj
          rw [Walk.getVert_length] at hi_adj8
          exact longestPath_not_adj_end_of_not_mem hmax8 hp hlen8 hw₀ hi_adj8
        have hj8' : j < 8 := by
          by_contra h8; have hj8 : j = 8 := by omega
          have hj_adj8 : G.Adj w₀ (p.getVert p.length) := by rw [hlen8, ← hj8]; exact hj_adj
          rw [Walk.getVert_length] at hj_adj8
          exact longestPath_not_adj_end_of_not_mem hmax8 hp hlen8 hw₀ hj_adj8
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j, hi0', hlt, hj8', hI_eq⟩
        · exact ⟨j, i, hj0', hgt, hi8', by rw [hI_eq, Finset.pair_comm]⟩
      have hwi : G.Adj w₀ (p.getVert i) :=
        (Finset.mem_filter.mp (by rw [hI_eq_ord]; simp : i ∈ I)).2
      have hwj : G.Adj w₀ (p.getVert j) :=
        (Finset.mem_filter.mp (by rw [hI_eq_ord]; simp : j ∈ I)).2
      have hj_ge : i + 2 ≤ j := by
        by_contra hlt
        have hj1 : j = i + 1 := by omega
        exact longestPath_not_adj_consec_of_not_mem hmax8 hp hlen8 hw₀ (by omega) hwi (hj1 ▸ hwj)
      have hwn_of_ne : ∀ k ≤ 8, k ≠ i → k ≠ j → ¬ G.Adj w₀ (p.getVert k) := by
        intro k hk hki hkj hwk
        have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hwk⟩
        rw [hI_eq_ord, Finset.mem_insert, Finset.mem_singleton] at hkI
        omega
      have hj_eq : j = i + 2 := by
        by_contra hne
        have hj_gt : i + 2 < j := by omega
        have hS4 : ({p.getVert (i - 1), p.getVert (i + 1), p.getVert (j - 1), p.getVert (j + 1)} :
            Finset α) ⊆ secondNeighbors G w₀ := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
              have h := p.adj_getVert_succ (i := i - 1) (by omega)
              have hstep : i - 1 + 1 = i := by omega
              exact (hstep ▸ h).symm
            exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
               hwn_of_ne (i - 1) (by omega) (by omega) (by omega), p.getVert i, hwi, hpe⟩
          · exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
               hwn_of_ne (i + 1) (by omega) (by omega) (by omega), p.getVert i, hwi,
               p.adj_getVert_succ (by omega)⟩
          · have hpe : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
              have h := p.adj_getVert_succ (i := j - 1) (by omega)
              have hstep : j - 1 + 1 = j := by omega
              exact (hstep ▸ h).symm
            exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
               hwn_of_ne (j - 1) (by omega) (by omega) (by omega), p.getVert j, hwj, hpe⟩
          · exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
               hwn_of_ne (j + 1) (by omega) (by omega) (by omega), p.getVert j, hwj,
               p.adj_getVert_succ (by omega)⟩
        have d12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have d13 : p.getVert (i - 1) ≠ p.getVert (j - 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have d14 : p.getVert (i - 1) ≠ p.getVert (j + 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have d23 : p.getVert (i + 1) ≠ p.getVert (j - 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have d24 : p.getVert (i + 1) ≠ p.getVert (j + 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have d34 : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun heq =>
          absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
        have hc4 := Finset.card_le_card hS4
        rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14]),
          Finset.card_insert_of_notMem (by simp [d23, d24]),
          Finset.card_pair d34] at hc4
        have hN2_le := card_secondNeighbors_le_sigma G h hσ w₀
        omega
      subst hj_eq
      have hwi2 : G.Adj w₀ (p.getVert (i + 2)) := hwj
      have hN2_sub : {p.getVert (i - 1), p.getVert (i + 1), p.getVert (i + 3)} ⊆
          secondNeighbors G w₀ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
            have h := p.adj_getVert_succ (i := i - 1) (by omega)
            have hstep : i - 1 + 1 = i := by omega
            exact (hstep ▸ h).symm
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
             hwn_of_ne (i - 1) (by omega) (by omega) (by omega), p.getVert i, hwi, hpe⟩
        · exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
             hwn_of_ne (i + 1) (by omega) (by omega) (by omega), p.getVert i, hwi,
             p.adj_getVert_succ (by omega)⟩
        · exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₀ (heq ▸ Walk.getVert_mem_support p _),
             hwn_of_ne (i + 3) (by omega) (by omega) (by omega), p.getVert (i + 2), hwi2,
             p.adj_getVert_succ (by omega)⟩
      have d12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq =>
        absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
      have d13 : p.getVert (i - 1) ≠ p.getVert (i + 3) := fun heq =>
        absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
      have d23 : p.getVert (i + 1) ≠ p.getVert (i + 3) := fun heq =>
        absurd (getVert_inj_of_isPath hp (by omega) (by omega) heq) (by omega)
      have hS3_card : ({p.getVert (i - 1), p.getVert (i + 1), p.getVert (i + 3)} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [d12, d13]), Finset.card_pair d23]
      have hN2_le := card_secondNeighbors_le_sigma G h hσ w₀
      have hN2_eq : secondNeighbors G w₀ =
          {p.getVert (i - 1), p.getVert (i + 1), p.getVert (i + 3)} :=
        (Finset.eq_of_subset_of_card_le hN2_sub (by omega)).symm
      by_cases hi3 : i ≤ 3
      · exact case_L8_i_le_three G h hσ hσ3 hmax8 p hp hlen8 hw₀ huniv hdegP hw₀_deg2
          i hi0 hi3 hwi hwi2 hN2_eq
      · have hp_rev : p.reverse.IsPath := hp.reverse
        have hlen_rev : p.reverse.length = 8 := by simp [hlen8]
        have hw₀_rev : w₀ ∉ p.reverse.support := by simpa using hw₀
        have huniv_rev : insert w₀ p.reverse.support.toFinset = Finset.univ := by
          simpa using huniv
        have hdegP_rev : ∀ v ∈ p.reverse.support, 3 ≤ G.degree v := by
          intro v hv; exact hdegP v (by simpa using hv)
        let i' := 6 - i
        have hi'1 : 1 ≤ i' := by omega
        have hi'3 : i' ≤ 3 := by omega
        have hg_i' : p.reverse.getVert i' = p.getVert (i + 2) := by
          rw [Walk.getVert_reverse]; congr 1; omega
        have hg_i'2 : p.reverse.getVert (i' + 2) = p.getVert i := by
          rw [Walk.getVert_reverse]; congr 1; omega
        have hg_i'm1 : p.reverse.getVert (i' - 1) = p.getVert (i + 3) := by
          rw [Walk.getVert_reverse]; congr 1; omega
        have hg_i'p1 : p.reverse.getVert (i' + 1) = p.getVert (i + 1) := by
          rw [Walk.getVert_reverse]; congr 1; omega
        have hg_i'p3 : p.reverse.getVert (i' + 3) = p.getVert (i - 1) := by
          rw [Walk.getVert_reverse]; congr 1; omega
        have hN2_rev : secondNeighbors G w₀ =
            {p.reverse.getVert (i' - 1), p.reverse.getVert (i' + 1), p.reverse.getVert (i' + 3)} := by
          rw [hN2_eq, hg_i'm1, hg_i'p1, hg_i'p3]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact case_L8_i_le_three G h hσ hσ3 hmax8 p.reverse hp_rev hlen_rev hw₀_rev huniv_rev
          hdegP_rev hw₀_deg2 i' hi'1 hi'3 (hg_i' ▸ hwi2) (hg_i'2 ▸ hwi) hN2_rev

end SigmaThree

end Wowii189

