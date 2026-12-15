module

public import Wowii189.CliqueCompElim

/-!
# Universal Complement-Component Degree Lower Bounds & Hamiltonian-Connected $|H| = \sigma$ Elimination

Proves universal all-$\sigma$ structural results on complement components $H = \operatorname{complComp}(G, p, w_0)$:

1. **Universal Component-Internal Degree Lower Bound (Section 1)**:
   - `two_mul_degH_ge_sigma_of_adj_high`: for any edge $w \sim w'$ in $H$ with $\deg(w), \deg(w') \ge \sigma(G)$,
     $2\deg_H(w) \ge \sigma(G)$ (canceling $|N_2(w) \cap H|$ identically).
   - `two_mul_degH_ge_sigma_of_card_ge_four`: for all $\sigma(G) \ge 5$ and $|H| \ge 4$, every vertex
     $w \in H$ with $\deg(w) \ge \sigma(G)$ satisfies $2\deg_H(w) \ge \sigma(G)$, even when the
     unique low-degree vertex lies in $H$.
2. **Automatic Ore Hamiltonian-Connectedness & Private-Attachment Degree Bound (Section 2)**:
   - `ore_of_complComp_card_le_sigma_sub_one`: for $\sigma(G) \ge 5$, $4 \le |H| \le \sigma(G) - 1$,
     and $\min_{v \in H} \deg(v) \ge \sigma(G)$, $H$ automatically satisfies Ore's Hamiltonian-connectedness condition.
   - `ore_of_complComp_card_eq_sigma_of_odd`: for odd $\sigma(G) \ge 5$, $|H| = \sigma(G)$, and
     $\min_{v \in H} \deg(v) \ge \sigma(G)$, $H$ automatically satisfies Ore's Hamiltonian-connectedness condition.
   - `card_compN2_eq_of_two_mul_degH_ge_sigma`: when $|H| = \sigma(G)$ and $2\deg_H \ge \sigma(G)$,
     $|N_2(u) \cap H| = \sigma(G) - 1 - \deg_H(u)$ for every $u \in H$.
   - `card_Ppriv_add_nonNbrs_le_sigma_sub_one`: along any edge $v \sim w$ in $H$ (at $|H| = \sigma(G)$),
     $p_{\mathrm{priv}}(v) + (\sigma - 1 - \deg_H(v)) + (\sigma - 1 - \deg_H(w)) \le \sigma(G) - 1$.
3. **Elimination of Hamiltonian-Connected Components at $|H| = \sigma(G)$ (Section 3)**:
   - `not_nonclique_complComp_of_card_eq_sigma_of_common_nbr`: rooted parity-cover elimination at
     $|H| = \sigma(G)$ when a hub $u \in H$ covers all heavy private-attachment vertices.
   - `not_complComp_of_card_eq_sigma_of_small_S`: eliminates $|H| = \sigma(G)$ when at most $2$
     vertices in $H$ exceed the heavy private-attachment threshold.
   - `not_complComp_of_card_eq_sigma_of_sigma_le_seven`: eliminates all Hamiltonian-connected
     $|H| = \sigma(G)$ components with $\min_{v \in H} \deg(v) \ge \sigma(G)$ for $5 \le \sigma(G) \le 7$.
   - `not_complComp_of_card_eq_sigma_of_sigma_eq_five`: unconditional elimination of $|H| = 5$
     components with $\min_{v \in H} \deg(v) \ge 5$ at $\sigma(G) = 5$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ComplCompDegBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Universal Component-Internal Degree Lower Bound (`2 * deg_H(w) ≥ σ`) -/

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj''' {G : SimpleGraph α} (h : G.Connected)
    {a b c : α} (hac : a ≠ c) (hnadj : ¬ G.Adj a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.dist a c = 2 := by
  have hle : G.dist a c ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hab (Walk.cons hbc .nil))
  have hpos : 0 < G.dist a c := h.pos_dist_of_ne hac
  have hne1 : G.dist a c ≠ 1 := fun h1 => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

omit [DecidableEq α] in
private lemma complComp_subset_of_mem_c {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {w₀ w₁ : α} (hw₁ : w₁ ∈ complComp G p w₀) :
    complComp G p w₁ ⊆ complComp G p w₀ := by
  classical
  intro z hz
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp hw₁).2
  obtain ⟨q₂, hq₂⟩ := (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.append q₂, fun v hv => ?_⟩
  rw [Walk.support_append, List.mem_append] at hv
  rcases hv with hv1 | hv2
  · exact hq₁ v hv1
  · exact hq₂ v (List.mem_of_mem_tail hv2)

omit [DecidableEq α] in
private lemma complComp_eq_of_mem_c {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {w₀ w₁ : α} (hw₁ : w₁ ∈ complComp G p w₀) :
    complComp G p w₁ = complComp G p w₀ := by
  classical
  refine Finset.Subset.antisymm (complComp_subset_of_mem_c hw₁) ?_
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp hw₁).2
  have hw₀ : w₀ ∈ complComp G p w₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.reverse, fun v hv => by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact hq₁ v hv⟩
  exact complComp_subset_of_mem_c hw₀

omit [DecidableEq α] in
private lemma mem_complComp_of_walk_disjoint {G : SimpleGraph α} {a b w₀ : α} {p : G.Walk a b} :
    ∀ {u z : α} (q : G.Walk u z), u ∈ complComp G p w₀ →
      (∀ v ∈ q.support, v ∉ p.support) → ∀ {k : ℕ}, k ≤ q.length →
      q.getVert k ∈ complComp G p w₀
  | _, _, .nil, hu, _, 0, _ => by simpa using hu
  | _, _, .cons _ _, hu, _, 0, _ => by simpa using hu
  | _, _, .nil, _, _, k + 1, hk => by simp at hk
  | _, _, .cons (v := m) hum q', hu, hdisj, k + 1, hk => by
      have hm : m ∈ complComp G p w₀ :=
        complComp_adj_mem hu (hdisj m (List.mem_cons_of_mem _ (Walk.start_mem_support q'))) hum
      have hdisj' : ∀ v ∈ q'.support, v ∉ p.support := fun v hv =>
        hdisj v (List.mem_cons_of_mem _ hv)
      simpa using mem_complComp_of_walk_disjoint q' hm hdisj' (k := k) (by simpa using hk)

private lemma exists_walk_first_mem_support_c {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} :
    ∀ {u z : α} (q : G.Walk u z), u ∉ p.support → z ∈ p.support →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ q.length ∧ q.getVert k ∈ p.support ∧
        (∀ j < k, q.getVert j ∉ p.support) ∧
        q.getVert (k - 1) ∈ complComp G p u ∧
        G.Adj (q.getVert (k - 1)) (q.getVert k) ∧
        q.getVert k ∈ attachSet G p (complComp G p u)
  | u, _, .nil, hu, hz => False.elim (hu hz)
  | u, _, .cons (v := m) hum q', hu, hz => by
      by_cases hm : m ∈ p.support
      · refine ⟨1, le_rfl, by simp, by simpa using hm, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          simpa using hu
        · simpa using mem_complComp_self G hu
        · simpa using hum
        · exact mem_attachSet.mpr ⟨by simpa using hm, u, mem_complComp_self G hu, by simpa using hum⟩
      · obtain ⟨k', hk1, hk_le, hk_supp, hprev_nmem, hprev_comp, hadj, _⟩ :=
          exists_walk_first_mem_support_c q' hm hz
        have hm_comp : m ∈ complComp G p u := complComp_adj_mem (mem_complComp_self G hu) hm hum
        have hprev_comp' : q'.getVert (k' - 1) ∈ complComp G p u :=
          complComp_subset_of_mem_c hm_comp hprev_comp
        obtain ⟨t, rfl⟩ : ∃ t, k' = t + 1 := ⟨k' - 1, by omega⟩
        have h_get : (Walk.cons hum q').getVert (t + 1 + 1 - 1) = q'.getVert (t + 1 - 1) := by
          simp
        have h_succ : (Walk.cons hum q').getVert (t + 1 + 1) = q'.getVert (t + 1) := by simp
        have h_att : (Walk.cons hum q').getVert (t + 1 + 1) ∈ attachSet G p (complComp G p u) := by
          rw [h_succ]
          exact mem_attachSet.mpr ⟨hk_supp, q'.getVert (t + 1 - 1), hprev_comp', hadj⟩
        refine ⟨t + 1 + 1, by omega, by simp; omega, by rw [h_succ]; exact hk_supp,
          fun j hj => by
            cases j with
            | zero => simpa using hu
            | succ j' => simpa using hprev_nmem j' (by omega),
          by rw [h_get]; exact hprev_comp', by rw [h_get, h_succ]; exact hadj, h_att⟩

omit [Fintype α] [DecidableEq α] in
private lemma induce_walk_to_graph_c {G : SimpleGraph α} {c : α} :
    ∀ {u v : {x : α // x ≠ c}}, (G.induce {x : α | x ≠ c}).Walk u v →
      ∃ q : G.Walk u.1 v.1, c ∉ q.support
  | u, _, .nil => ⟨.nil, fun h => by
      simp only [Walk.support_nil, List.mem_singleton] at h
      exact u.2 h.symm⟩
  | u, _, .cons hadj q₀ => by
      obtain ⟨q₀', hnc⟩ := induce_walk_to_graph_c q₀
      exact ⟨.cons hadj q₀', fun hc => by
        rcases List.mem_cons.mp hc with heq | hc'
        · exact u.2 heq.symm
        · exact hnc hc'⟩

omit [Fintype α] in
private lemma walk_first_outside_subset {G : SimpleGraph α} :
    ∀ {u z : α} (q : G.Walk u z) (S : Finset α),
      u ∈ S → z ∉ S →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ q.length ∧ q.getVert (k - 1) ∈ S ∧ q.getVert k ∉ S ∧
        G.Adj (q.getVert (k - 1)) (q.getVert k)
  | _, _, .nil, _, hu, hz => False.elim (hz hu)
  | u, _, .cons (v := m) hum q', S, hu, hz => by
      by_cases hm : m ∈ S
      · obtain ⟨k', hk1, hk_le, hprev, hcur, hadj⟩ := walk_first_outside_subset q' S hm hz
        obtain ⟨t, rfl⟩ : ∃ t, k' = t + 1 := ⟨k' - 1, by omega⟩
        exact ⟨t + 2, by omega, by simp; omega, by simpa using hprev, by simpa using hcur,
          by simpa using hadj⟩
      · exact ⟨1, le_rfl, by simp, by simpa using hu, by simpa using hm, by simpa using hum⟩

lemma complComp_filter_eq_inter {G : SimpleGraph α} [DecidableRel G.Adj]
    (H : Finset α) (w : α) :
    ((G.neighborFinset w).filter fun u => u ∈ H) = G.neighborFinset w ∩ H := by
  ext u
  simp

/-- **Universal Component-Internal Edge Degree Bound**:
For any edge `w ~ w'` inside a complement component `H = complComp G p w₀` on a longest path `p`
with `deg(w), deg(w') ≥ σ(G)`, we have `2 * deg_H(w) ≥ σ(G)`. The $|N_2(w) \cap H|$ slack
cancels identically between `deg_P(w) + deg_P(w') + |N_2(w) \cap H| ≤ σ(G)` and
`deg_H(w') ≤ deg_H(w) + |N_2(w) \cap H|`. -/
theorem two_mul_degH_ge_sigma_of_adj_high [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w w' : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) (hw' : w' ∈ complComp G p w₀) (hww' : G.Adj w w')
    (hdw : secondSmallestDegree G ≤ G.degree w)
    (hdw' : secondSmallestDegree G ≤ G.degree w') :
    secondSmallestDegree G ≤ 2 * (G.neighborFinset w ∩ complComp G p w₀).card := by
  classical
  let H := complComp G p w₀
  have hdeg_w : G.degree w = (G.neighborFinset w ∩ H).card + (pathNbrs G p w).card := by
    rw [complComp_deg_eq_add_pathNbrs hw, complComp_filter_eq_inter]
  have hdeg_w' : G.degree w' = (G.neighborFinset w' ∩ H).card + (pathNbrs G p w').card := by
    rw [complComp_deg_eq_add_pathNbrs hw', complComp_filter_eq_inter]
  have hsumP := degP_add_degP_le_sigma_of_adj_in_complComp G hG hσ hmax hp hlen hw hw' hww'
  have hw'_mem : w' ∈ G.neighborFinset w ∩ H :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w w').mpr hww', hw'⟩
  have hsub : G.neighborFinset w' ∩ H ⊆
      insert w ((G.neighborFinset w ∩ H).erase w') ∪ compN2 G H w := by
    intro z hz
    obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
    have hw'z : G.Adj w' z := (G.mem_neighborFinset w' z).mp hz_nbr
    by_cases hzw : z = w
    · subst hzw
      exact Finset.mem_union_left _ (Finset.mem_insert_self z _)
    · by_cases hwz : G.Adj w z
      · have hzw' : z ≠ w' := hw'z.ne.symm
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hzw', Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset w z).mpr hwz, hzH⟩⟩))
      · exact Finset.mem_union_right _ (mem_compN2.mpr
          ⟨mem_secondNeighbors.mpr ⟨hzw, hwz, w', hww', hw'z⟩, hzH⟩)
  have hw_nmem : w ∉ (G.neighborFinset w ∩ H).erase w' := fun hm =>
    G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hm).2).1)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (insert w ((G.neighborFinset w ∩ H).erase w')) (compN2 G H w)
  rw [Finset.card_insert_of_notMem hw_nmem, Finset.card_erase_add_one hw'_mem] at hc2
  dsimp only [H] at *
  omega

/-- **Universal Component-Internal Degree Bound for All `σ ≥ 5` and `|H| ≥ 4`**:
Even if `H` contains the unique low-degree vertex of `G`, every vertex `w ∈ H` with
`σ(G) ≤ G.degree w` satisfies `σ(G) ≤ 2 * deg_H(w)`. -/
theorem two_mul_degH_ge_sigma_of_card_ge_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hH4 : 4 ≤ (complComp G p w₀).card)
    (hw : w ∈ complComp G p w₀) (hdw : secondSmallestDegree G ≤ G.degree w) :
    secondSmallestDegree G ≤ 2 * (G.neighborFinset w ∩ complComp G p w₀).card := by
  classical
  let H := complComp G p w₀
  by_contra hlt
  change ¬ secondSmallestDegree G ≤ 2 * (G.neighborFinset w ∩ H).card at hlt
  have hlt' : 2 * (G.neighborFinset w ∩ H).card < secondSmallestDegree G := by omega
  have hsub_low : G.neighborFinset w ∩ H ⊆
      Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
    intro z hz
    obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
    have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz_nbr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hdz
    push Not at hdz
    have hge := two_mul_degH_ge_sigma_of_adj_high G hG hσ hmax hp hlen hw hzH hwz hdw hdz
    dsimp only [H] at *
    omega
  have hlow_card := card_degree_lt_sigma_le_one G
  have hNw_le1 : (G.neighborFinset w ∩ H).card ≤ 1 :=
    (Finset.card_le_card hsub_low).trans hlow_card
  have hHer_pos : 0 < (H.erase w).card := by
    rw [Finset.card_erase_of_mem hw]
    omega
  obtain ⟨u, hu_er⟩ := Finset.card_pos.mp hHer_pos
  obtain ⟨huw, huH⟩ := Finset.mem_erase.mp hu_er
  obtain ⟨q₀, _, hq₀_disj⟩ := exists_disjoint_path_of_mem_complComp hw huH
  have hNw_ge1 : 1 ≤ (G.neighborFinset w ∩ H).card := by
    cases q₀ with
    | nil => exact absurd rfl huw
    | @cons _ z _ hwz q' =>
        have hzH : z ∈ H := complComp_adj_mem hw (hq₀_disj z (by simp)) hwz
        exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, hzH⟩⟩
  have hNw_eq1 : (G.neighborFinset w ∩ H).card = 1 := by omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNw_eq1
  have hz_mem : z ∈ G.neighborFinset w ∩ H := hz_eq ▸ Finset.mem_singleton_self z
  have hz_low : z ∈ Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G :=
    hsub_low hz_mem
  have hzH : z ∈ H := (Finset.mem_inter.mp hz_mem).2
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz_mem).1
  have hzw_ne : z ≠ w := hwz.ne.symm
  have hlow_eq : (Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G) = {z} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hz_low, fun v hv => by
      by_contra hvz
      have hc2 : 2 ≤ (Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G).card :=
        Finset.one_lt_card.mpr ⟨v, hv, z, hz_low, hvz⟩
      omega⟩
  have hdeg_ge_of_ne : ∀ v : α, v ≠ z → secondSmallestDegree G ≤ G.degree v := fun v hvz => by
    by_contra hltv
    have hm : v ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hlow_eq, Finset.mem_singleton] at hm
    exact hvz hm
  have hdeg_w : G.degree w = (G.neighborFinset w ∩ H).card + (pathNbrs G p w).card := by
    rw [complComp_deg_eq_add_pathNbrs hw, complComp_filter_eq_inter]
  have hPw_ge : secondSmallestDegree G - 1 ≤ (pathNbrs G p w).card := by omega
  have hNz_er_sub : (G.neighborFinset z ∩ H).erase w ⊆ compN2 G H w := by
    intro v hv
    obtain ⟨hvw, hv_inter⟩ := Finset.mem_erase.mp hv
    obtain ⟨hzv_nbr, hvH⟩ := Finset.mem_inter.mp hv_inter
    have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp hzv_nbr
    have hnwv : ¬ G.Adj w v := fun hwv => by
      have hm : v ∈ G.neighborFinset w ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr hwv, hvH⟩
      rw [hz_eq, Finset.mem_singleton] at hm
      exact hzv.ne hm.symm
    exact mem_compN2.mpr ⟨mem_secondNeighbors.mpr ⟨hvw, hnwv, z, hwz, hzv⟩, hvH⟩
  have hsum_wz := degP_add_degP_le_sigma_of_adj_in_complComp G hG hσ hmax hp hlen hw hzH hwz
  have hNz_er_le1 : ((G.neighborFinset z ∩ H).erase w).card ≤ 1 := by
    have hc := Finset.card_le_card hNz_er_sub
    dsimp only [H] at *
    omega
  have hHsdiff_pos : 0 < (H \ ({w, z} : Finset α)).card := by
    have hc := Finset.card_sdiff_add_card_inter H ({w, z} : Finset α)
    have h2 : (H ∩ ({w, z} : Finset α)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    dsimp only [H] at *
    omega
  obtain ⟨u₁, hu₁_sdiff⟩ := Finset.card_pos.mp hHsdiff_pos
  obtain ⟨hu₁H, hu₁_nmem⟩ := Finset.mem_sdiff.mp hu₁_sdiff
  obtain ⟨q₁, _, hq₁_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu₁H
  obtain ⟨k₁, hk1, hk₁_le, hk₁_prev, hk₁_cur, hk₁_adj⟩ :=
    walk_first_outside_subset q₁ ({w, z} : Finset α) (by simp) hu₁_nmem
  let v₁ := q₁.getVert k₁
  have hv₁_H : v₁ ∈ H := mem_complComp_of_walk_disjoint q₁ hw hq₁_disj hk₁_le
  have hv₁_nmem : v₁ ≠ w ∧ v₁ ≠ z := by
    simpa [v₁, Finset.mem_insert, Finset.mem_singleton, not_or] using hk₁_cur
  have hprev_eq_z : q₁.getVert (k₁ - 1) = z := by
    rcases Finset.mem_insert.mp hk₁_prev with hw_eq | hz_eq'
    · have hadj : G.Adj w v₁ := hw_eq ▸ hk₁_adj
      have hm : v₁ ∈ G.neighborFinset w ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v₁).mpr hadj, hv₁_H⟩
      rw [hz_eq, Finset.mem_singleton] at hm
      exact False.elim (hv₁_nmem.2 hm)
    · exact Finset.mem_singleton.mp hz_eq'
  have hzv₁ : G.Adj z v₁ := hprev_eq_z ▸ hk₁_adj
  have hv₁_er : v₁ ∈ (G.neighborFinset z ∩ H).erase w :=
    Finset.mem_erase.mpr ⟨hv₁_nmem.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v₁).mpr hzv₁, hv₁_H⟩⟩
  have hNz_er_ge1 : 1 ≤ ((G.neighborFinset z ∩ H).erase w).card :=
    Finset.card_pos.mpr ⟨v₁, hv₁_er⟩
  have hNz_er_eq1 : (G.neighborFinset z ∩ H).erase w = {v₁} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : ((G.neighborFinset z ∩ H).erase w).card = 1)
    have hy1 : v₁ = y := Finset.mem_singleton.mp (hy ▸ hv₁_er)
    simpa [hy1] using hy
  have hNz_H_eq : G.neighborFinset z ∩ H = {w, v₁} := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      by_cases hyw : y = w
      · exact Or.inl hyw
      · exact Or.inr (Finset.mem_singleton.mp
          (hNz_er_eq1 ▸ Finset.mem_erase.mpr ⟨hyw, hy⟩))
    · rintro (hyw | hyv)
      · rw [hyw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hw⟩
      · rw [hyv]; exact (Finset.mem_erase.mp hv₁_er).2
  have hcompN2_ge1 : 1 ≤ (compN2 G H w).card :=
    (Finset.card_le_card hNz_er_sub).trans' hNz_er_ge1
  have hPz_zero : (pathNbrs G p z).card = 0 := by
    dsimp only [H] at hcompN2_ge1
    omega
  -- Pick u₂ ∈ H \ {w, z, v₁} to obtain v₂ ∈ N_H(v₁) \ {w, z, v₁}
  have hHsdiff2_pos : 0 < (H \ ({w, z, v₁} : Finset α)).card := by
    have hc := Finset.card_sdiff_add_card_inter H ({w, z, v₁} : Finset α)
    have h2 : (H ∩ ({w, z, v₁} : Finset α)).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two 1))
    dsimp only [H] at hc h2 ⊢
    omega
  obtain ⟨u₂, hu₂_sdiff⟩ := Finset.card_pos.mp hHsdiff2_pos
  obtain ⟨hu₂H, hu₂_nmem⟩ := Finset.mem_sdiff.mp hu₂_sdiff
  obtain ⟨q₂, _, hq₂_disj⟩ := exists_disjoint_path_of_mem_complComp hv₁_H hu₂H
  obtain ⟨k₂, _, hk₂_le, hk₂_prev, hk₂_cur, hk₂_adj⟩ :=
    walk_first_outside_subset q₂ ({w, z, v₁} : Finset α) (by simp) hu₂_nmem
  let v₂ := q₂.getVert k₂
  have hv₂_H : v₂ ∈ H := mem_complComp_of_walk_disjoint q₂ hv₁_H hq₂_disj hk₂_le
  have hv₂_nmem : v₂ ≠ w ∧ v₂ ≠ z ∧ v₂ ≠ v₁ := by
    simpa [v₂, Finset.mem_insert, Finset.mem_singleton, not_or] using hk₂_cur
  have hprev_eq_v₁ : q₂.getVert (k₂ - 1) = v₁ := by
    rcases Finset.mem_insert.mp hk₂_prev with hw_eq | hzv1
    · have hadj : G.Adj w v₂ := hw_eq ▸ hk₂_adj
      have hm : v₂ ∈ G.neighborFinset w ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v₂).mpr hadj, hv₂_H⟩
      rw [hz_eq, Finset.mem_singleton] at hm
      exact False.elim (hv₂_nmem.2.1 hm)
    · rcases Finset.mem_insert.mp hzv1 with hz_eq' | hv1_eq
      · have hadj : G.Adj z v₂ := hz_eq' ▸ hk₂_adj
        have hm : v₂ ∈ G.neighborFinset z ∩ H :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v₂).mpr hadj, hv₂_H⟩
        rw [hNz_H_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm1 | hm2
        · exact False.elim (hv₂_nmem.1 hm1)
        · exact False.elim (hv₂_nmem.2.2 hm2)
      · exact Finset.mem_singleton.mp hv1_eq
  have hv₁v₂ : G.Adj v₁ v₂ := hprev_eq_v₁ ▸ hk₂_adj
  have hv₁_deg : secondSmallestDegree G ≤ G.degree v₁ := hdeg_ge_of_ne v₁ hv₁_nmem.2
  have hv₂_deg : secondSmallestDegree G ≤ G.degree v₂ := hdeg_ge_of_ne v₂ hv₂_nmem.2.1
  have hdv₁_H : secondSmallestDegree G ≤ 2 * (G.neighborFinset v₁ ∩ H).card :=
    two_mul_degH_ge_sigma_of_adj_high G hG hσ hmax hp hlen hv₁_H hv₂_H hv₁v₂ hv₁_deg hv₂_deg
  have hv₁_H_ge3 : 3 ≤ (G.neighborFinset v₁ ∩ H).card := by
    dsimp only [H] at hdv₁_H ⊢
    omega
  -- Both pathNbrs G p w and (G.neighborFinset v₁ ∩ H).erase z lie inside secondNeighbors G z
  have hPw_sub_N2z : pathNbrs G p w ⊆ secondNeighbors G z := by
    intro x hx
    obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hx
    have hxz : x ≠ z := fun heq => complComp_disjoint_support hzH (heq ▸ hx_supp)
    have hnzx : ¬ G.Adj z x := fun hzx => by
      have hm : x ∈ pathNbrs G p z := mem_pathNbrs.mpr ⟨hzx, hx_supp⟩
      have hpos : 0 < (pathNbrs G p z).card := Finset.card_pos.mpr ⟨x, hm⟩
      omega
    exact mem_secondNeighbors.mpr ⟨hxz, hnzx, w, hwz.symm, hwx⟩
  have hNv1_sub_N2z : (G.neighborFinset v₁ ∩ H).erase z ⊆ secondNeighbors G z := by
    intro y hy
    obtain ⟨hyz, hy_inter⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy_nbr, hyH⟩ := Finset.mem_inter.mp hy_inter
    have hv₁y : G.Adj v₁ y := (G.mem_neighborFinset v₁ y).mp hy_nbr
    have hnyw : y ≠ w := fun heq => by
      have hm : v₁ ∈ G.neighborFinset w ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v₁).mpr (heq ▸ hv₁y.symm), hv₁_H⟩
      rw [hz_eq, Finset.mem_singleton] at hm
      exact hv₁_nmem.2 hm
    have hnzy : ¬ G.Adj z y := fun hzy => by
      have hm : y ∈ G.neighborFinset z ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hzy, hyH⟩
      rw [hNz_H_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm1 | hm2
      · exact hnyw hm1
      · exact hv₁y.ne hm2.symm
    exact mem_secondNeighbors.mpr ⟨hyz, hnzy, v₁, hzv₁, hv₁y⟩
  have hdisj_z : Disjoint (pathNbrs G p w) ((G.neighborFinset v₁ ∩ H).erase z) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact complComp_disjoint_support
      (Finset.mem_inter.mp (Finset.mem_erase.mp hx2).2).2 (mem_pathNbrs.mp hx1).2
  have hN2z_sub := Finset.union_subset hPw_sub_N2z hNv1_sub_N2z
  have hc_z := (Finset.card_le_card hN2z_sub).trans (card_secondNeighbors_le_sigma G hG hσ z)
  rw [Finset.card_union_of_disjoint hdisj_z] at hc_z
  have hz_mem_v1 : z ∈ G.neighborFinset v₁ ∩ H :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ z).mpr hzv₁.symm, hzH⟩
  rw [Finset.card_erase_of_mem hz_mem_v1] at hc_z
  dsimp only [H] at hPw_ge hv₁_H_ge3 hc_z ⊢
  omega

/-! ## Section 2: Automatic Ore Hamiltonian-Connectedness & Private-Attachment Degree Bound -/

/-- **Automatic Ore Hamiltonian-Connectedness for `4 ≤ |H| ≤ σ(G) - 1`**:
When `5 ≤ σ(G)`, `4 ≤ |H| ≤ σ(G) - 1`, and every vertex of `H` has degree `≥ σ(G)` in `G`,
`H` automatically satisfies Ore's Hamiltonian-connectedness condition (`deg_H u + deg_H v ≥ |H| + 1`). -/
theorem ore_of_complComp_card_le_sigma_sub_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hH4 : 4 ≤ (complComp G p w₀).card)
    (hH_le : (complComp G p w₀).card ≤ secondSmallestDegree G - 1)
    (hH_deg : ∀ v ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree v) :
    ∀ u ∈ complComp G p w₀, ∀ v ∈ complComp G p w₀, u ≠ v → ¬ G.Adj u v →
      (complComp G p w₀).card + 1 ≤
        (G.neighborFinset u ∩ complComp G p w₀).card +
        (G.neighborFinset v ∩ complComp G p w₀).card := by
  intro u hu v hv _ _
  have hdu := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen hH4 hu (hH_deg u hu)
  have hdv := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen hH4 hv (hH_deg v hv)
  omega

/-- **Automatic Ore Hamiltonian-Connectedness for Odd `σ(G)` at `|H| = σ(G)`**:
When `5 ≤ σ(G)` is odd, `|H| = σ(G)`, and every vertex of `H` has degree `≥ σ(G)` in `G`,
`H` automatically satisfies Ore's Hamiltonian-connectedness condition. -/
theorem ore_of_complComp_card_eq_sigma_of_odd [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G) (hσ_odd : Odd (secondSmallestDegree G))
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hH_deg : ∀ v ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree v) :
    ∀ u ∈ complComp G p w₀, ∀ v ∈ complComp G p w₀, u ≠ v → ¬ G.Adj u v →
      (complComp G p w₀).card + 1 ≤
        (G.neighborFinset u ∩ complComp G p w₀).card +
        (G.neighborFinset v ∩ complComp G p w₀).card := by
  intro u hu v hv _ _
  have hdu := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen (by omega) hu (hH_deg u hu)
  have hdv := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen (by omega) hv (hH_deg v hv)
  obtain ⟨k, hk⟩ := hσ_odd
  omega

/-- Private attachment vertices of `v ∈ H`: vertices `x ∈ attachSet G p H` adjacent to `v` and
to no other vertex of `H`. -/
noncomputable def privAttach (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (H : Finset α) (v : α) : Finset α :=
  (attachSet G p H).filter fun x => G.Adj v x ∧ ∀ z ∈ H, G.Adj z x → z = v

lemma mem_privAttach {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {H : Finset α} {v x : α} :
    x ∈ privAttach G p H v ↔
      x ∈ attachSet G p H ∧ G.Adj v x ∧ ∀ z ∈ H, G.Adj z x → z = v := by
  simp [privAttach]

/-- When `|H| = σ(G)` and `2 * deg_H(v) ≥ σ(G)` for every `v ∈ H`, any two non-adjacent vertices
in `H` share a neighbor in `H`, so `compN2 G H u = (H.erase u) \ (N(u) ∩ H)` and hence
`|compN2 G H u| + deg_H(u) + 1 = |H|`. -/
theorem card_compN2_eq_of_two_mul_degH_ge_sigma
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b w₀ u : α} {p : G.Walk a b}
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hdegH : ∀ v ∈ complComp G p w₀,
      secondSmallestDegree G ≤ 2 * (G.neighborFinset v ∩ complComp G p w₀).card)
    (hu : u ∈ complComp G p w₀) :
    (compN2 G (complComp G p w₀) u).card +
      (G.neighborFinset u ∩ complComp G p w₀).card + 1 = (complComp G p w₀).card := by
  classical
  let H := complComp G p w₀
  have hcomp_eq : compN2 G H u = H.erase u \ (G.neighborFinset u ∩ H) := by
    ext v
    simp only [mem_compN2, mem_secondNeighbors, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hvu, hnadj, _⟩, hvH⟩
      exact ⟨⟨hvu, hvH⟩, fun ⟨huv, _⟩ => hnadj huv⟩
    · rintro ⟨⟨hvu, hvH⟩, hnuv⟩
      have hnadj : ¬ G.Adj u v := fun huv => hnuv ⟨huv, hvH⟩
      have hNu_sub : G.neighborFinset u ∩ H ⊆ (H.erase u).erase v := by
        intro z hz
        obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
        exact Finset.mem_erase.mpr ⟨fun heq => hnadj (heq ▸ huz),
          Finset.mem_erase.mpr ⟨huz.ne.symm, hzH⟩⟩
      have hNv_sub : G.neighborFinset v ∩ H ⊆ (H.erase u).erase v := by
        intro z hz
        obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
        have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz_nbr
        exact Finset.mem_erase.mpr ⟨hvz.ne.symm,
          Finset.mem_erase.mpr ⟨fun heq => hnadj (heq ▸ hvz.symm), hzH⟩⟩
      have hv_er : v ∈ H.erase u := Finset.mem_erase.mpr ⟨hvu, hvH⟩
      have hT1 := Finset.card_erase_add_one hv_er
      have hT2 := Finset.card_erase_add_one hu
      have hdu := hdegH u hu
      have hdv := hdegH v hvH
      have hinter_pos : 0 < ((G.neighborFinset u ∩ H) ∩ (G.neighborFinset v ∩ H)).card := by
        have h1 := Finset.card_le_card (Finset.union_subset hNu_sub hNv_sub)
        have h2 := Finset.card_union_add_card_inter (G.neighborFinset u ∩ H) (G.neighborFinset v ∩ H)
        dsimp only [H] at *
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw1).1
      have hwv : G.Adj w v := ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw2).1).symm
      exact ⟨⟨hvu, hnadj, w, huw, hwv⟩, hvH⟩
  have hNu_sub : G.neighborFinset u ∩ H ⊆ H.erase u := fun z hz =>
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1).ne.symm,
      (Finset.mem_inter.mp hz).2⟩
  rw [hcomp_eq, Finset.card_sdiff_of_subset hNu_sub, Finset.card_erase_of_mem hu]
  have hcard_le : (G.neighborFinset u ∩ H).card ≤ (H.erase u).card := Finset.card_le_card hNu_sub
  rw [Finset.card_erase_of_mem hu] at hcard_le
  have hu_pos : 1 ≤ H.card := Finset.card_pos.mpr ⟨u, hu⟩
  dsimp only [H] at hcard_le hu_pos ⊢
  omega

/-- **Private-Attachment Non-Neighbor Budget**:
At `|H| = σ(G)` (`5 ≤ σ(G)`), along any edge `v ~ w` in `H` (where all vertices of `H` have
degree `≥ σ(G)`),
`p_priv(v) + (σ - 1 - deg_H(v)) + (σ - 1 - deg_H(w)) ≤ σ - 1`. -/
theorem card_Ppriv_add_nonNbrs_le_sigma_sub_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ v w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hH_deg : ∀ x ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree x)
    (hv : v ∈ complComp G p w₀) (hw : w ∈ complComp G p w₀) (hvw : G.Adj v w) :
    (privAttach G p (complComp G p w₀) v).card +
      (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card) +
      (secondSmallestDegree G - 1 - (G.neighborFinset w ∩ complComp G p w₀).card) ≤
        secondSmallestDegree G - 1 := by
  classical
  let H := complComp G p w₀
  have hpriv_sub : privAttach G p H v ⊆ pathNbrs G p v := fun x hx => by
    obtain ⟨hxA, hvx, _⟩ := mem_privAttach.mp hx
    exact mem_pathNbrs.mpr ⟨hvx, (mem_attachSet.mp hxA).1⟩
  have hpriv_le := Finset.card_le_card hpriv_sub
  have hdeg_w : G.degree w = (G.neighborFinset w ∩ H).card + (pathNbrs G p w).card := by
    rw [complComp_deg_eq_add_pathNbrs hw, complComp_filter_eq_inter]
  have hdw_ge := hH_deg w hw
  have hdegH_all : ∀ x ∈ H, secondSmallestDegree G ≤ 2 * (G.neighborFinset x ∩ H).card :=
    fun x hx => two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
      (by omega) hx (hH_deg x hx)
  have hcompN2 := card_compN2_eq_of_two_mul_degH_ge_sigma G hH_eq hdegH_all hv
  have hsumP := degP_add_degP_le_sigma_of_adj_in_complComp G hG hσ hmax hp hlen hv hw hvw
  have hdv_le : (G.neighborFinset v ∩ H).card ≤ secondSmallestDegree G - 1 := by
    have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hc
    dsimp only [H] at hH_eq hc ⊢
    omega
  have hdw_le : (G.neighborFinset w ∩ H).card ≤ secondSmallestDegree G - 1 := by
    have hsub : G.neighborFinset w ∩ H ⊆ H.erase w := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw] at hc
    dsimp only [H] at hH_eq hc ⊢
    omega
  dsimp only [H] at *
  omega

/-! ## Section 3: Elimination of Hamiltonian-Connected Components at `|H| = σ(G)` -/

lemma attach_card_ge_two_of_two_connected {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) :
    2 ≤ (attachSet G p (complComp G p w₀)).card := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  by_contra hA_lt
  change ¬ 2 ≤ A.card at hA_lt
  have hA_le1 : A.card ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos A.card with hA0 | _
  · obtain ⟨q⟩ := hG.preconnected w₀ a
    obtain ⟨k', _, _, _, _, _, _, hxk_A⟩ :=
      exists_walk_first_mem_support_c q hw₀ p.start_mem_support
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q.getVert k', hxk_A⟩
    omega
  · have hA_eq1 : A.card = 1 := by omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hA_eq1
    have hcA : c ∈ A := hc_eq ▸ Finset.mem_singleton_self c
    obtain ⟨hc_supp, v, hvH, hvc⟩ := mem_attachSet.mp hcA
    have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
    have hca : a ≠ c := fun heq =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hv_nmem (heq ▸ hvc)
    have hw₀_ne : w₀ ≠ c := fun heq => hw₀ (heq ▸ hc_supp)
    obtain ⟨qw⟩ := (h2c c).preconnected ⟨w₀, hw₀_ne⟩ ⟨a, hca⟩
    obtain ⟨q, hnc⟩ := induce_walk_to_graph_c qw
    obtain ⟨k', _, _, _, _, _, _, hxk_A⟩ :=
      exists_walk_first_mem_support_c q hw₀ p.start_mem_support
    change q.getVert k' ∈ A at hxk_A
    rw [hc_eq] at hxk_A
    have hxk_c : q.getVert k' = c := Finset.mem_singleton.mp hxk_A
    have hmem := Walk.getVert_mem_support q k'
    rw [hxk_c] at hmem
    exact hnc hmem

omit [Fintype α] [DecidableEq α] in
private lemma orderEmb_sum_sub_eq_c (m : ℕ) (hm : 1 ≤ m) (e : Fin m ↪o ℕ) :
    ∀ (r : ℕ) (hr : r < m),
      ∑ k : Fin r, (e ⟨k.1 + 1, by omega⟩ - e ⟨k.1, by omega⟩) =
        e ⟨r, hr⟩ - e ⟨0, hm⟩ := by
  intro r
  induction r with
  | zero =>
      intro hr
      simp
  | succ r ih =>
      intro hr
      have hr0 : r < m := by omega
      rw [Fin.sum_univ_castSucc]
      have hih := ih hr0
      have hle1 : e ⟨0, hm⟩ ≤ e ⟨r, hr0⟩ := e.monotone (by simp [Fin.le_def])
      have hle2 : e ⟨r, hr0⟩ ≤ e ⟨r + 1, hr⟩ := e.monotone (by simp [Fin.le_def])
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      omega

private lemma ham_conn_sigma_lower_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀)
    {σ : ℕ} (hσ2 : 2 ≤ σ) (hH_eq : (complComp G p w₀).card = σ)
    {m : ℕ} (hm2 : 2 ≤ m)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.range (L + 1))
    (hI_mem : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (e : Fin m ↪o ℕ) (he_mem : ∀ r : Fin m, e r ∈ I) :
    let H := complComp G p w₀
    let Bad : Finset (Fin (m - 1)) := Finset.univ.filter fun r =>
      ∀ u ∈ H, ∀ v ∈ H,
        G.Adj u (p.getVert (e ⟨r.1, by omega⟩)) →
        G.Adj v (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u = v
    (m + 1) * σ + m ≤ L + 1 + Bad.card * (σ - 1) := by
  classical
  intro H Bad
  have he_bounds : ∀ r : Fin m, e r ≤ L := fun r => by
    have := Finset.mem_range.mp (hI_sub (he_mem r))
    omega
  have exists_ham_from : ∀ u ∈ H, ∃ v ∈ H, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length + 1 = σ ∧ ∀ z ∈ q.support, z ∈ H := fun u hu => by
    have her_pos : 0 < (H.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      change 0 < (complComp G p w₀).card - 1
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
    obtain ⟨hvu, hvH⟩ := Finset.mem_erase.mp hv
    obtain ⟨q, hq_p, hq_len, hq_s⟩ := hham u hu v hvH hvu.symm
    exact ⟨v, hvH, q, hq_p, by change q.length + 1 = (complComp G p w₀).card at hq_len; omega, hq_s⟩
  have hstart : σ ≤ e ⟨0, by omega⟩ := by
    obtain ⟨_, u, huH, hua⟩ := mem_attachSet.mp (hI_mem (e ⟨0, by omega⟩) (he_mem ⟨0, by omega⟩))
    obtain ⟨_, _, q, hq_p, hq_len, hq_s⟩ := exists_ham_from u huH
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) (by rw [hlen]; exact he_bounds _) hua
    omega
  have hend : e ⟨m - 1, by omega⟩ + σ ≤ L := by
    obtain ⟨_, u, huH, hua⟩ :=
      mem_attachSet.mp (hI_mem (e ⟨m - 1, by omega⟩) (he_mem ⟨m - 1, by omega⟩))
    obtain ⟨_, _, q, hq_p, hq_len, hq_s⟩ := exists_ham_from u huH
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) (by rw [hlen]; exact he_bounds _) hua
    omega
  have hgap_all : ∀ r : Fin (m - 1),
      σ + 1 ≤ (e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) +
        (if r ∈ Bad then σ - 1 else 0) := by
    intro r
    have hlt : e ⟨r.1, by omega⟩ < e ⟨r.1 + 1, by omega⟩ :=
      e.strictMono (by simp [Fin.lt_def])
    by_cases hr : r ∈ Bad
    · simp only [hr, ↓reduceIte]
      have hbad := (Finset.mem_filter.mp hr).2
      obtain ⟨_, u, huH, hu1⟩ :=
        mem_attachSet.mp (hI_mem (e ⟨r.1, by omega⟩) (he_mem ⟨r.1, by omega⟩))
      obtain ⟨_, v, hvH, hv2⟩ :=
        mem_attachSet.mp (hI_mem (e ⟨r.1 + 1, by omega⟩) (he_mem ⟨r.1 + 1, by omega⟩))
      have huv : u = v := hbad u huH v hvH hu1 hv2
      have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
      have hlt_p : e ⟨r.1, by omega⟩ < p.length := by
        have := he_bounds ⟨r.1 + 1, by omega⟩; omega
      have hne_succ : e ⟨r.1 + 1, by omega⟩ ≠ e ⟨r.1, by omega⟩ + 1 := fun heq =>
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem hlt_p hu1
          (by rw [← heq]; exact huv ▸ hv2)
      omega
    · simp only [hr, ↓reduceIte]
      have hr' : ¬ r ∈ Bad := hr
      rw [Finset.mem_filter] at hr'
      push Not at hr'
      obtain ⟨u, huH, v, hvH, hu1, hv2, huv⟩ := hr' (Finset.mem_univ r)
      obtain ⟨q, hq_p, hq_len, hq_s⟩ := hham u huH v hvH huv
      have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_p
        (fun z hz => complComp_disjoint_support (hq_s z hz)) hlt
        (by rw [hlen]; exact he_bounds ⟨r.1 + 1, by omega⟩) hu1 hv2
      change q.length + 1 = (complComp G p w₀).card at hq_len
      omega
  have hsum : ∑ r : Fin (m - 1), (σ + 1) ≤
      ∑ r : Fin (m - 1), ((e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) +
        (if r ∈ Bad then σ - 1 else 0)) :=
    Finset.sum_le_sum fun r _ => hgap_all r
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    orderEmb_sum_sub_eq_c m (by omega) e (m - 1) (by omega),
    Finset.sum_ite_mem Finset.univ Bad, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul] at hsum
  have h_mul : (m - 1) * (σ + 1) + 2 * σ + 1 = (m + 1) * σ + m := by
    have hm_eq : m - 1 + 1 = m := by omega
    calc (m - 1) * (σ + 1) + 2 * σ + 1
        = ((m - 1) + 1 + 1) * σ + ((m - 1) + 1) := by ring
      _ = (m + 1) * σ + m := by rw [hm_eq]
  have h0_le : e ⟨0, by omega⟩ ≤ e ⟨m - 1, by omega⟩ :=
    e.monotone (by simp [Fin.le_def])
  omega

private lemma ham_conn_bad_le_sum_priv {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {m : ℕ} (hm2 : 2 ≤ m)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.range (L + 1))
    (hI_mem : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (e : Fin m ↪o ℕ) (he_mem : ∀ r : Fin m, e r ∈ I) :
    let H := complComp G p w₀
    let Bad : Finset (Fin (m - 1)) := Finset.univ.filter fun r =>
      ∀ u ∈ H, ∀ v ∈ H,
        G.Adj u (p.getVert (e ⟨r.1, by omega⟩)) →
        G.Adj v (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u = v
    Bad.card ≤ ∑ v ∈ H, ((privAttach G p H v).card - 1) := by
  classical
  intro H Bad
  let Bad_v : α → Finset (Fin (m - 1)) := fun v =>
    Bad.filter fun r => p.getVert (e ⟨r.1 + 1, by omega⟩) ∈ privAttach G p H v
  have hBad_cover : Bad ⊆ H.biUnion Bad_v := by
    intro r hr
    have hbad := (Finset.mem_filter.mp hr).2
    have hx1A := hI_mem _ (he_mem ⟨r.1, by omega⟩)
    have hx2A := hI_mem _ (he_mem ⟨r.1 + 1, by omega⟩)
    obtain ⟨_, u', hu'H, hu'1⟩ := mem_attachSet.mp hx1A
    obtain ⟨_, v', hv'H, hv'2⟩ := mem_attachSet.mp hx2A
    have huv : u' = v' := hbad u' hu'H v' hv'H hu'1 hv'2
    refine Finset.mem_biUnion.mpr ⟨u', hu'H, Finset.mem_filter.mpr ⟨hr, mem_privAttach.mpr
      ⟨hx2A, huv ▸ hv'2, fun w' hw'H hw'2 => (hbad u' hu'H w' hw'H hu'1 hw'2).symm⟩⟩⟩
  have hBad_v_card : ∀ v ∈ H, (Bad_v v).card ≤ (privAttach G p H v).card - 1 := by
    intro v _
    by_cases hne : (Bad_v v).Nonempty
    · let S_idx : Finset ℕ := I.filter fun i => p.getVert i ∈ privAttach G p H v
      obtain ⟨r₀, hr₀⟩ := hne
      have hx2_priv := (Finset.mem_filter.mp hr₀).2
      have hS_ne : S_idx.Nonempty :=
        ⟨e ⟨r₀.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨he_mem _, hx2_priv⟩⟩
      let i_min := S_idx.min' hS_ne
      let x_min := p.getVert i_min
      have hx_min_priv : x_min ∈ privAttach G p H v :=
        (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
      have hinj : (Bad_v v).card ≤ ((privAttach G p H v).erase x_min).card := by
        refine Finset.card_le_card_of_injOn (fun r => p.getVert (e ⟨r.1 + 1, by omega⟩)) ?_ ?_
        · intro r hr
          have hr_Bad := (Finset.mem_filter.mp hr).1
          have hr_priv := (Finset.mem_filter.mp hr).2
          have hbad := (Finset.mem_filter.mp hr_Bad).2
          have hx1_mem := hI_mem _ (he_mem ⟨r.1, by omega⟩)
          obtain ⟨_, w₁, hw₁H, hw₁1⟩ := mem_attachSet.mp hx1_mem
          obtain ⟨hx2A, hv_adj_r, huniq⟩ := mem_privAttach.mp hr_priv
          obtain ⟨_, z, hzH, hz2⟩ := mem_attachSet.mp hx2A
          have hzv : z = v := huniq z hzH hz2
          have hvH' : v ∈ H := hzv ▸ hzH
          have hw₁_eq_v : w₁ = v := hbad w₁ hw₁H v hvH' hw₁1 hv_adj_r
          have hx1_priv : p.getVert (e ⟨r.1, by omega⟩) ∈ privAttach G p H v :=
            mem_privAttach.mpr ⟨hx1_mem, hw₁_eq_v ▸ hw₁1, fun w' hw'H hw'1 =>
              hbad w' hw'H v hvH' hw'1 hv_adj_r⟩
          have hi1_memS : e ⟨r.1, by omega⟩ ∈ S_idx :=
            Finset.mem_filter.mpr ⟨he_mem _, hx1_priv⟩
          have hmin_le : i_min ≤ e ⟨r.1, by omega⟩ := Finset.min'_le S_idx _ hi1_memS
          have hlt : i_min < e ⟨r.1 + 1, by omega⟩ :=
            lt_of_le_of_lt hmin_le (e.strictMono (by simp [Fin.lt_def]))
          have hi_min_le : i_min ≤ p.length := by
            have := Finset.mem_range.mp (hI_sub (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).1)
            omega
          have her1_le : e ⟨r.1 + 1, by omega⟩ ≤ p.length := by
            have := Finset.mem_range.mp (hI_sub (he_mem ⟨r.1 + 1, by omega⟩))
            omega
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hr_priv⟩
          have heq_idx := getVert_inj_of_isPath hp her1_le hi_min_le heq
          omega
        · intro r₁ _ r₂ _ heq
          have h1 : e ⟨r₁.1 + 1, by omega⟩ ≤ p.length := by
            have := Finset.mem_range.mp (hI_sub (he_mem ⟨r₁.1 + 1, by omega⟩)); omega
          have h2 : e ⟨r₂.1 + 1, by omega⟩ ≤ p.length := by
            have := Finset.mem_range.mp (hI_sub (he_mem ⟨r₂.1 + 1, by omega⟩)); omega
          have he := e.injective (getVert_inj_of_isPath hp h1 h2 heq)
          have hv : r₁.1 + 1 = r₂.1 + 1 := congrArg Fin.val he
          exact Fin.ext (by omega)
      rw [Finset.card_erase_of_mem hx_min_priv] at hinj
      exact hinj
    · have h0 : Bad_v v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [h0, Finset.card_empty]
      exact Nat.zero_le _
  exact (Finset.card_le_card hBad_cover).trans
    ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hBad_v_card))

/-- **Rooted Parity-Cover Elimination at `|H| = σ(G)`**:
For `5 ≤ σ(G)`, any Hamiltonian-connected component `H` of size `|H| = σ(G)` (all vertices of
degree `≥ σ(G)`) is eliminated whenever there exists a root `u ∈ H` adjacent to every heavy
private-attachment vertex `v ∈ H` (`σ ≤ p_priv(v) * (σ - 1 - deg_H(v))`) and either such a heavy
vertex exists or `u` is non-universal (`deg_H(u) + 1 < σ`). -/
theorem not_nonclique_complComp_of_card_eq_sigma_of_common_nbr_degH [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (_hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hdegH_all : ∀ v ∈ complComp G p w₀,
      secondSmallestDegree G ≤ 2 * (G.neighborFinset v ∩ complComp G p w₀).card)
    (hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    (huH : u ∈ complComp G p w₀)
    (hu_cov : ∀ v ∈ complComp G p w₀,
      secondSmallestDegree G ≤
        (privAttach G p (complComp G p w₀) v).card *
          (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card) →
      G.Adj u v)
    (hu_pos : (∃ v ∈ complComp G p w₀,
        secondSmallestDegree G ≤
          (privAttach G p (complComp G p w₀) v).card *
            (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card)) ∨
      (G.neighborFinset u ∩ complComp G p w₀).card + 1 < secondSmallestDegree G) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  have hP_card : P.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hHu_eq : complComp G p u = H := complComp_eq_of_mem_c huH
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  have hdegH_le : ∀ v ∈ H, (G.neighborFinset v ∩ H).card ≤ σ - 1 := fun v hv => by
    have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hc
    dsimp only [H, σ] at hH_eq hc ⊢
    omega
  have hdist_H_le2 : ∀ v ∈ H, v ≠ u → ¬ G.Adj u v → G.dist u v = 2 := fun v hv hvu hnuv => by
    have hv_mem : v ∈ compN2 G H u := by
      have hNu_sub : G.neighborFinset u ∩ H ⊆ (H.erase u).erase v := fun z hz => by
        obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
        exact Finset.mem_erase.mpr ⟨fun heq => hnuv (heq ▸ huz),
          Finset.mem_erase.mpr ⟨huz.ne.symm, hzH⟩⟩
      have hNv_sub : G.neighborFinset v ∩ H ⊆ (H.erase u).erase v := fun z hz => by
        obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
        have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz_nbr
        exact Finset.mem_erase.mpr ⟨hvz.ne.symm,
          Finset.mem_erase.mpr ⟨fun heq => hnuv (heq ▸ hvz.symm), hzH⟩⟩
      have hv_er : v ∈ H.erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
      have hT1 := Finset.card_erase_add_one hv_er
      have hT2 := Finset.card_erase_add_one huH
      have hdu := hdegH_all u huH
      have hdv := hdegH_all v hv
      have hinter_pos : 0 < ((G.neighborFinset u ∩ H) ∩ (G.neighborFinset v ∩ H)).card := by
        have h1 := Finset.card_le_card (Finset.union_subset hNu_sub hNv_sub)
        have h2 := Finset.card_union_add_card_inter (G.neighborFinset u ∩ H) (G.neighborFinset v ∩ H)
        dsimp only [H, σ] at *
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw1).1
      have hwv : G.Adj w v := ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw2).1).symm
      exact mem_compN2.mpr ⟨mem_secondNeighbors.mpr ⟨hvu, hnuv, w, huw, hwv⟩, hv⟩
    exact dist_eq_two_of_mem_secondNeighbors hG (mem_compN2.mp hv_mem).1
  -- Setup index embedding of A for lower bound
  let m := A.card
  let I := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A
  have hI_sub : I ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hI_mem : ∀ i ∈ I, p.getVert i ∈ A := fun i hi => (Finset.mem_filter.mp hi).2
  have hI_card : I.card = m := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact hI_mem i hi
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (hI_sub hi₁)
      have h2 := Finset.mem_range.mp (hI_sub hi₂)
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hx).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
  let e : Fin m ↪o ℕ := I.orderEmbOfFin hI_card
  have he_mem : ∀ r : Fin m, e r ∈ I := fun r => Finset.orderEmbOfFin_mem I hI_card r
  let Bad : Finset (Fin (m - 1)) := Finset.univ.filter fun r =>
    ∀ u' ∈ H, ∀ v' ∈ H,
      G.Adj u' (p.getVert (e ⟨r.1, by omega⟩)) →
      G.Adj v' (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u' = v'
  have hLB := ham_conn_sigma_lower_bound hmax hp hlen hham (by omega) hH_eq hA2 I hI_sub hI_mem e he_mem
  have hBad_bd := ham_conn_bad_le_sum_priv hp hlen hA2 I hI_sub hI_mem e he_mem
  -- Partition A by distance parity from u and setup parity cover
  let A_odd := A.filter fun x => ¬ Even (G.dist u x)
  let A_even := A.filter fun x => Even (G.dist u x)
  let A_even_entry := A.filter fun x =>
    Even (G.dist u x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x
  let f_b : α → α := fun x =>
    if hx : ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x then
      Classical.choose hx
    else u
  have hf_b : ∀ x ∈ attachSet G p (complComp G p u), Even (G.dist u x) →
      (∃ b₀ ∈ complComp G p u, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x) →
      f_b x ∈ complComp G p u ∧ G.Adj (f_b x) x ∧ G.dist u (f_b x) + 1 = G.dist u x := by
    intro x _ _ hex
    rw [hHu_eq] at hex ⊢
    dsimp only [f_b]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let B_even := A_even_entry.image f_b
  let N_u := G.neighborFinset u ∩ H
  let M_u := H \ N_u
  have hNu_sub_H : N_u ⊆ H := Finset.inter_subset_right
  have hBu_sub_Nu : B_even ⊆ N_u := by
    intro b₀ hb₀
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb₀
    have hev_x : Even (G.dist u x) := (Finset.mem_filter.mp hx).2.1
    obtain ⟨b₁, hb₁H, hb₁x, hdb₁⟩ := (Finset.mem_filter.mp hx).2.2
    have hx_ev_spec := (hf_b x (by rw [hHu_eq]; exact (Finset.mem_filter.mp hx).1)
      hev_x (by rw [hHu_eq]; exact ⟨b₁, hb₁H, hb₁x, hdb₁⟩))
    rw [hHu_eq] at hx_ev_spec
    obtain ⟨hbH, _, hdb⟩ := hx_ev_spec
    have hbu_ne : f_b x ≠ u := by
      intro heq
      rw [heq, SimpleGraph.dist_self] at hdb
      rw [← hdb] at hev_x
      exact absurd hev_x (by decide)
    have hub : G.Adj u (f_b x) := by
      by_contra hnub
      have hd2 := hdist_H_le2 (f_b x) hbH hbu_ne hnub
      rw [hd2] at hdb
      rw [← hdb] at hev_x
      exact absurd hev_x (by decide)
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u (f_b x)).mpr hub, hbH⟩
  -- For v ∈ N_u: privAttach G p H v ⊆ A_even_entry and f_b = v on privAttach G p H v
  have hpriv_Nu_even : ∀ v ∈ N_u, ∀ x ∈ privAttach G p H v,
      x ∈ A_even_entry ∧ f_b x = v := by
    intro v hv x hx
    obtain ⟨hv_nbr, hvH⟩ := Finset.mem_inter.mp hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_nbr
    obtain ⟨hxA, hvx, huniq⟩ := mem_privAttach.mp hx
    have hvu : v ≠ u := huv.ne.symm
    have hux : ¬ G.Adj u x := fun hux => hvu (huniq u huH hux).symm
    have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ (mem_attachSet.mp hxA).1)
    have hd_ux : G.dist u x = 2 :=
      dist_eq_two_of_adj_adj_not_adj''' hG hxu.symm hux huv hvx
    have hd_uv : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
    have hex : ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x :=
      ⟨v, hvH, hvx, by rw [hd_ux, hd_uv]⟩
    have hx_entry : x ∈ A_even_entry := Finset.mem_filter.mpr ⟨hxA, hd_ux ▸ ⟨1, rfl⟩, hex⟩
    have hfb_eq : f_b x = v := by
      have hspec := Classical.choose_spec hex
      dsimp only [f_b]
      simp only [hex, ↓reduceDIte]
      exact huniq _ hspec.1 hspec.2.1
    exact ⟨hx_entry, hfb_eq⟩
  -- Fiber sum for A_even_entry: B_even.card + ∑ v ∈ N_u, ((privAttach G p H v).card - 1) ≤ A_even_entry.card
  have hNu_priv_sum :
      B_even.card + ∑ v ∈ N_u, ((privAttach G p H v).card - 1) ≤ A_even_entry.card := by
    let Fib : α → Finset α := fun b₀ => A_even_entry.filter fun x => f_b x = b₀
    have hFib_sum : ∑ b₀ ∈ B_even, (Fib b₀).card = A_even_entry.card := by
      have hdisj : Set.PairwiseDisjoint (B_even : Set α) Fib := fun b₁ _ b₂ _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Fib, B_even, Finset.mem_image]
      constructor
      · rintro ⟨_, _, hx_f⟩; exact hx_f.1
      · intro hx; exact ⟨f_b x, ⟨x, hx, rfl⟩, hx, rfl⟩
    have hFib_ge : ∀ b₀ ∈ B_even, 1 + ((privAttach G p H b₀).card - 1) ≤ (Fib b₀).card := by
      intro b₀ hb₀
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hb₀
      have hpos : 1 ≤ (Fib (f_b x₀)).card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
      have hb₀Nu := hBu_sub_Nu hb₀
      have hsub : privAttach G p H (f_b x₀) ⊆ Fib (f_b x₀) := fun y hy =>
        Finset.mem_filter.mpr (hpriv_Nu_even (f_b x₀) hb₀Nu y hy)
      have hc := Finset.card_le_card hsub
      omega
    have hNu_zero : ∀ v ∈ N_u \ B_even, (privAttach G p H v).card - 1 = 0 := by
      intro v hv
      obtain ⟨hvNu, hv_nB⟩ := Finset.mem_sdiff.mp hv
      have h0 : privAttach G p H v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx_e, hx_fb⟩ := hpriv_Nu_even v hvNu x hx
        exact hv_nB (Finset.mem_image.mpr ⟨x, hx_e, hx_fb⟩)
      rw [h0, Finset.card_empty]
    have hsplit : ∑ v ∈ N_u, ((privAttach G p H v).card - 1) =
        (∑ v ∈ N_u \ B_even, ((privAttach G p H v).card - 1)) +
          ∑ v ∈ B_even, ((privAttach G p H v).card - 1) :=
      (Finset.sum_sdiff hBu_sub_Nu).symm
    have hzero_sum : ∑ v ∈ N_u \ B_even, ((privAttach G p H v).card - 1) = 0 :=
      Finset.sum_eq_zero hNu_zero
    have h1 := Finset.sum_le_sum hFib_ge
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one, hFib_sum] at h1
    omega
  -- Split privAttach on M_u into A_odd and A_even
  let P_odd : α → Finset α := fun v => privAttach G p H v ∩ A_odd
  let P_even : α → Finset α := fun v => privAttach G p H v ∩ A_even
  have hP_oe_card : ∀ v : α, (P_odd v).card + (P_even v).card = (privAttach G p H v).card := by
    intro v
    have hc := Finset.card_filter_add_card_filter_not
      (s := privAttach G p H v) (p := fun x => ¬ Even (G.dist u x))
    have h1 : (privAttach G p H v).filter (fun x => ¬ Even (G.dist u x)) = P_odd v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, P_odd, A_odd, mem_privAttach]
      tauto
    have h2 : (privAttach G p H v).filter (fun x => ¬ ¬ Even (G.dist u x)) = P_even v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, P_even, A_even, mem_privAttach, not_not]
      tauto
    rw [h1, h2] at hc
    exact hc
  have hPeven_sub : ∀ v ∈ M_u, P_even v ⊆ A_even \ A_even_entry := by
    intro v hv x hx
    obtain ⟨hx_priv, hx_ev⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxA, hvx, huniq⟩ := mem_privAttach.mp hx_priv
    have hvH := (Finset.mem_sdiff.mp hv).1
    have hv_nNu := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨hx_ev, fun hx_ent => ?_⟩
    obtain ⟨_, _, b₀, hb₀H, hb₀x, hdb₀⟩ := Finset.mem_filter.mp hx_ent
    have hb₀_v : b₀ = v := huniq b₀ hb₀H hb₀x
    rw [hb₀_v] at hdb₀
    have hev_x : Even (G.dist u x) := (Finset.mem_filter.mp hx_ev).2
    by_cases hvu : v = u
    · rw [hvu, SimpleGraph.dist_self] at hdb₀
      rw [← hdb₀] at hev_x
      exact absurd hev_x (by decide)
    · have hnuv : ¬ G.Adj u v := fun huv =>
        hv_nNu (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvH⟩)
      have hduv := hdist_H_le2 v hvH hvu hnuv
      rw [hduv] at hdb₀
      rw [← hdb₀] at hev_x
      exact absurd hev_x (by decide)
  have hPeven_disj : Set.PairwiseDisjoint (M_u : Set α) P_even := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := mem_privAttach.mp (Finset.mem_inter.mp hx1).1
    have h2 := mem_privAttach.mp (Finset.mem_inter.mp hx2).1
    obtain ⟨_, z, hzH, hzx⟩ := mem_attachSet.mp h1.1
    exact hne ((h1.2.2 z hzH hzx).symm.trans (h2.2.2 z hzH hzx))
  have hA_even_entry_sub : A_even_entry ⊆ A_even := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hPeven_sum : A_even_entry.card + ∑ v ∈ M_u, (P_even v).card ≤ A_even.card := by
    have hdisj_ee : Disjoint A_even_entry (M_u.biUnion P_even) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨v, hvM, hxv⟩ := Finset.mem_biUnion.mp hx2
      exact (Finset.mem_sdiff.mp (hPeven_sub v hvM hxv)).2 hx1
    have hsub : A_even_entry ∪ M_u.biUnion P_even ⊆ A_even := Finset.union_subset
      hA_even_entry_sub (Finset.biUnion_subset.mpr fun v hv x hx =>
        (Finset.mem_sdiff.mp (hPeven_sub v hv hx)).1)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_ee, Finset.card_biUnion hPeven_disj] at hc
    exact hc
  -- Cover upper bound on P.card = L + 1 via mem_posEvenDist_cover_of_complComp
  have hcov := mem_posEvenDist_cover_of_complComp hG hu_nmem hf_b
  simp only [hHu_eq] at hcov
  have hP_sub : P ⊆ A_odd ∪ (posEvenDist G u ∩ P) ∪
      (A_odd.biUnion fun x => posEvenDist G x ∩ P) ∪
      (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P) := by
    intro z hzP
    have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
    rcases hcov z hz_supp with hz_u | hz_A | ⟨x, hx, hzx⟩ | ⟨b₀, hb₀, hzb⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_u, hzP⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz_A))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_inter.mpr ⟨hzx, hzP⟩⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b₀, hb₀, Finset.mem_inter.mpr ⟨hzb, hzP⟩⟩)
  have hcap : ∀ z : α, (posEvenDist G z ∩ P).card + (posEvenDist G z ∩ H).card ≤ σ := fun z => by
    have hdisj : Disjoint (posEvenDist G z ∩ P) (posEvenDist G z ∩ H) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact complComp_disjoint_support (Finset.mem_inter.mp hy2).2
        (List.mem_toFinset.mp (Finset.mem_inter.mp hy1).2)
    have hsub := Finset.union_subset
      (Finset.inter_subset_left : posEvenDist G z ∩ P ⊆ posEvenDist G z)
      (Finset.inter_subset_left : posEvenDist G z ∩ H ⊆ posEvenDist G z)
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ z)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    exact hc
  have hcap_compN2 : ∀ v ∈ H,
      (posEvenDist G v ∩ P).card + (σ - 1 - (G.neighborFinset v ∩ H).card) ≤ σ := fun v hv => by
    have hc := hcap v
    have hsub : compN2 G H v ⊆ posEvenDist G v ∩ H := fun y hy =>
      Finset.mem_inter.mpr ⟨secondNeighbors_subset_posEvenDist hG v (mem_compN2.mp hy).1,
        (mem_compN2.mp hy).2⟩
    have hcN2 := Finset.card_le_card hsub
    have heq := card_compN2_eq_of_two_mul_degH_ge_sigma G hH_eq
      (fun w hw => hdegH_all w hw) hv
    have hd_le := hdegH_le v hv
    dsimp only [H, σ] at *
    omega
  have hu_cap := hcap_compN2 u huH
  have hB_sum : (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P).card ≤ B_even.card * σ := by
    have h1 : ∀ b₀ ∈ B_even, (posEvenDist G b₀ ∩ P).card ≤ σ := fun b₀ hb₀ => by
      have hc := hcap b₀
      omega
    have h2 := (Finset.card_biUnion_le (s := B_even) (t := fun b₀ => posEvenDist G b₀ ∩ P)).trans
      (Finset.sum_le_sum h1)
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact h2
  -- For A_odd: partition A_odd into M_u.biUnion P_odd and the rest
  have hPodd_disj : Set.PairwiseDisjoint (M_u : Set α) P_odd := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := mem_privAttach.mp (Finset.mem_inter.mp hx1).1
    have h2 := mem_privAttach.mp (Finset.mem_inter.mp hx2).1
    obtain ⟨_, z, hzH, hzx⟩ := mem_attachSet.mp h1.1
    exact hne ((h1.2.2 z hzH hzx).symm.trans (h2.2.2 z hzH hzx))
  have hPodd_sub_Aodd : M_u.biUnion P_odd ⊆ A_odd :=
    Finset.biUnion_subset.mpr fun v _ => Finset.inter_subset_right
  have hPodd_cap : ∀ v ∈ M_u, ∀ x ∈ P_odd v,
      (posEvenDist G x ∩ P).card + (G.neighborFinset v ∩ H).card ≤ σ := by
    intro v hv x hx
    obtain ⟨hx_priv, _⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxA, hvx, huniq⟩ := mem_privAttach.mp hx_priv
    have hvH := (Finset.mem_sdiff.mp hv).1
    have hsub : G.neighborFinset v ∩ H ⊆ posEvenDist G x ∩ H := by
      intro y hy
      obtain ⟨hy_nbr, hyH⟩ := Finset.mem_inter.mp hy
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy_nbr
      have hyx_ne : y ≠ x := fun heq => complComp_disjoint_support hyH (heq ▸ (mem_attachSet.mp hxA).1)
      have hnxy : ¬ G.Adj x y := fun hxy => hvy.ne (huniq y hyH hxy.symm).symm
      have hd2 := dist_eq_two_of_adj_adj_not_adj''' hG hyx_ne.symm hnxy hvx.symm hvy
      exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hyx_ne, hd2 ▸ ⟨1, rfl⟩⟩, hyH⟩
    have hc1 := hcap x
    have hc2 := Finset.card_le_card hsub
    omega
  have hAodd_sum : (A_odd.biUnion fun x => posEvenDist G x ∩ P).card ≤
      (A_odd.card - ∑ v ∈ M_u, (P_odd v).card) * σ +
        ∑ v ∈ M_u, (P_odd v).card * (σ - (G.neighborFinset v ∩ H).card) := by
    have hbi_eq : (M_u.biUnion P_odd).card = ∑ v ∈ M_u, (P_odd v).card :=
      Finset.card_biUnion hPodd_disj
    have hsplit : ∑ x ∈ A_odd, (posEvenDist G x ∩ P).card =
        (∑ x ∈ A_odd \ M_u.biUnion P_odd, (posEvenDist G x ∩ P).card) +
          ∑ x ∈ M_u.biUnion P_odd, (posEvenDist G x ∩ P).card :=
      (Finset.sum_sdiff hPodd_sub_Aodd).symm
    have hrem_le : ∑ x ∈ A_odd \ M_u.biUnion P_odd, (posEvenDist G x ∩ P).card ≤
        (A_odd.card - ∑ v ∈ M_u, (P_odd v).card) * σ := by
      have hterm : ∀ x ∈ A_odd \ M_u.biUnion P_odd, (posEvenDist G x ∩ P).card ≤ σ := fun x _ => by
        have hc := hcap x; omega
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hPodd_sub_Aodd, hbi_eq] at h1
      exact h1
    have hin_le : ∑ x ∈ M_u.biUnion P_odd, (posEvenDist G x ∩ P).card ≤
        ∑ v ∈ M_u, (P_odd v).card * (σ - (G.neighborFinset v ∩ H).card) := by
      rw [Finset.sum_biUnion hPodd_disj]
      refine Finset.sum_le_sum fun v hv => ?_
      have hterm : ∀ x ∈ P_odd v, (posEvenDist G x ∩ P).card ≤
          σ - (G.neighborFinset v ∩ H).card := fun x hx => by
        have hc := hPodd_cap v hv x hx
        omega
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hbi := Finset.card_biUnion_le (s := A_odd) (t := fun x => posEvenDist G x ∩ P)
    omega
  -- Compare each v ∈ M_u term: (P_odd v).card * (σ - deg_H v) + (σ - 1) * ((P_odd v).card - 1) ?
  -- Actually: (P_odd v).card * (σ - deg_H v) ≤ (P_odd v).card * σ - ((P_odd v).card - 1) * (σ - 1) !
  have hMu_term : ∀ v ∈ M_u,
      (P_odd v).card * (σ - (G.neighborFinset v ∩ H).card) +
        ((P_odd v).card - 1) * (σ - 1) ≤ (P_odd v).card * σ := by
    intro v hv
    have hvH := (Finset.mem_sdiff.mp hv).1
    have hv_nNu := (Finset.mem_sdiff.mp hv).2
    have hnuv : ¬ G.Adj u v := fun huv =>
      hv_nNu (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvH⟩)
    have hcov_v : (privAttach G p H v).card * (σ - 1 - (G.neighborFinset v ∩ H).card) ≤ σ - 1 := by
      by_contra hgt
      exact hnuv (hu_cov v hvH (by dsimp only [H, σ] at *; omega))
    have hle_p : (P_odd v).card ≤ (privAttach G p H v).card := Finset.card_le_card Finset.inter_subset_left
    have hd_le := hdegH_le v hvH
    let q := (P_odd v).card
    let d := (G.neighborFinset v ∩ H).card
    change q * (σ - d) + (q - 1) * (σ - 1) ≤ q * σ
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · simp [hq0]
    · have h1 : q * (σ - 1 - d) ≤ (privAttach G p H v).card * (σ - 1 - d) :=
        Nat.mul_le_mul_right _ hle_p
      have h2 : q * (σ - 1 - d) ≤ σ - 1 := h1.trans hcov_v
      have hmul1 : q * (σ - d) + q * d = q * σ := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : d ≤ σ)]
      have hmul2 : q * (σ - 1 - d) + q * d = q * (σ - 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : d ≤ σ - 1)]
      have hmul3 : (q - 1) * (σ - 1) + 1 * (σ - 1) = q * (σ - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq1]
      omega
  have hMu_sum_ineq :
      (A_odd.biUnion fun x => posEvenDist G x ∩ P).card +
        ∑ v ∈ M_u, ((P_odd v).card - 1) * (σ - 1) ≤ A_odd.card * σ := by
    have hsub_le : ∑ v ∈ M_u, (P_odd v).card ≤ A_odd.card := by
      rw [← Finset.card_biUnion hPodd_disj]
      exact Finset.card_le_card hPodd_sub_Aodd
    have hsum_step := Finset.sum_le_sum hMu_term
    rw [Finset.sum_add_distrib] at hsum_step
    have hmul_sub : (A_odd.card - ∑ v ∈ M_u, (P_odd v).card) * σ +
        ∑ v ∈ M_u, (P_odd v).card * σ = A_odd.card * σ := by
      rw [← Finset.sum_mul, ← Nat.add_mul, Nat.sub_add_cancel hsub_le]
    omega
  -- Combine Bad.card bound across N_u and M_u
  have hBad_split : Bad.card ≤
      (∑ v ∈ N_u, ((privAttach G p H v).card - 1)) +
      (∑ v ∈ M_u, (P_even v).card) +
      (∑ v ∈ M_u, ((P_odd v).card - 1)) := by
    have hH_part : ∑ v ∈ H, ((privAttach G p H v).card - 1) =
        (∑ v ∈ N_u, ((privAttach G p H v).card - 1)) +
          ∑ v ∈ M_u, ((privAttach G p H v).card - 1) := by
      rw [← Finset.sum_sdiff hNu_sub_H, add_comm]
    have hMu_le : ∑ v ∈ M_u, ((privAttach G p H v).card - 1) ≤
        (∑ v ∈ M_u, (P_even v).card) + ∑ v ∈ M_u, ((P_odd v).card - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hc := hP_oe_card v
      omega
    change Bad.card ≤ ∑ v ∈ H, ((privAttach G p H v).card - 1) at hBad_bd
    omega
  -- Combine even-A inequality with σ multiplier
  have hB_sigma : B_even.card * σ +
      ((∑ v ∈ N_u, ((privAttach G p H v).card - 1)) + ∑ v ∈ M_u, (P_even v).card) * σ ≤
      A_even.card * σ := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right σ (by omega)
  -- Wait: link m = A_odd.card + A_even.card
  have hm_split : A_odd.card + A_even.card = m := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := A) (p := fun x => Even (G.dist u x))
  -- Combine cover upper bound on P.card = L + 1
  have hP_upper : L + 1 ≤ A_odd.card + (posEvenDist G u ∩ P).card +
      (A_odd.biUnion fun x => posEvenDist G x ∩ P).card +
      (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P).card := by
    have hc1 := Finset.card_le_card hP_sub
    have hc2 := Finset.card_union_le
      (A_odd ∪ (posEvenDist G u ∩ P) ∪ (A_odd.biUnion fun x => posEvenDist G x ∩ P))
      (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P)
    have hc3 := Finset.card_union_le
      (A_odd ∪ (posEvenDist G u ∩ P))
      (A_odd.biUnion fun x => posEvenDist G x ∩ P)
    have hc4 := Finset.card_union_le A_odd (posEvenDist G u ∩ P)
    omega
  -- Multiply Bad.card bound by (σ - 1)
  have hBad_mul : Bad.card * (σ - 1) ≤
      ((∑ v ∈ N_u, ((privAttach G p H v).card - 1)) + ∑ v ∈ M_u, (P_even v).card) * (σ - 1) +
        ∑ v ∈ M_u, ((P_odd v).card - 1) * (σ - 1) := by
    have h1 := Nat.mul_le_mul_right (σ - 1) hBad_split
    rw [Nat.add_mul, Finset.sum_mul] at h1
    exact h1
  let K := (∑ v ∈ N_u, ((privAttach G p H v).card - 1)) + ∑ v ∈ M_u, (P_even v).card
  have hK_mul : K * (σ - 1) + K = K * σ := by
    calc K * (σ - 1) + K = K * (σ - 1) + K * 1 := by simp
      _ = K * ((σ - 1) + 1) := by rw [← Nat.mul_add]
      _ = K * σ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ σ)]
  have hm_prod : (m + 1) * σ + m =
      (A_odd.card * σ + A_even.card * σ + σ) + (A_odd.card + A_even.card) := by
    rw [← hm_split]
    ring
  have h_chain : (A_odd.card * σ + A_even.card * σ + σ) + (A_odd.card + A_even.card) ≤
      A_odd.card + (posEvenDist G u ∩ P).card + A_odd.card * σ +
        B_even.card * σ + K * (σ - 1) := by
    have hB_sum' : (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P).card ≤ B_even.card * σ := hB_sum
    have hBad_mul' : Bad.card * (σ - 1) ≤
        K * (σ - 1) + ∑ v ∈ M_u, ((P_odd v).card - 1) * (σ - 1) := hBad_mul
    change (m + 1) * σ + m ≤ L + 1 + Bad.card * (σ - 1) at hLB
    omega
  have hB_sigma' : B_even.card * σ + K * σ ≤ A_even.card * σ := hB_sigma
  have h_final_zero : (σ - 1 - (G.neighborFinset u ∩ H).card) + A_even.card = 0 := by
    omega
  rcases hu_pos with ⟨v, hvH, hv_heavy⟩ | hu_nonuniv
  · have huv : G.Adj u v := hu_cov v hvH hv_heavy
    have hvNu : v ∈ N_u := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvH⟩
    have hv_priv_pos : 1 ≤ (privAttach G p H v).card := by
      by_contra h0
      have hcard0 : (privAttach G p H v).card = 0 := by omega
      dsimp only [H, σ] at hv_heavy hcard0 ⊢
      rw [hcard0, Nat.zero_mul] at hv_heavy
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hv_priv_pos
    have hx_entry := (hpriv_Nu_even v hvNu x hx).1
    have hx_even : x ∈ A_even := hA_even_entry_sub hx_entry
    have hAe_pos : 1 ≤ A_even.card := Finset.card_pos.mpr ⟨x, hx_even⟩
    omega
  · dsimp only [H, σ] at hu_nonuniv h_final_zero ⊢
    omega

theorem not_nonclique_complComp_of_card_eq_sigma_of_common_nbr [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hH_deg : ∀ v ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree v)
    (hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    (huH : u ∈ complComp G p w₀)
    (hu_cov : ∀ v ∈ complComp G p w₀,
      secondSmallestDegree G ≤
        (privAttach G p (complComp G p w₀) v).card *
          (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card) →
      G.Adj u v)
    (hu_pos : (∃ v ∈ complComp G p w₀,
        secondSmallestDegree G ≤
          (privAttach G p (complComp G p w₀) v).card *
            (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card)) ∨
      (G.neighborFinset u ∩ complComp G p w₀).card + 1 < secondSmallestDegree G) :
    False :=
  not_nonclique_complComp_of_card_eq_sigma_of_common_nbr_degH G hG hσ hσ5 hmax hp hlen hw₀
    hH_eq (fun v hv => two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
      (by omega) hv (hH_deg v hv)) hham hA2 huH hu_cov hu_pos

/-- **All-`σ ≥ 5` Elimination of `|H| = σ(G)` When At Most `2` Heavy Vertices Exist**:
Eliminates any complement component `H` of size `|H| = σ(G)` (all vertices of degree `≥ σ(G)`)
satisfying Hamiltonian-connectedness whenever at most `2` vertices of `H` exceed the
private-attachment threshold `σ ≤ p_priv(v) * (σ - 1 - deg_H(v))`. -/
theorem not_complComp_of_card_eq_sigma_of_small_S [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hH_deg : ∀ v ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree v)
    (hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀)
    (hS_le2 : ((complComp G p w₀).filter fun v =>
      secondSmallestDegree G ≤
        (privAttach G p (complComp G p w₀) v).card *
          (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ complComp G p w₀).card)).card ≤ 2) :
    False := by
  classical
  let H := complComp G p w₀
  by_cases hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y
  · exact not_clique_complComp_of_card_eq_sigma G hG h2c hσ (by omega) hmax hp hlen hw₀ hcl hH_eq
  · push Not at hcl
    obtain ⟨u₀, hu₀H, w₀', hw₀'H, hu₀w₀', hnu₀w₀'⟩ := hcl
    have hA2 : 2 ≤ (attachSet G p H).card :=
      attach_card_ge_two_of_two_connected hG h2c hmax hp hlen hw₀
    have hdegH_all : ∀ v ∈ H, secondSmallestDegree G ≤ 2 * (G.neighborFinset v ∩ H).card :=
      fun v hv => two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
        (by omega) hv (hH_deg v hv)
    have hdegH_le : ∀ v ∈ H, (G.neighborFinset v ∩ H).card ≤ secondSmallestDegree G - 1 :=
      fun v hv => by
        have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
            (Finset.mem_inter.mp hz).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv] at hc
        dsimp only [H] at hH_eq hc ⊢
        omega
    let S := H.filter fun v =>
      secondSmallestDegree G ≤
        (privAttach G p H v).card * (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ H).card)
    have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
      dsimp only [S, H] at hS_le2 ⊢
      omega
    rcases hS_cases with hS0 | hS1 | hS2
    · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
      have hnu₀_sub : G.neighborFinset u₀ ∩ H ⊆ (H.erase u₀).erase w₀' := fun z hz => by
        obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
        have huz : G.Adj u₀ z := (G.mem_neighborFinset u₀ z).mp hz_nbr
        exact Finset.mem_erase.mpr ⟨fun heq => hnu₀w₀' (heq ▸ huz),
          Finset.mem_erase.mpr ⟨huz.ne.symm, hzH⟩⟩
      have hT1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hu₀w₀'.symm, hw₀'H⟩)
      have hT2 := Finset.card_erase_add_one hu₀H
      have hdu₀_lt : (G.neighborFinset u₀ ∩ H).card + 1 < secondSmallestDegree G := by
        have hc := Finset.card_le_card hnu₀_sub
        dsimp only [H] at *
        omega
      refine not_nonclique_complComp_of_card_eq_sigma_of_common_nbr G hG hσ hσ5 hmax hp hlen hw₀
        hH_eq hH_deg hham hA2 hu₀H (fun v hv hv_heavy => by
          have hm : v ∈ S := Finset.mem_filter.mpr ⟨hv, hv_heavy⟩
          rw [hS_emp] at hm
          simp at hm) (Or.inr hdu₀_lt)
    · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hS1
      have hv₁S : v₁ ∈ S := hv₁_eq ▸ Finset.mem_singleton_self v₁
      have hv₁H : v₁ ∈ H := (Finset.mem_filter.mp hv₁S).1
      have hv₁_heavy := (Finset.mem_filter.mp hv₁S).2
      have hdv₁_pos : 0 < (G.neighborFinset v₁ ∩ H).card := by
        have h1 := hdegH_all v₁ hv₁H
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hdv₁_pos
      have hu_nbr : G.Adj v₁ u := (G.mem_neighborFinset v₁ u).mp (Finset.mem_inter.mp hu).1
      have huH : u ∈ H := (Finset.mem_inter.mp hu).2
      refine not_nonclique_complComp_of_card_eq_sigma_of_common_nbr G hG hσ hσ5 hmax hp hlen hw₀
        hH_eq hH_deg hham hA2 huH (fun v hv hv_heavy => by
          have hm : v ∈ S := Finset.mem_filter.mpr ⟨hv, hv_heavy⟩
          rw [hv₁_eq, Finset.mem_singleton] at hm
          exact hm ▸ hu_nbr.symm) (Or.inl ⟨v₁, hv₁H, hv₁_heavy⟩)
    · obtain ⟨v₁, v₂, hv₁₂, hS_eq⟩ := Finset.card_eq_two.mp hS2
      have hv₁S : v₁ ∈ S := hS_eq ▸ Finset.mem_insert_self v₁ _
      have hv₂S : v₂ ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
      have hv₁H : v₁ ∈ H := (Finset.mem_filter.mp hv₁S).1
      have hv₂H : v₂ ∈ H := (Finset.mem_filter.mp hv₂S).1
      have hv₁_heavy := (Finset.mem_filter.mp hv₁S).2
      have hinter_pos : 0 < ((G.neighborFinset v₁ ∩ H) ∩ (G.neighborFinset v₂ ∩ H)).card := by
        by_cases hv₁v₂ : G.Adj v₁ v₂
        · have hbud := card_Ppriv_add_nonNbrs_le_sigma_sub_one G hG hσ hσ5 hmax hp hlen
            hH_eq hH_deg hv₁H hv₂H hv₁v₂
          have hdv₁ := hdegH_all v₁ hv₁H
          have hdv₁_le := hdegH_le v₁ hv₁H
          have hdv₂_le := hdegH_le v₂ hv₂H
          have hp1_ge2 : 2 ≤ (privAttach G p H v₁).card := by
            by_contra hlt2
            have hp_le1 : (privAttach G p H v₁).card ≤ 1 := by omega
            have hmul : (privAttach G p H v₁).card *
                  (secondSmallestDegree G - 1 - (G.neighborFinset v₁ ∩ H).card) ≤
                1 * (secondSmallestDegree G - 1 - (G.neighborFinset v₁ ∩ H).card) :=
              Nat.mul_le_mul_right _ hp_le1
            dsimp only [H] at hmul hv₁_heavy ⊢
            omega
          have hsub_u := Finset.union_subset
            (Finset.inter_subset_right : G.neighborFinset v₁ ∩ H ⊆ H)
            (Finset.inter_subset_right : G.neighborFinset v₂ ∩ H ⊆ H)
          have hc_u := (Finset.card_le_card hsub_u).trans (le_of_eq hH_eq)
          have hci := Finset.card_union_add_card_inter
            (G.neighborFinset v₁ ∩ H) (G.neighborFinset v₂ ∩ H)
          dsimp only [H] at hbud hdv₁_le hdv₂_le hp1_ge2 hc_u hci ⊢
          omega
        · have hN₁_sub : G.neighborFinset v₁ ∩ H ⊆ (H.erase v₁).erase v₂ := fun z hz => by
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
            have hz_adj : G.Adj v₁ z := (G.mem_neighborFinset v₁ z).mp hz_nbr
            exact Finset.mem_erase.mpr ⟨fun heq => hv₁v₂ (heq ▸ hz_adj),
              Finset.mem_erase.mpr ⟨hz_adj.ne.symm, hzH⟩⟩
          have hN₂_sub : G.neighborFinset v₂ ∩ H ⊆ (H.erase v₁).erase v₂ := fun z hz => by
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
            have hz_adj : G.Adj v₂ z := (G.mem_neighborFinset v₂ z).mp hz_nbr
            exact Finset.mem_erase.mpr ⟨hz_adj.ne.symm,
              Finset.mem_erase.mpr ⟨fun heq => hv₁v₂ (heq ▸ hz_adj.symm), hzH⟩⟩
          have hT1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hv₁₂.symm, hv₂H⟩)
          have hT2 := Finset.card_erase_add_one hv₁H
          have h1 := Finset.card_le_card (Finset.union_subset hN₁_sub hN₂_sub)
          have h2 := Finset.card_union_add_card_inter
            (G.neighborFinset v₁ ∩ H) (G.neighborFinset v₂ ∩ H)
          have hdv₁ := hdegH_all v₁ hv₁H
          have hdv₂ := hdegH_all v₂ hv₂H
          dsimp only [H] at *
          omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      have huv₁ : G.Adj u v₁ := ((G.mem_neighborFinset v₁ u).mp (Finset.mem_inter.mp hu1).1).symm
      have huv₂ : G.Adj u v₂ := ((G.mem_neighborFinset v₂ u).mp (Finset.mem_inter.mp hu2).1).symm
      have huH : u ∈ H := (Finset.mem_inter.mp hu1).2
      refine not_nonclique_complComp_of_card_eq_sigma_of_common_nbr G hG hσ hσ5 hmax hp hlen hw₀
        hH_eq hH_deg hham hA2 huH (fun v hv hv_heavy => by
          have hm : v ∈ S := Finset.mem_filter.mpr ⟨hv, hv_heavy⟩
          rw [hS_eq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact huv₁
          · exact huv₂) (Or.inl ⟨v₁, hv₁H, hv₁_heavy⟩)

/-- **Elimination of Hamiltonian-Connected `|H| = σ(G)` Components for `5 ≤ σ(G) ≤ 7`**:
For `5 ≤ σ(G) ≤ 7`, the private-attachment budget forces any neighbor of a heavy vertex to be
universal in `H`, unconditionally ruling out any Hamiltonian-connected `|H| = σ(G)` component
with all vertices of degree `≥ σ(G)`. -/
theorem not_complComp_of_card_eq_sigma_of_sigma_le_seven [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G) (hσ7 : secondSmallestDegree G ≤ 7)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G)
    (hH_deg : ∀ v ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree v)
    (hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀) :
    False := by
  classical
  let H := complComp G p w₀
  let S := H.filter fun v =>
    secondSmallestDegree G ≤
      (privAttach G p H v).card * (secondSmallestDegree G - 1 - (G.neighborFinset v ∩ H).card)
  by_cases hS_emp : S = ∅
  · exact not_complComp_of_card_eq_sigma_of_small_S G hG h2c hσ hσ5 hmax hp hlen hw₀
      hH_eq hH_deg hham (by simp only [S, H] at hS_emp ⊢; rw [hS_emp]; simp)
  · obtain ⟨v₁, hv₁S⟩ := Finset.nonempty_iff_ne_empty.mpr hS_emp
    have hv₁H : v₁ ∈ H := (Finset.mem_filter.mp hv₁S).1
    have hv₁_heavy := (Finset.mem_filter.mp hv₁S).2
    have hA2 : 2 ≤ (attachSet G p H).card :=
      attach_card_ge_two_of_two_connected hG h2c hmax hp hlen hw₀
    have hdegH_v1 := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
      (by omega) hv₁H (hH_deg v₁ hv₁H)
    have hdv₁_pos : 0 < (G.neighborFinset v₁ ∩ H).card := by
      change secondSmallestDegree G ≤ 2 * (G.neighborFinset v₁ ∩ H).card at hdegH_v1
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdv₁_pos
    have hv₁u : G.Adj v₁ u := (G.mem_neighborFinset v₁ u).mp (Finset.mem_inter.mp hu).1
    have huH : u ∈ H := (Finset.mem_inter.mp hu).2
    have hbud := card_Ppriv_add_nonNbrs_le_sigma_sub_one G hG hσ hσ5 hmax hp hlen
      hH_eq hH_deg hv₁H huH hv₁u
    -- Show σ - 1 ≤ (privAttach G p H v₁).card + (σ - 1 - deg_H v₁) for 5 ≤ σ ≤ 7
    have hsum_v1 : secondSmallestDegree G - 1 ≤ (privAttach G p H v₁).card +
        (secondSmallestDegree G - 1 - (G.neighborFinset v₁ ∩ H).card) := by
      let pv := (privAttach G p H v₁).card
      let sv := secondSmallestDegree G - 1 - (G.neighborFinset v₁ ∩ H).card
      have hdv₁_le : (G.neighborFinset v₁ ∩ H).card ≤ secondSmallestDegree G - 1 := by
        have hsub : G.neighborFinset v₁ ∩ H ⊆ H.erase v₁ := fun z hz =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v₁ z).mp (Finset.mem_inter.mp hz).1).ne.symm,
            (Finset.mem_inter.mp hz).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv₁H] at hc
        dsimp only [H] at hH_eq hc ⊢
        omega
      have hsv_2 : 2 * sv ≤ secondSmallestDegree G - 2 := by
        dsimp only [sv, H] at hdegH_v1 hdv₁_le ⊢
        omega
      change secondSmallestDegree G - 1 ≤ pv + sv
      have hpv_mul : secondSmallestDegree G ≤ pv * sv := hv₁_heavy
      have hsv_cases : sv = 0 ∨ sv = 1 ∨ sv = 2 := by
        omega
      rcases hsv_cases with h0 | h1 | h2
      · rw [h0, Nat.mul_zero] at hpv_mul
        omega
      · rw [h1, Nat.mul_one] at hpv_mul
        omega
      · rw [h2] at hpv_mul hsv_2
        have hσ6 : secondSmallestDegree G = 6 ∨ secondSmallestDegree G = 7 := by
          omega
        rcases hσ6 with h6 | h7
        · have : 3 ≤ pv := by nlinarith
          omega
        · have : 4 ≤ pv := by nlinarith
          omega
    have hsu_zero : secondSmallestDegree G - 1 - (G.neighborFinset u ∩ H).card = 0 := by
      dsimp only [H] at hbud hsum_v1 ⊢
      omega
    have hNu_sub : G.neighborFinset u ∩ H ⊆ H.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have hHer_card : (H.erase u).card = secondSmallestDegree G - 1 := by
      rw [Finset.card_erase_of_mem huH, hH_eq]
    have hNu_eq : G.neighborFinset u ∩ H = H.erase u :=
      Finset.eq_of_subset_of_card_le hNu_sub (by rw [hHer_card]; omega)
    refine not_nonclique_complComp_of_card_eq_sigma_of_common_nbr G hG hσ hσ5 hmax hp hlen hw₀
      hH_eq hH_deg hham hA2 huH (fun v hv hv_heavy => by
        have hvu : v ≠ u := fun heq => by
          rw [heq] at hv_heavy
          have hm : (G.neighborFinset u ∩ H).card ≤ secondSmallestDegree G - 1 := by
            rw [hNu_eq, hHer_card]
          have h0 : secondSmallestDegree G - 1 - (G.neighborFinset u ∩ H).card = 0 := hsu_zero
          dsimp only [H] at hv_heavy h0 ⊢
          rw [h0, Nat.mul_zero] at hv_heavy
          omega
        have hv_er : v ∈ G.neighborFinset u ∩ H := by
          rw [hNu_eq]
          exact Finset.mem_erase.mpr ⟨hvu, hv⟩
        exact (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv_er).1)
      (Or.inl ⟨v₁, hv₁H, hv₁_heavy⟩)

/-- **Unconditional All-`σ = 5` Elimination of `|H| = 5` Components (High-Degree `H`)**:
When `σ(G) = 5` in a nontrivial `2`-connected WOWII 189 graph, no longest path can admit a
complement component `H` of size `5` whose vertices all have degree `≥ 5`. -/
theorem not_complComp_of_card_eq_sigma_of_sigma_eq_five [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : secondSmallestDegree G = 5)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = 5)
    (hH_deg : ∀ v ∈ complComp G p w₀, 5 ≤ G.degree v) :
    False := by
  have hore := ore_of_complComp_card_eq_sigma_of_odd G hG hσ (by omega)
    (by rw [hσ5]; decide) hmax hp hlen (p := p) (w₀ := w₀) (by omega)
    (fun v hv => by rw [hσ5]; exact hH_deg v hv)
  have hham : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = (complComp G p w₀).card ∧
        ∀ z ∈ q.support, z ∈ complComp G p w₀ := fun x hx y hy hxy =>
    exists_hamiltonian_path_between_of_ore G (by omega) hore hx hy hxy
  exact not_complComp_of_card_eq_sigma_of_sigma_le_seven G hG h2c hσ (by omega) (by omega)
    hmax hp hlen hw₀ (by omega) (fun v hv => by rw [hσ5]; exact hH_deg v hv) hham

end ComplCompDegBound

end Wowii189
