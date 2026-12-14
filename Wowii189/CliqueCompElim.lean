module

public import Wowii189.ParityCoverElim

/-!
# Clique Component Elimination at $|H| = \sigma(G)$ and Ore Hamiltonian-Connectedness

Proves universal all-$\sigma$ structural elimination theorems building on `Wowii189.ParityCoverElim`:

1. **Exact Elimination of Clique Components of Size $|H| = \sigma(G)$ (Section 1)**:
   - `not_clique_complComp_of_card_eq_sigma`: in any nontrivial $2$-connected WOWII 189 graph
     with $\sigma(G) \ge 3$, no longest path can admit a clique complement component $H$ with
     $|H| = \sigma(G)$.
2. **All-$\sigma \ge 3$ Clique Complement Elimination (Section 2)**:
   - `not_clique_complComp_of_card_ge_sigma`: combines `not_clique_complComp_of_card_eq_sigma`
     with `not_clique_complComp_of_card_ge_sigma_add_one` to rule out any clique complement
     component $H$ of size $|H| \ge \sigma(G)$.
3. **Ore Hamiltonian-Connectedness & Elimination of Ore Components (Section 3)**:
   - `exists_hamiltonian_path_between_of_ore`: if $H$ has $|H| \ge 3$ and every non-adjacent pair
     $u \ne v \in H$ satisfies $\deg_H(u) + \deg_H(v) \ge |H| + 1$, then every pair $x \ne y \in H$
     is joined by a Hamiltonian path of $G[H]$.
   - `not_complComp_of_ore_and_card_ge_sigma_add_one`: eliminates any Ore-Hamiltonian-connected
     complement component $H$ with $|H| \ge \sigma(G) + 1$, $|N_P(H)| \ge 2$, and distinct
     attachments avoiding a unique shared neighbor in $H$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section CliqueCompElim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Exact Elimination of Clique Components of Size `|H| = σ(G)` -/

omit [Fintype α] [DecidableEq α] in
private lemma orderEmb_sum_sub_eq' (m : ℕ) (hm : 1 ≤ m) (e : Fin m ↪o ℕ) :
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

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj'' {G : SimpleGraph α} (h : G.Connected)
    {a b c : α} (hac : a ≠ c) (hnadj : ¬ G.Adj a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.dist a c = 2 := by
  have hle : G.dist a c ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hab (Walk.cons hbc .nil))
  have hpos : 0 < G.dist a c := h.pos_dist_of_ne hac
  have hne1 : G.dist a c ≠ 1 := fun h1 => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

omit [DecidableEq α] in
private lemma complComp_subset_of_mem' (G : SimpleGraph α) {a b : α} {p : G.Walk a b}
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
private lemma complComp_eq_of_mem' (G : SimpleGraph α) {a b : α} {p : G.Walk a b}
    {w₀ w₁ : α} (hw₁ : w₁ ∈ complComp G p w₀) :
    complComp G p w₁ = complComp G p w₀ := by
  classical
  refine Finset.Subset.antisymm (complComp_subset_of_mem' G hw₁) ?_
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp hw₁).2
  have hw₀ : w₀ ∈ complComp G p w₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.reverse, fun v hv => by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact hq₁ v hv⟩
  exact complComp_subset_of_mem' G hw₀

omit [Fintype α] [DecidableEq α] in
private lemma induce_walk_to_graph'' {G : SimpleGraph α} {c : α} :
    ∀ {u v : {x : α // x ≠ c}}, (G.induce {x : α | x ≠ c}).Walk u v →
      ∃ q : G.Walk u.1 v.1, c ∉ q.support
  | u, _, .nil => ⟨.nil, fun h => by
      simp only [Walk.support_nil, List.mem_singleton] at h
      exact u.2 h.symm⟩
  | u, _, .cons hadj q₀ => by
      obtain ⟨q₀', hnc⟩ := induce_walk_to_graph'' q₀
      exact ⟨.cons hadj q₀', fun hc => by
        rcases List.mem_cons.mp hc with heq | hc'
        · exact u.2 heq.symm
        · exact hnc hc'⟩

private lemma exists_walk_first_mem_support'' {G : SimpleGraph α} [DecidableRel G.Adj]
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
          exists_walk_first_mem_support'' q' hm hz
        have hm_comp : m ∈ complComp G p u := complComp_adj_mem (mem_complComp_self G hu) hm hum
        have hprev_comp' : q'.getVert (k' - 1) ∈ complComp G p u :=
          complComp_subset_of_mem' G hm_comp hprev_comp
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

private lemma clique_attach_card_ge_two {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    (hH2 : 2 ≤ (complComp G p w₀).card) :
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
      exists_walk_first_mem_support'' q hw₀ p.start_mem_support
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q.getVert k', hxk_A⟩
    omega
  · have hA_eq1 : A.card = 1 := by omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hA_eq1
    have hcA : c ∈ A := hc_eq ▸ Finset.mem_singleton_self c
    obtain ⟨hc_supp, v, hvH, hvc⟩ := mem_attachSet.mp hcA
    obtain ⟨i_c, hic_eq, hic_le⟩ := Walk.mem_support_iff_exists_getVert.mp hc_supp
    obtain ⟨v', _, qv, hqv_path, hqv_len, hqv_supp⟩ := exists_path_in_clique_from G hcl hvH
    have hdisj_v : ∀ z ∈ qv.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hqv_supp z hz)
    have hbd := index_bounds_of_disjoint_path hmax hp hlen hqv_path hdisj_v hic_le (hic_eq ▸ hvc)
    have hic_pos : 0 < i_c := by omega
    have hca : a ≠ c := fun heq => by
      have := getVert_inj_of_isPath hp (Nat.zero_le _) hic_le
        ((Walk.getVert_zero p).trans (heq.trans hic_eq.symm))
      omega
    have hw₀_ne : w₀ ≠ c := fun heq => hw₀ (heq ▸ hc_supp)
    obtain ⟨qw⟩ := (h2c c).preconnected ⟨w₀, hw₀_ne⟩ ⟨a, hca⟩
    obtain ⟨q, hnc⟩ := induce_walk_to_graph'' qw
    obtain ⟨k', _, _, _, _, _, _, hxk_A⟩ :=
      exists_walk_first_mem_support'' q hw₀ p.start_mem_support
    change q.getVert k' ∈ A at hxk_A
    rw [hc_eq] at hxk_A
    have hxk_c : q.getVert k' = c := Finset.mem_singleton.mp hxk_A
    have hmem := Walk.getVert_mem_support q k'
    rw [hxk_c] at hmem
    exact hnc hmem

private lemma clique_sigma_lower_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    {σ : ℕ} (hH_eq : (complComp G p w₀).card = σ)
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
  have hstart : σ ≤ e ⟨0, by omega⟩ := by
    obtain ⟨_, u, huH, hua⟩ := mem_attachSet.mp (hI_mem (e ⟨0, by omega⟩) (he_mem ⟨0, by omega⟩))
    obtain ⟨_, _, q, hq_p, hq_len, hq_s⟩ := exists_path_in_clique_from G hcl huH
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) (by rw [hlen]; exact he_bounds _) hua
    rw [hH_eq] at hq_len; omega
  have hend : e ⟨m - 1, by omega⟩ + σ ≤ L := by
    obtain ⟨_, u, huH, hua⟩ :=
      mem_attachSet.mp (hI_mem (e ⟨m - 1, by omega⟩) (he_mem ⟨m - 1, by omega⟩))
    obtain ⟨_, _, q, hq_p, hq_len, hq_s⟩ := exists_path_in_clique_from G hcl huH
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) (by rw [hlen]; exact he_bounds _) hua
    rw [hH_eq] at hq_len; omega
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
      have hne_succ : e ⟨r.1 + 1, by omega⟩ ≠ e ⟨r.1, by omega⟩ + 1 := fun heq => by
        have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
        have hlt_p : e ⟨r.1, by omega⟩ < p.length := by
          have := he_bounds ⟨r.1 + 1, by omega⟩; omega
        exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem hlt_p hu1
          (by rw [← heq]; exact huv ▸ hv2)
      omega
    · simp only [hr, ↓reduceIte]
      dsimp only [Bad] at hr
      rw [Finset.mem_filter] at hr
      push Not at hr
      obtain ⟨u, huH, v, hvH, hu1, hv2, huv⟩ := hr (Finset.mem_univ r)
      obtain ⟨q, hq_p, hq_len, hq_s⟩ := exists_path_in_clique_between G hcl huH hvH huv
      have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_p
        (fun z hz => complComp_disjoint_support (hq_s z hz)) hlt
        (by rw [hlen]; exact he_bounds ⟨r.1 + 1, by omega⟩) hu1 hv2
      rw [hH_eq] at hq_len; omega
  have hsum : ∑ r : Fin (m - 1), (σ + 1) ≤
      ∑ r : Fin (m - 1), ((e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) +
        (if r ∈ Bad then σ - 1 else 0)) :=
    Finset.sum_le_sum fun r _ => hgap_all r
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    orderEmb_sum_sub_eq' m (by omega) e (m - 1) (by omega),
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

private lemma clique_sigma_bad_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {m : ℕ} (hm2 : 2 ≤ m)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.range (L + 1))
    (hI_mem : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (e : Fin m ↪o ℕ) (he_mem : ∀ r : Fin m, e r ∈ I)
    (u : α) (huH : u ∈ complComp G p w₀)
    (B_even : Finset α) (hB_sub : B_even ⊆ (complComp G p w₀).erase u)
    (hB_cov : ∀ x ∈ attachSet G p (complComp G p w₀), ¬ G.Adj u x → ∃ b₀ ∈ B_even, G.Adj b₀ x)
    (hB_min : ∀ S ⊆ (complComp G p w₀).erase u,
      (∀ x ∈ attachSet G p (complComp G p w₀), ¬ G.Adj u x → ∃ b₀ ∈ S, G.Adj b₀ x) →
      B_even.card ≤ S.card) :
    let H := complComp G p w₀
    let A := attachSet G p H
    let A_even := A.filter fun x => ¬ G.Adj u x
    let Bad : Finset (Fin (m - 1)) := Finset.univ.filter fun r =>
      ∀ u' ∈ H, ∀ v' ∈ H,
        G.Adj u' (p.getVert (e ⟨r.1, by omega⟩)) →
        G.Adj v' (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u' = v'
    let P_priv : α → Finset α := fun v => A.filter fun x => G.Adj v x ∧ ∀ v' ∈ H, G.Adj v' x → v' = v
    (Bad.card + B_even.card ≤ ((P_priv u).card - 1) + A_even.card) ∧
      B_even.card ≤ A_even.card := by
  classical
  intro H A A_even Bad P_priv
  let Bad_v : α → Finset (Fin (m - 1)) := fun v =>
    Bad.filter fun r => p.getVert (e ⟨r.1 + 1, by omega⟩) ∈ P_priv v
  have hBad_cover : Bad ⊆ H.biUnion Bad_v := by
    intro r hr
    have hbad := (Finset.mem_filter.mp hr).2
    have hx1A : p.getVert (e ⟨r.1, by omega⟩) ∈ A := hI_mem _ (he_mem _)
    have hx2A : p.getVert (e ⟨r.1 + 1, by omega⟩) ∈ A := hI_mem _ (he_mem _)
    obtain ⟨_, u', hu'H, hu'1⟩ := mem_attachSet.mp hx1A
    obtain ⟨_, v', hv'H, hv'2⟩ := mem_attachSet.mp hx2A
    have huv : u' = v' := hbad u' hu'H v' hv'H hu'1 hv'2
    refine Finset.mem_biUnion.mpr ⟨u', hu'H, Finset.mem_filter.mpr ⟨hr, Finset.mem_filter.mpr
      ⟨hx2A, huv ▸ hv'2, fun w' hw'H hw'2 => (hbad u' hu'H w' hw'H hu'1 hw'2).symm⟩⟩⟩
  have hBad_v_card : ∀ v ∈ H, (Bad_v v).card ≤ (P_priv v).card - 1 := by
    intro v _
    by_cases hne : (Bad_v v).Nonempty
    · let S_idx : Finset ℕ := I.filter fun i => p.getVert i ∈ P_priv v
      obtain ⟨r₀, hr₀⟩ := hne
      have hr₀_Bad : r₀ ∈ Bad := (Finset.mem_filter.mp hr₀).1
      have hx2_priv : p.getVert (e ⟨r₀.1 + 1, by omega⟩) ∈ P_priv v :=
        (Finset.mem_filter.mp hr₀).2
      have hbad₀ := (Finset.mem_filter.mp hr₀_Bad).2
      have hx1A : p.getVert (e ⟨r₀.1, by omega⟩) ∈ A := hI_mem _ (he_mem _)
      obtain ⟨_, w₀', hw₀'H, hw₀'1⟩ := mem_attachSet.mp hx1A
      have hv_adj : G.Adj v (p.getVert (e ⟨r₀.1 + 1, by omega⟩)) :=
        (Finset.mem_filter.mp hx2_priv).2.1
      have hS_ne : S_idx.Nonempty :=
        ⟨e ⟨r₀.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨he_mem _, hx2_priv⟩⟩
      let i_min := S_idx.min' hS_ne
      let x_min := p.getVert i_min
      have hx_min_priv : x_min ∈ P_priv v := (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
      have hinj : (Bad_v v).card ≤ ((P_priv v).erase x_min).card := by
        refine Finset.card_le_card_of_injOn (fun r => p.getVert (e ⟨r.1 + 1, by omega⟩)) ?_ ?_
        · intro r hr
          have hr_Bad := (Finset.mem_filter.mp hr).1
          have hr_priv := (Finset.mem_filter.mp hr).2
          have hbad := (Finset.mem_filter.mp hr_Bad).2
          have hx1_mem : p.getVert (e ⟨r.1, by omega⟩) ∈ A := hI_mem _ (he_mem _)
          obtain ⟨_, w₁, hw₁H, hw₁1⟩ := mem_attachSet.mp hx1_mem
          have hv_adj_r : G.Adj v (p.getVert (e ⟨r.1 + 1, by omega⟩)) :=
            (Finset.mem_filter.mp hr_priv).2.1
          have h_v_in_H : ∀ v' ∈ H, G.Adj v' (p.getVert (e ⟨r.1, by omega⟩)) → v' = w₁ := fun v' hv'H hv'1 => by
            -- Actually from `x_2 ∈ P_priv v`, any neighbor of `x_2` in `H` is `v`; let's get `∃ z ∈ H, G.Adj z x_2`
            obtain ⟨_, z, hzH, hz2⟩ := mem_attachSet.mp (Finset.mem_filter.mp hr_priv).1
            have hzv : z = v := (Finset.mem_filter.mp hr_priv).2.2 z hzH hz2
            have hvz : G.Adj v (p.getVert (e ⟨r.1 + 1, by omega⟩)) := hv_adj_r
            have hvH' : v ∈ H := hzv ▸ hzH
            exact (hbad v' hv'H v hvH' hv'1 hvz).trans (hbad w₁ hw₁H v hvH' hw₁1 hvz).symm
          have hx1_priv : p.getVert (e ⟨r.1, by omega⟩) ∈ P_priv v := by
            obtain ⟨_, z, hzH, hz2⟩ := mem_attachSet.mp (Finset.mem_filter.mp hr_priv).1
            have hzv : z = v := (Finset.mem_filter.mp hr_priv).2.2 z hzH hz2
            have hvH' : v ∈ H := hzv ▸ hzH
            have hw₁_eq_v : w₁ = v := hbad w₁ hw₁H v hvH' hw₁1 hv_adj_r
            refine Finset.mem_filter.mpr ⟨hx1_mem, hw₁_eq_v ▸ hw₁1, fun w' hw'H hw'1 => ?_⟩
            exact hbad w' hw'H v hvH' hw'1 hv_adj_r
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
        · intro r₁ hr₁ r₂ hr₂ heq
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
  have hBad_sum : Bad.card ≤ ((P_priv u).card - 1) + ∑ v ∈ H.erase u, ((P_priv v).card - 1) := by
    have h1 := (Finset.card_le_card hBad_cover).trans (Finset.card_biUnion_le)
    have h2 : ∑ v ∈ H, (Bad_v v).card ≤ ∑ v ∈ H, ((P_priv v).card - 1) :=
      Finset.sum_le_sum hBad_v_card
    have h3 : ∑ v ∈ H, ((P_priv v).card - 1) =
        ((P_priv u).card - 1) + ∑ v ∈ H.erase u, ((P_priv v).card - 1) :=
      (Finset.add_sum_erase H (fun v => (P_priv v).card - 1) huH).symm
    omega
  have hB_priv_sub : ∀ v ∈ H.erase u, 1 ≤ (P_priv v).card → v ∈ B_even := fun v hv hv1 => by
    obtain ⟨hvu, _⟩ := Finset.mem_erase.mp hv
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hv1
    have hxA := (Finset.mem_filter.mp hx).1
    have hvx := (Finset.mem_filter.mp hx).2.1
    have huniq := (Finset.mem_filter.mp hx).2.2
    have hnux : ¬ G.Adj u x := fun hux => hvu (huniq u huH hux).symm
    obtain ⟨b₀, hb₀B, hb₀x⟩ := hB_cov x hxA hnux
    have hb₀H : b₀ ∈ H := (Finset.mem_erase.mp (hB_sub hb₀B)).2
    exact (huniq b₀ hb₀H hb₀x) ▸ hb₀B
  have hsum_erase_le : ∑ v ∈ H.erase u, ((P_priv v).card - 1) ≤
      ∑ b₀ ∈ B_even, ((P_priv b₀).card - 1) := by
    have hsub_sum : ∑ v ∈ H.erase u, ((P_priv v).card - 1) =
        ∑ v ∈ (H.erase u).filter (fun v => 1 ≤ (P_priv v).card), ((P_priv v).card - 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvn => ?_
      have h0 : (P_priv v).card = 0 := by
        simp only [Finset.mem_filter, not_and, not_le] at hvn
        have hlt := hvn hv
        omega
      omega
    rw [hsub_sum]
    refine Finset.sum_le_sum_of_subset ?_
    intro v hv
    have hm := Finset.mem_filter.mp hv
    exact hB_priv_sub v hm.1 hm.2
  let Q : α → Finset α := fun b₀ =>
    A_even.filter fun x => G.Adj b₀ x ∧ ∀ b' ∈ B_even, G.Adj b' x → b' = b₀
  have hQ_pos : ∀ b₀ ∈ B_even, 1 ≤ (Q b₀).card := fun b₀ hb₀ => by
    by_contra hlt
    have hQ0 : Q b₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS_sub : B_even.erase b₀ ⊆ H.erase u := Finset.Subset.trans (Finset.erase_subset _ _) hB_sub
    have hS_cov : ∀ x ∈ A, ¬ G.Adj u x → ∃ b₁ ∈ B_even.erase b₀, G.Adj b₁ x := by
      intro x hxA hnux
      obtain ⟨b₁, hb₁B, hb₁x⟩ := hB_cov x hxA hnux
      by_cases hb₁_eq : b₁ = b₀
      · subst hb₁_eq
        by_cases hex : ∃ b' ∈ B_even, b' ≠ b₁ ∧ G.Adj b' x
        · obtain ⟨b', hb'B, hb'ne, hb'x⟩ := hex
          exact ⟨b', Finset.mem_erase.mpr ⟨hb'ne, hb'B⟩, hb'x⟩
        · push Not at hex
          have hmemQ : x ∈ Q b₁ := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hxA, hnux⟩, hb₁x, fun b' hb'B hb'x => by
              by_contra hne; exact hex b' hb'B hne hb'x⟩
          rw [hQ0] at hmemQ
          simp at hmemQ
      · exact ⟨b₁, Finset.mem_erase.mpr ⟨hb₁_eq, hb₁B⟩, hb₁x⟩
    have hle := hB_min (B_even.erase b₀) hS_sub hS_cov
    rw [Finset.card_erase_of_mem hb₀] at hle
    have := Finset.card_pos.mpr ⟨b₀, hb₀⟩
    omega
  have hP_sub_Q : ∀ b₀ ∈ B_even, P_priv b₀ ⊆ Q b₀ := fun b₀ hb₀ x hx => by
    have hxA := (Finset.mem_filter.mp hx).1
    have hbx := (Finset.mem_filter.mp hx).2.1
    have huniq := (Finset.mem_filter.mp hx).2.2
    have hbu : b₀ ≠ u := (Finset.mem_erase.mp (hB_sub hb₀)).1
    have hnux : ¬ G.Adj u x := fun hux => hbu (huniq u huH hux).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hnux⟩, hbx, fun b' hb'B hb'x =>
      huniq b' (Finset.mem_erase.mp (hB_sub hb'B)).2 hb'x⟩
  have hQ_disj : Set.PairwiseDisjoint (B_even : Set α) Q := fun b₁ _ b₂ _ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    exact hne (h1.2 b₂ (by assumption) h2.1).symm
  have hQ_sum : ∑ b₀ ∈ B_even, (1 + ((P_priv b₀).card - 1)) ≤ A_even.card := by
    have h1 : ∀ b₀ ∈ B_even, 1 + ((P_priv b₀).card - 1) ≤ (Q b₀).card := fun b₀ hb₀ => by
      have hq := hQ_pos b₀ hb₀
      have hpq := Finset.card_le_card (hP_sub_Q b₀ hb₀)
      omega
    have h2 := Finset.sum_le_sum h1
    have h3 : ∑ b₀ ∈ B_even, (Q b₀).card = (B_even.biUnion Q).card :=
      (Finset.card_biUnion hQ_disj).symm
    have h4 : B_even.biUnion Q ⊆ A_even :=
      Finset.biUnion_subset.mpr fun b₀ _ => Finset.filter_subset _ _
    have h5 := Finset.card_le_card h4
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hQ_sum
  exact ⟨by omega, by omega⟩

private lemma clique_sigma_parity_upper_bound [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    {σ : ℕ} (hσ_def : σ = secondSmallestDegree G)
    (hH_eq : (complComp G p w₀).card = σ)
    (u : α) (huH : u ∈ complComp G p w₀)
    (hdeg_max : ∀ v ∈ complComp G p w₀,
      ((attachSet G p (complComp G p w₀)).filter fun x => G.Adj v x).card ≤
      ((attachSet G p (complComp G p w₀)).filter fun x => G.Adj u x).card)
    (B_even : Finset α) (hB_sub : B_even ⊆ (complComp G p w₀).erase u)
    (hB_cov : ∀ x ∈ attachSet G p (complComp G p w₀), ¬ G.Adj u x → ∃ b₀ ∈ B_even, G.Adj b₀ x) :
    let H := complComp G p w₀
    let A := attachSet G p H
    let A_odd := A.filter fun x => G.Adj u x
    let A_even := A.filter fun x => ¬ G.Adj u x
    let P_priv_u := A.filter fun x => G.Adj u x ∧ ∀ v' ∈ H, G.Adj v' x → v' = u
    L + 1 ≤ σ + A_odd.card + P_priv_u.card + (A_odd.card - P_priv_u.card) * σ +
      B_even.card * (σ - A_even.card) := by
  classical
  intro H A A_odd A_even P_priv_u
  let P := p.support.toFinset
  have hP_card : P.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hHu_eq : complComp G p u = H := complComp_eq_of_mem' G huH
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  have hdist_even_of_not_adj : ∀ x ∈ A, ¬ G.Adj u x → G.dist u x = 2 := fun x hx hnux => by
    obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hx
    have hvu : v ≠ u := fun heq => hnux (heq ▸ hvx)
    have hux_ne : u ≠ x := fun heq => hu_nmem (heq ▸ hx_supp)
    exact dist_eq_two_of_adj_adj_not_adj'' hG hux_ne hnux (hcl u huH v hvH hvu.symm) hvx
  have hA_odd_eq : (A.filter fun x => ¬ Even (G.dist u x)) = A_odd := by
    ext x
    simp only [Finset.mem_filter, A_odd]
    constructor
    · rintro ⟨hxA, hodd⟩
      refine ⟨hxA, ?_⟩
      by_contra hnux
      exact hodd ((hdist_even_of_not_adj x hxA hnux) ▸ ⟨1, rfl⟩)
    · rintro ⟨hxA, hux⟩
      refine ⟨hxA, ?_⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hux]
      decide
  let f_b : α → α := fun x =>
    if hx : x ∈ A ∧ ¬ G.Adj u x then
      Classical.choose (hB_cov x hx.1 hx.2)
    else u
  have hf_b : ∀ x ∈ attachSet G p (complComp G p u),
      Even (G.dist u x) →
      (∃ b₀ ∈ complComp G p u, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x) →
      f_b x ∈ complComp G p u ∧ G.Adj (f_b x) x ∧ G.dist u (f_b x) + 1 = G.dist u x := by
    intro x hx hev _
    rw [hHu_eq] at hx ⊢
    have hnux : ¬ G.Adj u x := fun hux => by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hux] at hev
      exact absurd hev (by decide)
    have hpair : x ∈ A ∧ ¬ G.Adj u x := ⟨hx, hnux⟩
    have hfx_eq : f_b x = Classical.choose (hB_cov x hx hnux) := by
      dsimp only [f_b]
      rw [dite_eq_left_of_eq_true (eq_true hpair)]
    have hspec := Classical.choose_spec (hB_cov x hx hnux)
    have hbH : Classical.choose (hB_cov x hx hnux) ∈ H :=
      (Finset.mem_erase.mp (hB_sub hspec.1)).2
    have hbu : Classical.choose (hB_cov x hx hnux) ≠ u :=
      (Finset.mem_erase.mp (hB_sub hspec.1)).1
    have hd1 : G.dist u (Classical.choose (hB_cov x hx hnux)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (hcl u huH _ hbH hbu.symm)
    have hd2 : G.dist u x = 2 := hdist_even_of_not_adj x hx hnux
    rw [hfx_eq]
    exact ⟨hbH, hspec.2, by omega⟩
  have hcov := mem_posEvenDist_cover_of_complComp hG hu_nmem hf_b
  have hA_even_sub_Pu : A_even ⊆ posEvenDist G u ∩ P := by
    intro x hx
    have hxA := (Finset.mem_filter.mp hx).1
    have hnux := (Finset.mem_filter.mp hx).2
    have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ (mem_attachSet.mp hxA).1)
    exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hxu, (hdist_even_of_not_adj x hxA hnux) ▸ ⟨1, rfl⟩⟩,
      List.mem_toFinset.mpr (mem_attachSet.mp hxA).1⟩
  have hP_sub : P ⊆ A_odd ∪ (posEvenDist G u ∩ P) ∪
      (A_odd.biUnion fun x => posEvenDist G x ∩ P) ∪
      (B_even.biUnion fun b₀ => (posEvenDist G b₀ ∩ P) \ A) := by
    intro z hzP
    have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
    rcases hcov z hz_supp with hz_u | hz_A | ⟨x, hx, hzx⟩ | ⟨b₀, hb₀, hzb⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_u, hzP⟩)))
    · rw [hHu_eq] at hz_A
      change z ∈ A.filter (fun x => ¬ Even (G.dist u x)) at hz_A
      rw [hA_odd_eq] at hz_A
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz_A))
    · rw [hHu_eq] at hx
      change x ∈ A.filter (fun y => ¬ Even (G.dist u y)) at hx
      rw [hA_odd_eq] at hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_inter.mpr ⟨hzx, hzP⟩⟩))
    · by_cases hzA : z ∈ A
      · by_cases huz : G.Adj u z
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzA, huz⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hA_even_sub_Pu (Finset.mem_filter.mpr ⟨hzA, huz⟩))))
      · obtain ⟨x, hx_ev, rfl⟩ := Finset.mem_image.mp hb₀
        have hxA_ev : x ∈ attachSet G p (complComp G p u) := (Finset.mem_filter.mp hx_ev).1
        have hfb_in_B : f_b x ∈ B_even := by
          rw [hHu_eq] at hxA_ev
          have hnux : ¬ G.Adj u x := fun hux => by
            have hev := (Finset.mem_filter.mp hx_ev).2.1
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hux] at hev
            exact absurd hev (by decide)
          have hfx_eq : f_b x = Classical.choose (hB_cov x hxA_ev hnux) := by
            dsimp only [f_b]
            rw [dite_eq_left_of_eq_true (eq_true (show x ∈ A ∧ ¬ G.Adj u x from ⟨hxA_ev, hnux⟩))]
          exact hfx_eq ▸ (Classical.choose_spec (hB_cov x hxA_ev hnux)).1
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f_b x, hfb_in_B,
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzb, hzP⟩, hzA⟩⟩)
  have hu_bound : (posEvenDist G u ∩ P).card ≤ σ := by
    rw [hσ_def]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (card_posEvenDist_le_sigma G hσ u)
  have hodd_term : ∀ x ∈ A_odd,
      (posEvenDist G x ∩ P).card ≤ (if x ∈ P_priv_u then 1 else σ) := fun x hx => by
    have hxA := (Finset.mem_filter.mp hx).1
    have hux := (Finset.mem_filter.mp hx).2
    have hx_supp := (mem_attachSet.mp hxA).1
    have hdisj : Disjoint (posEvenDist G x ∩ P) (posEvenDist G x ∩ H) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact complComp_disjoint_support (Finset.mem_inter.mp hz2).2
        (List.mem_toFinset.mp (Finset.mem_inter.mp hz1).2)
    have hsub_tot : (posEvenDist G x ∩ P) ∪ (posEvenDist G x ∩ H) ⊆ posEvenDist G x :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have htot := (Finset.card_le_card hsub_tot).trans (card_posEvenDist_le_sigma G hσ x)
    rw [Finset.card_union_of_disjoint hdisj] at htot
    by_cases hxp : x ∈ P_priv_u
    · simp only [hxp, ↓reduceIte]
      have hHer_sub : H.erase u ⊆ posEvenDist G x ∩ H := fun v hv => by
        obtain ⟨hvu, hvH⟩ := Finset.mem_erase.mp hv
        have hvx_ne : v ≠ x := fun heq => complComp_disjoint_support hvH (heq ▸ hx_supp)
        have hnxv : ¬ G.Adj x v := fun hxv =>
          hvu ((Finset.mem_filter.mp hxp).2.2 v hvH hxv.symm)
        have hd2 := dist_eq_two_of_adj_adj_not_adj'' hG hvx_ne.symm hnxv hux.symm
          (hcl u huH v hvH hvu.symm)
        exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvx_ne, hd2 ▸ ⟨1, rfl⟩⟩, hvH⟩
      have hcard_er := Finset.card_le_card hHer_sub
      rw [Finset.card_erase_of_mem huH, hH_eq] at hcard_er
      omega
    · simp only [hxp, ↓reduceIte]
      omega
  have hPpriv_sub_odd : P_priv_u ⊆ A_odd := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hodd_sum : (A_odd.biUnion fun x => posEvenDist G x ∩ P).card ≤
      P_priv_u.card + (A_odd.card - P_priv_u.card) * σ := by
    have h1 := (Finset.card_biUnion_le (s := A_odd) (t := fun x => posEvenDist G x ∩ P)).trans
      (Finset.sum_le_sum hodd_term)
    have hsplit : ∑ x ∈ A_odd, (if x ∈ P_priv_u then 1 else σ) =
        (∑ x ∈ A_odd \ P_priv_u, (if x ∈ P_priv_u then 1 else σ)) +
        ∑ x ∈ P_priv_u, (if x ∈ P_priv_u then 1 else σ) :=
      (Finset.sum_sdiff hPpriv_sub_odd).symm
    have hsum1 : ∑ x ∈ A_odd \ P_priv_u, (if x ∈ P_priv_u then 1 else σ) =
        (A_odd.card - P_priv_u.card) * σ := by
      have hc : ∑ x ∈ A_odd \ P_priv_u, (if x ∈ P_priv_u then 1 else σ) =
          ∑ _ ∈ A_odd \ P_priv_u, σ :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
      rw [hc, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hPpriv_sub_odd]
    have hsum2 : ∑ x ∈ P_priv_u, (if x ∈ P_priv_u then 1 else σ) = P_priv_u.card := by
      have hc : ∑ x ∈ P_priv_u, (if x ∈ P_priv_u then 1 else σ) = ∑ _ ∈ P_priv_u, 1 :=
        Finset.sum_congr rfl fun x hx => by simp [hx]
      rw [hc, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    omega
  have hB_term : ∀ b₀ ∈ B_even, ((posEvenDist G b₀ ∩ P) \ A).card ≤ σ - A_even.card :=
    fun b₀ hb₀ => by
      have hb₀H : b₀ ∈ H := (Finset.mem_erase.mp (hB_sub hb₀)).2
      have hb₀_nmem : b₀ ∉ p.support := complComp_disjoint_support hb₀H
      let E_b := A.filter fun x => ¬ G.Adj b₀ x
      have hE_sub : E_b ⊆ posEvenDist G b₀ ∩ A := fun x hx => by
        have hxA := (Finset.mem_filter.mp hx).1
        have hnbx := (Finset.mem_filter.mp hx).2
        obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hxA
        have hvb : v ≠ b₀ := fun heq => hnbx (heq ▸ hvx)
        have hxb : x ≠ b₀ := fun heq => hb₀_nmem (heq ▸ hx_supp)
        have hd2 := dist_eq_two_of_adj_adj_not_adj'' hG hxb.symm hnbx
          (hcl b₀ hb₀H v hvH hvb.symm) hvx
        exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hxb, hd2 ▸ ⟨1, rfl⟩⟩, hxA⟩
      have hdisj : Disjoint ((posEvenDist G b₀ ∩ P) \ A) (posEvenDist G b₀ ∩ A) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hsub_tot : ((posEvenDist G b₀ ∩ P) \ A) ∪ (posEvenDist G b₀ ∩ A) ⊆ posEvenDist G b₀ :=
        Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_left)
          Finset.inter_subset_left
      have htot := (Finset.card_le_card hsub_tot).trans (card_posEvenDist_le_sigma G hσ b₀)
      rw [Finset.card_union_of_disjoint hdisj] at htot
      have hEb_card : E_b.card + (A.filter fun x => G.Adj b₀ x).card = A.card := by
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj b₀ x)
      have hAu_card : A_even.card + A_odd.card = A.card := by
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj u x)
      have hmax_b := hdeg_max b₀ hb₀H
      have hEb_ge : A_even.card ≤ E_b.card := by
        dsimp only [E_b, A_even, A_odd, A, H] at hEb_card hAu_card hmax_b ⊢
        omega
      have hEc := Finset.card_le_card hE_sub
      omega
  have hB_sum : (B_even.biUnion fun b₀ => (posEvenDist G b₀ ∩ P) \ A).card ≤
      B_even.card * (σ - A_even.card) := by
    have h1 := (Finset.card_biUnion_le (s := B_even)
      (t := fun b₀ => (posEvenDist G b₀ ∩ P) \ A)).trans (Finset.sum_le_sum hB_term)
    rw [Finset.sum_const, smul_eq_mul] at h1
    exact h1
  have hc1 := Finset.card_le_card hP_sub
  have hc2 := Finset.card_union_le
    (A_odd ∪ (posEvenDist G u ∩ P) ∪ (A_odd.biUnion fun x => posEvenDist G x ∩ P))
    (B_even.biUnion fun b₀ => (posEvenDist G b₀ ∩ P) \ A)
  have hc3 := Finset.card_union_le
    (A_odd ∪ (posEvenDist G u ∩ P))
    (A_odd.biUnion fun x => posEvenDist G x ∩ P)
  have hc4 := Finset.card_union_le A_odd (posEvenDist G u ∩ P)
  rw [hP_card] at hc1
  dsimp only [A_odd, A_even, P_priv_u, A, H] at *
  omega

omit [Fintype α] in
private lemma disjoint_of_card_biUnion_cover {S X Y A : Finset α} {f : α → Finset α}
    (hsub : S ⊆ X ∪ Y ∪ A.biUnion f)
    (hcard : X.card + Y.card + ∑ x ∈ A, (f x).card ≤ S.card) :
    Disjoint X Y ∧ (∀ x ∈ A, Disjoint X (f x)) ∧ (∀ x ∈ A, Disjoint Y (f x)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (f x) (f y)) := by
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (X ∪ Y) (A.biUnion f)
  have h3 := Finset.card_union_le X Y
  have h4 := Finset.card_biUnion_le (s := A) (t := f)
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hci := Finset.card_union_add_card_inter X Y
    omega
  refine ⟨hXY, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsum : ∑ y ∈ A, (f y).card = (f x).card + ∑ y ∈ A.erase x, (f y).card :=
      (Finset.add_sum_erase A (fun y => (f y).card) hx).symm
    have hbu : A.biUnion f ⊆ f x ∪ (A.erase x).biUnion f := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
      by_cases hyx : y = x
      · subst hyx; exact Finset.mem_union_left _ hzy
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, hzy⟩)
    have hsub' : S ⊆ (X ∪ f x) ∪ Y ∪ (A.erase x).biUnion f := fun z hz => by
      rcases Finset.mem_union.mp (hsub hz) with hzXY | hzbu
      · rcases Finset.mem_union.mp hzXY with hzX | hzY
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hzX))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzY)
      · rcases Finset.mem_union.mp (hbu hzbu) with hzfx | hzer
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzfx))
        · exact Finset.mem_union_right _ hzer
    have hc1 := Finset.card_le_card hsub'
    have hc2 := Finset.card_union_le ((X ∪ f x) ∪ Y) ((A.erase x).biUnion f)
    have hc3 := Finset.card_union_le (X ∪ f x) Y
    have hc4 := Finset.card_biUnion_le (s := A.erase x) (t := f)
    have hci := Finset.card_union_add_card_inter X (f x)
    omega
  · intro x hx
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsum : ∑ y ∈ A, (f y).card = (f x).card + ∑ y ∈ A.erase x, (f y).card :=
      (Finset.add_sum_erase A (fun y => (f y).card) hx).symm
    have hbu : A.biUnion f ⊆ f x ∪ (A.erase x).biUnion f := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
      by_cases hyx : y = x
      · subst hyx; exact Finset.mem_union_left _ hzy
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, hzy⟩)
    have hsub' : S ⊆ X ∪ (Y ∪ f x) ∪ (A.erase x).biUnion f := fun z hz => by
      rcases Finset.mem_union.mp (hsub hz) with hzXY | hzbu
      · rcases Finset.mem_union.mp hzXY with hzX | hzY
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzX)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hzY))
      · rcases Finset.mem_union.mp (hbu hzbu) with hzfx | hzer
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hzfx))
        · exact Finset.mem_union_right _ hzer
    have hc1 := Finset.card_le_card hsub'
    have hc2 := Finset.card_union_le (X ∪ (Y ∪ f x)) ((A.erase x).biUnion f)
    have hc3 := Finset.card_union_le X (Y ∪ f x)
    have hc4 := Finset.card_biUnion_le (s := A.erase x) (t := f)
    have hci := Finset.card_union_add_card_inter Y (f x)
    omega
  · intro x hx y hy hxy
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hsum1 : ∑ z ∈ A, (f z).card = (f x).card + ∑ z ∈ A.erase x, (f z).card :=
      (Finset.add_sum_erase A (fun z => (f z).card) hx).symm
    have hy_er : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hsum2 : ∑ z ∈ A.erase x, (f z).card =
        (f y).card + ∑ z ∈ (A.erase x).erase y, (f z).card :=
      (Finset.add_sum_erase (A.erase x) (fun z => (f z).card) hy_er).symm
    have hbu : A.biUnion f ⊆ (f x ∪ f y) ∪ ((A.erase x).erase y).biUnion f := by
      intro w hw
      obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hw
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hwz)
      · by_cases hzy : z = y
        · subst hzy; exact Finset.mem_union_left _ (Finset.mem_union_right _ hwz)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨z, Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩, hwz⟩)
    have hc1 := Finset.card_le_card hsub
    have hcbu := (Finset.card_le_card hbu).trans
      (Finset.card_union_le (f x ∪ f y) (((A.erase x).erase y).biUnion f))
    have hcer := Finset.card_biUnion_le (s := (A.erase x).erase y) (t := f)
    have hci := Finset.card_union_add_card_inter (f x) (f y)
    omega

private lemma clique_sigma_case_equality [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    {σ : ℕ} (hσ_def : σ = secondSmallestDegree G)
    (hH_eq : (complComp G p w₀).card = σ)
    {m : ℕ} (hm2 : 2 ≤ m)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.range (L + 1)) (hI_card : I.card = m)
    (hI_mem : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (hI_iff : ∀ i ≤ L, p.getVert i ∈ attachSet G p (complComp G p w₀) → i ∈ I)
    (e : Fin m ↪o ℕ) (he_mem : ∀ r : Fin m, e r ∈ I) (he_bij : ∀ i ∈ I, ∃ r : Fin m, e r = i)
    (u : α) (huH : u ∈ complComp G p w₀)
    (hA_all_u : ∀ x ∈ attachSet G p (complComp G p w₀), G.Adj u x)
    (hc_bad0 : (Finset.univ.filter fun r : Fin (m - 1) =>
      ∀ u' ∈ complComp G p w₀, ∀ v' ∈ complComp G p w₀,
        G.Adj u' (p.getVert (e ⟨r.1, by omega⟩)) →
        G.Adj v' (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u' = v').card = 0) :
    False := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  have hP_card : P.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hHu_eq : complComp G p u = H := complComp_eq_of_mem' G huH
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  have hA_odd_eq : (A.filter fun x => ¬ Even (G.dist u x)) = A := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hxA
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hA_all_u x hxA)]
    decide
  let f_b : α → α := fun _ => u
  have hf_b : ∀ x ∈ attachSet G p (complComp G p u), Even (G.dist u x) →
      (∃ b₀ ∈ complComp G p u, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x) →
      f_b x ∈ complComp G p u ∧ G.Adj (f_b x) x ∧ G.dist u (f_b x) + 1 = G.dist u x := by
    intro x hx hev _
    rw [hHu_eq] at hx
    exfalso
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hA_all_u x hx)] at hev
    exact absurd hev (by decide)
  have hcov := mem_posEvenDist_cover_of_complComp hG hu_nmem hf_b
  have hP_sub : P ⊆ A ∪ (posEvenDist G u ∩ P) ∪ (A.biUnion fun x => posEvenDist G x ∩ P) := by
    intro z hzP
    have hz_supp := List.mem_toFinset.mp hzP
    rcases hcov z hz_supp with hz_u | hz_A | ⟨x, hx, hzx⟩ | ⟨b₀, hb₀, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_u, hzP⟩))
    · rw [hHu_eq] at hz_A
      change z ∈ A.filter (fun y => ¬ Even (G.dist u y)) at hz_A
      rw [hA_odd_eq] at hz_A
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hz_A)
    · rw [hHu_eq] at hx
      change x ∈ A.filter (fun y => ¬ Even (G.dist u y)) at hx
      rw [hA_odd_eq] at hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_inter.mpr ⟨hzx, hzP⟩⟩)
    · exfalso
      obtain ⟨x, hx_ev, _⟩ := Finset.mem_image.mp hb₀
      have hxA := (Finset.mem_filter.mp hx_ev).1
      rw [hHu_eq] at hxA
      have hev := (Finset.mem_filter.mp hx_ev).2.1
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hA_all_u x hxA)] at hev
      exact absurd hev (by decide)
  have hLB_pre := clique_sigma_lower_bound hmax hp hlen hcl hH_eq hm2 I hI_sub hI_mem e he_mem
  have hLB : (m + 1) * σ + m ≤ L + 1 := by
    dsimp only [H] at hc_bad0 hLB_pre
    rw [hc_bad0, Nat.zero_mul, Nat.add_zero] at hLB_pre
    exact hLB_pre
  have hA_card : A.card = m := by
    rw [← hI_card]
    symm
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact hI_mem i hi
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (hI_sub hi₁)
      have h2 := Finset.mem_range.mp (hI_sub hi₂)
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hx).1
      exact ⟨i, hI_iff i (by omega) (hi_eq ▸ hx), hi_eq⟩
  have hcard_sum : A.card + (posEvenDist G u ∩ P).card +
      ∑ x ∈ A, (posEvenDist G x ∩ P).card ≤ P.card := by
    have hu_le : (posEvenDist G u ∩ P).card ≤ σ := by
      rw [hσ_def]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (card_posEvenDist_le_sigma G hσ u)
    have hx_le : ∑ x ∈ A, (posEvenDist G x ∩ P).card ≤ m * σ := by
      have h1 : ∀ x ∈ A, (posEvenDist G x ∩ P).card ≤ σ := fun x _ => by
        rw [hσ_def]
        exact (Finset.card_le_card Finset.inter_subset_left).trans (card_posEvenDist_le_sigma G hσ x)
      exact (Finset.sum_le_sum h1).trans (by rw [Finset.sum_const, smul_eq_mul, hA_card])
    rw [hP_card, hA_card]
    have hm_mul : (m + 1) * σ + m = m + σ + m * σ := by ring
    omega
  obtain ⟨hdisj_Au, hdisj_Ax, hdisj_ux, hdisj_xx⟩ := disjoint_of_card_biUnion_cover hP_sub hcard_sum
  let i₁ := e ⟨0, by omega⟩
  let i₂ := e ⟨1, by omega⟩
  let x₁ := p.getVert i₁
  let x₂ := p.getVert i₂
  have hi₁_mem : i₁ ∈ I := he_mem ⟨0, by omega⟩
  have hi₂_mem : i₂ ∈ I := he_mem ⟨1, by omega⟩
  have hi₁_le : i₁ ≤ L := by have := Finset.mem_range.mp (hI_sub hi₁_mem); omega
  have hi₂_le : i₂ ≤ L := by have := Finset.mem_range.mp (hI_sub hi₂_mem); omega
  have hx₁A : x₁ ∈ A := hI_mem i₁ hi₁_mem
  have hx₂A : x₂ ∈ A := hI_mem i₂ hi₂_mem
  have hux₁ : G.Adj u x₁ := hA_all_u x₁ hx₁A
  have hux₂ : G.Adj u x₂ := hA_all_u x₂ hx₂A
  have hx₁₂_ne : x₁ ≠ x₂ := fun heq => by
    have := e.injective (getVert_inj_of_isPath hp (by omega) (by omega) heq)
    have hv := congrArg Fin.val this
    simp at hv
  have hx₁₂_adj : G.Adj x₁ x₂ := by
    by_contra hnadj
    have hd2 := dist_eq_two_of_adj_adj_not_adj'' hG hx₁₂_ne hnadj hux₁.symm hux₂
    have hx₂P : x₂ ∈ P := List.mem_toFinset.mpr (Walk.getVert_mem_support p _)
    have hx₂_ev : x₂ ∈ posEvenDist G x₁ ∩ P :=
      Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hx₁₂_ne.symm, hd2 ▸ ⟨1, rfl⟩⟩, hx₂P⟩
    exact Finset.disjoint_left.mp (hdisj_Ax x₁ hx₁A) hx₂A hx₂_ev
  have hi₁_ge : σ ≤ i₁ := by
    obtain ⟨_, _, q, hq_p, hq_len, hq_s⟩ := exists_path_in_clique_from G hcl huH
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) (by rw [hlen]; exact hi₁_le) hux₁
    rw [hH_eq] at hq_len; omega
  have hi₁₂_gap : σ + 1 ≤ i₂ - i₁ := by
    let r₀ : Fin (m - 1) := ⟨0, by omega⟩
    let Bad0 := Finset.univ.filter fun r : Fin (m - 1) =>
        ∀ u' ∈ complComp G p w₀, ∀ v' ∈ complComp G p w₀,
          G.Adj u' (p.getVert (e ⟨r.1, by omega⟩)) →
          G.Adj v' (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u' = v'
    have hr₀_nmem : r₀ ∉ Bad0 := by
      intro hm
      have hpos := Finset.card_pos.mpr ⟨r₀, hm⟩
      dsimp only [Bad0] at hpos
      rw [hc_bad0] at hpos
      omega
    dsimp only [Bad0] at hr₀_nmem
    rw [Finset.mem_filter] at hr₀_nmem
    push Not at hr₀_nmem
    obtain ⟨u', hu'H, v', hv'H, hu'1, hv'2, huv⟩ := hr₀_nmem (Finset.mem_univ r₀)
    obtain ⟨q, hq_p, hq_len, hq_s⟩ := exists_path_in_clique_between G hcl hu'H hv'H huv
    have hlt : i₁ < i₂ := e.strictMono (by simp [Fin.lt_def])
    have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_p
      (fun z hz => complComp_disjoint_support (hq_s z hz)) hlt (by rw [hlen]; exact hi₂_le) hu'1 hv'2
    rw [hH_eq] at hq_len; omega
  have hmid_not_A : ∀ t : ℕ, i₁ < t → t < i₂ → ¬ G.Adj u (p.getVert t) := fun t ht1 ht2 huz => by
    have ht_A : p.getVert t ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p t, u, huH, huz⟩
    have ht_I : t ∈ I := hI_iff t (by omega) ht_A
    obtain ⟨r, hr_eq⟩ := he_bij t ht_I
    have hr_lt0 : (⟨0, by omega⟩ : Fin m) < r := e.strictMono.lt_iff_lt.mp (hr_eq ▸ ht1)
    have hr_lt1 : r < ⟨1, by omega⟩ := e.strictMono.lt_iff_lt.mp (hr_eq ▸ ht2)
    change 0 < r.1 at hr_lt0
    change r.1 < 1 at hr_lt1
    omega
  have hmid_adj : ∀ j : ℕ, 1 ≤ j → i₁ + j < i₂ →
      G.Adj x₁ (p.getVert (i₁ + j)) ∧ G.Adj x₂ (p.getVert (i₁ + j)) := by
    intro j
    induction j with
    | zero => intro h0 _; omega
    | succ j ih =>
        intro hj1 hlt
        let z := p.getVert (i₁ + j + 1)
        have hz_le : i₁ + j + 1 ≤ L := by omega
        have hzP : z ∈ P := List.mem_toFinset.mpr (Walk.getVert_mem_support p _)
        have hnz_u : ¬ G.Adj u z := hmid_not_A (i₁ + j + 1) (by omega) hlt
        have hzu_ne : z ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
        have hzx₁_ne : z ≠ x₁ := fun heq => by
          have := getVert_inj_of_isPath hp (by rw [hlen]; exact hz_le) (by rw [hlen]; exact hi₁_le) heq
          omega
        have hzx₂_ne : z ≠ x₂ := fun heq => by
          have := getVert_inj_of_isPath hp (by rw [hlen]; exact hz_le) (by rw [hlen]; exact hi₂_le) heq
          omega
        rcases Nat.eq_or_lt_of_le hj1 with h1 | hj_gt
        · have hj0 : j = 0 := by omega
          subst hj0
          have hadj1 : G.Adj x₁ z := by
            have := p.adj_getVert_succ (i := i₁) (by rw [hlen]; omega)
            simpa [x₁, z] using this
          have hadj2 : G.Adj x₂ z := by
            by_contra hn2
            have hz_x2 : z ∈ posEvenDist G x₂ ∩ P :=
              Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzx₂_ne,
                (dist_eq_two_of_adj_adj_not_adj'' hG hzx₂_ne.symm hn2 hx₁₂_adj.symm hadj1) ▸ ⟨1, rfl⟩⟩, hzP⟩
            have hz_u : z ∈ posEvenDist G u ∩ P :=
              Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzu_ne,
                (dist_eq_two_of_adj_adj_not_adj'' hG hzu_ne.symm hnz_u hux₁ hadj1) ▸ ⟨1, rfl⟩⟩, hzP⟩
            exact Finset.disjoint_left.mp (hdisj_ux x₂ hx₂A) hz_u hz_x2
          exact ⟨hadj1, hadj2⟩
        · have ⟨hprev1, hprev2⟩ := ih (by omega) (by omega)
          have hstep : G.Adj (p.getVert (i₁ + j)) z :=
            p.adj_getVert_succ (i := i₁ + j) (by rw [hlen]; omega)
          have hadj1 : G.Adj x₁ z := by
            by_contra hn1
            have hz_x1 : z ∈ posEvenDist G x₁ ∩ P :=
              Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzx₁_ne,
                (dist_eq_two_of_adj_adj_not_adj'' hG hzx₁_ne.symm hn1 hprev1 hstep) ▸ ⟨1, rfl⟩⟩, hzP⟩
            by_cases h2 : G.Adj x₂ z
            · have hz_u : z ∈ posEvenDist G u ∩ P :=
                Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzu_ne,
                  (dist_eq_two_of_adj_adj_not_adj'' hG hzu_ne.symm hnz_u hux₂ h2) ▸ ⟨1, rfl⟩⟩, hzP⟩
              exact Finset.disjoint_left.mp (hdisj_ux x₁ hx₁A) hz_u hz_x1
            · have hz_x2 : z ∈ posEvenDist G x₂ ∩ P :=
                Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzx₂_ne,
                  (dist_eq_two_of_adj_adj_not_adj'' hG hzx₂_ne.symm h2 hprev2 hstep) ▸ ⟨1, rfl⟩⟩, hzP⟩
              exact Finset.disjoint_left.mp (hdisj_xx x₁ hx₁A x₂ hx₂A hx₁₂_ne) hz_x1 hz_x2
          have hadj2 : G.Adj x₂ z := by
            by_contra hn2
            have hz_x2 : z ∈ posEvenDist G x₂ ∩ P :=
              Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzx₂_ne,
                (dist_eq_two_of_adj_adj_not_adj'' hG hzx₂_ne.symm hn2 hprev2 hstep) ▸ ⟨1, rfl⟩⟩, hzP⟩
            have hz_u : z ∈ posEvenDist G u ∩ P :=
              Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzu_ne,
                (dist_eq_two_of_adj_adj_not_adj'' hG hzu_ne.symm hnz_u hux₁ hadj1) ▸ ⟨1, rfl⟩⟩, hzP⟩
            exact Finset.disjoint_left.mp (hdisj_ux x₂ hx₂A) hz_u hz_x2
          exact ⟨hadj1, hadj2⟩
  let S_idx : Finset ℕ := insert (i₁ - 1) (Finset.Ico (i₁ + 1) i₂)
  have hS_sub : S_idx.image (fun t => p.getVert t) ⊆ posEvenDist G u := by
    intro z hz
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hz
    have hzu_ne : p.getVert t ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p t)
    rcases Finset.mem_insert.mp htS with rfl | htIco
    · have hstep : G.Adj (p.getVert (i₁ - 1)) x₁ := by
        have := p.adj_getVert_succ (i := i₁ - 1) (by rw [hlen]; omega)
        rw [show i₁ - 1 + 1 = i₁ by omega] at this
        exact this
      have hnu_prev : ¬ G.Adj u (p.getVert (i₁ - 1)) := fun hadj =>
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by rw [hlen]; omega) hadj
          (by rw [show i₁ - 1 + 1 = i₁ by omega]; exact hux₁)
      have hd2 := dist_eq_two_of_adj_adj_not_adj'' hG hzu_ne.symm hnu_prev hux₁ hstep.symm
      exact mem_posEvenDist.mpr ⟨hzu_ne, hd2 ▸ ⟨1, rfl⟩⟩
    · obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp htIco
      have hadj1 := (hmid_adj (t - i₁) (by omega) (by omega)).1
      rw [show i₁ + (t - i₁) = t by omega] at hadj1
      have hnu_t : ¬ G.Adj u (p.getVert t) := hmid_not_A t (by omega) ht2
      have hd2 := dist_eq_two_of_adj_adj_not_adj'' hG hzu_ne.symm hnu_t hux₁ hadj1
      exact mem_posEvenDist.mpr ⟨hzu_ne, hd2 ▸ ⟨1, rfl⟩⟩
  have hS_inj : Set.InjOn (fun t => p.getVert t) S_idx := fun t₁ ht₁ t₂ ht₂ heq => by
    have ht1_le : t₁ ≤ p.length := by
      rw [hlen]
      rcases Finset.mem_insert.mp ht₁ with rfl | h1
      · omega
      · have := (Finset.mem_Ico.mp h1).2; omega
    have ht2_le : t₂ ≤ p.length := by
      rw [hlen]
      rcases Finset.mem_insert.mp ht₂ with rfl | h2
      · omega
      · have := (Finset.mem_Ico.mp h2).2; omega
    exact getVert_inj_of_isPath hp ht1_le ht2_le heq
  have hprev_nmem : i₁ - 1 ∉ Finset.Ico (i₁ + 1) i₂ := fun hm => by
    have := (Finset.mem_Ico.mp hm).1
    omega
  have hS_card : (S_idx.image (fun t => p.getVert t)).card = i₂ - i₁ := by
    rw [Finset.card_image_of_injOn hS_inj]
    dsimp only [S_idx]
    rw [Finset.card_insert_of_notMem hprev_nmem, Nat.card_Ico]
    omega
  have hle_pos := (Finset.card_le_card hS_sub).trans (card_posEvenDist_le_sigma G hσ u)
  omega

/-- **All-`σ ≥ 3` Elimination of Clique Complement Components of Size `|H| = σ(G)`**:
In any nontrivial `2`-connected WOWII 189 graph with `3 ≤ σ(G)`, no longest path can admit a
clique complement component `H` of cardinality equal to `σ(G)`. -/
theorem not_clique_complComp_of_card_eq_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G) :
    False := by
  classical
  set σ := secondSmallestDegree G
  let H := complComp G p w₀
  let A := attachSet G p H
  let m := A.card
  have hm2 : 2 ≤ m := clique_attach_card_ge_two hG h2c hmax hp hlen hw₀ hcl (by omega)
  have hm_le_σ : m ≤ σ := by
    have hw₀H : w₀ ∈ H := mem_complComp_self G hw₀
    have hcl_w : closedNbhdAttach G p H w₀ = A :=
      closedNbhdAttach_eq_attachSet_of_univ hw₀H fun z hz hzw => hcl w₀ hw₀H z hz hzw.symm
    have hbd := card_closedNbhdAttach_add_shared_add_compN2_le_sigma G hG hσ hmax hp hlen hw₀H
    dsimp only [m, A, H] at *
    rw [hcl_w] at hbd
    omega
  let I := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A
  have hI_sub : I ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hI_mem : ∀ i ∈ I, p.getVert i ∈ A := fun i hi => (Finset.mem_filter.mp hi).2
  have hI_iff : ∀ i ≤ L, p.getVert i ∈ A → i ∈ I := fun i hi hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩
  have hI_card : I.card = m := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact hI_mem i hi
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (hI_sub hi₁)
      have h2 := Finset.mem_range.mp (hI_sub hi₂)
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hx).1
      exact ⟨i, hI_iff i (by omega) (hi_eq ▸ hx), hi_eq⟩
  let e : Fin m ↪o ℕ := I.orderEmbOfFin hI_card
  have he_mem : ∀ r : Fin m, e r ∈ I := fun r => Finset.orderEmbOfFin_mem I hI_card r
  have he_bij : ∀ i ∈ I, ∃ r : Fin m, e r = i := fun i hi => by
    obtain ⟨r, hr⟩ := (I.orderIsoOfFin hI_card).surjective ⟨i, hi⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by dsimp only [H]; omega)
  let degA : α → ℕ := fun v => (A.filter fun x => G.Adj v x).card
  obtain ⟨u, huH, hdeg_max⟩ := Finset.exists_max_image H degA hH_ne
  let A_odd := A.filter fun x => G.Adj u x
  let A_even := A.filter fun x => ¬ G.Adj u x
  have h_even_cov_all : ∀ x ∈ A, ¬ G.Adj u x → ∃ b₀ ∈ H.erase u, G.Adj b₀ x := fun x hx hnux => by
    obtain ⟨_, v, hvH, hvx⟩ := mem_attachSet.mp hx
    have hvu : v ≠ u := fun heq => hnux (heq ▸ hvx)
    exact ⟨v, Finset.mem_erase.mpr ⟨hvu, hvH⟩, hvx⟩
  let covers := (H.erase u).powerset.filter fun S =>
    ∀ x ∈ A, ¬ G.Adj u x → ∃ b₀ ∈ S, G.Adj b₀ x
  have hcov_ne : covers.Nonempty :=
    ⟨H.erase u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, h_even_cov_all⟩⟩
  obtain ⟨B_even, hB_mem, hB_min⟩ := Finset.exists_min_image covers Finset.card hcov_ne
  have hB_sub : B_even ⊆ H.erase u := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
  have hB_cov : ∀ x ∈ A, ¬ G.Adj u x → ∃ b₀ ∈ B_even, G.Adj b₀ x := (Finset.mem_filter.mp hB_mem).2
  have hB_min' : ∀ S ⊆ H.erase u, (∀ x ∈ A, ¬ G.Adj u x → ∃ b₀ ∈ S, G.Adj b₀ x) →
      B_even.card ≤ S.card := fun S hS_sub hS_cov =>
    hB_min S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_cov⟩)
  let Bad := Finset.univ.filter fun r : Fin (m - 1) =>
    ∀ u' ∈ H, ∀ v' ∈ H,
      G.Adj u' (p.getVert (e ⟨r.1, by omega⟩)) →
      G.Adj v' (p.getVert (e ⟨r.1 + 1, by omega⟩)) → u' = v'
  let P_priv_u := A.filter fun x => G.Adj u x ∧ ∀ v' ∈ H, G.Adj v' x → v' = u
  have hLB := clique_sigma_lower_bound hmax hp hlen hcl hH_eq hm2 I hI_sub hI_mem e he_mem
  have hBad_pair := clique_sigma_bad_bound hp hlen hm2 I hI_sub hI_mem e he_mem u huH
    B_even hB_sub hB_cov hB_min'
  have hBad := hBad_pair.1
  have hB_le_k : B_even.card ≤ A_even.card := hBad_pair.2
  have hUB := clique_sigma_parity_upper_bound G hG hσ hp hlen hcl rfl hH_eq u huH hdeg_max
    B_even hB_sub hB_cov
  change (m + 1) * σ + m ≤ L + 1 + Bad.card * (σ - 1) at hLB
  change Bad.card + B_even.card ≤ (P_priv_u.card - 1) + A_even.card at hBad
  change B_even.card ≤ A_even.card at hB_le_k
  change L + 1 ≤ σ + A_odd.card + P_priv_u.card + (A_odd.card - P_priv_u.card) * σ +
    B_even.card * (σ - A_even.card) at hUB
  have hdk : A_odd.card + A_even.card = m :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun x => G.Adj u x)
  have hP_le_odd : P_priv_u.card ≤ A_odd.card :=
    Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hk_le_σ : A_even.card ≤ σ := by
    omega
  set d := A_odd.card
  set k := A_even.card
  set p_u := P_priv_u.card
  set r := B_even.card
  set c := Bad.card
  set σ₁ := σ - 1
  have hσ₁ : σ₁ + 1 = σ := by omega
  set q := d - p_u
  have hq : p_u + q = d := by omega
  set s := σ - k
  have hs : k + s = σ := by omega
  have hLB' : (d + k + 1) * σ + (d + k) ≤ L + 1 + c * σ₁ := by
    rw [hdk]; exact hLB
  have hUB' : L + 1 ≤ σ + d + p_u + q * σ + r * s := hUB
  have hcomb : (d + k + 1) * σ + (d + k) ≤ σ + d + p_u + q * σ + r * s + c * σ₁ := by
    omega
  by_cases hk1 : 1 ≤ k
  · have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hk1
      have hm_ev := Finset.mem_filter.mp hx
      obtain ⟨b₀, hb₀, _⟩ := hB_cov x hm_ev.1 hm_ev.2
      have := Finset.card_pos.mpr ⟨b₀, hb₀⟩
      omega
    have hbad_le : c + r ≤ p_u + k := by omega
    nlinarith
  · have hk0 : k = 0 := by omega
    have hr0 : r = 0 := by omega
    rw [hk0] at hcomb hLB' hBad
    rw [hr0] at hcomb hUB' hBad
    simp only [Nat.zero_mul, Nat.add_zero] at hcomb hLB' hUB' hBad
    by_cases hp1 : 1 ≤ p_u
    · have hc_le : c + 1 ≤ p_u := by omega
      nlinarith
    · have hp0 : p_u = 0 := by omega
      have hc0 : c = 0 := by omega
      have hall_u : ∀ x ∈ A, G.Adj u x := fun x hx => by
        by_contra hnux
        have hx_ev : x ∈ A_even := Finset.mem_filter.mpr ⟨hx, hnux⟩
        have := Finset.card_pos.mpr ⟨x, hx_ev⟩
        omega
      exact clique_sigma_case_equality G hG hσ hσ3 hmax hp hlen hcl rfl hH_eq hm2
        I hI_sub hI_card hI_mem hI_iff e he_mem he_bij u huH hall_u hc0

/-! ## Section 2: All-`σ ≥ 3` Clique Complement Elimination (`|H| ≥ σ(G)`) -/

/-- **All-`σ ≥ 3` Clique Complement Elimination**: In any nontrivial `2`-connected WOWII 189
graph with `3 ≤ σ(G)`, no longest path can admit a clique complement component `H` of size
`σ(G) ≤ |H|`. -/
theorem not_clique_complComp_of_card_ge_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    (hH_ge : secondSmallestDegree G ≤ (complComp G p w₀).card) :
    False := by
  rcases eq_or_lt_of_le hH_ge with h_eq | h_gt
  · exact not_clique_complComp_of_card_eq_sigma G hG h2c hσ hσ3 hmax hp hlen hw₀ hcl h_eq.symm
  · exact not_clique_complComp_of_card_ge_sigma_add_one G hG h2c hσ hmax hp hlen hw₀ hcl h_gt

/-! ## Section 3: Ore Hamiltonian-Connectedness & Elimination of Ore Components -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_support_eq_cons_tail' {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

omit [Fintype α] [DecidableEq α] in
private lemma append_isPath_of_disjoint' {G : SimpleGraph α} {u v w : α}
    {q₁ : G.Walk u v} {q₂ : G.Walk v w}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdisj : ∀ z ∈ q₁.support, z ∈ q₂.support → z = v) :
    (q₁.append q₂).IsPath ∧
      (∀ z, z ∈ (q₁.append q₂).support ↔ z ∈ q₁.support ∨ z ∈ q₂.support) := by
  have hhead : q₂.support = v :: q₂.support.tail := walk_support_eq_cons_tail' q₂
  have hnodup₂ : (v :: q₂.support.tail).Nodup := hhead ▸ hq₂.support_nodup
  obtain ⟨hv_nmem, htail_nodup⟩ := List.nodup_cons.mp hnodup₂
  have hsupp : (q₁.append q₂).support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
  have hnodup_app : (q₁.support ++ q₂.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hq₁.support_nodup, htail_nodup, ?_⟩
    intro x hx₁ y hx₂ heq
    have hy₂ : y ∈ q₂.support := by
      rw [hhead]
      exact List.mem_cons_of_mem v hx₂
    have hxv : x = v := hdisj x hx₁ (heq ▸ hy₂)
    rw [← heq, hxv] at hx₂
    exact hv_nmem hx₂
  refine ⟨Walk.IsPath.mk' (hsupp ▸ hnodup_app), fun z => ?_⟩
  rw [hsupp, List.mem_append]
  constructor
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr (by rw [hhead]; exact List.mem_cons_of_mem v hz)
  · rintro (hz | hz)
    · exact Or.inl hz
    · rw [hhead, List.mem_cons] at hz
      rcases hz with hz_eq | hz_tail
      · exact Or.inl (hz_eq ▸ q₁.end_mem_support)
      · exact Or.inr hz_tail

omit [Fintype α] [DecidableEq α] in
private lemma walk_subpath_lift {G G' : SimpleGraph α} :
    ∀ (k : ℕ) {a b : α} {q : G'.Walk a b}, q.IsPath → ∀ (i j : ℕ),
      j - i = k → i ≤ j → j ≤ q.length →
      (∀ t : ℕ, i ≤ t → t < j → G.Adj (q.getVert t) (q.getVert (t + 1))) →
      ∃ w : G.Walk (q.getVert i) (q.getVert j),
        w.IsPath ∧ w.length = j - i ∧
        (∀ z : α, z ∈ w.support ↔ ∃ t : ℕ, i ≤ t ∧ t ≤ j ∧ q.getVert t = z)
  | 0, _, _, q, _hq, i, j, hk, hij, _, _ => by
      have hij_eq : i = j := by omega
      subst hij_eq
      refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton]
      constructor
      · intro rfl; exact ⟨i, le_rfl, le_rfl, rfl⟩
      · rintro ⟨t, h1, h2, ht⟩
        have ht_eq : t = i := by omega
        exact ht.symm.trans (congrArg q.getVert ht_eq)
  | k + 1, _, _, q, hq, i, j, hk, hij, hj, hadj => by
      have hij_lt : i < j := by omega
      obtain ⟨w', hw'_path, hw'_len, hw'_supp⟩ :=
        walk_subpath_lift k hq (i + 1) j (by omega) hij_lt hj (fun t ht1 ht2 => hadj t (by omega) ht2)
      have hstep : G.Adj (q.getVert i) (q.getVert (i + 1)) := hadj i le_rfl hij_lt
      have hi_nmem : q.getVert i ∉ w'.support := fun hm => by
        obtain ⟨t, ht1, ht2, ht_eq⟩ := (hw'_supp (q.getVert i)).mp hm
        have heq := getVert_inj_of_isPath hq (by omega : t ≤ q.length) (by omega : i ≤ q.length) ht_eq
        omega
      refine ⟨Walk.cons hstep w', Walk.IsPath.cons hw'_path hi_nmem, by simp [hw'_len]; omega, fun z => ?_⟩
      rw [Walk.support_cons, List.mem_cons, hw'_supp z]
      constructor
      · rintro (rfl | ⟨t, ht1, ht2, ht_eq⟩)
        · exact ⟨i, le_rfl, by omega, rfl⟩
        · exact ⟨t, by omega, ht2, ht_eq⟩
      · rintro ⟨t, ht1, ht2, ht_eq⟩
        rcases eq_or_lt_of_le ht1 with rfl | hti
        · exact Or.inl ht_eq.symm
        · exact Or.inr ⟨t, by omega, ht2, ht_eq⟩

private lemma exists_hamiltonian_path_between_of_ore_aux
    (H : Finset α) (_hH3 : 3 ≤ H.card)
    {x y : α} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    ∀ n : ℕ, ∀ (G : SimpleGraph α) [DecidableRel G.Adj],
      (H.offDiag.filter fun pr => ¬ G.Adj pr.1 pr.2).card = n →
      (∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v →
        H.card + 1 ≤ (G.neighborFinset u ∩ H).card + (G.neighborFinset v ∩ H).card) →
      ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = H.card ∧ ∀ z ∈ q.support, z ∈ H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hcard hore
    classical
    by_cases hn0 : n = 0
    · have hcl : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := fun u hu v hv huv => by
        by_contra hnadj
        have hmem : (u, v) ∈ H.offDiag.filter fun pr => ¬ G.Adj pr.1 pr.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hnadj⟩
        have hpos := Finset.card_pos.mpr ⟨(u, v), hmem⟩
        omega
      exact exists_path_in_clique_between G hcl hx hy hxy
    · have hpos : 0 < (H.offDiag.filter fun pr => ¬ G.Adj pr.1 pr.2).card := by omega
      obtain ⟨pr, hpr⟩ := Finset.card_pos.mp hpos
      have hpr_off := (Finset.mem_filter.mp hpr).1
      have hpr_nadj : ¬ G.Adj pr.1 pr.2 := (Finset.mem_filter.mp hpr).2
      obtain ⟨huH, hvH, huv⟩ := Finset.mem_offDiag.mp hpr_off
      let u := pr.1
      let v := pr.2
      let G' : SimpleGraph α :=
        { Adj := fun a b => G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
          symm := ⟨fun a b hab => by
            rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hab.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun a ha => by
            rcases ha with ha | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
            · exact G.loopless.irrefl a ha
            · exact huv heq
            · exact huv heq.symm⟩ }
      let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
      have hG_to_G' : ∀ a b : α, G.Adj a b → G'.Adj a b := fun _ _ hab => Or.inl hab
      have hmiss_sub : (H.offDiag.filter fun p₀ => ¬ G'.Adj p₀.1 p₀.2) ⊂
          (H.offDiag.filter fun p₀ => ¬ G.Adj p₀.1 p₀.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, v), hpr, fun hm => ?_⟩
          exact (Finset.mem_filter.mp hm).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · intro p₀ hp₀
          have hf := Finset.mem_filter.mp hp₀
          exact Finset.mem_filter.mpr ⟨hf.1, fun hadj => hf.2 (hG_to_G' _ _ hadj)⟩
      have hlt_n : (H.offDiag.filter fun p₀ => ¬ G'.Adj p₀.1 p₀.2).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hmiss_sub
      have hore' : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ¬ G'.Adj a b →
          H.card + 1 ≤ (G'.neighborFinset a ∩ H).card + (G'.neighborFinset b ∩ H).card := by
        intro a ha b hb hab hnadj'
        have hnadj : ¬ G.Adj a b := fun h0 => hnadj' (hG_to_G' _ _ h0)
        have hsub_a : G.neighborFinset a ∩ H ⊆ G'.neighborFinset a ∩ H := fun w hw => by
          have hm := Finset.mem_inter.mp hw
          exact Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset a w).mpr
            (hG_to_G' _ _ ((G.mem_neighborFinset a w).mp hm.1)), hm.2⟩
        have hsub_b : G.neighborFinset b ∩ H ⊆ G'.neighborFinset b ∩ H := fun w hw => by
          have hm := Finset.mem_inter.mp hw
          exact Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset b w).mpr
            (hG_to_G' _ _ ((G.mem_neighborFinset b w).mp hm.1)), hm.2⟩
        have hca := Finset.card_le_card hsub_a
        have hcb := Finset.card_le_card hsub_b
        have hbase := hore a ha b hb hab hnadj
        omega
      obtain ⟨q, hq_path, hq_len, hq_supp⟩ := ih _ hlt_n G' rfl hore'
      by_cases hall : ∀ t : ℕ, t < q.length → G.Adj (q.getVert t) (q.getVert (t + 1))
      · obtain ⟨w, hw_path, hw_len, hw_supp⟩ :=
          walk_subpath_lift q.length hq_path 0 q.length (by simp) (Nat.zero_le _) le_rfl
            (fun t _ ht => hall t ht)
        have hw_supp_H : ∀ z ∈ w.support, z ∈ H := fun z hz => by
          obtain ⟨t, _, ht_le, rfl⟩ := (hw_supp z).mp hz
          exact hq_supp _ (Walk.getVert_mem_support q t)
        have h0 : q.getVert 0 = x := Walk.getVert_zero q
        have hL : q.getVert q.length = y := Walk.getVert_length q
        exact ⟨w.copy h0 hL, by simpa using hw_path, by simp [hw_len, hq_len],
          fun z hz => hw_supp_H z (by simpa using hz)⟩
      · push Not at hall
        obtain ⟨r, hr_lt, hnr⟩ := hall
        let L := q.length
        let u' := q.getVert r
        let v' := q.getVert (r + 1)
        have hu'H : u' ∈ H := hq_supp u' (Walk.getVert_mem_support q r)
        have hv'H : v' ∈ H := hq_supp v' (Walk.getVert_mem_support q (r + 1))
        have hu'v'_ne : u' ≠ v' := fun heq => by
          have := getVert_inj_of_isPath hq_path (by omega : r ≤ q.length) (by omega : r + 1 ≤ q.length) heq
          omega
        have hadj'_uv : G'.Adj u' v' := q.adj_getVert_succ (i := r) hr_lt
        have huv_pair : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := by
          rcases hadj'_uv with hbad | h1 | h2
          · exact absurd hbad hnr
          · exact Or.inl h1
          · exact Or.inr h2
        have h_other_adj : ∀ t : ℕ, t < L → t ≠ r → G.Adj (q.getVert t) (q.getVert (t + 1)) := by
          intro t ht_lt htr
          by_contra hnt
          have hadj'_t : G'.Adj (q.getVert t) (q.getVert (t + 1)) := q.adj_getVert_succ (i := t) ht_lt
          have ht_pair : (q.getVert t = u ∧ q.getVert (t + 1) = v) ∨
              (q.getVert t = v ∧ q.getVert (t + 1) = u) := by
            rcases hadj'_t with hbad | h1 | h2
            · exact absurd hbad hnt
            · exact Or.inl h1
            · exact Or.inr h2
          rcases huv_pair with ⟨hu'u, hv'v⟩ | ⟨hu'v, hv'u⟩ <;>
            rcases ht_pair with ⟨htu, htv⟩ | ⟨htv, htu⟩
          · have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r ≤ L) (htu.trans hu'u.symm)
            exact htr this
          · have h1 := getVert_inj_of_isPath hq_path (by omega : t + 1 ≤ L) (by omega : r ≤ L) (htu.trans hu'u.symm)
            have h2 := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r + 1 ≤ L) (htv.trans hv'v.symm)
            omega
          · have h1 := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r + 1 ≤ L) (htu.trans hv'u.symm)
            have h2 := getVert_inj_of_isPath hq_path (by omega : t + 1 ≤ L) (by omega : r ≤ L) (htv.trans hu'v.symm)
            omega
          · have h1 := getVert_inj_of_isPath hq_path (by omega : t + 1 ≤ L) (by omega : r + 1 ≤ L)
              (htu.trans hv'u.symm)
            exact htr (by omega)
        -- Every vertex of H is `q.getVert t` for a unique `t ≤ L`
        have h_supp_eq_H : q.support.toFinset = H := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => hq_supp z (List.mem_toFinset.mp hz)) ?_
          rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support]
          omega
        have h_mem_H_getVert : ∀ w ∈ H, ∃ t ≤ L, q.getVert t = w := fun w hw => by
          rw [← h_supp_eq_H, List.mem_toFinset] at hw
          obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
          exact ⟨t, ht_le, ht_eq⟩
        let A_L := (Finset.range r).filter fun i => G.Adj u' (q.getVert i)
        let B_L := (Finset.range r).filter fun i => G.Adj v' (q.getVert (i + 1))
        let A_R := (Finset.Ico (r + 1) L).filter fun j => G.Adj u' (q.getVert j)
        let B_R := (Finset.Ico (r + 1) L).filter fun j => G.Adj v' (q.getVert (j + 1))
        have hdeg_u' : (G.neighborFinset u' ∩ H).card ≤ A_L.card + A_R.card + 1 := by
          have hinj_set : G.neighborFinset u' ∩ H ⊆
              insert (q.getVert L) ((A_L ∪ A_R).image fun t => q.getVert t) := by
            intro w hw
            have hm := Finset.mem_inter.mp hw
            have hu'w : G.Adj u' w := (G.mem_neighborFinset u' w).mp hm.1
            obtain ⟨t, ht_le, rfl⟩ := h_mem_H_getVert w hm.2
            have htr : t ≠ r := fun heq => by subst heq; exact G.loopless.irrefl _ hu'w
            have htr1 : t ≠ r + 1 := fun heq => hnr (heq ▸ hu'w)
            by_cases htL : t = L
            · subst htL; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, ?_, rfl⟩)
              rcases lt_or_gt_of_ne htr with hlt | hgt
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hu'w⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu'w⟩)
          have hc1 := (Finset.card_le_card hinj_set).trans (Finset.card_insert_le _ _)
          have hc2 := (Finset.card_image_le (f := fun t => q.getVert t) (s := A_L ∪ A_R)).trans
            (Finset.card_union_le A_L A_R)
          omega
        have hdeg_v' : (G.neighborFinset v' ∩ H).card ≤ B_L.card + B_R.card + 1 := by
          have hinj_set : G.neighborFinset v' ∩ H ⊆
              insert (q.getVert 0) (((B_L ∪ B_R).image fun t => q.getVert (t + 1))) := by
            intro w hw
            have hm := Finset.mem_inter.mp hw
            have hv'w : G.Adj v' w := (G.mem_neighborFinset v' w).mp hm.1
            obtain ⟨t, ht_le, rfl⟩ := h_mem_H_getVert w hm.2
            have htr : t ≠ r := fun heq => by subst heq; exact hnr hv'w.symm
            have htr1 : t ≠ r + 1 := fun heq => by subst heq; exact G.loopless.irrefl _ hv'w
            by_cases ht0 : t = 0
            · subst ht0; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t - 1, ?_, by
                rw [show t - 1 + 1 = t by omega]⟩)
              have hv'w' : G.Adj v' (q.getVert ((t - 1) + 1)) := by
                rw [show t - 1 + 1 = t by omega]; exact hv'w
              rcases lt_or_gt_of_ne htr with hlt | hgt
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv'w'⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hv'w'⟩)
          have hc1 := (Finset.card_le_card hinj_set).trans (Finset.card_insert_le _ _)
          have hc2 := (Finset.card_image_le (f := fun t => q.getVert (t + 1)) (s := B_L ∪ B_R)).trans
            (Finset.card_union_le B_L B_R)
          omega
        have hore_uv := hore u' hu'H v' hv'H hu'v'_ne hnr
        have h_inter_nonempty : (A_L ∩ B_L).Nonempty ∨ (A_R ∩ B_R).Nonempty := by
          by_contra hnone
          rw [not_or] at hnone
          have hdisj_L : Disjoint A_L B_L :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone.1)
          have hdisj_R : Disjoint A_R B_R :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone.2)
          have hL_le : A_L.card + B_L.card ≤ r := by
            rw [← Finset.card_union_of_disjoint hdisj_L]
            exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))).trans (by rw [Finset.card_range])
          have hR_le : A_R.card + B_R.card ≤ L - (r + 1) := by
            rw [← Finset.card_union_of_disjoint hdisj_R]
            exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))).trans (by rw [Nat.card_Ico])
          omega
        rcases h_inter_nonempty with ⟨i, hi⟩ | ⟨j, hj⟩
        · have hiA := (Finset.mem_inter.mp hi).1
          have hiB := (Finset.mem_inter.mp hi).2
          have hir : i < r := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
          have hui : G.Adj u' (q.getVert i) := (Finset.mem_filter.mp hiA).2
          have hvi1 : G.Adj v' (q.getVert (i + 1)) := (Finset.mem_filter.mp hiB).2
          obtain ⟨q₁, hq₁_p, hq₁_len, hq₁_s⟩ :=
            walk_subpath_lift i hq_path 0 i (by simp) (Nat.zero_le _) (by omega)
              (fun t _ ht => h_other_adj t (by omega) (by omega))
          obtain ⟨q₂, hq₂_p, hq₂_len, hq₂_s⟩ :=
            walk_subpath_lift (r - (i + 1)) hq_path (i + 1) r rfl (by omega) (by omega)
              (fun t _ ht => h_other_adj t (by omega) (by omega))
          obtain ⟨q₃, hq₃_p, hq₃_len, hq₃_s⟩ :=
            walk_subpath_lift (L - (r + 1)) hq_path (r + 1) L rfl (by omega) le_rfl
              (fun t ht1 ht2 => h_other_adj t ht2 (by omega))
          have hq₂r_p : q₂.reverse.IsPath := hq₂_p.reverse
          have hq₂r_s : ∀ z, z ∈ q₂.reverse.support ↔ ∃ t, i + 1 ≤ t ∧ t ≤ r ∧ q.getVert t = z :=
            fun z => by rw [Walk.support_reverse, List.mem_reverse, hq₂_s]
          have h_nmem_q3 : q.getVert (i + 1) ∉ q₃.support := fun hm => by
            obtain ⟨t, ht1, ht2, ht_eq⟩ := (hq₃_s _).mp hm
            have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : i + 1 ≤ L) ht_eq
            omega
          let s₂₃ : G.Walk (q.getVert (i + 1)) (q.getVert L) := Walk.cons hvi1.symm q₃
          have hs₂₃_p : s₂₃.IsPath := Walk.IsPath.cons hq₃_p h_nmem_q3
          have hs₂₃_s : ∀ z, z ∈ s₂₃.support ↔
              z = q.getVert (i + 1) ∨ ∃ t, r + 1 ≤ t ∧ t ≤ L ∧ q.getVert t = z := by
            intro z
            rw [Walk.support_cons, List.mem_cons, hq₃_s z]
          have hdisj_23 : ∀ z ∈ q₂.reverse.support, z ∈ s₂₃.support → z = q.getVert (i + 1) := by
            intro z hz1 hz2
            obtain ⟨t₁, ht1a, ht1b, rfl⟩ := (hq₂r_s z).mp hz1
            rcases (hs₂₃_s (q.getVert t₁)).mp hz2 with heq | ⟨t₂, ht2a, ht2b, ht2_eq⟩
            · exact heq
            · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
              omega
          obtain ⟨hs₁₂₃_p, hs₁₂₃_s⟩ := append_isPath_of_disjoint' hq₂r_p hs₂₃_p hdisj_23
          let s₁₂₃ := q₂.reverse.append s₂₃
          have h_nmem_s123 : q.getVert i ∉ s₁₂₃.support := fun hm => by
            rcases (hs₁₂₃_s _).mp hm with h2 | h23
            · obtain ⟨t, ht1, ht2, ht_eq⟩ := (hq₂r_s _).mp h2
              have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : i ≤ L) ht_eq
              omega
            · rcases (hs₂₃_s _).mp h23 with heq | ⟨t, ht1, ht2, ht_eq⟩
              · have := getVert_inj_of_isPath hq_path (by omega : i ≤ L) (by omega : i + 1 ≤ L) heq
                omega
              · have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : i ≤ L) ht_eq
                omega
          let s₀ : G.Walk (q.getVert i) (q.getVert L) := Walk.cons hui.symm s₁₂₃
          have hs₀_p : s₀.IsPath := Walk.IsPath.cons hs₁₂₃_p h_nmem_s123
          have hdisj_0 : ∀ z ∈ q₁.support, z ∈ s₀.support → z = q.getVert i := by
            intro z hz1 hz0
            obtain ⟨t₁, _, ht1b, rfl⟩ := (hq₁_s z).mp hz1
            rw [Walk.support_cons, List.mem_cons] at hz0
            rcases hz0 with heq | hs123
            · exact heq
            · rcases (hs₁₂₃_s _).mp hs123 with h2 | h23
              · obtain ⟨t₂, ht2a, ht2b, ht2_eq⟩ := (hq₂r_s _).mp h2
                have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
                omega
              · rcases (hs₂₃_s _).mp h23 with heq | ⟨t₂, ht2a, ht2b, ht2_eq⟩
                · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : i + 1 ≤ L) heq
                  omega
                · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
                  omega
          obtain ⟨hs_all_p, hs_all_s⟩ := append_isPath_of_disjoint' hq₁_p hs₀_p hdisj_0
          let s_all := q₁.append s₀
          have hs_all_len : s_all.length = L := by
            simp only [s_all, s₀, s₁₂₃, s₂₃, Walk.length_append, Walk.length_cons, Walk.length_reverse,
              hq₁_len, hq₂_len, hq₃_len]
            omega
          have hs_all_supp : ∀ z ∈ s_all.support, z ∈ H := fun z hz => by
            rcases (hs_all_s z).mp hz with h1 | h0
            · obtain ⟨t, _, ht_le, rfl⟩ := (hq₁_s z).mp h1
              exact hq_supp _ (Walk.getVert_mem_support q t)
            · rw [Walk.support_cons, List.mem_cons] at h0
              rcases h0 with rfl | h123
              · exact hq_supp _ (Walk.getVert_mem_support q i)
              · rcases (hs₁₂₃_s z).mp h123 with h2 | h23
                · obtain ⟨t, _, ht_le, rfl⟩ := (hq₂r_s z).mp h2
                  exact hq_supp _ (Walk.getVert_mem_support q t)
                · rcases (hs₂₃_s z).mp h23 with rfl | h3
                  · exact hq_supp _ (Walk.getVert_mem_support q (i + 1))
                  · obtain ⟨t, _, ht_le, rfl⟩ := h3
                    exact hq_supp _ (Walk.getVert_mem_support q t)
          have h0_eq : q.getVert 0 = x := Walk.getVert_zero q
          have hL_eq : q.getVert L = y := Walk.getVert_length q
          exact ⟨s_all.copy h0_eq hL_eq, by simpa using hs_all_p,
            by simp [hs_all_len]; exact hq_len,
            fun z hz => hs_all_supp z (by simpa using hz)⟩
        · have hjA := (Finset.mem_inter.mp hj).1
          have hjB := (Finset.mem_inter.mp hj).2
          have hj_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hjA).1
          have huj : G.Adj u' (q.getVert j) := (Finset.mem_filter.mp hjA).2
          have hvj1 : G.Adj v' (q.getVert (j + 1)) := (Finset.mem_filter.mp hjB).2
          have hj_gt : r + 1 < j := by
            rcases eq_or_lt_of_le hj_ico.1 with heq | hlt
            · exfalso; exact hnr (heq ▸ huj)
            · exact hlt
          obtain ⟨q₁, hq₁_p, hq₁_len, hq₁_s⟩ :=
            walk_subpath_lift r hq_path 0 r (by simp) (Nat.zero_le _) (by omega)
              (fun t _ ht => h_other_adj t (by omega) (by omega))
          obtain ⟨q₂, hq₂_p, hq₂_len, hq₂_s⟩ :=
            walk_subpath_lift (j - (r + 1)) hq_path (r + 1) j rfl (by omega) (by omega)
              (fun t ht1 ht2 => h_other_adj t (by omega) (by omega))
          obtain ⟨q₃, hq₃_p, hq₃_len, hq₃_s⟩ :=
            walk_subpath_lift (L - (j + 1)) hq_path (j + 1) L rfl (by omega) le_rfl
              (fun t ht1 ht2 => h_other_adj t ht2 (by omega))
          have hq₂r_p : q₂.reverse.IsPath := hq₂_p.reverse
          have hq₂r_s : ∀ z, z ∈ q₂.reverse.support ↔ ∃ t, r + 1 ≤ t ∧ t ≤ j ∧ q.getVert t = z :=
            fun z => by rw [Walk.support_reverse, List.mem_reverse, hq₂_s]
          have h_nmem_q3 : v' ∉ q₃.support := fun hm => by
            obtain ⟨t, ht1, ht2, ht_eq⟩ := (hq₃_s _).mp hm
            have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r + 1 ≤ L) ht_eq
            omega
          let s₂₃ : G.Walk v' (q.getVert L) := Walk.cons hvj1 q₃
          have hs₂₃_p : s₂₃.IsPath := Walk.IsPath.cons hq₃_p h_nmem_q3
          have hs₂₃_s : ∀ z, z ∈ s₂₃.support ↔
              z = v' ∨ ∃ t, j + 1 ≤ t ∧ t ≤ L ∧ q.getVert t = z := by
            intro z
            rw [Walk.support_cons, List.mem_cons, hq₃_s z]
          have hdisj_23 : ∀ z ∈ q₂.reverse.support, z ∈ s₂₃.support → z = v' := by
            intro z hz1 hz2
            obtain ⟨t₁, ht1a, ht1b, rfl⟩ := (hq₂r_s z).mp hz1
            rcases (hs₂₃_s (q.getVert t₁)).mp hz2 with heq | ⟨t₂, ht2a, ht2b, ht2_eq⟩
            · exact heq
            · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
              omega
          obtain ⟨hs₁₂₃_p, hs₁₂₃_s⟩ := append_isPath_of_disjoint' hq₂r_p hs₂₃_p hdisj_23
          let s₁₂₃ := q₂.reverse.append s₂₃
          have h_nmem_s123 : u' ∉ s₁₂₃.support := fun hm => by
            rcases (hs₁₂₃_s _).mp hm with h2 | h23
            · obtain ⟨t, ht1, ht2, ht_eq⟩ := (hq₂r_s _).mp h2
              have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r ≤ L) ht_eq
              omega
            · rcases (hs₂₃_s _).mp h23 with heq | ⟨t, ht1, ht2, ht_eq⟩
              · exact hu'v'_ne heq
              · have := getVert_inj_of_isPath hq_path (by omega : t ≤ L) (by omega : r ≤ L) ht_eq
                omega
          let s₀ : G.Walk u' (q.getVert L) := Walk.cons huj s₁₂₃
          have hs₀_p : s₀.IsPath := Walk.IsPath.cons hs₁₂₃_p h_nmem_s123
          have hdisj_0 : ∀ z ∈ q₁.support, z ∈ s₀.support → z = u' := by
            intro z hz1 hz0
            obtain ⟨t₁, _, ht1b, rfl⟩ := (hq₁_s z).mp hz1
            rw [Walk.support_cons, List.mem_cons] at hz0
            rcases hz0 with heq | hs123
            · exact heq
            · rcases (hs₁₂₃_s _).mp hs123 with h2 | h23
              · obtain ⟨t₂, ht2a, ht2b, ht2_eq⟩ := (hq₂r_s _).mp h2
                have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
                omega
              · rcases (hs₂₃_s _).mp h23 with heq | ⟨t₂, ht2a, ht2b, ht2_eq⟩
                · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : r + 1 ≤ L) heq
                  omega
                · have := getVert_inj_of_isPath hq_path (by omega : t₁ ≤ L) (by omega : t₂ ≤ L) ht2_eq.symm
                  omega
          obtain ⟨hs_all_p, hs_all_s⟩ := append_isPath_of_disjoint' hq₁_p hs₀_p hdisj_0
          let s_all := q₁.append s₀
          have hs_all_len : s_all.length = L := by
            simp only [s_all, s₀, s₁₂₃, s₂₃, Walk.length_append, Walk.length_cons, Walk.length_reverse,
              hq₁_len, hq₂_len, hq₃_len]
            omega
          have hs_all_supp : ∀ z ∈ s_all.support, z ∈ H := fun z hz => by
            rcases (hs_all_s z).mp hz with h1 | h0
            · obtain ⟨t, _, ht_le, rfl⟩ := (hq₁_s z).mp h1
              exact hq_supp _ (Walk.getVert_mem_support q t)
            · rw [Walk.support_cons, List.mem_cons] at h0
              rcases h0 with rfl | h123
              · exact hq_supp _ (Walk.getVert_mem_support q r)
              · rcases (hs₁₂₃_s z).mp h123 with h2 | h23
                · obtain ⟨t, _, ht_le, rfl⟩ := (hq₂r_s z).mp h2
                  exact hq_supp _ (Walk.getVert_mem_support q t)
                · rcases (hs₂₃_s z).mp h23 with rfl | h3
                  · exact hq_supp _ (Walk.getVert_mem_support q (r + 1))
                  · obtain ⟨t, _, ht_le, rfl⟩ := h3
                    exact hq_supp _ (Walk.getVert_mem_support q t)
          have h0_eq : q.getVert 0 = x := Walk.getVert_zero q
          have hL_eq : q.getVert L = y := Walk.getVert_length q
          exact ⟨s_all.copy h0_eq hL_eq, by simpa using hs_all_p,
            by simp [hs_all_len]; exact hq_len,
            fun z hz => hs_all_supp z (by simpa using hz)⟩

/-- **Ore's Hamiltonian-Connectedness Theorem**:
If `H : Finset α` has cardinality `≥ 3` and every pair of distinct non-adjacent vertices `u, v ∈ H`
satisfies `|(N(u) ∩ H)| + |(N(v) ∩ H)| ≥ |H| + 1`, then every pair `x ≠ y ∈ H` is joined by a
simple path inside `H` of length `|H| - 1` (visiting every vertex of `H`). -/
theorem exists_hamiltonian_path_between_of_ore
    (G : SimpleGraph α) [DecidableRel G.Adj] {H : Finset α}
    (hH3 : 3 ≤ H.card)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v →
      H.card + 1 ≤ (G.neighborFinset u ∩ H).card + (G.neighborFinset v ∩ H).card)
    {x y : α} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = H.card ∧ ∀ z ∈ q.support, z ∈ H :=
  exists_hamiltonian_path_between_of_ore_aux H hH3 hx hy hxy _ G rfl hore

/-- **All-`σ` Elimination of Ore-Hamiltonian-Connected Components (`|H| ≥ σ(G) + 1`)**:
In any nontrivial connected WOWII 189 graph with `2 ≤ σ(G)`, no longest path can admit a
complement component `H` of size `σ(G) + 1 ≤ |H|` satisfying Ore's Hamiltonian-connectedness
degree-sum condition inside `H`, `2 ≤ |N_p(H)|`, and distinct attachments avoiding a unique
shared neighbor in `H`. -/
theorem not_complComp_of_ore_and_card_ge_sigma_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : 2 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_ge : secondSmallestDegree G + 1 ≤ (complComp G p w₀).card)
    (hore : ∀ u ∈ complComp G p w₀, ∀ v ∈ complComp G p w₀, u ≠ v → ¬ G.Adj u v →
      (complComp G p w₀).card + 1 ≤
        (G.neighborFinset u ∩ complComp G p w₀).card +
        (G.neighborFinset v ∩ complComp G p w₀).card)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    (hdistinct : ∀ x ∈ attachSet G p (complComp G p w₀),
      ∀ y ∈ attachSet G p (complComp G p w₀), x ≠ y →
      ∃ u ∈ complComp G p w₀, ∃ v ∈ complComp G p w₀, u ≠ v ∧ G.Adj u x ∧ G.Adj v y) :
    False := by
  let H := complComp G p w₀
  have hH3 : 3 ≤ H.card := by dsimp only [H]; omega
  refine not_complComp_of_path_len_ge_sigma G hG hσ hmax hp hlen hw₀ hA2 ?_ ?_
  · intro x hx
    obtain ⟨_, u, huH, hux⟩ := mem_attachSet.mp hx
    have her_pos : 0 < (H.erase u).card := by
      rw [Finset.card_erase_of_mem huH]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
    obtain ⟨hvu, hvH⟩ := Finset.mem_erase.mp hv
    obtain ⟨q, hq_p, hq_len, hq_s⟩ :=
      exists_hamiltonian_path_between_of_ore G hH3 hore huH hvH hvu.symm
    refine ⟨u, huH, hux, v, hvH, q, hq_p, ?_, hq_s⟩
    dsimp only [H] at hq_len hH_ge
    omega
  · intro x hx y hy hxy
    obtain ⟨u, huH, v, hvH, huv, hux, hvy⟩ := hdistinct x hx y hy hxy
    obtain ⟨q, hq_p, hq_len, hq_s⟩ :=
      exists_hamiltonian_path_between_of_ore G hH3 hore huH hvH huv
    refine ⟨u, huH, v, hvH, hux, hvy, q, hq_p, ?_, hq_s⟩
    dsimp only [H] at hq_len hH_ge
    omega

end CliqueCompElim

end Wowii189
