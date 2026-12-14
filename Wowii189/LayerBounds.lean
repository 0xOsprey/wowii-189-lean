module

public import Wowii189.ComponentBounds

/-!
# Universal BFS Layer Bounds and Non-Singleton Component Rigidity

Proves universal all-$\sigma$ structural theorems on BFS distance layers and
non-singleton outside components $H = \mathrm{complComp}\ G\ p\ w_0$, together
with complete elimination of $|V(H)| = 3$ at $\sigma(G) = 4$:

1. `distLayer`, `card_distLayer_ge_two_of_next_nonempty`, and
   `ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one`: in any $2$-connected
   WOWII 189 graph, $|N_2(u)| \ge \sigma(G) - 1$ implies $\operatorname{ecc}(u) \le 4$.
2. `degP_le_sigma_sub_two_of_complComp` and `not_star_complComp`: in any $2$-connected
   WOWII 189 graph ($\sigma \ge 3$), every vertex $u$ of a component $H$ of size $\ge 2$
   satisfies $d_P(u) \le \sigma(G) - 2$, and no component of size $\ge 3$ can be a star
   or broken star.
3. `min_complComp_rigidity` and `complComp_card_ne_three_of_sigma_eq_four`: exact
   rigidity when $2|V(H)| = \sigma(G) + 2$, and elimination of $|V(H)| = 3$ at $\sigma(G) = 4$.
4. `L3_path_cover_of_complComp`: every non-attachment path vertex at distance $3$ from
   $u \in H$ lies in $N_2(x)$ for some $x \in N_P(u)$ or some $x \in H$ adjacent to $u$
   with a witness in $A \cap N_2(u)$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section LayerBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Distance Layers & 2-Connected Eccentricity Bound -/

/-- The BFS distance sphere `L_k(u) = {v : dist(u, v) = k}`. -/
noncomputable def distLayer (G : SimpleGraph α) (u : α) (k : ℕ) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => G.dist u v = k

omit [DecidableEq α] in
theorem mem_distLayer {G : SimpleGraph α} {u v : α} {k : ℕ} :
    v ∈ distLayer G u k ↔ G.dist u v = k := by
  classical
  simp [distLayer]

omit [Fintype α] [DecidableEq α] in
private lemma induce_walk_to_graph {G : SimpleGraph α} {S : Set α} :
    ∀ {u v : {x : α // x ∈ S}}, (G.induce S).Walk u v →
      ∃ q : G.Walk u.1 v.1, ∀ z ∈ q.support, z ∈ S
  | u, _, .nil => ⟨.nil, fun z hz => by
      have : z = u.1 := by simpa using hz
      exact this ▸ u.2⟩
  | u, _, .cons hadj q₀ => by
      obtain ⟨q', hq'⟩ := induce_walk_to_graph q₀
      exact ⟨.cons hadj q', fun z hz => by
        rcases List.mem_cons.mp hz with hz_eq | hz'
        · exact hz_eq ▸ u.2
        · exact hq' z hz'⟩

omit [Fintype α] [DecidableEq α] in
private lemma exists_getVert_dist_eq_on_walk_aux {G : SimpleGraph α} (h : G.Connected)
    (u₀ : α) : ∀ {u v : α} (q : G.Walk u v) (k : ℕ),
    G.dist u₀ u ≤ k → k ≤ G.dist u₀ v →
    ∃ t ≤ q.length, G.dist u₀ (q.getVert t) = k
  | u, _, .nil, k, h1, h2 => ⟨0, le_rfl, by simp; omega⟩
  | u, v, .cons (v := x) hux q', k, h1, h2 => by
      by_cases hk : k = G.dist u₀ u
      · exact ⟨0, Nat.zero_le _, by simpa using hk.symm⟩
      · have hle1 : G.dist u x ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hux .nil)
        have htri : G.dist u₀ x ≤ G.dist u₀ u + G.dist u x := h.dist_triangle
        have h1' : G.dist u₀ x ≤ k := by omega
        obtain ⟨t', ht'_le, ht'_eq⟩ := exists_getVert_dist_eq_on_walk_aux h u₀ q' k h1' h2
        refine ⟨t' + 1, by simp [ht'_le], ?_⟩
        simpa [Walk.getVert_cons] using ht'_eq

omit [Fintype α] [DecidableEq α] in
private lemma exists_getVert_dist_eq_on_walk {G : SimpleGraph α} (h : G.Connected)
    {u v : α} (q : G.Walk u v) (k : ℕ) (hk : k ≤ G.dist u v) :
    ∃ t ≤ q.length, G.dist u (q.getVert t) = k :=
  exists_getVert_dist_eq_on_walk_aux h u q k (by simp) hk

/-- In a `2`-connected graph, if layer `k + 1` around `u` is nonempty (`k ≥ 1`), then
layer `k` contains at least `2` vertices. -/
theorem card_distLayer_ge_two_of_next_nonempty [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {u : α} {k : ℕ} (hk : 1 ≤ k) (hnext : ∃ v : α, G.dist u v = k + 1) :
    2 ≤ (distLayer G u k).card := by
  classical
  obtain ⟨v, hv⟩ := hnext
  obtain ⟨q₁, hq₁⟩ := h.exists_walk_length_eq_dist u v
  let w₁ := q₁.getVert k
  have hw₁_dist : G.dist u w₁ = k := dist_getVert_of_shortest hq₁ (by omega)
  have hu_ne : u ≠ w₁ := by
    intro heq
    rw [← heq, SimpleGraph.dist_self] at hw₁_dist
    omega
  have hv_ne : v ≠ w₁ := by
    intro heq
    rw [← heq, hv] at hw₁_dist
    omega
  obtain ⟨q_ind⟩ := (h2conn w₁).preconnected ⟨u, hu_ne⟩ ⟨v, hv_ne⟩
  obtain ⟨q₂, hq₂_avoid⟩ := induce_walk_to_graph q_ind
  obtain ⟨t, _, ht_dist⟩ := exists_getVert_dist_eq_on_walk h q₂ k (by simp [hv])
  let w₂ := q₂.getVert t
  have hw₂_ne : w₂ ≠ w₁ := hq₂_avoid w₂ (Walk.getVert_mem_support q₂ t)
  have hsub : ({w₁, w₂} : Finset α) ⊆ distLayer G u k := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz1 | hz'
    · rw [hz1]; exact mem_distLayer.mpr hw₁_dist
    · rw [Finset.mem_singleton.mp hz']; exact mem_distLayer.mpr ht_dist
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair hw₂_ne.symm] at hc

/-- In a `2`-connected WOWII 189 graph, if `|N_2(u)| ≥ σ(G) - 1`, then every vertex
lies at distance at most `4` from `u`. -/
theorem ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {u : α} (hN2 : secondSmallestDegree G - 1 ≤ (secondNeighbors G u).card) (v : α) :
    G.dist u v ≤ 4 := by
  classical
  by_contra hgt
  have h5 : 5 ≤ G.dist u v := by omega
  obtain ⟨q, _⟩ := h.exists_walk_length_eq_dist u v
  obtain ⟨t, _, ht_dist⟩ := exists_getVert_dist_eq_on_walk h q 5 h5
  have hge2 := card_distLayer_ge_two_of_next_nonempty G h h2conn (k := 4) (by omega)
    ⟨q.getVert t, ht_dist⟩
  have h4_eq : distLayer G u 4 = fourthNeighbors G u := by
    ext z
    simp [mem_distLayer, mem_fourthNeighbors]
  have hle := card_secondNeighbors_add_fourthNeighbors_le_sigma G h hσ u
  rw [h4_eq] at hge2
  omega

/-! ## Section 2: Universal Attachment Degree Bound and No-Star Component Theorem -/

/-- Every vertex `u` of a non-singleton outside component `H` in a `2`-connected
WOWII 189 graph (`3 ≤ σ(G)`) has strictly fewer than `σ(G) - 1` neighbors on `P`. -/
theorem degP_le_sigma_sub_two_of_complComp [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH2 : 2 ≤ (complComp G p w₀).card)
    {u : α} (hu : u ∈ complComp G p w₀) :
    (pathNbrs G p u).card + 2 ≤ secondSmallestDegree G := by
  classical
  by_contra hge
  let H := complComp G p w₀
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj u (p.getVert i)
  have hI_card : I.card = (pathNbrs G p u).card := card_pathNbrs_eq_filter_index hp u
  have hI_ge : secondSmallestDegree G - 1 ≤ I.card := by omega
  have hI_pos : 0 < I.card := by omega
  have hI_ne : I.Nonempty := Finset.card_pos.mp hI_pos
  have hP_ne : (pathNbrs G p u).Nonempty := Finset.card_pos.mp (by omega)
  let B := (secondNeighbors G u).filter fun v => v ∈ p.support ∧ v ∉ attachSet G p H
  have hB_ge : (pathNbrs G p u).card + 1 ≤ B.card :=
    card_secondNeighbors_on_path_nonAttach_ge_deg_add_one hmax hp hlen hu hP_ne
  have hB_sub : B ⊆ secondNeighbors G u := Finset.filter_subset _ _
  have hN2_le := card_secondNeighbors_le_sigma G h hσ u
  have hB_le : B.card ≤ secondSmallestDegree G := (Finset.card_le_card hB_sub).trans hN2_le
  have hB_eq : B = secondNeighbors G u :=
    Finset.eq_of_subset_of_card_le hB_sub (by omega)
  have hI_eq : I.card = secondSmallestDegree G - 1 := by omega
  have hB_card : B.card = I.card + 1 := by omega
  -- Step A: `u` is adjacent to every other vertex in `H`
  have hu_univ : ∀ v ∈ H, v ≠ u → G.Adj u v := by
    intro v hv hvu
    by_contra hnadj
    have hstep : ∀ {x y : α} (q : G.Walk x y), x ∈ H →
        (∀ z ∈ q.support, z ∉ p.support) → (x = u ∨ G.Adj u x) → y ≠ u → ¬ G.Adj u y →
        ∃ z ∈ H, z ∈ secondNeighbors G u := by
      intro x y q
      induction q with
      | nil =>
          intro _ _ hcond hyu hn
          rcases hcond with rfl | hadj
          · exact absurd rfl hyu
          · exact absurd hadj hn
      | @cons x w y hxw q' ih =>
          intro hxH hdisj hcond hyu hn
          have hw_nsupp : w ∉ p.support :=
            hdisj w (Walk.support_cons hxw q' ▸ List.mem_cons_of_mem x q'.start_mem_support)
          have hwH : w ∈ H := complComp_adj_mem hxH hw_nsupp hxw
          have hdisj' : ∀ z ∈ q'.support, z ∉ p.support := fun z hz =>
            hdisj z (Walk.support_cons hxw q' ▸ List.mem_cons_of_mem x hz)
          by_cases hwu : w = u
          · exact ih hwH hdisj' (Or.inl hwu) hyu hn
          · by_cases huw : G.Adj u w
            · exact ih hwH hdisj' (Or.inr huw) hyu hn
            · rcases hcond with rfl | hux
              · exact absurd hxw huw
              · exact ⟨w, hwH, mem_secondNeighbors.mpr ⟨hwu, huw, x, hux, hxw⟩⟩
    obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
    obtain ⟨z, hzH, hz_N2⟩ := hstep q hu hq_disj (Or.inl rfl) hvu hnadj
    rw [← hB_eq] at hz_N2
    exact complComp_disjoint_support hzH (Finset.mem_filter.mp hz_N2).2.1
  -- Step B: `attachSet G p H ⊆ pathNbrs G p u`
  have hAtt_sub : attachSet G p H ⊆ pathNbrs G p u := by
    intro x hx
    obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hx
    by_cases hvu : v = u
    · exact mem_pathNbrs.mpr ⟨hvu ▸ hvx, hx_supp⟩
    · have huv : G.Adj u v := hu_univ v hvH hvu
      by_cases hux : G.Adj u x
      · exact mem_pathNbrs.mpr ⟨hux, hx_supp⟩
      · have hxu : x ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hx_supp)
        have hx_N2 : x ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨hxu, hux, v, huv, hvx⟩
        rw [← hB_eq] at hx_N2
        exact absurd hx (Finset.mem_filter.mp hx_N2).2.2
  -- Step C: every `i ∈ I` has `i + 2 ∈ I` or `2 ≤ i ∧ i - 2 ∈ I`
  have hu_nmem : u ∉ p.support := complComp_disjoint_support hu
  have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hu_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  let predImg := I.image fun i => p.getVert (i - 1)
  let succImg := I.image fun i => p.getVert (i + 1)
  have hpred_card : predImg.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hsucc_card : succImg.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hpred_sub : predImg ⊆ B := by
    intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hi_b := hI_bounds i hiI
    have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i - 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u (p.getVert (i - 1)) := fun hadj => by
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega) hadj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    have hnatt : p.getVert (i - 1) ∉ attachSet G p H := fun hatt => by
      obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hwH
      have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hwx
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpe⟩, hx_supp, hnatt⟩
  have hsucc_sub : succImg ⊆ B := by
    intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hi_b := hI_bounds i hiI
    have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem hi_b.2 hui
    have hpe : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi_b.2
    have hnatt : p.getVert (i + 1) ∉ attachSet G p H := fun hatt => by
      obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hwH
      exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
        hi_b.2 hui hwx
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpe⟩, hx_supp, hnatt⟩
  have hinter_ge : I.card - 1 ≤ (predImg ∩ succImg).card := by
    have hcard_u : (predImg ∪ succImg).card ≤ B.card :=
      Finset.card_le_card (Finset.union_subset hpred_sub hsucc_sub)
    have hinc := Finset.card_union_add_card_inter predImg succImg
    omega
  let Gset := I.filter fun i => i + 2 ∈ I
  have hinter_sub : predImg ∩ succImg ⊆ Gset.image fun i => p.getVert (i + 1) := by
    intro x hx
    obtain ⟨hx_pred, hx_succ⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hx_pred
    obtain ⟨i, hiI, hi_eq⟩ := Finset.mem_image.mp hx_succ
    have hbj := hI_bounds j hjI
    have hbi := hI_bounds i hiI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
    have hj_i2 : j = i + 2 := by omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, hj_i2 ▸ hjI⟩, hi_eq⟩
  have hG_ge : I.card - 1 ≤ Gset.card :=
    hinter_ge.trans ((Finset.card_le_card hinter_sub).trans Finset.card_image_le)
  let imax := I.max' hI_ne
  have himax_mem : imax ∈ I := Finset.max'_mem I hI_ne
  have hG_sub_er : Gset ⊆ I.erase imax := by
    intro i hi
    have hiI := (Finset.mem_filter.mp hi).1
    have hi2I := (Finset.mem_filter.mp hi).2
    have hle := Finset.le_max' I (i + 2) hi2I
    exact Finset.mem_erase.mpr ⟨by omega, hiI⟩
  have hG_eq : Gset = I.erase imax := by
    refine Finset.eq_of_subset_of_card_le hG_sub_er ?_
    rw [Finset.card_erase_of_mem himax_mem]
    exact hG_ge
  have hG_ne : Gset.Nonempty := Finset.card_pos.mp (by omega)
  let mmax := Gset.max' hG_ne
  have hmmax_mem : mmax ∈ Gset := Finset.max'_mem Gset hG_ne
  have hmmax_I : mmax ∈ I := (Finset.mem_filter.mp hmmax_mem).1
  have hmmax2_I : mmax + 2 ∈ I := (Finset.mem_filter.mp hmmax_mem).2
  have hmmax2_eq : mmax + 2 = imax := by
    have hle := Finset.le_max' I (mmax + 2) hmmax2_I
    by_contra hne
    have hm_in_G : mmax + 2 ∈ Gset := by
      rw [hG_eq]
      exact Finset.mem_erase.mpr ⟨hne, hmmax2_I⟩
    have := Finset.le_max' Gset (mmax + 2) hm_in_G
    omega
  have hI_step : ∀ i ∈ I, i + 2 ∈ I ∨ (2 ≤ i ∧ i - 2 ∈ I) := by
    intro i hi
    by_cases him : i = imax
    · refine Or.inr ⟨by omega, ?_⟩
      rw [him, ← hmmax2_eq]
      simpa using hmmax_I
    · have hiG : i ∈ Gset := by rw [hG_eq]; exact Finset.mem_erase.mpr ⟨him, hi⟩
      exact Or.inl (Finset.mem_filter.mp hiG).2
  -- Step D: contradict `longestPath_not_adj_stride_two_*` using a second boundary vertex `v ≠ u`
  obtain ⟨w₁, hw₁_H, w₂, hw₂_H, hw₁₂, ⟨x₁, hx₁_supp, hw₁x₁⟩, ⟨x₂, hx₂_supp, hw₂x₂⟩⟩ :=
    two_boundary_verts_of_two_connected G h h2conn hw₀ hH2
  obtain ⟨v, hvH, hvu, x, hx_supp, hvx⟩ :
      ∃ v ∈ H, v ≠ u ∧ ∃ x ∈ p.support, G.Adj v x := by
    by_cases h1 : w₁ = u
    · exact ⟨w₂, hw₂_H, h1 ▸ hw₁₂.symm, x₂, hx₂_supp, hw₂x₂⟩
    · exact ⟨w₁, hw₁_H, h1, x₁, hx₁_supp, hw₁x₁⟩
  have hx_att : x ∈ attachSet G p H := mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩
  have hux : G.Adj u x := (mem_pathNbrs.mp (hAtt_sub hx_att)).1
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hux⟩
  have hvi : G.Adj v (p.getVert i) := hi_eq ▸ hvx
  have huv : G.Adj u v := hu_univ v hvH hvu
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
  rcases hI_step i hiI with hi2 | ⟨hi2_ge, him2⟩
  · have hi2_b := hI_bounds (i + 2) hi2
    exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hv_nmem hu_nmem huv.symm
      (by omega) hvi (Finset.mem_filter.mp hi2).2
  · exact longestPath_not_adj_stride_two_left_of_adj_in_compl hmax hp hlen hv_nmem hu_nmem huv.symm
      hi2_ge hi_le hvi (Finset.mem_filter.mp him2).2

/-- No component `H` of `G - V(P)` of size at least `3` in a `2`-connected WOWII 189
graph (`3 ≤ σ(G)`) can have an independent set of size `|V(H)| - 1` (a star or broken star). -/
theorem not_star_complComp [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH3 : 3 ≤ (complComp G p w₀).card)
    {c : α} (hc : c ∈ complComp G p w₀)
    (hstar : ∀ u ∈ (complComp G p w₀).erase c, ∀ v ∈ (complComp G p w₀).erase c, ¬ G.Adj u v) :
    False := by
  classical
  let H := complComp G p w₀
  have hH2 : 2 ≤ H.card := by dsimp only [H]; omega
  have he_card : 2 ≤ (H.erase c).card := by
    dsimp only [H]
    rw [Finset.card_erase_of_mem hc]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.erase c).card)
  have hex_ge : ∃ u ∈ H.erase c, secondSmallestDegree G ≤ G.degree u := by
    by_cases h1 : secondSmallestDegree G ≤ G.degree u₁
    · exact ⟨u₁, hu₁, h1⟩
    · by_cases h2 : secondSmallestDegree G ≤ G.degree u₂
      · exact ⟨u₂, hu₂, h2⟩
      · have hsub : ({u₁, u₂} : Finset α) ⊆
            Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
          intro v hv
          rcases Finset.mem_insert.mp hv with hv1 | hv'
          · rw [hv1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le h1⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le h2⟩
        have hle := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
        rw [Finset.card_pair hu₁₂] at hle
        omega
  obtain ⟨u, hu_er, hdu⟩ := hex_ge
  have hu_H : u ∈ H := (Finset.mem_erase.mp hu_er).2
  have hNH_sub : (G.neighborFinset u).filter (fun z => z ∈ H) ⊆ {c} := by
    intro z hz
    have huz := (G.mem_neighborFinset u z).mp (Finset.mem_filter.mp hz).1
    have hzH := (Finset.mem_filter.mp hz).2
    rw [Finset.mem_singleton]
    by_contra hzc
    exact hstar u hu_er z (Finset.mem_erase.mpr ⟨hzc, hzH⟩) huz
  have hc_NH : ((G.neighborFinset u).filter fun z => z ∈ H).card ≤ 1 := by
    simpa using Finset.card_le_card hNH_sub
  have hdeg_eq := complComp_deg_eq_add_pathNbrs hu_H
  have hP_le := degP_le_sigma_sub_two_of_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ hH2 hu_H
  dsimp only [H] at hc_NH hdeg_eq
  omega

/-! ## Section 3: Minimum-Component Rigidity and Elimination of `|V(H)| = 3` at `σ = 4` -/

/-- Exact structural rigidity when a non-singleton outside component attains the
minimum possible order `2 * |V(H)| = σ(G) + 2` (`4 ≤ σ(G)`). -/
theorem min_complComp_rigidity [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_min : 2 * (complComp G p w₀).card = secondSmallestDegree G + 2) :
    ∃ u₁ ∈ complComp G p w₀, ∃ u₂ ∈ complComp G p w₀,
      G.Adj u₁ u₂ ∧
      (∀ v ∈ complComp G p w₀, v ≠ u₁ → G.Adj u₁ v) ∧
      (∀ v ∈ complComp G p w₀, v ≠ u₂ → G.Adj u₂ v) ∧
      (pathNbrs G p u₁).card = (complComp G p w₀).card - 1 ∧
      (pathNbrs G p u₂).card = (complComp G p w₀).card - 1 ∧
      attachSet G p (complComp G p w₀) = pathNbrs G p u₁ ∧
      (secondNeighbors G u₁).card = secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  have hH3 : 3 ≤ H.card := by dsimp only [H] at hH_min ⊢; omega
  have hσ3 : 3 ≤ secondSmallestDegree G := by omega
  have hex_edge : ∃ u₁ ∈ H, ∃ u₂ ∈ H,
      G.Adj u₁ u₂ ∧ secondSmallestDegree G ≤ G.degree u₁ ∧ secondSmallestDegree G ≤ G.degree u₂ := by
    by_contra hnone
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hex_low : ∃ c ∈ H, G.degree c < secondSmallestDegree G := by
      by_cases hc0 : G.degree u₀ < secondSmallestDegree G
      · exact ⟨u₀, hu₀, hc0⟩
      · obtain ⟨u₁, hu₁_H, hu₁_ne⟩ : ∃ u₁ ∈ H, u₁ ≠ u₀ := by
          by_contra honly
          push Not at honly
          have hsub : H ⊆ {u₀} := fun z hz => Finset.mem_singleton.mpr (honly z hz)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hc
          omega
        obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu₀ hu₁_H
        cases q with
        | nil => exact absurd rfl hu₁_ne.symm
        | @cons _ y _ hu₀y _ =>
            have hyH : y ∈ H := complComp_adj_mem hu₀ (hq_disj y (by simp)) hu₀y
            by_cases hy_low : G.degree y < secondSmallestDegree G
            · exact ⟨y, hyH, hy_low⟩
            · exact absurd ⟨u₀, hu₀, y, hyH, hu₀y, Nat.le_of_not_lt hc0, Nat.le_of_not_lt hy_low⟩ hnone
    obtain ⟨c, hcH, hc_low⟩ := hex_low
    have hge_sig : ∀ u ∈ H.erase c, secondSmallestDegree G ≤ G.degree u := by
      intro u hu
      by_contra hlt
      have hu_ne := (Finset.mem_erase.mp hu).1
      have hsub : ({c, u} : Finset α) ⊆
          Finset.univ.filter fun z : α => G.degree z < secondSmallestDegree G := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_low⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hu_ne.symm] at hc
      omega
    have hstar : ∀ u ∈ H.erase c, ∀ v ∈ H.erase c, ¬ G.Adj u v := fun u hu v hv huv =>
      hnone ⟨u, (Finset.mem_erase.mp hu).2, v, (Finset.mem_erase.mp hv).2,
        huv, hge_sig u hu, hge_sig v hv⟩
    exact not_star_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ hH3 hcH hstar
  obtain ⟨u₁, hu₁_H, u₂, hu₂_H, hu₁₂, hdu₁, hdu₂⟩ := hex_edge
  have hNH_card_le : ∀ u ∈ H, ((G.neighborFinset u).filter fun z => z ∈ H).card ≤ H.card - 1 := by
    intro u hu
    have hsub : (G.neighborFinset u).filter (fun z => z ∈ H) ⊆ H.erase u := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset u z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    simpa [Finset.card_erase_of_mem hu] using Finset.card_le_card hsub
  have hdeg₁ := complComp_deg_eq_add_pathNbrs hu₁_H
  have hdeg₂ := complComp_deg_eq_add_pathNbrs hu₂_H
  have hsum_P := degP_add_degP_le_sigma_of_adj_in_complComp G h hσ hmax hp hlen hu₁_H hu₂_H hu₁₂
  have hNH₁_le := hNH_card_le u₁ hu₁_H
  have hNH₂_le := hNH_card_le u₂ hu₂_H
  have hP₁_eq : (pathNbrs G p u₁).card = H.card - 1 := by dsimp only [H] at *; omega
  have hP₂_eq : (pathNbrs G p u₂).card = H.card - 1 := by dsimp only [H] at *; omega
  have hNH₁_eq : ((G.neighborFinset u₁).filter fun z => z ∈ H).card = H.card - 1 := by
    dsimp only [H] at *; omega
  have hNH₂_eq : ((G.neighborFinset u₂).filter fun z => z ∈ H).card = H.card - 1 := by
    dsimp only [H] at *; omega
  have hu₁_univ : ∀ v ∈ H, v ≠ u₁ → G.Adj u₁ v := by
    intro v hv hvu₁
    have hsub : (G.neighborFinset u₁).filter (fun z => z ∈ H) ⊆ H.erase u₁ := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset u₁ z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hu₁_H, hNH₁_eq])
    have hv_in : v ∈ (G.neighborFinset u₁).filter (fun z => z ∈ H) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hvu₁, hv⟩
    exact (G.mem_neighborFinset u₁ v).mp (Finset.mem_filter.mp hv_in).1
  have hu₂_univ : ∀ v ∈ H, v ≠ u₂ → G.Adj u₂ v := by
    intro v hv hvu₂
    have hsub : (G.neighborFinset u₂).filter (fun z => z ∈ H) ⊆ H.erase u₂ := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset u₂ z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hu₂_H, hNH₂_eq])
    have hv_in : v ∈ (G.neighborFinset u₂).filter (fun z => z ∈ H) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hvu₂, hv⟩
    exact (G.mem_neighborFinset u₂ v).mp (Finset.mem_filter.mp hv_in).1
  have hu₁_nmem : u₁ ∉ p.support := complComp_disjoint_support hu₁_H
  have hu₂_nmem : u₂ ∉ p.support := complComp_disjoint_support hu₂_H
  let I₁ := (Finset.range (p.length + 1)).filter fun i => G.Adj u₁ (p.getVert i)
  let I₂ := (Finset.range (p.length + 1)).filter fun i => G.Adj u₂ (p.getVert i)
  have hI₁_card : I₁.card = H.card - 1 := by
    rw [card_pathNbrs_eq_filter_index hp u₁, hP₁_eq]
  have hI₂_card : I₂.card = H.card - 1 := by
    rw [card_pathNbrs_eq_filter_index hp u₂, hP₂_eq]
  have hI₁_bounds : ∀ i ∈ I₁, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hu₁_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hu₁_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  let B₁ := (secondNeighbors G u₁).filter fun v => v ∈ p.support ∧ v ∉ attachSet G p H
  let A_out := (attachSet G p H).filter fun v => ¬ G.Adj u₁ v
  have hB₁_sub : B₁ ⊆ secondNeighbors G u₁ := Finset.filter_subset _ _
  have hAout_sub : A_out ⊆ secondNeighbors G u₁ := by
    intro x hx
    have hx_att := (Finset.mem_filter.mp hx).1
    have hnadj := (Finset.mem_filter.mp hx).2
    obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hx_att
    have hvu₁ : v ≠ u₁ := fun heq => hnadj (heq ▸ hvx)
    have hxu₁ : x ≠ u₁ := fun heq => hu₁_nmem (heq ▸ hx_supp)
    exact mem_secondNeighbors.mpr ⟨hxu₁, hnadj, v, hu₁_univ v hvH hvu₁, hvx⟩
  have hdisj_BA : Disjoint B₁ A_out := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).1
  have hBA_le : B₁.card + A_out.card ≤ secondSmallestDegree G := by
    have hc := (Finset.card_le_card (Finset.union_subset hB₁_sub hAout_sub)).trans
      (card_secondNeighbors_le_sigma G h hσ u₁)
    rwa [Finset.card_union_of_disjoint hdisj_BA] at hc
  let predImg := I₁.image fun i => p.getVert (i - 1)
  let succImg := I₁.image fun i => p.getVert (i + 1)
  have hpred_card : predImg.card = I₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI₁_bounds i hi
    have hbj := hI₁_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hsucc_card : succImg.card = I₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI₁_bounds i hi
    have hbj := hI₁_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hpred_sub : predImg ⊆ B₁ := by
    intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hi_b := hI₁_bounds i hiI
    have hui : G.Adj u₁ (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i - 1) ≠ u₁ := fun heq => hu₁_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u₁ (p.getVert (i - 1)) := fun hadj => by
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu₁_nmem (by omega) hadj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    have hnatt : p.getVert (i - 1) ∉ attachSet G p H := fun hatt => by
      obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu₁_H hwH
      have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hwx
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpe⟩, hx_supp, hnatt⟩
  have hsucc_sub : succImg ⊆ B₁ := by
    intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hi_b := hI₁_bounds i hiI
    have hui : G.Adj u₁ (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i + 1) ≠ u₁ := fun heq => hu₁_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u₁ (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hu₁_nmem hi_b.2 hui
    have hpe : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi_b.2
    have hnatt : p.getVert (i + 1) ∉ attachSet G p H := fun hatt => by
      obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu₁_H hwH
      exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
        hi_b.2 hui hwx
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpe⟩, hx_supp, hnatt⟩
  let Gset := I₁.filter fun i => i + 2 ∈ I₁
  have hinter_sub : predImg ∩ succImg ⊆ Gset.image fun i => p.getVert (i + 1) := by
    intro x hx
    obtain ⟨hx_pred, hx_succ⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hx_pred
    obtain ⟨i, hiI, hi_eq⟩ := Finset.mem_image.mp hx_succ
    have hbj := hI₁_bounds j hjI
    have hbi := hI₁_bounds i hiI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
    have hj_i2 : j = i + 2 := by omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, hj_i2 ▸ hjI⟩, hi_eq⟩
  have hB₁_sum : 2 * I₁.card ≤ B₁.card + Gset.card := by
    have hcard_u : (predImg ∪ succImg).card ≤ B₁.card :=
      Finset.card_le_card (Finset.union_subset hpred_sub hsucc_sub)
    have hinc := Finset.card_union_add_card_inter predImg succImg
    have hinter_le : (predImg ∩ succImg).card ≤ Gset.card :=
      (Finset.card_le_card hinter_sub).trans Finset.card_image_le
    omega
  have hG_empty : Gset = ∅ := by
    by_contra hne_empty
    have hG_ne : Gset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
    let G_verts := Gset ∪ Gset.image fun i => i + 2
    have hG_verts_sub : G_verts ⊆ I₁ := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiG | hiIm
      · exact (Finset.mem_filter.mp hiG).1
      · obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp hiIm
        exact (Finset.mem_filter.mp hjG).2
    let m := Gset.max' hG_ne
    have hm_mem : m ∈ Gset := Finset.max'_mem Gset hG_ne
    have hm2_mem : m + 2 ∈ G_verts :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩)
    have hm2_nmem : m + 2 ∉ Gset := fun hmem => by
      have := Finset.le_max' Gset (m + 2) hmem
      omega
    have hG_verts_card : Gset.card + 1 ≤ G_verts.card := by
      have hsub : insert (m + 2) Gset ⊆ G_verts := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hz1 | hz2
        · rw [hz1]; exact hm2_mem
        · exact Finset.mem_union_left _ hz2
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hm2_nmem] at hc
    have hdisj_GI₂ : Disjoint G_verts I₂ := by
      rw [Finset.disjoint_left]
      intro i hiG hiI₂
      have hi₂ : G.Adj u₂ (p.getVert i) := (Finset.mem_filter.mp hiI₂).2
      rcases Finset.mem_union.mp hiG with hi_mem | hi_im
      · have hi2I₁ : i + 2 ∈ I₁ := (Finset.mem_filter.mp hi_mem).2
        have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hiI₂).1)
        have hi2_le : i + 2 ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hi2I₁).1)
        exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hu₂_nmem hu₁_nmem
          hu₁₂.symm hi2_le hi₂ (Finset.mem_filter.mp hi2I₁).2
      · obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp hi_im
        have hjI₁ := (Finset.mem_filter.mp hjG).1
        have hj2_le : j + 2 ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hiI₂).1)
        exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hu₁_nmem hu₂_nmem
          hu₁₂ hj2_le (Finset.mem_filter.mp hjI₁).2 hi₂
    have hG_sub_diff : G_verts ⊆ I₁ \ I₂ :=
      Finset.subset_sdiff.mpr ⟨hG_verts_sub, hdisj_GI₂⟩
    have hdiff_eq : (I₂ \ I₁).card = (I₁ \ I₂).card := by
      have hs1 := Finset.card_sdiff_add_card_inter I₁ I₂
      have hs2 := Finset.card_sdiff_add_card_inter I₂ I₁
      rw [Finset.inter_comm] at hs2
      omega
    have hI2m1_ge : Gset.card + 1 ≤ (I₂ \ I₁).card :=
      hG_verts_card.trans ((Finset.card_le_card hG_sub_diff).trans (by omega))
    have hImg_sub : (I₂ \ I₁).image (fun i => p.getVert i) ⊆ A_out := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiI₂ := (Finset.mem_sdiff.mp hi).1
      have hniI₁ := (Finset.mem_sdiff.mp hi).2
      have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiI₂).1)
      have hxu₂ : G.Adj u₂ (p.getVert i) := (Finset.mem_filter.mp hiI₂).2
      have hx_att : p.getVert i ∈ attachSet G p H :=
        mem_attachSet.mpr ⟨Walk.getVert_mem_support p i, u₂, hu₂_H, hxu₂⟩
      have hnxu₁ : ¬ G.Adj u₁ (p.getVert i) := fun hadj =>
        hniI₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩)
      exact Finset.mem_filter.mpr ⟨hx_att, hnxu₁⟩
    have hImg_card : ((I₂ \ I₁).image (fun i => p.getVert i)).card = (I₂ \ I₁).card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1)
      have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1)
      exact getVert_inj_of_isPath hp hi_le hj_le heq
    have hAout_ge : Gset.card + 1 ≤ A_out.card :=
      hI2m1_ge.trans (hImg_card ▸ Finset.card_le_card hImg_sub)
    dsimp only [H] at hI₁_card hH_min
    omega
  have hG_card : Gset.card = 0 := by simp [hG_empty]
  have hB₁_ge : secondSmallestDegree G ≤ B₁.card := by
    dsimp only [H] at hI₁_card hH_min
    omega
  have hAout_zero : A_out.card = 0 := by omega
  have hAout_empty : A_out = ∅ := Finset.card_eq_zero.mp hAout_zero
  have hAtt_eq : attachSet G p H = pathNbrs G p u₁ := by
    ext x
    constructor
    · intro hx
      have hnx_out : x ∉ A_out := by rw [hAout_empty]; simp
      have hadj : G.Adj u₁ x := by
        by_contra hn
        exact hnx_out (Finset.mem_filter.mpr ⟨hx, hn⟩)
      exact mem_pathNbrs.mpr ⟨hadj, (mem_attachSet.mp hx).1⟩
    · intro hx
      obtain ⟨hu₁x, hx_supp⟩ := mem_pathNbrs.mp hx
      exact mem_attachSet.mpr ⟨hx_supp, u₁, hu₁_H, hu₁x⟩
  have hN2_eq : (secondNeighbors G u₁).card = secondSmallestDegree G := by
    have hc1 := Finset.card_le_card hB₁_sub
    have hN2_le := card_secondNeighbors_le_sigma G h hσ u₁
    omega
  exact ⟨u₁, hu₁_H, u₂, hu₂_H, hu₁₂, hu₁_univ, hu₂_univ, hP₁_eq, hP₂_eq, hAtt_eq, hN2_eq⟩

/-- At `σ(G) = 4`, in any `2`-connected WOWII 189 graph with `δ(G) ≥ 3`,
no component `H` of `G - V(P)` can have size `3`. -/
theorem complComp_card_ne_three_of_sigma_eq_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hδ : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support) :
    (complComp G p w₀).card ≠ 3 := by
  classical
  intro hcard3
  let H := complComp G p w₀
  have hH_min : 2 * H.card = secondSmallestDegree G + 2 := by dsimp only [H]; omega
  obtain ⟨u₁, hu₁_H, u₂, hu₂_H, hu₁₂, _, _, hP₁_card, hP₂_card, hAtt_eq, _⟩ :=
    min_complComp_rigidity G h hσ (by omega) h2conn hmax hp hlen hw₀ hH_min
  let A := attachSet G p H
  have hA_card : A.card = 2 := by
    dsimp only [A, H] at hP₁_card hAtt_eq ⊢
    rw [hAtt_eq, hP₁_card, hcard3]
  have hu₁₂_ne : u₁ ≠ u₂ := hu₁₂.ne
  have hrem_pos : 0 < (H \ ({u₁, u₂} : Finset α)).card := by
    have hsub : ({u₁, u₂} : Finset α) ⊆ H := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz1 | hz2
      · rw [hz1]; exact hu₁_H
      · rw [Finset.mem_singleton.mp hz2]; exact hu₂_H
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hu₁₂_ne]
    dsimp only [H] at hcard3 ⊢
    omega
  obtain ⟨u₃, hu₃_diff⟩ := Finset.card_pos.mp hrem_pos
  have hu₃_H : u₃ ∈ H := (Finset.mem_sdiff.mp hu₃_diff).1
  have hu₃_nmem : u₃ ∉ ({u₁, u₂} : Finset α) := (Finset.mem_sdiff.mp hu₃_diff).2
  have hu₃₁ : u₃ ≠ u₁ := fun heq => hu₃_nmem (by simp [heq])
  have hu₃₂ : u₃ ≠ u₂ := fun heq => hu₃_nmem (by simp [heq])
  have hNH₃_le : ((G.neighborFinset u₃).filter fun z => z ∈ H).card ≤ 2 := by
    have hsub : (G.neighborFinset u₃).filter (fun z => z ∈ H) ⊆ H.erase u₃ := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset u₃ z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu₃_H] at hc
    dsimp only [H] at hc ⊢
    omega
  have hdeg₃ : G.degree u₃ = ((G.neighborFinset u₃).filter fun z => z ∈ H).card +
      (pathNbrs G p u₃).card := complComp_deg_eq_add_pathNbrs hu₃_H
  have hdu₃ := hδ u₃
  have hP₃_ge : 1 ≤ (pathNbrs G p u₃).card := by omega
  have hH_eq : H = {u₁, u₂, u₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      rcases Finset.mem_insert.mp hz with hz1 | hz'
      · rw [hz1]; exact hu₁_H
      · rcases Finset.mem_insert.mp hz' with hz2 | hz3
        · rw [hz2]; exact hu₂_H
        · rw [Finset.mem_singleton.mp hz3]; exact hu₃_H
    · rw [Finset.card_insert_of_notMem (by simp [hu₁₂_ne, hu₃₁.symm]),
          Finset.card_pair hu₃₂.symm]
      dsimp only [H] at hcard3 ⊢
      omega
  have hP_sub_A : ∀ u ∈ H, pathNbrs G p u ⊆ A := fun u hu x hx => by
    obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hx
    exact mem_attachSet.mpr ⟨hx_supp, u, hu, hux⟩
  have hsum_lhs : 5 ≤ ∑ u ∈ H, (pathNbrs G p u).card := by
    rw [hH_eq, Finset.sum_insert (by simp [hu₁₂_ne, hu₃₁.symm]),
        Finset.sum_insert (by simp [hu₃₂.symm]), Finset.sum_singleton]
    omega
  have hrow_eq : ∀ u ∈ H, (pathNbrs G p u).card = ∑ x ∈ A, if G.Adj u x then 1 else 0 := by
    intro u hu
    have heq : pathNbrs G p u = A.filter (fun x => G.Adj u x) := by
      ext x
      simp only [Finset.mem_filter, mem_pathNbrs]
      constructor
      · intro hx
        exact ⟨hP_sub_A u hu (mem_pathNbrs.mpr hx), hx.1⟩
      · rintro ⟨hxA, hux⟩
        exact ⟨hux, (mem_attachSet.mp hxA).1⟩
    rw [heq, Finset.card_filter]
  have hcol_le : ∀ x ∈ A, (H.filter fun u => G.Adj u x).card ≤ 2 := by
    intro x hxA
    obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hxA
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
    have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
    have hi0 : 0 < i := by
      by_contra h0
      have hi0' : i = 0 := by omega
      subst hi0'
      rw [Walk.getVert_zero] at hi_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv_nmem (hi_eq ▸ hvx)
    have hiL : i < p.length := by
      by_contra hL
      have hiL' : i = p.length := by omega
      subst hiL'
      rw [Walk.getVert_length] at hi_eq
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hv_nmem (hi_eq ▸ hvx)
    have hbound := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
      hp_pos hw₀ hi0 hiL ⟨v, hvH, hi_eq ▸ hvx⟩
    rw [hi_eq] at hbound
    dsimp only [H]
    omega
  have hsum_rhs : ∑ u ∈ H, (pathNbrs G p u).card ≤ 4 := by
    calc ∑ u ∈ H, (pathNbrs G p u).card
        = ∑ u ∈ H, ∑ x ∈ A, (if G.Adj u x then 1 else 0) :=
          Finset.sum_congr rfl hrow_eq
      _ = ∑ x ∈ A, ∑ u ∈ H, (if G.Adj u x then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, (H.filter fun u => G.Adj u x).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _x ∈ A, 2 := Finset.sum_le_sum hcol_le
      _ = 4 := by simp [hA_card]
  omega

/-! ## Section 4: Universal `L_3`-Path Covering Lemma -/

/-- Every non-attachment vertex `z ∈ V(P)` at distance `3` from `u ∈ H` either lies in
`N_2(x)` for some path neighbor `x ∈ N_P(u)` or is reached via `u ~ x ~ y ~ z` with
`x ∈ H`, `y ∈ A ∩ N_2(u)`, and `z ∈ N_2(x)`. -/
theorem L3_path_cover_of_complComp
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b w₀ u z : α} {p : G.Walk a b}
    (hu : u ∈ complComp G p w₀)
    (hz_dist : G.dist u z = 3)
    (hz_supp : z ∈ p.support)
    (hz_natt : z ∉ attachSet G p (complComp G p w₀)) :
    (∃ x ∈ pathNbrs G p u, z ∈ secondNeighbors G x) ∨
    (∃ x ∈ complComp G p w₀, ∃ y ∈ attachSet G p (complComp G p w₀),
      G.Adj u x ∧ G.Adj x y ∧ G.Adj y z ∧ y ∈ secondNeighbors G u ∧ z ∈ secondNeighbors G x) := by
  let H := complComp G p w₀
  obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u z
  have hlen3 : q.length = 3 := hq_len.trans hz_dist
  rcases q with _ | ⟨hux, q₁⟩
  · simp at hlen3
  rcases q₁ with _ | ⟨hxy, q₂⟩
  · simp at hlen3
  rcases q₂ with _ | ⟨hyz, q₃⟩
  · simp at hlen3
  have hq₃_len : q₃.length = 0 := by simpa using hlen3
  rcases q₃ with _ | _
  · rename_i x y
    have hzx : z ≠ x := fun heq => by
      have h1 : G.dist u x ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hux .nil)
      rw [← heq, hz_dist] at h1
      omega
    have hnzx : ¬ G.Adj x z := fun hadj => by
      have h2 : G.dist u z ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hux (Walk.cons hadj .nil))
      omega
    have hz_N2x : z ∈ secondNeighbors G x :=
      mem_secondNeighbors.mpr ⟨hzx, hnzx, y, hxy, hyz⟩
    by_cases hx_supp : x ∈ p.support
    · exact Or.inl ⟨x, mem_pathNbrs.mpr ⟨hux, hx_supp⟩, hz_N2x⟩
    · have hxH : x ∈ H := complComp_adj_mem hu hx_supp hux
      have hy_supp : y ∈ p.support := by
        by_contra hny
        have hyH : y ∈ H := complComp_adj_mem hxH hny hxy
        exact hz_natt (mem_attachSet.mpr ⟨hz_supp, y, hyH, hyz⟩)
      have hy_att : y ∈ attachSet G p H := mem_attachSet.mpr ⟨hy_supp, x, hxH, hxy⟩
      have hyu : y ≠ u := fun heq => (complComp_disjoint_support hu) (heq ▸ hy_supp)
      have hnuy : ¬ G.Adj u y := fun hadj => by
        have h2 : G.dist u z ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
        omega
      have hy_N2u : y ∈ secondNeighbors G u :=
        mem_secondNeighbors.mpr ⟨hyu, hnuy, x, hux, hxy⟩
      exact Or.inr ⟨x, hxH, y, hy_att, hux, hxy, hyz, hy_N2u, hz_N2x⟩
  · simp at hq₃_len

end LayerBounds

end Wowii189
