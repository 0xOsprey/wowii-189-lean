module

public import Wowii189.CutVertexFull
public import Wowii189.DiamTwo
public import Wowii189.LongestPath

/-!
# Complete σ(G) = 2 Resolution of WOWII Conjecture 189

Proves `conjecture189_of_sigma_eq_two` unconditionally (without any minimum-degree hypothesis):
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and $\sigma(G) = 2$
admits a Hamiltonian path.

## Proof
1. If $G$ has a cut-vertex, apply `conjecture189_of_cutVertex`.
2. Otherwise $G$ is 2-connected, so $\delta(G) \ge 2$ and $|V(G)| \ge 3$.
3. Picking a vertex $u$ of degree $2$ and analyzing $\operatorname{dist}_{\mathrm{even}}(u)$ and
   $\operatorname{dist}_{\mathrm{even}}(y_1), \operatorname{dist}_{\mathrm{even}}(y_2)$ at its two
   neighbors forces $|V(G)| \le 7$.
4. For $|V(G)| \le 7$, if a longest path $P$ of length $L$ is not Hamiltonian, cycle-cross
   counting gives $L \ge \deg(a) + \deg(b) \ge 4$, while Theorem B
   (`exists_adj_outside_of_longestPath_of_degree_ge`) forces at least two adjacent missing
   vertices $w_1 \sim w_2$ outside $P$. Hence $|V(G)| = 7$, $L = 4$, and $\{w_1, w_2\}$ can only
   attach to the midpoint $P(2)$ of $P$, separating $\{w_1, w_2\}$ from $P(0)$ in $G - P(2)$,
   contradicting 2-connectedness.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SigmaTwo

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_at {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k < p.length →
      ∃ p₁ : G.Walk u (p.getVert k), ∃ _ : G.Adj (p.getVert k) (p.getVert (k + 1)),
        ∃ p₂ : G.Walk (p.getVert (k + 1)) v,
          p₁.length = k ∧ p₂.length = p.length - k - 1 ∧
          p.support = p₁.support ++ p₂.support
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h .nil, 0, _ => ⟨.nil, h, .nil, rfl, by simp, rfl⟩
  | _, _, .cons h (.cons h' q'), 0, _ =>
      ⟨.nil, h, .cons h' q', rfl, by rw [Walk.length_cons, Nat.sub_zero, Nat.add_sub_cancel]; rfl, rfl⟩
  | _, _, .cons h q, k + 1, hk => by
      have hk' : k < q.length := by simpa using hk
      obtain ⟨q₁, hxy, q₂, hq₁, hq₂, hsupp⟩ := walk_split_at q k hk'
      refine ⟨Walk.cons h q₁, hxy, q₂, by simp [hq₁], ?_, by exact congrArg (_ :: ·) hsupp⟩
      calc q₂.length = q.length - k - 1 := hq₂
        _ = (Walk.cons h q).length - (k + 1) - 1 := by rw [Walk.length_cons]; omega

omit [Fintype α] [DecidableEq α] in
private lemma walk_take_drop {G : SimpleGraph α} :
    ∀ {u x : α} (q : G.Walk u x) (k : ℕ), k ≤ q.length →
      ∃ (p₁ : G.Walk u (q.getVert k)) (p₂ : G.Walk (q.getVert k) x),
        p₁.length = k ∧ p₂.length = q.length - k
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons h q', 0, _ => ⟨.nil, .cons h q', rfl, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons h q', k + 1, hk => by
      have hk' : k ≤ q'.length := by simpa using hk
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := walk_take_drop q' k hk'
      exact ⟨.cons h r₁, r₂, by simp [hr₁], by simp [hr₂]⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_cases_cons {G : SimpleGraph α} :
    ∀ {s t : α} (q : G.Walk s t),
      (s = t ∧ q.length = 0) ∨
      (∃ w : α, ∃ _ : G.Adj s w, ∃ q' : G.Walk w t, q.length = q'.length + 1)
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h q' => Or.inr ⟨_, h, q', by simp⟩

omit [Fintype α] [DecidableEq α] in
private lemma dist_two_of_shortest_walk {G : SimpleGraph α} (h : G.Connected)
    {u x : α} (q : G.Walk u x) (hq : q.length = G.dist u x)
    {k : ℕ} (hk : k ≤ q.length) :
    G.dist u (q.getVert k) = k ∧ G.dist (q.getVert k) x = G.dist u x - k := by
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := walk_take_drop q k hk
  have h1 : G.dist u (q.getVert k) ≤ k := by simpa [hp₁] using SimpleGraph.dist_le p₁
  have h2 : G.dist (q.getVert k) x ≤ G.dist u x - k := by
    rw [← hq, ← hp₂]
    exact SimpleGraph.dist_le p₂
  have htri : G.dist u x ≤ G.dist u (q.getVert k) + G.dist (q.getVert k) x := h.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
private lemma exists_vert_at_dist_two_of_walk {G : SimpleGraph α} (h : G.Connected) (u : α) :
    ∀ {s t : α} (q : G.Walk s t), G.dist u s ≤ 2 → 3 ≤ G.dist u t →
      ∃ z ∈ q.support, G.dist u z = 2
  | s, _, .nil, hs, ht => by omega
  | s, _, .cons (v := r) hsr rest, hs, ht => by
      by_cases hr2 : G.dist u r ≤ 2
      · by_cases heq2 : G.dist u r = 2
        · exact ⟨r, by simp [Walk.support_cons], heq2⟩
        · obtain ⟨z, hz, hz2⟩ := exists_vert_at_dist_two_of_walk h u rest (by omega) ht
          exact ⟨z, by simp [Walk.support_cons, hz], hz2⟩
      · have htri : G.dist u r ≤ G.dist u s + G.dist s r := h.dist_triangle
        have hsr1 : G.dist s r ≤ 1 := SimpleGraph.dist_le (Walk.cons hsr .nil)
        have hs2 : G.dist u s = 2 := by omega
        exact ⟨s, (Walk.cons hsr rest).start_mem_support, hs2⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_of_induce {G : SimpleGraph α} {P : Set α} :
    ∀ {s t : {v : α // v ∈ P}}, (G.induce P).Walk s t →
      ∃ q : G.Walk s.1 t.1, ∀ z ∈ q.support, z ∈ P
  | s, _, .nil => ⟨.nil, fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ s.2⟩
  | s, _, .cons hst q' => by
      obtain ⟨r, hr⟩ := walk_of_induce q'
      exact ⟨.cons hst r, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact s.2
        · exact hr z hzr⟩

private lemma exists_degree_two_and_three_le_card [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ2 : secondSmallestDegree G = 2) :
    (∃ u : α, G.degree u = 2) ∧ 3 ≤ Fintype.card α := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a rest =>
        cases hrest : rest with
        | nil => simp [h, hrest] at hlen
        | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb : b = 2 := by
    have : secondSmallestDegree G = b := by simp [secondSmallestDegree, ds, hds]
    omega
  have hb_mem : b ∈ Finset.univ.val.map fun v : α => G.degree v := by
    have hmem_ds : b ∈ ds := by simp [hds]
    simpa [ds, degreeSequence] using hmem_ds
  obtain ⟨u, -, hu⟩ := Multiset.mem_map.mp hb_mem
  have hu2 : G.degree u = 2 := hu.trans hb
  have hcard : 3 ≤ Fintype.card α := by
    have hle : G.degree u ≤ Fintype.card α - 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun x hx =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u x).mp hx)).symm, Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
      exact hc
    omega
  exact ⟨⟨u, hu2⟩, hcard⟩

private lemma two_le_degree_of_two_connected [Nontrivial α]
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
  rcases walk_cases_cons q with ⟨hvw_eq, _⟩ | ⟨x, hvx, _, _⟩
  · exact hwv (congrArg Subtype.val hvw_eq).symm
  · have hadj : G.Adj v x.1 := hvx
    have hx_mem : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hadj
    rw [hc_eq, Finset.mem_singleton] at hx_mem
    exact x.2 hx_mem

private lemma card_le_seven_of_two_connected_sigma_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : secondSmallestDegree G = 2)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {u : α} (hu2 : G.degree u = 2) :
    Fintype.card α ≤ 7 := by
  classical
  have hcard_nbr : (G.neighborFinset u).card = 2 := by rw [G.card_neighborFinset_eq_degree, hu2]
  obtain ⟨y₁, y₂, hy₁₂, hnbr_eq⟩ := Finset.card_eq_two.mp hcard_nbr
  have huy₁ : G.Adj u y₁ := (G.mem_neighborFinset u y₁).mp (by rw [hnbr_eq]; simp)
  have huy₂ : G.Adj u y₂ := (G.mem_neighborFinset u y₂).mp (by rw [hnbr_eq]; simp)
  let E_u := Finset.univ.filter fun w : α => w ≠ u ∧ Even (G.dist u w)
  let E₁ := Finset.univ.filter fun w : α => w ≠ y₁ ∧ Even (G.dist y₁ w)
  let E₂ := Finset.univ.filter fun w : α => w ≠ y₂ ∧ Even (G.dist y₂ w)
  let O₃ := Finset.univ.filter fun w : α => 3 ≤ G.dist u w ∧ ¬ Even (G.dist u w)
  have hEu_le : E_u.card ≤ 2 := hσ2 ▸ card_pos_even_dist_le_sigma G hσ u
  have hE₁_le : E₁.card ≤ 2 := hσ2 ▸ card_pos_even_dist_le_sigma G hσ y₁
  have hE₂_le : E₂.card ≤ 2 := hσ2 ▸ card_pos_even_dist_le_sigma G hσ y₂
  have huniv_sub : (Finset.univ : Finset α) ⊆ {u, y₁, y₂} ∪ E_u ∪ O₃ := by
    intro w _
    by_cases hwu : w = u
    · simp [hwu]
    · by_cases hd1 : G.dist u w = 1
      · have hw_nbr : w ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u w).mpr (SimpleGraph.dist_eq_one_iff_adj.mp hd1)
        rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hw_nbr
        rcases hw_nbr with rfl | rfl <;> simp
      · have hpos : 0 < G.dist u w := h.pos_dist_of_ne (Ne.symm hwu)
        have hge2 : 2 ≤ G.dist u w := by omega
        by_cases hev : Even (G.dist u w)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hev⟩))
        · have hne2 : G.dist u w ≠ 2 := fun h2 => hev (h2 ▸ ⟨1, rfl⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hev⟩)
  have hcard_bound : Fintype.card α ≤ 5 + O₃.card := by
    have h1 := Finset.card_le_card huniv_sub
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_union_le ({u, y₁, y₂} ∪ E_u) O₃
    have h3 := Finset.card_union_le ({u, y₁, y₂} : Finset α) E_u
    have h4 : ({u, y₁, y₂} : Finset α).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    omega
  have hO₃_sub : O₃ ⊆ E₁ ∪ E₂ := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x
    have hq_pos : 1 ≤ q.length := by omega
    have hstep1 := dist_two_of_shortest_walk h q hq_len hq_pos
    have hq1_adj : G.Adj u (q.getVert 1) := by
      have := q.adj_getVert_succ (i := 0) (by omega)
      simpa using this
    have hq1_mem : q.getVert 1 ∈ G.neighborFinset u := (G.mem_neighborFinset u _).mpr hq1_adj
    rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hq1_mem
    have hodd : Odd (G.dist u x) := Nat.not_even_iff_odd.mp hx'.2
    have hev_sub : Even (G.dist u x - 1) := by
      obtain ⟨k, hk⟩ := hodd
      have hk1 : 1 ≤ k := by omega
      exact ⟨k, by omega⟩
    have hne_end : x ≠ q.getVert 1 := by
      intro heq
      have hd : G.dist (q.getVert 1) x = 0 := by rw [← heq, SimpleGraph.dist_self]
      omega
    rcases hq1_mem with hq1 | hq1
    · apply Finset.mem_union_left
      dsimp only [E₁]
      rw [← hq1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_end, hstep1.2 ▸ hev_sub⟩
    · apply Finset.mem_union_right
      dsimp only [E₂]
      rw [← hq1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_end, hstep1.2 ▸ hev_sub⟩
  have hO₃_le : O₃.card ≤ 2 := by
    by_cases hy_adj : G.Adj y₁ y₂
    · by_contra hgt2
      have hO₃_ge3 : 3 ≤ O₃.card := by omega
      let N₂ := Finset.univ.filter fun z : α => G.dist u z = 2
      have hN₂_sub_Eu : N₂ ⊆ E_u := fun z hz => by
        have hd2 : G.dist u z = 2 := (Finset.mem_filter.mp hz).2
        have hzu : z ≠ u := fun heq => by rw [heq, SimpleGraph.dist_self] at hd2; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hd2 ▸ ⟨1, rfl⟩⟩
      have hN₂_le : N₂.card ≤ 2 := (Finset.card_le_card hN₂_sub_Eu).trans hEu_le
      have hO₃_ne : O₃.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hO₃_ne
      have hx₀' := (Finset.mem_filter.mp hx₀).2
      have hN₂_ne : N₂.Nonempty := by
        obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x₀
        have hd2 := (dist_two_of_shortest_walk h q hq_len (by omega : 2 ≤ q.length)).1
        exact ⟨q.getVert 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩
      have hN₂_ne1 : N₂.card ≠ 1 := by
        intro hc1
        obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hz₀_mem : z₀ ∈ N₂ := by rw [hz₀_eq]; exact Finset.mem_singleton_self z₀
        have hz₀_dist : G.dist u z₀ = 2 := (Finset.mem_filter.mp hz₀_mem).2
        have huz₀ : u ≠ z₀ := fun heq => by rw [heq, SimpleGraph.dist_self] at hz₀_dist; omega
        have hx₀z₀ : x₀ ≠ z₀ := fun heq => by
          rw [heq] at hx₀'
          exact hx₀'.2 (hz₀_dist ▸ ⟨1, rfl⟩)
        obtain ⟨q⟩ := (h2conn z₀).preconnected ⟨u, huz₀⟩ ⟨x₀, hx₀z₀⟩
        obtain ⟨qG, hqG_ne⟩ := walk_of_induce q
        obtain ⟨z, hz_mem, hz_dist⟩ := exists_vert_at_dist_two_of_walk h u qG
          (by simp [SimpleGraph.dist_self]) hx₀'.1
        have hz_in_N₂ : z ∈ N₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_dist⟩
        rw [hz₀_eq, Finset.mem_singleton] at hz_in_N₂
        exact hqG_ne z hz_mem hz_in_N₂
      have hN₂_eq2 : N₂.card = 2 := by
        have := Finset.card_pos.mpr hN₂_ne
        omega
      have hN₂_eq_Eu : N₂ = E_u := Finset.eq_of_subset_of_card_le hN₂_sub_Eu (by omega)
      -- Every x ∈ O₃ has G.dist u x = 3 and is adjacent to some z ∈ N₂
      have hO₃_dist3 : ∀ x ∈ O₃, G.dist u x = 3 := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        by_contra hne3
        have hodd : Odd (G.dist u x) := Nat.not_even_iff_odd.mp hx'.2
        have hge5 : 5 ≤ G.dist u x := by
          obtain ⟨k, hk⟩ := hodd
          omega
        obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x
        have h4 := (dist_two_of_shortest_walk h q hq_len (by omega : 4 ≤ q.length)).1
        have hv4_Eu : q.getVert 4 ∈ E_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun heq => by rw [heq, SimpleGraph.dist_self] at h4; omega,
          by rw [h4]; exact ⟨2, rfl⟩⟩
        rw [← hN₂_eq_Eu] at hv4_Eu
        have h2 := (Finset.mem_filter.mp hv4_Eu).2
        omega
      obtain ⟨z₁, z₂, hz₁₂, hN₂_pair⟩ := Finset.card_eq_two.mp hN₂_eq2
      have hz_nbr_y : ∀ z ∈ N₂, G.Adj y₁ z ∨ G.Adj y₂ z := by
        intro z hz
        have hdz : G.dist u z = 2 := (Finset.mem_filter.mp hz).2
        obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u z
        have h1 := (dist_two_of_shortest_walk h q hq_len (by omega : 1 ≤ q.length)).1
        have h1_rem := (dist_two_of_shortest_walk h q hq_len (by omega : 1 ≤ q.length)).2
        have huy : G.Adj u (q.getVert 1) := by simpa using q.adj_getVert_succ (i := 0) (by omega)
        have hyz : G.Adj (q.getVert 1) z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
        have hmem : q.getVert 1 ∈ G.neighborFinset u := (G.mem_neighborFinset u _).mpr huy
        rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hq1 | hq1
        · left; rwa [← hq1]
        · right; rwa [← hq1]
      have hz₁_mem : z₁ ∈ N₂ := by rw [hN₂_pair]; simp
      have hz₂_mem : z₂ ∈ N₂ := by rw [hN₂_pair]; simp
      have hO₃_adj_N₂ : ∀ x ∈ O₃, ∃ z ∈ N₂, G.Adj z x := by
        intro x hx
        have hdx3 := hO₃_dist3 x hx
        obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x
        have h2 := dist_two_of_shortest_walk h q hq_len (by omega : 2 ≤ q.length)
        exact ⟨q.getVert 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩,
          SimpleGraph.dist_eq_one_iff_adj.mp (by omega)⟩
      have h_no_y_x : ∀ x ∈ O₃, ¬ G.Adj y₁ x ∧ ¬ G.Adj y₂ x := by
        intro x hx
        have hdx3 := hO₃_dist3 x hx
        constructor
        · intro hyx
          have hle2 : G.dist u x ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons huy₁ (Walk.cons hyx .nil))
          omega
        · intro hyx
          have hle2 : G.dist u x ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons huy₂ (Walk.cons hyx .nil))
          omega
      have h_y_ne_x : ∀ x ∈ O₃, x ≠ y₁ ∧ x ≠ y₂ := by
        intro x hx
        have hdx3 := hO₃_dist3 x hx
        have hdy₁ : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
        have hdy₂ : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
        exact ⟨fun h1 => by rw [h1] at hdx3; omega, fun h2 => by rw [h2] at hdx3; omega⟩
      have hz_not_O₃ : ∀ z ∈ N₂, z ∉ O₃ := fun z hz hx =>
        (Finset.mem_filter.mp hx).2.2 ((Finset.mem_filter.mp hz).2 ▸ ⟨1, rfl⟩)
      have hz_ne_y : ∀ z ∈ N₂, z ≠ y₁ ∧ z ≠ y₂ := by
        intro z hz
        have hdz : G.dist u z = 2 := (Finset.mem_filter.mp hz).2
        have hdy₁ : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
        have hdy₂ : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
        exact ⟨fun h1 => by rw [h1] at hdz; omega, fun h2 => by rw [h2] at hdz; omega⟩
      by_cases hboth₁ : G.Adj y₁ z₁ ∧ G.Adj y₁ z₂
      · have hsub : O₃ ⊆ E₁ := by
          intro x hx
          obtain ⟨z, hzN₂, hzx⟩ := hO₃_adj_N₂ x hx
          rw [hN₂_pair, Finset.mem_insert, Finset.mem_singleton] at hzN₂
          have hyz : G.Adj y₁ z := by rcases hzN₂ with rfl | rfl <;> [exact hboth₁.1; exact hboth₁.2]
          have hle2 : G.dist y₁ x ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hyz (Walk.cons hzx .nil))
          have hpos : 0 < G.dist y₁ x := h.pos_dist_of_ne (h_y_ne_x x hx).1.symm
          have hne1 : G.dist y₁ x ≠ 1 := fun h1 =>
            (h_no_y_x x hx).1 (SimpleGraph.dist_eq_one_iff_adj.mp h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_y_ne_x x hx).1,
            by rw [show G.dist y₁ x = 2 by omega]; exact ⟨1, rfl⟩⟩
        have := (Finset.card_le_card hsub).trans hE₁_le
        omega
      · by_cases hboth₂ : G.Adj y₂ z₁ ∧ G.Adj y₂ z₂
        · have hsub : O₃ ⊆ E₂ := by
            intro x hx
            obtain ⟨z, hzN₂, hzx⟩ := hO₃_adj_N₂ x hx
            rw [hN₂_pair, Finset.mem_insert, Finset.mem_singleton] at hzN₂
            have hyz : G.Adj y₂ z := by rcases hzN₂ with rfl | rfl <;> [exact hboth₂.1; exact hboth₂.2]
            have hle2 : G.dist y₂ x ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hyz (Walk.cons hzx .nil))
            have hpos : 0 < G.dist y₂ x := h.pos_dist_of_ne (h_y_ne_x x hx).2.symm
            have hne1 : G.dist y₂ x ≠ 1 := fun h1 =>
              (h_no_y_x x hx).2 (SimpleGraph.dist_eq_one_iff_adj.mp h1)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_y_ne_x x hx).2,
              by rw [show G.dist y₂ x = 2 by omega]; exact ⟨1, rfl⟩⟩
          have := (Finset.card_le_card hsub).trans hE₂_le
          omega
        · -- One z_a is adj to y₁ and NOT y₂ (hence in E₂ \ O₃); the other z_b is adj to y₂ and NOT y₁ (hence in E₁ \ O₃)!
          push Not at hboth₁ hboth₂
          have hex_in_E₁ : ∃ zb ∈ N₂, zb ∈ E₁ := by
            by_cases h1 : G.Adj y₁ z₁
            · have hn12 : ¬ G.Adj y₁ z₂ := hboth₁ h1
              have h22 : G.Adj y₂ z₂ := (hz_nbr_y z₂ hz₂_mem).resolve_left hn12
              have hle2 : G.dist y₁ z₂ ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hy_adj (Walk.cons h22 .nil))
              have hpos : 0 < G.dist y₁ z₂ := h.pos_dist_of_ne (hz_ne_y z₂ hz₂_mem).1.symm
              have hne1 : G.dist y₁ z₂ ≠ 1 := fun h1' => hn12 (SimpleGraph.dist_eq_one_iff_adj.mp h1')
              exact ⟨z₂, hz₂_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_ne_y z₂ hz₂_mem).1,
                by rw [show G.dist y₁ z₂ = 2 by omega]; exact ⟨1, rfl⟩⟩⟩
            · have h21 : G.Adj y₂ z₁ := (hz_nbr_y z₁ hz₁_mem).resolve_left h1
              have hle2 : G.dist y₁ z₁ ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hy_adj (Walk.cons h21 .nil))
              have hpos : 0 < G.dist y₁ z₁ := h.pos_dist_of_ne (hz_ne_y z₁ hz₁_mem).1.symm
              have hne1 : G.dist y₁ z₁ ≠ 1 := fun h1' => h1 (SimpleGraph.dist_eq_one_iff_adj.mp h1')
              exact ⟨z₁, hz₁_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_ne_y z₁ hz₁_mem).1,
                by rw [show G.dist y₁ z₁ = 2 by omega]; exact ⟨1, rfl⟩⟩⟩
          have hex_in_E₂ : ∃ za ∈ N₂, za ∈ E₂ := by
            by_cases h2 : G.Adj y₂ z₁
            · have hn22 : ¬ G.Adj y₂ z₂ := hboth₂ h2
              have h12 : G.Adj y₁ z₂ := (hz_nbr_y z₂ hz₂_mem).resolve_right hn22
              have hle2 : G.dist y₂ z₂ ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hy_adj.symm (Walk.cons h12 .nil))
              have hpos : 0 < G.dist y₂ z₂ := h.pos_dist_of_ne (hz_ne_y z₂ hz₂_mem).2.symm
              have hne1 : G.dist y₂ z₂ ≠ 1 := fun h1' => hn22 (SimpleGraph.dist_eq_one_iff_adj.mp h1')
              exact ⟨z₂, hz₂_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_ne_y z₂ hz₂_mem).2,
                by rw [show G.dist y₂ z₂ = 2 by omega]; exact ⟨1, rfl⟩⟩⟩
            · have h11 : G.Adj y₁ z₁ := (hz_nbr_y z₁ hz₁_mem).resolve_right h2
              have hle2 : G.dist y₂ z₁ ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hy_adj.symm (Walk.cons h11 .nil))
              have hpos : 0 < G.dist y₂ z₁ := h.pos_dist_of_ne (hz_ne_y z₁ hz₁_mem).2.symm
              have hne1 : G.dist y₂ z₁ ≠ 1 := fun h1' => h2 (SimpleGraph.dist_eq_one_iff_adj.mp h1')
              exact ⟨z₁, hz₁_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_ne_y z₁ hz₁_mem).2,
                by rw [show G.dist y₂ z₁ = 2 by omega]; exact ⟨1, rfl⟩⟩⟩
          obtain ⟨zb, hzbN₂, hzbE₁⟩ := hex_in_E₁
          obtain ⟨za, hzaN₂, hzaE₂⟩ := hex_in_E₂
          have hsub : O₃ ⊆ E₁.erase zb ∪ E₂.erase za := by
            intro x hx
            rcases Finset.mem_union.mp (hO₃_sub hx) with hx1 | hx2
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                ⟨fun hxz => hz_not_O₃ zb hzbN₂ (hxz ▸ hx), hx1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨fun hxz => hz_not_O₃ za hzaN₂ (hxz ▸ hx), hx2⟩)
          have hc := Finset.card_le_card hsub
          have hu := Finset.card_union_le (E₁.erase zb) (E₂.erase za)
          have he1 := Finset.card_erase_add_one hzbE₁
          have he2 := Finset.card_erase_add_one hzaE₂
          omega
    · have hy₂_E₁ : y₂ ∈ E₁ := by
        have hle2 : G.dist y₁ y₂ ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons huy₁.symm (Walk.cons huy₂ .nil))
        have hpos : 0 < G.dist y₁ y₂ := h.pos_dist_of_ne hy₁₂
        have hne1 : G.dist y₁ y₂ ≠ 1 := fun h1 => hy_adj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁₂.symm,
          by rw [show G.dist y₁ y₂ = 2 by omega]; exact ⟨1, rfl⟩⟩
      have hy₁_E₂ : y₁ ∈ E₂ := by
        have hle2 : G.dist y₂ y₁ ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons huy₂.symm (Walk.cons huy₁ .nil))
        have hpos : 0 < G.dist y₂ y₁ := h.pos_dist_of_ne hy₁₂.symm
        have hne1 : G.dist y₂ y₁ ≠ 1 := fun h1 => hy_adj (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁₂,
          by rw [show G.dist y₂ y₁ = 2 by omega]; exact ⟨1, rfl⟩⟩
      have hy₁_nO₃ : y₁ ∉ O₃ := fun h1 => by
        have hdx := (Finset.mem_filter.mp h1).2.1
        have hle1 : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
        omega
      have hy₂_nO₃ : y₂ ∉ O₃ := fun h2 => by
        have hdx := (Finset.mem_filter.mp h2).2.1
        have hle1 : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
        omega
      have hsub : O₃ ⊆ E₁.erase y₂ ∪ E₂.erase y₁ := by
        intro x hx
        rcases Finset.mem_union.mp (hO₃_sub hx) with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hxy => hy₂_nO₃ (hxy ▸ hx), hx1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hxy => hy₁_nO₃ (hxy ▸ hx), hx2⟩)
      have hc := Finset.card_le_card hsub
      have hu := Finset.card_union_le (E₁.erase y₂) (E₂.erase y₁)
      have he1 := Finset.card_erase_add_one hy₂_E₁
      have he2 := Finset.card_erase_add_one hy₁_E₂
      omega
  omega

theorem conjecture189_of_sigma_eq_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : secondSmallestDegree G = 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected
  · exact conjecture189_of_cutVertex G h hσ hcut
  · push Not at hcut
    obtain ⟨⟨u₀, hu₀2⟩, hcard3⟩ := exists_degree_two_and_three_le_card G hσ2
    have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
      fun v => two_le_degree_of_two_connected G h hcard3 hcut v
    have hcard_le7 : Fintype.card α ≤ 7 :=
      card_le_seven_of_two_connected_sigma_two G h hσ hσ2 hcut hu₀2
    let Good : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
    let L := Nat.findGreatest Good (Fintype.card α)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    obtain ⟨v₁, hv₀₁⟩ := h.preconnected.exists_adj_of_nontrivial v₀
    have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
    have hgood1 : Good 1 :=
      ⟨v₀, v₁, Walk.cons hv₀₁ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hv₀₁]), rfl⟩
    have h1le_card : 1 ≤ Fintype.card α := Fintype.card_pos
    have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
    have hLgood : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
    obtain ⟨a, b, p, hp_path, hp_len⟩ := hLgood
    have hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
      intro a' b' q hq_path
      have hq_le : q.length + 1 ≤ Fintype.card α := by
        simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
      exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
    by_cases hall : ∀ w : α, w ∈ p.support
    · exact ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hall⟩
    · exfalso
      push Not at hall
      obtain ⟨w₁, hw₁_nmem⟩ := hall
      have hmax_p : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ p.length := by
        intro a' b' q hq_path
        rw [hp_len]
        exact hmax_L a' b' q hq_path
      obtain ⟨w₂, hw₂_nmem, hw₁₂⟩ :=
        exists_adj_outside_of_longestPath_of_degree_ge G h hσ p hp_path hmax_p hw₁_nmem
          (by rw [hσ2]; exact hmin2 w₁)
      have hw₁₂_ne : w₁ ≠ w₂ := G.ne_of_adj hw₁₂
      have ha_nbr_supp : ∀ z ∈ G.neighborFinset a, z ∈ p.support := by
        intro z hz
        by_contra hzn
        have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
        have hq_path : (Walk.cons hadj.symm p).IsPath :=
          Walk.IsPath.mk' (by simp [Walk.support_cons, hzn, hp_path.support_nodup])
        have hle := hmax_L z b (Walk.cons hadj.symm p) hq_path
        simp [hp_len] at hle
      have hb_nbr_supp : ∀ z ∈ G.neighborFinset b, z ∈ p.support := by
        intro z hz
        by_contra hzn
        have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
        have hle := hmax_L a z (p.concat hadj) (hp_path.concat hzn hadj)
        simp [hp_len] at hle
      let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
      let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
      have hb_sub : G.neighborFinset b ⊆ A.image fun k : Fin L => p.getVert k.1 := by
        intro z hz
        have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
        obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hb_nbr_supp z hz)
        have hm_le : m ≤ L := by have := p.length_support; omega
        have hm_ne : m ≠ L := by
          rintro rfl
          have hzb : z = b := by
            rw [← hget, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
          exact (G.ne_of_adj hadj).symm hzb
        refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
        · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
      have ha_sub : G.neighborFinset a ⊆ B.image fun k : Fin L => p.getVert (k.1 + 1) := by
        intro z hz
        have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
        obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ha_nbr_supp z hz)
        have hm_le : m ≤ L := by have := p.length_support; omega
        have hm_ne0 : m ≠ 0 := by
          rintro rfl
          have hza : z = a := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
          exact (G.ne_of_adj hadj).symm hza
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
        refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
        · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
      have hdeg_A : 2 ≤ A.card := by
        calc
          2 ≤ G.degree b := hmin2 b
          _ = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
          _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
          _ ≤ A.card := Finset.card_image_le
      have hdeg_B : 2 ≤ B.card := by
        calc
          2 ≤ G.degree a := hmin2 a
          _ = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
          _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
          _ ≤ B.card := Finset.card_image_le
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro k hkA hkB
        have h1 : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
        have h2 : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
        obtain ⟨q_wa⟩ := h.preconnected w₁ a
        have hex_edge : ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
          have hwalk : ∀ {s t : α} (q : G.Walk s t),
              s ∉ p.support → t ∈ p.support → ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
            intro s t q hs ht
            induction q with
            | nil => exact (hs ht).elim
            | @cons s y t hsy q' ih =>
                by_cases hy : y ∈ p.support
                · exact ⟨s, y, hs, hy, hsy⟩
                · exact ih hy ht
          exact hwalk q_wa hw₁_nmem p.start_mem_support
        obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
        obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
          exists_longer_path_of_cycle_cross p hp_path hu_nmem hx_mem hux (by omega) h1 h2
        have hle := hmax_L a' b' q' hq'_path
        omega
      have hL_ge4 : 4 ≤ L := by
        calc
          4 ≤ A.card + B.card := by omega
          _ = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
          _ = L := by simp
      have hp_card : p.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
      have hsub_all : insert w₁ (insert w₂ p.support.toFinset) ⊆ Finset.univ := Finset.subset_univ _
      have hw₁_n2 : w₁ ∉ insert w₂ p.support.toFinset := by
        rw [Finset.mem_insert, List.mem_toFinset]
        rintro (rfl | hmem)
        · exact hw₁₂_ne rfl
        · exact hw₁_nmem hmem
      have hw₂_ns : w₂ ∉ p.support.toFinset := by simpa using hw₂_nmem
      have hcard_ins := Finset.card_le_card hsub_all
      rw [Finset.card_insert_of_notMem hw₁_n2, Finset.card_insert_of_notMem hw₂_ns, hp_card,
        Finset.card_univ] at hcard_ins
      have hL4 : L = 4 := by omega
      have hcard7 : Fintype.card α = 7 := by omega
      have huniv_eq : insert w₁ (insert w₂ p.support.toFinset) = Finset.univ :=
        Finset.eq_of_subset_of_card_le hsub_all (by
          rw [Finset.card_insert_of_notMem hw₁_n2, Finset.card_insert_of_notMem hw₂_ns, hp_card,
            Finset.card_univ, hL4, hcard7])
      -- Helper: any vertex u_out ∉ p.support with a distinct neighbor v_out ∉ p.support adj to u_out
      -- cannot attach to p(0), p(1), p(3), or p(4).
      have h_no_end : ∀ {u_out v_out : α}, u_out ∉ p.support → v_out ∉ p.support →
          G.Adj u_out v_out →
          ¬ G.Adj u_out (p.getVert 0) ∧ ¬ G.Adj u_out (p.getVert 1) ∧
          ¬ G.Adj u_out (p.getVert 3) ∧ ¬ G.Adj u_out (p.getVert 4) := by
        intro u_out v_out hu_nmem hv_nmem huv
        have huv_ne : u_out ≠ v_out := G.ne_of_adj huv
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hadj
          have h0 : G.Adj u_out a := by simpa using hadj
          have hq_path : (Walk.cons h0 p).IsPath :=
            Walk.IsPath.mk' (by simp [Walk.support_cons, hu_nmem, hp_path.support_nodup])
          have hle := hmax_L u_out b (Walk.cons h0 p) hq_path
          simp [hp_len] at hle
        · intro hadj
          obtain ⟨p₁, _, P_tail, hp₁_len, hPtail_len, hsupp_split⟩ := walk_split_at p 0 (by omega)
          have hsupp_sub : ∀ z ∈ P_tail.support, z ∈ p.support := fun z hz => by
            rw [hsupp_split]; exact List.mem_append_right _ hz
          have hu_ntail : u_out ∉ P_tail.support := fun hm => hu_nmem (hsupp_sub _ hm)
          have hv_ntail : v_out ∉ P_tail.support := fun hm => hv_nmem (hsupp_sub _ hm)
          have hPtail_nodup : P_tail.support.Nodup := by
            have hnod := hp_path.support_nodup
            rw [hsupp_split, List.nodup_append] at hnod
            exact hnod.2.1
          let q : G.Walk v_out b := Walk.cons huv.symm (Walk.cons hadj P_tail)
          have hq_nodup : q.support.Nodup := by
            simp only [q, Walk.support_cons, List.nodup_cons, List.mem_cons]
            exact ⟨fun h => h.elim huv_ne.symm hv_ntail, hu_ntail, hPtail_nodup⟩
          have hle := hmax_L v_out b q (Walk.IsPath.mk' hq_nodup)
          simp [q, hPtail_len, hp_len, hL4] at hle
        · intro hadj
          obtain ⟨P_pre, _, p₂, hPre_len, hp₂_len, hsupp_split⟩ := walk_split_at p 3 (by omega)
          have hsupp_sub : ∀ z ∈ P_pre.support, z ∈ p.support := fun z hz => by
            rw [hsupp_split]; exact List.mem_append_left _ hz
          have hu_npre : u_out ∉ P_pre.support := fun hm => hu_nmem (hsupp_sub _ hm)
          have hv_npre : v_out ∉ P_pre.support := fun hm => hv_nmem (hsupp_sub _ hm)
          have hPre_path : P_pre.IsPath := by
            have hnod := hp_path.support_nodup
            rw [hsupp_split, List.nodup_append] at hnod
            exact Walk.IsPath.mk' hnod.1
          have hq1_path : (P_pre.concat hadj.symm).IsPath := hPre_path.concat hu_npre hadj.symm
          have hv_nq1 : v_out ∉ (P_pre.concat hadj.symm).support := by
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (hm | heq)
            · exact hv_npre hm
            · exact huv_ne.symm heq
          have hq2_path : ((P_pre.concat hadj.symm).concat huv).IsPath := hq1_path.concat hv_nq1 huv
          have hle := hmax_L a v_out ((P_pre.concat hadj.symm).concat huv) hq2_path
          simp [hPre_len, hL4] at hle
        · intro hadj
          have h4 : G.Adj u_out b := by
            rwa [show p.getVert 4 = b from by rw [← hL4, ← hp_len, Walk.getVert_length]] at hadj
          have hle := hmax_L a u_out (p.concat h4.symm) (hp_path.concat hu_nmem h4.symm)
          simp [hp_len] at hle
      have hw₁_no := h_no_end hw₁_nmem hw₂_nmem hw₁₂
      have hw₂_no := h_no_end hw₂_nmem hw₁_nmem hw₁₂.symm
      let c := p.getVert 2
      have h_closed : ∀ x : α, x = w₁ ∨ x = w₂ → ∀ y : α, G.Adj x y →
          y = c ∨ y = w₁ ∨ y = w₂ := by
        intro x hx y hxy
        by_cases hyc : y = c
        · exact Or.inl hyc
        · right
          have hymem : y ∈ insert w₁ (insert w₂ p.support.toFinset) := by
            rw [huniv_eq]; exact Finset.mem_univ _
          rw [Finset.mem_insert, Finset.mem_insert, List.mem_toFinset] at hymem
          rcases hymem with rfl | rfl | hyp
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            obtain ⟨m, hm, hgetm⟩ := List.mem_iff_getElem.mp hyp
            have hm_le : m ≤ 4 := by have := p.length_support; omega
            have hmy : p.getVert m = y := (Walk.support_getElem_eq_getVert p hm).symm.trans hgetm
            rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
            · rcases hx with rfl | rfl <;> [exact hw₁_no.1 (hmy ▸ hxy); exact hw₂_no.1 (hmy ▸ hxy)]
            · rcases hx with rfl | rfl <;> [exact hw₁_no.2.1 (hmy ▸ hxy); exact hw₂_no.2.1 (hmy ▸ hxy)]
            · exact hyc hmy.symm
            · rcases hx with rfl | rfl <;> [exact hw₁_no.2.2.1 (hmy ▸ hxy); exact hw₂_no.2.2.1 (hmy ▸ hxy)]
            · rcases hx with rfl | rfl <;> [exact hw₁_no.2.2.2 (hmy ▸ hxy); exact hw₂_no.2.2.2 (hmy ▸ hxy)]
      have hw₁_nec : w₁ ≠ c := fun h1c => hw₁_nmem (h1c ▸ p.getVert_mem_support 2)
      have ha_nec : a ≠ c := by
        intro hac
        have h02 : p.getVert 0 = p.getVert 2 := by simpa [c] using hac
        have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) (by omega) h02
        omega
      obtain ⟨q_sep⟩ := (hcut c).preconnected ⟨w₁, hw₁_nec⟩ ⟨a, ha_nec⟩
      have hwalk_stay : ∀ {s t : {v : α // v ≠ c}}, (G.induce {v : α | v ≠ c}).Walk s t →
          (s.1 = w₁ ∨ s.1 = w₂) → t.1 = w₁ ∨ t.1 = w₂ := by
        intro s t q hs
        induction q with
        | nil => exact hs
        | @cons s y t hsy q' ih =>
            rcases h_closed s.1 hs y.1 hsy with hyc | hyw
            · exact False.elim (y.2 hyc)
            · exact ih hyw
      rcases hwalk_stay q_sep (Or.inl rfl) with ha1 | ha2
      · exact hw₁_nmem (ha1 ▸ p.start_mem_support)
      · exact hw₂_nmem (ha2 ▸ p.start_mem_support)

end SigmaTwo

end Wowii189
