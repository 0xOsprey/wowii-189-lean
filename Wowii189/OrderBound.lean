module

public import Wowii189.Defs

/-!
# General Order Bound $|V(G)| \le 3\sigma(G) + 1$ for Vertices of Degree 2

Proves `card_le_three_sigma_add_one_of_exists_degree_two`:
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$, $\sigma(G) \ge 2$,
and possessing a vertex $u$ of degree $2$ satisfies $|V(G)| \le 3\sigma(G) + 1$.

## Proof
Let $N(u) = \{y_1, y_2\}$, $E_v = \{w \ne v : \operatorname{Even}(d(v, w))\}$ ($|E_v| \le \sigma(G)$),
and $O_3 = \{w : d(u, w) \ge 3 \text{ odd}\}$. Every vertex outside $\{u, y_1, y_2\} \cup E_u$ lies
in $O_3 \subseteq E_{y_1} \cup E_{y_2}$, giving $|V(G)| \le 3 + \sigma(G) + |O_3|$.
- If $\neg(y_1 \sim y_2)$, then $d(y_1, y_2) = 2$, so $y_2 \in E_{y_1} \setminus O_3$ and
  $y_1 \in E_{y_2} \setminus O_3$, giving $|O_3| \le 2\sigma(G) - 2$ and $|V(G)| \le 3\sigma(G) + 1$.
- If $y_1 \sim y_2$, partition the second-neighborhood attachments $A_i = \{x : d(u, x) = 2, y_i \sim x\}$:
  if both $A_1 \setminus A_2$ and $A_2 \setminus A_1$ are nonempty, any $x_1 \in A_1 \setminus A_2$
  and $x_2 \in A_2 \setminus A_1$ satisfy $d(y_2, x_1) = d(y_1, x_2) = 2$, giving
  $|O_3| \le 2\sigma(G) - 2$; otherwise one contains the other, forcing $O_3 \subseteq E_{y_2}$ or
  $O_3 \subseteq E_{y_1}$, so $|O_3| \le \sigma(G)$ and $|V(G)| \le 2\sigma(G) + 3 \le 3\sigma(G) + 1$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section OrderBound

variable {α : Type*} [Fintype α] [DecidableEq α]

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

theorem card_le_three_sigma_add_one_of_exists_degree_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : 2 ≤ secondSmallestDegree G)
    (hu : ∃ u : α, G.degree u = 2) :
    Fintype.card α ≤ 3 * secondSmallestDegree G + 1 := by
  classical
  obtain ⟨u, hu2⟩ := hu
  have hcard_nbr : (G.neighborFinset u).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hu2]
  obtain ⟨y₁, y₂, hy₁₂, hnbr_eq⟩ := Finset.card_eq_two.mp hcard_nbr
  have huy₁ : G.Adj u y₁ := (G.mem_neighborFinset u y₁).mp (by rw [hnbr_eq]; simp)
  have huy₂ : G.Adj u y₂ := (G.mem_neighborFinset u y₂).mp (by rw [hnbr_eq]; simp)
  let E_u := Finset.univ.filter fun w : α => w ≠ u ∧ Even (G.dist u w)
  let E₁ := Finset.univ.filter fun w : α => w ≠ y₁ ∧ Even (G.dist y₁ w)
  let E₂ := Finset.univ.filter fun w : α => w ≠ y₂ ∧ Even (G.dist y₂ w)
  let O₃ := Finset.univ.filter fun w : α => 3 ≤ G.dist u w ∧ ¬ Even (G.dist u w)
  have hEu_le : E_u.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ u
  have hE₁_le : E₁.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ y₁
  have hE₂_le : E₂.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ y₂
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
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hev⟩)
  have hcard_bound : Fintype.card α ≤ 3 + secondSmallestDegree G + O₃.card := by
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
  have hy₁_nO₃ : y₁ ∉ O₃ := fun h1 => by
    have hdx := (Finset.mem_filter.mp h1).2.1
    have hle1 : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
    omega
  have hy₂_nO₃ : y₂ ∉ O₃ := fun h2 => by
    have hdx := (Finset.mem_filter.mp h2).2.1
    have hle1 : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
    omega
  by_cases hy_adj : G.Adj y₁ y₂
  · let L₂ : Finset α := Finset.univ.filter fun x : α => G.dist u x = 2
    let A₁ : Finset α := L₂.filter fun x : α => G.Adj y₁ x
    let A₂ : Finset α := L₂.filter fun x : α => G.Adj y₂ x
    by_cases hboth : (A₁ \ A₂).Nonempty ∧ (A₂ \ A₁).Nonempty
    · obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hboth
      have hx₁_A₁ : x₁ ∈ A₁ := (Finset.mem_sdiff.mp hx₁).1
      have hx₁_nA₂ : x₁ ∉ A₂ := (Finset.mem_sdiff.mp hx₁).2
      have hx₁_L₂ : x₁ ∈ L₂ := (Finset.mem_filter.mp hx₁_A₁).1
      have hx₁_d2 : G.dist u x₁ = 2 := (Finset.mem_filter.mp hx₁_L₂).2
      have hy₁x₁ : G.Adj y₁ x₁ := (Finset.mem_filter.mp hx₁_A₁).2
      have hny₂x₁ : ¬ G.Adj y₂ x₁ := fun hadj =>
        hx₁_nA₂ (Finset.mem_filter.mpr ⟨hx₁_L₂, hadj⟩)
      have hx₁_ny₂ : x₁ ≠ y₂ := fun heq => by
        have hle1 : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
        rw [← heq] at hle1
        omega
      have hdist_y₂x₁ : G.dist y₂ x₁ = 2 := by
        have hle2 : G.dist y₂ x₁ ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hy_adj.symm (Walk.cons hy₁x₁ .nil))
        have hpos : 0 < G.dist y₂ x₁ := h.pos_dist_of_ne hx₁_ny₂.symm
        have hne1 : G.dist y₂ x₁ ≠ 1 := by
          simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hny₂x₁
        omega
      have hx₁_E₂ : x₁ ∈ E₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁_ny₂, hdist_y₂x₁ ▸ ⟨1, rfl⟩⟩
      have hx₁_nO₃ : x₁ ∉ O₃ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1
        omega
      have hx₂_A₂ : x₂ ∈ A₂ := (Finset.mem_sdiff.mp hx₂).1
      have hx₂_nA₁ : x₂ ∉ A₁ := (Finset.mem_sdiff.mp hx₂).2
      have hx₂_L₂ : x₂ ∈ L₂ := (Finset.mem_filter.mp hx₂_A₂).1
      have hx₂_d2 : G.dist u x₂ = 2 := (Finset.mem_filter.mp hx₂_L₂).2
      have hy₂x₂ : G.Adj y₂ x₂ := (Finset.mem_filter.mp hx₂_A₂).2
      have hny₁x₂ : ¬ G.Adj y₁ x₂ := fun hadj =>
        hx₂_nA₁ (Finset.mem_filter.mpr ⟨hx₂_L₂, hadj⟩)
      have hx₂_ny₁ : x₂ ≠ y₁ := fun heq => by
        have hle1 : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
        rw [← heq] at hle1
        omega
      have hdist_y₁x₂ : G.dist y₁ x₂ = 2 := by
        have hle2 : G.dist y₁ x₂ ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hy_adj (Walk.cons hy₂x₂ .nil))
        have hpos : 0 < G.dist y₁ x₂ := h.pos_dist_of_ne hx₂_ny₁.symm
        have hne1 : G.dist y₁ x₂ ≠ 1 := by
          simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hny₁x₂
        omega
      have hx₂_E₁ : x₂ ∈ E₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂_ny₁, hdist_y₁x₂ ▸ ⟨1, rfl⟩⟩
      have hx₂_nO₃ : x₂ ∉ O₃ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1
        omega
      have hsub : O₃ ⊆ E₁.erase x₂ ∪ E₂.erase x₁ := by
        intro z hz
        rcases Finset.mem_union.mp (hO₃_sub hz) with hz1 | hz2
        · exact Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨fun heq => hx₂_nO₃ (heq ▸ hz), hz1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun heq => hx₁_nO₃ (heq ▸ hz), hz2⟩)
      have hc := Finset.card_le_card hsub
      have hu' := Finset.card_union_le (E₁.erase x₂) (E₂.erase x₁)
      have he1 := Finset.card_erase_add_one hx₂_E₁
      have he2 := Finset.card_erase_add_one hx₁_E₂
      omega
    · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hboth
      rcases hboth with h12_empty | h21_empty
      · have hA1_sub : A₁ ⊆ A₂ := Finset.sdiff_eq_empty_iff_subset.mp h12_empty
        have hO₃_sub₂ : O₃ ⊆ E₂ := by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x
          have hq_ge2 : 2 ≤ q.length := by omega
          have hstep1 := dist_two_of_shortest_walk h q hq_len (by omega : 1 ≤ q.length)
          have hstep2 := dist_two_of_shortest_walk h q hq_len hq_ge2
          have hq1_adj : G.Adj u (q.getVert 1) := by
            have := q.adj_getVert_succ (i := 0) (by omega)
            simpa using this
          have hq1_mem : q.getVert 1 ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u _).mpr hq1_adj
          rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hq1_mem
          have hodd : Odd (G.dist u x) := Nat.not_even_iff_odd.mp hx'.2
          have hev_sub : Even (G.dist u x - 1) := by
            obtain ⟨k, hk⟩ := hodd
            exact ⟨k, by omega⟩
          have hxy₂ : x ≠ y₂ := fun heq => hy₂_nO₃ (heq ▸ hx)
          have hdy₂x : G.dist y₂ x = G.dist u x - 1 := by
            rcases hq1_mem with hq1 | hq1
            · have hq12_adj : G.Adj (q.getVert 1) (q.getVert 2) :=
                q.adj_getVert_succ (i := 1) (by omega)
              have hy₁q2 : G.Adj y₁ (q.getVert 2) := hq1 ▸ hq12_adj
              have hq2_L₂ : q.getVert 2 ∈ L₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep2.1⟩
              have hq2_A₁ : q.getVert 2 ∈ A₁ :=
                Finset.mem_filter.mpr ⟨hq2_L₂, hy₁q2⟩
              have hq2_A₂ : q.getVert 2 ∈ A₂ := hA1_sub hq2_A₁
              have hy₂q2 : G.Adj y₂ (q.getVert 2) := (Finset.mem_filter.mp hq2_A₂).2
              have htri_u : G.dist u x ≤ G.dist u y₂ + G.dist y₂ x := h.dist_triangle
              have huy₂_le : G.dist u y₂ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₂ .nil)
              have htri_y : G.dist y₂ x ≤ G.dist y₂ (q.getVert 2) + G.dist (q.getVert 2) x :=
                h.dist_triangle
              have hy₂q2_le : G.dist y₂ (q.getVert 2) ≤ 1 :=
                SimpleGraph.dist_le (Walk.cons hy₂q2 .nil)
              omega
            · exact hq1 ▸ hstep1.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₂, hdy₂x ▸ hev_sub⟩
        have hc := Finset.card_le_card hO₃_sub₂
        omega
      · have hA2_sub : A₂ ⊆ A₁ := Finset.sdiff_eq_empty_iff_subset.mp h21_empty
        have hO₃_sub₁ : O₃ ⊆ E₁ := by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u x
          have hq_ge2 : 2 ≤ q.length := by omega
          have hstep1 := dist_two_of_shortest_walk h q hq_len (by omega : 1 ≤ q.length)
          have hstep2 := dist_two_of_shortest_walk h q hq_len hq_ge2
          have hq1_adj : G.Adj u (q.getVert 1) := by
            have := q.adj_getVert_succ (i := 0) (by omega)
            simpa using this
          have hq1_mem : q.getVert 1 ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u _).mpr hq1_adj
          rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hq1_mem
          have hodd : Odd (G.dist u x) := Nat.not_even_iff_odd.mp hx'.2
          have hev_sub : Even (G.dist u x - 1) := by
            obtain ⟨k, hk⟩ := hodd
            exact ⟨k, by omega⟩
          have hxy₁ : x ≠ y₁ := fun heq => hy₁_nO₃ (heq ▸ hx)
          have hdy₁x : G.dist y₁ x = G.dist u x - 1 := by
            rcases hq1_mem with hq1 | hq1
            · exact hq1 ▸ hstep1.2
            · have hq12_adj : G.Adj (q.getVert 1) (q.getVert 2) :=
                q.adj_getVert_succ (i := 1) (by omega)
              have hy₂q2 : G.Adj y₂ (q.getVert 2) := hq1 ▸ hq12_adj
              have hq2_L₂ : q.getVert 2 ∈ L₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep2.1⟩
              have hq2_A₂ : q.getVert 2 ∈ A₂ :=
                Finset.mem_filter.mpr ⟨hq2_L₂, hy₂q2⟩
              have hq2_A₁ : q.getVert 2 ∈ A₁ := hA2_sub hq2_A₂
              have hy₁q2 : G.Adj y₁ (q.getVert 2) := (Finset.mem_filter.mp hq2_A₁).2
              have htri_u : G.dist u x ≤ G.dist u y₁ + G.dist y₁ x := h.dist_triangle
              have huy₁_le : G.dist u y₁ ≤ 1 := SimpleGraph.dist_le (Walk.cons huy₁ .nil)
              have htri_y : G.dist y₁ x ≤ G.dist y₁ (q.getVert 2) + G.dist (q.getVert 2) x :=
                h.dist_triangle
              have hy₁q2_le : G.dist y₁ (q.getVert 2) ≤ 1 :=
                SimpleGraph.dist_le (Walk.cons hy₁q2 .nil)
              omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₁, hdy₁x ▸ hev_sub⟩
        have hc := Finset.card_le_card hO₃_sub₁
        omega
  · have hdy₁₂ : G.dist y₁ y₂ = 2 := by
      have hle2 : G.dist y₁ y₂ ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons huy₁.symm (Walk.cons huy₂ .nil))
      have hpos : 0 < G.dist y₁ y₂ := h.pos_dist_of_ne hy₁₂
      have hne1 : G.dist y₁ y₂ ≠ 1 := by
        simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        exact hy_adj
      omega
    have hy₂_E₁ : y₂ ∈ E₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁₂.symm, by rw [hdy₁₂]; exact ⟨1, rfl⟩⟩
    have hy₁_E₂ : y₁ ∈ E₂ := by
      have hsym : G.dist y₂ y₁ = 2 := by rw [SimpleGraph.dist_comm]; exact hdy₁₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁₂, by rw [hsym]; exact ⟨1, rfl⟩⟩
    have hsub : O₃ ⊆ E₁.erase y₂ ∪ E₂.erase y₁ := by
      intro x hx
      rcases Finset.mem_union.mp (hO₃_sub hx) with hx1 | hx2
      · exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun heq => hy₂_nO₃ (heq ▸ hx), hx1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨fun heq => hy₁_nO₃ (heq ▸ hx), hx2⟩)
    have hc := Finset.card_le_card hsub
    have hu' := Finset.card_union_le (E₁.erase y₂) (E₂.erase y₁)
    have he1 := Finset.card_erase_add_one hy₂_E₁
    have he2 := Finset.card_erase_add_one hy₁_E₂
    omega

end OrderBound

end Wowii189
