module

public import Wowii189.Defs
public import Wowii189.DiamBound
public import Wowii189.DiamTwo
public import Wowii189.MaxDegreeBound
public import Wowii189.ComponentBounds
public import Wowii189.LongestPathBounds
public import Wowii189.GapAndSaturation

/-!
# Packing Covers, Independent-Set Odd-Distance Pigeonhole, and Tight Branch-2 Bounds

Proves universal structural results across **all** $\sigma(G) \ge 1$ (and $\sigma \ge 4$ for tight
longest-path Branch 2) in any connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$:

1. **Universal Distance-3 Existence & 4-Vertex Even-Distance Cover (Section 1)**:
   - `exists_dist_eq_three_of_not_traceable`: any non-traceable WOWII 189 graph contains a pair at
     distance $3$.
   - `neighborFinset_subset_posEvenDist_union_of_dist_three`: along a shortest $3$-edge path
     $p_0 p_1 p_2 p_3$, $N(p_0) \subseteq E^+(p_1) \cup E^+(p_2) \cup E^+(p_3)$ and symmetrically
     for $N(p_3)$.
   - `dist_ge_three_and_odd_of_not_mem_four_even_union`: any vertex outside
     $\bigcup_{i=0}^3 E^+(p_i)$ lies at odd distance $\ge 3$ from every $p_i$.
   - `card_le_four_sigma_of_no_three_packing` and `card_le_linear_of_no_packing`:
     no $(k+1)$-packing ($2$-packing of size $k+1$) forces $|V(G)| \le (4k - 2)\sigma(G) + 1$
     (and $|V(G)| \le 4\sigma(G)$ when $k = 2$).
2. **Independent-Set Odd-Distance & Pigeonhole Hub Theorems (Section 2)**:
   - `exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep`: every $y \in I$ at odd distance from
     $x \in I$ has a neighbor in $E^+(x) \setminus I$.
   - `card_evenOutsideIndep_add_excess_le_card_oddDistInIndep` &
     `exists_common_even_neighbor_in_indep`: if $|I| \ge \sigma(G) + 2$, then for every $x \in I$
     some vertex in $E^+(x) \setminus I$ is adjacent to two distinct vertices of $I$ at odd
     distance from $x$.
   - `card_indep_le_two_sigma_of_no_three_packing`: if $I$ contains no $3$-packing, then
     $|I| \le 2\sigma(G)$.
3. **Tight Branch-2 Independent Layers & 4-Vertex Cover Threshold (Section 3)**:
   - `tight_branch2_layer_structure`: when $2\deg(w) = \sigma(G)$ and $w$ is missed by every
     longest path, $E^+(w) = M_1 \sqcup M_2$ partitions into two independent sets of size
     $\deg(w)$, with $\operatorname{dist}(w, a) = \operatorname{dist}(w, b) = 3$,
     $N(a) \cap M_2 = \emptyset$, and $N(b) \cap M_1 = \emptyset$.
   - `tight_branch2_four_cover_card_le`: along any shortest walk $w - y - x - a$,
     $x \in M_1$, $|E^+(w) \cup E^+(y) \cup E^+(x) \cup E^+(a)| \le \frac{7}{2}\sigma(G) + 1$,
     and if $y$ is not adjacent to all other neighbors of $w$, then
     $|E^+(w) \cup E^+(y) \cup E^+(x) \cup E^+(a)| \le \frac{7}{2}\sigma(G)$, forcing a vertex
     at odd distance $\ge 3$ from all four vertices $\{w, y, x, a\}$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section PackingAndIndep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Universal Distance-3 Existence & 4-Vertex Even-Distance Cover -/

/-- A subset `S` is a 2-packing (distance-3 independent set) if any two distinct vertices in `S`
have graph distance at least `3`. -/
def IsTwoPacking (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ G.dist x y

/-- Every nontrivial connected non-traceable WOWII 189 graph contains two vertices at distance `3`. -/
theorem exists_dist_eq_three_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∃ u v : α, G.dist u v = 3 := by
  have hnot : ¬ ∀ x y : α, G.dist x y ≤ 2 := fun hdiam =>
    hnt (conjecture189_of_diam_le_two G h hσ hdiam)
  push Not at hnot
  obtain ⟨x, y, hge⟩ := hnot
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist x y
  have hlen3 : 3 ≤ q.length := by omega
  exact ⟨x, q.getVert 3, dist_getVert_of_shortest hq hlen3⟩

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj {G : SimpleGraph α} (h : G.Connected)
    {u v m : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hum : G.Adj u m) (hmv : G.Adj m v) :
    G.dist u v = 2 := by
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hum (Walk.cons hmv .nil))
  have hpos : 0 < G.dist u v := h.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnadj
  omega

private lemma neighborFinset_start_subset_of_dist_three
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) (hlen : p.length = 3) :
    G.neighborFinset (p.getVert 0) ⊆
      posEvenDist G (p.getVert 1) ∪ posEvenDist G (p.getVert 2) ∪ posEvenDist G (p.getVert 3) := by
  intro w hw
  have hp0w : G.Adj (p.getVert 0) w := (G.mem_neighborFinset _ w).mp hw
  have hd01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (i := 0) (by omega)
  have hd12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
  have hd23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (i := 2) (by omega)
  have hdist02 : G.dist (p.getVert 0) (p.getVert 2) = 2 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hdist03 : G.dist (p.getVert 0) (p.getVert 3) = 3 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hdist31 : G.dist (p.getVert 3) (p.getVert 1) = 2 := by
    simpa using dist_getVert_abs h p hp (by omega : 3 ≤ p.length) (by omega : 1 ≤ p.length)
  have hw0 : w ≠ p.getVert 0 := hp0w.ne.symm
  have hd0w : G.dist (p.getVert 0) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp0w
  by_cases hw1 : w = p.getVert 1
  · subst hw1
    refine Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨?_, hdist31 ▸ ⟨1, rfl⟩⟩)
    intro heq
    rw [heq, SimpleGraph.dist_self] at hdist31
    omega
  · by_cases h1w : G.Adj (p.getVert 1) w
    · have hw2 : w ≠ p.getVert 2 := by
        intro heq
        rw [← heq] at hdist02
        omega
      by_cases h2w : G.Adj (p.getVert 2) w
      · have hw3 : w ≠ p.getVert 3 := by
          intro heq
          rw [← heq] at hdist03
          omega
        have hn3w : ¬ G.Adj (p.getVert 3) w := by
          intro h3w
          have hd3w : G.dist (p.getVert 3) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h3w
          have htri : G.dist (p.getVert 0) (p.getVert 3) ≤
              G.dist (p.getVert 0) w + G.dist w (p.getVert 3) := h.dist_triangle
          have hcomm : G.dist w (p.getVert 3) = G.dist (p.getVert 3) w := SimpleGraph.dist_comm
          omega
        have hd3w2 : G.dist (p.getVert 3) w = 2 :=
          dist_eq_two_of_adj_adj_not_adj h hw3.symm hn3w hd23.symm h2w
        exact Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hw3, hd3w2 ▸ ⟨1, rfl⟩⟩)
      · have hd2w2 : G.dist (p.getVert 2) w = 2 :=
          dist_eq_two_of_adj_adj_not_adj h hw2.symm h2w hd12.symm h1w
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hw2, by rw [hd2w2]; exact ⟨1, rfl⟩⟩))
    · have hd1w2 : G.dist (p.getVert 1) w = 2 :=
        dist_eq_two_of_adj_adj_not_adj h (Ne.symm hw1) h1w hd01.symm hp0w
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_posEvenDist.mpr ⟨hw1, by rw [hd1w2]; exact ⟨1, rfl⟩⟩))

/-- Along any shortest walk `p` of length `3`, all neighbors of `p_0` lie in
`E^+(p_1) ∪ E^+(p_2) ∪ E^+(p_3)` and all neighbors of `p_3` lie in
`E^+(p_0) ∪ E^+(p_1) ∪ E^+(p_2)`. -/
theorem neighborFinset_subset_posEvenDist_union_of_dist_three
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) (hlen : p.length = 3) :
    G.neighborFinset (p.getVert 0) ⊆
        posEvenDist G (p.getVert 1) ∪ posEvenDist G (p.getVert 2) ∪ posEvenDist G (p.getVert 3) ∧
      G.neighborFinset (p.getVert 3) ⊆
        posEvenDist G (p.getVert 0) ∪ posEvenDist G (p.getVert 1) ∪ posEvenDist G (p.getVert 2) := by
  refine ⟨neighborFinset_start_subset_of_dist_three h p hp hlen, ?_⟩
  have hp_rev : p.reverse.length = G.dist v u := by
    rw [Walk.length_reverse, SimpleGraph.dist_comm, hp]
  have hlen_rev : p.reverse.length = 3 := by simp [hlen]
  have hrev := neighborFinset_start_subset_of_dist_three h p.reverse hp_rev hlen_rev
  have hg0 : p.reverse.getVert 0 = p.getVert 3 := by
    rw [Walk.getVert_reverse, hlen]
  have hg1 : p.reverse.getVert 1 = p.getVert 2 := by
    rw [Walk.getVert_reverse, hlen]
  have hg2 : p.reverse.getVert 2 = p.getVert 1 := by
    rw [Walk.getVert_reverse, hlen]
  have hg3 : p.reverse.getVert 3 = p.getVert 0 := by
    rw [Walk.getVert_reverse, hlen]
  rw [hg0, hg1, hg2, hg3] at hrev
  intro w hw
  have hw' := hrev hw
  simp only [Finset.mem_union] at hw' ⊢
  tauto

/-- Any vertex `z` outside the 4-vertex even-distance union
`E^+(p_0) ∪ E^+(p_1) ∪ E^+(p_2) ∪ E^+(p_3)` of a shortest 3-edge path `p` lies at odd distance
at least `3` from every `p_i`. -/
theorem dist_ge_three_and_odd_of_not_mem_four_even_union
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) (hlen : p.length = 3)
    {z : α}
    (hz : z ∉ posEvenDist G (p.getVert 0) ∪ posEvenDist G (p.getVert 1) ∪
      posEvenDist G (p.getVert 2) ∪ posEvenDist G (p.getVert 3)) :
    ∀ i : Fin 4, 3 ≤ G.dist (p.getVert i.1) z ∧ ¬ Even (G.dist (p.getVert i.1) z) := by
  have hz_not : ∀ j : Fin 4, z ∉ posEvenDist G (p.getVert j.1) := by
    intro j hm
    apply hz
    fin_cases j
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    · exact Finset.mem_union_right _ hm
  have hd02 : G.dist (p.getVert 0) (p.getVert 2) = 2 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hd20 : G.dist (p.getVert 2) (p.getVert 0) = 2 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hd13 : G.dist (p.getVert 1) (p.getVert 3) = 2 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hd31 : G.dist (p.getVert 3) (p.getVert 1) = 2 :=
    dist_getVert_abs h p hp (by omega) (by omega)
  have hne_z : ∀ j : Fin 4, z ≠ p.getVert j.1 := by
    intro j heq
    fin_cases j
    · dsimp at heq; subst heq
      refine hz_not 2 (mem_posEvenDist.mpr ⟨?_, by dsimp; rw [hd20]; exact ⟨1, rfl⟩⟩)
      intro h02; dsimp at h02; rw [h02, SimpleGraph.dist_self] at hd20; omega
    · dsimp at heq; subst heq
      refine hz_not 3 (mem_posEvenDist.mpr ⟨?_, by dsimp; rw [hd31]; exact ⟨1, rfl⟩⟩)
      intro h13; dsimp at h13; rw [h13, SimpleGraph.dist_self] at hd31; omega
    · dsimp at heq; subst heq
      refine hz_not 0 (mem_posEvenDist.mpr ⟨?_, by dsimp; rw [hd02]; exact ⟨1, rfl⟩⟩)
      intro h20; dsimp at h20; rw [h20, SimpleGraph.dist_self] at hd02; omega
    · dsimp at heq; subst heq
      refine hz_not 1 (mem_posEvenDist.mpr ⟨?_, by dsimp; rw [hd13]; exact ⟨1, rfl⟩⟩)
      intro h31; dsimp at h31; rw [h31, SimpleGraph.dist_self] at hd13; omega
  have hodd : ∀ j : Fin 4, ¬ Even (G.dist (p.getVert j.1) z) := fun j hev =>
    hz_not j (mem_posEvenDist.mpr ⟨hne_z j, hev⟩)
  obtain ⟨hn0, hn3⟩ := neighborFinset_subset_posEvenDist_union_of_dist_three h p hp hlen
  have hnadj0 : ¬ G.Adj (p.getVert 0) z := fun hadj => by
    have hm := hn0 ((G.mem_neighborFinset _ z).mpr hadj)
    simp only [Finset.mem_union] at hm
    rcases hm with (h1 | h2) | h3
    · exact hz_not 1 h1
    · exact hz_not 2 h2
    · exact hz_not 3 h3
  have hnadj3 : ¬ G.Adj (p.getVert 3) z := fun hadj => by
    have hm := hn3 ((G.mem_neighborFinset _ z).mpr hadj)
    simp only [Finset.mem_union] at hm
    rcases hm with (h0 | h1) | h2
    · exact hz_not 0 h0
    · exact hz_not 1 h1
    · exact hz_not 2 h2
  have hnadj1 : ¬ G.Adj (p.getVert 1) z := fun hadj => by
    have hd01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (i := 0) (by omega)
    have hd2 : G.dist (p.getVert 0) z = 2 :=
      dist_eq_two_of_adj_adj_not_adj h (hne_z 0).symm hnadj0 hd01 hadj
    exact hodd 0 (hd2 ▸ ⟨1, rfl⟩)
  have hnadj2 : ¬ G.Adj (p.getVert 2) z := fun hadj => by
    have hd23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (i := 2) (by omega)
    have hd2 : G.dist (p.getVert 3) z = 2 :=
      dist_eq_two_of_adj_adj_not_adj h (hne_z 3).symm hnadj3 hd23.symm hadj
    exact hodd 3 (hd2 ▸ ⟨1, rfl⟩)
  intro i
  refine ⟨?_, hodd i⟩
  have hpos : 0 < G.dist (p.getVert i.1) z := h.pos_dist_of_ne (hne_z i).symm
  have hne2 : G.dist (p.getVert i.1) z ≠ 2 := fun h2 => hodd i (h2 ▸ ⟨1, rfl⟩)
  have hne1 : G.dist (p.getVert i.1) z ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    fin_cases i
    · exact hnadj0
    · exact hnadj1
    · exact hnadj2
    · exact hnadj3
  omega

omit [DecidableEq α] in
/-- If `G` contains no 2-packing of cardinality `3`, then `|V(G)| ≤ 4 * σ(G)`. -/
theorem card_le_four_sigma_of_no_three_packing [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno3 : ∀ S : Finset α, IsTwoPacking G S → S.card ≤ 2) :
    Fintype.card α ≤ 4 * secondSmallestDegree G := by
  classical
  let σ := secondSmallestDegree G
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  by_cases hdiam : ∀ u v : α, G.dist u v ≤ 2
  · obtain ⟨z, hz⟩ := exists_degree_eq_sigma G
    have hcov : (Finset.univ : Finset α) ⊆ insert z (G.neighborFinset z ∪ posEvenDist G z) := by
      intro w _
      by_cases hwz : w = z
      · subst hwz; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        have hle := hdiam z w
        have hpos : 0 < G.dist z w := h.pos_dist_of_ne (Ne.symm hwz)
        rcases (by omega : G.dist z w = 1 ∨ G.dist z w = 2) with h1 | h2
        · exact Finset.mem_union_left _
            ((G.mem_neighborFinset z w).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1))
        · exact Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hwz, h2 ▸ ⟨1, rfl⟩⟩)
    have hc := Finset.card_le_card hcov
    rw [Finset.card_univ] at hc
    have h1 := Finset.card_insert_le z (G.neighborFinset z ∪ posEvenDist G z)
    have h2 := Finset.card_union_le (G.neighborFinset z) (posEvenDist G z)
    rw [G.card_neighborFinset_eq_degree, hz] at h2
    have h3 := card_posEvenDist_le_sigma G hσ z
    dsimp only [σ] at hσ_pos ⊢
    omega
  · push Not at hdiam
    obtain ⟨u₀, v₀, hge⟩ := hdiam
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u₀ v₀
    have hq3 : 3 ≤ q.length := by omega
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u₀ (q.getVert 3)
    have hd3 : G.dist u₀ (q.getVert 3) = 3 := dist_getVert_of_shortest hq hq3
    have hlen : p.length = 3 := hp.trans hd3
    let U := posEvenDist G (p.getVert 0) ∪ posEvenDist G (p.getVert 1) ∪
      posEvenDist G (p.getVert 2) ∪ posEvenDist G (p.getVert 3)
    have hcov : (Finset.univ : Finset α) ⊆ U := by
      intro z _
      by_contra hz
      have hz_dist := dist_ge_three_and_odd_of_not_mem_four_even_union h p hp hlen hz
      let S : Finset α := {p.getVert 0, p.getVert 3, z}
      have hd03 : G.dist (p.getVert 0) (p.getVert 3) = 3 :=
        dist_getVert_abs h p hp (by omega) (by omega)
      have h03 : p.getVert 0 ≠ p.getVert 3 := by
        intro heq
        rw [heq, SimpleGraph.dist_self] at hd03
        omega
      have h0z : p.getVert 0 ≠ z := by
        intro heq
        have hge3 : 3 ≤ G.dist (p.getVert 0) z := (hz_dist 0).1
        rw [heq, SimpleGraph.dist_self] at hge3
        omega
      have h3z : p.getVert 3 ≠ z := by
        intro heq
        have hge3 : 3 ≤ G.dist (p.getVert 3) z := (hz_dist 3).1
        rw [heq, SimpleGraph.dist_self] at hge3
        omega
      have hS_pack : IsTwoPacking G S := by
        intro x hx y hy hxy
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · omega
        · exact (hz_dist 0).1
        · rw [SimpleGraph.dist_comm]; omega
        · exact absurd rfl hxy
        · exact (hz_dist 3).1
        · rw [SimpleGraph.dist_comm]; exact (hz_dist 0).1
        · rw [SimpleGraph.dist_comm]; exact (hz_dist 3).1
        · exact absurd rfl hxy
      have hS_card : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h03, h0z⟩), Finset.card_pair h3z]
      have hle2 := hno3 S hS_pack
      omega
    have hc := Finset.card_le_card hcov
    rw [Finset.card_univ] at hc
    have hc1 := Finset.card_union_le
      (posEvenDist G (p.getVert 0) ∪ posEvenDist G (p.getVert 1) ∪ posEvenDist G (p.getVert 2))
      (posEvenDist G (p.getVert 3))
    have hc2 := Finset.card_union_le
      (posEvenDist G (p.getVert 0) ∪ posEvenDist G (p.getVert 1))
      (posEvenDist G (p.getVert 2))
    have hc3 := Finset.card_union_le (posEvenDist G (p.getVert 0)) (posEvenDist G (p.getVert 1))
    have he0 := card_posEvenDist_le_sigma G hσ (p.getVert 0)
    have he1 := card_posEvenDist_le_sigma G hσ (p.getVert 1)
    have he2 := card_posEvenDist_le_sigma G hσ (p.getVert 2)
    have he3 := card_posEvenDist_le_sigma G hσ (p.getVert 3)
    dsimp only [U] at hc
    omega

/-- **General Packing-to-Linear-Order Bound**: if every 2-packing in `G` has size at most `k ≥ 1`,
then `|V(G)| ≤ (4 * k - 2) * σ(G) + 1`. -/
theorem card_le_linear_of_no_packing [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ S : Finset α, IsTwoPacking G S → S.card ≤ k) :
    Fintype.card α ≤ (4 * k - 2) * secondSmallestDegree G + 1 := by
  classical
  let σ := secondSmallestDegree G
  obtain ⟨z₀, hz₀⟩ := exists_degree_eq_sigma G
  let Pack := Finset.univ.filter fun S : Finset α => z₀ ∈ S ∧ IsTwoPacking G S
  have hz₀_pack : ({z₀} : Finset α) ∈ Pack := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
    exact absurd rfl hxy
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Pack Finset.card ⟨{z₀}, hz₀_pack⟩
  obtain ⟨hz₀_S, hS_pack⟩ := (Finset.mem_filter.mp hS_mem).2
  have hS_le : S.card ≤ k := hno S hS_pack
  have hball : ∀ v : α, ∃ x ∈ S, G.dist x v ≤ 2 := by
    intro v
    by_contra hfar
    push Not at hfar
    have hv_nmem : v ∉ S := fun hvS => by
      have := hfar v hvS
      rw [SimpleGraph.dist_self] at this
      omega
    let S' := insert v S
    have hS'_pack : IsTwoPacking G S' := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hxy
      · rw [SimpleGraph.dist_comm]; exact hfar y hyS
      · exact hfar x hxS
      · exact hS_pack x hxS y hyS hxy
    have hS'_mem : S' ∈ Pack :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hz₀_S, hS'_pack⟩
    have hle := hS_max S' hS'_mem
    rw [Finset.card_insert_of_notMem hv_nmem] at hle
    omega
  let ball : α → Finset α := fun x => insert x (G.neighborFinset x ∪ posEvenDist G x)
  have hcov : (Finset.univ : Finset α) ⊆ S.biUnion ball := by
    intro v _
    obtain ⟨x, hxS, hdxv⟩ := hball v
    refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
    by_cases hvx : v = x
    · subst hvx; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      have hpos : 0 < G.dist x v := h.pos_dist_of_ne (Ne.symm hvx)
      rcases (by omega : G.dist x v = 1 ∨ G.dist x v = 2) with h1 | h2
      · exact Finset.mem_union_left _
          ((G.mem_neighborFinset x v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1))
      · exact Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hvx, h2 ▸ ⟨1, rfl⟩⟩)
  have hball_z₀ : (ball z₀).card ≤ 2 * σ + 1 := by
    have h1 := Finset.card_insert_le z₀ (G.neighborFinset z₀ ∪ posEvenDist G z₀)
    have h2 := Finset.card_union_le (G.neighborFinset z₀) (posEvenDist G z₀)
    rw [G.card_neighborFinset_eq_degree, hz₀] at h2
    have h3 := card_posEvenDist_le_sigma G hσ z₀
    dsimp only [ball, σ] at h1 ⊢
    omega
  have hball_any : ∀ x : α, (ball x).card ≤ 4 * σ := by
    intro x
    have h1 := Finset.card_insert_le x (G.neighborFinset x ∪ posEvenDist G x)
    have h2 := Finset.card_union_le (G.neighborFinset x) (posEvenDist G x)
    rw [G.card_neighborFinset_eq_degree] at h2
    have h3 := card_posEvenDist_le_sigma G hσ x
    have h4 := degree_add_one_le_three_sigma G h hσ x
    dsimp only [ball, σ] at h1 ⊢
    omega
  have hc_univ : Fintype.card α ≤ (S.biUnion ball).card := by
    simpa [Finset.card_univ] using Finset.card_le_card hcov
  have hc_biUnion : (S.biUnion ball).card ≤ ∑ x ∈ S, (ball x).card := Finset.card_biUnion_le
  have hsum_split : ∑ x ∈ S, (ball x).card = (ball z₀).card + ∑ x ∈ S.erase z₀, (ball x).card := by
    rw [← Finset.add_sum_erase S (fun x => (ball x).card) hz₀_S]
  have hsum_rest : ∑ x ∈ S.erase z₀, (ball x).card ≤ (S.erase z₀).card * (4 * σ) := by
    calc ∑ x ∈ S.erase z₀, (ball x).card
        ≤ ∑ _x ∈ S.erase z₀, 4 * σ := Finset.sum_le_sum fun x _ => hball_any x
      _ = (S.erase z₀).card * (4 * σ) := Finset.sum_const _
  have herase_le : (S.erase z₀).card ≤ k - 1 := by
    rw [Finset.card_erase_of_mem hz₀_S]
    omega
  have hmul : (S.erase z₀).card * (4 * σ) ≤ (k - 1) * (4 * σ) :=
    Nat.mul_le_mul_right (4 * σ) herase_le
  have harith : 2 * σ + 1 + (k - 1) * (4 * σ) = (4 * k - 2) * σ + 1 := by
    cases k with
    | zero => omega
    | succ k' =>
        simp only [Nat.succ_sub_one]
        have h4 : 2 ≤ 4 * (k' + 1) := by omega
        zify [h4]
        ring
  dsimp only [σ] at hball_z₀ hsum_rest hmul harith
  omega

/-! ## Section 2: Independent-Set Odd-Distance & Pigeonhole Hub Theorems -/

/-- Vertices in `I` at odd distance from `x`. -/
noncomputable def oddDistInIndep (G : SimpleGraph α) (I : Finset α) (x : α) : Finset α :=
  open scoped Classical in
  I.filter fun y => ¬ Even (G.dist x y)

/-- Vertices at positive even distance from `x` outside `I`. -/
noncomputable def evenOutsideIndep (G : SimpleGraph α) (I : Finset α) (x : α) : Finset α :=
  open scoped Classical in
  posEvenDist G x \ I

omit [Fintype α] [DecidableEq α] in
lemma mem_oddDistInIndep {G : SimpleGraph α} {I : Finset α} {x y : α} :
    y ∈ oddDistInIndep G I x ↔ y ∈ I ∧ ¬ Even (G.dist x y) := by
  classical
  simp [oddDistInIndep]

lemma mem_evenOutsideIndep {G : SimpleGraph α} {I : Finset α} {x v : α} :
    v ∈ evenOutsideIndep G I x ↔ v ∈ posEvenDist G x ∧ v ∉ I := by
  classical
  simp [evenOutsideIndep]

/-- Every vertex `y ∈ I` at odd distance from `x ∈ I` in an independent set `I` has a neighbor
`v ∈ E^+(x) \ I`. -/
theorem exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {I : Finset α} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {x y : α} (hx : x ∈ I) (hy : y ∈ oddDistInIndep G I x) :
    ∃ v ∈ evenOutsideIndep G I x, G.Adj v y := by
  obtain ⟨hyI, hodd⟩ := mem_oddDistInIndep.mp hy
  have hxy_ne : x ≠ y := fun heq => hodd (by rw [heq, SimpleGraph.dist_self]; exact ⟨0, rfl⟩)
  have hpos : 0 < G.dist x y := h.pos_dist_of_ne hxy_ne
  have hnadj : ¬ G.Adj x y := hI x hx y hyI
  have hne1 : G.dist x y ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnadj
  have hne2 : G.dist x y ≠ 2 := fun h2 => hodd (h2 ▸ ⟨1, rfl⟩)
  have hge3 : 3 ≤ G.dist x y := by omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist x y
  have hq_ge3 : 3 ≤ q.length := by omega
  let v := q.getVert (q.length - 1)
  have hvy : G.Adj v y := by
    have ha := q.adj_getVert_succ (i := q.length - 1) (by omega)
    have hl : q.getVert (q.length - 1 + 1) = y := by
      rw [show q.length - 1 + 1 = q.length by omega, Walk.getVert_length]
    exact hl ▸ ha
  have hv_nI : v ∉ I := fun hvI => hI v hvI y hyI hvy
  have hdv : G.dist x v = G.dist x y - 1 := by
    have h1 : G.dist x v = q.length - 1 := dist_getVert_of_shortest hq (by omega : q.length - 1 ≤ q.length)
    omega
  have hv_ne : v ≠ x := fun heq => by
    rw [heq, SimpleGraph.dist_self] at hdv
    omega
  have hev_v : Even (G.dist x v) := by
    rw [Nat.even_iff] at hodd ⊢
    omega
  exact ⟨v, mem_evenOutsideIndep.mpr ⟨mem_posEvenDist.mpr ⟨hv_ne, hev_v⟩, hv_nI⟩, hvy⟩

/-- In an independent set `I` of size at least `σ(G) + 2`, for every `x ∈ I`:
1. `|E^+(x) \ I| + (|I| - σ(G) - 1) ≤ |I_odd(x)|`,
2. `|E^+(x) \ I| < |I_odd(x)|`, and
3. `2 ≤ |I_odd(x)|`. -/
theorem card_evenOutsideIndep_add_excess_le_card_oddDistInIndep [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {I : Finset α} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hI_card : secondSmallestDegree G + 2 ≤ I.card)
    {x : α} (hx : x ∈ I) :
    (evenOutsideIndep G I x).card + (I.card - secondSmallestDegree G - 1) ≤
        (oddDistInIndep G I x).card ∧
      (evenOutsideIndep G I x).card < (oddDistInIndep G I x).card ∧
      2 ≤ (oddDistInIndep G I x).card := by
  classical
  let σ := secondSmallestDegree G
  let I_ev := (I.erase x).filter fun y => Even (G.dist x y)
  let I_odd := oddDistInIndep G I x
  have hIodd_sub : I_odd ⊆ I.erase x := by
    intro y hy
    obtain ⟨hyI, hodd⟩ := mem_oddDistInIndep.mp hy
    refine Finset.mem_erase.mpr ⟨?_, hyI⟩
    intro heq
    rw [heq, SimpleGraph.dist_self] at hodd
    exact hodd ⟨0, rfl⟩
  have hdisj_I : Disjoint I_ev I_odd := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (mem_oddDistInIndep.mp hy2).2 (Finset.mem_filter.mp hy1).2
  have hun_I : I_ev ∪ I_odd = I.erase x := by
    ext y
    simp only [Finset.mem_union, I_ev, Finset.mem_filter, I_odd, mem_oddDistInIndep, Finset.mem_erase]
    constructor
    · rintro (⟨h1, _⟩ | ⟨hyI, hodd⟩)
      · exact h1
      · refine ⟨fun heq => hodd (by rw [heq, SimpleGraph.dist_self]; exact ⟨0, rfl⟩), hyI⟩
    · rintro ⟨hne, hyI⟩
      by_cases hev : Even (G.dist x y)
      · exact Or.inl ⟨⟨hne, hyI⟩, hev⟩
      · exact Or.inr ⟨hyI, hev⟩
  have hI_split : I_ev.card + I_odd.card = I.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_I, hun_I, Finset.card_erase_of_mem hx]
  have hIev_sub : I_ev ⊆ posEvenDist G x ∩ I := by
    intro y hy
    obtain ⟨hy_er, hev⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyx, hyI⟩ := Finset.mem_erase.mp hy_er
    exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hyx, hev⟩, hyI⟩
  have hdisj_E : Disjoint (posEvenDist G x ∩ I) (evenOutsideIndep G I x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (mem_evenOutsideIndep.mp hy2).2 (Finset.mem_inter.mp hy1).2
  have hun_E : (posEvenDist G x ∩ I) ∪ evenOutsideIndep G I x = posEvenDist G x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, mem_evenOutsideIndep]
    tauto
  have hE_sum : I_ev.card + (evenOutsideIndep G I x).card ≤ σ := by
    have h1 := Finset.card_le_card hIev_sub
    have h2 := Finset.card_union_of_disjoint hdisj_E
    rw [hun_E] at h2
    have h3 := card_posEvenDist_le_sigma G hσ x
    dsimp only [σ]
    omega
  have hmain : (evenOutsideIndep G I x).card + (I.card - σ - 1) ≤ I_odd.card := by
    omega
  have hIodd_pos : 0 < I_odd.card := by omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hIodd_pos
  obtain ⟨v₀, hv₀, _⟩ := exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy₀
  have hEout_pos : 0 < (evenOutsideIndep G I x).card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  dsimp only [I_odd, σ] at hmain hI_split hE_sum hIodd_pos hEout_pos
  refine ⟨hmain, by omega, by omega⟩

/-- Pigeonhole hub theorem: in any independent set `I` of size at least `σ(G) + 2`, every
`x ∈ I` admits a vertex `v ∈ E^+(x) \ I` adjacent to two distinct vertices `y₁, y₂ ∈ I` at odd
distance from `x` (so `dist(y₁, y₂) = 2`). -/
theorem exists_common_even_neighbor_in_indep [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {I : Finset α} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hI_card : secondSmallestDegree G + 2 ≤ I.card)
    {x : α} (hx : x ∈ I) :
    ∃ v ∈ evenOutsideIndep G I x, ∃ y₁ ∈ oddDistInIndep G I x, ∃ y₂ ∈ oddDistInIndep G I x,
      y₁ ≠ y₂ ∧ G.Adj v y₁ ∧ G.Adj v y₂ ∧ G.dist y₁ y₂ = 2 := by
  classical
  obtain ⟨_, hlt, _⟩ :=
    card_evenOutsideIndep_add_excess_le_card_oddDistInIndep G h hσ hI hI_card hx
  let f : α → α := fun y =>
    if hy : y ∈ oddDistInIndep G I x then
      Classical.choose (exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy)
    else x
  have hmaps : ∀ y ∈ oddDistInIndep G I x, f y ∈ evenOutsideIndep G I x := by
    intro y hy
    dsimp only [f]
    simp only [hy, ↓reduceDIte]
    exact (Classical.choose_spec
      (exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy)).1
  obtain ⟨y₁, hy₁, y₂, hy₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hv1 : G.Adj (f y₁) y₁ := by
    dsimp only [f]
    simp only [hy₁, ↓reduceDIte]
    exact (Classical.choose_spec
      (exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy₁)).2
  have hv2 : G.Adj (f y₂) y₂ := by
    dsimp only [f]
    simp only [hy₂, ↓reduceDIte]
    exact (Classical.choose_spec
      (exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy₂)).2
  rw [← hfeq] at hv2
  have hd2 : G.dist y₁ y₂ = 2 := dist_eq_two_of_adj_adj_not_adj h hne
    (hI y₁ (mem_oddDistInIndep.mp hy₁).1 y₂ (mem_oddDistInIndep.mp hy₂).1) hv1.symm hv2
  exact ⟨f y₁, hmaps y₁ hy₁, y₁, hy₁, y₂, hy₂, hne, hv1, hv2, hd2⟩

/-- If an independent set `I` contains no 3-packing (triple of vertices pairwise at distance
`≥ 3`), then `|I| ≤ 2 * σ(G)`. -/
theorem card_indep_le_two_sigma_of_no_three_packing [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {I : Finset α} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hno3 : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, 3 ≤ G.dist x y → 3 ≤ G.dist y z → 3 ≤ G.dist z x → False) :
    I.card ≤ 2 * secondSmallestDegree G := by
  classical
  let σ := secondSmallestDegree G
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  by_cases hle : I.card ≤ σ + 1
  · dsimp only [σ] at hσ_pos hle ⊢; omega
  · have hI_ge : σ + 2 ≤ I.card := by omega
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hI_ne
    obtain ⟨_, hlt_x, h2_x⟩ :=
      card_evenOutsideIndep_add_excess_le_card_oddDistInIndep G h hσ hI hI_ge hx
    have hE_x_pos : 0 < (evenOutsideIndep G I x).card := by
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (oddDistInIndep G I x).card)
      obtain ⟨v₀, hv₀, _⟩ := exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hx hy₀
      exact Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hIev_x_le : (posEvenDist G x ∩ I).card ≤ σ - 1 := by
      have hdisj : Disjoint (posEvenDist G x ∩ I) (evenOutsideIndep G I x) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (mem_evenOutsideIndep.mp hv2).2 (Finset.mem_inter.mp hv1).2
      have hun : (posEvenDist G x ∩ I) ∪ evenOutsideIndep G I x = posEvenDist G x := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, mem_evenOutsideIndep]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun] at hc
      have hleE := card_posEvenDist_le_sigma G hσ x
      dsimp only [σ]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (oddDistInIndep G I x).card)
    obtain ⟨hyI, hodd_xy⟩ := mem_oddDistInIndep.mp hy
    have hx_odd_y : x ∈ oddDistInIndep G I y :=
      mem_oddDistInIndep.mpr ⟨hx, by rwa [SimpleGraph.dist_comm]⟩
    have hE_y_pos : 0 < (evenOutsideIndep G I y).card := by
      obtain ⟨v₀, hv₀, _⟩ := exists_adj_in_evenOutsideIndep_of_mem_oddDistInIndep h hI hyI hx_odd_y
      exact Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hIev_y_le : (posEvenDist G y ∩ I).card ≤ σ - 1 := by
      have hdisj : Disjoint (posEvenDist G y ∩ I) (evenOutsideIndep G I y) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (mem_evenOutsideIndep.mp hv2).2 (Finset.mem_inter.mp hv1).2
      have hun : (posEvenDist G y ∩ I) ∪ evenOutsideIndep G I y = posEvenDist G y := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, mem_evenOutsideIndep]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun] at hc
      have hleE := card_posEvenDist_le_sigma G hσ y
      dsimp only [σ]; omega
    have hd_xy : 3 ≤ G.dist x y := by
      have hne : x ≠ y := fun heq => hodd_xy (by rw [heq, SimpleGraph.dist_self]; exact ⟨0, rfl⟩)
      have hpos := h.pos_dist_of_ne hne
      have hne1 : G.dist x y ≠ 1 := by
        rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        exact hI x hx y hyI
      have hne2 : G.dist x y ≠ 2 := fun h2 => hodd_xy (h2 ▸ ⟨1, rfl⟩)
      omega
    have hsub : (oddDistInIndep G I x).erase y ⊆ posEvenDist G y ∩ I := by
      intro z hz
      obtain ⟨hzy, hz_odd⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzI, hodd_xz⟩ := mem_oddDistInIndep.mp hz_odd
      have hxz_ne : x ≠ z := fun heq => hodd_xz (by rw [heq, SimpleGraph.dist_self]; exact ⟨0, rfl⟩)
      have hd_xz : 3 ≤ G.dist x z := by
        have hpos := h.pos_dist_of_ne hxz_ne
        have hne1 : G.dist x z ≠ 1 := by
          rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hI x hx z hzI
        have hne2 : G.dist x z ≠ 2 := fun h2 => hodd_xz (h2 ▸ ⟨1, rfl⟩)
        omega
      have hlt_yz : G.dist y z < 3 := by
        by_contra hge3
        exact hno3 x hx y hyI z hzI hd_xy (by omega) (by rw [SimpleGraph.dist_comm]; exact hd_xz)
      have hpos_yz := h.pos_dist_of_ne hzy.symm
      have hne1_yz : G.dist y z ≠ 1 := by
        rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        exact hI y hyI z hzI
      have hd2_yz : G.dist y z = 2 := by omega
      exact Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzy, hd2_yz ▸ ⟨1, rfl⟩⟩, hzI⟩
    have hIodd_le : (oddDistInIndep G I x).card ≤ σ := by
      have hc := (Finset.card_le_card hsub).trans hIev_y_le
      rw [Finset.card_erase_of_mem hy] at hc
      omega
    have hI_cov : I ⊆ insert x ((posEvenDist G x ∩ I) ∪ oddDistInIndep G I x) := by
      intro z hzI
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hev : Even (G.dist x z)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hzx, hev⟩, hzI⟩)
        · exact Finset.mem_union_right _ (mem_oddDistInIndep.mpr ⟨hzI, hev⟩)
    have hc1 := Finset.card_le_card hI_cov
    have hc2 := Finset.card_insert_le x ((posEvenDist G x ∩ I) ∪ oddDistInIndep G I x)
    have hc3 := Finset.card_union_le (posEvenDist G x ∩ I) (oddDistInIndep G I x)
    dsimp only [σ] at hσ_pos hIev_x_le hIodd_le ⊢
    omega

/-! ## Section 3: Tight Branch-2 Independent Layers & 4-Vertex Cover Threshold -/

/-- Indices along `p` of neighbors of `w`. -/
noncomputable def pathNbrIndices (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w : α) : Finset ℕ :=
  (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)

/-- Predecessors `p_{i-1}` along `p` of neighbors `p_i` of `w`. -/
noncomputable def pathNbrPreds (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w : α) : Finset α :=
  (pathNbrIndices G p w).image fun i => p.getVert (i - 1)

/-- Successors `p_{i+1}` along `p` of neighbors `p_i` of `w`. -/
noncomputable def pathNbrSuccs (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w : α) : Finset α :=
  (pathNbrIndices G p w).image fun i => p.getVert (i + 1)

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_le {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

omit [DecidableEq α] in
private lemma branch2_index_props
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support) :
    (pathNbrIndices G p w).card = G.degree w ∧
      (∀ i ∈ pathNbrIndices G p w, 2 ≤ i ∧ i + 2 ≤ L) ∧
      (∀ i ∈ pathNbrIndices G p w, ∀ j ∈ pathNbrIndices G p w, i ≠ j → i + 3 ≤ j ∨ j + 3 ≤ i) := by
  let I := pathNbrIndices G p w
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hw_nbrs v hwv)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have hI_bounds : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := by
    intro i hi
    have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := fun h0 => by
      subst h0; rw [Walk.getVert_zero] at hwi
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hwi
    have hi1 : i ≠ 1 := fun h1 => by
      subst h1; exact not_adj_one_of_universal_missed hp hlen hw hw_all (by omega) hwi
    have hiL : i ≠ L := fun hL => by
      subst hL; rw [← hlen, Walk.getVert_length] at hwi
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwi
    have hiL1 : i ≠ L - 1 := fun hL1 => by
      rw [hL1] at hwi
      exact not_adj_pred_length_of_universal_missed hp hlen hw hw_all (by omega) hwi
    omega
  have hI_gap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 3 ≤ j ∨ j + 3 ≤ i := by
    intro i hi j hj hij
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : j ≠ i + 1 := fun heq =>
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
          (heq ▸ hwj)
      have h2 : j ≠ i + 2 := fun heq =>
        not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbi.2 hwi (heq ▸ hwj)
      exact Or.inl (by omega)
    · have h1 : i ≠ j + 1 := fun heq =>
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : j < p.length) hwj
          (heq ▸ hwi)
      have h2 : i ≠ j + 2 := fun heq =>
        not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbj.2 hwj (heq ▸ hwi)
      exact Or.inr (by omega)
  exact ⟨hI_card, hI_bounds, hI_gap⟩

/-- **Tight Branch-2 Layer Structure**:
When `2 * deg(w) = σ(G)` (`deg(w) ≥ 2`), `w` misses every longest path of length `L`, and both
endpoints `a, b` of `p` have degree `≥ σ(G)`:
1. `M₁ = pathNbrPreds G p w` and `M₂ = pathNbrSuccs G p w` are disjoint sets of size `deg(w)`
   whose union is all of `E^+(w)`,
2. both `M₁` and `M₂` are independent sets,
3. `dist(w, a) = 3` and `dist(w, b) = 3`,
4. `a` has no neighbor in `M₂` and `b` has no neighbor in `M₁`. -/
theorem tight_branch2_layer_structure [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hb_deg : secondSmallestDegree G ≤ G.degree b)
    (h2d : 2 * G.degree w = secondSmallestDegree G) :
    (pathNbrPreds G p w).card = G.degree w ∧
      (pathNbrSuccs G p w).card = G.degree w ∧
      Disjoint (pathNbrPreds G p w) (pathNbrSuccs G p w) ∧
      pathNbrPreds G p w ∪ pathNbrSuccs G p w = posEvenDist G w ∧
      (∀ u ∈ pathNbrPreds G p w, ∀ v ∈ pathNbrPreds G p w, ¬ G.Adj u v) ∧
      (∀ u ∈ pathNbrSuccs G p w, ∀ v ∈ pathNbrSuccs G p w, ¬ G.Adj u v) ∧
      G.dist w a = 3 ∧ G.dist w b = 3 ∧
      (∀ v ∈ pathNbrSuccs G p w, ¬ G.Adj a v) ∧
      (∀ v ∈ pathNbrPreds G p w, ¬ G.Adj b v) := by
  classical
  let σ := secondSmallestDegree G
  let I := pathNbrIndices G p w
  let M₁ := pathNbrPreds G p w
  let M₂ := pathNbrSuccs G p w
  obtain ⟨hI_card, hI_bounds, hI_gap⟩ := branch2_index_props hmax hp hlen hw hw_nbrs hw_all
  have hM₁_card : M₁.card = G.degree w := by
    rw [← hI_card]
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hI_bounds i hi; have := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM₂_card : M₂.card = G.degree w := by
    rw [← hI_card]
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hI_bounds i hi; have := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, hi, heq1⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, hj, heq2⟩ := Finset.mem_image.mp hv2
    have := hI_bounds i hi; have := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (heq1.trans heq2.symm)
    have hne : i ≠ j := by omega
    rcases hI_gap i hi j hj hne with h1 | h2 <;> omega
  have hM₁_sub : M₁ ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i - 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_le (by omega : i - 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
      intro hadj
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw
        (by omega : i - 1 < p.length) hadj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hwi
    have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    exact mem_secondNeighbors.mpr ⟨hv_ne, hnadj, p.getVert i, hwi, hedge⟩
  have hM₂_sub : M₂ ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i + 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_le (by omega : i + 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
    exact mem_secondNeighbors.mpr
      ⟨hv_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (i := i) (by omega)⟩
  have hM_sub_E : M₁ ∪ M₂ ⊆ posEvenDist G w :=
    (Finset.union_subset hM₁_sub hM₂_sub).trans (secondNeighbors_subset_posEvenDist h w)
  have hM_card : (M₁ ∪ M₂).card = σ := by
    rw [Finset.card_union_of_disjoint hM_disj, hM₁_card, hM₂_card]
    dsimp only [σ]; omega
  have hM_eq_E : M₁ ∪ M₂ = posEvenDist G w :=
    Finset.eq_of_subset_of_card_le hM_sub_E (by rw [hM_card]; exact card_posEvenDist_le_sigma G hσ w)
  have hM₁_ind : ∀ u ∈ M₁, ∀ v ∈ M₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := fun heq => huv.ne (congrArg (fun t => p.getVert (t - 1)) heq)
    have hdisj_nil : ∀ z ∈ (Walk.nil : G.Walk w w).support, z ∉ p.support := fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hw
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact longestPath_not_adj_pred_of_disjoint_path hmax hp hlen Walk.IsPath.nil hdisj_nil
        (by omega) hij (by omega) hwi hwj huv
    · exact longestPath_not_adj_pred_of_disjoint_path hmax hp hlen Walk.IsPath.nil hdisj_nil
        (by omega) hji (by omega) hwj hwi huv.symm
  have hM₂_ind : ∀ u ∈ M₂, ∀ v ∈ M₂, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := fun heq => huv.ne (congrArg (fun t => p.getVert (t + 1)) heq)
    have hdisj_nil : ∀ z ∈ (Walk.nil : G.Walk w w).support, z ∉ p.support := fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hw
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact longestPath_not_adj_succ_of_disjoint_path hmax hp hlen Walk.IsPath.nil hdisj_nil
        hij (by omega) hwi hwj huv
    · exact longestPath_not_adj_succ_of_disjoint_path hmax hp hlen Walk.IsPath.nil hdisj_nil
        hji (by omega) hwj hwi huv.symm
  have ha_nM₂ : ∀ v ∈ M₂, ¬ G.Adj a v := by
    intro v hv hav
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi hav
  have hb_nM₁ : ∀ v ∈ M₁, ¬ G.Adj b v := by
    intro v hv hbv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw
      (by omega : 1 ≤ i) (by omega : i ≤ p.length) hwi hbv
  obtain ⟨_, _, h46⟩ :=
    longestPath_length_ge_three_sigma_of_two_mul_deg_eq_sigma_of_universal_missed
      G h hσ hmax hp hlen hw hw_nbrs hw_all ha_deg hb_deg h2d
  have ha_nM : a ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
  have hb_nM : b ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
      omega
  have hdist_eq_three : ∀ x ∈ p.support, x ∉ M₁ ∪ M₂ → ¬ G.Adj w x → G.dist w x = 3 := by
    intro x hx_supp hx_nM hnx
    have hdiam : G.dist w x ≤ 6 := diam_le_six G h hσ w x
    have hx_ne : x ≠ w := fun heq => hw (heq ▸ hx_supp)
    have hpos : 0 < G.dist w x := h.pos_dist_of_ne hx_ne.symm
    have hne1 : G.dist w x ≠ 1 := by
      rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnx
    have hne2 : G.dist w x ≠ 2 := fun h2 =>
      hx_nM (hM_eq_E ▸ mem_posEvenDist.mpr ⟨hx_ne, h2 ▸ ⟨1, rfl⟩⟩)
    have hne4 : G.dist w x ≠ 4 := (h46 x).1
    have hne6 : G.dist w x ≠ 6 := (h46 x).2
    have hne5 : G.dist w x ≠ 5 := by
      intro h5
      obtain ⟨r, hr⟩ := h.exists_walk_length_eq_dist w x
      have hr5 : 4 ≤ r.length := by omega
      have hd4 := dist_getVert_of_shortest hr hr5
      exact (h46 (r.getVert 4)).1 hd4
    omega
  have hda : G.dist w a = 3 :=
    hdist_eq_three a p.start_mem_support ha_nM (longestPath_not_adj_start_of_not_mem hmax hp hlen hw)
  have hdb : G.dist w b = 3 :=
    hdist_eq_three b p.end_mem_support hb_nM (longestPath_not_adj_end_of_not_mem hmax hp hlen hw)
  exact ⟨hM₁_card, hM₂_card, hM_disj, hM_eq_E, hM₁_ind, hM₂_ind, hda, hdb, ha_nM₂, hb_nM₁⟩

/-- **Tight Branch-2 Four-Vertex Cover Threshold**:
Under the hypotheses of `tight_branch2_layer_structure` (with `2 ≤ deg(w)`), let
`q : G.Walk w a` be any shortest walk from `w` to `a` (necessarily of length `3`), `y = q.getVert 1`,
`x = q.getVert 2`, and `U = E^+(w) ∪ E^+(y) ∪ E^+(x) ∪ E^+(a)`. Then:
1. `x ∈ pathNbrPreds G p w`,
2. `2 * |U| ≤ 7 * σ(G) + 2`,
3. if `y` fails to be adjacent to at least one other neighbor `y' ∈ N(w) \ {y}`, then
   `2 * |U| ≤ 7 * σ(G)`, which combined with `GapAndSaturation` (`7 * σ(G) + 2 ≤ 2 * |V(G)|`)
   forces a vertex `z ∉ U` (hence at odd distance `≥ 3` from all of `w, y, x, a`). -/
theorem tight_branch2_four_cover_card_le [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length = L → w ∉ q'.support)
    (hdw : 2 ≤ G.degree w)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hb_deg : secondSmallestDegree G ≤ G.degree b)
    (h2d : 2 * G.degree w = secondSmallestDegree G)
    {q : G.Walk w a} (hq : q.length = G.dist w a) :
    q.getVert 2 ∈ pathNbrPreds G p w ∧
      2 * (posEvenDist G w ∪ posEvenDist G (q.getVert 1) ∪
          posEvenDist G (q.getVert 2) ∪ posEvenDist G a).card ≤
        7 * secondSmallestDegree G + 2 ∧
      ((∃ y' ∈ G.neighborFinset w, y' ≠ q.getVert 1 ∧ ¬ G.Adj (q.getVert 1) y') →
        2 * (posEvenDist G w ∪ posEvenDist G (q.getVert 1) ∪
            posEvenDist G (q.getVert 2) ∪ posEvenDist G a).card ≤
          7 * secondSmallestDegree G) := by
  classical
  let σ := secondSmallestDegree G
  let M₁ := pathNbrPreds G p w
  let M₂ := pathNbrSuccs G p w
  obtain ⟨_, _, _, hM_eq_E, hM₁_ind, _, hda, _, ha_nM₂, _⟩ :=
    tight_branch2_layer_structure G h hσ hmax hp hlen hw hw_nbrs hw_all ha_deg hb_deg h2d
  have hq_len : q.length = 3 := hq.trans hda
  let y := q.getVert 1
  let x := q.getVert 2
  have hwy : G.Adj w y := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    simpa [Walk.getVert_zero] using this
  have hyx : G.Adj y x := q.adj_getVert_succ (i := 1) (by omega)
  have hxa : G.Adj x a := by
    have := q.adj_getVert_succ (i := 2) (by omega)
    have hq3 : q.getVert 3 = a := by rw [← hq_len, Walk.getVert_length]
    simpa [hq3] using this
  have hdx : G.dist w x = 2 := dist_getVert_of_shortest hq (by omega)
  have hxw : x ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdx; omega
  have hx_M : x ∈ M₁ ∪ M₂ := hM_eq_E ▸ mem_posEvenDist.mpr ⟨hxw, hdx ▸ ⟨1, rfl⟩⟩
  have hx_nM₂ : x ∉ M₂ := fun hm => ha_nM₂ x hm hxa.symm
  have hx_M₁ : x ∈ M₁ := (Finset.mem_union.mp hx_M).resolve_right hx_nM₂
  have hy_mem_Nw : y ∈ G.neighborFinset w := (G.mem_neighborFinset w y).mpr hwy
  have hy_ne_w : y ≠ w := hwy.ne.symm
  have hw_lt_σ : G.degree w < σ := by dsimp only [σ]; omega
  have hy_deg : σ ≤ G.degree y := by
    by_contra hlt
    have hlt' : G.degree y < σ := Nat.lt_of_not_le hlt
    have hsub : ({w, y} : Finset α) ⊆
        Finset.univ.filter fun z => G.degree z < secondSmallestDegree G := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt_σ⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hy_ne_w.symm] at hc
    omega
  let R := posEvenDist G y ∪ posEvenDist G x ∪ posEvenDist G a
  let U := posEvenDist G w ∪ R
  let D := posEvenDist G w ∩ R
  have hU_eq : U = posEvenDist G w ∪ posEvenDist G y ∪ posEvenDist G x ∪ posEvenDist G a := by
    simp only [U, R, Finset.union_assoc]
  have hUD_sum : U.card + D.card ≤ 4 * σ := by
    have heq := Finset.card_union_add_card_inter (posEvenDist G w) R
    have hw_le := card_posEvenDist_le_sigma G hσ w
    have hy_le := card_posEvenDist_le_sigma G hσ y
    have hx_le := card_posEvenDist_le_sigma G hσ x
    have ha_le := card_posEvenDist_le_sigma G hσ a
    have hR1 := Finset.card_union_le (posEvenDist G y ∪ posEvenDist G x) (posEvenDist G a)
    have hR2 := Finset.card_union_le (posEvenDist G y) (posEvenDist G x)
    dsimp only [U, D, R, σ] at heq hR1 hR2 ⊢
    omega
  let Sy := (G.neighborFinset y ∩ (M₁ ∪ M₂)).erase x
  have hSy_sub_D : Sy ⊆ D := by
    intro t ht
    obtain ⟨htx, ht_inter⟩ := Finset.mem_erase.mp ht
    obtain ⟨ht_Ny, ht_M⟩ := Finset.mem_inter.mp ht_inter
    have hyt : G.Adj y t := (G.mem_neighborFinset y t).mp ht_Ny
    have ht_Ew : t ∈ posEvenDist G w := hM_eq_E ▸ ht_M
    refine Finset.mem_inter.mpr ⟨ht_Ew, ?_⟩
    rcases Finset.mem_union.mp ht_M with ht1 | ht2
    · have hnxt : ¬ G.Adj x t := hM₁_ind x hx_M₁ t ht1
      have hd2 : G.dist x t = 2 :=
        dist_eq_two_of_adj_adj_not_adj h htx.symm hnxt hyx.symm hyt
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨htx, hd2 ▸ ⟨1, rfl⟩⟩))
    · by_cases hxt : G.Adj x t
      · have hta : t ≠ a := fun heq => by
          have hd := (mem_posEvenDist.mp ht_Ew).2
          rw [heq, hda] at hd
          rcases hd with ⟨k, hk⟩
          omega
        have hnat : ¬ G.Adj a t := ha_nM₂ t ht2
        have hd2 : G.dist a t = 2 :=
          dist_eq_two_of_adj_adj_not_adj h hta.symm hnat hxa.symm hxt
        exact Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hta, hd2 ▸ ⟨1, rfl⟩⟩)
      · have hd2 : G.dist x t = 2 :=
          dist_eq_two_of_adj_adj_not_adj h htx.symm hxt hyx.symm hyt
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨htx, hd2 ▸ ⟨1, rfl⟩⟩))
  have hx_inter : x ∈ G.neighborFinset y ∩ (M₁ ∪ M₂) :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hyx, Finset.mem_union_left _ hx_M₁⟩
  have hSy_card : Sy.card + 1 = (G.neighborFinset y ∩ (M₁ ∪ M₂)).card := by
    have := Finset.card_erase_add_one hx_inter
    dsimp only [Sy]
    exact this
  have hD_ge : Sy.card ≤ D.card := Finset.card_le_card hSy_sub_D
  have hNy_cov : G.neighborFinset y ⊆
      insert w ((G.neighborFinset w).erase y) ∪ (G.neighborFinset y ∩ (M₁ ∪ M₂)) := by
    intro v hv
    have hyv : G.Adj y v := (G.mem_neighborFinset y v).mp hv
    by_cases hvw : v = w
    · subst hvw; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hwv : G.Adj w v
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv.ne.symm, (G.mem_neighborFinset w v).mpr hwv⟩))
      · have hd2 : G.dist w v = 2 := dist_eq_two_of_adj_adj_not_adj h (Ne.symm hvw) hwv hwy hyv
        have hvE : v ∈ posEvenDist G w := mem_posEvenDist.mpr ⟨hvw, hd2 ▸ ⟨1, rfl⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hM_eq_E ▸ hvE⟩)
  have hc_Nw_er : (insert w ((G.neighborFinset w).erase y)).card ≤ G.degree w := by
    have h1 := Finset.card_insert_le w ((G.neighborFinset w).erase y)
    rw [Finset.card_erase_of_mem hy_mem_Nw, G.card_neighborFinset_eq_degree] at h1
    omega
  have hNy_card : G.degree y ≤ G.degree w + (G.neighborFinset y ∩ (M₁ ∪ M₂)).card := by
    have h1 := Finset.card_le_card hNy_cov
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_union_le
      (insert w ((G.neighborFinset w).erase y)) (G.neighborFinset y ∩ (M₁ ∪ M₂))
    omega
  have hbase : 2 * U.card ≤ 7 * σ + 2 := by
    dsimp only [σ] at hUD_sum hy_deg h2d ⊢
    omega
  refine ⟨hx_M₁, by rw [← hU_eq]; exact hbase, ?_⟩
  rintro ⟨y', hy'_Nw, hy'_ne, hny_y'⟩
  have hNy_cov' : G.neighborFinset y ⊆
      insert w (((G.neighborFinset w).erase y).erase y') ∪ (G.neighborFinset y ∩ (M₁ ∪ M₂)) := by
    intro v hv
    have hvm := hNy_cov hv
    rcases Finset.mem_union.mp hvm with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · have hvy' : v ≠ y' := fun heq => hny_y' (heq ▸ (G.mem_neighborFinset y v).mp hv)
        exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvy', h1'⟩))
    · exact Finset.mem_union_right _ h2
  have hy'_er : y' ∈ (G.neighborFinset w).erase y := Finset.mem_erase.mpr ⟨hy'_ne, hy'_Nw⟩
  have hc_Nw_er2 : (insert w (((G.neighborFinset w).erase y).erase y')).card ≤ G.degree w - 1 := by
    have h1 := Finset.card_insert_le w (((G.neighborFinset w).erase y).erase y')
    rw [Finset.card_erase_of_mem hy'_er, Finset.card_erase_of_mem hy_mem_Nw,
      G.card_neighborFinset_eq_degree] at h1
    omega
  have hNy_card' : G.degree y ≤ G.degree w - 1 + (G.neighborFinset y ∩ (M₁ ∪ M₂)).card := by
    have h1 := Finset.card_le_card hNy_cov'
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_union_le
      (insert w (((G.neighborFinset w).erase y).erase y')) (G.neighborFinset y ∩ (M₁ ∪ M₂))
    omega
  rw [← hU_eq]
  dsimp only [σ] at hUD_sum hy_deg h2d ⊢
  omega

end PackingAndIndep

end Wowii189
