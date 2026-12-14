module

public import Wowii189.SecondNeighborhood

/-!
# Universal Structural Component Bounds

Provides universal longest-path and metric-layer invariants valid for all $\sigma(G) \ge 2$
(and $\sigma(G) \ge 3$ where stated) on branch `feat/full-resolution`:

1. **Even-distance layers & eccentricity bound**:
   `posEvenDist`, `fourthNeighbors`, `card_secondNeighbors_add_fourthNeighbors_le_sigma`,
   and `ecc_le_three_of_card_secondNeighbors_eq_sigma` (tight $N_2$ forces $\operatorname{ecc}(u) \le 3$).
2. **Universal odd-layer covering & general order bound**:
   `mem_posEvenDist_union_nbrs` and `card_le_one_add_deg_add_mul_sigma`.
3. **Stride-2 longest-path exclusion**:
   `longestPath_not_adj_stride_two_of_adj_in_compl` and its symmetric left version.
4. **Component attachment sets & closed-neighborhood bound**:
   `pathNbrs`, `attachSet`, `closedNbhdAttach`, `compN2`, and
   `card_attach_closedNbhd_add_compN2_le_sigma_sub_one`.
5. **Edge-degree sum bound**:
   `degP_add_degP_le_sigma_of_adj_in_complComp`.
6. **Component size lower bounds**:
   `complComp_card_ne_two` and `two_mul_complComp_card_ge_sigma_add_two`.
7. **Attachment-vs-path-$N_2$ bound**:
   `card_attach_neighbors_add_degP_ge_one_add_pathN2`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ComponentBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Even-Distance Layers & Eccentricity Bound -/

/-- Nonzero vertices at positive even distance from `u`. -/
noncomputable def posEvenDist (G : SimpleGraph α) (u : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => v ≠ u ∧ Even (G.dist u v)

/-- Vertices at exact graph distance `4` from `u`. -/
noncomputable def fourthNeighbors (G : SimpleGraph α) (u : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => G.dist u v = 4

theorem mem_posEvenDist {G : SimpleGraph α} {u v : α} :
    v ∈ posEvenDist G u ↔ v ≠ u ∧ Even (G.dist u v) := by
  classical
  simp [posEvenDist]

omit [DecidableEq α] in
theorem mem_fourthNeighbors {G : SimpleGraph α} {u v : α} :
    v ∈ fourthNeighbors G u ↔ G.dist u v = 4 := by
  classical
  simp [fourthNeighbors]

theorem card_posEvenDist_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (u : α) :
    (posEvenDist G u).card ≤ secondSmallestDegree G := by
  classical
  simpa [posEvenDist] using card_pos_even_dist_le_sigma G hσ u

lemma dist_eq_two_of_mem_secondNeighbors
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected) {u v : α}
    (hv : v ∈ secondNeighbors G u) : G.dist u v = 2 := by
  obtain ⟨hvu, hnuv, x, hux, hxv⟩ := mem_secondNeighbors.mp hv
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hux (Walk.cons hxv .nil))
  have hpos : 0 < G.dist u v := h.pos_dist_of_ne hvu.symm
  have hne1 : G.dist u v ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnuv
  omega

theorem secondNeighbors_subset_posEvenDist
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected) (u : α) :
    secondNeighbors G u ⊆ posEvenDist G u := by
  intro v hv
  have hvu := (mem_secondNeighbors.mp hv).1
  have hd2 := dist_eq_two_of_mem_secondNeighbors h hv
  exact mem_posEvenDist.mpr ⟨hvu, hd2 ▸ ⟨1, rfl⟩⟩

theorem fourthNeighbors_subset_posEvenDist (G : SimpleGraph α) (u : α) :
    fourthNeighbors G u ⊆ posEvenDist G u := by
  intro v hv
  have hd4 : G.dist u v = 4 := mem_fourthNeighbors.mp hv
  have hne : v ≠ u := by
    intro heq
    subst heq
    simp at hd4
  exact mem_posEvenDist.mpr ⟨hne, hd4 ▸ ⟨2, rfl⟩⟩

theorem disjoint_secondNeighbors_fourthNeighbors
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected) (u : α) :
    Disjoint (secondNeighbors G u) (fourthNeighbors G u) := by
  rw [Finset.disjoint_left]
  intro v hv2 hv4
  have hd2 := dist_eq_two_of_mem_secondNeighbors h hv2
  have hd4 := mem_fourthNeighbors.mp hv4
  omega

theorem card_secondNeighbors_add_fourthNeighbors_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (u : α) :
    (secondNeighbors G u).card + (fourthNeighbors G u).card ≤ secondSmallestDegree G := by
  have hsub : secondNeighbors G u ∪ fourthNeighbors G u ⊆ posEvenDist G u :=
    Finset.union_subset (secondNeighbors_subset_posEvenDist h u)
      (fourthNeighbors_subset_posEvenDist G u)
  have hdisj := disjoint_secondNeighbors_fourthNeighbors h u
  calc
    (secondNeighbors G u).card + (fourthNeighbors G u).card
        = (secondNeighbors G u ∪ fourthNeighbors G u).card :=
          (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (posEvenDist G u).card := Finset.card_le_card hsub
    _ ≤ secondSmallestDegree G := card_posEvenDist_le_sigma G hσ u

omit [Fintype α] [DecidableEq α] in
lemma dist_getVert_of_shortest {G : SimpleGraph α} {u v : α}
    {q : G.Walk u v} (hq : q.length = G.dist u v) {k : ℕ} (hk : k ≤ q.length) :
    G.dist u (q.getVert k) = k := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [Walk.getVert_length, hq]
  · obtain ⟨q₁, hadj, q₂, hq₁_len, hq₂_len, _, _, _⟩ := walk_split_at_path q k hk_lt
    have hle_k : G.dist u (q.getVert k) ≤ k := by
      simpa [hq₁_len] using SimpleGraph.dist_le q₁
    have hle_tail : G.dist (q.getVert k) v ≤ q.length - k := by
      have hlen : (Walk.cons hadj q₂).length = q.length - k := by
        rw [Walk.length_cons, hq₂_len]; omega
      simpa [hlen] using SimpleGraph.dist_le (Walk.cons hadj q₂)
    have htri : G.dist u v ≤ G.dist u (q.getVert k) + G.dist (q.getVert k) v :=
      q₁.reachable.dist_triangle_left v
    omega

/-- If `|N_2(u)| = σ(G)` in a connected WOWII 189 graph, then `L_4(u) = ∅` and
hence every vertex lies at distance at most `3` from `u`. -/
theorem ecc_le_three_of_card_secondNeighbors_eq_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {u : α} (heq : (secondNeighbors G u).card = secondSmallestDegree G) (v : α) :
    G.dist u v ≤ 3 := by
  by_contra hlt
  have h4 : 4 ≤ G.dist u v := by omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u v
  have hlen4 : 4 ≤ q.length := by omega
  have hd4 : G.dist u (q.getVert 4) = 4 := dist_getVert_of_shortest hq hlen4
  have hw4 : q.getVert 4 ∈ fourthNeighbors G u := mem_fourthNeighbors.mpr hd4
  have hpos : 1 ≤ (fourthNeighbors G u).card := Finset.card_pos.mpr ⟨_, hw4⟩
  have hle := card_secondNeighbors_add_fourthNeighbors_le_sigma G h hσ u
  omega

/-! ## Section 2: Universal Odd-Layer Covering & General Order Bound -/

/-- Every vertex non-adjacent to `u` (and distinct from `u`) lies either at positive even
distance from `u` or at positive even distance from some neighbor `y` of `u`. -/
theorem mem_posEvenDist_union_nbrs
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected) {u v : α}
    (hne : v ≠ u) (hnadj : ¬ G.Adj u v) :
    v ∈ posEvenDist G u ∨ ∃ y ∈ G.neighborFinset u, v ∈ posEvenDist G y := by
  by_cases hev : Even (G.dist u v)
  · exact Or.inl (mem_posEvenDist.mpr ⟨hne, hev⟩)
  · have hpos : 0 < G.dist u v := h.pos_dist_of_ne hne.symm
    have hne1 : G.dist u v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnadj
    have hd_ge2 : 2 ≤ G.dist u v := by omega
    have hodd : G.dist u v % 2 = 1 := by
      rw [Nat.even_iff] at hev
      omega
    have hd_ge3 : 3 ≤ G.dist u v := by omega
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u v
    cases q with
    | nil => exact absurd rfl hne
    | @cons _ y _ huy q' =>
        have hy_nbr : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr huy
        have hq'_len : q'.length + 1 = G.dist u v := by simpa using hq
        have hdist_le : G.dist y v ≤ q'.length := SimpleGraph.dist_le q'
        have htri : G.dist u v ≤ G.dist u y + G.dist y v := h.dist_triangle
        have huy_dist : G.dist u y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huy
        have hdist_yv : G.dist y v = G.dist u v - 1 := by omega
        have hvy : v ≠ y := by
          intro heq_vy
          subst heq_vy
          simp only [SimpleGraph.dist_self] at hdist_yv
          omega
        have hev_yv : Even (G.dist y v) := by
          rw [Nat.even_iff, hdist_yv]
          omega
        exact Or.inr ⟨y, hy_nbr, mem_posEvenDist.mpr ⟨hvy, hev_yv⟩⟩

/-- General order upper bound `|V(G)| ≤ 1 + deg(u) + (deg(u) + 1) * σ(G)` for any vertex `u`. -/
theorem card_le_one_add_deg_add_mul_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (u : α) :
    Fintype.card α ≤ 1 + G.degree u + (G.degree u + 1) * secondSmallestDegree G := by
  classical
  let E_nbrs : Finset α := (G.neighborFinset u).biUnion (posEvenDist G)
  have hcover : (Finset.univ : Finset α) ⊆
      insert u (G.neighborFinset u) ∪ (posEvenDist G u ∪ E_nbrs) := by
    intro v _
    by_cases hvu : v = u
    · subst hvu
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hadj : G.Adj u v
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr hadj))
      · rcases mem_posEvenDist_union_nbrs h hvu hadj with hv0 | ⟨y, hy, hvy⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hv0)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hvy⟩))
  have hc_univ : Fintype.card α ≤
      (insert u (G.neighborFinset u) ∪ (posEvenDist G u ∪ E_nbrs)).card := by
    simpa [Finset.card_univ] using Finset.card_le_card hcover
  have hc_uN : (insert u (G.neighborFinset u)).card ≤ 1 + G.degree u := by
    calc (insert u (G.neighborFinset u)).card
        ≤ (G.neighborFinset u).card + 1 := Finset.card_insert_le _ _
      _ = 1 + G.degree u := by rw [G.card_neighborFinset_eq_degree, add_comm]
  have hc_Eu : (posEvenDist G u).card ≤ secondSmallestDegree G :=
    card_posEvenDist_le_sigma G hσ u
  have hc_Enbr : E_nbrs.card ≤ G.degree u * secondSmallestDegree G := by
    calc E_nbrs.card
        ≤ ∑ y ∈ G.neighborFinset u, (posEvenDist G y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset u, secondSmallestDegree G :=
          Finset.sum_le_sum fun y _ => card_posEvenDist_le_sigma G hσ y
      _ = (G.neighborFinset u).card * secondSmallestDegree G := Finset.sum_const _
      _ = G.degree u * secondSmallestDegree G := by rw [G.card_neighborFinset_eq_degree]
  have h1 := hc_univ.trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (posEvenDist G u) E_nbrs
  have hmul : (G.degree u + 1) * secondSmallestDegree G =
      secondSmallestDegree G + G.degree u * secondSmallestDegree G := by
    ring
  omega

/-! ## Section 3: Stride-2 Edge Exclusion on a Longest Path -/

omit [Fintype α] [DecidableEq α] in
/-- For an edge `w₁ ~ w₂` outside a longest path `P`, if `w₁ ~ p_i`, then `w₂` cannot be
adjacent to `p_{i+2}` (otherwise replacing `p_{i+1}` by `w₁ - w₂` yields a longer path). -/
lemma longestPath_not_adj_stride_two_of_adj_in_compl {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₁ : w₁ ∉ p.support) (hw₂ : w₂ ∉ p.support) (hw₁₂ : G.Adj w₁ w₂)
    {i : ℕ} (hi2 : i + 2 ≤ p.length) (hw₁i : G.Adj w₁ (p.getVert i)) :
    ¬ G.Adj w₂ (p.getVert (i + 2)) := by
  intro hw₂i2
  obtain ⟨p₁, _, p_rest, hp₁_len, hp_rest_len, hsupp_p, _, hget_rest⟩ :=
    walk_split_at_path p i (by omega)
  obtain ⟨p_mid, _, p₃, hp_mid_len, hp₃_len, hsupp_rest, _, _⟩ :=
    walk_split_at_path p_rest 0 (by omega)
  have hget_1 : p_rest.getVert 1 = p.getVert (i + 2) := by
    have h := hget_rest 1 (by omega)
    simpa [show i + 1 + 1 = i + 2 by omega] using h
  have hw₂' : G.Adj w₂ (p_rest.getVert 1) := hget_1 ▸ hw₂i2
  let r : G.Walk a b :=
    p₁.append (Walk.cons hw₁i.symm (Walk.cons hw₁₂ (Walk.cons hw₂' p₃)))
  have hr_len : r.length = p.length + 1 := by
    simp only [r, Walk.length_append, Walk.length_cons]
    omega
  have hr_supp : r.support = p₁.support ++ w₁ :: w₂ :: p₃.support := by
    simp only [r, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hp_sub : (p₁.support ++ p₃.support).Sublist p.support := by
    rw [hsupp_p, hsupp_rest, ← List.append_assoc]
    exact (List.sublist_append_left p₁.support p_mid.support).append (List.Sublist.refl p₃.support)
  have hp₁₃_nodup : (p₁.support ++ p₃.support).Nodup := hp.support_nodup.sublist hp_sub
  have hw₁₂_ne : w₁ ≠ w₂ := hw₁₂.ne
  have hdisj : ∀ z ∈ ([w₁, w₂] : List α), z ∉ p₁.support ++ p₃.support := by
    intro z hz hmem
    have hz_p : z ∈ p.support := hp_sub.mem hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hw₁ hz_p
    · exact hw₂ hz_p
  have h12_nodup : ([w₁, w₂] ++ (p₁.support ++ p₃.support)).Nodup :=
    List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨by simp [hw₁₂_ne], List.nodup_singleton w₂⟩, hp₁₃_nodup,
        fun z hz z' hz' heq => hdisj z hz (heq ▸ hz')⟩
  have hr_perm : r.support.Perm ([w₁, w₂] ++ (p₁.support ++ p₃.support)) := by
    rw [hr_supp]
    have hassoc : p₁.support ++ w₁ :: w₂ :: p₃.support = p₁.support ++ ([w₁, w₂] ++ p₃.support) := by
      simp
    rw [hassoc]
    have hperm := List.Perm.append_right p₃.support
      (List.perm_append_comm : (p₁.support ++ [w₁, w₂]).Perm ([w₁, w₂] ++ p₁.support))
    simpa [List.append_assoc] using hperm
  have hr_nodup : r.support.Nodup := hr_perm.nodup_iff.mpr h12_nodup
  have hle := hmax a b r (Walk.IsPath.mk' hr_nodup)
  omega

omit [Fintype α] [DecidableEq α] in
/-- Symmetric left stride-2 exclusion: if `w₁ ~ w₂` outside `P` and `w₁ ~ p_i`, then
`w₂` cannot be adjacent to `p_{i-2}`. -/
lemma longestPath_not_adj_stride_two_left_of_adj_in_compl {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₁ : w₁ ∉ p.support) (hw₂ : w₂ ∉ p.support) (hw₁₂ : G.Adj w₁ w₂)
    {i : ℕ} (hi2 : 2 ≤ i) (hiL : i ≤ p.length) (hw₁i : G.Adj w₁ (p.getVert i)) :
    ¬ G.Adj w₂ (p.getVert (i - 2)) := by
  intro hw₂i2
  have hbad := longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hw₂ hw₁ hw₁₂.symm
    (i := i - 2) (by omega) hw₂i2
  have hstep : i - 2 + 2 = i := by omega
  exact hbad (hstep ▸ hw₁i)

/-! ## Section 4: Component Attachment Sets & Closed-Neighborhood Bound -/

/-- Neighbors of `w` lying on the path `p`. -/
noncomputable def pathNbrs (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w : α) : Finset α :=
  (G.neighborFinset w).filter fun x => x ∈ p.support

/-- Path vertices having at least one neighbor in `H`. -/
noncomputable def attachSet (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (H : Finset α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun x => x ∈ p.support ∧ ∃ u ∈ H, G.Adj u x

/-- Path vertices adjacent either to `w` or to a neighbor of `w` inside `H`. -/
noncomputable def closedNbhdAttach (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (H : Finset α) (w : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun x => x ∈ p.support ∧ (G.Adj w x ∨ ∃ w' ∈ H, G.Adj w w' ∧ G.Adj w' x)

/-- Second neighbors of `w` lying inside `H`. -/
noncomputable def compN2 (G : SimpleGraph α) [DecidableRel G.Adj]
    (H : Finset α) (w : α) : Finset α :=
  (secondNeighbors G w).filter fun u => u ∈ H

lemma mem_pathNbrs {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {w x : α} :
    x ∈ pathNbrs G p w ↔ G.Adj w x ∧ x ∈ p.support := by
  simp [pathNbrs, G.mem_neighborFinset]

lemma mem_attachSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {H : Finset α} {x : α} :
    x ∈ attachSet G p H ↔ x ∈ p.support ∧ ∃ u ∈ H, G.Adj u x := by
  classical
  simp [attachSet]

lemma mem_closedNbhdAttach {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {H : Finset α} {w x : α} :
    x ∈ closedNbhdAttach G p H w ↔
      x ∈ p.support ∧ (G.Adj w x ∨ ∃ w' ∈ H, G.Adj w w' ∧ G.Adj w' x) := by
  classical
  simp [closedNbhdAttach]

lemma mem_compN2 {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : Finset α} {w u : α} :
    u ∈ compN2 G H w ↔ u ∈ secondNeighbors G w ∧ u ∈ H := by
  simp [compN2]

lemma card_pathNbrs_eq_filter_index {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (w : α) :
    ((Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)).card =
      (pathNbrs G p w).card := by
  refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
  · intro i hi
    exact mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hi).2, Walk.getVert_mem_support p _⟩
  · intro i hi j hj heq
    have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact getVert_inj_of_isPath hp hi' hj' heq
  · intro x hx
    obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hx
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwx⟩, hi_eq⟩

lemma card_secondNeighbors_on_path_nonAttach_ge_deg_add_one
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) (hne : (pathNbrs G p w).Nonempty) :
    (pathNbrs G p w).card + 1 ≤
      ((secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p (complComp G p w₀)).card := by
  classical
  let H := complComp G p w₀
  have hw_nmem : w ∉ p.support := complComp_disjoint_support hw
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = (pathNbrs G p w).card := card_pathNbrs_eq_filter_index hp w
  have hI_ne : I.Nonempty := by
    rw [← Finset.card_pos, hI_card]
    exact Finset.card_pos.mpr hne
  have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  let imax := I.max' hI_ne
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
  have hS_sub : S ⊆
      (secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_pred
    · have hv_supp : p.getVert (imax + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hvw : p.getVert (imax + 1) ≠ w := fun heq => hw_nmem (heq ▸ hv_supp)
      have hnadj : ¬ G.Adj w (p.getVert (imax + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem himax_lt himax_adj
      have hpath_edge : G.Adj (p.getVert imax) (p.getVert (imax + 1)) :=
        p.adj_getVert_succ himax_lt
      have hnatt : p.getVert (imax + 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, u, hu_H, hu_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu_H
        exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
          himax_lt himax_adj hu_adj
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert imax, himax_adj, hpath_edge⟩,
          hv_supp, hnatt⟩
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
      have hnatt : p.getVert (i - 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, u, hu_H, hu_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu_H
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
          (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hu_adj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert i, hwi, hpath_edge⟩, hv_supp, hnatt⟩
  have hS_card : S.card = I.card + 1 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hp_imax1_nmem, hpred_card]
  have hc := Finset.card_le_card hS_sub
  dsimp only [H] at hc
  omega

/-- Closed-neighborhood attachment bound: for `w ∈ H` with at least one neighbor on `P`,
`|N_H[w] → P| + 1 + |N_2(w) ∩ H| ≤ σ(G)`. -/
theorem card_attach_closedNbhd_add_compN2_le_sigma_sub_one [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) (hne : (pathNbrs G p w).Nonempty) :
    (closedNbhdAttach G p (complComp G p w₀) w).card + 1 +
      (compN2 G (complComp G p w₀) w).card ≤ secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let B := (secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H
  let A₁ := closedNbhdAttach G p H w \ pathNbrs G p w
  let C := compN2 G H w
  have hw_nmem : w ∉ p.support := complComp_disjoint_support hw
  have hB_sub : B ⊆ secondNeighbors G w := Finset.filter_subset _ _
  have hA₁_sub : A₁ ⊆ secondNeighbors G w := by
    intro x hx
    have hx_cl := (Finset.mem_sdiff.mp hx).1
    have hx_nP := (Finset.mem_sdiff.mp hx).2
    obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx_cl
    have hxw : x ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj w x := fun hadj => hx_nP (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
    rcases hdisj with hadj | ⟨w', _, hww', hw'x⟩
    · exact absurd hadj hnadj
    · exact mem_secondNeighbors.mpr ⟨hxw, hnadj, w', hww', hw'x⟩
  have hC_sub : C ⊆ secondNeighbors G w := Finset.filter_subset _ _
  have hBA_disj : Disjoint B A₁ := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    have hnotatt : x ∉ attachSet G p H := (Finset.mem_filter.mp hxB).2.2
    have hx_cl := (Finset.mem_sdiff.mp hxA).1
    have hx_nP := (Finset.mem_sdiff.mp hxA).2
    obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx_cl
    rcases hdisj with hadj | ⟨w', hw'H, _, hw'x⟩
    · exact hx_nP (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
    · exact hnotatt (mem_attachSet.mpr ⟨hx_supp, w', hw'H, hw'x⟩)
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact complComp_disjoint_support (mem_compN2.mp hxC).2 (Finset.mem_filter.mp hxB).2.1
  have hAC_disj : Disjoint A₁ C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    have hx_supp := (mem_closedNbhdAttach.mp (Finset.mem_sdiff.mp hxA).1).1
    exact complComp_disjoint_support (mem_compN2.mp hxC).2 hx_supp
  have hsub_union : B ∪ (A₁ ∪ C) ⊆ secondNeighbors G w :=
    Finset.union_subset hB_sub (Finset.union_subset hA₁_sub hC_sub)
  have hcard_union : B.card + A₁.card + C.card ≤ secondSmallestDegree G := by
    have hdisj_BAC : Disjoint B (A₁ ∪ C) := Finset.disjoint_union_right.mpr ⟨hBA_disj, hBC_disj⟩
    have hc := Finset.card_le_card hsub_union
    rw [Finset.card_union_of_disjoint hdisj_BAC, Finset.card_union_of_disjoint hAC_disj,
      ← add_assoc] at hc
    exact hc.trans (card_secondNeighbors_le_sigma G h hσ w)
  have hP_sub_cl : pathNbrs G p w ⊆ closedNbhdAttach G p H w := by
    intro x hx
    obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hx
    exact mem_closedNbhdAttach.mpr ⟨hx_supp, Or.inl hwx⟩
  have hcl_split : (pathNbrs G p w).card + A₁.card = (closedNbhdAttach G p H w).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hP_sub_cl
  have hB_ge := card_secondNeighbors_on_path_nonAttach_ge_deg_add_one hmax hp hlen hw hne
  dsimp only [H, B, A₁, C] at hcard_union hcl_split
  omega

/-! ## Section 5: Edge-Degree Sum Bound -/

/-- For any edge `w ~ w'` inside a component `H` of `G - V(P)`,
`d_P(w) + d_P(w') + |N_2(w) ∩ H| ≤ σ(G)`. -/
theorem degP_add_degP_le_sigma_of_adj_in_complComp [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w w' : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) (hw' : w' ∈ complComp G p w₀) (hww' : G.Adj w w') :
    (pathNbrs G p w).card + (pathNbrs G p w').card +
      (compN2 G (complComp G p w₀) w).card ≤ secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  have hw_nmem : w ∉ p.support := complComp_disjoint_support hw
  have hw'_nmem : w' ∉ p.support := complComp_disjoint_support hw'
  by_cases hne : (pathNbrs G p w).Nonempty
  · let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
    let I_both := I.filter fun i => G.Adj w' (p.getVert i)
    have hI_card : I.card = (pathNbrs G p w).card := card_pathNbrs_eq_filter_index hp w
    have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
      intro i hi
      have hm := Finset.mem_filter.mp hi
      have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
      have h0 : i ≠ 0 := fun h0 =>
        longestPath_not_adj_start_of_not_mem hmax hp hlen hw_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
      have hL : i ≠ p.length := fun hL =>
        longestPath_not_adj_end_of_not_mem hmax hp hlen hw_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
      omega
    have hIb_card : I_both.card = (pathNbrs G p w ∩ pathNbrs G p w').card := by
      refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
      · intro i hi
        have hm := Finset.mem_filter.mp hi
        have hi_supp : p.getVert i ∈ p.support := Walk.getVert_mem_support p _
        exact Finset.mem_inter.mpr
          ⟨mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hm.1).2, hi_supp⟩,
           mem_pathNbrs.mpr ⟨hm.2, hi_supp⟩⟩
      · intro i hi j hj heq
        have hiI := (Finset.mem_filter.mp hi).1
        have hjI := (Finset.mem_filter.mp hj).1
        have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiI).1)
        have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjI).1)
        exact getVert_inj_of_isPath hp hi_le hj_le heq
      · intro x hx
        obtain ⟨hxw, hxw'⟩ := Finset.mem_inter.mp hx
        obtain ⟨hadjw, hx_supp⟩ := mem_pathNbrs.mp hxw
        have hadjw' := (mem_pathNbrs.mp hxw').1
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hadjw⟩,
           hi_eq ▸ hadjw'⟩, hi_eq⟩
    let B_left := I.image fun i => p.getVert (i - 1)
    let B_right := I_both.image fun i => p.getVert (i + 1)
    let A_only := pathNbrs G p w' \ pathNbrs G p w
    let C := compN2 G H w
    have hB_left_card : B_left.card = I.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i hi
      have hj_b := hI_bounds j hj
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hB_right_card : B_right.card = I_both.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i (Finset.mem_filter.mp hi).1
      have hj_b := hI_bounds j (Finset.mem_filter.mp hj).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hB_left_sub : B_left ⊆
        (secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hi_b := hI_bounds i hiI
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
      have hx_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
      have hxw : p.getVert (i - 1) ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
        intro hadj
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem (by omega) hadj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h := p.adj_getVert_succ (i := i - 1) (by omega)
        have hstep : i - 1 + 1 = i := by omega
        exact (hstep ▸ h).symm
      have hnatt : p.getVert (i - 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, u, hu_H, hu_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu_H
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
          (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hu_adj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxw, hnadj, p.getVert i, hwi, hpath_edge⟩, hx_supp, hnatt⟩
    have hB_right_sub : B_right ⊆
        (secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiIb, rfl⟩ := Finset.mem_image.mp hx
      have hiI := (Finset.mem_filter.mp hiIb).1
      have hi_b := hI_bounds i hiI
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
      have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hxw : p.getVert (i + 1) ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem hi_b.2 hwi
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi_b.2
      have hnatt : p.getVert (i + 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, u, hu_H, hu_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu_H
        exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
          hi_b.2 hwi hu_adj
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxw, hnadj, p.getVert i, hwi, hpath_edge⟩, hx_supp, hnatt⟩
    have hBLR_disj : Disjoint B_left B_right := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hxL
      obtain ⟨i, hiIb, hi_eq⟩ := Finset.mem_image.mp hxR
      have hiI := (Finset.mem_filter.mp hiIb).1
      have hj_b := hI_bounds j hjI
      have hi_b := hI_bounds i hiI
      have heq_idx : j - 1 = i + 1 :=
        getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
      have hj_eq_i2 : j = i + 2 := by omega
      have hw'i : G.Adj w' (p.getVert i) := (Finset.mem_filter.mp hiIb).2
      have hwj : G.Adj w (p.getVert (i + 2)) := hj_eq_i2 ▸ (Finset.mem_filter.mp hjI).2
      exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hw'_nmem hw_nmem hww'.symm
        (by omega) hw'i hwj
    have hA_sub : A_only ⊆ secondNeighbors G w := by
      intro x hx
      have hxw' := (Finset.mem_sdiff.mp hx).1
      have hnxw := (Finset.mem_sdiff.mp hx).2
      obtain ⟨hw'x, hx_supp⟩ := mem_pathNbrs.mp hxw'
      have hxw : x ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj w x := fun hadj => hnxw (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
      exact mem_secondNeighbors.mpr ⟨hxw, hnadj, w', hww', hw'x⟩
    have hC_sub : C ⊆ secondNeighbors G w := Finset.filter_subset _ _
    have hBLA_disj : Disjoint B_left A_only := by
      rw [Finset.disjoint_left]
      intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_left_sub hxB)).2.2
      obtain ⟨hw'x, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
      exact hnatt (mem_attachSet.mpr ⟨hx_supp, w', hw', hw'x⟩)
    have hBRA_disj : Disjoint B_right A_only := by
      rw [Finset.disjoint_left]
      intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_right_sub hxB)).2.2
      obtain ⟨hw'x, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
      exact hnatt (mem_attachSet.mpr ⟨hx_supp, w', hw', hw'x⟩)
    have hBLC_disj : Disjoint B_left C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact complComp_disjoint_support (mem_compN2.mp hxC).2
        (Finset.mem_filter.mp (hB_left_sub hxB)).2.1
    have hBRC_disj : Disjoint B_right C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact complComp_disjoint_support (mem_compN2.mp hxC).2
        (Finset.mem_filter.mp (hB_right_sub hxB)).2.1
    have hAC_disj : Disjoint A_only C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      have hx_supp := (mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1).2
      exact complComp_disjoint_support (mem_compN2.mp hxC).2 hx_supp
    have hsub_tot : B_left ∪ (B_right ∪ (A_only ∪ C)) ⊆ secondNeighbors G w :=
      Finset.union_subset ((hB_left_sub.trans (Finset.filter_subset _ _)))
        (Finset.union_subset ((hB_right_sub.trans (Finset.filter_subset _ _)))
          (Finset.union_subset hA_sub hC_sub))
    have hc_tot := (Finset.card_le_card hsub_tot).trans (card_secondNeighbors_le_sigma G h hσ w)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hBLR_disj, Finset.disjoint_union_right.mpr ⟨hBLA_disj, hBLC_disj⟩⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hBRA_disj, hBRC_disj⟩),
        Finset.card_union_of_disjoint hAC_disj] at hc_tot
    have hsplit : A_only.card + (pathNbrs G p w' ∩ pathNbrs G p w).card =
        (pathNbrs G p w').card :=
      Finset.card_sdiff_add_card_inter (pathNbrs G p w') (pathNbrs G p w)
    rw [Finset.inter_comm] at hsplit
    dsimp only [H, C] at hc_tot
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP0 : (pathNbrs G p w).card = 0 := by simp [hne]
    have hPw'_sub : pathNbrs G p w' ⊆ secondNeighbors G w := by
      intro x hx
      obtain ⟨hw'x, hx_supp⟩ := mem_pathNbrs.mp hx
      have hxw : x ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj w x := fun hadj => by
        have hx_in : x ∈ pathNbrs G p w := mem_pathNbrs.mpr ⟨hadj, hx_supp⟩
        rw [hne] at hx_in
        simp at hx_in
      exact mem_secondNeighbors.mpr ⟨hxw, hnadj, w', hww', hw'x⟩
    have hC_sub : compN2 G H w ⊆ secondNeighbors G w := Finset.filter_subset _ _
    have hdisj : Disjoint (pathNbrs G p w') (compN2 G H w) := by
      rw [Finset.disjoint_left]
      intro x hxP hxC
      exact complComp_disjoint_support (mem_compN2.mp hxC).2 (mem_pathNbrs.mp hxP).2
    have hsub := Finset.union_subset hPw'_sub hC_sub
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    dsimp only [H] at hc
    omega

/-! ## Section 6: Component Size Lower Bounds -/

lemma complComp_deg_eq_add_pathNbrs {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b w₀ w : α} {p : G.Walk a b} (hw : w ∈ complComp G p w₀) :
    G.degree w = ((G.neighborFinset w).filter fun u => u ∈ complComp G p w₀).card +
      (pathNbrs G p w).card := by
  classical
  let H := complComp G p w₀
  let NH := (G.neighborFinset w).filter fun u => u ∈ H
  have hpart : G.neighborFinset w = NH ∪ pathNbrs G p w := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset, NH, pathNbrs, H]
    constructor
    · intro hwu
      by_cases hu_supp : u ∈ p.support
      · exact Or.inr ⟨hwu, hu_supp⟩
      · exact Or.inl ⟨hwu, complComp_adj_mem hw hu_supp hwu⟩
    · rintro (⟨hwu, _⟩ | ⟨hwu, _⟩) <;> exact hwu
  have hdisj : Disjoint NH (pathNbrs G p w) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have huH : u ∈ H := (Finset.mem_filter.mp hu1).2
    exact complComp_disjoint_support huH (mem_pathNbrs.mp hu2).2
  rw [← G.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
  simp only [NH, H]
  rw [Finset.filter_union]
  have hNH_eq : NH.filter (fun u => u ∈ complComp G p w₀) = NH := by
    ext u
    simp only [Finset.mem_filter, NH, H, and_iff_left_iff_imp]
    intro hu
    exact hu.2
  have hP_empty : (pathNbrs G p w).filter (fun u => u ∈ complComp G p w₀) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u hu huH
    exact complComp_disjoint_support huH (mem_pathNbrs.mp hu).2
  have hNH_sub_back : NH.filter (fun u => u ∈ complComp G p w₀) =
      (G.neighborFinset w).filter (fun u => u ∈ complComp G p w₀) := by
    rw [hNH_eq]
  simp only [NH] at hNH_eq hP_empty ⊢
  rw [hNH_eq, hP_empty, Finset.union_empty]

/-- No component `H` of `G - V(P)` can have size `2` when `3 ≤ σ(G)` and `δ(G) ≥ 2`. -/
theorem complComp_card_ne_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (hδ : ∀ v : α, 2 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L) :
    (complComp G p w₀).card ≠ 2 := by
  classical
  intro hcard2
  let H := complComp G p w₀
  obtain ⟨w₁, w₂, hw₁₂, hH_eq⟩ := Finset.card_eq_two.mp hcard2
  have hw₁_H : w₁ ∈ H := by dsimp only [H]; rw [hH_eq]; simp
  have hw₂_H : w₂ ∈ H := by dsimp only [H]; rw [hH_eq]; simp
  have hw₁_nmem : w₁ ∉ p.support := complComp_disjoint_support hw₁_H
  have hw₂_nmem : w₂ ∉ p.support := complComp_disjoint_support hw₂_H
  have hadj₁₂ : G.Adj w₁ w₂ := by
    obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw₁_H hw₂_H
    cases q with
    | nil => exact absurd rfl hw₁₂
    | @cons _ y _ hw₁y q' =>
        have hy_H : y ∈ H := complComp_adj_mem hw₁_H (hq_disj y (by simp)) hw₁y
        have hy_cases : y = w₁ ∨ y = w₂ := by
          have : y ∈ ({w₁, w₂} : Finset α) := hH_eq ▸ hy_H
          simpa using this
        rcases hy_cases with h_eq | h_eq
        · exact absurd h_eq.symm hw₁y.ne
        · exact h_eq ▸ hw₁y
  have hNH_card : ∀ u ∈ H, ((G.neighborFinset u).filter fun v => v ∈ H).card = 1 := by
    intro u hu
    have hu_cases : u = w₁ ∨ u = w₂ := by
      have : u ∈ ({w₁, w₂} : Finset α) := hH_eq ▸ hu
      simpa using this
    rcases hu_cases with h_eq | h_eq
    · rw [h_eq]
      have heq : (G.neighborFinset w₁).filter (fun v => v ∈ H) = {w₂} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton, G.mem_neighborFinset]
        constructor
        · rintro ⟨hwv, hvH⟩
          have hv_cases : v = w₁ ∨ v = w₂ := by
            have : v ∈ ({w₁, w₂} : Finset α) := hH_eq ▸ hvH
            simpa using this
          rcases hv_cases with hv1 | hv2
          · exact absurd hv1.symm hwv.ne
          · exact hv2
        · intro hv2
          rw [hv2]
          exact ⟨hadj₁₂, hw₂_H⟩
      rw [heq, Finset.card_singleton]
    · rw [h_eq]
      have heq : (G.neighborFinset w₂).filter (fun v => v ∈ H) = {w₁} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton, G.mem_neighborFinset]
        constructor
        · rintro ⟨hwv, hvH⟩
          have hv_cases : v = w₁ ∨ v = w₂ := by
            have : v ∈ ({w₁, w₂} : Finset α) := hH_eq ▸ hvH
            simpa using this
          rcases hv_cases with hv1 | hv2
          · exact hv1
          · exact absurd hv2.symm hwv.ne
        · intro hv1
          rw [hv1]
          exact ⟨hadj₁₂.symm, hw₁_H⟩
      rw [heq, Finset.card_singleton]
  have hdeg₁ : G.degree w₁ = 1 + (pathNbrs G p w₁).card := by
    rw [complComp_deg_eq_add_pathNbrs hw₁_H, hNH_card w₁ hw₁_H]
  have hdeg₂ : G.degree w₂ = 1 + (pathNbrs G p w₂).card := by
    rw [complComp_deg_eq_add_pathNbrs hw₂_H, hNH_card w₂ hw₂_H]
  have hsum_P := degP_add_degP_le_sigma_of_adj_in_complComp G h hσ hmax hp hlen hw₁_H hw₂_H hadj₁₂
  by_cases hd₁ : secondSmallestDegree G ≤ G.degree w₁
  · by_cases hd₂ : secondSmallestDegree G ≤ G.degree w₂
    · omega
    · -- Symmetric: w₂ has degree < σ, w₁ has degree ≥ σ
      have hd₂_lt : G.degree w₂ < secondSmallestDegree G := Nat.lt_of_not_le hd₂
      have hPw₂_pos : 1 ≤ (pathNbrs G p w₂).card := by have := hδ w₂; omega
      have hPw₁_ge : secondSmallestDegree G - 1 ≤ (pathNbrs G p w₁).card := by omega
      have hPw₂_eq1 : (pathNbrs G p w₂).card = 1 := by omega
      have hPw₁_eq : (pathNbrs G p w₁).card = secondSmallestDegree G - 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (pathNbrs G p w₂).card)
      obtain ⟨hw₂x, hx_supp⟩ := mem_pathNbrs.mp hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hw₂i : G.Adj w₂ (p.getVert i) := hi_eq ▸ hw₂x
      obtain ⟨hi2, hiL2⟩ := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hw₂_nmem hw₁_nmem
        hadj₁₂.symm hi_le hw₂i
      by_cases hadj₁i : G.Adj w₁ (p.getVert i)
      · let I := (Finset.range (p.length + 1)).filter fun j => G.Adj w₁ (p.getVert j)
        have hI_card : I.card = secondSmallestDegree G - 1 := by
          rw [card_pathNbrs_eq_filter_index hp w₁, hPw₁_eq]
        have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj₁i⟩
        have hI_bounds : ∀ j ∈ I, 2 ≤ j ∧ j + 2 ≤ p.length := fun j hj => by
          have hm := Finset.mem_filter.mp hj
          exact longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hw₁_nmem hw₂_nmem hadj₁₂
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)) hm.2
        have hnadj_ip2 : i + 2 ∉ I := fun hmem =>
          longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hw₂_nmem hw₁_nmem
            hadj₁₂.symm (by omega) hw₂i (Finset.mem_filter.mp hmem).2
        have hnadj_im2 : i - 2 ∉ I := fun hmem =>
          longestPath_not_adj_stride_two_left_of_adj_in_compl hmax hp hlen hw₂_nmem hw₁_nmem
            hadj₁₂.symm hi2 hi_le hw₂i (Finset.mem_filter.mp hmem).2
        have hnadj_ip1 : i + 1 ∉ I := fun hmem =>
          longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega) hadj₁i
            (Finset.mem_filter.mp hmem).2
        have hnadj_im1 : i - 1 ∉ I := fun hmem => by
          have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega)
            (Finset.mem_filter.mp hmem).2
          have hstep : i - 1 + 1 = i := by omega
          exact hbad (hstep ▸ hadj₁i)
        let predImg := I.image fun j => p.getVert (j - 1)
        have hpred_card : predImg.card = I.card := by
          refine Finset.card_image_of_injOn ?_
          intro j hj k hk heq
          have hjb := hI_bounds j hj
          have hkb := hI_bounds k hk
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
        have hpred_sub : predImg ⊆ secondNeighbors G w₁ := by
          intro v hv
          obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hv
          have hjb := hI_bounds j hjI
          have hwj := (Finset.mem_filter.mp hjI).2
          have hv_supp := Walk.getVert_mem_support p (j - 1)
          have hnadj : ¬ G.Adj w₁ (p.getVert (j - 1)) := fun h => by
            have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega) h
            have hstep : j - 1 + 1 = j := by omega
            exact hbad (hstep ▸ hwj)
          have hpe : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
            have h := p.adj_getVert_succ (i := j - 1) (by omega)
            have hstep : j - 1 + 1 = j := by omega
            exact (hstep ▸ h).symm
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₁_nmem (heq ▸ hv_supp), hnadj, p.getVert j, hwj, hpe⟩
        let m := I.max' hI_ne
        have hm_mem : m ∈ I := Finset.max'_mem I hI_ne
        have hm_b := hI_bounds m hm_mem
        have hm_adj : G.Adj w₁ (p.getVert m) := (Finset.mem_filter.mp hm_mem).2
        have hp_m1_in : p.getVert (m + 1) ∈ secondNeighbors G w₁ := by
          have hv_supp := Walk.getVert_mem_support p (m + 1)
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₁_nmem (heq ▸ hv_supp),
             longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega) hm_adj,
             p.getVert m, hm_adj, p.adj_getVert_succ (by omega)⟩
        have hp_m1_npred : p.getVert (m + 1) ∉ predImg := by
          intro hmem
          obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
          have hjb := hI_bounds j hjI
          have hj_le : j ≤ m := Finset.le_max' I j hjI
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
        by_cases him : i < m
        · have hp_i1_in : p.getVert (i + 1) ∈ secondNeighbors G w₁ := by
            have hv_supp := Walk.getVert_mem_support p (i + 1)
            exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₁_nmem (heq ▸ hv_supp),
               longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega) hadj₁i,
               p.getVert i, hadj₁i, p.adj_getVert_succ (by omega)⟩
          have hp_i1_npred : p.getVert (i + 1) ∉ predImg := by
            intro hmem
            obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
            have hjb := hI_bounds j hjI
            have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
            have hj_eq : j = i + 2 := by omega
            exact hnadj_ip2 (hj_eq ▸ hjI)
          have hne_i1_m1 : p.getVert (i + 1) ≠ p.getVert (m + 1) := fun heq => by
            have := getVert_inj_of_isPath hp (by omega) (by omega) heq
            omega
          have hS_sub : insert (p.getVert (i + 1)) (insert (p.getVert (m + 1)) predImg) ⊆
              secondNeighbors G w₁ :=
            Finset.insert_subset_iff.mpr ⟨hp_i1_in,
              Finset.insert_subset_iff.mpr ⟨hp_m1_in, hpred_sub⟩⟩
          have hc := (Finset.card_le_card hS_sub).trans (card_secondNeighbors_le_sigma G h hσ w₁)
          rw [Finset.card_insert_of_notMem (by simp [hne_i1_m1, hp_i1_npred]),
              Finset.card_insert_of_notMem hp_m1_npred, hpred_card] at hc
          omega
        · have hm_eq : i = m := by
            have := Finset.le_max' I i hiI
            omega
          have herase_ne : (I.erase i).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hiI]
            omega
          let m' := (I.erase i).max' herase_ne
          have hm'_mem_erase : m' ∈ I.erase i := Finset.max'_mem (I.erase i) herase_ne
          have hm'_mem : m' ∈ I := (Finset.mem_erase.mp hm'_mem_erase).2
          have hm'_ne : m' ≠ i := (Finset.mem_erase.mp hm'_mem_erase).1
          have hm'_lt : m' < i := by
            have := Finset.le_max' I m' hm'_mem
            omega
          have hm'_b := hI_bounds m' hm'_mem
          have hm'_adj : G.Adj w₁ (p.getVert m') := (Finset.mem_filter.mp hm'_mem).2
          have hm'_lt2 : m' + 2 < i := by
            have hne1 : m' ≠ i - 1 := fun heq => hnadj_im1 (heq ▸ hm'_mem)
            have hne2 : m' ≠ i - 2 := fun heq => hnadj_im2 (heq ▸ hm'_mem)
            omega
          have hp_m'1_in : p.getVert (m' + 1) ∈ secondNeighbors G w₁ := by
            have hv_supp := Walk.getVert_mem_support p (m' + 1)
            exact mem_secondNeighbors.mpr
              ⟨fun heq => hw₁_nmem (heq ▸ hv_supp),
               longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₁_nmem (by omega) hm'_adj,
               p.getVert m', hm'_adj, p.adj_getVert_succ (by omega)⟩
          have hp_m'1_npred : p.getVert (m' + 1) ∉ predImg := by
            intro hmem
            obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
            have hjb := hI_bounds j hjI
            have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
            by_cases hj_i : j = i
            · omega
            · have hj_le : j ≤ m' := Finset.le_max' (I.erase i) j (Finset.mem_erase.mpr ⟨hj_i, hjI⟩)
              omega
          have hne_m'1_m1 : p.getVert (m' + 1) ≠ p.getVert (m + 1) := fun heq => by
            have := getVert_inj_of_isPath hp (by omega) (by omega) heq
            omega
          have hS_sub : insert (p.getVert (m' + 1)) (insert (p.getVert (m + 1)) predImg) ⊆
              secondNeighbors G w₁ :=
            Finset.insert_subset_iff.mpr ⟨hp_m'1_in,
              Finset.insert_subset_iff.mpr ⟨hp_m1_in, hpred_sub⟩⟩
          have hc := (Finset.card_le_card hS_sub).trans (card_secondNeighbors_le_sigma G h hσ w₁)
          rw [Finset.card_insert_of_notMem (by simp [hne_m'1_m1, hp_m'1_npred]),
              Finset.card_insert_of_notMem hp_m1_npred, hpred_card] at hc
          omega
      · have hpi_N2 : p.getVert i ∈ secondNeighbors G w₁ := by
          have hv_supp := Walk.getVert_mem_support p i
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₁_nmem (heq ▸ hv_supp), hadj₁i, w₂, hadj₁₂, hw₂i⟩
        have hpi_att : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p i, w₂, hw₂_H, hw₂i⟩
        let B := (secondNeighbors G w₁).filter fun v => v ∈ p.support ∧ v ∉ attachSet G p H
        have hB_ge := card_secondNeighbors_on_path_nonAttach_ge_deg_add_one hmax hp hlen hw₁_H
          (Finset.card_pos.mp (by omega))
        have hpi_nmem_B : p.getVert i ∉ B := fun hmem => (Finset.mem_filter.mp hmem).2.2 hpi_att
        have hsub : insert (p.getVert i) B ⊆ secondNeighbors G w₁ :=
          Finset.insert_subset_iff.mpr ⟨hpi_N2, Finset.filter_subset _ _⟩
        have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w₁)
        rw [Finset.card_insert_of_notMem hpi_nmem_B] at hc
        dsimp only [B, H] at hB_ge hc
        omega
  · -- w₁ has degree < σ; by card_degree_lt_sigma_le_one, w₂ has degree ≥ σ
    have hd₁_lt : G.degree w₁ < secondSmallestDegree G := Nat.lt_of_not_le hd₁
    have hd₂_ge : secondSmallestDegree G ≤ G.degree w₂ := by
      by_contra hlt₂
      have hsub : ({w₁, w₂} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁_lt⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt₂⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hw₁₂] at hc
      omega
    have hPw₁_pos : 1 ≤ (pathNbrs G p w₁).card := by have := hδ w₁; omega
    have hPw₂_ge : secondSmallestDegree G - 1 ≤ (pathNbrs G p w₂).card := by omega
    have hPw₁_eq1 : (pathNbrs G p w₁).card = 1 := by omega
    have hPw₂_eq : (pathNbrs G p w₂).card = secondSmallestDegree G - 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (pathNbrs G p w₁).card)
    obtain ⟨hw₁x, hx_supp⟩ := mem_pathNbrs.mp hx
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
    have hw₁i : G.Adj w₁ (p.getVert i) := hi_eq ▸ hw₁x
    obtain ⟨hi2, hiL2⟩ := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hw₁_nmem hw₂_nmem
      hadj₁₂ hi_le hw₁i
    by_cases hadj₂i : G.Adj w₂ (p.getVert i)
    · let I := (Finset.range (p.length + 1)).filter fun j => G.Adj w₂ (p.getVert j)
      have hI_card : I.card = secondSmallestDegree G - 1 := by
        rw [card_pathNbrs_eq_filter_index hp w₂, hPw₂_eq]
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj₂i⟩
      have hI_bounds : ∀ j ∈ I, 2 ≤ j ∧ j + 2 ≤ p.length := fun j hj => by
        have hm := Finset.mem_filter.mp hj
        exact longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hw₂_nmem hw₁_nmem hadj₁₂.symm
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)) hm.2
      have hnadj_ip2 : i + 2 ∉ I := fun hmem =>
        longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hw₁_nmem hw₂_nmem
          hadj₁₂ (by omega) hw₁i (Finset.mem_filter.mp hmem).2
      have hnadj_im2 : i - 2 ∉ I := fun hmem =>
        longestPath_not_adj_stride_two_left_of_adj_in_compl hmax hp hlen hw₁_nmem hw₂_nmem
          hadj₁₂ hi2 hi_le hw₁i (Finset.mem_filter.mp hmem).2
      have hnadj_im1 : i - 1 ∉ I := fun hmem => by
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₂_nmem (by omega)
          (Finset.mem_filter.mp hmem).2
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hadj₂i)
      let predImg := I.image fun j => p.getVert (j - 1)
      have hpred_card : predImg.card = I.card := by
        refine Finset.card_image_of_injOn ?_
        intro j hj k hk heq
        have hjb := hI_bounds j hj
        have hkb := hI_bounds k hk
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
        omega
      have hpred_sub : predImg ⊆ secondNeighbors G w₂ := by
        intro v hv
        obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hv
        have hjb := hI_bounds j hjI
        have hwj := (Finset.mem_filter.mp hjI).2
        have hv_supp := Walk.getVert_mem_support p (j - 1)
        have hnadj : ¬ G.Adj w₂ (p.getVert (j - 1)) := fun h => by
          have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₂_nmem (by omega) h
          have hstep : j - 1 + 1 = j := by omega
          exact hbad (hstep ▸ hwj)
        have hpe : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
          have h := p.adj_getVert_succ (i := j - 1) (by omega)
          have hstep : j - 1 + 1 = j := by omega
          exact (hstep ▸ h).symm
        exact mem_secondNeighbors.mpr
          ⟨fun heq => hw₂_nmem (heq ▸ hv_supp), hnadj, p.getVert j, hwj, hpe⟩
      let m := I.max' hI_ne
      have hm_mem : m ∈ I := Finset.max'_mem I hI_ne
      have hm_b := hI_bounds m hm_mem
      have hm_adj : G.Adj w₂ (p.getVert m) := (Finset.mem_filter.mp hm_mem).2
      have hp_m1_in : p.getVert (m + 1) ∈ secondNeighbors G w₂ := by
        have hv_supp := Walk.getVert_mem_support p (m + 1)
        exact mem_secondNeighbors.mpr
          ⟨fun heq => hw₂_nmem (heq ▸ hv_supp),
           longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₂_nmem (by omega) hm_adj,
           p.getVert m, hm_adj, p.adj_getVert_succ (by omega)⟩
      have hp_m1_npred : p.getVert (m + 1) ∉ predImg := by
        intro hmem
        obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
        have hjb := hI_bounds j hjI
        have hj_le : j ≤ m := Finset.le_max' I j hjI
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
        omega
      by_cases him : i < m
      · have hp_i1_in : p.getVert (i + 1) ∈ secondNeighbors G w₂ := by
          have hv_supp := Walk.getVert_mem_support p (i + 1)
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₂_nmem (heq ▸ hv_supp),
             longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₂_nmem (by omega) hadj₂i,
             p.getVert i, hadj₂i, p.adj_getVert_succ (by omega)⟩
        have hp_i1_npred : p.getVert (i + 1) ∉ predImg := by
          intro hmem
          obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
          have hjb := hI_bounds j hjI
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          have hj_eq : j = i + 2 := by omega
          exact hnadj_ip2 (hj_eq ▸ hjI)
        have hne_i1_m1 : p.getVert (i + 1) ≠ p.getVert (m + 1) := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
        have hS_sub : insert (p.getVert (i + 1)) (insert (p.getVert (m + 1)) predImg) ⊆
            secondNeighbors G w₂ :=
          Finset.insert_subset_iff.mpr ⟨hp_i1_in,
            Finset.insert_subset_iff.mpr ⟨hp_m1_in, hpred_sub⟩⟩
        have hc := (Finset.card_le_card hS_sub).trans (card_secondNeighbors_le_sigma G h hσ w₂)
        rw [Finset.card_insert_of_notMem (by simp [hne_i1_m1, hp_i1_npred]),
            Finset.card_insert_of_notMem hp_m1_npred, hpred_card] at hc
        omega
      · have hm_eq : i = m := by
          have := Finset.le_max' I i hiI
          omega
        have herase_ne : (I.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hiI]
          omega
        let m' := (I.erase i).max' herase_ne
        have hm'_mem_erase : m' ∈ I.erase i := Finset.max'_mem (I.erase i) herase_ne
        have hm'_mem : m' ∈ I := (Finset.mem_erase.mp hm'_mem_erase).2
        have hm'_ne : m' ≠ i := (Finset.mem_erase.mp hm'_mem_erase).1
        have hm'_lt : m' < i := by
          have := Finset.le_max' I m' hm'_mem
          omega
        have hm'_b := hI_bounds m' hm'_mem
        have hm'_adj : G.Adj w₂ (p.getVert m') := (Finset.mem_filter.mp hm'_mem).2
        have hm'_lt2 : m' + 2 < i := by
          have hne1 : m' ≠ i - 1 := fun heq => hnadj_im1 (heq ▸ hm'_mem)
          have hne2 : m' ≠ i - 2 := fun heq => hnadj_im2 (heq ▸ hm'_mem)
          omega
        have hp_m'1_in : p.getVert (m' + 1) ∈ secondNeighbors G w₂ := by
          have hv_supp := Walk.getVert_mem_support p (m' + 1)
          exact mem_secondNeighbors.mpr
            ⟨fun heq => hw₂_nmem (heq ▸ hv_supp),
             longestPath_not_adj_consec_of_not_mem hmax hp hlen hw₂_nmem (by omega) hm'_adj,
             p.getVert m', hm'_adj, p.adj_getVert_succ (by omega)⟩
        have hp_m'1_npred : p.getVert (m' + 1) ∉ predImg := by
          intro hmem
          obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
          have hjb := hI_bounds j hjI
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hj_i : j = i
          · omega
          · have hj_le : j ≤ m' := Finset.le_max' (I.erase i) j (Finset.mem_erase.mpr ⟨hj_i, hjI⟩)
            omega
        have hne_m'1_m1 : p.getVert (m' + 1) ≠ p.getVert (m + 1) := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
        have hS_sub : insert (p.getVert (m' + 1)) (insert (p.getVert (m + 1)) predImg) ⊆
            secondNeighbors G w₂ :=
          Finset.insert_subset_iff.mpr ⟨hp_m'1_in,
            Finset.insert_subset_iff.mpr ⟨hp_m1_in, hpred_sub⟩⟩
        have hc := (Finset.card_le_card hS_sub).trans (card_secondNeighbors_le_sigma G h hσ w₂)
        rw [Finset.card_insert_of_notMem (by simp [hne_m'1_m1, hp_m'1_npred]),
            Finset.card_insert_of_notMem hp_m1_npred, hpred_card] at hc
        omega
    · have hpi_N2 : p.getVert i ∈ secondNeighbors G w₂ := by
        have hv_supp := Walk.getVert_mem_support p i
        exact mem_secondNeighbors.mpr
          ⟨fun heq => hw₂_nmem (heq ▸ hv_supp), hadj₂i, w₁, hadj₁₂.symm, hw₁i⟩
      have hpi_att : p.getVert i ∈ attachSet G p H :=
        mem_attachSet.mpr ⟨Walk.getVert_mem_support p i, w₁, hw₁_H, hw₁i⟩
      let B := (secondNeighbors G w₂).filter fun v => v ∈ p.support ∧ v ∉ attachSet G p H
      have hB_ge := card_secondNeighbors_on_path_nonAttach_ge_deg_add_one hmax hp hlen hw₂_H
        (Finset.card_pos.mp (by omega))
      have hpi_nmem_B : p.getVert i ∉ B := fun hmem => (Finset.mem_filter.mp hmem).2.2 hpi_att
      have hsub : insert (p.getVert i) B ⊆ secondNeighbors G w₂ :=
        Finset.insert_subset_iff.mpr ⟨hpi_N2, Finset.filter_subset _ _⟩
      have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w₂)
      rw [Finset.card_insert_of_notMem hpi_nmem_B] at hc
      dsimp only [B, H] at hB_ge hc
      omega

/-- Every component `H` of `G - V(P)` of size at least `2` has `2 * |V(H)| ≥ σ(G) + 2`
when `3 ≤ σ(G)` and `δ(G) ≥ 2`. -/
theorem two_mul_complComp_card_ge_sigma_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (hδ : ∀ v : α, 2 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hcard2 : 2 ≤ (complComp G p w₀).card) :
    secondSmallestDegree G + 2 ≤ 2 * (complComp G p w₀).card := by
  classical
  let H := complComp G p w₀
  have hne2 : H.card ≠ 2 := complComp_card_ne_two G h hσ hσ3 hδ hmax hp hlen
  have hcard3 : 3 ≤ H.card := by dsimp only [H] at hne2 ⊢; omega
  by_cases hex_edge : ∃ u ∈ H, ∃ v ∈ H,
      G.Adj u v ∧ secondSmallestDegree G ≤ G.degree u ∧ secondSmallestDegree G ≤ G.degree v
  · obtain ⟨u, hu, v, hv, huv, hdu, hdv⟩ := hex_edge
    have hNu_sub : (G.neighborFinset u).filter (fun z => z ∈ H) ⊆ H.erase u := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset u z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    have hNv_sub : (G.neighborFinset v).filter (fun z => z ∈ H) ⊆ H.erase v := fun z hz =>
      Finset.mem_erase.mpr
        ⟨fun heq => ((G.mem_neighborFinset v z).mp (Finset.mem_filter.mp hz).1).ne heq.symm,
         (Finset.mem_filter.mp hz).2⟩
    have hc_u : ((G.neighborFinset u).filter fun z => z ∈ H).card ≤ H.card - 1 := by
      simpa [Finset.card_erase_of_mem hu] using Finset.card_le_card hNu_sub
    have hc_v : ((G.neighborFinset v).filter fun z => z ∈ H).card ≤ H.card - 1 := by
      simpa [Finset.card_erase_of_mem hv] using Finset.card_le_card hNv_sub
    have hdeg_u := complComp_deg_eq_add_pathNbrs hu
    have hdeg_v := complComp_deg_eq_add_pathNbrs hv
    have hsum_P := degP_add_degP_le_sigma_of_adj_in_complComp G h hσ hmax hp hlen hu hv huv
    dsimp only [H] at hc_u hc_v
    omega
  · -- Every edge inside H has an endpoint of degree < σ; deduce star centered at unique low-deg vertex
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hex_low : ∃ w ∈ H, G.degree w < secondSmallestDegree G := by
      by_cases hlow0 : G.degree u₀ < secondSmallestDegree G
      · exact ⟨u₀, hu₀, hlow0⟩
      · obtain ⟨u₁, hu₁_H, hu₁_ne⟩ : ∃ u₁ ∈ H, u₁ ≠ u₀ := by
          by_contra hnone
          push Not at hnone
          have hsub : H ⊆ {u₀} := fun z hz => Finset.mem_singleton.mpr (hnone z hz)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hc
          omega
        obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu₀ hu₁_H
        cases q with
        | nil => exact absurd rfl hu₁_ne.symm
        | @cons _ y _ hu₀y _ =>
            have hy_H : y ∈ H := complComp_adj_mem hu₀ (hq_disj y (by simp)) hu₀y
            by_cases hy_low : G.degree y < secondSmallestDegree G
            · exact ⟨y, hy_H, hy_low⟩
            · exact absurd ⟨u₀, hu₀, y, hy_H, hu₀y, Nat.le_of_not_lt hlow0, Nat.le_of_not_lt hy_low⟩ hex_edge
    obtain ⟨w, hw_H, hw_low⟩ := hex_low
    have hge_sig : ∀ u ∈ H.erase w, secondSmallestDegree G ≤ G.degree u := by
      intro u hu
      by_contra hlt
      have hu_ne : u ≠ w := (Finset.mem_erase.mp hu).1
      have hsub : ({w, u} : Finset α) ⊆
          Finset.univ.filter fun z : α => G.degree z < secondSmallestDegree G := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_low⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hu_ne.symm] at hc
      omega
    have h_indep : ∀ u ∈ H.erase w, ∀ v ∈ H.erase w, ¬ G.Adj u v := fun u hu v hv huv =>
      hex_edge ⟨u, (Finset.mem_erase.mp hu).2, v, (Finset.mem_erase.mp hv).2,
        huv, hge_sig u hu, hge_sig v hv⟩
    have h_adj_w : ∀ u ∈ H.erase w, G.Adj u w := by
      intro u hu
      have hu_H := (Finset.mem_erase.mp hu).2
      have hu_ne := (Finset.mem_erase.mp hu).1
      obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu_H hw_H
      cases q with
      | nil => exact absurd rfl hu_ne
      | @cons _ y _ huy _ =>
          have hy_H : y ∈ H := complComp_adj_mem hu_H (hq_disj y (by simp)) huy
          by_cases hyw : y = w
          · exact hyw ▸ huy
          · exact absurd huy (h_indep u hu y (Finset.mem_erase.mpr ⟨hyw, hy_H⟩))
    have hNH_eq : ∀ u ∈ H.erase w, (G.neighborFinset u).filter (fun z => z ∈ H) = {w} := by
      intro u hu
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton, G.mem_neighborFinset]
      constructor
      · rintro ⟨huz, hzH⟩
        by_contra hzw
        exact h_indep u hu z (Finset.mem_erase.mpr ⟨hzw, hzH⟩) huz
      · rintro rfl
        exact ⟨h_adj_w u hu, hw_H⟩
    have he_card : 2 ≤ (H.erase w).card := by
      rw [Finset.card_erase_of_mem hw_H]
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.erase w).card)
    have hu₁_H := (Finset.mem_erase.mp hu₁).2
    have hu₂_H := (Finset.mem_erase.mp hu₂).2
    have hdeg_u₁ := complComp_deg_eq_add_pathNbrs hu₁_H
    rw [hNH_eq u₁ hu₁, Finset.card_singleton] at hdeg_u₁
    have hPu₁_ge : secondSmallestDegree G - 1 ≤ (pathNbrs G p u₁).card := by
      have := hge_sig u₁ hu₁
      omega
    have hPu₁_ne : (pathNbrs G p u₁).Nonempty := Finset.card_pos.mp (by omega)
    let I := (Finset.range (p.length + 1)).filter fun i => G.Adj u₁ (p.getVert i)
    have hI_card : I.card = (pathNbrs G p u₁).card := card_pathNbrs_eq_filter_index hp u₁
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hP_N2 := card_secondNeighbors_on_path_ge_deg_add_one hmax hp hlen
      (complComp_disjoint_support hu₁_H) hI_ne
    have hu₂_N2 : u₂ ∈ secondNeighbors G u₁ := mem_secondNeighbors.mpr
      ⟨hu₁₂.symm, h_indep u₁ hu₁ u₂ hu₂, w, h_adj_w u₁ hu₁, (h_adj_w u₂ hu₂).symm⟩
    have hu₂_nmem_P : u₂ ∉ secondNeighbors G u₁ ∩ p.support.toFinset := fun hm =>
      complComp_disjoint_support hu₂_H (List.mem_toFinset.mp (Finset.mem_inter.mp hm).2)
    have hsub : insert u₂ (secondNeighbors G u₁ ∩ p.support.toFinset) ⊆ secondNeighbors G u₁ :=
      Finset.insert_subset_iff.mpr ⟨hu₂_N2, Finset.inter_subset_left⟩
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ u₁)
    rw [Finset.card_insert_of_notMem hu₂_nmem_P] at hc
    dsimp only [I] at hI_card hP_N2
    omega

/-! ## Section 7: Attachment-vs-Path-$N_2$ Bound -/

/-- For any attachment edge `w ~ x` with `w ∈ H`, `x ∈ V(P)`, and `deg(w) ≥ σ(G)`,
`|N_H(x)| + d_P(w) ≥ 1 + |N_2(x) ∩ V(P)|`. -/
theorem card_attach_neighbors_add_degP_ge_one_add_pathN2 [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {a b w₀ w x : α} {p : G.Walk a b} (hw : w ∈ complComp G p w₀)
    (hx : x ∈ p.support) (hwx : G.Adj w x) (hdw : secondSmallestDegree G ≤ G.degree w) :
    1 + ((secondNeighbors G x).filter fun v => v ∈ p.support).card ≤
      ((G.neighborFinset x).filter fun u => u ∈ complComp G p w₀).card + (pathNbrs G p w).card := by
  classical
  let H := complComp G p w₀
  let NwH := (G.neighborFinset w).filter fun u => u ∈ H
  let NxH := (G.neighborFinset x).filter fun u => u ∈ H
  have hdeg_w := complComp_deg_eq_add_pathNbrs hw
  have hdiff_sub : NwH \ NxH ⊆ (secondNeighbors G x).filter fun v => v ∉ p.support := by
    intro u hu
    have hu_w := (Finset.mem_sdiff.mp hu).1
    have hu_nx := (Finset.mem_sdiff.mp hu).2
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_filter.mp hu_w).1
    have huH : u ∈ H := (Finset.mem_filter.mp hu_w).2
    have hu_nsupp : u ∉ p.support := complComp_disjoint_support huH
    have hux : u ≠ x := fun heq => hu_nsupp (heq ▸ hx)
    have hnxu : ¬ G.Adj x u := fun hadj =>
      hu_nx (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x u).mpr hadj, huH⟩)
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hux, hnxu, w, hwx.symm, hwu⟩, hu_nsupp⟩
  have hw_NxH : w ∈ NxH := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm, hw⟩
  have hw_nNwH : w ∉ NwH := fun hm =>
    ((G.mem_neighborFinset w w).mp (Finset.mem_filter.mp hm).1).ne rfl
  have hsub_NxH : insert w (NwH ∩ NxH) ⊆ NxH :=
    Finset.insert_subset_iff.mpr ⟨hw_NxH, Finset.inter_subset_right⟩
  have hc_NxH : (NwH ∩ NxH).card + 1 ≤ NxH.card := by
    have h := Finset.card_le_card hsub_NxH
    rwa [Finset.card_insert_of_notMem fun hm => hw_nNwH (Finset.mem_inter.mp hm).1] at h
  have hsplit_NwH : (NwH ∩ NxH).card + (NwH \ NxH).card = NwH.card :=
    Finset.card_inter_add_card_sdiff NwH NxH
  have hc_diff : (NwH \ NxH).card ≤ ((secondNeighbors G x).filter fun v => v ∉ p.support).card :=
    Finset.card_le_card hdiff_sub
  have hN2_split : ((secondNeighbors G x).filter fun v => v ∈ p.support).card +
      ((secondNeighbors G x).filter fun v => v ∉ p.support).card = (secondNeighbors G x).card :=
    Finset.card_filter_add_card_filter_not (s := secondNeighbors G x) (p := fun v => v ∈ p.support)
  have hN2_le := card_secondNeighbors_le_sigma G h hσ x
  dsimp only [H, NwH, NxH] at hdeg_w hc_NxH hsplit_NwH hc_diff
  omega

end ComponentBounds

end Wowii189
