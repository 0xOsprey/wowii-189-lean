module

public import Wowii189.DegTwoNonAdjElim
public import Wowii189.SigmaTwo
public import Wowii189.SigmaThree

/-!
# Unconditional All-`σ ≥ 1` Elimination of Degree-2 Vertices (`δ(G) ≥ 3`)

Proves the unconditional elimination of degree-2 vertices with adjacent neighbors for all
`σ(G) ≥ 5` and combines it with `DegTwoNonAdjElim` and the `σ ≤ 4` modules to show that
every nontrivial `2`-connected non-traceable WOWII 189 graph satisfies `δ(G) ≥ 3` across
all `σ(G) ≥ 1`:

1. `card_le_three_sigma_sub_one_of_deg_two_adj`: when `σ(G) ≥ 5` and `N(w) = {x, y}`
   with `G.Adj x y`, every WOWII 189 graph satisfies `|V(G)| ≤ 3σ(G) - 1`.
2. `cyclic_gap_sum_bound_of_not_subset`: sharpened cyclic gap sum bound when neither
   endpoint attachment set contains the other (`2m + (c₀ + 2)ℓ ≤ N`).
3. `longest_cycle_compl_indep_of_deg_two_adj`: complement independence outside a longest
   cycle in `G - {w}` when `deg(w) = 2`, `N(w) = {x, y}`, `G.Adj x y`, and `σ(G) ≥ 5`.
4. `not_exists_deg_two_adj_of_not_traceable`, `not_exists_deg_two_of_not_traceable`, and
   `minDeg_ge_three_of_not_traceable`: unconditional all-`σ(G) ≥ 1` elimination of
   degree-2 vertices (`δ(G) ≥ 3`) in nontrivial `2`-connected non-traceable WOWII 189 graphs.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DegTwoElim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Local Distance & Degree Helpers -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_take_drop_de {G : SimpleGraph α} :
    ∀ {u x : α} (q : G.Walk u x) (k : ℕ), k ≤ q.length →
      ∃ (p₁ : G.Walk u (q.getVert k)) (p₂ : G.Walk (q.getVert k) x),
        p₁.length = k ∧ p₂.length = q.length - k
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons h q', 0, _ => ⟨.nil, .cons h q', rfl, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons h q', k + 1, hk => by
      have hk' : k ≤ q'.length := by simpa using hk
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := walk_take_drop_de q' k hk'
      exact ⟨.cons h r₁, r₂, by simp [hr₁], by simp [hr₂]⟩

omit [Fintype α] [DecidableEq α] in
private lemma dist_getVert_of_shortest_walk_de {G : SimpleGraph α} (h : G.Connected)
    {u x : α} (q : G.Walk u x) (hq : q.length = G.dist u x)
    {k : ℕ} (hk : k ≤ q.length) :
    G.dist u (q.getVert k) = k ∧ G.dist (q.getVert k) x = G.dist u x - k := by
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := walk_take_drop_de q k hk
  have h1 : G.dist u (q.getVert k) ≤ k := by simpa [hp₁] using SimpleGraph.dist_le p₁
  have h2 : G.dist (q.getVert k) x ≤ G.dist u x - k := by
    rw [← hq, ← hp₂]
    exact SimpleGraph.dist_le p₂
  have htri : G.dist u x ≤ G.dist u (q.getVert k) + G.dist (q.getVert k) x := h.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj_de {G : SimpleGraph α} (h : G.Connected)
    {u v m : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hum : G.Adj u m) (hmv : G.Adj m v) :
    G.dist u v = 2 := by
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hum (Walk.cons hmv .nil))
  have hpos : 0 < G.dist u v := h.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnadj
  omega

omit [Fintype α] [DecidableEq α] in
private lemma dist_le_one_of_adj_de {G : SimpleGraph α} {u v : α} (huv : G.Adj u v) :
    G.dist u v ≤ 1 := by
  simpa using SimpleGraph.dist_le (Walk.cons huv .nil)

private lemma degree_ge_sigma_of_deg_two_de [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {w : α} (hw : G.degree w < secondSmallestDegree G)
    {v : α} (hv : v ≠ w) : secondSmallestDegree G ≤ G.degree v := by
  classical
  by_contra hlt
  have hsub : ({w, v} : Finset α) ⊆
      Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    · rw [Finset.mem_singleton.mp hu']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
  have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
  rw [Finset.card_pair hv.symm] at hc
  omega

omit [Fintype α] [DecidableEq α] in
private lemma walk_support_eq_cons_tail_de {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

omit [Fintype α] [DecidableEq α] in
private lemma append_isPath_of_disjoint_de {G : SimpleGraph α} {u v w : α}
    {q₁ : G.Walk u v} {q₂ : G.Walk v w}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdisj : ∀ x ∈ q₁.support, x ∈ q₂.support → x = v) :
    (q₁.append q₂).IsPath := by
  have hhead : q₂.support = v :: q₂.support.tail := walk_support_eq_cons_tail_de q₂
  have hnodup₂ : (v :: q₂.support.tail).Nodup := hhead ▸ hq₂.support_nodup
  obtain ⟨hv_nmem, htail_nodup⟩ := List.nodup_cons.mp hnodup₂
  have hsupp : (q₁.append q₂).support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
  have hnodup_app : (q₁.support ++ q₂.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hq₁.support_nodup, htail_nodup, ?_⟩
    intro x hx₁ y hx₂ heq
    have hy₂ : y ∈ q₂.support := by
      rw [hhead]; exact List.mem_cons_of_mem v hx₂
    have hxv : x = v := hdisj x hx₁ (heq ▸ hy₂)
    rw [← heq, hxv] at hx₂
    exact hv_nmem hx₂
  exact Walk.IsPath.mk' (hsupp ▸ hnodup_app)

/-! ## Section 1: All-`σ ≥ 5` Order Bound `|V(G)| ≤ 3σ - 1` (`x ~ y`) -/

private lemma deg_two_adj_q0_half [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y x₁ : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (C Ux Uy : Finset α)
    (hC_card : C.card = secondSmallestDegree G - 2)
    (hUx_card : Ux.card = secondSmallestDegree G - 1)
    (hx1_nC : x₁ ∉ C) (hx1_w : x₁ ≠ w) (hx1_ne_y : x₁ ≠ y) (hx1_y : ¬ G.Adj y x₁) (hx1_x : G.Adj x x₁)
    (hC_d2 : ∀ z ∈ C, G.dist w z = 2)
    (hC_nx1 : ∀ z ∈ C, ¬ G.Adj z x₁)
    (hC_x : ∀ z ∈ C, G.Adj x z)
    (hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3)
    (hUy_nE1 : ∀ v ∈ Uy, v ∉ posEvenDist G x)
    (hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3)
    (hUx_x1 : ∀ u ∈ Ux, G.Adj u x₁)
    (hUx_sub : ∀ u ∈ Ux, G.neighborFinset u ⊆ ({x₁} ∪ Ux.erase u) ∪ Uy) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hUx_pos : 0 < Ux.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hUx_pos
  have hu_d3 : G.dist w u = 3 := hUx_d3 u hu
  have hu_nw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hu_d3; omega
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hdeg_u : σ ≤ G.degree u := degree_ge_sigma_of_deg_two_de G (by omega) hu_nw
  have hex_v : ∃ v ∈ Uy, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    have hsub : G.neighborFinset u ⊆ {x₁} ∪ Ux.erase u := by
      intro z hz
      rcases Finset.mem_union.mp (hUx_sub u hu hz) with h1 | h2
      · exact h1
      · exact absurd ((G.mem_neighborFinset u z).mp hz) (hnone z h2)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ({x₁} : Finset α) (Ux.erase u))
    rw [Finset.card_singleton, Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree] at hc
    omega
  obtain ⟨v, hv_Uy, huv⟩ := hex_v
  have hv_d3 : G.dist w v = 3 := hUy_d3 v hv_Uy
  have hx1_dw : G.dist w x₁ = 2 := dist_eq_two_of_adj_adj_not_adj_de h hx1_w.symm (fun hwx1 => by
    have hm : x₁ ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w x₁).mpr hwx1
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hx1_x.ne rfl
    · exact hx1_ne_y (Finset.mem_singleton.mp hm')) hwx hx1_x
  have hsub_N2 : ({w, y, v} : Finset α) ∪ C ⊆ secondNeighbors G x₁ := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzC
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact mem_secondNeighbors.mpr ⟨hx1_w.symm, fun hadj' => by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hx1_x.symm, hwx.symm⟩
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact mem_secondNeighbors.mpr ⟨hx1_ne_y.symm, fun hadj' => hx1_y hadj'.symm, x, hx1_x.symm, hadj⟩
        · rw [Finset.mem_singleton.mp hz3]
          have hv_nx1 : v ≠ x₁ := fun heq => by rw [heq] at hv_d3; omega
          have hnx1v : ¬ G.Adj x₁ v := fun hadj' => by
            have hd2 : G.dist x v = 2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
              rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hv_d3; omega)
              (fun hxv => by
                have := h.dist_triangle (u := w) (v := x) (w := v)
                have hdx : G.dist w x ≤ 1 := dist_le_one_of_adj_de hwx
                have hdv : G.dist x v ≤ 1 := dist_le_one_of_adj_de hxv
                omega) hx1_x hadj'
            exact hUy_nE1 v hv_Uy (mem_posEvenDist.mpr ⟨fun heq => by
              rw [heq] at hd2; simp at hd2, hd2 ▸ ⟨1, rfl⟩⟩)
          exact mem_secondNeighbors.mpr ⟨hv_nx1, hnx1v, u, (hUx_x1 u hu).symm, huv⟩
    · have hz_nx1 : z ≠ x₁ := fun heq => hx1_nC (heq ▸ hzC)
      exact mem_secondNeighbors.mpr ⟨hz_nx1, fun hadj' => hC_nx1 z hzC hadj'.symm, x, hx1_x.symm, hC_x z hzC⟩
  have hwy_ne : w ≠ y := hwy.ne
  have hwv_ne : w ≠ v := fun heq => by rw [← heq, SimpleGraph.dist_self] at hv_d3; omega
  have hyv_ne : y ≠ v := fun heq => by
    rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hv_d3; omega
  have hdisj : Disjoint ({w, y, v} : Finset α) C := Finset.disjoint_left.mpr fun z hz1 hzC => by
    have hd := hC_d2 z hzC
    rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · simp at hd
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hd; omega
      · rw [Finset.mem_singleton.mp hz3] at hd; omega
  have hcard3 : ({w, y, v} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hwy_ne, hwv_ne]), Finset.card_pair hyv_ne]
  have hc := (Finset.card_le_card hsub_N2).trans (card_secondNeighbors_le_sigma G h hσ x₁)
  rw [Finset.card_union_of_disjoint hdisj, hcard3, hC_card] at hc
  omega

private lemma deg_two_adj_e4_zero_a2_b1 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (X₁ Y₁ C L₂ Ux Uy : Finset α)
    (hX1_card : X₁.card = 2) (hY1_card : Y₁.card = 1) (hC_card : C.card = secondSmallestDegree G - 3)
    (hUx_card : Ux.card = secondSmallestDegree G - 1) (hUy_card : Uy.card = secondSmallestDegree G - 2)
    (hL2_card : L₂.card = secondSmallestDegree G)
    (hX1_def : ∀ z, z ∈ X₁ ↔ z ∈ G.neighborFinset x \ {w, y} ∧ z ∉ G.neighborFinset y \ {w, x})
    (hY1_def : ∀ z, z ∈ Y₁ ↔ z ∈ G.neighborFinset y \ {w, x} ∧ z ∉ G.neighborFinset x \ {w, y})
    (hC_def : ∀ z, z ∈ C ↔ z ∈ G.neighborFinset x \ {w, y} ∧ z ∈ G.neighborFinset y \ {w, x})
    (hL2_eq : L₂ = X₁ ∪ Y₁ ∪ C)
    (hL2_d2 : ∀ z ∈ L₂, G.dist w z = 2)
    (hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3)
    (hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3)
    (hUy_nE1 : ∀ v ∈ Uy, v ∉ posEvenDist G x)
    (hC_sub : ∀ z ∈ C, G.neighborFinset z ⊆ {x, y} ∪ L₂.erase z)
    (hUx_sub : ∀ u ∈ Ux, G.neighborFinset u ⊆ X₁ ∪ (Ux.erase u) ∪ Uy)
    (hUy_sub : ∀ v ∈ Uy, G.neighborFinset v ⊆ Y₁ ∪ (Uy.erase v) ∪ Ux) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  obtain ⟨x₁, x₂, hx12, hX1_eq⟩ := Finset.card_eq_two.mp hX1_card
  obtain ⟨y₁, hY1_eq⟩ := Finset.card_eq_one.mp hY1_card
  have hx1_X1 : x₁ ∈ X₁ := by rw [hX1_eq]; simp
  have hx2_X1 : x₂ ∈ X₁ := by rw [hX1_eq]; simp
  have hy1_Y1 : y₁ ∈ Y₁ := by rw [hY1_eq]; simp
  have hx1_x : G.Adj x x₁ := (G.mem_neighborFinset x x₁).mp ((Finset.mem_sdiff.mp ((hX1_def x₁).mp hx1_X1).1).1)
  have hx2_x : G.Adj x x₂ := (G.mem_neighborFinset x x₂).mp ((Finset.mem_sdiff.mp ((hX1_def x₂).mp hx2_X1).1).1)
  have hy1_y : G.Adj y y₁ := (G.mem_neighborFinset y y₁).mp ((Finset.mem_sdiff.mp ((hY1_def y₁).mp hy1_Y1).1).1)
  have hx1_ny : ¬ G.Adj y x₁ := fun hadj' => by
    have hs := ((hX1_def x₁).mp hx1_X1).1
    have hw_ne : x₁ ≠ w := fun heq => (Finset.mem_sdiff.mp hs).2 (by simp [heq])
    have hx_ne : x₁ ≠ x := hx1_x.ne.symm
    exact ((hX1_def x₁).mp hx1_X1).2 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x₁).mpr hadj', by simp [hw_ne, hx_ne]⟩)
  have hx2_ny : ¬ G.Adj y x₂ := fun hadj' => by
    have hs := ((hX1_def x₂).mp hx2_X1).1
    have hw_ne : x₂ ≠ w := fun heq => (Finset.mem_sdiff.mp hs).2 (by simp [heq])
    have hx_ne : x₂ ≠ x := hx2_x.ne.symm
    exact ((hX1_def x₂).mp hx2_X1).2 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x₂).mpr hadj', by simp [hw_ne, hx_ne]⟩)
  have hy1_nx : ¬ G.Adj x y₁ := fun hadj' => by
    have hs := ((hY1_def y₁).mp hy1_Y1).1
    have hw_ne : y₁ ≠ w := fun heq => (Finset.mem_sdiff.mp hs).2 (by simp [heq])
    have hy_ne : y₁ ≠ y := hy1_y.ne.symm
    exact ((hY1_def y₁).mp hy1_Y1).2 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y₁).mpr hadj', by simp [hw_ne, hy_ne]⟩)
  have hx1_L2 : x₁ ∈ L₂ := by rw [hL2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1_X1)
  have hx2_L2 : x₂ ∈ L₂ := by rw [hL2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx2_X1)
  have hy1_L2 : y₁ ∈ L₂ := by rw [hL2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hy1_Y1)
  have hx1_nw : x₁ ≠ w := fun heq => by have := hL2_d2 x₁ hx1_L2; rw [heq] at this; simp at this
  have hx2_nw : x₂ ≠ w := fun heq => by have := hL2_d2 x₂ hx2_L2; rw [heq] at this; simp at this
  have hy1_nw : y₁ ≠ w := fun heq => by have := hL2_d2 y₁ hy1_L2; rw [heq] at this; simp at this
  have hx1_ne_y : x₁ ≠ y := fun heq => (Finset.mem_sdiff.mp ((hX1_def x₁).mp hx1_X1).1).2 (by simp [heq])
  have hx2_ne_y : x₂ ≠ y := fun heq => (Finset.mem_sdiff.mp ((hX1_def x₂).mp hx2_X1).1).2 (by simp [heq])
  have hy1_ne_x : y₁ ≠ x := fun heq => (Finset.mem_sdiff.mp ((hY1_def y₁).mp hy1_Y1).1).2 (by simp [heq])
  have hUy_y1 : ∀ v ∈ Uy, G.Adj v y₁ := fun v hv => by
    have hvy1_or : ∃ m ∈ Y₁, G.Adj v m := by
      have hv_d3 := hUy_d3 v hv
      have hsub : G.neighborFinset v ⊆ Y₁ ∪ (Uy.erase v) ∪ Ux := hUy_sub v hv
      obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w v
      have hq3 : q.length = 3 := by rw [hq, hv_d3]
      have hd2 := dist_getVert_of_shortest_walk_de h q hq (by omega : 2 ≤ q.length)
      have h2v_adj : G.Adj (q.getVert 2) v := by
        have := q.adj_getVert_succ (i := 2) (by omega)
        rwa [show q.getVert 3 = v from by rw [← hq3, Walk.getVert_length]] at this
      have h2_in_sub := hsub ((G.mem_neighborFinset v _).mpr h2v_adj.symm)
      have h2_nUx : q.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
      have h2_nUy : q.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
      rcases Finset.mem_union.mp h2_in_sub with h12 | h3
      · rcases Finset.mem_union.mp h12 with hY | hU
        · exact ⟨_, hY, h2v_adj.symm⟩
        · exact absurd (Finset.mem_of_mem_erase hU) h2_nUy
      · exact absurd h3 h2_nUx
    obtain ⟨m, hmY, hvm⟩ := hvy1_or
    rw [hY1_eq, Finset.mem_singleton] at hmY
    exact hmY ▸ hvm
  have hUy_ex_Ux : ∀ v ∈ Uy, ∃ u ∈ Ux, G.Adj u v := fun v hv => by
    have hv_nw : v ≠ w := fun heq => by have := hUy_d3 v hv; rw [heq] at this; simp at this
    have hdeg_v : σ ≤ G.degree v := degree_ge_sigma_of_deg_two_de G (by omega) hv_nw
    by_contra hnone
    push Not at hnone
    have hsub : G.neighborFinset v ⊆ Y₁ ∪ Uy.erase v := by
      intro z hz
      rcases Finset.mem_union.mp (hUy_sub v hv hz) with h12 | h3
      · exact h12
      · exact absurd ((G.mem_neighborFinset v z).mp hz).symm (hnone z h3)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le Y₁ (Uy.erase v))
    rw [G.card_neighborFinset_eq_degree, hY1_card, Finset.card_erase_of_mem hv, hUy_card] at hc
    omega
  have hUx_adj_X1 : ∀ u ∈ Ux, G.Adj u x₁ ∨ G.Adj u x₂ := fun u hu => by
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
    have hq3 : q.length = 3 := by rw [hq, hUx_d3 u hu]
    have hd2 := dist_getVert_of_shortest_walk_de h q hq (by omega : 2 ≤ q.length)
    have h2u_adj : G.Adj (q.getVert 2) u := by
      have := q.adj_getVert_succ (i := 2) (by omega)
      rwa [show q.getVert 3 = u from by rw [← hq3, Walk.getVert_length]] at this
    have h2_in_sub := hUx_sub u hu ((G.mem_neighborFinset u _).mpr h2u_adj.symm)
    have h2_nUx : q.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
    have h2_nUy : q.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
    rcases Finset.mem_union.mp h2_in_sub with h12 | h3
    · rcases Finset.mem_union.mp h12 with hX | hU
      · rw [hX1_eq, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with heq | heq
        · left; exact heq ▸ h2u_adj.symm
        · right; exact heq ▸ h2u_adj.symm
      · exact absurd (Finset.mem_of_mem_erase hU) h2_nUx
    · exact absurd h3 h2_nUy
  have hC_pos : 0 < C.card := by omega
  obtain ⟨z, hzC⟩ := Finset.card_pos.mp hC_pos
  have hz_L2 : z ∈ L₂ := by rw [hL2_eq]; exact Finset.mem_union_right _ hzC
  have hz_d2 : G.dist w z = 2 := hL2_d2 z hz_L2
  have hz_nw : z ≠ w := fun heq => by rw [heq] at hz_d2; simp at hz_d2
  have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp ((Finset.mem_sdiff.mp ((hC_def z).mp hzC).1).1)).symm
  have hz_ny : G.Adj z y := ((G.mem_neighborFinset y z).mp ((Finset.mem_sdiff.mp ((hC_def z).mp hzC).2).1)).symm
  have hz_nx1 : z ≠ x₁ := fun heq => by
    have := ((hX1_def x₁).mp hx1_X1).2
    rw [← heq] at this; exact this ((hC_def z).mp hzC).2
  have hz_nx2 : z ≠ x₂ := fun heq => by
    have := ((hX1_def x₂).mp hx2_X1).2
    rw [← heq] at this; exact this ((hC_def z).mp hzC).2
  have hz_ny1 : z ≠ y₁ := fun heq => by
    have := ((hY1_def y₁).mp hy1_Y1).2
    rw [← heq] at this; exact this ((hC_def z).mp hzC).1
  have hz_deg : σ ≤ G.degree z := degree_ge_sigma_of_deg_two_de G (by omega) hz_nw
  have hUx_N2z : ∀ u ∈ Ux,
      ((G.Adj z x₁ ∧ G.Adj u x₁) ∨ (G.Adj z x₂ ∧ G.Adj u x₂)) → u ∈ secondNeighbors G z := by
    intro u hu hor
    have huz_ne : u ≠ z := fun heq => by have := hUx_d3 u hu; rw [heq] at this; omega
    have hnzu : ¬ G.Adj z u := fun hadj' => by
      have hm := hC_sub z hzC ((G.mem_neighborFinset z u).mpr hadj')
      rcases Finset.mem_union.mp hm with hxy_m | hL2_m
      · rcases Finset.mem_insert.mp hxy_m with hux | hy_m
        · rw [hux] at hu
          have := hUx_d3 x hu; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega
        · rw [Finset.mem_singleton.mp hy_m] at hu
          have := hUx_d3 y hu; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at this; omega
      · have := hL2_d2 u (Finset.mem_of_mem_erase hL2_m)
        have := hUx_d3 u hu; omega
    rcases hor with ⟨hzx1, hux1⟩ | ⟨hzx2, hux2⟩
    · exact mem_secondNeighbors.mpr ⟨huz_ne, hnzu, x₁, hzx1, hux1.symm⟩
    · exact mem_secondNeighbors.mpr ⟨huz_ne, hnzu, x₂, hzx2, hux2.symm⟩
  have hUy_N2z : G.Adj z y₁ → ∀ v ∈ Uy, v ∈ secondNeighbors G z := fun hzy1 v hv => by
    have hvz_ne : v ≠ z := fun heq => by have := hUy_d3 v hv; rw [heq] at this; omega
    have hnzv : ¬ G.Adj z v := fun hadj' => by
      have hm := hC_sub z hzC ((G.mem_neighborFinset z v).mpr hadj')
      rcases Finset.mem_union.mp hm with hxy_m | hL2_m
      · rcases Finset.mem_insert.mp hxy_m with hvx | hy_m
        · rw [hvx] at hv
          have := hUy_d3 x hv; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega
        · rw [Finset.mem_singleton.mp hy_m] at hv
          have := hUy_d3 y hv; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at this; omega
      · have := hL2_d2 v (Finset.mem_of_mem_erase hL2_m)
        have := hUy_d3 v hv; omega
    exact mem_secondNeighbors.mpr ⟨hvz_ne, hnzv, y₁, hzy1, (hUy_y1 v hv).symm⟩
  have hw_N2z : w ∈ secondNeighbors G z :=
    mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hz_nx, hwx.symm⟩
  have hmiss_at_most_one : (({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a).card ≤ 1 := by
    have hdisj : Disjoint (({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a) (G.neighborFinset z) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 => (Finset.mem_filter.mp ha1).2 ((G.mem_neighborFinset z a).mp ha2)
    have hun_sub : (({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a) ∪ G.neighborFinset z ⊆
        {x, y} ∪ L₂.erase z := by
      intro a ha
      rcases Finset.mem_union.mp ha with hm | hzN
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
        · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hm).1 with rfl | hm'
          · exact hz_nx1.symm
          · rcases Finset.mem_insert.mp hm' with rfl | hm''
            · exact hz_nx2.symm
            · rw [Finset.mem_singleton.mp hm'']; exact hz_ny1.symm
        · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hm).1 with rfl | hm'
          · exact hx1_L2
          · rcases Finset.mem_insert.mp hm' with rfl | hm''
            · exact hx2_L2
            · rw [Finset.mem_singleton.mp hm'']; exact hy1_L2
      · exact hC_sub z hzC hzN
    have hc := Finset.card_le_card hun_sub
    have hL2e : (L₂.erase z).card = σ - 1 := by rw [Finset.card_erase_of_mem hz_L2, hL2_card]
    have hxy_card : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
    have hu_card : ({x, y} ∪ L₂.erase z).card ≤ σ + 1 :=
      (Finset.card_union_le ({x, y} : Finset α) (L₂.erase z)).trans (by rw [hL2e]; omega)
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at hc
    omega
  have hzy1 : G.Adj z y₁ := by
    by_contra hny1
    have hzx1 : G.Adj z x₁ := by
      by_contra hnx1
      have h2 : ({x₁, y₁} : Finset α) ⊆ ({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_filter.mpr ⟨by simp, hnx1⟩
        · rw [Finset.mem_singleton.mp ha']; exact Finset.mem_filter.mpr ⟨by simp, hny1⟩
      have hx1_ne_y1 : x₁ ≠ y₁ := fun heq => by rw [heq] at hx1_x; exact hy1_nx hx1_x
      have hc := Finset.card_le_card h2
      rw [Finset.card_pair hx1_ne_y1] at hc
      omega
    have hzx2 : G.Adj z x₂ := by
      by_contra hnx2
      have h2 : ({x₂, y₁} : Finset α) ⊆ ({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_filter.mpr ⟨by simp, hnx2⟩
        · rw [Finset.mem_singleton.mp ha']; exact Finset.mem_filter.mpr ⟨by simp, hny1⟩
      have hx2_ne_y1 : x₂ ≠ y₁ := fun heq => by rw [heq] at hx2_x; exact hy1_nx hx2_x
      have hc := Finset.card_le_card h2
      rw [Finset.card_pair hx2_ne_y1] at hc
      omega
    have hy1_N2z : y₁ ∈ secondNeighbors G z :=
      mem_secondNeighbors.mpr ⟨hz_ny1.symm, hny1, y, hz_ny, hy1_y⟩
    have hsub : ({w, y₁} : Finset α) ∪ Ux ⊆ secondNeighbors G z := by
      intro a ha
      rcases Finset.mem_union.mp ha with hwy1 | hu
      · rcases Finset.mem_insert.mp hwy1 with rfl | ha'
        · exact hw_N2z
        · rw [Finset.mem_singleton.mp ha']; exact hy1_N2z
      · rcases hUx_adj_X1 a hu with hax1 | hax2
        · exact hUx_N2z a hu (Or.inl ⟨hzx1, hax1⟩)
        · exact hUx_N2z a hu (Or.inr ⟨hzx2, hax2⟩)
    have hdisj : Disjoint ({w, y₁} : Finset α) Ux := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have := hUx_d3 a ha2
      rcases Finset.mem_insert.mp ha1 with rfl | ha'
      · simp at this
      · rw [Finset.mem_singleton.mp ha'] at this
        have := hL2_d2 y₁ hy1_L2; omega
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hy1_nw.symm, hUx_card] at hc
    omega
  by_cases hzx12 : G.Adj z x₁ ∧ G.Adj z x₂
  · have hsub : insert w (Ux ∪ Uy) ⊆ secondNeighbors G z := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haU
      · exact hw_N2z
      · rcases Finset.mem_union.mp haU with hu | hv
        · rcases hUx_adj_X1 a hu with hax1 | hax2
          · exact hUx_N2z a hu (Or.inl ⟨hzx12.1, hax1⟩)
          · exact hUx_N2z a hu (Or.inr ⟨hzx12.2, hax2⟩)
        · exact hUy_N2z hzy1 a hv
    have hw_nU : w ∉ Ux ∪ Uy := fun hm => by
      rcases Finset.mem_union.mp hm with hu | hv
      · have := hUx_d3 w hu; simp at this
      · have := hUy_d3 w hv; simp at this
    have hdisjU : Disjoint Ux Uy := Finset.disjoint_left.mpr fun a hu hv => by
      have ha1 : a ∈ posEvenDist G x := by
        have hex_pair : ∃ x1, G.Adj x x1 ∧ G.Adj a x1 := by
          rcases hUx_adj_X1 a hu with hax1 | hax2
          · exact ⟨x₁, hx1_x, hax1⟩
          · exact ⟨x₂, hx2_x, hax2⟩
        obtain ⟨x1, hx1, hax1⟩ := hex_pair
        have hda := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
          have := hUx_d3 a hu; rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega)
          (fun hxa => by
            have := h.dist_triangle (u := w) (v := x) (w := a)
            have h1 := dist_le_one_of_adj_de hwx
            have h2 := dist_le_one_of_adj_de hxa
            have h3 := hUx_d3 a hu; omega) hx1 hax1.symm
        exact mem_posEvenDist.mpr ⟨fun heq => by rw [heq] at hda; simp at hda, hda ▸ ⟨1, rfl⟩⟩
      exact hUy_nE1 a hv ha1
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
    rw [Finset.card_insert_of_notMem hw_nU, Finset.card_union_of_disjoint hdisjU, hUx_card, hUy_card] at hc
    omega
  · have hhalf : ∀ {xa xb : α}, xa ∈ X₁ → xb ∈ X₁ → xa ≠ xb → G.Adj z xa → ¬ G.Adj z xb → False := by
      intro xa xb hxaX hxbX hxab hzxa hnzxb
      have hxax : G.Adj x xa := (G.mem_neighborFinset x xa).mp ((Finset.mem_sdiff.mp ((hX1_def xa).mp hxaX).1).1)
      have hxbx : G.Adj x xb := (G.mem_neighborFinset x xb).mp ((Finset.mem_sdiff.mp ((hX1_def xb).mp hxbX).1).1)
      have hxbL2 : xb ∈ L₂ := by rw [hL2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxbX)
      have hxb_d2 : G.dist w xb = 2 := hL2_d2 xb hxbL2
      have hxb_nw : xb ≠ w := fun heq => by rw [heq] at hxb_d2; simp at hxb_d2
      have hxb_ny : ¬ G.Adj y xb := fun hadj' => by
        have hne : xb ≠ x := hxbx.ne.symm
        exact ((hX1_def xb).mp hxbX).2 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y xb).mpr hadj', by simp [hxb_nw, hne]⟩)
      have hxb_ne_y : xb ≠ y := fun heq => (Finset.mem_sdiff.mp ((hX1_def xb).mp hxbX).1).2 (by simp [heq])
      have hz_nxb : z ≠ xb := fun heq => by
        have := ((hX1_def xb).mp hxbX).2
        rw [← heq] at this; exact this ((hC_def z).mp hzC).2
      have hUx_xa_xb : ∀ u ∈ Ux, G.Adj u xa ∨ G.Adj u xb := fun u hu => by
        have hmem_pair : ∀ t ∈ X₁, t = xa ∨ t = xb := fun t ht => by
          rw [hX1_eq] at hxaX hxbX ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxaX hxbX ht
          rcases hxaX with ha1 | ha2 <;> rcases hxbX with hb1 | hb2 <;> rcases ht with ht1 | ht2
          · exact absurd (ha1.trans hb1.symm) hxab
          · exact absurd (ha1.trans hb1.symm) hxab
          · exact Or.inl (ht1.trans ha1.symm)
          · exact Or.inr (ht2.trans hb2.symm)
          · exact Or.inr (ht1.trans hb1.symm)
          · exact Or.inl (ht2.trans ha2.symm)
          · exact absurd (ha2.trans hb2.symm) hxab
          · exact absurd (ha2.trans hb2.symm) hxab
        rcases hUx_adj_X1 u hu with h1 | h2
        · rcases hmem_pair x₁ hx1_X1 with hx1a | hx1b
          · left; rwa [← hx1a]
          · right; rwa [← hx1b]
        · rcases hmem_pair x₂ hx2_X1 with hx2a | hx2b
          · left; rwa [← hx2a]
          · right; rwa [← hx2b]
      by_cases hex_uxa : ∃ u ∈ Ux, G.Adj u xa
      · obtain ⟨u, hu, huxa⟩ := hex_uxa
        have hsub : ({w, xb, u} : Finset α) ∪ Uy ⊆ secondNeighbors G z := by
          intro a ha
          rcases Finset.mem_union.mp ha with h1 | hv
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hw_N2z
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact mem_secondNeighbors.mpr ⟨hz_nxb.symm, hnzxb, x, hz_nx, hxbx⟩
              · rw [Finset.mem_singleton.mp h3]
                have huz_ne : u ≠ z := fun heq => by have := hUx_d3 u hu; rw [heq] at this; omega
                have hnzu : ¬ G.Adj z u := fun hadj' => by
                  have hm := hC_sub z hzC ((G.mem_neighborFinset z u).mpr hadj')
                  rcases Finset.mem_union.mp hm with hxy_m | hL2_m
                  · rcases Finset.mem_insert.mp hxy_m with hux | hy_m
                    · rw [hux] at hu
                      have := hUx_d3 x hu; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega
                    · rw [Finset.mem_singleton.mp hy_m] at hu
                      have := hUx_d3 y hu; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at this; omega
                  · have := hL2_d2 u (Finset.mem_of_mem_erase hL2_m)
                    have := hUx_d3 u hu; omega
                exact mem_secondNeighbors.mpr ⟨huz_ne, hnzu, xa, hzxa, huxa.symm⟩
          · exact hUy_N2z hzy1 a hv
        have hwu : w ≠ u := fun heq => by have := hUx_d3 u hu; rw [← heq] at this; simp at this
        have hxbu : xb ≠ u := fun heq => by have := hUx_d3 u hu; rw [← heq] at this; omega
        have hdisj : Disjoint ({w, xb, u} : Finset α) Uy := Finset.disjoint_left.mpr fun a ha1 ha2 => by
          have := hUy_d3 a ha2
          rcases Finset.mem_insert.mp ha1 with rfl | ha'
          · simp at this
          · rcases Finset.mem_insert.mp ha' with rfl | ha''
            · omega
            · rw [Finset.mem_singleton.mp ha''] at ha2
              have hdu : G.dist x u = 2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
                have := hUx_d3 u hu; rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega)
                (fun hxu => by
                  have := h.dist_triangle (u := w) (v := x) (w := u)
                  have h1 := dist_le_one_of_adj_de hwx
                  have h2 := dist_le_one_of_adj_de hxu
                  have h3 := hUx_d3 u hu; omega) hxax huxa.symm
              exact hUy_nE1 u ha2 (mem_posEvenDist.mpr ⟨fun heq => by rw [heq] at hdu; simp at hdu, hdu ▸ ⟨1, rfl⟩⟩)
        have hcard3 : ({w, xb, u} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxb_nw.symm, hwu]), Finset.card_pair hxbu]
        have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
        rw [Finset.card_union_of_disjoint hdisj, hcard3, hUy_card] at hc
        omega
      · push Not at hex_uxa
        have hUx_xb : ∀ u ∈ Ux, G.Adj u xb := fun u hu => by
          rcases hUx_xa_xb u hu with h1 | h2
          · exact absurd h1 (hex_uxa u hu)
          · exact h2
        have hsub2 : ({w, y, z} : Finset α) ∪ Uy ⊆ secondNeighbors G xb := by
          intro a ha
          rcases Finset.mem_union.mp ha with h1 | hv
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact mem_secondNeighbors.mpr ⟨hxb_nw.symm, fun hadj' => by
                have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hxbx.symm, hwx.symm⟩
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact mem_secondNeighbors.mpr ⟨hxb_ne_y.symm, fun hadj' => hxb_ny hadj'.symm, x, hxbx.symm, hadj⟩
              · rw [Finset.mem_singleton.mp h3]
                exact mem_secondNeighbors.mpr ⟨hz_nxb, fun hadj' => hnzxb hadj'.symm, x, hxbx.symm, hz_nx.symm⟩
          · obtain ⟨u, hu, huv⟩ := hUy_ex_Ux a hv
            have hvd3 := hUy_d3 a hv
            have hv_xb : a ≠ xb := fun heq => by rw [heq] at hvd3; omega
            have hnxbv : ¬ G.Adj xb a := fun hadj' => by
              have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
                rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hvd3; omega)
                (fun hxv => by
                  have := h.dist_triangle (u := w) (v := x) (w := a)
                  have h1 := dist_le_one_of_adj_de hwx
                  have h2 := dist_le_one_of_adj_de hxv
                  omega) hxbx hadj'
              exact hUy_nE1 a hv (mem_posEvenDist.mpr ⟨fun heq => by
                rw [heq] at hd2; simp at hd2, hd2 ▸ ⟨1, rfl⟩⟩)
            exact mem_secondNeighbors.mpr ⟨hv_xb, hnxbv, u, (hUx_xb u hu).symm, huv⟩
        have hdisj : Disjoint ({w, y, z} : Finset α) Uy := Finset.disjoint_left.mpr fun a ha1 ha2 => by
          have := hUy_d3 a ha2
          rcases Finset.mem_insert.mp ha1 with rfl | ha'
          · simp at this
          · rcases Finset.mem_insert.mp ha' with rfl | ha''
            · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at this; omega
            · rw [Finset.mem_singleton.mp ha''] at this; omega
        have hwy_ne : w ≠ y := hwy.ne
        have hyz_ne : y ≠ z := hz_ny.ne.symm
        have hcard3 : ({w, y, z} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwy_ne, hz_nw.symm]), Finset.card_pair hyz_ne]
        have hc := (Finset.card_le_card hsub2).trans (card_secondNeighbors_le_sigma G h hσ xb)
        rw [Finset.card_union_of_disjoint hdisj, hcard3, hUy_card] at hc
        omega
    by_cases hzx1 : G.Adj z x₁
    · exact hhalf hx1_X1 hx2_X1 hx12 hzx1 (fun h2 => hzx12 ⟨hzx1, h2⟩)
    · have hzx2 : G.Adj z x₂ := by
        by_contra hnzx2
        have h2 : ({x₁, x₂} : Finset α) ⊆ ({x₁, x₂, y₁} : Finset α).filter fun a => ¬ G.Adj z a := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Finset.mem_filter.mpr ⟨by simp, hzx1⟩
          · rw [Finset.mem_singleton.mp ha']; exact Finset.mem_filter.mpr ⟨by simp, hnzx2⟩
        have hc := Finset.card_le_card h2
        rw [Finset.card_pair hx12] at hc
        omega
      exact hhalf hx2_X1 hx1_X1 hx12.symm hzx2 hzx1

private lemma deg_two_adj_e4_one_dx_zero [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y z₄ : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (Ux Uy : Finset α)
    (hUy_card : Uy.card = secondSmallestDegree G - 1)
    (hz4_d4 : G.dist w z₄ = 4)
    (hz4_sub : G.neighborFinset z₄ ⊆ Ux ∪ Uy)
    (hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3)
    (hUx_E1_d2 : ∀ u ∈ Ux, G.dist w u = 3 → G.dist x u = 2)
    (hdx4 : G.dist x z₄ = 4) : False := by
  classical
  let σ := secondSmallestDegree G
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hz4_nw : z₄ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz4_d4; omega
  have hdeg_z4 : σ ≤ G.degree z₄ := degree_ge_sigma_of_deg_two_de G (by omega) hz4_nw
  have hz4_no_Ux : ∀ u ∈ Ux, ¬ G.Adj z₄ u := fun u hu hadj => by
    have hd3 := hUx_d3 u hu
    have hdxu : G.dist x u = 2 := hUx_E1_d2 u hu hd3
    have htri : G.dist x z₄ ≤ G.dist x u + G.dist u z₄ := h.dist_triangle
    have hduz4 : G.dist u z₄ ≤ 1 := dist_le_one_of_adj_de hadj.symm
    omega
  have hsub : G.neighborFinset z₄ ⊆ Uy := fun z hz => by
    rcases Finset.mem_union.mp (hz4_sub hz) with hu | hv
    · exact absurd ((G.mem_neighborFinset z₄ z).mp hz) (hz4_no_Ux z hu)
    · exact hv
  have hc := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hc
  omega

private lemma deg_two_adj_e4_one_q1_half [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y x₁ z₄ u₀ : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (C Ux Uy : Finset α)
    (hC_card : C.card = secondSmallestDegree G - 3)
    (hUx_card : Ux.card = secondSmallestDegree G - 2)
    (hUy_card : Uy.card = secondSmallestDegree G - 2)
    (hx1_nC : x₁ ∉ C) (hx1_w : x₁ ≠ w) (hx1_ne_y : x₁ ≠ y) (hx1_y : ¬ G.Adj y x₁) (hx1_x : G.Adj x x₁)
    (hz4_d4 : G.dist w z₄ = 4) (hu0_d3 : 3 ≤ G.dist w u₀)
    (hC_d2 : ∀ z ∈ C, G.dist w z = 2)
    (hC_nx1 : ∀ z ∈ C, ¬ G.Adj z x₁)
    (hC_x : ∀ z ∈ C, G.Adj x z)
    (hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3)
    (hUy_nE1 : ∀ v ∈ Uy, v ∉ posEvenDist G x)
    (hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3)
    (hUx_x1 : ∀ u ∈ Ux, G.Adj u x₁)
    (hz4_sub : G.neighborFinset z₄ ⊆ Ux ∪ insert u₀ Uy)
    (hUx_sub : ∀ u ∈ Ux, G.neighborFinset u ⊆ ({x₁, z₄} ∪ Ux.erase u) ∪ (insert u₀ Uy))
    (hu0_no_Ux : ∀ u ∈ Ux, ¬ G.Adj u u₀) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hz4_nw : z₄ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz4_d4; omega
  have hdeg_z4 : σ ≤ G.degree z₄ := degree_ge_sigma_of_deg_two_de G (by omega) hz4_nw
  have hex_u1 : ∃ u₁ ∈ Ux, G.Adj z₄ u₁ := by
    by_contra hnone
    push Not at hnone
    have hsub : G.neighborFinset z₄ ⊆ insert u₀ Uy := fun z hz => by
      rcases Finset.mem_union.mp (hz4_sub hz) with hu | hv
      · exact absurd ((G.mem_neighborFinset z₄ z).mp hz) (hnone z hu)
      · exact hv
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le u₀ Uy)
    rw [G.card_neighborFinset_eq_degree, hUy_card] at hc
    omega
  obtain ⟨u₁, hu1, hz4u1⟩ := hex_u1
  have hu1_d3 : G.dist w u₁ = 3 := hUx_d3 u₁ hu1
  have hu1_nw : u₁ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hu1_d3; omega
  have hdeg_u1 : σ ≤ G.degree u₁ := degree_ge_sigma_of_deg_two_de G (by omega) hu1_nw
  have hex_v0 : ∃ v₀ ∈ Uy, G.Adj u₁ v₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : G.neighborFinset u₁ ⊆ {x₁, z₄} ∪ Ux.erase u₁ := by
      intro z hz
      rcases Finset.mem_union.mp (hUx_sub u₁ hu1 hz) with h1 | h2
      · exact h1
      · rcases Finset.mem_insert.mp h2 with rfl | hv
        · exact absurd ((G.mem_neighborFinset u₁ _).mp hz) (hu0_no_Ux u₁ hu1)
        · exact absurd ((G.mem_neighborFinset u₁ _).mp hz) (hnone z hv)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ({x₁, z₄} : Finset α) (Ux.erase u₁))
    have hp := Finset.card_le_two (a := x₁) (b := z₄)
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu1, hUx_card] at hc
    omega
  obtain ⟨v₀, hv0, hu1v0⟩ := hex_v0
  have hv0_d3 : G.dist w v₀ = 3 := hUy_d3 v₀ hv0
  have hx1_dw : G.dist w x₁ = 2 := dist_eq_two_of_adj_adj_not_adj_de h hx1_w.symm (fun hwx1 => by
    have hm : x₁ ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w x₁).mpr hwx1
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hx1_x.ne rfl
    · exact hx1_ne_y (Finset.mem_singleton.mp hm')) hwx hx1_x
  have hsub_N2 : ({w, y, z₄, v₀} : Finset α) ∪ C ⊆ secondNeighbors G x₁ := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzC
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact mem_secondNeighbors.mpr ⟨hx1_w.symm, fun hadj' => by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hx1_x.symm, hwx.symm⟩
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact mem_secondNeighbors.mpr ⟨hx1_ne_y.symm, fun hadj' => hx1_y hadj'.symm, x, hx1_x.symm, hadj⟩
        · rcases Finset.mem_insert.mp hz3 with hz4_eq | hz4'
          · rw [hz4_eq]
            have hz4_nx1 : z₄ ≠ x₁ := fun heq => by rw [heq] at hz4_d4; omega
            have hnx1z4 : ¬ G.Adj x₁ z₄ := fun hadj' => by
              have := h.dist_triangle (u := w) (v := x₁) (w := z₄)
              have h1 := dist_le_one_of_adj_de hadj'
              omega
            exact mem_secondNeighbors.mpr ⟨hz4_nx1, hnx1z4, u₁, (hUx_x1 u₁ hu1).symm, hz4u1.symm⟩
          · rw [Finset.mem_singleton.mp hz4']
            have hv0_nx1 : v₀ ≠ x₁ := fun heq => by rw [heq] at hv0_d3; omega
            have hnx1v0 : ¬ G.Adj x₁ v₀ := fun hadj' => by
              have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
                rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hv0_d3; omega)
                (fun hxv => by
                  have := h.dist_triangle (u := w) (v := x) (w := v₀)
                  have h1 := dist_le_one_of_adj_de hwx
                  have h2 := dist_le_one_of_adj_de hxv
                  omega) hx1_x hadj'
              exact hUy_nE1 v₀ hv0 (mem_posEvenDist.mpr ⟨fun heq => by
                rw [heq] at hd2; simp at hd2, hd2 ▸ ⟨1, rfl⟩⟩)
            exact mem_secondNeighbors.mpr ⟨hv0_nx1, hnx1v0, u₁, (hUx_x1 u₁ hu1).symm, hu1v0⟩
    · have hz_nx1 : z ≠ x₁ := fun heq => hx1_nC (heq ▸ hzC)
      exact mem_secondNeighbors.mpr ⟨hz_nx1, fun hadj' => hC_nx1 z hzC hadj'.symm, x, hx1_x.symm, hC_x z hzC⟩
  have hwy_ne : w ≠ y := hwy.ne
  have hyz4_ne : y ≠ z₄ := fun heq => by
    rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hz4_d4; omega
  have hz4v0_ne : z₄ ≠ v₀ := fun heq => by rw [heq] at hz4_d4; omega
  have hdisj : Disjoint ({w, y, z₄, v₀} : Finset α) C := Finset.disjoint_left.mpr fun z hz1 hzC => by
    have hd := hC_d2 z hzC
    rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · simp at hd
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hd; omega
      · rcases Finset.mem_insert.mp hz3 with rfl | hz4'
        · omega
        · rw [Finset.mem_singleton.mp hz4'] at hd; omega
  have hwv0_ne : w ≠ v₀ := fun heq => by rw [← heq, SimpleGraph.dist_self] at hv0_d3; omega
  have hyv0_ne : y ≠ v₀ := fun heq => by rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hv0_d3; omega
  have hcard4 : ({w, y, z₄, v₀} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hwy_ne, hz4_nw.symm, hwv0_ne]),
      Finset.card_insert_of_notMem (by simp [hyz4_ne, hyv0_ne]),
      Finset.card_pair hz4v0_ne]
  have hc := (Finset.card_le_card hsub_N2).trans (card_secondNeighbors_le_sigma G h hσ x₁)
  rw [Finset.card_union_of_disjoint hdisj, hcard4, hC_card] at hc
  omega

/-- **All-`σ ≥ 5` Order Bound for Degree-2 Adjacent Neighbors**:
When `σ(G) ≥ 5` and a degree-2 vertex `w` has `N(w) = {x, y}` with `G.Adj x y`, every
connected WOWII 189 graph satisfies `|V(G)| ≤ 3σ(G) - 1`. -/
theorem card_le_three_sigma_sub_one_of_deg_two_adj [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hadj : G.Adj x y) :
    Fintype.card α ≤ 3 * secondSmallestDegree G - 1 := by
  classical
  let σ := secondSmallestDegree G
  by_contra hlt_card
  have hcard_ge : 3 * σ ≤ Fintype.card α := by omega
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hdeg_ge : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv =>
    degree_ge_sigma_of_deg_two_de G (by omega) hv
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hxw : x ≠ w := hwx.ne.symm
  have hyw : y ≠ w := hwy.ne.symm
  let A₁ : Finset α := G.neighborFinset x \ {w, y}
  let A₂ : Finset α := G.neighborFinset y \ {w, x}
  let C : Finset α := A₁ ∩ A₂
  let X₁ : Finset α := A₁ \ A₂
  let Y₁ : Finset α := A₂ \ A₁
  let L₂ : Finset α := A₁ ∪ A₂
  have hA1_ge : σ - 2 ≤ A₁.card := by
    have hsub : {w, y} ⊆ G.neighborFinset x := fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hz'
      · rw [hzw]; exact (G.mem_neighborFinset x w).mpr hwx.symm
      · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset x y).mpr hadj
    have hcd : A₁.card = G.degree x - ({w, y} : Finset α).card := by
      simpa [A₁, G.card_neighborFinset_eq_degree] using Finset.card_sdiff_of_subset hsub
    have hp := Finset.card_le_two (a := w) (b := y)
    have := hdeg_ge x hxw; omega
  have hA2_ge : σ - 2 ≤ A₂.card := by
    have hsub : {w, x} ⊆ G.neighborFinset y := fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hz'
      · rw [hzw]; exact (G.mem_neighborFinset y w).mpr hwy.symm
      · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset y x).mpr hadj.symm
    have hcd : A₂.card = G.degree y - ({w, x} : Finset α).card := by
      simpa [A₂, G.card_neighborFinset_eq_degree] using Finset.card_sdiff_of_subset hsub
    have hp := Finset.card_le_two (a := w) (b := x)
    have := hdeg_ge y hyw; omega
  have ha_ge : 1 ≤ X₁.card := by
    by_contra h0
    have hX1_empty : X₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hle := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy hnbr
      (Finset.sdiff_eq_empty_iff_subset.mp hX1_empty)
    omega
  have hb_ge : 1 ≤ Y₁.card := by
    by_contra h0
    have hY1_empty : Y₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hle := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm
      (by rw [hnbr, Finset.pair_comm]) (Finset.sdiff_eq_empty_iff_subset.mp hY1_empty)
    omega
  let L₄ : Finset α := Finset.univ.filter fun v => 4 ≤ G.dist w v ∧ Even (G.dist w v)
  let O₃ : Finset α := Finset.univ.filter fun v => 3 ≤ G.dist w v ∧ ¬ Even (G.dist w v)
  let E₁ : Finset α := posEvenDist G x
  let E₂ : Finset α := posEvenDist G y
  let Ux : Finset α := O₃ \ E₂
  let Uy : Finset α := O₃ \ E₁
  let Uxy : Finset α := O₃ ∩ (E₁ ∩ E₂)
  let a := X₁.card
  let b := Y₁.card
  let e₄ := L₄.card
  let px := Ux.card
  let py := Uy.card
  let q := Uxy.card
  have hL2_iff : ∀ v : α, v ∈ L₂ ↔ G.dist w v = 2 := fun v => by
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨hvx, hvn⟩ := Finset.mem_sdiff.mp hv1
        have hvw : v ≠ w := fun heq => hvn (by simp [heq])
        have hvy : v ≠ y := fun heq => hvn (by simp [heq])
        have hnv : ¬ G.Adj w v := fun hwv => by
          have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
          rcases Finset.mem_insert.mp hm with hvx' | hvy'
          · rw [hvx'] at hvx
            exact ((G.mem_neighborFinset x x).mp hvx).ne rfl
          · exact hvy (Finset.mem_singleton.mp hvy')
        exact dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hvw) hnv hwx ((G.mem_neighborFinset x v).mp hvx)
      · obtain ⟨hvy, hvn⟩ := Finset.mem_sdiff.mp hv2
        have hvw : v ≠ w := fun heq => hvn (by simp [heq])
        have hvx : v ≠ x := fun heq => hvn (by simp [heq])
        have hnv : ¬ G.Adj w v := fun hwv => by
          have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
          rcases Finset.mem_insert.mp hm with hvx' | hvy'
          · exact hvx hvx'
          · rw [Finset.mem_singleton.mp hvy'] at hvy
            exact ((G.mem_neighborFinset y y).mp hvy).ne rfl
        exact dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hvw) hnv hwy ((G.mem_neighborFinset y v).mp hvy)
    · intro hd2
      have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd2; omega
      have hvx : v ≠ x := fun heq => by rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hd2; omega
      have hvy : v ≠ y := fun heq => by rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hd2; omega
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
      have hp2 : p.length = 2 := by rw [hp, hd2]
      have h1_adj : G.Adj w (p.getVert 1) := by simpa using p.adj_getVert_succ (i := 0) (by omega)
      have h2_adj : G.Adj (p.getVert 1) v := by
        have := p.adj_getVert_succ (i := 1) (by omega)
        rwa [show p.getVert 2 = v from by rw [← hp2, Walk.getVert_length]] at this
      have h1_mem : p.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
      rcases Finset.mem_insert.mp h1_mem with h1x | h1y
      · rw [h1x] at h2_adj
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x v).mpr h2_adj, by simp [hvw, hvy]⟩)
      · rw [Finset.mem_singleton.mp h1y] at h2_adj
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y v).mpr h2_adj, by simp [hvw, hvx]⟩)
  have hL2_disj_L4 : Disjoint L₂ L₄ := Finset.disjoint_left.mpr fun v hv2 hv4 => by
    have h1 := (hL2_iff v).mp hv2
    have h2 := (Finset.mem_filter.mp hv4).2.1
    omega
  have hL24_sub_Ew : L₂ ∪ L₄ ⊆ posEvenDist G w := fun v hv => by
    rcases Finset.mem_union.mp hv with hv2 | hv4
    · have hd2 := (hL2_iff v).mp hv2
      exact mem_posEvenDist.mpr ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hd2; omega, hd2 ▸ ⟨1, rfl⟩⟩
    · obtain ⟨hd4, hev⟩ := (Finset.mem_filter.mp hv4).2
      exact mem_posEvenDist.mpr ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hd4; omega, hev⟩
  have hEw_le : L₂.card + e₄ ≤ σ := by
    have hc := (Finset.card_le_card hL24_sub_Ew).trans (card_posEvenDist_le_sigma G hσ w)
    rwa [Finset.card_union_of_disjoint hL2_disj_L4] at hc
  let δ_w := σ - (L₂.card + e₄)
  have hL2_split_C : L₂.card = C.card + a + b := by
    have h1 : L₂ = C ∪ (X₁ ∪ Y₁) := by
      ext z; simp only [L₂, C, X₁, Y₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h1' : z ∈ A₁ <;> by_cases h2' : z ∈ A₂ <;> simp [h1', h2']
    have hd1 : Disjoint C (X₁ ∪ Y₁) := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases Finset.mem_union.mp hz2 with hX | hY
      · exact (Finset.mem_sdiff.mp hX).2 (Finset.mem_inter.mp hz1).2
      · exact (Finset.mem_sdiff.mp hY).2 (Finset.mem_inter.mp hz1).1
    have hd2 : Disjoint X₁ Y₁ := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz2).2 (Finset.mem_sdiff.mp hz1).1
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hL2_A1 : L₂.card = A₁.card + b := by
    have h1 : L₂ = A₁ ∪ Y₁ := by
      ext z; simp only [L₂, Y₁, Finset.mem_union, Finset.mem_sdiff]
      by_cases h1' : z ∈ A₁ <;> simp [h1']
    have hd1 : Disjoint A₁ Y₁ := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz2).2 hz1
    rw [h1, Finset.card_union_of_disjoint hd1]
  have hL2_A2 : L₂.card = A₂.card + a := by
    have h1 : L₂ = A₂ ∪ X₁ := by
      ext z; simp only [L₂, X₁, Finset.mem_union, Finset.mem_sdiff]
      by_cases h2' : z ∈ A₂ <;> simp [h2']
    have hd1 : Disjoint A₂ X₁ := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz2).2 hz1
    rw [h1, Finset.card_union_of_disjoint hd1]
  have hab_e4_dw : a + e₄ + δ_w ≤ 2 ∧ b + e₄ + δ_w ≤ 2 := by omega
  have he4_le : e₄ ≤ 1 := by omega
  have hO3_sub_E : O₃ ⊆ E₁ ∪ E₂ := fun v hv => by
    obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp hv).2
    rcases mem_posEvenDist_union_nbrs h (u := w) (v := v)
      (fun heq => by rw [heq, SimpleGraph.dist_self] at hd3; omega)
      (fun hwv => by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwv] at hd3; omega) with hEw | ⟨u, hu, hvu⟩
    · exact absurd (mem_posEvenDist.mp hEw).2 hodd
    · rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_union_left _ hvu
      · exact Finset.mem_union_right _ hvu
  have hO3_card : O₃.card = px + py + q := by
    have heq : O₃ = Ux ∪ Uy ∪ Uxy := by
      ext z
      simp only [Ux, Uy, Uxy, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_union.mp (hO3_sub_E hz) with h1 | h2
        · by_cases h2' : z ∈ E₂
          · right; exact ⟨hz, h1, h2'⟩
          · left; left; exact ⟨hz, h2'⟩
        · by_cases h1' : z ∈ E₁
          · right; exact ⟨hz, h1', h2⟩
          · left; right; exact ⟨hz, h1'⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd12 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases Finset.mem_union.mp (hO3_sub_E (Finset.mem_sdiff.mp hz1).1) with h1 | h2
      · exact (Finset.mem_sdiff.mp hz2).2 h1
      · exact (Finset.mem_sdiff.mp hz1).2 h2
    have hd12_3 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      have hE := Finset.mem_inter.mp (Finset.mem_inter.mp hz2).2
      rcases Finset.mem_union.mp hz1 with hx1 | hy1
      · exact (Finset.mem_sdiff.mp hx1).2 hE.2
      · exact (Finset.mem_sdiff.mp hy1).2 hE.1
    rw [heq, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hE1_lb : b + px + q ≤ σ := by
    have hsub : Y₁ ∪ (Ux ∪ Uxy) ⊆ E₁ := fun v hv => by
      rcases Finset.mem_union.mp hv with hvY | hvO
      · obtain ⟨hvA2, hvnA1⟩ := Finset.mem_sdiff.mp hvY
        have hv_y : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_sdiff.mp hvA2).1
        have hv_nw : v ≠ w := fun heq => (Finset.mem_sdiff.mp hvA2).2 (by simp [heq])
        have hv_nx : v ≠ x := fun heq => (Finset.mem_sdiff.mp hvA2).2 (by simp [heq])
        have hnxv : ¬ G.Adj x v := fun hxv => by
          have hv_ny : v ≠ y := hv_y.ne.symm
          exact hvnA1 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [hv_nw, hv_ny]⟩)
        have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hv_nx) hnxv hadj hv_y
        exact mem_posEvenDist.mpr ⟨hv_nx, hd2 ▸ ⟨1, rfl⟩⟩
      · rcases Finset.mem_union.mp hvO with hvUx | hvUxy
        · have hvO3 := (Finset.mem_sdiff.mp hvUx).1
          have hvnE2 := (Finset.mem_sdiff.mp hvUx).2
          rcases Finset.mem_union.mp (hO3_sub_E hvO3) with h1 | h2
          · exact h1
          · exact absurd h2 hvnE2
        · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hvUxy).2).1
    have hd_YO : Disjoint Y₁ (Ux ∪ Uxy) := Finset.disjoint_left.mpr fun v hvY hvO => by
      have hvL2 : v ∈ L₂ := Finset.mem_union_right _ (Finset.mem_sdiff.mp hvY).1
      have hd2 := (hL2_iff v).mp hvL2
      have hvO3 : v ∈ O₃ := by
        rcases Finset.mem_union.mp hvO with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_inter.mp h2).1
      have hd3 := (Finset.mem_filter.mp hvO3).2.1
      omega
    have hd_Ux_Uxy : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ x)
    rwa [Finset.card_union_of_disjoint hd_YO, Finset.card_union_of_disjoint hd_Ux_Uxy, ← add_assoc] at hc
  have hE2_lb : a + py + q ≤ σ := by
    have hsub : X₁ ∪ (Uy ∪ Uxy) ⊆ E₂ := fun v hv => by
      rcases Finset.mem_union.mp hv with hvX | hvO
      · obtain ⟨hvA1, hvnA2⟩ := Finset.mem_sdiff.mp hvX
        have hv_x : G.Adj x v := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp hvA1).1
        have hv_nw : v ≠ w := fun heq => (Finset.mem_sdiff.mp hvA1).2 (by simp [heq])
        have hv_ny : v ≠ y := fun heq => (Finset.mem_sdiff.mp hvA1).2 (by simp [heq])
        have hnyv : ¬ G.Adj y v := fun hyv => by
          have hv_nx : v ≠ x := hv_x.ne.symm
          exact hvnA2 (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [hv_nw, hv_nx]⟩)
        have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hv_ny) hnyv hadj.symm hv_x
        exact mem_posEvenDist.mpr ⟨hv_ny, hd2 ▸ ⟨1, rfl⟩⟩
      · rcases Finset.mem_union.mp hvO with hvUy | hvUxy
        · have hvO3 := (Finset.mem_sdiff.mp hvUy).1
          have hvnE1 := (Finset.mem_sdiff.mp hvUy).2
          rcases Finset.mem_union.mp (hO3_sub_E hvO3) with h1 | h2
          · exact absurd h1 hvnE1
          · exact h2
        · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hvUxy).2).2
    have hd_XO : Disjoint X₁ (Uy ∪ Uxy) := Finset.disjoint_left.mpr fun v hvX hvO => by
      have hvL2 : v ∈ L₂ := Finset.mem_union_left _ (Finset.mem_sdiff.mp hvX).1
      have hd2 := (hL2_iff v).mp hvL2
      have hvO3 : v ∈ O₃ := by
        rcases Finset.mem_union.mp hvO with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_inter.mp h2).1
      have hd3 := (Finset.mem_filter.mp hvO3).2.1
      omega
    have hd_Uy_Uxy : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ y)
    rwa [Finset.card_union_of_disjoint hd_XO, Finset.card_union_of_disjoint hd_Uy_Uxy, ← add_assoc] at hc
  let δ_x := σ - (b + px + q)
  let δ_y := σ - (a + py + q)
  have hpart_eq : Fintype.card α = 3 + L₂.card + e₄ + (px + py + q) := by
    have huniv : Finset.univ = ({w, x, y} : Finset α) ∪ (L₂ ∪ L₄ ∪ O₃) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hvw : v = w
      · exact Or.inl (Or.inl hvw)
      · by_cases hd1 : G.dist w v = 1
        · have hvN : v ∈ ({x, y} : Finset α) := by
            rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp hd1)
          rcases Finset.mem_insert.mp hvN with rfl | hvy
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Finset.mem_singleton.mp hvy)))
        · have hpos : 0 < G.dist w v := h.pos_dist_of_ne (Ne.symm hvw)
          have hge2 : 2 ≤ G.dist w v := by omega
          by_cases hd2 : G.dist w v = 2
          · exact Or.inr (Or.inl (Or.inl ((hL2_iff v).mpr hd2)))
          · by_cases hev : Even (G.dist w v)
            · obtain ⟨k, hk⟩ := hev
              exact Or.inr (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ⟨k, hk⟩⟩)))
            · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hev⟩))
    have hd_wxy_rest : Disjoint ({w, x, y} : Finset α) (L₂ ∪ L₄ ∪ O₃) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hd_le1 : G.dist w v ≤ 1 := by
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · rcases Finset.mem_insert.mp h1' with rfl | h1''
          · exact dist_le_one_of_adj_de hwx
          · rw [Finset.mem_singleton.mp h1'']; exact dist_le_one_of_adj_de hwy
      rcases Finset.mem_union.mp h2 with h24 | h3
      · rcases Finset.mem_union.mp h24 with h2' | h4'
        · have := (hL2_iff v).mp h2'; omega
        · have := (Finset.mem_filter.mp h4').2.1; omega
      · have := (Finset.mem_filter.mp h3).2.1; omega
    have hd_24_O3 : Disjoint (L₂ ∪ L₄) O₃ := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h2' | h4'
      · have := (hL2_iff v).mp h2'; omega
      · exact hodd (Finset.mem_filter.mp h4').2.2
    have hcard3 : ({w, x, y} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxw.symm, hyw.symm]), Finset.card_pair hxy]
    have hcu := congrArg Finset.card huniv
    rw [Finset.card_univ, Finset.card_union_of_disjoint hd_wxy_rest, hcard3,
      Finset.card_union_of_disjoint hd_24_O3, Finset.card_union_of_disjoint hL2_disj_L4, hO3_card] at hcu
    omega
  have hslack_sum : a + b + q + δ_w + δ_x + δ_y ≤ 3 := by omega
  -- Structural neighbor constraints for C, Ux, Uy, L4
  have hC_sub_Uxy : ∀ z ∈ C, G.neighborFinset z ⊆ ({x, y} ∪ L₂.erase z) ∪ Uxy := fun z hzC v hvN => by
    have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp hvN
    have hzx : G.Adj x z := (G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).1).1
    have hzy : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).2).1
    have hzL2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
    have hdz2 : G.dist w z = 2 := (hL2_iff z).mp hzL2
    have hznw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdz2; omega
    by_cases hvw : v = w
    · subst hvw
      have := dist_le_one_of_adj_de hzv.symm
      omega
    · by_cases hvx : v = x
      · simp [hvx]
      · by_cases hvy : v = y
        · simp [hvy]
        · by_cases hd1 : G.dist w v = 1
          · have hm : v ∈ ({x, y} : Finset α) := by
              rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp hd1)
            rcases Finset.mem_insert.mp hm with rfl | hvy'
            · exact absurd rfl hvx
            · exact absurd (Finset.mem_singleton.mp hvy') hvy
          · have hpos : 0 < G.dist w v := h.pos_dist_of_ne (Ne.symm hvw)
            have hdv_le3 : G.dist w v ≤ 3 := by
              have htri := h.dist_triangle (u := w) (v := z) (w := v)
              have h1 := dist_le_one_of_adj_de hzv
              omega
            by_cases hd2 : G.dist w v = 2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_erase.mpr ⟨hzv.ne.symm, (hL2_iff v).mpr hd2⟩))
            · have hd3 : G.dist w v = 3 := by omega
              have hnvO3 : v ∈ O₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hd3]; decide⟩
              have hnv_x : ¬ G.Adj x v := fun hxv => by
                have := h.dist_triangle (u := w) (v := x) (w := v)
                have h1 := dist_le_one_of_adj_de hwx
                have h2 := dist_le_one_of_adj_de hxv
                omega
              have hnv_y : ¬ G.Adj y v := fun hyv => by
                have := h.dist_triangle (u := w) (v := y) (w := v)
                have h1 := dist_le_one_of_adj_de hwy
                have h2 := dist_le_one_of_adj_de hyv
                omega
              have hvE1 : v ∈ E₁ := mem_posEvenDist.mpr ⟨hvx,
                (dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hvx) hnv_x hzx hzv) ▸ ⟨1, rfl⟩⟩
              have hvE2 : v ∈ E₂ := mem_posEvenDist.mpr ⟨hvy,
                (dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hvy) hnv_y hzy hzv) ▸ ⟨1, rfl⟩⟩
              exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hnvO3, Finset.mem_inter.mpr ⟨hvE1, hvE2⟩⟩)
  have hUx_sub_all : ∀ u ∈ Ux, G.neighborFinset u ⊆ (X₁ ∪ Ux.erase u) ∪ (Uxy ∪ L₄ ∪ Uy) := by
    intro u hu v hvN
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
    have huO3 := (Finset.mem_sdiff.mp hu).1
    have hu_nE2 := (Finset.mem_sdiff.mp hu).2
    have hdu3 : 3 ≤ G.dist w u := (Finset.mem_filter.mp huO3).2.1
    have hvu : v ≠ u := huv.ne.symm
    have hvw : v ≠ w := fun heq => by
      have h1 := dist_le_one_of_adj_de huv.symm
      rw [heq] at h1
      omega
    have hvx : v ≠ x := fun heq => by
      have htri := h.dist_triangle (u := w) (v := x) (w := u)
      have h1 := dist_le_one_of_adj_de hwx
      have h2 := dist_le_one_of_adj_de huv.symm
      rw [heq] at h2
      omega
    have hvy : v ≠ y := fun heq => by
      have htri := h.dist_triangle (u := w) (v := y) (w := u)
      have h1 := dist_le_one_of_adj_de hwy
      have h2 := dist_le_one_of_adj_de huv.symm
      rw [heq] at h2
      omega
    by_cases hvL2 : v ∈ L₂
    · have hvnA2 : v ∉ A₂ := fun hvA2 => by
        have hyv : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_sdiff.mp hvA2).1
        have hnyu : ¬ G.Adj y u := fun hyu => by
          have := h.dist_triangle (u := w) (v := y) (w := u)
          have h1 := dist_le_one_of_adj_de hwy
          have h2 := dist_le_one_of_adj_de hyu
          omega
        have huw : u ≠ y := fun heq => by rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hdu3; omega
        have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm huw) hnyu hyv huv.symm
        exact hu_nE2 (mem_posEvenDist.mpr ⟨huw, hd2 ▸ ⟨1, rfl⟩⟩)
      have hvA1 : v ∈ A₁ := by rcases Finset.mem_union.mp hvL2 with h1 | h2; exact h1; exact absurd h2 hvnA2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvA1, hvnA2⟩))
    · have hd1 : G.dist w v ≠ 1 := fun h1 => by
        have hm : v ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1)
        rcases Finset.mem_insert.mp hm with rfl | hvy'
        · exact hvx rfl
        · exact hvy (Finset.mem_singleton.mp hvy')
      have hpos : 0 < G.dist w v := h.pos_dist_of_ne (Ne.symm hvw)
      have hd2 : G.dist w v ≠ 2 := fun h2 => hvL2 ((hL2_iff v).mpr h2)
      have hge3 : 3 ≤ G.dist w v := by omega
      by_cases hev : Even (G.dist w v)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨k, hk⟩ := hev; omega, hev⟩)))
      · have hvO3 : v ∈ O₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3, hev⟩
        rcases Finset.mem_union.mp (hO3_sub_E hvO3) with hvE1 | hvE2
        · by_cases hvE2' : v ∈ E₂
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨hvE1, hvE2'⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨hvO3, hvE2'⟩⟩))
        · by_cases hvE1' : v ∈ E₁
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨hvE1', hvE2⟩⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvO3, hvE1'⟩))
  have hUy_sub_all : ∀ v ∈ Uy, G.neighborFinset v ⊆ (Y₁ ∪ Uy.erase v) ∪ (Uxy ∪ L₄ ∪ Ux) := by
    intro v hv u huN
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp huN
    have hvO3 := (Finset.mem_sdiff.mp hv).1
    have hv_nE1 := (Finset.mem_sdiff.mp hv).2
    have hdv3 : 3 ≤ G.dist w v := (Finset.mem_filter.mp hvO3).2.1
    have huv : u ≠ v := hvu.ne.symm
    have huw : u ≠ w := fun heq => by
      have h1 := dist_le_one_of_adj_de hvu.symm
      rw [heq] at h1
      omega
    have hux : u ≠ x := fun heq => by
      have := h.dist_triangle (u := w) (v := x) (w := v)
      have h1 := dist_le_one_of_adj_de hwx
      have h2 := dist_le_one_of_adj_de hvu.symm
      rw [heq] at h2
      omega
    have huy : u ≠ y := fun heq => by
      have := h.dist_triangle (u := w) (v := y) (w := v)
      have h1 := dist_le_one_of_adj_de hwy
      have h2 := dist_le_one_of_adj_de hvu.symm
      rw [heq] at h2
      omega
    by_cases huL2 : u ∈ L₂
    · have hunA1 : u ∉ A₁ := fun huA1 => by
        have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_sdiff.mp huA1).1
        have hnxv : ¬ G.Adj x v := fun hxv => by
          have := h.dist_triangle (u := w) (v := x) (w := v)
          have h1 := dist_le_one_of_adj_de hwx
          have h2 := dist_le_one_of_adj_de hxv
          omega
        have hvx : v ≠ x := fun heq => by rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hdv3; omega
        have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hvx) hnxv hxu hvu.symm
        exact hv_nE1 (mem_posEvenDist.mpr ⟨hvx, hd2 ▸ ⟨1, rfl⟩⟩)
      have huA2 : u ∈ A₂ := by rcases Finset.mem_union.mp huL2 with h1 | h2; exact absurd h1 hunA1; exact h2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huA2, hunA1⟩))
    · have hd1 : G.dist w u ≠ 1 := fun h1 => by
        have hm : u ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1)
        rcases Finset.mem_insert.mp hm with rfl | huy'
        · exact hux rfl
        · exact huy (Finset.mem_singleton.mp huy')
      have hpos : 0 < G.dist w u := h.pos_dist_of_ne (Ne.symm huw)
      have hd2 : G.dist w u ≠ 2 := fun h2 => huL2 ((hL2_iff u).mpr h2)
      have hge3 : 3 ≤ G.dist w u := by omega
      by_cases hev : Even (G.dist w u)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨k, hk⟩ := hev; omega, hev⟩)))
      · have huO3 : u ∈ O₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3, hev⟩
        rcases Finset.mem_union.mp (hO3_sub_E huO3) with huE1 | huE2
        · by_cases huE2' : u ∈ E₂
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨huO3, Finset.mem_inter.mpr ⟨huE1, huE2'⟩⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huO3, huE2'⟩))
        · by_cases huE1' : u ∈ E₁
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨huO3, Finset.mem_inter.mpr ⟨huE1', huE2⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨huv, Finset.mem_sdiff.mpr ⟨huO3, huE1'⟩⟩))
  -- Main case split: e4 = 0 vs e4 = 1
  by_cases he4_0 : e₄ = 0
  · have hL4_empty : L₄ = ∅ := Finset.card_eq_zero.mp he4_0
    have hO3_d3 : ∀ v ∈ O₃, G.dist w v = 3 := fun v hv => by
      obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp hv).2
      by_contra hne3
      have hge5 : 5 ≤ G.dist w v := by
        by_contra hlt
        have : G.dist w v = 4 := by omega
        exact hodd (this ▸ ⟨2, rfl⟩)
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
      have h4_le : 4 ≤ p.length := by rw [hp]; omega
      have hd4 := (dist_getVert_of_shortest_walk_de h p hp h4_le).1
      have hm4 : p.getVert 4 ∈ L₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hd4]; exact ⟨2, rfl⟩⟩
      rw [hL4_empty] at hm4
      exact Finset.notMem_empty _ hm4
    have hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3 := fun u hu => hO3_d3 u (Finset.mem_sdiff.mp hu).1
    have hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3 := fun v hv => hO3_d3 v (Finset.mem_sdiff.mp hv).1
    by_cases ha2 : a = 2
    · have hb1 : b = 1 := by omega
      have hq0 : q = 0 := by omega
      have hdw0 : δ_w = 0 := by omega
      have hdx0 : δ_x = 0 := by omega
      have hdy0 : δ_y = 0 := by omega
      have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
      exact deg_two_adj_e4_zero_a2_b1 G h hσ hσ5 hxy hnbr hadj X₁ Y₁ C L₂ Ux Uy
        ha2 hb1 (by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega)
        (by dsimp only [px, q, b, δ_x] at *; omega) (by dsimp only [py, q, a, δ_y] at *; omega)
        (by dsimp only [e₄, δ_w] at *; omega)
        (fun z => by simp only [X₁, Finset.mem_sdiff, A₁, A₂])
        (fun z => by simp only [Y₁, Finset.mem_sdiff, A₁, A₂])
        (fun z => by simp only [C, Finset.mem_inter, A₁, A₂])
        (by ext z; simp only [L₂, X₁, Y₁, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases h1 : z ∈ A₁ <;> by_cases h2 : z ∈ A₂ <;> simp [h1, h2])
        (fun z hz => (hL2_iff z).mp hz) hUx_d3 hUy_d3 (fun v hv => (Finset.mem_sdiff.mp hv).2)
        (fun z hz v hvN => by
          rcases Finset.mem_union.mp (hC_sub_Uxy z hz hvN) with h1 | h2
          · exact h1
          · rw [hUxy_empty] at h2; exact absurd h2 (Finset.notMem_empty _))
        (fun u hu v hvN => by
          rcases Finset.mem_union.mp (hUx_sub_all u hu hvN) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · rcases Finset.mem_union.mp h21 with h211 | h212
              · rw [hUxy_empty] at h211; exact absurd h211 (Finset.notMem_empty _)
              · rw [hL4_empty] at h212; exact absurd h212 (Finset.notMem_empty _)
            · exact Finset.mem_union_right _ h22)
        (fun v hv u huN => by
          rcases Finset.mem_union.mp (hUy_sub_all v hv huN) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · rcases Finset.mem_union.mp h21 with h211 | h212
              · rw [hUxy_empty] at h211; exact absurd h211 (Finset.notMem_empty _)
              · rw [hL4_empty] at h212; exact absurd h212 (Finset.notMem_empty _)
            · exact Finset.mem_union_right _ h22)
    · by_cases hb2 : b = 2
      · have ha1 : a = 1 := by omega
        have hq0 : q = 0 := by omega
        have hdw0 : δ_w = 0 := by omega
        have hdx0 : δ_x = 0 := by omega
        have hdy0 : δ_y = 0 := by omega
        have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
        exact deg_two_adj_e4_zero_a2_b1 G h hσ hσ5 hxy.symm (by rw [hnbr, Finset.pair_comm]) hadj.symm
          Y₁ X₁ C L₂ Uy Ux hb2 ha1
          (by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega)
          (by dsimp only [py, q, a, δ_y] at *; omega) (by dsimp only [px, q, b, δ_x] at *; omega)
          (by dsimp only [e₄, δ_w] at *; omega)
          (fun z => by simp only [Y₁, Finset.mem_sdiff, A₁, A₂])
          (fun z => by simp only [X₁, Finset.mem_sdiff, A₁, A₂])
          (fun z => by simp only [C, Finset.mem_inter, A₁, A₂]; exact and_comm)
          (by ext z; simp only [L₂, X₁, Y₁, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              by_cases h1 : z ∈ A₁ <;> by_cases h2 : z ∈ A₂ <;> simp [h1, h2])
          (fun z hz => (hL2_iff z).mp hz) hUy_d3 hUx_d3 (fun u hu => (Finset.mem_sdiff.mp hu).2)
          (fun z hz v hvN => by
            rcases Finset.mem_union.mp (hC_sub_Uxy z hz hvN) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hxy' | hL2'
              · exact Finset.mem_union_left _ (by
                  rcases Finset.mem_insert.mp hxy' with rfl | hy'
                  · simp
                  · rw [Finset.mem_singleton.mp hy']; simp)
              · exact Finset.mem_union_right _ hL2'
            · rw [hUxy_empty] at h2; exact absurd h2 (Finset.notMem_empty _))
          (fun v hv u huN => by
            rcases Finset.mem_union.mp (hUy_sub_all v hv huN) with h1 | h2
            · exact Finset.mem_union_left _ h1
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · rcases Finset.mem_union.mp h21 with h211 | h212
                · rw [hUxy_empty] at h211; exact absurd h211 (Finset.notMem_empty _)
                · rw [hL4_empty] at h212; exact absurd h212 (Finset.notMem_empty _)
              · exact Finset.mem_union_right _ h22)
          (fun u hu v hvN => by
            rcases Finset.mem_union.mp (hUx_sub_all u hu hvN) with h1 | h2
            · exact Finset.mem_union_left _ h1
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · rcases Finset.mem_union.mp h21 with h211 | h212
                · rw [hUxy_empty] at h211; exact absurd h211 (Finset.notMem_empty _)
                · rw [hL4_empty] at h212; exact absurd h212 (Finset.notMem_empty _)
              · exact Finset.mem_union_right _ h22)
      · -- Subcase a = 1, b = 1, e4 = 0
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        obtain ⟨x₁, hX1_eq⟩ := Finset.card_eq_one.mp ha1
        obtain ⟨y₁, hY1_eq⟩ := Finset.card_eq_one.mp hb1
        have hx1_X1 : x₁ ∈ X₁ := by rw [hX1_eq]; simp
        have hy1_Y1 : y₁ ∈ Y₁ := by rw [hY1_eq]; simp
        have hx1_x : G.Adj x x₁ := (G.mem_neighborFinset x x₁).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1).1
        have hy1_y : G.Adj y y₁ := (G.mem_neighborFinset y y₁).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1).1
        have hx1_ny : ¬ G.Adj y x₁ := fun hadj' => by
          have hs := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1
          have hw_ne : x₁ ≠ w := fun heq => hs.2 (by simp [heq])
          exact (Finset.mem_sdiff.mp hx1_X1).2
            (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x₁).mpr hadj', by simp [hw_ne, hx1_x.ne.symm]⟩)
        have hy1_nx : ¬ G.Adj x y₁ := fun hadj' => by
          have hs := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1
          have hw_ne : y₁ ≠ w := fun heq => hs.2 (by simp [heq])
          exact (Finset.mem_sdiff.mp hy1_Y1).2
            (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y₁).mpr hadj', by simp [hw_ne, hy1_y.ne.symm]⟩)
        have hx1_L2 : x₁ ∈ L₂ := Finset.mem_union_left _ (Finset.mem_sdiff.mp hx1_X1).1
        have hy1_L2 : y₁ ∈ L₂ := Finset.mem_union_right _ (Finset.mem_sdiff.mp hy1_Y1).1
        have hx1_nw : x₁ ≠ w := fun heq => by have := (hL2_iff x₁).mp hx1_L2; rw [heq, SimpleGraph.dist_self] at this; omega
        have hy1_nw : y₁ ≠ w := fun heq => by have := (hL2_iff y₁).mp hy1_L2; rw [heq, SimpleGraph.dist_self] at this; omega
        have hx1_nC : x₁ ∉ C := fun hm => (Finset.mem_sdiff.mp hx1_X1).2 (Finset.mem_inter.mp hm).2
        have hy1_nC : y₁ ∉ C := fun hm => (Finset.mem_sdiff.mp hy1_Y1).2 (Finset.mem_inter.mp hm).1
        have hx1_ne_y : x₁ ≠ y := fun heq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1).2 (by simp [heq])
        have hy1_ne_x : y₁ ≠ x := fun heq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1).2 (by simp [heq])
        have hUx_x1 : ∀ u ∈ Ux, G.Adj u x₁ := fun u hu => by
          obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w u
          have hp3 : p.length = 3 := by rw [hp, hUx_d3 u hu]
          have h2u_adj : G.Adj (p.getVert 2) u := by
            have := p.adj_getVert_succ (i := 2) (by omega)
            rwa [show p.getVert 3 = u from by rw [← hp3, Walk.getVert_length]] at this
          have h2_in := hUx_sub_all u hu ((G.mem_neighborFinset u _).mpr h2u_adj.symm)
          have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
          have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
          have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
          have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
          have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
            have := (Finset.mem_filter.mp hm).2.1; omega
          rcases Finset.mem_union.mp h2_in with h1 | h2
          · rcases Finset.mem_union.mp h1 with hX | hU
            · rw [hX1_eq, Finset.mem_singleton] at hX; exact hX ▸ h2u_adj.symm
            · exact absurd (Finset.mem_of_mem_erase hU) h2_nUx
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · rcases Finset.mem_union.mp h21 with hUxy | hL4
              · exact absurd hUxy h2_nUxy
              · exact absurd hL4 h2_nL4
            · exact absurd h22 h2_nUy
        have hUy_y1 : ∀ v ∈ Uy, G.Adj v y₁ := fun v hv => by
          obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
          have hp3 : p.length = 3 := by rw [hp, hUy_d3 v hv]
          have h2v_adj : G.Adj (p.getVert 2) v := by
            have := p.adj_getVert_succ (i := 2) (by omega)
            rwa [show p.getVert 3 = v from by rw [← hp3, Walk.getVert_length]] at this
          have h2_in := hUy_sub_all v hv ((G.mem_neighborFinset v _).mpr h2v_adj.symm)
          have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
          have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
          have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
          have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
          have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
            have := (Finset.mem_filter.mp hm).2.1; omega
          rcases Finset.mem_union.mp h2_in with h1 | h2
          · rcases Finset.mem_union.mp h1 with hY | hU
            · rw [hY1_eq, Finset.mem_singleton] at hY; exact hY ▸ h2v_adj.symm
            · exact absurd (Finset.mem_of_mem_erase hU) h2_nUy
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · rcases Finset.mem_union.mp h21 with hUxy | hL4
              · exact absurd hUxy h2_nUxy
              · exact absurd hL4 h2_nL4
            · exact absurd h22 h2_nUx
        have hdisj_Uxy : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu hv => by
          rcases Finset.mem_union.mp (hO3_sub_E (Finset.mem_sdiff.mp hu).1) with h1 | h2
          · exact (Finset.mem_sdiff.mp hv).2 h1
          · exact (Finset.mem_sdiff.mp hu).2 h2
        have hUx_N2z : ∀ z ∈ C, G.Adj z x₁ → ∀ u ∈ Ux, u ∈ secondNeighbors G z := fun z hz hzx1 u hu => by
          have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)
          have hu_d3 := hUx_d3 u hu
          have hnzu : ¬ G.Adj z u := fun hadj' => by
            have hm := hC_sub_Uxy z hz ((G.mem_neighborFinset z u).mpr hadj')
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hxy' | hL2'
              · rcases Finset.mem_insert.mp hxy' with rfl | hy'
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hu_d3; omega
                · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hu_d3; omega
              · have := (hL2_iff u).mp (Finset.mem_of_mem_erase hL2'); omega
            · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          exact mem_secondNeighbors.mpr ⟨fun heq => by rw [heq] at hu_d3; omega, hnzu, x₁, hzx1, (hUx_x1 u hu).symm⟩
        have hUy_N2z : ∀ z ∈ C, G.Adj z y₁ → ∀ v ∈ Uy, v ∈ secondNeighbors G z := fun z hz hzy1 v hv => by
          have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)
          have hv_d3 := hUy_d3 v hv
          have hnzv : ¬ G.Adj z v := fun hadj' => by
            have hm := hC_sub_Uxy z hz ((G.mem_neighborFinset z v).mpr hadj')
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hxy' | hL2'
              · rcases Finset.mem_insert.mp hxy' with rfl | hy'
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hv_d3; omega
                · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hv_d3; omega
              · have := (hL2_iff v).mp (Finset.mem_of_mem_erase hL2'); omega
            · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
          exact mem_secondNeighbors.mpr ⟨fun heq => by rw [heq] at hv_d3; omega, hnzv, y₁, hzy1, (hUy_y1 v hv).symm⟩
        have hC_no_both : ∀ z ∈ C, ¬ (G.Adj z x₁ ∧ G.Adj z y₁) := fun z hz ⟨hzx1, hzy1⟩ => by
          have hzL2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hz).1
          have hz_d2 := (hL2_iff z).mp hzL2
          have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
          have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1).symm
          have hw_N2 : w ∈ secondNeighbors G z := mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
            have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hz_nx, hwx.symm⟩
          have hsub : insert w (Ux ∪ Uy) ⊆ secondNeighbors G z := fun a ha => by
            rcases Finset.mem_insert.mp ha with rfl | haU
            · exact hw_N2
            · rcases Finset.mem_union.mp haU with hu | hv
              · exact hUx_N2z z hz hzx1 a hu
              · exact hUy_N2z z hz hzy1 a hv
          have hw_nU : w ∉ Ux ∪ Uy := fun hm => by
            rcases Finset.mem_union.mp hm with hu | hv
            · have := hUx_d3 w hu; simp at this
            · have := hUy_d3 w hv; simp at this
          have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
          rw [Finset.card_insert_of_notMem hw_nU, Finset.card_union_of_disjoint hdisj_Uxy] at hc
          dsimp only [px, py, q, a, b, δ_x, δ_y] at hc hslack_sum ⊢
          omega
        by_cases hq0 : q = 0
        · have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
          have hdw0 : δ_w = 0 := by
            by_contra hdw_ne
            have hdw1 : δ_w = 1 := by omega
            have hC_pos : 0 < C.card := by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega
            obtain ⟨z, hzC⟩ := Finset.card_pos.mp hC_pos
            have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
            have hz_nw : z ≠ w := fun heq => by have := (hL2_iff z).mp hz_L2; rw [heq, SimpleGraph.dist_self] at this; omega
            have hz_deg : σ ≤ G.degree z := hdeg_ge z hz_nw
            have hz_sub : G.neighborFinset z ⊆ {x, y} ∪ L₂.erase z := fun v hvN => by
              rcases Finset.mem_union.mp (hC_sub_Uxy z hzC hvN) with h1 | h2
              · exact h1
              · rw [hUxy_empty] at h2; exact absurd h2 (Finset.notMem_empty _)
            have hx1_ne_z : x₁ ≠ z := fun heq => hx1_nC (heq ▸ hzC)
            have hy1_ne_z : y₁ ≠ z := fun heq => hy1_nC (heq ▸ hzC)
            have hex_miss : ∃ m ∈ ({x₁, y₁} : Finset α), m ∉ G.neighborFinset z := by
              by_contra hnone
              push Not at hnone
              exact hC_no_both z hzC ⟨((G.mem_neighborFinset z x₁).mp (hnone x₁ (by simp))),
                ((G.mem_neighborFinset z y₁).mp (hnone y₁ (by simp)))⟩
            obtain ⟨m, hm_pair, hm_nN⟩ := hex_miss
            have hm_in_er : m ∈ L₂.erase z := Finset.mem_erase.mpr (by
              rcases Finset.mem_insert.mp hm_pair with rfl | hm'
              · exact ⟨hx1_ne_z, hx1_L2⟩
              · rw [Finset.mem_singleton.mp hm']; exact ⟨hy1_ne_z, hy1_L2⟩)
            have hz_sub2 : G.neighborFinset z ⊆ {x, y} ∪ (L₂.erase z).erase m := fun v hvN => by
              rcases Finset.mem_union.mp (hz_sub hvN) with h1 | h2
              · exact Finset.mem_union_left _ h1
              · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, h2⟩)
                intro heq; rw [heq] at hvN; exact hm_nN hvN
            have hc := (Finset.card_le_card hz_sub2).trans (Finset.card_union_le ({x, y} : Finset α) ((L₂.erase z).erase m))
            have h2_card := Finset.card_le_two (a := x) (b := y)
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hm_in_er,
              Finset.card_erase_of_mem hz_L2] at hc
            dsimp only [e₄, δ_w] at hdw1 hc
            omega
          have hC_card : C.card = σ - 2 := by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega
          have hC_ex_miss : ∀ z ∈ C, (¬ G.Adj z x₁ ∧ G.Adj z y₁) ∨ (G.Adj z x₁ ∧ ¬ G.Adj z y₁) := by
            intro z hzC
            have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
            have hz_nw : z ≠ w := fun heq => by have := (hL2_iff z).mp hz_L2; rw [heq, SimpleGraph.dist_self] at this; omega
            have hz_deg : σ ≤ G.degree z := hdeg_ge z hz_nw
            have hz_sub : G.neighborFinset z ⊆ {x, y} ∪ L₂.erase z := fun v hvN => by
              rcases Finset.mem_union.mp (hC_sub_Uxy z hzC hvN) with h1 | h2
              · exact h1
              · rw [hUxy_empty] at h2; exact absurd h2 (Finset.notMem_empty _)
            have hx1_ne_z : x₁ ≠ z := fun heq => hx1_nC (heq ▸ hzC)
            have hy1_ne_z : y₁ ≠ z := fun heq => hy1_nC (heq ▸ hzC)
            have hmiss_le1 : ¬ (¬ G.Adj z x₁ ∧ ¬ G.Adj z y₁) := fun ⟨hn1, hn2⟩ => by
              have hx1_ne_y1 : x₁ ≠ y₁ := fun heq => by rw [heq] at hx1_x; exact hy1_nx hx1_x
              have hz_sub2 : G.neighborFinset z ⊆ {x, y} ∪ ((L₂.erase z).erase x₁).erase y₁ := fun v hvN => by
                rcases Finset.mem_union.mp (hz_sub hvN) with h1 | h2
                · exact Finset.mem_union_left _ h1
                · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun heq => by
                      rw [heq] at hvN; exact hn2 ((G.mem_neighborFinset z y₁).mp hvN),
                    Finset.mem_erase.mpr ⟨fun heq => by
                      rw [heq] at hvN; exact hn1 ((G.mem_neighborFinset z x₁).mp hvN), h2⟩⟩)
              have hc := (Finset.card_le_card hz_sub2).trans (Finset.card_union_le ({x, y} : Finset α) _)
              have hy1_mem2 : y₁ ∈ (L₂.erase z).erase x₁ :=
                Finset.mem_erase.mpr ⟨hx1_ne_y1.symm, Finset.mem_erase.mpr ⟨hy1_ne_z, hy1_L2⟩⟩
              have hx1_mem1 : x₁ ∈ L₂.erase z := Finset.mem_erase.mpr ⟨hx1_ne_z, hx1_L2⟩
              have h2_card := Finset.card_le_two (a := x) (b := y)
              rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hy1_mem2,
                Finset.card_erase_of_mem hx1_mem1, Finset.card_erase_of_mem hz_L2] at hc
              dsimp only [e₄, δ_w] at hdw0 hc
              omega
            by_cases h1 : G.Adj z x₁
            · exact Or.inr ⟨h1, fun h2 => hC_no_both z hzC ⟨h1, h2⟩⟩
            · exact Or.inl ⟨h1, by by_contra h2; exact hmiss_le1 ⟨h1, h2⟩⟩
          -- If any z in C misses x1, then delta_y = 1; if any z in C misses y1, then delta_x = 1!
          have hdy_of_nx1 : (∃ z ∈ C, ¬ G.Adj z x₁) → δ_y = 1 := by
            rintro ⟨z, hzC, hnzx1⟩
            have hzy1 : G.Adj z y₁ := by
              rcases hC_ex_miss z hzC with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exact absurd h1 hnzx1
            have hzL2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
            have hz_d2 := (hL2_iff z).mp hzL2
            have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
            have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).1).1).symm
            have hsub : ({w, x₁} : Finset α) ∪ Uy ⊆ secondNeighbors G z := fun v hv => by
              rcases Finset.mem_union.mp hv with h1 | h2
              · rcases Finset.mem_insert.mp h1 with rfl | h1'
                · exact mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
                    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hz_nx, hwx.symm⟩
                · rw [Finset.mem_singleton.mp h1']
                  exact mem_secondNeighbors.mpr ⟨fun heq => hx1_nC (heq ▸ hzC), hnzx1, x, hz_nx, hx1_x⟩
              · exact hUy_N2z z hzC hzy1 v h2
            have hdisj : Disjoint ({w, x₁} : Finset α) Uy := Finset.disjoint_left.mpr fun v hv1 hv2 => by
              have := hUy_d3 v hv2
              rcases Finset.mem_insert.mp hv1 with rfl | hv1'
              · simp at this
              · rw [Finset.mem_singleton.mp hv1'] at this
                have := (hL2_iff x₁).mp hx1_L2; omega
            have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hx1_nw.symm] at hc
            dsimp only [py, q, a, δ_y] at hc hslack_sum ⊢
            omega
          have hdx_of_ny1 : (∃ z ∈ C, ¬ G.Adj z y₁) → δ_x = 1 := by
            rintro ⟨z, hzC, hnzy1⟩
            have hzx1 : G.Adj z x₁ := by
              rcases hC_ex_miss z hzC with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd h2 hnzy1
              · exact h1
            have hzL2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
            have hz_d2 := (hL2_iff z).mp hzL2
            have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
            have hz_ny : G.Adj z y := ((G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).2).1).symm
            have hsub : ({w, y₁} : Finset α) ∪ Ux ⊆ secondNeighbors G z := fun v hv => by
              rcases Finset.mem_union.mp hv with h1 | h2
              · rcases Finset.mem_insert.mp h1 with rfl | h1'
                · exact mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
                    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, y, hz_ny, hwy.symm⟩
                · rw [Finset.mem_singleton.mp h1']
                  exact mem_secondNeighbors.mpr ⟨fun heq => hy1_nC (heq ▸ hzC), hnzy1, y, hz_ny, hy1_y⟩
              · exact hUx_N2z z hzC hzx1 v h2
            have hdisj : Disjoint ({w, y₁} : Finset α) Ux := Finset.disjoint_left.mpr fun v hv1 hv2 => by
              have := hUx_d3 v hv2
              rcases Finset.mem_insert.mp hv1 with rfl | hv1'
              · simp at this
              · rw [Finset.mem_singleton.mp hv1'] at this
                have := (hL2_iff y₁).mp hy1_L2; omega
            have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hy1_nw.symm] at hc
            dsimp only [px, q, b, δ_x] at hc hslack_sum ⊢
            omega
          have hC_pos : 0 < C.card := by omega
          obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp hC_pos
          rcases hC_ex_miss z₀ hz0 with ⟨hnx1, _⟩ | ⟨_, hny1⟩
          · have hdy1 : δ_y = 1 := hdy_of_nx1 ⟨z₀, hz0, hnx1⟩
            have hdx0 : δ_x = 0 := by omega
            have hC_all_nx1 : ∀ z ∈ C, ¬ G.Adj z x₁ := fun z hz => by
              by_contra hadj1
              have hny1' : ¬ G.Adj z y₁ := fun h2 => hC_no_both z hz ⟨hadj1, h2⟩
              have hdx1 := hdx_of_ny1 ⟨z, hz, hny1'⟩
              omega
            exact deg_two_adj_q0_half G h hσ hσ5 hxy hnbr hadj C Ux Uy hC_card
              (by dsimp only [px, q, b, δ_x] at hdx0 ⊢; omega)
              hx1_nC hx1_nw hx1_ne_y hx1_ny hx1_x (fun z hz => (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1))
              hC_all_nx1 (fun z hz => (G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1)
              hUy_d3 (fun v hv => (Finset.mem_sdiff.mp hv).2) hUx_d3 hUx_x1
              (fun u hu v hvN => by
                rcases Finset.mem_union.mp (hUx_sub_all u hu hvN) with h1 | h2
                · rcases Finset.mem_union.mp h1 with hX | hU
                  · rw [hX1_eq] at hX; exact Finset.mem_union_left _ (Finset.mem_union_left _ hX)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hU)
                · rcases Finset.mem_union.mp h2 with h21 | h22
                  · rcases Finset.mem_union.mp h21 with hUxy | hL4
                    · rw [hUxy_empty] at hUxy; exact absurd hUxy (Finset.notMem_empty _)
                    · rw [hL4_empty] at hL4; exact absurd hL4 (Finset.notMem_empty _)
                  · exact Finset.mem_union_right _ h22)
          · have hdx1 : δ_x = 1 := hdx_of_ny1 ⟨z₀, hz0, hny1⟩
            have hdy0 : δ_y = 0 := by omega
            have hC_all_ny1 : ∀ z ∈ C, ¬ G.Adj z y₁ := fun z hz => by
              by_contra hadj1
              have hnx1' : ¬ G.Adj z x₁ := fun h2 => hC_no_both z hz ⟨h2, hadj1⟩
              have hdy1 := hdy_of_nx1 ⟨z, hz, hnx1'⟩
              omega
            exact deg_two_adj_q0_half G h hσ hσ5 hxy.symm (by rw [hnbr, Finset.pair_comm]) hadj.symm
              C Uy Ux hC_card
              (by dsimp only [py, q, a, δ_y] at hdy0 ⊢; omega)
              hy1_nC hy1_nw hy1_ne_x hy1_nx hy1_y (fun z hz => (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1))
              hC_all_ny1 (fun z hz => (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1)
              hUx_d3 (fun u hu => (Finset.mem_sdiff.mp hu).2) hUy_d3 hUy_y1
              (fun v hv u huN => by
                rcases Finset.mem_union.mp (hUy_sub_all v hv huN) with h1 | h2
                · rcases Finset.mem_union.mp h1 with hY | hU
                  · rw [hY1_eq] at hY; exact Finset.mem_union_left _ (Finset.mem_union_left _ hY)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hU)
                · rcases Finset.mem_union.mp h2 with h21 | h22
                  · rcases Finset.mem_union.mp h21 with hUxy | hL4
                    · rw [hUxy_empty] at hUxy; exact absurd hUxy (Finset.notMem_empty _)
                    · rw [hL4_empty] at hL4; exact absurd hL4 (Finset.notMem_empty _)
                  · exact Finset.mem_union_right _ h22)
        · -- q = 1, e4 = 0, a = 1, b = 1 => delta_w = delta_x = delta_y = 0
          have hq1 : q = 1 := by omega
          have hdw0 : δ_w = 0 := by omega
          have hdx0 : δ_x = 0 := by omega
          have hdy0 : δ_y = 0 := by omega
          obtain ⟨u₀, hUxy_eq⟩ := Finset.card_eq_one.mp hq1
          have hpx_eq : px = σ - 2 := by dsimp only [px, q, b, δ_x] at hdx0 ⊢; omega
          have hpy_eq : py = σ - 2 := by dsimp only [py, q, a, δ_y] at hdy0 ⊢; omega
          have hC_card : C.card = σ - 2 := by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega
          have hUy_ex_Ux : ∀ v ∈ Uy, ∃ u ∈ Ux, G.Adj u v := fun v hv => by
            have hv_d3 := hUy_d3 v hv
            have hv_nw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hv_d3; omega
            have hdeg_v : σ ≤ G.degree v := hdeg_ge v hv_nw
            by_contra hnone
            push Not at hnone
            have hsub : G.neighborFinset v ⊆ {y₁, u₀} ∪ Uy.erase v := fun z hz => by
              rcases Finset.mem_union.mp (hUy_sub_all v hv hz) with h1 | h2
              · rcases Finset.mem_union.mp h1 with hY | hU
                · rw [hY1_eq, Finset.mem_singleton] at hY; exact Finset.mem_union_left _ (by simp [hY])
                · exact Finset.mem_union_right _ hU
              · rcases Finset.mem_union.mp h2 with h21 | h22
                · rcases Finset.mem_union.mp h21 with hUxy | hL4
                  · rw [hUxy_eq, Finset.mem_singleton] at hUxy; exact Finset.mem_union_left _ (by simp [hUxy])
                  · rw [hL4_empty] at hL4; exact absurd hL4 (Finset.notMem_empty _)
                · exact absurd ((G.mem_neighborFinset v z).mp hz).symm (hnone z h22)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ({y₁, u₀} : Finset α) (Uy.erase v))
            have hp := Finset.card_le_two (a := y₁) (b := u₀)
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv] at hc
            dsimp only [py] at hpy_eq
            omega
          have hUx_ex_Uy : ∀ u ∈ Ux, ∃ v ∈ Uy, G.Adj u v := fun u hu => by
            have hu_d3 := hUx_d3 u hu
            have hu_nw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hu_d3; omega
            have hdeg_u : σ ≤ G.degree u := hdeg_ge u hu_nw
            by_contra hnone
            push Not at hnone
            have hsub : G.neighborFinset u ⊆ {x₁, u₀} ∪ Ux.erase u := fun z hz => by
              rcases Finset.mem_union.mp (hUx_sub_all u hu hz) with h1 | h2
              · rcases Finset.mem_union.mp h1 with hX | hU
                · rw [hX1_eq, Finset.mem_singleton] at hX; exact Finset.mem_union_left _ (by simp [hX])
                · exact Finset.mem_union_right _ hU
              · rcases Finset.mem_union.mp h2 with h21 | h22
                · rcases Finset.mem_union.mp h21 with hUxy | hL4
                  · rw [hUxy_eq, Finset.mem_singleton] at hUxy; exact Finset.mem_union_left _ (by simp [hUxy])
                  · rw [hL4_empty] at hL4; exact absurd hL4 (Finset.notMem_empty _)
                · exact absurd ((G.mem_neighborFinset u z).mp hz) (hnone z h22)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ({x₁, u₀} : Finset α) (Ux.erase u))
            have hp := Finset.card_le_two (a := x₁) (b := u₀)
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu] at hc
            dsimp only [px] at hpx_eq
            omega
          have hx1_dw := (hL2_iff x₁).mp hx1_L2
          have hy1_dw := (hL2_iff y₁).mp hy1_L2
          have hC_zx1 : ∀ z ∈ C, G.Adj z x₁ := fun z hzC => by
            by_contra hnz
            have hz_nx1 : z ≠ x₁ := fun heq => hx1_nC (heq ▸ hzC)
            have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).1).1).symm
            have hsub : ({w, y, z} : Finset α) ∪ Uy ⊆ secondNeighbors G x₁ := fun a ha => by
              rcases Finset.mem_union.mp ha with h1 | hv
              · rcases Finset.mem_insert.mp h1 with rfl | h2
                · exact mem_secondNeighbors.mpr ⟨hx1_nw.symm, fun hadj' => by
                    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hx1_x.symm, hwx.symm⟩
                · rcases Finset.mem_insert.mp h2 with rfl | h3
                  · exact mem_secondNeighbors.mpr ⟨hx1_ne_y.symm, fun hadj' => hx1_ny hadj'.symm, x, hx1_x.symm, hadj⟩
                  · rw [Finset.mem_singleton.mp h3]
                    exact mem_secondNeighbors.mpr ⟨hz_nx1, fun hadj' => hnz hadj'.symm, x, hx1_x.symm, hz_nx.symm⟩
              · obtain ⟨u, hu, huv⟩ := hUy_ex_Ux a hv
                have hvd3 := hUy_d3 a hv
                have hv_x1 : a ≠ x₁ := fun heq => by rw [heq] at hvd3; omega
                have hnx1v : ¬ G.Adj x₁ a := fun hadj' => by
                  have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
                    rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hvd3; omega)
                    (fun hxv => by
                      have := h.dist_triangle (u := w) (v := x) (w := a)
                      have h1 := dist_le_one_of_adj_de hwx
                      have h2 := dist_le_one_of_adj_de hxv
                      omega) hx1_x hadj'
                  exact (Finset.mem_sdiff.mp hv).2 (mem_posEvenDist.mpr ⟨fun heq => by
                    rw [heq] at hd2; simp at hd2, hd2 ▸ ⟨1, rfl⟩⟩)
                exact mem_secondNeighbors.mpr ⟨hv_x1, hnx1v, u, (hUx_x1 u hu).symm, huv⟩
            have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1)
            have hdisj : Disjoint ({w, y, z} : Finset α) Uy := Finset.disjoint_left.mpr fun a ha1 ha2 => by
              have := hUy_d3 a ha2
              rcases Finset.mem_insert.mp ha1 with rfl | ha'
              · simp at this
              · rcases Finset.mem_insert.mp ha' with rfl | ha''
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at this; omega
                · rw [Finset.mem_singleton.mp ha''] at this; omega
            have hwy_ne : w ≠ y := hwy.ne
            have hyz_ne : y ≠ z := fun heq => by rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hz_d2; omega
            have hzw_ne : w ≠ z := fun heq => by rw [← heq, SimpleGraph.dist_self] at hz_d2; omega
            have hcard3 : ({w, y, z} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hwy_ne, hzw_ne]), Finset.card_pair hyz_ne]
            have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x₁)
            rw [Finset.card_union_of_disjoint hdisj, hcard3] at hc
            dsimp only [py] at hpy_eq
            omega
          have hC_zy1 : ∀ z ∈ C, G.Adj z y₁ := fun z hzC => by
            by_contra hnz
            have hz_ny1 : z ≠ y₁ := fun heq => hy1_nC (heq ▸ hzC)
            have hz_ny : G.Adj z y := ((G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).2).1).symm
            have hsub : ({w, x, z} : Finset α) ∪ Ux ⊆ secondNeighbors G y₁ := fun a ha => by
              rcases Finset.mem_union.mp ha with h1 | hu
              · rcases Finset.mem_insert.mp h1 with rfl | h2
                · exact mem_secondNeighbors.mpr ⟨hy1_nw.symm, fun hadj' => by
                    have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, y, hy1_y.symm, hwy.symm⟩
                · rcases Finset.mem_insert.mp h2 with rfl | h3
                  · exact mem_secondNeighbors.mpr ⟨hy1_ne_x.symm, fun hadj' => hy1_nx hadj'.symm, y, hy1_y.symm, hadj.symm⟩
                  · rw [Finset.mem_singleton.mp h3]
                    exact mem_secondNeighbors.mpr ⟨hz_ny1, fun hadj' => hnz hadj'.symm, y, hy1_y.symm, hz_ny.symm⟩
              · obtain ⟨v, hv, huv⟩ := hUx_ex_Uy a hu
                have hud3 := hUx_d3 a hu
                have hu_y1 : a ≠ y₁ := fun heq => by rw [heq] at hud3; omega
                have hny1u : ¬ G.Adj y₁ a := fun hadj' => by
                  have hd2 := dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
                    rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hud3; omega)
                    (fun hyv => by
                      have := h.dist_triangle (u := w) (v := y) (w := a)
                      have h1 := dist_le_one_of_adj_de hwy
                      have h2 := dist_le_one_of_adj_de hyv
                      omega) hy1_y hadj'
                  exact (Finset.mem_sdiff.mp hu).2 (mem_posEvenDist.mpr ⟨fun heq => by
                    rw [heq] at hd2; simp at hd2, hd2 ▸ ⟨1, rfl⟩⟩)
                exact mem_secondNeighbors.mpr ⟨hu_y1, hny1u, v, (hUy_y1 v hv).symm, huv.symm⟩
            have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1)
            have hdisj : Disjoint ({w, x, z} : Finset α) Ux := Finset.disjoint_left.mpr fun a ha1 ha2 => by
              have := hUx_d3 a ha2
              rcases Finset.mem_insert.mp ha1 with rfl | ha'
              · simp at this
              · rcases Finset.mem_insert.mp ha' with rfl | ha''
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at this; omega
                · rw [Finset.mem_singleton.mp ha''] at this; omega
            have hwx_ne : w ≠ x := hwx.ne
            have hxz_ne : x ≠ z := fun heq => by rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hz_d2; omega
            have hzw_ne : w ≠ z := fun heq => by rw [← heq, SimpleGraph.dist_self] at hz_d2; omega
            have hcard3 : ({w, x, z} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hwx_ne, hzw_ne]), Finset.card_pair hxz_ne]
            have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ y₁)
            rw [Finset.card_union_of_disjoint hdisj, hcard3] at hc
            dsimp only [px] at hpx_eq
            omega
          have hC_pos : 0 < C.card := by omega
          obtain ⟨z, hzC⟩ := Finset.card_pos.mp hC_pos
          exact hC_no_both z hzC ⟨hC_zx1 z hzC, hC_zy1 z hzC⟩
  · -- Case e4 = 1: forces a = 1, b = 1, delta_w = 0, q + delta_x + delta_y <= 1
    have he4_1 : e₄ = 1 := by omega
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hdw0 : δ_w = 0 := by omega
    obtain ⟨z₄, hL4_eq⟩ := Finset.card_eq_one.mp he4_1
    obtain ⟨x₁, hX1_eq⟩ := Finset.card_eq_one.mp ha1
    obtain ⟨y₁, hY1_eq⟩ := Finset.card_eq_one.mp hb1
    have hz4_L4 : z₄ ∈ L₄ := by rw [hL4_eq]; simp
    have hz4_d4 : G.dist w z₄ = 4 := by
      obtain ⟨hd4, hev4⟩ := (Finset.mem_filter.mp hz4_L4).2
      by_contra hne4
      have hge6 : 6 ≤ G.dist w z₄ := by
        by_contra hlt
        have : G.dist w z₄ = 5 := by omega
        rw [this] at hev4; exact absurd hev4 (by decide)
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w z₄
      have h4_le : 4 ≤ p.length := by rw [hp]; omega
      have hd_p4 := (dist_getVert_of_shortest_walk_de h p hp h4_le).1
      have hp4_L4 : p.getVert 4 ∈ L₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hd_p4]; exact ⟨2, rfl⟩⟩
      rw [hL4_eq, Finset.mem_singleton] at hp4_L4
      rw [hp4_L4] at hd_p4
      omega
    have hz4_nw : z₄ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz4_d4; omega
    have hz4_sub_O3 : G.neighborFinset z₄ ⊆ Ux ∪ Uxy ∪ Uy := fun v hv => by
      have hv_adj : G.Adj z₄ v := (G.mem_neighborFinset z₄ v).mp hv
      have hv_ge3 : 3 ≤ G.dist w v := by
        have := h.dist_triangle (u := w) (v := v) (w := z₄)
        have h1 := dist_le_one_of_adj_de hv_adj.symm
        omega
      have hv_ne4 : G.dist w v ≠ 4 := fun h4 => by
        have hm : v ∈ L₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [h4]; exact ⟨2, rfl⟩⟩
        rw [hL4_eq, Finset.mem_singleton] at hm
        exact hv_adj.ne (hm.symm)
      have htri_v := h.dist_triangle (u := w) (v := z₄) (w := v)
      have hzv_le := dist_le_one_of_adj_de hv_adj
      have hv_odd : ¬ Even (G.dist w v) := by
        by_contra hev
        obtain ⟨k, hk⟩ := hev
        have : G.dist w v = 4 := by omega
        exact hv_ne4 this
      have hvO3 : v ∈ O₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ge3, hv_odd⟩
      rcases Finset.mem_union.mp (hO3_sub_E hvO3) with h1 | h2
      · by_cases h2' : v ∈ E₂
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨h1, h2'⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvO3, h2'⟩))
      · by_cases h1' : v ∈ E₁
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨h1', h2⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvO3, h1'⟩)
    have hO3_visit_z4 : ∀ u ∈ O₃, 5 ≤ G.dist w u → G.dist w u = 5 ∧ G.Adj z₄ u := fun u hu hge5 => by
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w u
      have h4_le : 4 ≤ p.length := by rw [hp]; omega
      have hd_p4 := (dist_getVert_of_shortest_walk_de h p hp h4_le).1
      have hp4_eq : p.getVert 4 = z₄ := by
        have hm : p.getVert 4 ∈ L₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hd_p4]; exact ⟨2, rfl⟩⟩
        rwa [hL4_eq, Finset.mem_singleton] at hm
      have hne6 : p.length ≠ 6 := fun h6 => by
        have hodd := (Finset.mem_filter.mp hu).2.2
        rw [← hp, h6] at hodd; exact hodd ⟨3, rfl⟩
      have hlt7 : p.length < 7 := by
        by_contra hge7
        have hd_p6 := (dist_getVert_of_shortest_walk_de h p hp (by omega : 6 ≤ p.length)).1
        have hp6_eq : p.getVert 6 = z₄ := by
          have hm : p.getVert 6 ∈ L₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hd_p6]; exact ⟨3, rfl⟩⟩
          rwa [hL4_eq, Finset.mem_singleton] at hm
        rw [hp6_eq] at hd_p6
        rw [hp4_eq] at hd_p4
        omega
      have hp5 : p.length = 5 := by rw [← hp] at hge5; omega
      have hadj45 : G.Adj (p.getVert 4) (p.getVert 5) := p.adj_getVert_succ (i := 4) (by omega)
      rw [hp4_eq, show p.getVert 5 = u from by rw [← hp5, Walk.getVert_length]] at hadj45
      exact ⟨by rw [← hp, hp5], hadj45⟩
    have hdx_y_range : (G.dist x z₄ = 3 ∨ G.dist x z₄ = 4) ∧ (G.dist y z₄ = 3 ∨ G.dist y z₄ = 4) ∧
        (G.dist x z₄ = 3 ∨ G.dist y z₄ = 3) := by
      have htri_x : G.dist w z₄ ≤ G.dist w x + G.dist x z₄ := h.dist_triangle
      have htri_y : G.dist w z₄ ≤ G.dist w y + G.dist y z₄ := h.dist_triangle
      have hdx_le : G.dist x z₄ ≤ G.dist x w + G.dist w z₄ := h.dist_triangle
      have hdy_le : G.dist y z₄ ≤ G.dist y w + G.dist w z₄ := h.dist_triangle
      have hx1 : G.dist w x ≤ 1 := dist_le_one_of_adj_de hwx
      have hy1 : G.dist w y ≤ 1 := dist_le_one_of_adj_de hwy
      have hwx1 : G.dist x w ≤ 1 := dist_le_one_of_adj_de hwx.symm
      have hwy1 : G.dist y w ≤ 1 := dist_le_one_of_adj_de hwy.symm
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w z₄
      have hp4 : p.length = 4 := by rw [hp, hz4_d4]
      have h1_adj : G.Adj w (p.getVert 1) := by simpa using p.adj_getVert_succ (i := 0) (by omega)
      have h1_mem : p.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
      have hd_1z4 := (dist_getVert_of_shortest_walk_de h p hp (by omega : 1 ≤ p.length)).2
      rw [hz4_d4] at hd_1z4
      have h_one3 : G.dist x z₄ = 3 ∨ G.dist y z₄ = 3 := by
        rcases Finset.mem_insert.mp h1_mem with hx' | hy'
        · left; exact hx' ▸ hd_1z4
        · right; exact (Finset.mem_singleton.mp hy') ▸ hd_1z4
      have hxy1 : G.dist x y ≤ 1 := dist_le_one_of_adj_de hadj
      have hyx1 : G.dist y x ≤ 1 := dist_le_one_of_adj_de hadj.symm
      have htri_xy : G.dist x z₄ ≤ G.dist x y + G.dist y z₄ := h.dist_triangle
      have htri_yx : G.dist y z₄ ≤ G.dist y x + G.dist x z₄ := h.dist_triangle
      omega
    have hE1_d2_of : ∀ u ∈ Ux, G.dist w u = 3 → G.dist x u = 2 := fun u hu hdu3 => by
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w u
      have hp3 : p.length = 3 := by rw [hp, hdu3]
      have h2u_adj : G.Adj (p.getVert 2) u := by
        have := p.adj_getVert_succ (i := 2) (by omega)
        rwa [show p.getVert 3 = u from by rw [← hp3, Walk.getVert_length]] at this
      have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
      have h2_in := hUx_sub_all u hu ((G.mem_neighborFinset u _).mpr h2u_adj.symm)
      have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1; omega
      have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1; omega
      have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
      have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1; omega
      rcases Finset.mem_union.mp h2_in with h1 | h2
      · rcases Finset.mem_union.mp h1 with hX | hU
        · have hx2 : G.Adj x (p.getVert 2) := (G.mem_neighborFinset x _).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hX).1).1
          have hnxu : ¬ G.Adj x u := fun hxu => by
            have := h.dist_triangle (u := w) (v := x) (w := u)
            have h1' := dist_le_one_of_adj_de hwx
            have h2' := dist_le_one_of_adj_de hxu
            omega
          exact dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
            rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hdu3; omega) hnxu hx2 h2u_adj
        · exact absurd (Finset.mem_of_mem_erase hU) h2_nUx
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · rcases Finset.mem_union.mp h21 with hUxy | hL4
          · exact absurd hUxy h2_nUxy
          · exact absurd hL4 h2_nL4
        · exact absurd h22 h2_nUy
    have hE2_d2_of : ∀ v ∈ Uy, G.dist w v = 3 → G.dist y v = 2 := fun v hv hdv3 => by
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
      have hp3 : p.length = 3 := by rw [hp, hdv3]
      have h2v_adj : G.Adj (p.getVert 2) v := by
        have := p.adj_getVert_succ (i := 2) (by omega)
        rwa [show p.getVert 3 = v from by rw [← hp3, Walk.getVert_length]] at this
      have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
      have h2_in := hUy_sub_all v hv ((G.mem_neighborFinset v _).mpr h2v_adj.symm)
      have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1; omega
      have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1; omega
      have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
      have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1; omega
      rcases Finset.mem_union.mp h2_in with h1 | h2
      · rcases Finset.mem_union.mp h1 with hY | hU
        · have hy2 : G.Adj y (p.getVert 2) := (G.mem_neighborFinset y _).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hY).1).1
          have hnyv : ¬ G.Adj y v := fun hyv => by
            have := h.dist_triangle (u := w) (v := y) (w := v)
            have h1' := dist_le_one_of_adj_de hwy
            have h2' := dist_le_one_of_adj_de hyv
            omega
          exact dist_eq_two_of_adj_adj_not_adj_de h (fun heq => by
            rw [← heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hdv3; omega) hnyv hy2 h2v_adj
        · exact absurd (Finset.mem_of_mem_erase hU) h2_nUy
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · rcases Finset.mem_union.mp h21 with hUxy | hL4
          · exact absurd hUxy h2_nUxy
          · exact absurd hL4 h2_nL4
        · exact absurd h22 h2_nUx
    have hdx_eq3 : G.dist x z₄ = 3 := by
      rcases hdx_y_range.1 with h3 | h4
      · exact h3
      · exfalso
        have hdy3 : G.dist y z₄ = 3 := by rcases hdx_y_range.2.2 with h' | h'; omega; exact h'
        have hz4_nx : z₄ ≠ x := fun heq => by rw [heq] at h4; simp at h4
        have hz4_E1 : z₄ ∈ E₁ := mem_posEvenDist.mpr ⟨hz4_nx, h4 ▸ ⟨2, rfl⟩⟩
        have hz4_nY1 : z₄ ∉ Y₁ := fun hm => by
          have := (hL2_iff z₄).mp (Finset.mem_union_right _ (Finset.mem_sdiff.mp hm).1)
          omega
        have hz4_nUx : z₄ ∉ Ux := fun hm => by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.2
          rw [hz4_d4] at this; exact this ⟨2, rfl⟩
        have hz4_nUxy : z₄ ∉ Uxy := fun hm => by
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.2
          rw [hz4_d4] at this; exact this ⟨2, rfl⟩
        have hsub : insert z₄ (Y₁ ∪ (Ux ∪ Uxy)) ⊆ E₁ := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hz4_E1
          · rcases Finset.mem_union.mp hz' with hzY | hzO
            · obtain ⟨hvA2, hvnA1⟩ := Finset.mem_sdiff.mp hzY
              have hv_y : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hvA2).1
              have hv_nw : z ≠ w := fun heq => (Finset.mem_sdiff.mp hvA2).2 (by simp [heq])
              have hv_nx : z ≠ x := fun heq => (Finset.mem_sdiff.mp hvA2).2 (by simp [heq])
              have hnxv : ¬ G.Adj x z := fun hxz => hvnA1 (Finset.mem_sdiff.mpr
                ⟨(G.mem_neighborFinset x z).mpr hxz, by simp [hv_nw, hv_y.ne.symm]⟩)
              exact mem_posEvenDist.mpr ⟨hv_nx, (dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hv_nx) hnxv hadj hv_y) ▸ ⟨1, rfl⟩⟩
            · rcases Finset.mem_union.mp hzO with h1 | h2
              · rcases Finset.mem_union.mp (hO3_sub_E (Finset.mem_sdiff.mp h1).1) with hE1 | hE2
                · exact hE1
                · exact absurd hE2 (Finset.mem_sdiff.mp h1).2
              · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
        have hz4_nrest : z₄ ∉ Y₁ ∪ (Ux ∪ Uxy) := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hz4_nY1 h1
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · exact hz4_nUx h21
            · exact hz4_nUxy h22
        have hd_YO : Disjoint Y₁ (Ux ∪ Uxy) := Finset.disjoint_left.mpr fun z h1 h2 => by
          have := (hL2_iff z).mp (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
          have hO3z : z ∈ O₃ := by
            rcases Finset.mem_union.mp h2 with hu | hu
            · exact (Finset.mem_sdiff.mp hu).1
            · exact (Finset.mem_inter.mp hu).1
          have := (Finset.mem_filter.mp hO3z).2.1
          omega
        have hd_Ux_Uxy : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ x)
        rw [Finset.card_insert_of_notMem hz4_nrest, Finset.card_union_of_disjoint hd_YO,
          Finset.card_union_of_disjoint hd_Ux_Uxy] at hc
        have hdx_ge1 : 1 ≤ δ_x := by dsimp only [δ_x, b, px, q] at hc ⊢; omega
        have hq0 : q = 0 := by omega
        have hdy0 : δ_y = 0 := by omega
        have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
        have hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3 := fun u hu => by
          obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
          by_contra hne3
          have hge5 : 5 ≤ G.dist w u := by
            by_contra hlt
            have h4eq : G.dist w u = 4 := by omega
            rw [h4eq] at hodd
            exact hodd ⟨2, rfl⟩
          obtain ⟨hd5, hz4u⟩ := hO3_visit_z4 u (Finset.mem_sdiff.mp hu).1 hge5
          have hdy_u_le : G.dist y u ≤ 4 := by
            have := h.dist_triangle (u := y) (v := z₄) (w := u)
            have h1 := dist_le_one_of_adj_de hz4u
            omega
          have hdy_u_ge : 4 ≤ G.dist y u := by
            have := h.dist_triangle (u := w) (v := y) (w := u)
            have h1 := dist_le_one_of_adj_de hwy
            omega
          have hdy_u4 : G.dist y u = 4 := by omega
          exact (Finset.mem_sdiff.mp hu).2 (mem_posEvenDist.mpr ⟨fun heq => by
            rw [heq, SimpleGraph.dist_self] at hdy_u4; omega, hdy_u4 ▸ ⟨2, rfl⟩⟩)
        exact deg_two_adj_e4_one_dx_zero G h hσ5 hxy hnbr Ux Uy (by dsimp only [py, a, q, δ_y] at hdy0 ⊢; omega)
          hz4_d4 (fun z hz => by
            rcases Finset.mem_union.mp (hz4_sub_O3 hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hUx | hUxy
              · exact Finset.mem_union_left _ hUx
              · rw [hUxy_empty] at hUxy; exact absurd hUxy (Finset.notMem_empty _)
            · exact Finset.mem_union_right _ h2)
          hUx_d3 hE1_d2_of h4
    have hdy_eq3 : G.dist y z₄ = 3 := by
      rcases hdx_y_range.2.1 with h3 | h4
      · exact h3
      · exfalso
        have hz4_ny : z₄ ≠ y := fun heq => by rw [heq] at h4; simp at h4
        have hz4_E2 : z₄ ∈ E₂ := mem_posEvenDist.mpr ⟨hz4_ny, h4 ▸ ⟨2, rfl⟩⟩
        have hz4_nX1 : z₄ ∉ X₁ := fun hm => by
          have := (hL2_iff z₄).mp (Finset.mem_union_left _ (Finset.mem_sdiff.mp hm).1)
          omega
        have hz4_nUy : z₄ ∉ Uy := fun hm => by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.2
          rw [hz4_d4] at this; exact this ⟨2, rfl⟩
        have hz4_nUxy : z₄ ∉ Uxy := fun hm => by
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.2
          rw [hz4_d4] at this; exact this ⟨2, rfl⟩
        have hsub : insert z₄ (X₁ ∪ (Uy ∪ Uxy)) ⊆ E₂ := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hz4_E2
          · rcases Finset.mem_union.mp hz' with hzX | hzO
            · obtain ⟨hvA1, hvnA2⟩ := Finset.mem_sdiff.mp hzX
              have hv_x : G.Adj x z := (G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp hvA1).1
              have hv_nw : z ≠ w := fun heq => (Finset.mem_sdiff.mp hvA1).2 (by simp [heq])
              have hv_ny : z ≠ y := fun heq => (Finset.mem_sdiff.mp hvA1).2 (by simp [heq])
              have hnyv : ¬ G.Adj y z := fun hyz => hvnA2 (Finset.mem_sdiff.mpr
                ⟨(G.mem_neighborFinset y z).mpr hyz, by simp [hv_nw, hv_x.ne.symm]⟩)
              exact mem_posEvenDist.mpr ⟨hv_ny, (dist_eq_two_of_adj_adj_not_adj_de h (Ne.symm hv_ny) hnyv hadj.symm hv_x) ▸ ⟨1, rfl⟩⟩
            · rcases Finset.mem_union.mp hzO with h1 | h2
              · rcases Finset.mem_union.mp (hO3_sub_E (Finset.mem_sdiff.mp h1).1) with hE1 | hE2
                · exact absurd hE1 (Finset.mem_sdiff.mp h1).2
                · exact hE2
              · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
        have hz4_nrest : z₄ ∉ X₁ ∪ (Uy ∪ Uxy) := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hz4_nX1 h1
          · rcases Finset.mem_union.mp h2 with h21 | h22
            · exact hz4_nUy h21
            · exact hz4_nUxy h22
        have hd_XO : Disjoint X₁ (Uy ∪ Uxy) := Finset.disjoint_left.mpr fun z h1 h2 => by
          have := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
          have hO3z : z ∈ O₃ := by
            rcases Finset.mem_union.mp h2 with hu | hu
            · exact (Finset.mem_sdiff.mp hu).1
            · exact (Finset.mem_inter.mp hu).1
          have := (Finset.mem_filter.mp hO3z).2.1
          omega
        have hd_Uy_Uxy : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ y)
        rw [Finset.card_insert_of_notMem hz4_nrest, Finset.card_union_of_disjoint hd_XO,
          Finset.card_union_of_disjoint hd_Uy_Uxy] at hc
        have hdy_ge1 : 1 ≤ δ_y := by dsimp only [δ_y, a, py, q] at hc ⊢; omega
        have hq0 : q = 0 := by omega
        have hdx0 : δ_x = 0 := by omega
        have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
        have hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3 := fun v hv => by
          obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
          by_contra hne3
          have hge5 : 5 ≤ G.dist w v := by
            by_contra hlt
            have h4eq : G.dist w v = 4 := by omega
            rw [h4eq] at hodd
            exact hodd ⟨2, rfl⟩
          obtain ⟨hd5, hz4v⟩ := hO3_visit_z4 v (Finset.mem_sdiff.mp hv).1 hge5
          have hdx_v_le : G.dist x v ≤ 4 := by
            have := h.dist_triangle (u := x) (v := z₄) (w := v)
            have h1 := dist_le_one_of_adj_de hz4v
            omega
          have hdx_v_ge : 4 ≤ G.dist x v := by
            have := h.dist_triangle (u := w) (v := x) (w := v)
            have h1 := dist_le_one_of_adj_de hwx
            omega
          have hdx_v4 : G.dist x v = 4 := by omega
          exact (Finset.mem_sdiff.mp hv).2 (mem_posEvenDist.mpr ⟨fun heq => by
            rw [heq, SimpleGraph.dist_self] at hdx_v4; omega, hdx_v4 ▸ ⟨2, rfl⟩⟩)
        exact deg_two_adj_e4_one_dx_zero G h hσ5 hxy.symm (by rw [hnbr, Finset.pair_comm]) Uy Ux
          (by dsimp only [px, b, q, δ_x] at hdx0 ⊢; omega)
          hz4_d4 (fun z hz => by
            rcases Finset.mem_union.mp (hz4_sub_O3 hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hUx | hUxy
              · exact Finset.mem_union_right _ hUx
              · rw [hUxy_empty] at hUxy; exact absurd hUxy (Finset.notMem_empty _)
            · exact Finset.mem_union_left _ h2)
          hUy_d3 hE2_d2_of h4
    -- Both dist(x, z4) = 3 and dist(y, z4) = 3: hence all u in Ux u Uy have dist(w, u) = 3!
    have hUx_d3 : ∀ u ∈ Ux, G.dist w u = 3 := fun u hu => by
      obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
      by_contra hne3
      have hge5 : 5 ≤ G.dist w u := by
        by_contra hlt
        have h4eq : G.dist w u = 4 := by omega
        rw [h4eq] at hodd
        exact hodd ⟨2, rfl⟩
      obtain ⟨hd5, hz4u⟩ := hO3_visit_z4 u (Finset.mem_sdiff.mp hu).1 hge5
      have hdy_u_le : G.dist y u ≤ 4 := by
        have := h.dist_triangle (u := y) (v := z₄) (w := u)
        have h1 := dist_le_one_of_adj_de hz4u
        omega
      have hdy_u_ge : 4 ≤ G.dist y u := by
        have := h.dist_triangle (u := w) (v := y) (w := u)
        have h1 := dist_le_one_of_adj_de hwy
        omega
      have hdy_u4 : G.dist y u = 4 := by omega
      exact (Finset.mem_sdiff.mp hu).2 (mem_posEvenDist.mpr ⟨fun heq => by
        rw [heq, SimpleGraph.dist_self] at hdy_u4; omega, hdy_u4 ▸ ⟨2, rfl⟩⟩)
    have hUy_d3 : ∀ v ∈ Uy, G.dist w v = 3 := fun v hv => by
      obtain ⟨hd3, hodd⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      by_contra hne3
      have hge5 : 5 ≤ G.dist w v := by
        by_contra hlt
        have h4eq : G.dist w v = 4 := by omega
        rw [h4eq] at hodd
        exact hodd ⟨2, rfl⟩
      obtain ⟨hd5, hz4v⟩ := hO3_visit_z4 v (Finset.mem_sdiff.mp hv).1 hge5
      have hdx_v_le : G.dist x v ≤ 4 := by
        have := h.dist_triangle (u := x) (v := z₄) (w := v)
        have h1 := dist_le_one_of_adj_de hz4v
        omega
      have hdx_v_ge : 4 ≤ G.dist x v := by
        have := h.dist_triangle (u := w) (v := x) (w := v)
        have h1 := dist_le_one_of_adj_de hwx
        omega
      have hdx_v4 : G.dist x v = 4 := by omega
      exact (Finset.mem_sdiff.mp hv).2 (mem_posEvenDist.mpr ⟨fun heq => by
        rw [heq, SimpleGraph.dist_self] at hdx_v4; omega, hdx_v4 ▸ ⟨2, rfl⟩⟩)
    have hx1_X1 : x₁ ∈ X₁ := by rw [hX1_eq]; simp
    have hy1_Y1 : y₁ ∈ Y₁ := by rw [hY1_eq]; simp
    have hx1_x : G.Adj x x₁ := (G.mem_neighborFinset x x₁).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1).1
    have hy1_y : G.Adj y y₁ := (G.mem_neighborFinset y y₁).mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1).1
    have hx1_ny : ¬ G.Adj y x₁ := fun hadj' => by
      have hs := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1
      have hw_ne : x₁ ≠ w := fun heq => hs.2 (by simp [heq])
      exact (Finset.mem_sdiff.mp hx1_X1).2
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y x₁).mpr hadj', by simp [hw_ne, hx1_x.ne.symm]⟩)
    have hy1_nx : ¬ G.Adj x y₁ := fun hadj' => by
      have hs := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1
      have hw_ne : y₁ ≠ w := fun heq => hs.2 (by simp [heq])
      exact (Finset.mem_sdiff.mp hy1_Y1).2
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y₁).mpr hadj', by simp [hw_ne, hy1_y.ne.symm]⟩)
    have hx1_L2 : x₁ ∈ L₂ := Finset.mem_union_left _ (Finset.mem_sdiff.mp hx1_X1).1
    have hy1_L2 : y₁ ∈ L₂ := Finset.mem_union_right _ (Finset.mem_sdiff.mp hy1_Y1).1
    have hx1_nw : x₁ ≠ w := fun heq => by have := (hL2_iff x₁).mp hx1_L2; rw [heq, SimpleGraph.dist_self] at this; omega
    have hy1_nw : y₁ ≠ w := fun heq => by have := (hL2_iff y₁).mp hy1_L2; rw [heq, SimpleGraph.dist_self] at this; omega
    have hx1_nC : x₁ ∉ C := fun hm => (Finset.mem_sdiff.mp hx1_X1).2 (Finset.mem_inter.mp hm).2
    have hy1_nC : y₁ ∉ C := fun hm => (Finset.mem_sdiff.mp hy1_Y1).2 (Finset.mem_inter.mp hm).1
    have hx1_ne_y : x₁ ≠ y := fun heq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1_X1).1).2 (by simp [heq])
    have hy1_ne_x : y₁ ≠ x := fun heq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1_Y1).1).2 (by simp [heq])
    have hUx_x1 : ∀ u ∈ Ux, G.Adj u x₁ := fun u hu => by
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w u
      have hp3 : p.length = 3 := by rw [hp, hUx_d3 u hu]
      have h2u_adj : G.Adj (p.getVert 2) u := by
        have := p.adj_getVert_succ (i := 2) (by omega)
        rwa [show p.getVert 3 = u from by rw [← hp3, Walk.getVert_length]] at this
      have h2_in := hUx_sub_all u hu ((G.mem_neighborFinset u _).mpr h2u_adj.symm)
      have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
      have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
      have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
      have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
      have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1; omega
      rcases Finset.mem_union.mp h2_in with h1 | h2
      · rcases Finset.mem_union.mp h1 with hX | hU
        · rw [hX1_eq, Finset.mem_singleton] at hX; exact hX ▸ h2u_adj.symm
        · exact absurd (Finset.mem_of_mem_erase hU) h2_nUx
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · rcases Finset.mem_union.mp h21 with hUxy | hL4
          · exact absurd hUxy h2_nUxy
          · exact absurd hL4 h2_nL4
        · exact absurd h22 h2_nUy
    have hUy_y1 : ∀ v ∈ Uy, G.Adj v y₁ := fun v hv => by
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
      have hp3 : p.length = 3 := by rw [hp, hUy_d3 v hv]
      have h2v_adj : G.Adj (p.getVert 2) v := by
        have := p.adj_getVert_succ (i := 2) (by omega)
        rwa [show p.getVert 3 = v from by rw [← hp3, Walk.getVert_length]] at this
      have h2_in := hUy_sub_all v hv ((G.mem_neighborFinset v _).mpr h2v_adj.symm)
      have h2_d2 : G.dist w (p.getVert 2) = 2 := (dist_getVert_of_shortest_walk_de h p hp (by omega)).1
      have h2_nUx : p.getVert 2 ∉ Ux := fun hm => by have := hUx_d3 _ hm; omega
      have h2_nUy : p.getVert 2 ∉ Uy := fun hm => by have := hUy_d3 _ hm; omega
      have h2_nUxy : p.getVert 2 ∉ Uxy := fun hm => by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.1; omega
      have h2_nL4 : p.getVert 2 ∉ L₄ := fun hm => by
        have := (Finset.mem_filter.mp hm).2.1; omega
      rcases Finset.mem_union.mp h2_in with h1 | h2
      · rcases Finset.mem_union.mp h1 with hY | hU
        · rw [hY1_eq, Finset.mem_singleton] at hY; exact hY ▸ h2v_adj.symm
        · exact absurd (Finset.mem_of_mem_erase hU) h2_nUy
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · rcases Finset.mem_union.mp h21 with hUxy | hL4
          · exact absurd hUxy h2_nUxy
          · exact absurd hL4 h2_nL4
        · exact absurd h22 h2_nUx
    have hdisj_Uxy : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu hv => by
      rcases Finset.mem_union.mp (hO3_sub_E (Finset.mem_sdiff.mp hu).1) with h1 | h2
      · exact (Finset.mem_sdiff.mp hv).2 h1
      · exact (Finset.mem_sdiff.mp hu).2 h2
    have hC_card : C.card = σ - 3 := by dsimp only [C, a, b, e₄, δ_w] at hL2_split_C ⊢; omega
    have hUx_N2z : ∀ z ∈ C, G.Adj z x₁ → ∀ u ∈ Ux, u ∈ secondNeighbors G z := fun z hz hzx1 u hu => by
      have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)
      have hu_d3 := hUx_d3 u hu
      have hnzu : ¬ G.Adj z u := fun hadj' => by
        have hm := hC_sub_Uxy z hz ((G.mem_neighborFinset z u).mpr hadj')
        rcases Finset.mem_union.mp hm with h1 | h2
        · rcases Finset.mem_union.mp h1 with hxy' | hL2'
          · rcases Finset.mem_insert.mp hxy' with hux | hy'
            · rw [hux, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hu_d3; omega
            · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hu_d3; omega
          · have := (hL2_iff u).mp (Finset.mem_of_mem_erase hL2'); omega
        · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      exact mem_secondNeighbors.mpr ⟨fun heq => by rw [heq] at hu_d3; omega, hnzu, x₁, hzx1, (hUx_x1 u hu).symm⟩
    have hUy_N2z : ∀ z ∈ C, G.Adj z y₁ → ∀ v ∈ Uy, v ∈ secondNeighbors G z := fun z hz hzy1 v hv => by
      have hz_d2 := (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)
      have hv_d3 := hUy_d3 v hv
      have hnzv : ¬ G.Adj z v := fun hadj' => by
        have hm := hC_sub_Uxy z hz ((G.mem_neighborFinset z v).mpr hadj')
        rcases Finset.mem_union.mp hm with h1 | h2
        · rcases Finset.mem_union.mp h1 with hxy' | hL2'
          · rcases Finset.mem_insert.mp hxy' with hvx | hy'
            · rw [hvx, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hv_d3; omega
            · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hv_d3; omega
          · have := (hL2_iff v).mp (Finset.mem_of_mem_erase hL2'); omega
        · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
      exact mem_secondNeighbors.mpr ⟨fun heq => by rw [heq] at hv_d3; omega, hnzv, y₁, hzy1, (hUy_y1 v hv).symm⟩
    have hC_no_both : ∀ z ∈ C, ¬ (G.Adj z x₁ ∧ G.Adj z y₁) := fun z hz ⟨hzx1, hzy1⟩ => by
      have hzL2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hz).1
      have hz_d2 := (hL2_iff z).mp hzL2
      have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
      have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1).symm
      have hw_N2 : w ∈ secondNeighbors G z := mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
        have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hz_nx, hwx.symm⟩
      have hsub : insert w (Ux ∪ Uy) ⊆ secondNeighbors G z := fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | haU
        · exact hw_N2
        · rcases Finset.mem_union.mp haU with hu | hv
          · exact hUx_N2z z hz hzx1 a hu
          · exact hUy_N2z z hz hzy1 a hv
      have hw_nU : w ∉ Ux ∪ Uy := fun hm => by
        rcases Finset.mem_union.mp hm with hu | hv
        · have := hUx_d3 w hu; simp at this
        · have := hUy_d3 w hv; simp at this
      have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ z)
      rw [Finset.card_insert_of_notMem hw_nU, Finset.card_union_of_disjoint hdisj_Uxy] at hc
      dsimp only [px, py, q, a, b, δ_x, δ_y] at hc hslack_sum ⊢
      omega
    by_cases hq0 : q = 0
    · have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hq0
      have hC_pos : 0 < C.card := by omega
      obtain ⟨z, hzC⟩ := Finset.card_pos.mp hC_pos
      have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
      have hz_nw : z ≠ w := fun heq => by have := (hL2_iff z).mp hz_L2; rw [heq, SimpleGraph.dist_self] at this; omega
      have hz_deg : σ ≤ G.degree z := hdeg_ge z hz_nw
      have hz_sub : G.neighborFinset z ⊆ {x, y} ∪ L₂.erase z := fun v hvN => by
        rcases Finset.mem_union.mp (hC_sub_Uxy z hzC hvN) with h1 | h2
        · exact h1
        · rw [hUxy_empty] at h2; exact absurd h2 (Finset.notMem_empty _)
      have hx1_ne_z : x₁ ≠ z := fun heq => hx1_nC (heq ▸ hzC)
      have hy1_ne_z : y₁ ≠ z := fun heq => hy1_nC (heq ▸ hzC)
      have hex_miss : ∃ m ∈ ({x₁, y₁} : Finset α), m ∉ G.neighborFinset z := by
        by_contra hnone; push Not at hnone
        exact hC_no_both z hzC ⟨(G.mem_neighborFinset z x₁).mp (hnone x₁ (by simp)),
          (G.mem_neighborFinset z y₁).mp (hnone y₁ (by simp))⟩
      obtain ⟨m, hm_pair, hm_nN⟩ := hex_miss
      have hm_in_er : m ∈ L₂.erase z := Finset.mem_erase.mpr (by
        rcases Finset.mem_insert.mp hm_pair with rfl | hm'
        · exact ⟨hx1_ne_z, hx1_L2⟩
        · rw [Finset.mem_singleton.mp hm']; exact ⟨hy1_ne_z, hy1_L2⟩)
      have hz_sub2 : G.neighborFinset z ⊆ {x, y} ∪ (L₂.erase z).erase m := fun v hvN => by
        rcases Finset.mem_union.mp (hz_sub hvN) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, h2⟩)
          intro heq; rw [heq] at hvN; exact hm_nN hvN
      have hc := (Finset.card_le_card hz_sub2).trans (Finset.card_union_le ({x, y} : Finset α) ((L₂.erase z).erase m))
      have h2_card := Finset.card_le_two (a := x) (b := y)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hm_in_er,
        Finset.card_erase_of_mem hz_L2] at hc
      dsimp only [e₄, δ_w] at hdw0 hc
      omega
    · -- q = 1, e4 = 1, a = 1, b = 1 => delta_w = delta_x = delta_y = 0
      have hq1 : q = 1 := by omega
      have hdx0 : δ_x = 0 := by omega
      have hdy0 : δ_y = 0 := by omega
      obtain ⟨u₀, hUxy_eq⟩ := Finset.card_eq_one.mp hq1
      have hpx_eq : px = σ - 2 := by dsimp only [px, q, b, δ_x] at hdx0 ⊢; omega
      have hpy_eq : py = σ - 2 := by dsimp only [py, q, a, δ_y] at hdy0 ⊢; omega
      have hu0_Uxy : u₀ ∈ Uxy := by rw [hUxy_eq]; simp
      have hu0_O3 : u₀ ∈ O₃ := (Finset.mem_inter.mp hu0_Uxy).1
      have hu0_d3 : 3 ≤ G.dist w u₀ := (Finset.mem_filter.mp hu0_O3).2.1
      have hC_miss1_and_u0 : ∀ z ∈ C,
          ((¬ G.Adj z x₁ ∧ G.Adj z y₁) ∨ (G.Adj z x₁ ∧ ¬ G.Adj z y₁)) ∧ G.Adj z u₀ := by
        intro z hzC
        have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
        have hz_nw : z ≠ w := fun heq => by have := (hL2_iff z).mp hz_L2; rw [heq, SimpleGraph.dist_self] at this; omega
        have hz_deg : σ ≤ G.degree z := hdeg_ge z hz_nw
        have hx1_ne_z : x₁ ≠ z := fun heq => hx1_nC (heq ▸ hzC)
        have hy1_ne_z : y₁ ≠ z := fun heq => hy1_nC (heq ▸ hzC)
        have hu0_ne_z : u₀ ≠ z := fun heq => by rw [← heq] at hz_L2; have := (hL2_iff u₀).mp hz_L2; omega
        have hx1_ne_y1 : x₁ ≠ y₁ := fun heq => by rw [heq] at hx1_x; exact hy1_nx hx1_x
        have hx1_ne_u0 : x₁ ≠ u₀ := fun heq => by have := (hL2_iff x₁).mp hx1_L2; rw [heq] at this; omega
        have hy1_ne_u0 : y₁ ≠ u₀ := fun heq => by have := (hL2_iff y₁).mp hy1_L2; rw [heq] at this; omega
        have hz_sub : G.neighborFinset z ⊆ {x, y} ∪ (L₂.erase z ∪ {u₀}) := fun v hvN => by
          rcases Finset.mem_union.mp (hC_sub_Uxy z hzC hvN) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hxy' | hL2'
            · exact Finset.mem_union_left _ hxy'
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hL2')
          · rw [hUxy_eq] at h2
            exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
        -- Misses at most 1 of {x1, y1, u0} (all 3 are in (L2.erase z) u {u0}, size (sigma-2)+1 = sigma-1, plus {x,y} <= 2 gives sigma+1)
        have hmiss_le1 : (({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m).card ≤ 1 := by
          have hdisj_m : Disjoint (({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m) (G.neighborFinset z) :=
            Finset.disjoint_left.mpr fun m hm1 hm2 => (Finset.mem_filter.mp hm1).2 ((G.mem_neighborFinset z m).mp hm2)
          have hun_sub : (({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m) ∪ G.neighborFinset z ⊆
              {x, y} ∪ (L₂.erase z ∪ {u₀}) := fun m hm => by
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · refine Finset.mem_union_right _ ?_
              rcases Finset.mem_insert.mp (Finset.mem_filter.mp hm1).1 with rfl | hm'
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx1_ne_z, hx1_L2⟩)
              · rcases Finset.mem_insert.mp hm' with rfl | hm''
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy1_ne_z, hy1_L2⟩)
                · rw [Finset.mem_singleton.mp hm'']; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact hz_sub hm2
          have hc := Finset.card_le_card hun_sub
          have hc_rhs : ({x, y} ∪ (L₂.erase z ∪ {u₀}) : Finset α).card ≤ σ + 1 := by
            have h1 := Finset.card_union_le ({x, y} : Finset α) (L₂.erase z ∪ {u₀})
            have h2 := Finset.card_union_le (L₂.erase z) ({u₀} : Finset α)
            have h2_c := Finset.card_le_two (a := x) (b := y)
            rw [Finset.card_erase_of_mem hz_L2, Finset.card_singleton] at h2
            dsimp only [e₄, δ_w] at hdw0 h2
            omega
          rw [Finset.card_union_of_disjoint hdisj_m, G.card_neighborFinset_eq_degree] at hc
          omega
        by_cases h1 : G.Adj z x₁
        · have hny1 : ¬ G.Adj z y₁ := fun h2 => hC_no_both z hzC ⟨h1, h2⟩
          have hu0_adj : G.Adj z u₀ := by
            by_contra hnu0
            have h2 : ({y₁, u₀} : Finset α) ⊆ ({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m := fun m hm => by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact Finset.mem_filter.mpr ⟨by simp, hny1⟩
              · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_filter.mpr ⟨by simp, hnu0⟩
            have hc := Finset.card_le_card h2
            rw [Finset.card_pair hy1_ne_u0] at hc; omega
          exact ⟨Or.inr ⟨h1, hny1⟩, hu0_adj⟩
        · have hy1_adj : G.Adj z y₁ := by
            by_contra hny1
            have h2 : ({x₁, y₁} : Finset α) ⊆ ({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m := fun m hm => by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact Finset.mem_filter.mpr ⟨by simp, h1⟩
              · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_filter.mpr ⟨by simp, hny1⟩
            have hc := Finset.card_le_card h2
            rw [Finset.card_pair hx1_ne_y1] at hc; omega
          have hu0_adj : G.Adj z u₀ := by
            by_contra hnu0
            have h2 : ({x₁, u₀} : Finset α) ⊆ ({x₁, y₁, u₀} : Finset α).filter fun m => ¬ G.Adj z m := fun m hm => by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact Finset.mem_filter.mpr ⟨by simp, h1⟩
              · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_filter.mpr ⟨by simp, hnu0⟩
            have hc := Finset.card_le_card h2
            rw [Finset.card_pair hx1_ne_u0] at hc; omega
          exact ⟨Or.inl ⟨h1, hy1_adj⟩, hu0_adj⟩
      have hno_u0_Ux : ∀ z ∈ C, ¬ G.Adj z x₁ → ¬ G.Adj u₀ z₄ ∧ (∀ u ∈ Ux, ¬ G.Adj u u₀) := by
        intro z hzC hnzx1
        obtain ⟨hsplit, hzu0⟩ := hC_miss1_and_u0 z hzC
        have hzy1 : G.Adj z y₁ := by rcases hsplit with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; exact absurd h1 hnzx1
        have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
        have hz_d2 := (hL2_iff z).mp hz_L2
        have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
        have hz_nx : G.Adj z x := ((G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).1).1).symm
        have hsub : ({w, x₁} : Finset α) ∪ Uy ⊆ secondNeighbors G z := fun v hv => by
          rcases Finset.mem_union.mp hv with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
                have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, x, hz_nx, hwx.symm⟩
            · rw [Finset.mem_singleton.mp h1']
              exact mem_secondNeighbors.mpr ⟨fun heq => hx1_nC (heq ▸ hzC), hnzx1, x, hz_nx, hx1_x⟩
          · exact hUy_N2z z hzC hzy1 v h2
        have hdisj : Disjoint ({w, x₁} : Finset α) Uy := Finset.disjoint_left.mpr fun v hv1 hv2 => by
          have := hUy_d3 v hv2
          rcases Finset.mem_insert.mp hv1 with rfl | hv1'
          · simp at this
          · rw [Finset.mem_singleton.mp hv1'] at this
            have := (hL2_iff x₁).mp hx1_L2; omega
        have hcard_eq : ({w, x₁} ∪ Uy).card = σ := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hx1_nw.symm]
          dsimp only [py] at hpy_eq; omega
        have hN2_eq : secondNeighbors G z = {w, x₁} ∪ Uy := (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard_eq]; exact card_secondNeighbors_le_sigma G h hσ z)).symm
        constructor
        · intro hu0z4
          have hz4_N2 : z₄ ∈ secondNeighbors G z := mem_secondNeighbors.mpr
            ⟨fun heq => by rw [heq] at hz4_d4; omega, fun hadj' => by
              have := h.dist_triangle (u := w) (v := z) (w := z₄)
              have h1 := dist_le_one_of_adj_de hadj'
              omega, u₀, hzu0, hu0z4⟩
          rw [hN2_eq] at hz4_N2
          rcases Finset.mem_union.mp hz4_N2 with h1 | h2
          · rcases Finset.mem_insert.mp h1 with h1' | h2'
            · exact hz4_nw h1'
            · rw [Finset.mem_singleton.mp h2'] at hz4_d4; have := (hL2_iff x₁).mp hx1_L2; omega
          · have := hUy_d3 z₄ h2; omega
        · intro u hu huu0
          have hu_d3 := hUx_d3 u hu
          have hnzu : ¬ G.Adj z u := fun hadj' => by
            have hm := hC_sub_Uxy z hzC ((G.mem_neighborFinset z u).mpr hadj')
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hxy' | hL2'
              · rcases Finset.mem_insert.mp hxy' with rfl | hy'
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hu_d3; omega
                · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hu_d3; omega
              · have := (hL2_iff u).mp (Finset.mem_of_mem_erase hL2'); omega
            · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          have hu_N2 : u ∈ secondNeighbors G z := mem_secondNeighbors.mpr
            ⟨fun heq => by rw [heq] at hu_d3; omega, hnzu, u₀, hzu0, huu0.symm⟩
          rw [hN2_eq] at hu_N2
          rcases Finset.mem_union.mp hu_N2 with h1 | h2
          · rcases Finset.mem_insert.mp h1 with h1' | h2'
            · rw [h1', SimpleGraph.dist_self] at hu_d3; omega
            · rw [Finset.mem_singleton.mp h2'] at hu_d3; have := (hL2_iff x₁).mp hx1_L2; omega
          · exact Finset.disjoint_left.mp hdisj_Uxy hu h2
      have hno_u0_Uy : ∀ z ∈ C, ¬ G.Adj z y₁ → ¬ G.Adj u₀ z₄ ∧ (∀ v ∈ Uy, ¬ G.Adj v u₀) := by
        intro z hzC hnzy1
        obtain ⟨hsplit, hzu0⟩ := hC_miss1_and_u0 z hzC
        have hzx1 : G.Adj z x₁ := by rcases hsplit with ⟨_, h2⟩ | ⟨h1, _⟩; exact absurd h2 hnzy1; exact h1
        have hz_L2 : z ∈ L₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hzC).1
        have hz_d2 := (hL2_iff z).mp hz_L2
        have hz_nw : z ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hz_d2; omega
        have hz_ny : G.Adj z y := ((G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzC).2).1).symm
        have hsub : ({w, y₁} : Finset α) ∪ Ux ⊆ secondNeighbors G z := fun v hv => by
          rcases Finset.mem_union.mp hv with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact mem_secondNeighbors.mpr ⟨hz_nw.symm, fun hadj' => by
                have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'.symm; omega, y, hz_ny, hwy.symm⟩
            · rw [Finset.mem_singleton.mp h1']
              exact mem_secondNeighbors.mpr ⟨fun heq => hy1_nC (heq ▸ hzC), hnzy1, y, hz_ny, hy1_y⟩
          · exact hUx_N2z z hzC hzx1 v h2
        have hdisj : Disjoint ({w, y₁} : Finset α) Ux := Finset.disjoint_left.mpr fun v hv1 hv2 => by
          have := hUx_d3 v hv2
          rcases Finset.mem_insert.mp hv1 with rfl | hv1'
          · simp at this
          · rw [Finset.mem_singleton.mp hv1'] at this
            have := (hL2_iff y₁).mp hy1_L2; omega
        have hcard_eq : ({w, y₁} ∪ Ux).card = σ := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hy1_nw.symm]
          dsimp only [px] at hpx_eq; omega
        have hN2_eq : secondNeighbors G z = {w, y₁} ∪ Ux := (Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard_eq]; exact card_secondNeighbors_le_sigma G h hσ z)).symm
        constructor
        · intro hu0z4
          have hz4_N2 : z₄ ∈ secondNeighbors G z := mem_secondNeighbors.mpr
            ⟨fun heq => by rw [heq] at hz4_d4; omega, fun hadj' => by
              have := h.dist_triangle (u := w) (v := z) (w := z₄)
              have h1 := dist_le_one_of_adj_de hadj'
              omega, u₀, hzu0, hu0z4⟩
          rw [hN2_eq] at hz4_N2
          rcases Finset.mem_union.mp hz4_N2 with h1 | h2
          · rcases Finset.mem_insert.mp h1 with h1' | h2'
            · exact hz4_nw h1'
            · rw [Finset.mem_singleton.mp h2'] at hz4_d4; have := (hL2_iff y₁).mp hy1_L2; omega
          · have := hUx_d3 z₄ h2; omega
        · intro v hv hvu0
          have hv_d3 := hUy_d3 v hv
          have hnzv : ¬ G.Adj z v := fun hadj' => by
            have hm := hC_sub_Uxy z hzC ((G.mem_neighborFinset z v).mpr hadj')
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hxy' | hL2'
              · rcases Finset.mem_insert.mp hxy' with rfl | hy'
                · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hv_d3; omega
                · rw [Finset.mem_singleton.mp hy', SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hv_d3; omega
              · have := (hL2_iff v).mp (Finset.mem_of_mem_erase hL2'); omega
            · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
          have hv_N2 : v ∈ secondNeighbors G z := mem_secondNeighbors.mpr
            ⟨fun heq => by rw [heq] at hv_d3; omega, hnzv, u₀, hzu0, hvu0.symm⟩
          rw [hN2_eq] at hv_N2
          rcases Finset.mem_union.mp hv_N2 with h1 | h2
          · rcases Finset.mem_insert.mp h1 with h1' | h2'
            · rw [h1', SimpleGraph.dist_self] at hv_d3; omega
            · rw [Finset.mem_singleton.mp h2'] at hv_d3; have := (hL2_iff y₁).mp hy1_L2; omega
          · exact Finset.disjoint_left.mp hdisj_Uxy h2 hv
      have hu0_nw : u₀ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hu0_d3; omega
      have hdeg_u0 : σ ≤ G.degree u₀ := hdeg_ge u₀ hu0_nw
      have hu0_sub : G.neighborFinset u₀ ⊆ L₂ ∪ L₄ ∪ (Ux ∪ Uy) := fun v hvN => by
        have huv : G.Adj u₀ v := (G.mem_neighborFinset u₀ v).mp hvN
        have hvw : v ≠ w := fun heq => by
          have h1 := dist_le_one_of_adj_de huv.symm
          rw [heq] at h1
          omega
        have hvx : v ≠ x := fun heq => by
          have := h.dist_triangle (u := w) (v := x) (w := u₀)
          have h1 := dist_le_one_of_adj_de hwx
          have h2 := dist_le_one_of_adj_de huv.symm
          rw [heq] at h2
          omega
        have hvy : v ≠ y := fun heq => by
          have := h.dist_triangle (u := w) (v := y) (w := u₀)
          have h1 := dist_le_one_of_adj_de hwy
          have h2 := dist_le_one_of_adj_de huv.symm
          rw [heq] at h2
          omega
        by_cases hvL2 : v ∈ L₂
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvL2)
        · have hd1 : G.dist w v ≠ 1 := fun h1 => by
            have hm : v ∈ ({x, y} : Finset α) := by
              rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1)
            rcases Finset.mem_insert.mp hm with rfl | hvy'
            · exact hvx rfl
            · exact hvy (Finset.mem_singleton.mp hvy')
          have hpos : 0 < G.dist w v := h.pos_dist_of_ne (Ne.symm hvw)
          have hd2 : G.dist w v ≠ 2 := fun h2 => hvL2 ((hL2_iff v).mpr h2)
          by_cases hev : Even (G.dist w v)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by obtain ⟨k, hk⟩ := hev; omega, hev⟩))
          · have hvO3 : v ∈ O₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hev⟩
            have hv_ne_u0 : v ≠ u₀ := huv.ne.symm
            rcases Finset.mem_union.mp (hO3_sub_E hvO3) with h1 | h2
            · by_cases h2' : v ∈ E₂
              · exfalso
                have hvUxy : v ∈ Uxy := Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨h1, h2'⟩⟩
                rw [hUxy_eq, Finset.mem_singleton] at hvUxy
                exact hv_ne_u0 hvUxy
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvO3, h2'⟩))
            · by_cases h1' : v ∈ E₁
              · exfalso
                have hvUxy : v ∈ Uxy := Finset.mem_inter.mpr ⟨hvO3, Finset.mem_inter.mpr ⟨h1', h2⟩⟩
                rw [hUxy_eq, Finset.mem_singleton] at hvUxy
                exact hv_ne_u0 hvUxy
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvO3, h1'⟩))
      have hC_pos : 0 < C.card := by omega
      obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp hC_pos
      have hnot_both_miss : ¬ ((∃ z ∈ C, ¬ G.Adj z x₁) ∧ (∃ z' ∈ C, ¬ G.Adj z' y₁)) := by
        rintro ⟨⟨z, hzC, hnzx1⟩, ⟨z', hz'C, hnzy1⟩⟩
        obtain ⟨hn_z4, hno_Ux⟩ := hno_u0_Ux z hzC hnzx1
        obtain ⟨_, hno_Uy⟩ := hno_u0_Uy z' hz'C hnzy1
        have hsub_L2 : G.neighborFinset u₀ ⊆ L₂ := fun v hvN => by
          rcases Finset.mem_union.mp (hu0_sub hvN) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hL2' | hL4'
            · exact hL2'
            · rw [hL4_eq, Finset.mem_singleton] at hL4'
              exact absurd (hL4' ▸ (G.mem_neighborFinset u₀ v).mp hvN) hn_z4
          · rcases Finset.mem_union.mp h2 with hu | hv
            · exact absurd ((G.mem_neighborFinset u₀ v).mp hvN).symm (hno_Ux v hu)
            · exact absurd ((G.mem_neighborFinset u₀ v).mp hvN).symm (hno_Uy v hv)
        have hc := Finset.card_le_card hsub_L2
        rw [G.card_neighborFinset_eq_degree] at hc
        dsimp only [e₄, δ_w] at hdw0 hc
        omega
      rcases (hC_miss1_and_u0 z₀ hz0).1 with ⟨hnx1, _⟩ | ⟨_, hny1⟩
      · obtain ⟨hn_z4, hno_Ux⟩ := hno_u0_Ux z₀ hz0 hnx1
        have hC_all_nx1 : ∀ z ∈ C, ¬ G.Adj z x₁ := fun z hz => by
          by_contra hadj1
          have hny1' : ¬ G.Adj z y₁ := fun h2 => hC_no_both z hz ⟨hadj1, h2⟩
          exact hnot_both_miss ⟨⟨z₀, hz0, hnx1⟩, ⟨z, hz, hny1'⟩⟩
        exact deg_two_adj_e4_one_q1_half G h hσ hσ5 hxy hnbr hadj C Ux Uy
          hC_card (by dsimp only [px] at hpx_eq; exact hpx_eq) (by dsimp only [py] at hpy_eq; exact hpy_eq)
          hx1_nC hx1_nw hx1_ne_y hx1_ny hx1_x hz4_d4 hu0_d3
          (fun z hz => (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1))
          hC_all_nx1 (fun z hz => (G.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1)
          hUy_d3 (fun v hv => (Finset.mem_sdiff.mp hv).2) hUx_d3 hUx_x1
          (fun z hz => by
            rcases Finset.mem_union.mp (hz4_sub_O3 hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hUx' | hUxy'
              · exact Finset.mem_union_left _ hUx'
              · rw [hUxy_eq, Finset.mem_singleton] at hUxy'
                exact Finset.mem_union_right _ (by simp [hUxy'])
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
          (fun u hu z hz => by
            rcases Finset.mem_union.mp (hUx_sub_all u hu hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hX | hU
              · rw [hX1_eq, Finset.mem_singleton] at hX
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hX]))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hU)
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · rcases Finset.mem_union.mp h21 with hUxy' | hL4'
                · rw [hUxy_eq, Finset.mem_singleton] at hUxy'
                  exact Finset.mem_union_right _ (by simp [hUxy'])
                · rw [hL4_eq, Finset.mem_singleton] at hL4'
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hL4']))
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h22))
          hno_Ux
      · obtain ⟨hn_z4, hno_Uy⟩ := hno_u0_Uy z₀ hz0 hny1
        have hC_all_ny1 : ∀ z ∈ C, ¬ G.Adj z y₁ := fun z hz => by
          by_contra hadj1
          have hnx1' : ¬ G.Adj z x₁ := fun h2 => hC_no_both z hz ⟨h2, hadj1⟩
          exact hnot_both_miss ⟨⟨z, hz, hnx1'⟩, ⟨z₀, hz0, hny1⟩⟩
        exact deg_two_adj_e4_one_q1_half G h hσ hσ5 hxy.symm (by rw [hnbr, Finset.pair_comm]) hadj.symm
          C Uy Ux hC_card (by dsimp only [py] at hpy_eq; exact hpy_eq) (by dsimp only [px] at hpx_eq; exact hpx_eq)
          hy1_nC hy1_nw hy1_ne_x hy1_nx hy1_y hz4_d4 hu0_d3
          (fun z hz => (hL2_iff z).mp (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1))
          hC_all_ny1 (fun z hz => (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1)
          hUx_d3 (fun u hu => (Finset.mem_sdiff.mp hu).2) hUy_d3 hUy_y1
          (fun z hz => by
            rcases Finset.mem_union.mp (hz4_sub_O3 hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hUx' | hUxy'
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hUx')
              · rw [hUxy_eq, Finset.mem_singleton] at hUxy'
                exact Finset.mem_union_right _ (by simp [hUxy'])
            · exact Finset.mem_union_left _ h2)
          (fun v hv z hz => by
            rcases Finset.mem_union.mp (hUy_sub_all v hv hz) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hY | hU
              · rw [hY1_eq, Finset.mem_singleton] at hY
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hY]))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hU)
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · rcases Finset.mem_union.mp h21 with hUxy' | hL4'
                · rw [hUxy_eq, Finset.mem_singleton] at hUxy'
                  exact Finset.mem_union_right _ (by simp [hUxy'])
                · rw [hL4_eq, Finset.mem_singleton] at hL4'
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hL4']))
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h22))
          hno_Uy

/-! ## Section 2: Sharpened Cyclic Gap Bound (`A_u \ A_v ≠ ∅ ∧ A_v \ A_u ≠ ∅`) -/

private lemma cyclic_gap_sum_bound_of_not_subset_aux (N : ℕ) (hN : 3 ≤ N)
    (A_u A_v : Finset (Fin N)) (m : ℕ) (hm_eq : (A_u ∪ A_v).card = m) (hm2 : 2 ≤ m)
    (huv_ne : (A_u \ A_v).Nonempty) (hvu_ne : (A_v \ A_u).Nonempty) (ℓ : ℕ)
    (hgap2 : ∀ i j : Fin N, i ∈ A_u ∪ A_v → j ∈ A_u ∪ A_v → i ≠ j →
      2 ≤ (j.val + N - i.val) % N)
    (hgap_cross : ∀ i j : Fin N, ((i ∈ A_u ∧ j ∈ A_v) ∨ (i ∈ A_v ∧ j ∈ A_u)) → i ≠ j →
      ℓ + 2 ≤ (j.val + N - i.val) % N) :
    2 * m + ((A_u ∩ A_v).card + 2) * ℓ ≤ N := by
  classical
  let A := A_u ∪ A_v
  have hA_card : A.card = m := hm_eq
  let f : Fin m ↪o Fin N := A.orderEmbOfFin hA_card
  let next : Fin m → Fin m := fun t => ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let step : Fin m → ℕ := fun t => ((f (next t)).val + N - (f t).val) % N
  have hf_mem : ∀ t : Fin m, f t ∈ A := fun t => Finset.orderEmbOfFin_mem A hA_card t
  have hmem_ex : ∀ x ∈ A, ∃ t : Fin m, f t = x := by
    intro x hx
    have himg : (Finset.univ.image f) = A := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz; exact hf_mem t) ?_
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin, hA_card]
    have hx' : x ∈ Finset.univ.image f := himg ▸ hx
    obtain ⟨t, _, ht_eq⟩ := Finset.mem_image.mp hx'
    exact ⟨t, ht_eq⟩
  have hnext_ne : ∀ t : Fin m, t ≠ next t := fun t heq => by
    have hval := congrArg Fin.val heq
    dsimp only [next] at hval
    exact mod_add_ne_mod_of_pos_lt_dn t.val 1 m (by omega) (by omega)
      ((Nat.mod_eq_of_lt t.isLt).trans hval)
  have hstep_val_lt : ∀ (t : Fin m) (ht : t.val + 1 < m),
      step t = (f ⟨t.val + 1, ht⟩).val - (f t).val := by
    intro t ht
    have hnext_eq : next t = ⟨t.val + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
    have hlt_f : (f t).val < (f ⟨t.val + 1, ht⟩).val := f.strictMono (by simp [Fin.lt_def])
    have hlt_N : (f ⟨t.val + 1, ht⟩).val < N := (f ⟨t.val + 1, ht⟩).isLt
    dsimp only [step]
    rw [hnext_eq, show (f ⟨t.val + 1, ht⟩).val + N - (f t).val =
      N * 1 + ((f ⟨t.val + 1, ht⟩).val - (f t).val) by omega, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep_last : ∀ (hm_pos : 0 < m),
      step ⟨m - 1, by omega⟩ = (f ⟨0, hm_pos⟩).val + N - (f ⟨m - 1, by omega⟩).val := by
    intro hm_pos
    let t_last : Fin m := ⟨m - 1, by omega⟩
    have hnext_eq : next t_last = ⟨0, hm_pos⟩ := Fin.ext (by
      dsimp only [next, t_last]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
    have hle_f : (f ⟨0, hm_pos⟩).val < (f t_last).val :=
      f.strictMono (by simp [Fin.lt_def, t_last]; omega)
    have hlast_lt : (f t_last).val < N := (f t_last).isLt
    dsimp only [t_last] at hle_f hlast_lt
    dsimp only [step]
    rw [hnext_eq]
    exact Nat.mod_eq_of_lt (by have := (f ⟨0, hm_pos⟩).isLt; omega)
  have hsum_step : ∑ t : Fin m, step t = N := by
    have hm_pos : 0 < m := by omega
    have hpref : ∀ (k : ℕ) (hk : k ≤ m - 1),
        ∑ t ∈ (Finset.univ.filter fun t : Fin m => t.val < k), step t =
          (f ⟨k, by omega⟩).val - (f ⟨0, hm_pos⟩).val := by
      intro k hk
      induction k with
      | zero =>
          have hmt : (Finset.univ.filter fun t : Fin m => t.val < 0) = ∅ := by ext t; simp
          rw [hmt, Finset.sum_empty, Nat.sub_self]
      | succ k ih =>
          have hk' : k ≤ m - 1 := by omega
          have hsplit : (Finset.univ.filter fun t : Fin m => t.val < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter fun t : Fin m => t.val < k) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter fun t : Fin m => t.val < k := by
            simp
          rw [hsplit, Finset.sum_insert hnot, ih hk', hstep_val_lt ⟨k, by omega⟩ (by dsimp; omega)]
          dsimp only
          have hmono : (f ⟨0, hm_pos⟩).val ≤ (f ⟨k, by omega⟩).val :=
            f.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
          have hmono2 : (f ⟨k, by omega⟩).val ≤ (f ⟨k + 1, by omega⟩).val :=
            f.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
          omega
    have hsplit_all : (Finset.univ : Finset (Fin m)) =
        insert ⟨m - 1, by omega⟩ (Finset.univ.filter fun t : Fin m => t.val < m - 1) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      have := t.isLt; omega
    have hnot_last : (⟨m - 1, by omega⟩ : Fin m) ∉ Finset.univ.filter fun t : Fin m => t.val < m - 1 := by
      simp
    rw [hsplit_all, Finset.sum_insert hnot_last, hpref (m - 1) le_rfl, hstep_last hm_pos]
    have hmono : (f ⟨0, hm_pos⟩).val ≤ (f ⟨m - 1, by omega⟩).val :=
      f.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hlt_N : (f ⟨m - 1, by omega⟩).val < N := (f ⟨m - 1, by omega⟩).isLt
    omega
  have hstep_ge2 : ∀ t : Fin m, 2 ≤ step t := fun t =>
    hgap2 (f t) (f (next t)) (hf_mem t) (hf_mem (next t)) (fun heq => hnext_ne t (f.injective heq))
  have hstep_cross : ∀ t : Fin m,
      ((f t ∈ A_u ∧ f (next t) ∈ A_v) ∨ (f t ∈ A_v ∧ f (next t) ∈ A_u)) → ℓ + 2 ≤ step t :=
    fun t hcr => hgap_cross (f t) (f (next t)) hcr (fun heq => hnext_ne t (f.injective heq))
  have hsum_of_crossSet : ∀ S : Finset (Fin m),
      (∀ t ∈ S, ℓ + 2 ≤ step t) → S.card * ℓ + 2 * m ≤ N := by
    intro S hS
    have h1 : ∑ t ∈ S, (ℓ + 2) ≤ ∑ t ∈ S, step t := Finset.sum_le_sum hS
    have h2 : ∑ t ∈ (Finset.univ \ S), 2 ≤ ∑ t ∈ (Finset.univ \ S), step t :=
      Finset.sum_le_sum fun t _ => hstep_ge2 t
    have hunion := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset (Fin m)))
      (f := step) (Finset.subset_univ S)
    rw [hsum_step] at hunion
    have hc_sdiff : (Finset.univ \ S).card + S.card = m := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) S
      rw [Finset.univ_inter, Finset.card_fin] at this
      exact this
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    rw [Nat.mul_add] at h1
    omega
  have hex_step : ∀ (P : Fin m → Prop) [DecidablePred P],
      ∀ s₀ s₁ : Fin m, P s₀ → ¬ P s₁ → ∃ t : Fin m, P t ∧ ¬ P (next t) := by
    intro P _ s₀ s₁ hs₀ hns₁
    have hstep_walk : ∀ k : ℕ, ∀ u : Fin m, P u →
        ¬ P ⟨(u.val + k) % m, Nat.mod_lt _ (by omega)⟩ →
        ∃ t : Fin m, P t ∧ ¬ P (next t) := by
      intro k
      induction k with
      | zero =>
          intro u hu hnu
          have heq : (⟨(u.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = u :=
            Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
          rw [heq] at hnu
          exact absurd hu hnu
      | succ k ih =>
          intro u hu hnu
          let u₁ : Fin m := next u
          by_cases hu₁ : P u₁
          · apply ih u₁ hu₁
            have hmod : ((u₁.val + k) % m) = (u.val + (k + 1)) % m := by
              dsimp only [u₁, next]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            simpa [Fin.ext_iff, hmod] using hnu
          · exact ⟨u, hu, hu₁⟩
    apply hstep_walk ((s₁.val + m - s₀.val) % m) s₀ hs₀
    have hs₀_lt := s₀.isLt; have hs₁_lt := s₁.isLt
    have hmod : (s₀.val + (s₁.val + m - s₀.val) % m) % m = s₁.val := by
      by_cases hlt : s₀.val ≤ s₁.val
      · have hlt_sub : s₁.val - s₀.val < m := by omega
        rw [show s₁.val + m - s₀.val = m * 1 + (s₁.val - s₀.val) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hlt_sub, show s₀.val + (s₁.val - s₀.val) = s₁.val by omega,
          Nat.mod_eq_of_lt hs₁_lt]
      · rw [Nat.mod_eq_of_lt (by omega : s₁.val + m - s₀.val < m),
          show s₀.val + (s₁.val + m - s₀.val) = m * 1 + s₁.val by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hs₁_lt]
    simpa [Fin.ext_iff, hmod] using hns₁
  obtain ⟨xu, hxu⟩ := huv_ne
  obtain ⟨xv, hxv⟩ := hvu_ne
  obtain ⟨tu, htu⟩ := hmem_ex xu (Finset.mem_union_left _ (Finset.mem_sdiff.mp hxu).1)
  obtain ⟨tv, htv⟩ := hmem_ex xv (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxv).1)
  obtain ⟨t₁, ht1_nv, ht1_next⟩ := hex_step (fun t => f t ∉ A_v) tu tv
    (by rw [htu]; exact (Finset.mem_sdiff.mp hxu).2)
    (by rw [htv]; push Not; exact (Finset.mem_sdiff.mp hxv).1)
  have ht1_u : f t₁ ∈ A_u := by
    rcases Finset.mem_union.mp (hf_mem t₁) with h | h
    · exact h
    · exact absurd h ht1_nv
  have ht1_next_v : f (next t₁) ∈ A_v := by by_contra h; exact ht1_next h
  obtain ⟨t₂, ht2_nu, ht2_next⟩ := hex_step (fun t => f t ∉ A_u) tv tu
    (by rw [htv]; exact (Finset.mem_sdiff.mp hxv).2)
    (by rw [htu]; push Not; exact (Finset.mem_sdiff.mp hxu).1)
  have ht2_v : f t₂ ∈ A_v := by
    rcases Finset.mem_union.mp (hf_mem t₂) with h | h
    · exact absurd h ht2_nu
    · exact h
  have ht2_next_u : f (next t₂) ∈ A_u := by by_contra h; exact ht2_next h
  let S₀ : Finset (Fin m) := Finset.univ.filter fun t : Fin m => f t ∈ A_u ∩ A_v
  have hS₀_card : S₀.card = (A_u ∩ A_v).card := by
    refine Finset.card_bij (fun t _ => f t) ?_ ?_ ?_
    · intro t ht; exact (Finset.mem_filter.mp ht).2
    · intro t₁' _ t₂' _ heq; exact f.injective heq
    · intro x hx
      obtain ⟨t, rfl⟩ := hmem_ex x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have ht1_nS0 : t₁ ∉ S₀ := fun hm => ht1_nv (Finset.mem_inter.mp (Finset.mem_filter.mp hm).2).2
  have ht2_nS0 : t₂ ∉ S₀ := fun hm => ht2_nu (Finset.mem_inter.mp (Finset.mem_filter.mp hm).2).1
  have ht12 : t₁ ≠ t₂ := fun heq => ht2_nu (heq ▸ ht1_u)
  have hbound := hsum_of_crossSet (insert t₁ (insert t₂ S₀)) fun t ht => by
    rcases Finset.mem_insert.mp ht with ht1_eq | ht'
    · rw [ht1_eq]
      exact hstep_cross t₁ (Or.inl ⟨ht1_u, ht1_next_v⟩)
    · rcases Finset.mem_insert.mp ht' with ht2_eq | htS
      · rw [ht2_eq]
        exact hstep_cross t₂ (Or.inr ⟨ht2_v, ht2_next_u⟩)
      · have h_inter := (Finset.mem_filter.mp htS).2
        obtain ⟨htu', htv'⟩ := Finset.mem_inter.mp h_inter
        rcases Finset.mem_union.mp (hf_mem (next t)) with hnu | hnv
        · exact hstep_cross t (Or.inr ⟨htv', hnu⟩)
        · exact hstep_cross t (Or.inl ⟨htu', hnv⟩)
  rw [Finset.card_insert_of_notMem (by simp [ht12, ht1_nS0]),
    Finset.card_insert_of_notMem ht2_nS0, hS₀_card] at hbound
  linarith

theorem cyclic_gap_sum_bound_of_not_subset (N : ℕ) (hN : 3 ≤ N) (A_u A_v : Finset (Fin N))
    (hm2 : 2 ≤ (A_u ∪ A_v).card)
    (huv_ne : (A_u \ A_v).Nonempty) (hvu_ne : (A_v \ A_u).Nonempty) (ℓ : ℕ)
    (hgap2 : ∀ i j : Fin N, i ∈ A_u ∪ A_v → j ∈ A_u ∪ A_v → i ≠ j →
      2 ≤ (j.val + N - i.val) % N)
    (hgap_cross : ∀ i j : Fin N, ((i ∈ A_u ∧ j ∈ A_v) ∨ (i ∈ A_v ∧ j ∈ A_u)) → i ≠ j →
      ℓ + 2 ≤ (j.val + N - i.val) % N) :
    2 * (A_u ∪ A_v).card + ((A_u ∩ A_v).card + 2) * ℓ ≤ N :=
  cyclic_gap_sum_bound_of_not_subset_aux N hN A_u A_v (A_u ∪ A_v).card rfl hm2 huv_ne hvu_ne ℓ
    hgap2 hgap_cross

/-! ## Section 3: Complement Independence Outside Longest Cycle (`x ~ y`, `σ ≥ 5`) -/

private lemma longest_path_in_finset_max_de {G : SimpleGraph α} [DecidableRel G.Adj]
    (O : Finset α) {u₀ v₀ : α} (hu₀ : u₀ ∈ O) (hv₀ : v₀ ∈ O) (huv₀ : G.Adj u₀ v₀) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ u v : α, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = ℓ ∧ (∀ z ∈ q.support, z ∈ O) ∧
      (∀ u' v' : α, ∀ p' : G.Walk u' v', p'.IsPath → (∀ z ∈ p'.support, z ∈ O) → p'.length ≤ ℓ) ∧
      (∀ z ∈ O, z ∉ q.support → ¬ G.Adj u z ∧ ¬ G.Adj v z) := by
  classical
  let Lens : Finset ℕ := (Finset.range (O.card + 1)).filter fun ℓ =>
    ∃ u v : α, ∃ q : G.Walk u v, q.IsPath ∧ q.length = ℓ ∧ (∀ z ∈ q.support, z ∈ O)
  have h1_mem : 1 ∈ Lens := by
    have hO2 : 2 ≤ O.card := by
      have hsub : ({u₀, v₀} : Finset α) ⊆ O := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₀
        · rw [Finset.mem_singleton.mp hz']; exact hv₀
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair huv₀.ne] at hc
      exact hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨u₀, v₀, Walk.cons huv₀ .nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huv₀.ne]), rfl, fun z hz => ?_⟩⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  let ℓ := Lens.max' ⟨1, h1_mem⟩
  have hℓ_ge : 1 ≤ ℓ := Finset.le_max' Lens 1 h1_mem
  obtain ⟨_, u, v, q, hq, hq_len, hq_O⟩ := Finset.mem_filter.mp (Finset.max'_mem Lens ⟨1, h1_mem⟩)
  have hmax : ∀ u' v' : α, ∀ p' : G.Walk u' v', p'.IsPath → (∀ z ∈ p'.support, z ∈ O) → p'.length ≤ ℓ := by
    intro u' v' p' hp' hp'_O
    have hlen_le : p'.support.toFinset.card ≤ O.card :=
      Finset.card_le_card fun z hz => hp'_O z (List.mem_toFinset.mp hz)
    rw [List.toFinset_card_of_nodup hp'.support_nodup, Walk.length_support] at hlen_le
    have hm' : p'.length ∈ Lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨u', v', p', hp', rfl, hp'_O⟩⟩
    exact Finset.le_max' Lens p'.length hm'
  refine ⟨ℓ, hℓ_ge, u, v, q, hq, hq_len, hq_O, hmax, fun z hzO hz_nq => ⟨?_, ?_⟩⟩
  · intro huz
    let q' := Walk.cons huz.symm q
    have hq' : q'.IsPath := Walk.IsPath.cons hq hz_nq
    have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with rfl | hz''
      · exact hzO
      · exact hq_O z' hz''
    have hle := hmax z v q' hq' hq'_O
    simp only [q', Walk.length_cons, hq_len] at hle
    omega
  · intro hvz
    let q' := Walk.cons hvz.symm q.reverse
    have hq' : q'.IsPath := Walk.IsPath.cons hq.reverse (by simpa using hz_nq)
    have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with rfl | hz''
      · exact hzO
      · rw [Walk.support_reverse, List.mem_reverse] at hz''
        exact hq_O z' hz''
    have hle := hmax z u q' hq' hq'_O
    simp only [q', Walk.length_cons, Walk.length_reverse, hq_len] at hle
    omega

/-- **Complement Independence Outside Longest Cycle (`x ~ y`, `σ ≥ 5`)**:
Under `5 ≤ σ(G)`, `2σ + 4 ≤ |V(G)|`, `N(w) = {x, y}` with `G.Adj x y`, and a maximum-length
cycle `C` in `G - {w}` of length `|C| ≥ 2σ(G)`, no two vertices outside `C ∪ {w}` are adjacent. -/
theorem longest_cycle_compl_indep_of_deg_two_adj [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hcard_lo : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (C : SimpleCycle G) (havoid : ∀ idx : Fin C.len, C.verts idx ≠ w)
    (hC_ge : 2 * secondSmallestDegree G ≤ C.len)
    (hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len) :
    ∀ u v : α, u ∉ C.vertSet → v ∉ C.vertSet → u ≠ w → v ≠ w → ¬ G.Adj u v := by
  classical
  let σ := secondSmallestDegree G
  have hcard_hi : Fintype.card α ≤ 3 * σ - 1 :=
    card_le_three_sigma_sub_one_of_deg_two_adj G h hσ hσ5 hxy hnbr hadj
  have hw2 : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hdeg_ge : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv =>
    degree_ge_sigma_of_deg_two_de G (by omega) hv
  let O : Finset α := (Finset.univ \ C.vertSet).erase w
  have hO_iff : ∀ z : α, z ∈ O ↔ z ≠ w ∧ z ∉ C.vertSet := fun z => by
    simp [O, Finset.mem_erase, Finset.mem_sdiff]
  have hw_sdiff : w ∈ Finset.univ \ C.vertSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
    obtain ⟨i, hi⟩ := C.mem_vertSet.mp hm; exact havoid i hi⟩
  have hO_card : O.card + C.len + 1 = Fintype.card α := by
    have h1 := Finset.card_erase_add_one hw_sdiff
    have h2 := Finset.card_sdiff_add_card_inter Finset.univ C.vertSet
    rw [Finset.univ_inter, Finset.card_univ, C.card_vertSet] at h2
    dsimp only [O] at h1 ⊢
    omega
  intro u₀ v₀ hu₀_nC hv₀_nC hu₀_w hv₀_w hu₀v₀
  obtain ⟨ℓ, hℓ_ge, u₁, v₁, q₀, hq0, hq0_len, hq0_O, hq0_max, hq0_end⟩ :=
    longest_path_in_finset_max_de O ((hO_iff u₀).mpr ⟨hu₀_w, hu₀_nC⟩)
      ((hO_iff v₀).mpr ⟨hv₀_w, hv₀_nC⟩) hu₀v₀
  have hq0_card : q₀.support.toFinset.card = ℓ + 1 := by
    rw [List.toFinset_card_of_nodup hq0.support_nodup, Walk.length_support, hq0_len]
  have hq0_sub_O : q₀.support.toFinset ⊆ O := fun z hz => hq0_O z (List.mem_toFinset.mp hz)
  have hO_lb : ℓ + 1 ≤ O.card := hq0_card ▸ Finset.card_le_card hq0_sub_O
  have hCl_upper : C.len + ℓ ≤ 3 * σ - 3 := by omega
  have hℓ_ub : ℓ ≤ σ - 3 := by omega
  -- If 2 <= ell and {u1, v1} = {x, y}, rotate along hadj to get an endpoint outside {x, y}!
  have hex_good_path : ∃ u v : α, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = ℓ ∧ (∀ z ∈ q.support, z ∈ O) ∧
      (∀ z ∈ O, z ∉ q.support → ¬ G.Adj u z ∧ ¬ G.Adj v z) ∧
      (2 ≤ ℓ → ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) := by
    by_cases h2 : 2 ≤ ℓ
    · by_cases hxy_end : (u₁ = x ∧ v₁ = y) ∨ (u₁ = y ∧ v₁ = x)
      · have hadj_v1u1 : G.Adj v₁ u₁ := by
          rcases hxy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj.symm
          · exact hadj
        cases q₀ with
        | nil => simp at hq0_len; omega
        | @cons _ m _ hu1m q₁ =>
            have hq1_p : q₁.IsPath := hq0.of_cons
            have hu1_nm : u₁ ∉ q₁.support := (List.nodup_cons.mp hq0.support_nodup).1
            have hq1_len : q₁.length = ℓ - 1 := by simp only [Walk.length_cons] at hq0_len; omega
            let q_end : G.Walk v₁ u₁ := Walk.cons hadj_v1u1 .nil
            have hq_end_p : q_end.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj_v1u1.ne])
            have hdisj_1e : ∀ z ∈ q₁.support, z ∈ q_end.support → z = v₁ := fun z hz1 hz2 => by
              simp only [q_end, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz2
              rcases hz2 with rfl | rfl
              · rfl
              · exact absurd hz1 hu1_nm
            let q := q₁.append q_end
            have hq_p : q.IsPath := append_isPath_of_disjoint_de hq1_p hq_end_p hdisj_1e
            have hq_len : q.length = ℓ := by simp only [q, q_end, Walk.length_append, Walk.length_cons, Walk.length_nil, hq1_len]; omega
            have hq_O : ∀ z ∈ q.support, z ∈ O := fun z hz => by
              rw [Walk.support_append] at hz
              rcases List.mem_append.mp hz with h1 | h2
              · exact hq0_O z (List.mem_cons_of_mem u₁ h1)
              · exact hq0_O z (by
                  simp only [q_end, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
                  rw [h2]; exact List.mem_cons_self)
            have hmax_end : ∀ z ∈ O, z ∉ q.support → ¬ G.Adj m z ∧ ¬ G.Adj u₁ z := fun z hzO hz_nq => ⟨by
              intro hmz
              let q' := Walk.cons hmz.symm q
              have hq' : q'.IsPath := Walk.IsPath.cons hq_p hz_nq
              have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
                rw [Walk.support_cons, List.mem_cons] at hz'
                rcases hz' with rfl | hz''
                · exact hzO
                · exact hq_O z' hz''
              have hle := hq0_max z u₁ q' hq' hq'_O
              simp only [q', Walk.length_cons, hq_len] at hle
              omega,
              by
              intro hu1z
              let q' := Walk.cons hu1z.symm q.reverse
              have hq' : q'.IsPath := Walk.IsPath.cons hq_p.reverse (by simpa using hz_nq)
              have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
                rw [Walk.support_cons, List.mem_cons] at hz'
                rcases hz' with rfl | hz''
                · exact hzO
                · rw [Walk.support_reverse, List.mem_reverse] at hz''
                  exact hq_O z' hz''
              have hle := hq0_max z m q' hq' hq'_O
              simp only [q', Walk.length_cons, Walk.length_reverse, hq_len] at hle
              omega⟩
            have hm_ne_u1 : m ≠ u₁ := fun heq => hu1_nm (heq ▸ q₁.start_mem_support)
            have hm_ne_v1 : m ≠ v₁ := fun heq => by
              have hp_mm : (heq ▸ q₁).IsPath := by subst heq; exact hq1_p
              have hlen_mm : (heq ▸ q₁).length = ℓ - 1 := by subst heq; exact hq1_len
              cases hq : heq ▸ q₁ with
              | nil => simp only [hq, Walk.length_nil] at hlen_mm; omega
              | cons hadj' q₂ =>
                  have hsupp : (v₁ :: q₂.support).Nodup := by
                    rw [← Walk.support_cons hadj' q₂, ← hq]
                    exact hp_mm.support_nodup
                  exact (List.nodup_cons.mp hsupp).1 (Walk.end_mem_support q₂)
            refine ⟨m, u₁, q, hq_p, hq_len, hq_O, hmax_end, fun _ hor => ?_⟩
            rcases hxy_end with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ <;> rcases hor with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact hm_ne_u1 (hm.trans hx_eq.symm)
            · exact hm_ne_v1 (hm.trans hy_eq.symm)
            · exact hm_ne_v1 (hm.trans hy_eq.symm)
            · exact hm_ne_u1 (hm.trans hx_eq.symm)
      · exact ⟨u₁, v₁, q₀, hq0, hq0_len, hq0_O, hq0_end, fun _ => hxy_end⟩
    · exact ⟨u₁, v₁, q₀, hq0, hq0_len, hq0_O, hq0_end, fun h2' => absurd h2' h2⟩
  obtain ⟨u, v, q, hq, hq_len, hq_O, hq_end, hrot⟩ := hex_good_path
  have hu_O : u ∈ O := hq_O u (Walk.start_mem_support _)
  have hv_O : v ∈ O := hq_O v (Walk.end_mem_support _)
  have hqu_nw : u ≠ w := ((hO_iff u).mp hu_O).1
  have hqv_nw : v ≠ w := ((hO_iff v).mp hv_O).1
  have hqu_nC : u ∉ C.vertSet := ((hO_iff u).mp hu_O).2
  have hqv_nC : v ∉ C.vertSet := ((hO_iff v).mp hv_O).2
  have hq_disj : ∀ z ∈ q.support, z ∉ C.vertSet := fun z hz => ((hO_iff z).mp (hq_O z hz)).2
  have hq_nw : w ∉ q.support := fun hm => ((hO_iff w).mp (hq_O w hm)).1 rfl
  let Au : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj u (C.verts i)
  let Av : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj v (C.verts i)
  have hAu_ge_of : ∀ (t : α) (ht_O : t ∈ O) (ht_q : t ∈ q.support),
      (∀ z ∈ O, z ∉ q.support → ¬ G.Adj t z) →
      (t ∉ ({x, y} : Finset α) → σ - ℓ ≤ (Finset.univ.filter fun i : Fin C.len => G.Adj t (C.verts i)).card) ∧
      σ - 1 - ℓ ≤ (Finset.univ.filter fun i : Fin C.len => G.Adj t (C.verts i)).card := by
    intro t ht_O ht_q htn_O
    have ht_nw : t ≠ w := ((hO_iff t).mp ht_O).1
    let At := Finset.univ.filter fun i : Fin C.len => G.Adj t (C.verts i)
    have hsub : (G.neighborFinset t).erase w ⊆ (q.support.toFinset.erase t) ∪ At.image C.verts := by
      intro z hz
      obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
      have htz : G.Adj t z := (G.mem_neighborFinset t z).mp hzN
      by_cases hzC : z ∈ C.vertSet
      · obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htz⟩, rfl⟩)
      · have hzO : z ∈ O := (hO_iff z).mpr ⟨hzw, hzC⟩
        have hz_q : z ∈ q.support := by by_contra hn; exact htn_O z hzO hn htz
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨htz.ne.symm, List.mem_toFinset.mpr hz_q⟩)
    have hc_q_eq : (q.support.toFinset.erase t).card = ℓ := by
      have h1 : q.support.toFinset.card = ℓ + 1 := by
        rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hq_len]
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr ht_q), h1]
      omega
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le (q.support.toFinset.erase t) (At.image C.verts))
    have himg : (At.image C.verts).card ≤ At.card := Finset.card_image_le
    rw [hc_q_eq] at hc
    constructor
    · intro ht_nxy
      have hnw_t : w ∉ G.neighborFinset t := fun hm => by
        have hm2 : t ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w t).mpr ((G.mem_neighborFinset t w).mp hm).symm
        exact ht_nxy hm2
      rw [Finset.erase_eq_of_notMem hnw_t, G.card_neighborFinset_eq_degree] at hc
      have := hdeg_ge t ht_nw
      dsimp only [At] at himg hc
      omega
    · have hmin : σ - 1 ≤ ((G.neighborFinset t).erase w).card := by
        have h1 := hdeg_ge t ht_nw
        have h2 : (G.neighborFinset t).card - 1 ≤ ((G.neighborFinset t).erase w).card := by
          by_cases hm : w ∈ G.neighborFinset t
          · rw [Finset.card_erase_of_mem hm]
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [G.card_neighborFinset_eq_degree] at h2
        omega
      dsimp only [At] at himg hc
      omega
  have hAu_bounds := hAu_ge_of u hu_O (Walk.start_mem_support q) (fun z hzO hznq hzu => (hq_end z hzO hznq).1 hzu)
  have hAv_bounds := hAu_ge_of v hv_O (Walk.end_mem_support q) (fun z hzO hznq hzv => (hq_end z hzO hznq).2 hzv)
  have hAu_ge : σ - 1 - ℓ ≤ Au.card := hAu_bounds.2
  have hAv_ge : σ - 1 - ℓ ≤ Av.card := hAv_bounds.2
  have hAu_ne : Au.Nonempty := Finset.card_pos.mp (by omega)
  have hAv_ne : Av.Nonempty := Finset.card_pos.mp (by omega)
  have hm_ge2 : 2 ≤ (Au ∪ Av).card := by
    have h1 : Au.card ≤ (Au ∪ Av).card := Finset.card_le_card Finset.subset_union_left
    omega
  have hgap2 : ∀ i j : Fin C.len, i ∈ Au ∪ Av → j ∈ Au ∪ Av → i ≠ j →
      2 ≤ (j.val + C.len - i.val) % C.len := by
    intro i j hi hj hij
    by_contra hlt
    have heq1 : (j.val + C.len - i.val) % C.len = 1 := by
      have hp := (cycDist_props_dn C hij).1
      dsimp only [SimpleCycle.cycDist] at hp
      omega
    have hj_eq : j = ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩ := by
      refine Fin.ext ?_
      have hmod := (cycDist_props_dn C hij).2.2.2
      dsimp only [SimpleCycle.cycDist] at hmod
      rw [heq1] at hmod
      exact hmod.symm
    rcases Finset.mem_union.mp hi with hiu | hiv <;> rcases Finset.mem_union.mp hj with hju | hjv
    · exact longest_cycle_no_consec_nbr C havoid hC_max hqu_nC hqu_nw i
        ⟨(Finset.mem_filter.mp hiu).2, hj_eq ▸ (Finset.mem_filter.mp hju).2⟩
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q hq hq_disj hq_nw hij
        ((Finset.mem_filter.mp hiu).2.symm) (Finset.mem_filter.mp hjv).2
      dsimp only [SimpleCycle.cycDist] at h; omega
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q.reverse hq.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by simpa using hq_nw) hij
        ((Finset.mem_filter.mp hiv).2.symm) (Finset.mem_filter.mp hju).2
      dsimp only [SimpleCycle.cycDist] at h; omega
    · exact longest_cycle_no_consec_nbr C havoid hC_max hqv_nC hqv_nw i
        ⟨(Finset.mem_filter.mp hiv).2, hj_eq ▸ (Finset.mem_filter.mp hjv).2⟩
  have hgap_cross : ∀ i j : Fin C.len, ((i ∈ Au ∧ j ∈ Av) ∨ (i ∈ Av ∧ j ∈ Au)) → i ≠ j →
      ℓ + 2 ≤ (j.val + C.len - i.val) % C.len := by
    intro i j hcr hij
    rcases hcr with ⟨hiu, hjv⟩ | ⟨hiv, hju⟩
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q hq hq_disj hq_nw hij
        ((Finset.mem_filter.mp hiu).2.symm) (Finset.mem_filter.mp hjv).2
      dsimp only [SimpleCycle.cycDist] at h; rw [← hq_len]; exact h
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q.reverse hq.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by simpa using hq_nw) hij
        ((Finset.mem_filter.mp hiv).2.symm) (Finset.mem_filter.mp hju).2
      rw [Walk.length_reverse] at h
      dsimp only [SimpleCycle.cycDist] at h; rw [← hq_len]; exact h
  have hunion_add := Finset.card_union_add_card_inter Au Av
  let c₀ := (Au ∩ Av).card
  let m := (Au ∪ Av).card
  have hAu_le_m : Au.card ≤ m := Finset.card_le_card Finset.subset_union_left
  have hAv_le_m : Av.card ≤ m := Finset.card_le_card Finset.subset_union_right
  have hc0_le_Au : c₀ ≤ Au.card := Finset.card_le_card Finset.inter_subset_left
  by_cases hℓ1 : ℓ = 1
  · have hC_le1 : C.len ≤ 3 * σ - 4 := by omega
    by_cases hxy_end : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hq_supp_uv : ∀ a ∈ q.support, a = u ∨ a = v := fun a ha => by
        obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
        rw [hq_len, hℓ1] at ht_le
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · left; exact ht_eq.symm.trans (Walk.getVert_zero q)
        · right; rw [← ht_eq, show (1 : ℕ) = q.length by rw [hq_len, hℓ1], Walk.getVert_length]
      have hnot_sub : ∀ {x' y' : α} (Ax' Ay' : Finset (Fin C.len)),
          x' ≠ y' → G.neighborFinset w = {x', y'} →
          Ax' = (Finset.univ.filter fun i : Fin C.len => G.Adj x' (C.verts i)) →
          Ay' = (Finset.univ.filter fun i : Fin C.len => G.Adj y' (C.verts i)) →
          (∀ a ∈ q.support, a = x' ∨ a = y') →
          (∀ z ∈ O, z ∉ q.support → ¬ G.Adj x' z) → (Ax' \ Ay').Nonempty := by
        intro x' y' Ax' Ay' hx'y' hnbr' hAx' hAy' hsupp_xy' hno_adj'
        by_contra hem
        have hsubA : Ax' ⊆ Ay' := Finset.sdiff_eq_empty_iff_subset.mp
          (by by_contra hne; exact hem (Finset.nonempty_iff_ne_empty.mpr hne))
        have hsubN : (G.neighborFinset x' \ {w, y'}) ⊆ (G.neighborFinset y' \ {w, x'}) := by
          intro z hz
          obtain ⟨hzx', hzn⟩ := Finset.mem_sdiff.mp hz
          have hx'z : G.Adj x' z := (G.mem_neighborFinset x' z).mp hzx'
          have hzw : z ≠ w := fun heq => hzn (by simp [heq])
          have hzy' : z ≠ y' := fun heq => hzn (by simp [heq])
          have hzx' : z ≠ x' := hx'z.ne.symm
          have hzC : z ∈ C.vertSet := by
            by_contra hz_nC
            have hzO : z ∈ O := (hO_iff z).mpr ⟨hzw, hz_nC⟩
            have hz_nq : z ∉ q.support := fun hm => by
              rcases hsupp_xy' z hm with rfl | rfl
              · exact hzx' rfl
              · exact hzy' rfl
            exact hno_adj' z hzO hz_nq hx'z
          obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
          have hi_Ax' : i ∈ Ax' := by rw [hAx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'z⟩
          have hi_Ay' : i ∈ Ay' := hsubA hi_Ax'
          rw [hAy'] at hi_Ay'
          exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y' _).mpr (Finset.mem_filter.mp hi_Ay').2,
            by simp [hzw, hzx']⟩
        have hle := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hx'y' hnbr' hsubN
        omega
      have huv_ne : (Au \ Av).Nonempty := by
        refine hnot_sub Au Av (by rcases hxy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm)
          (by rcases hxy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnbr; rw [hnbr, Finset.pair_comm])
          rfl rfl hq_supp_uv (fun z hzO hznq => (hq_end z hzO hznq).1)
      have hvu_ne : (Av \ Au).Nonempty := by
        refine hnot_sub Av Au (by rcases hxy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy.symm; exact hxy)
          (by rcases hxy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rw [hnbr, Finset.pair_comm]; exact hnbr)
          rfl rfl (fun a ha => (hq_supp_uv a ha).symm) (fun z hzO hznq => (hq_end z hzO hznq).2)
      have hbound := cyclic_gap_sum_bound_of_not_subset C.len C.hlen Au Av hm_ge2 huv_ne hvu_ne ℓ hgap2 hgap_cross
      have hm_gt_c0 : c₀ + 2 ≤ m := by
        have hx1 : (Au \ Av).card ≥ 1 := Finset.card_pos.mpr huv_ne
        have hcd := Finset.card_sdiff_add_card_inter Au Av
        have hcd2 := Finset.card_sdiff_add_card_inter Av Au
        have hx2 : (Av \ Au).card ≥ 1 := Finset.card_pos.mpr hvu_ne
        rw [Finset.inter_comm] at hcd2
        dsimp only [m, c₀] at hunion_add ⊢
        omega
      rw [hℓ1] at hbound hAu_ge hAv_ge
      dsimp only [m, c₀] at hunion_add hm_gt_c0 hbound
      omega
    · have hm_ge : σ - 1 ≤ m := by
        by_cases hu_nxy : u ∉ ({x, y} : Finset α)
        · have := hAu_bounds.1 hu_nxy
          dsimp only [Au, Av, m] at this hAu_le_m ⊢
          rw [hℓ1] at this; omega
        · have hv_nxy : v ∉ ({x, y} : Finset α) := by
            intro hv_m
            rw [Finset.mem_insert, Finset.mem_singleton] at hu_nxy hv_m
            push Not at hu_nxy
            rcases hu_nxy with rfl | rfl <;> rcases hv_m with rfl | rfl
            · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
                (by rw [Walk.getVert_zero, Walk.getVert_length])
              omega
            · exact hxy_end (Or.inl ⟨rfl, rfl⟩)
            · exact hxy_end (Or.inr ⟨rfl, rfl⟩)
            · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
                (by rw [Walk.getVert_zero, Walk.getVert_length])
              omega
          have := hAv_bounds.1 hv_nxy
          dsimp only [Au, Av, m] at this hAv_le_m ⊢
          rw [hℓ1] at this; omega
      have hsum_ge : 2 * σ - 3 ≤ Au.card + Av.card := by
        by_cases hu_nxy : u ∉ ({x, y} : Finset α)
        · have := hAu_bounds.1 hu_nxy
          dsimp only [Au, Av] at this hAv_ge ⊢
          rw [hℓ1] at this hAv_ge; omega
        · have hv_nxy : v ∉ ({x, y} : Finset α) := by
            intro hv_m
            rw [Finset.mem_insert, Finset.mem_singleton] at hu_nxy hv_m
            push Not at hu_nxy
            rcases hu_nxy with rfl | rfl <;> rcases hv_m with rfl | rfl
            · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
                (by rw [Walk.getVert_zero, Walk.getVert_length])
              omega
            · exact hxy_end (Or.inl ⟨rfl, rfl⟩)
            · exact hxy_end (Or.inr ⟨rfl, rfl⟩)
            · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
                (by rw [Walk.getVert_zero, Walk.getVert_length])
              omega
          have := hAv_bounds.1 hv_nxy
          dsimp only [Au, Av] at this hAu_ge ⊢
          rw [hℓ1] at this hAu_ge; omega
      obtain ⟨hb0, hbm, hbmi⟩ := cyclic_gap_sum_bound C.len C.hlen Au Av hm_ge2 hAu_ne hAv_ne ℓ hgap2 hgap_cross
      by_cases hc0 : c₀ = 0
      · have h1 := hb0 hc0
        rw [hℓ1] at h1
        dsimp only [m, c₀] at hm_ge hunion_add hc0
        omega
      · by_cases hcm : c₀ = m
        · have h1 := hbm hcm
          rw [hℓ1] at h1
          dsimp only [m] at hm_ge
          omega
        · have h1 := hbmi (by omega) (by omega)
          rw [hℓ1] at h1
          dsimp only [m, c₀] at hc0 hcm hm_ge hunion_add
          omega
  · -- Case 2 <= ell
    have hℓ2 : 2 ≤ ℓ := by omega
    have hnot_xy := hrot hℓ2
    have hC_le2 : C.len ≤ 3 * σ - 3 - ℓ := by omega
    have hm_ge : σ - ℓ ≤ m := by
      by_cases hu_nxy : u ∉ ({x, y} : Finset α)
      · have := hAu_bounds.1 hu_nxy
        dsimp only [Au, Av, m] at this hAu_le_m ⊢
        omega
      · have hv_nxy : v ∉ ({x, y} : Finset α) := by
          intro hv_m
          rw [Finset.mem_insert, Finset.mem_singleton] at hu_nxy hv_m
          push Not at hu_nxy
          rcases hu_nxy with rfl | rfl <;> rcases hv_m with rfl | rfl
          · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
              (by rw [Walk.getVert_zero, Walk.getVert_length])
            omega
          · exact hnot_xy (Or.inl ⟨rfl, rfl⟩)
          · exact hnot_xy (Or.inr ⟨rfl, rfl⟩)
          · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
              (by rw [Walk.getVert_zero, Walk.getVert_length])
            omega
        have := hAv_bounds.1 hv_nxy
        dsimp only [Au, Av, m] at this hAv_le_m ⊢
        omega
    have hsum_ge : 2 * σ - 1 - 2 * ℓ ≤ Au.card + Av.card := by
      by_cases hu_nxy : u ∉ ({x, y} : Finset α)
      · have := hAu_bounds.1 hu_nxy
        dsimp only [Au, Av] at this hAv_ge ⊢
        omega
      · have hv_nxy : v ∉ ({x, y} : Finset α) := by
          intro hv_m
          rw [Finset.mem_insert, Finset.mem_singleton] at hu_nxy hv_m
          push Not at hu_nxy
          rcases hu_nxy with rfl | rfl <;> rcases hv_m with rfl | rfl
          · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
              (by rw [Walk.getVert_zero, Walk.getVert_length])
            omega
          · exact hnot_xy (Or.inl ⟨rfl, rfl⟩)
          · exact hnot_xy (Or.inr ⟨rfl, rfl⟩)
          · have hinj := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl
              (by rw [Walk.getVert_zero, Walk.getVert_length])
            omega
        have := hAv_bounds.1 hv_nxy
        dsimp only [Au, Av] at this hAu_ge ⊢
        omega
    obtain ⟨hb0, hbm, hbmi⟩ := cyclic_gap_sum_bound C.len C.hlen Au Av hm_ge2 hAu_ne hAv_ne ℓ hgap2 hgap_cross
    by_cases hc0 : c₀ = 0
    · have h1 := hb0 hc0
      dsimp only [m, c₀] at hm_ge hunion_add hc0
      omega
    · by_cases hcm : c₀ = m
      · have h1 := hbm hcm
        have hprod : (σ - ℓ) * (ℓ + 2) ≤ C.len := (Nat.mul_le_mul_right (ℓ + 2) hm_ge).trans h1
        have h1z : 2 ≤ (ℓ : ℤ) := by omega
        have h2z : (ℓ : ℤ) ≤ (σ : ℤ) - 3 := by omega
        have h3z : 5 ≤ (σ : ℤ) := by omega
        have h4z : (C.len : ℤ) ≤ 3 * (σ : ℤ) - 3 - (ℓ : ℤ) := by omega
        have h5z : ((σ : ℤ) - (ℓ : ℤ)) * ((ℓ : ℤ) + 2) ≤ (C.len : ℤ) := by
          have hsub_z : ((σ - ℓ : ℕ) : ℤ) = (σ : ℤ) - (ℓ : ℤ) := by omega
          rw [← hsub_z]
          exact_mod_cast hprod
        have hquad : 0 ≤ ((ℓ : ℤ) - 2) * ((σ : ℤ) - (ℓ : ℤ) - 3) := mul_nonneg (by omega) (by omega)
        linarith
      · have h1 := hbmi (by omega) (by omega)
        have h1z : 2 * (m : ℤ) + ((c₀ : ℤ) + 1) * (ℓ : ℤ) ≤ (C.len : ℤ) := by exact_mod_cast h1
        have h2z : (ℓ : ℤ) ≤ (σ : ℤ) - 3 := by omega
        have h3z : 2 * (σ : ℤ) - 1 - 2 * (ℓ : ℤ) ≤ (Au.card : ℤ) + (Av.card : ℤ) := by omega
        have h4z : (m : ℤ) + (c₀ : ℤ) = (Au.card : ℤ) + (Av.card : ℤ) := by exact_mod_cast hunion_add
        have h5z : (C.len : ℤ) ≤ 3 * (σ : ℤ) - 3 - (ℓ : ℤ) := by omega
        have hquad : 0 ≤ ((c₀ : ℤ) - 1) * ((ℓ : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        linarith

/-! ## Section 4: Main Theorems — All-`σ ≥ 1` Degree-2 Elimination & `δ(G) ≥ 3` -/

/-- **All-`σ ≥ 5` Degree-2 Adjacent Neighbor Elimination**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 5`,
no vertex `w` of degree `2` has adjacent neighbors (`N(w) = {x, y}` with `G.Adj x y`). -/
theorem not_exists_deg_two_adj_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hadj : G.Adj x y) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hcard_lo : 2 * σ + 4 ≤ Fintype.card α := by
    by_contra hlt
    exact hnt (conjecture189_of_card_le_two_sigma_add_three G hG hσ (by omega))
  have hcard_hi_sub : Fintype.card α ≤ 3 * σ - 1 :=
    card_le_three_sigma_sub_one_of_deg_two_adj G hG hσ hσ5 hxy hnbr hadj
  have hcard_hi : Fintype.card α ≤ 3 * σ := by omega
  have hw2 : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdeg_ge : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv =>
    degree_ge_sigma_of_deg_two_de G (by omega) hv
  have h2c_w : ∀ c : α, c ≠ w → (G.induce {v : α | v ≠ w ∧ v ≠ c}).Connected :=
    induce_erase_deg_two_two_connected G hG h2c hσ hσ5 hnt hw2
  obtain ⟨L, hL_card, _, ⟨a₀, b₀, p₀, hp₀, hlen₀⟩, hcompl⟩ :=
    compl_eq_singleton_of_exists_deg_two G hG h2c hσ hσ5 hnt hw2
  have hw₀ : w ∉ p₀.support := (hcompl a₀ b₀ p₀ hp₀ hlen₀).1
  have hdeg_min : ∀ v : α, v ≠ w → σ - 1 ≤ ((G.neighborFinset v).erase w).card := fun v hv => by
    have h1 := hdeg_ge v hv
    have h2 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase w).card := by
      by_cases hm : w ∈ G.neighborFinset v
      · rw [Finset.card_erase_of_mem hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    rw [G.card_neighborFinset_eq_degree] at h2
    omega
  have hend_deg : ∀ a b : α, ∀ q : G.Walk a b, q.IsPath → q.length + 2 = Fintype.card α →
      w ∉ q.support → σ ≤ ((G.neighborFinset a).erase w).card ∧ σ ≤ ((G.neighborFinset b).erase w).card := by
    intro a b q hq hq_len hqw
    have hq_L : q.length = L := by omega
    have hc := (hcompl a b q hq hq_L).2
    have hnw_a : ¬ G.Adj a w := fun haw => by
      let p' := Walk.cons haw.symm q
      have hp' : p'.IsPath := Walk.IsPath.cons hq hqw
      have hcard' : p'.support.toFinset.card = Fintype.card α := by
        rw [List.toFinset_card_of_nodup hp'.support_nodup, Walk.length_support, Walk.length_cons, hq_len]
      have huniv : p'.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard'
      exact hnt ⟨w, b, p', Walk.IsPath.isHamiltonian_of_mem hp' fun v => by
        rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ v⟩
    have hnw_b : ¬ G.Adj b w := fun hbw => by
      let p' := Walk.cons hbw.symm q.reverse
      have hp' : p'.IsPath := Walk.IsPath.cons hq.reverse (by simpa using hqw)
      have hcard' : p'.support.toFinset.card = Fintype.card α := by
        rw [List.toFinset_card_of_nodup hp'.support_nodup, Walk.length_support,
          Walk.length_cons, Walk.length_reverse, hq_len]
      have huniv : p'.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard'
      exact hnt ⟨w, a, p', Walk.IsPath.isHamiltonian_of_mem hp' fun v => by
        rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ v⟩
    have haw_n : w ∉ G.neighborFinset a := fun hm => hnw_a ((G.mem_neighborFinset a w).mp hm)
    have hbw_n : w ∉ G.neighborFinset b := fun hm => hnw_b ((G.mem_neighborFinset b w).mp hm)
    rw [Finset.erase_eq_of_notMem haw_n, Finset.erase_eq_of_notMem hbw_n,
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
    exact ⟨hdeg_ge a (fun heq => hqw (heq ▸ q.start_mem_support)),
      hdeg_ge b (fun heq => hqw (heq ▸ q.end_mem_support))⟩
  have hno_ham_cycle : ¬ ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧
      C.len + 1 = Fintype.card α := by
    rintro ⟨C, hC_av, hC_len⟩
    have hex_i : ∃ i : Fin C.len, G.Adj w (C.verts i) := by
      by_contra hnone
      push Not at hnone
      have hx_nC : x ∉ C.vertSet := fun hm => by
        obtain ⟨i, hi⟩ := C.mem_vertSet.mp hm; exact hnone i (hi ▸ hwx)
      have hcard_C : C.vertSet.card = Fintype.card α - 1 := by rw [C.card_vertSet]; omega
      have hsub : C.vertSet ⊆ (Finset.univ.erase w).erase x := fun z hz => by
        obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hz
        exact Finset.mem_erase.mpr ⟨fun heq => hx_nC (heq ▸ C.mem_vertSet.mpr ⟨i, rfl⟩),
          Finset.mem_erase.mpr ⟨hC_av i, Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hc
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i
    exact hnt (hamiltonian_of_cycle_avoiding_deg_two C hC_av hC_len hi₀)
  obtain ⟨C₀, hC0_av, hC0_ge⟩ := exists_cycle_ge_two_sigma_of_hamPath_avoiding G σ (by omega)
    hcard_hi h2c_w hdeg_min ⟨a₀, b₀, p₀, hp₀, by omega, hw₀⟩ hend_deg hno_ham_cycle
  let CycLens : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter fun len =>
    ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧ C.len = len
  have hC0_len_le : C₀.len ≤ Fintype.card α - 1 := by
    have hsub : C₀.vertSet ⊆ Finset.univ.erase w := fun z hz => by
      obtain ⟨i, rfl⟩ := C₀.mem_vertSet.mp hz
      exact Finset.mem_erase.mpr ⟨hC0_av i, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [C₀.card_vertSet, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hc
    omega
  have hCL_ne : CycLens.Nonempty := ⟨C₀.len, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨C₀, hC0_av, rfl⟩⟩⟩
  let len_max := CycLens.max' hCL_ne
  obtain ⟨_, C, hC_av, hC_len⟩ := Finset.mem_filter.mp (Finset.max'_mem CycLens hCL_ne)
  have hC_ge : 2 * σ ≤ C.len := by
    have h := Finset.le_max' CycLens C₀.len (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨C₀, hC0_av, rfl⟩⟩)
    omega
  have hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len := by
    intro C' hC'_av
    have hsub : C'.vertSet ⊆ Finset.univ.erase w := fun z hz => by
      obtain ⟨i, rfl⟩ := C'.mem_vertSet.mp hz
      exact Finset.mem_erase.mpr ⟨hC'_av i, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [C'.card_vertSet, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hc
    have hm : C'.len ∈ CycLens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨C', hC'_av, rfl⟩⟩
    have hle := Finset.le_max' CycLens C'.len hm
    omega
  have hO_indep := longest_cycle_compl_indep_of_deg_two_adj G hG hσ hσ5 hcard_lo hxy hnbr hadj
    C hC_av hC_ge hC_max
  have hC_not_all : C.len + 1 ≠ Fintype.card α := fun hEq => hno_ham_cycle ⟨C, hC_av, hEq⟩
  let O : Finset α := (Finset.univ \ C.vertSet).erase w
  have hw_sdiff : w ∈ Finset.univ \ C.vertSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
    obtain ⟨i, hi⟩ := C.mem_vertSet.mp hm; exact hC_av i hi⟩
  have hO_card : O.card + C.len + 1 = Fintype.card α := by
    have h1 := Finset.card_erase_add_one hw_sdiff
    have h2 := Finset.card_sdiff_add_card_inter Finset.univ C.vertSet
    rw [Finset.univ_inter, Finset.card_univ, C.card_vertSet] at h2
    dsimp only [O] at h1 ⊢; omega
  have hO_pos : 0 < O.card := by omega
  by_cases hex_other : ∃ v ∈ O, v ≠ x ∧ v ≠ y
  · obtain ⟨v, hvO, hvx, hvy⟩ := hex_other
    have hvw : v ≠ w := (Finset.mem_erase.mp hvO).1
    have hv_nC : v ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hvO)).2
    have hnwv : ¬ G.Adj w v := fun hwv => by
      have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hm with rfl | hv'
      · exact hvx rfl
      · exact hvy (Finset.mem_singleton.mp hv')
    let Iv : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj v (C.verts i)
    have hv_N_sub : G.neighborFinset v ⊆ Iv.image C.verts := by
      intro z hz
      have hzv : G.Adj v z := (G.mem_neighborFinset v z).mp hz
      have hzw : z ≠ w := fun heq => hnwv (heq ▸ hzv.symm)
      have hzC : z ∈ C.vertSet := by
        by_contra hz_nC
        exact hO_indep v z hv_nC hz_nC hvw hzw hzv
      obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩, rfl⟩
    have hIv_ge : σ ≤ Iv.card := by
      have hc := (Finset.card_le_card hv_N_sub).trans Finset.card_image_le
      rw [G.card_neighborFinset_eq_degree] at hc
      have := hdeg_ge v hvw
      omega
    let succ_v : Finset α := Iv.image fun i =>
      C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩
    have hsucc_card : succ_v.card = Iv.card := by
      refine Finset.card_image_of_injOn fun i _ j _ heq => ?_
      have hval := congrArg Fin.val (C.inj heq)
      dsimp only at hval
      by_contra hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine mod_add_ne_mod_of_pos_lt_dn (i.val + 1) (j.val - i.val) C.len (by omega)
          (by have := j.isLt; omega) ?_
        rw [show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
        exact hval
      · refine mod_add_ne_mod_of_pos_lt_dn (j.val + 1) (i.val - j.val) C.len (by omega)
          (by have := i.isLt; omega) ?_
        rw [show j.val + 1 + (i.val - j.val) = i.val + 1 by omega]
        exact hval.symm
    let I := insert v succ_v
    have hv_ns : v ∉ succ_v := fun hm => by
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hm
      exact hv_nC (hi_eq ▸ C.mem_vertSet.mpr ⟨_, rfl⟩)
    have hw_nI : w ∉ I := fun hm => by
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact hvw rfl
      · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hs
        exact hC_av _ hi_eq
    have hI_ind : ∀ u₁ ∈ I, ∀ u₂ ∈ I, ¬ G.Adj u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      rcases Finset.mem_insert.mp hu₁ with rfl | hs₁ <;> rcases Finset.mem_insert.mp hu₂ with rfl | hs₂
      · exact G.loopless.irrefl _
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₂
        intro hadj'
        exact longest_cycle_no_consec_nbr C hC_av hC_max hv_nC hvw i ⟨(Finset.mem_filter.mp hi).2, hadj'⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
        intro hadj'
        exact longest_cycle_no_consec_nbr C hC_av hC_max hv_nC hvw i ⟨(Finset.mem_filter.mp hi).2, hadj'.symm⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs₂
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact longest_cycle_succ_indep C hC_av hC_max hv_nC hvw hij
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hI_le := no_indep_ge_sigma_add_one_of_deg_two G hG hσ hσ5 hcard_lo hcard_hi hw2 hw_nI hI_ind
    rw [Finset.card_insert_of_notMem hv_ns, hsucc_card] at hI_le
    omega
  · push Not at hex_other
    have hO_sub : O ⊆ {x, y} := fun z hz => by
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hex_other z hz hzx]
    have hO_le2 : O.card ≤ 2 := (Finset.card_le_card hO_sub).trans (Finset.card_le_two)
    by_cases hO1 : O.card = 1
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hO1
      have hz_mem : z ∈ O := by rw [hz_eq]; exact Finset.mem_singleton_self z
      have hzw : z ≠ w := (Finset.mem_erase.mp hz_mem).1
      have hz_nC : z ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz_mem)).2
      have hC_len2 : C.len + 2 = Fintype.card α := by omega
      have hzx_or_y := hO_sub hz_mem
      rcases Finset.mem_insert.mp hzx_or_y with rfl | hzy
      · have hy_inC : y ∈ C.vertSet := by
          by_contra hy_nC
          have hy_O : y ∈ O := Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_nC⟩⟩
          rw [hz_eq, Finset.mem_singleton] at hy_O
          exact hxy hy_O.symm
        obtain ⟨i₀, hi₀⟩ := C.mem_vertSet.mp hy_inC
        exact hnt (hamiltonian_of_cycle_missing_one_nbr C hC_av hz_nC hzw hC_len2 hwx.symm (hi₀ ▸ hwy))
      · have hzy_eq : z = y := Finset.mem_singleton.mp hzy
        have hy_nC : y ∉ C.vertSet := hzy_eq ▸ hz_nC
        have hx_inC : x ∈ C.vertSet := by
          by_contra hx_nC
          have hx_O : x ∈ O := Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_nC⟩⟩
          rw [hz_eq, Finset.mem_singleton] at hx_O
          exact hxy (hx_O.trans hzy_eq)
        obtain ⟨i₀, hi₀⟩ := C.mem_vertSet.mp hx_inC
        exact hnt (hamiltonian_of_cycle_missing_one_nbr C hC_av hy_nC hwy.ne.symm hC_len2 hwy.symm (hi₀ ▸ hwx))
    · have hO2 : O.card = 2 := by omega
      have hO_eq : O = {x, y} := Finset.eq_of_subset_of_card_le hO_sub (by rw [Finset.card_pair hxy]; omega)
      have hx_O : x ∈ O := by rw [hO_eq]; simp
      have hy_O : y ∈ O := by rw [hO_eq]; simp
      have hx_nC : x ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx_O)).2
      have hy_nC : y ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy_O)).2
      exact hO_indep x y hx_nC hy_nC hwx.ne.symm hwy.ne.symm hadj

/-- **Unconditional All-`σ ≥ 1` Degree-2 Elimination**:
No nontrivial `2`-connected non-traceable WOWII 189 graph contains a vertex of degree `2`. -/
theorem not_exists_deg_two_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    {w : α} (hw2 : G.degree w = 2) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hσ_pos : 1 ≤ σ := secondSmallestDegree_pos_of_connected G hG
  by_cases hσ1 : σ = 1
  · exact hnt (conjecture189_of_sigma_eq_one G hG hσ hσ1)
  by_cases hσ2 : σ = 2
  · exact hnt (conjecture189_of_sigma_eq_two G hG hσ hσ2)
  by_cases hσ3 : σ = 3
  · exact hnt (conjecture189_of_sigma_eq_three G hG hσ hσ3)
  by_cases hσ4 : σ = 4
  · exact hnt (conjecture189_of_sigma_eq_four_of_exists_deg_two G hG hσ hσ4 ⟨w, hw2⟩)
  have hσ5 : 5 ≤ σ := by omega
  have hcard_nbr : (G.neighborFinset w).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hw2]
  obtain ⟨x, y, hxy, hnbr⟩ := Finset.card_eq_two.mp hcard_nbr
  by_cases hadj : G.Adj x y
  · exact not_exists_deg_two_adj_of_not_traceable G hG h2c hσ hσ5 hnt hxy hnbr hadj
  · exact not_exists_deg_two_nonadj_of_not_traceable G hG h2c hσ hnt hxy hnbr hadj

/-- **Unconditional All-`σ ≥ 1` Minimum Degree Bound (`δ(G) ≥ 3`)**:
Every vertex in a nontrivial `2`-connected non-traceable WOWII 189 graph has degree at least `3`. -/
theorem minDeg_ge_three_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    (v : α) :
    3 ≤ G.degree v := by
  classical
  by_cases hle2 : Fintype.card α ≤ 2
  · exact absurd (conjecture189_of_card_le_two_sigma_add_three G hG hσ (by omega)) hnt
  have hcard3 : 3 ≤ Fintype.card α := by omega
  have hdeg_ge2 : 2 ≤ G.degree v := by
    have hpos : 0 < G.degree v := by
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hG v w
      cases p with
      | nil => exact absurd rfl hw.symm
      | cons hadj _ =>
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
    by_contra hlt
    have hdeg1 : G.degree v = 1 := by omega
    have hc1 : (G.neighborFinset v).card = 1 := by
      rw [G.card_neighborFinset_eq_degree, hdeg1]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (by rw [hu_eq]; simp)
    have hex_z : ∃ z : α, z ≠ u ∧ z ≠ v := by
      have hpos : 0 < (Finset.univ \ ({u, v} : Finset α)).card := by
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) ({u, v} : Finset α)
        have h2 := Finset.card_le_card (Finset.inter_subset_right : Finset.univ ∩ ({u, v} : Finset α) ⊆ {u, v})
        have h3 := Finset.card_le_two (a := u) (b := v)
        rw [Finset.card_univ] at h1
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzn := (Finset.mem_sdiff.mp hz).2
      exact ⟨z, fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩
    obtain ⟨z, hzu, hzv⟩ := hex_z
    obtain ⟨q⟩ := (h2c u) ⟨v, hvu.ne⟩ ⟨z, hzu⟩
    cases q with
    | nil => exact absurd rfl hzv
    | @cons _ m _ hvm _ =>
        have hvm_G : G.Adj v m.val := hvm
        have hm_u : m.val = u := by
          have hm : m.val ∈ G.neighborFinset v := (G.mem_neighborFinset v m.val).mpr hvm_G
          rw [hu_eq, Finset.mem_singleton] at hm
          exact hm
        exact m.property hm_u
  by_contra hlt3
  have hv2 : G.degree v = 2 := by omega
  exact not_exists_deg_two_of_not_traceable G hG h2c hσ hnt hv2

end DegTwoElim

end Wowii189
