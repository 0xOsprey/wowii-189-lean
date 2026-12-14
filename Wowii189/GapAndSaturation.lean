module

public import Wowii189.LongestPathBounds
public import Wowii189.SingletonComp
public import Wowii189.ComponentBounds
public import Wowii189.SecondNeighborhood

/-!
# Gap Counting and Tight-Saturation Bounds for All $\sigma \ge 4$

Proves universal structural theorems on longest paths across all $\sigma(G) \ge 4$ on branch
`feat/full-resolution`:

1. **Generalized Closed-Neighborhood-Plus-Shared & High-Degree Edges in `H` (Section 1)**:
   - `card_closedNbhdAttach_add_shared_add_compN2_le_sigma`: for $w \in H$,
     $|\text{closedNbhdAttach } w| + |\text{shared}(w)| + |N_2(w) \cap H| \le \sigma(G)$.
   - `closedNbhdAttach_subset_attachSet` and `closedNbhdAttach_eq_attachSet_of_univ`.
   - `exists_adj_high_deg_in_complComp`: every component $H$ with $|H| \ge 3$ ($\sigma \ge 2$)
     contains an edge $u \sim v$ with $\deg(u), \deg(v) \ge \sigma(G)$.
2. **Universal Interval-Gap Lemma & Stride-2 Path Length Lower Bounds (Section 2)**:
   - `exists_gap_in_interval_of_no_stride_two`: discrete interval gap lemma under no
     stride-2 cross condition.
   - `longestPath_length_ge_endpoints_add_attach_sub_one`: for Branch 1 ($|H| \ge 2$, $|A| \ge 2$),
     $\deg(a) + \deg(b) + |N_P(H)| - 1 \le L$.
   - `longestPath_length_ge_endpoints_add_deg_sub_one_of_universal_missed`: for Branch 2
     ($\deg(w) \ge 2$), $\deg(a) + \deg(b) + \deg(w) - 1 \le L$.
   - `longestPath_length_ge_seven_halves_sigma_of_two_mul_deg_eq_sigma`: when $2\deg(w) = \sigma$
     and $\deg(a), \deg(b) \ge \sigma$, $3\sigma + \deg(w) - 1 \le L$, $7\sigma - 2 \le 2L$, and
     $7\sigma + 2 \le 2|V(G)|$.
3. **Universal Tight-Component Saturation for $2|H| = \sigma + 2$ (Section 3)**:
   - `tight_complComp_bounds_of_two_mul_card_eq_sigma_add_two`: forces an adjacent pair
     $u \sim v$ in $H$ with $|N_2(u)| = \sigma$, $\operatorname{ecc}(u) \le 3$,
     $N_P(H) = N_P(u) \cup N_P(v)$, $L \ge 3\sigma$, and $2|V(G)| \ge 7\sigma + 4$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section GapAndSaturation

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_bounds {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

/-! ## Section 1: Generalized Closed-Neighborhood-Plus-Shared Bound & High-Degree Edges in `H` -/

lemma closedNbhdAttach_subset_attachSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {H : Finset α} {w : α} (hw : w ∈ H) :
    closedNbhdAttach G p H w ⊆ attachSet G p H := by
  intro x hx
  obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx
  rcases hdisj with hwx | ⟨w', hw'H, _, hw'x⟩
  · exact mem_attachSet.mpr ⟨hx_supp, w, hw, hwx⟩
  · exact mem_attachSet.mpr ⟨hx_supp, w', hw'H, hw'x⟩

lemma closedNbhdAttach_eq_attachSet_of_univ {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {H : Finset α} {w : α} (hw : w ∈ H)
    (huniv : ∀ z ∈ H, z ≠ w → G.Adj w z) :
    closedNbhdAttach G p H w = attachSet G p H := by
  refine Finset.Subset.antisymm (closedNbhdAttach_subset_attachSet hw) ?_
  intro x hx
  obtain ⟨hx_supp, z, hzH, hzx⟩ := mem_attachSet.mp hx
  refine mem_closedNbhdAttach.mpr ⟨hx_supp, ?_⟩
  by_cases hzw : z = w
  · exact Or.inl (hzw ▸ hzx)
  · exact Or.inr ⟨z, hzH, huniv z hzH hzw, hzx⟩

/-- **Generalized Closed-Neighborhood-Plus-Shared Bound**: for any `w ∈ complComp G p w₀` on a
longest path `p`,
`|closedNbhdAttach G p H w| + |shared(w)| + |compN2 G H w| ≤ σ(G)`,
where `shared(w) = (pathNbrs G p w).filter (fun x => ∃ w' ∈ H, G.Adj w w' ∧ G.Adj w' x)`. -/
theorem card_closedNbhdAttach_add_shared_add_compN2_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) :
    (closedNbhdAttach G p (complComp G p w₀) w).card +
      ((pathNbrs G p w).filter fun x =>
        ∃ w' ∈ complComp G p w₀, G.Adj w w' ∧ G.Adj w' x).card +
      (compN2 G (complComp G p w₀) w).card ≤ secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let shared := (pathNbrs G p w).filter fun x => ∃ w' ∈ H, G.Adj w w' ∧ G.Adj w' x
  have hw_nmem : w ∉ p.support := complComp_disjoint_support hw
  by_cases hne : (pathNbrs G p w).Nonempty
  · let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
    let I_sh := I.filter fun i => ∃ w' ∈ H, G.Adj w w' ∧ G.Adj w' (p.getVert i)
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
    have hIsh_card : I_sh.card = shared.card := by
      refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
      · intro i hi
        have hm := Finset.mem_filter.mp hi
        have hi_supp : p.getVert i ∈ p.support := Walk.getVert_mem_support p _
        exact Finset.mem_filter.mpr
          ⟨mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hm.1).2, hi_supp⟩, hm.2⟩
      · intro i hi j hj heq
        have hiI := (Finset.mem_filter.mp hi).1
        have hjI := (Finset.mem_filter.mp hj).1
        have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiI).1)
        have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjI).1)
        exact getVert_inj_of_isPath hp hi_le hj_le heq
      · intro x hx
        have hxm := Finset.mem_filter.mp hx
        obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hxm.1
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwx⟩,
           hi_eq ▸ hxm.2⟩, hi_eq⟩
    let B_left := I.image fun i => p.getVert (i - 1)
    let B_right := I_sh.image fun i => p.getVert (i + 1)
    let A_only := closedNbhdAttach G p H w \ pathNbrs G p w
    let C := compN2 G H w
    have hB_left_card : B_left.card = I.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i hi
      have hj_b := hI_bounds j hj
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hB_right_card : B_right.card = I_sh.card := by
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
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem
          (by omega : i - 1 < p.length) hadj
        rw [show i - 1 + 1 = i by omega] at hbad
        exact hbad hwi
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        exact h1.symm
      have hnatt : p.getVert (i - 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, u, hu_H, hu_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw hu_H
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
          (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hu_adj
        rw [show i - 1 + 1 = i by omega] at hbad
        exact hbad hwi
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxw, hnadj, p.getVert i, hwi, hpath_edge⟩, hx_supp, hnatt⟩
    have hB_right_sub : B_right ⊆
        (secondNeighbors G w).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiIsh, rfl⟩ := Finset.mem_image.mp hx
      have hiI := (Finset.mem_filter.mp hiIsh).1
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
      obtain ⟨i, hiIsh, hi_eq⟩ := Finset.mem_image.mp hxR
      have hiI := (Finset.mem_filter.mp hiIsh).1
      have hj_b := hI_bounds j hjI
      have hi_b := hI_bounds i hiI
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
      have hj_eq_i2 : j = i + 2 := by omega
      obtain ⟨w', hw'H, hww', hw'i⟩ := (Finset.mem_filter.mp hiIsh).2
      have hwj : G.Adj w (p.getVert (i + 2)) := hj_eq_i2 ▸ (Finset.mem_filter.mp hjI).2
      exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen (complComp_disjoint_support hw'H)
        hw_nmem hww'.symm (by omega) hw'i hwj
    have hA_sub : A_only ⊆ secondNeighbors G w := by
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
    have hBLA_disj : Disjoint B_left A_only := by
      rw [Finset.disjoint_left]
      intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_left_sub hxB)).2.2
      exact hnatt (closedNbhdAttach_subset_attachSet hw (Finset.mem_sdiff.mp hxA).1)
    have hBRA_disj : Disjoint B_right A_only := by
      rw [Finset.disjoint_left]
      intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_right_sub hxB)).2.2
      exact hnatt (closedNbhdAttach_subset_attachSet hw (Finset.mem_sdiff.mp hxA).1)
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
      have hx_supp := (mem_closedNbhdAttach.mp (Finset.mem_sdiff.mp hxA).1).1
      exact complComp_disjoint_support (mem_compN2.mp hxC).2 hx_supp
    have hsub_tot : B_left ∪ (B_right ∪ (A_only ∪ C)) ⊆ secondNeighbors G w :=
      Finset.union_subset (hB_left_sub.trans (Finset.filter_subset _ _))
        (Finset.union_subset (hB_right_sub.trans (Finset.filter_subset _ _))
          (Finset.union_subset hA_sub hC_sub))
    have hc_tot := (Finset.card_le_card hsub_tot).trans (card_secondNeighbors_le_sigma G h hσ w)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hBLR_disj, Finset.disjoint_union_right.mpr ⟨hBLA_disj, hBLC_disj⟩⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hBRA_disj, hBRC_disj⟩),
        Finset.card_union_of_disjoint hAC_disj] at hc_tot
    have hP_sub_cl : pathNbrs G p w ⊆ closedNbhdAttach G p H w := fun x hx => by
      obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hx
      exact mem_closedNbhdAttach.mpr ⟨hx_supp, Or.inl hwx⟩
    have hcl_split : (pathNbrs G p w).card + A_only.card = (closedNbhdAttach G p H w).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hP_sub_cl
    dsimp only [H, C, shared] at hc_tot hcl_split hIsh_card ⊢
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP0 : (pathNbrs G p w).card = 0 := by simp [hne]
    have hsh0 : shared.card = 0 := by
      have hsub : shared ⊆ pathNbrs G p w := Finset.filter_subset _ _
      have hc := Finset.card_le_card hsub
      omega
    have hA_sub : closedNbhdAttach G p H w ⊆ secondNeighbors G w := by
      intro x hx
      obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx
      have hxw : x ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj w x := fun hadj => by
        have hm : x ∈ pathNbrs G p w := mem_pathNbrs.mpr ⟨hadj, hx_supp⟩
        rw [hne] at hm; simp at hm
      rcases hdisj with hadj | ⟨w', _, hww', hw'x⟩
      · exact absurd hadj hnadj
      · exact mem_secondNeighbors.mpr ⟨hxw, hnadj, w', hww', hw'x⟩
    have hC_sub : compN2 G H w ⊆ secondNeighbors G w := Finset.filter_subset _ _
    have hdisj : Disjoint (closedNbhdAttach G p H w) (compN2 G H w) := by
      rw [Finset.disjoint_left]
      intro x hxCl hxC
      exact complComp_disjoint_support (mem_compN2.mp hxC).2 (mem_closedNbhdAttach.mp hxCl).1
    have hsub := Finset.union_subset hA_sub hC_sub
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    dsimp only [H, shared] at hc hsh0 ⊢
    omega

/-- In any connected WOWII 189 graph with `σ(G) ≥ 2`, every longest-path complement component
`H` of size `≥ 3` contains at least one edge `u ~ v` between two vertices of degree `≥ σ(G)`. -/
theorem exists_adj_high_deg_in_complComp [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : 2 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (_hw₀ : w₀ ∉ p.support)
    (hH3 : 3 ≤ (complComp G p w₀).card) :
    ∃ u ∈ complComp G p w₀, ∃ v ∈ complComp G p w₀,
      G.Adj u v ∧ secondSmallestDegree G ≤ G.degree u ∧ secondSmallestDegree G ≤ G.degree v := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  let H_high := H.filter fun z => σ ≤ G.degree z
  let H_low := H \ H_high
  have hlow_sub : H_low ⊆ Finset.univ.filter fun z : α => G.degree z < σ := by
    intro z hz
    have hnot : ¬ σ ≤ G.degree z := fun hge =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hge⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hnot⟩
  have hlow_card : H_low.card ≤ 1 := (Finset.card_le_card hlow_sub).trans (card_degree_lt_sigma_le_one G)
  have hsplit : H_high.card + H_low.card = H.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hhigh_ge2 : 2 ≤ H_high.card := by dsimp only [H] at hsplit; omega
  by_contra hnone
  push Not at hnone
  obtain ⟨u, hu_high, v, hv_high, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < H_high.card)
  have huH : u ∈ H := (Finset.mem_filter.mp hu_high).1
  have hvH : v ∈ H := (Finset.mem_filter.mp hv_high).1
  have hu_deg : σ ≤ G.degree u := (Finset.mem_filter.mp hu_high).2
  have hv_deg : σ ≤ G.degree v := (Finset.mem_filter.mp hv_high).2
  have hn_high : ∀ z ∈ H_high, ∀ z' ∈ H_high, ¬ G.Adj z z' := fun z hz z' hz' hadj =>
    Nat.not_le_of_lt
      (hnone z (Finset.mem_filter.mp hz).1 z' (Finset.mem_filter.mp hz').1 hadj
        (Finset.mem_filter.mp hz).2)
      (Finset.mem_filter.mp hz').2
  obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hvH
  have hwalk_len2 : ∃ x y : α, G.Adj u x ∧ G.Adj x y ∧ x ∈ H ∧ y ∈ H ∧ y ≠ u := by
    match q, hq_path, hq_disj with
    | .nil, _, _ => exact absurd rfl huv
    | .cons hux .nil, _, _ => exact absurd hux (hn_high u hu_high v hv_high)
    | .cons (v := x) hux (.cons (v := y) hxy q'), hqp, hqd =>
        have hx_np : x ∉ p.support := hqd x (List.mem_cons_of_mem u (Walk.start_mem_support _))
        have hy_np : y ∉ p.support :=
          hqd y (List.mem_cons_of_mem u (List.mem_cons_of_mem x (Walk.start_mem_support _)))
        have hxH : x ∈ H := complComp_adj_mem huH hx_np hux
        have hyH : y ∈ H := complComp_adj_mem hxH hy_np hxy
        have hnd := hqp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        have hyu : y ≠ u := fun heq => hnd.1 (heq ▸ List.mem_cons_of_mem x (Walk.start_mem_support q'))
        exact ⟨x, y, hux, hxy, hxH, hyH, hyu⟩
  obtain ⟨x, y, hux, hxy, hxH, hyH, hyu⟩ := hwalk_len2
  have hx_nhigh : x ∉ H_high := fun hx => hn_high u hu_high x hx hux
  have hx_low : x ∈ H_low := Finset.mem_sdiff.mpr ⟨hxH, hx_nhigh⟩
  have hlow_eq1 : H_low.card = 1 := by
    have hpos : 1 ≤ H_low.card := Finset.card_pos.mpr ⟨x, hx_low⟩
    omega
  have hlow_eq : H_low = {x} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hlow_eq1
    have hxz : x = z := Finset.mem_singleton.mp (hz ▸ hx_low)
    exact hz.trans (congrArg _ hxz.symm)
  have hy_nlow : y ∉ H_low := by
    rw [hlow_eq, Finset.mem_singleton]
    exact hxy.ne.symm
  have hy_high : y ∈ H_high := by
    by_contra hny
    exact hy_nlow (Finset.mem_sdiff.mpr ⟨hyH, hny⟩)
  have hnu_y : ¬ G.Adj u y := hn_high u hu_high y hy_high
  have hy_N2 : y ∈ compN2 G H u :=
    mem_compN2.mpr ⟨mem_secondNeighbors.mpr ⟨hyu, hnu_y, x, hux, hxy⟩, hyH⟩
  have hN2_pos : 1 ≤ (compN2 G H u).card := Finset.card_pos.mpr ⟨y, hy_N2⟩
  have hNH_sub : (G.neighborFinset u).filter (fun z => z ∈ H) ⊆ {x} := by
    intro z hz
    have hzm := Finset.mem_filter.mp hz
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzm.1
    have hz_nhigh : z ∉ H_high := fun hz_h => hn_high u hu_high z hz_h huz
    rw [← hlow_eq]
    exact Finset.mem_sdiff.mpr ⟨hzm.2, hz_nhigh⟩
  have hNH_le : ((G.neighborFinset u).filter fun z => z ∈ H).card ≤ 1 := by
    have hc := Finset.card_le_card hNH_sub
    simpa using hc
  have hdeg_split := complComp_deg_eq_add_pathNbrs huH
  have hP_ge : σ - 1 ≤ (pathNbrs G p u).card := by dsimp only [H] at hNH_le; omega
  have hP_ne : (pathNbrs G p u).Nonempty := Finset.card_pos.mp (by omega)
  have hbound := card_attach_closedNbhd_add_compN2_le_sigma_sub_one G h hσ hmax hp hlen huH hP_ne
  have hP_sub_cl : pathNbrs G p u ⊆ closedNbhdAttach G p H u := fun z hz => by
    obtain ⟨huz, hz_supp⟩ := mem_pathNbrs.mp hz
    exact mem_closedNbhdAttach.mpr ⟨hz_supp, Or.inl huz⟩
  have hP_le_cl : (pathNbrs G p u).card ≤ (closedNbhdAttach G p H u).card :=
    Finset.card_le_card hP_sub_cl
  dsimp only [H] at hP_le_cl hN2_pos
  dsimp only [σ] at hP_ge hbound
  omega

/-! ## Section 2: Universal Interval-Gap Lemma & Stride-2 Path Length Lower Bounds -/

omit [Fintype α] in
/-- **Discrete Interval-Gap Lemma**: if `l ≤ r < L`, `l ∉ S_a`, `r ∉ S_b`, and no stride-2
cross `k ∈ S_b ∧ k + 1 ∈ S_a` exists, then `[l, r]` contains an index `m ∉ S_a ∪ S_b`. -/
theorem exists_gap_in_interval_of_no_stride_two
    {L : ℕ} {S_a S_b : Finset ℕ}
    (hnc2 : ∀ k, k + 1 < L → ¬ (k ∈ S_b ∧ k + 1 ∈ S_a)) :
    ∀ d l r : ℕ, r - l = d → l ≤ r → r < L → l ∉ S_a → r ∉ S_b →
      ∃ m : ℕ, l ≤ m ∧ m ≤ r ∧ m ∉ S_a ∪ S_b
  | 0, l, r, hd, hlr, _, hl, hr => by
      have heq : l = r := by omega
      subst heq
      exact ⟨l, le_rfl, le_rfl, fun hm => (Finset.mem_union.mp hm).elim hl hr⟩
  | d + 1, l, r, hd, hlr, hrL, hl, hr => by
      by_cases hlB : l ∈ S_b
      · have hl1_nA : l + 1 ∉ S_a := fun hl1A => hnc2 l (by omega) ⟨hlB, hl1A⟩
        obtain ⟨m, hm1, hm2, hm_out⟩ :=
          exists_gap_in_interval_of_no_stride_two hnc2 d (l + 1) r (by omega) (by omega) hrL hl1_nA hr
        exact ⟨m, by omega, hm2, hm_out⟩
      · exact ⟨l, le_rfl, hlr, fun hm => (Finset.mem_union.mp hm).elim hl hlB⟩

omit [Fintype α] in
private lemma exists_gaps_set_ind :
    ∀ (k : ℕ) {L : ℕ} {S_a S_b : Finset ℕ}
      (_hnc2 : ∀ t, t + 1 < L → ¬ (t ∈ S_b ∧ t + 1 ∈ S_a))
      (step : ℕ) (_hstep : 2 ≤ step ∧ step ≤ 3) (I : Finset ℕ),
      I.card = k →
      (∀ i ∈ I, 1 ≤ i ∧ i + 1 < L) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → i + step ≤ j) →
      (∀ i ∈ I, i + 1 ∉ S_a) →
      (∀ i ∈ I, i - 1 ∉ S_b) →
      (∀ i ∈ I, 2 ≤ i → i - 2 ∉ S_b) →
      ∃ G : Finset ℕ,
        G.card = k - 1 ∧
        G ⊆ Finset.range L ∧
        Disjoint G (S_a ∪ S_b) ∧
        (∀ hI : I.Nonempty, ∀ g ∈ G, I.min' hI + 1 ≤ g ∧ g + (step - 1) ≤ I.max' hI) ∧
        (step = 3 → ∀ g ∈ G, ∀ z ∈ I, g ≠ z ∧ g ≠ z - 1)
  | 0, L, S_a, S_b, _, step, _, I, hcard, _, _, _, _, _ => by
      refine ⟨∅, by simp, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_, ?_⟩
      · intro hI g hg; simp at hg
      · intro _ g hg; simp at hg
  | 1, L, S_a, S_b, _, step, _, I, hcard, _, _, _, _, _ => by
      refine ⟨∅, by simp, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_, ?_⟩
      · intro hI g hg; simp at hg
      · intro _ g hg; simp at hg
  | k + 2, L, S_a, S_b, hnc2, step, hstep, I, hcard, hIb, hIgap, hnA, hnB1, hnB2 => by
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      let x := I.min' hI_ne
      have hxI : x ∈ I := Finset.min'_mem I hI_ne
      let I' := I.erase x
      have hI'_card : I'.card = k + 1 := by
        rw [Finset.card_erase_of_mem hxI, hcard]; omega
      have hI'_ne : I'.Nonempty := Finset.card_pos.mp (by omega)
      let y := I'.min' hI'_ne
      have hyI' : y ∈ I' := Finset.min'_mem I' hI'_ne
      have hyx : y ≠ x := (Finset.mem_erase.mp hyI').1
      have hyI : y ∈ I := (Finset.mem_erase.mp hyI').2
      have hxy_lt : x < y := by
        have hle : x ≤ y := Finset.min'_le I y hyI
        omega
      have hxy_step : x + step ≤ y := hIgap x hxI y hyI hxy_lt
      have hxb := hIb x hxI
      have hyb := hIb y hyI
      have hm_ex : ∃ m : ℕ, x + 1 ≤ m ∧ m + (step - 1) ≤ y ∧ m ∉ S_a ∪ S_b := by
        by_cases hy2 : y = x + 2
        · have hmA : x + 1 ∉ S_a := hnA x hxI
          have hmB : x + 1 ∉ S_b := by
            have := hnB1 y hyI
            rwa [hy2, show x + 2 - 1 = x + 1 by omega] at this
          have hstep2 : step = 2 := by omega
          exact ⟨x + 1, le_rfl, by omega, fun hm => (Finset.mem_union.mp hm).elim hmA hmB⟩
        · have hy3 : x + 3 ≤ y := by omega
          have hy2_ge : 2 ≤ y := by omega
          have hl : x + 1 ∉ S_a := hnA x hxI
          have hr : y - 2 ∉ S_b := hnB2 y hyI hy2_ge
          obtain ⟨m, hm1, hm2, hm_out⟩ := exists_gap_in_interval_of_no_stride_two hnc2
            ((y - 2) - (x + 1)) (x + 1) (y - 2) rfl (by omega) (by omega) hl hr
          exact ⟨m, hm1, by omega, hm_out⟩
      obtain ⟨m, hm_low, hm_high, hm_out⟩ := hm_ex
      obtain ⟨G', hG'_card, hG'_sub, hG'_disj, hG'_bnd, hG'_st3⟩ :=
        exists_gaps_set_ind (k + 1) hnc2 step hstep I' hI'_card
          (fun i hi => hIb i (Finset.erase_subset _ _ hi))
          (fun i hi j hj hij => hIgap i (Finset.erase_subset _ _ hi) j (Finset.erase_subset _ _ hj) hij)
          (fun i hi => hnA i (Finset.erase_subset _ _ hi))
          (fun i hi => hnB1 i (Finset.erase_subset _ _ hi))
          (fun i hi => hnB2 i (Finset.erase_subset _ _ hi))
      have hm_lt_G' : ∀ g' ∈ G', m < g' := fun g' hg' => by
        have hb := hG'_bnd hI'_ne g' hg'
        omega
      have hm_nmem : m ∉ G' := fun hm => (hm_lt_G' m hm).ne rfl
      refine ⟨insert m G', ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hm_nmem, hG'_card]; omega
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact Finset.mem_range.mpr (by omega)
        · exact hG'_sub hg'
      · rw [Finset.disjoint_insert_left]
        exact ⟨hm_out, hG'_disj⟩
      · intro hI0 g hg
        have hmin_eq : I.min' hI0 = x := rfl
        have hy_le_max : y ≤ I.max' hI0 := Finset.le_max' I y hyI
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact ⟨hm_low, by omega⟩
        · have hb' := hG'_bnd hI'_ne g hg'
          have hmax'_le : I'.max' hI'_ne ≤ I.max' hI0 :=
            Finset.le_max' I _ (Finset.erase_subset _ _ (Finset.max'_mem I' hI'_ne))
          exact ⟨by omega, by omega⟩
      · intro hst3 g hg z hz
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · rcases eq_or_ne z x with rfl | hzx
          · omega
          · have hzI' : z ∈ I' := Finset.mem_erase.mpr ⟨hzx, hz⟩
            have hyz : y ≤ z := Finset.min'_le I' z hzI'
            omega
        · rcases eq_or_ne z x with rfl | hzx
          · have hb' := hG'_bnd hI'_ne g hg'
            omega
          · exact hG'_st3 hst3 g hg' z (Finset.mem_erase.mpr ⟨hzx, hz⟩)

private lemma card_endpoints_add_gaps_of_stride_two
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L) (hu₀ : u₀ ∉ p.support)
    (hnc2 : ∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)))
    (I : Finset ℕ)
    (hIb : ∀ i ∈ I, 1 ≤ i ∧ i + 1 < L)
    (hIgap : ∀ i ∈ I, ∀ j ∈ I, i < j → i + 2 ≤ j)
    (hnA : ∀ i ∈ I, ¬ G.Adj a (p.getVert (i + 2)))
    (hnB1 : ∀ i ∈ I, ¬ G.Adj b (p.getVert (i - 1)))
    (hnB2 : ∀ i ∈ I, 2 ≤ i → ¬ G.Adj b (p.getVert (i - 2))) :
    G.degree a + G.degree b + (I.card - 1) ≤ L := by
  classical
  let S_a : Finset ℕ := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let S_b : Finset ℕ := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  have hSa_card : S_a.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hnx hax.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hm0 : m ≠ 0 := by
        intro h0; subst h0
        rw [Walk.getVert_zero] at hm_eq
        exact hax.ne hm_eq
      refine ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [show m - 1 + 1 = m by omega, hm_eq]; exact hax
      · rw [show m - 1 + 1 = m by omega]; exact hm_eq
  have hSb_card : S_b.card = G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert j) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_end_of_not_mem hmax hp hlen hnx hbx.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hmL : m ≠ L := by
        intro hL; subst hL
        rw [← hlen, Walk.getVert_length] at hm_eq
        exact hbx.ne hm_eq
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_eq ▸ hbx⟩, hm_eq⟩
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hu₀
  have hSaSb_disj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    exact hnc.2 j hj_lt ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
  have hS_nc2 : ∀ t, t + 1 < L → ¬ (t ∈ S_b ∧ t + 1 ∈ S_a) := by
    intro t ht ⟨htB, htA⟩
    have hbt : G.Adj b (p.getVert t) := (Finset.mem_filter.mp htB).2
    have hat : G.Adj a (p.getVert (t + 2)) := by
      have h := (Finset.mem_filter.mp htA).2
      rwa [show t + 1 + 1 = t + 2 by omega] at h
    exact hnc2 t (by omega) ⟨hat, hbt⟩
  have hnSa : ∀ i ∈ I, i + 1 ∉ S_a := fun i hi hm => by
    have hadj := (Finset.mem_filter.mp hm).2
    rw [show i + 1 + 1 = i + 2 by omega] at hadj
    exact hnA i hi hadj
  have hnSb1 : ∀ i ∈ I, i - 1 ∉ S_b := fun i hi hm =>
    hnB1 i hi (Finset.mem_filter.mp hm).2
  have hnSb2 : ∀ i ∈ I, 2 ≤ i → i - 2 ∉ S_b := fun i hi hi2 hm =>
    hnB2 i hi hi2 (Finset.mem_filter.mp hm).2
  obtain ⟨Gap, hGap_card, hGap_sub, hGap_disj, _, _⟩ :=
    exists_gaps_set_ind I.card hS_nc2 2 ⟨le_rfl, by omega⟩ I rfl hIb hIgap hnSa hnSb1 hnSb2
  have htot_sub : Gap ∪ (S_a ∪ S_b) ⊆ Finset.range L :=
    Finset.union_subset hGap_sub (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hc := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hGap_disj, Finset.card_union_of_disjoint hSaSb_disj,
    hGap_card, hSa_card, hSb_card, Finset.card_range] at hc
  omega

/-- **Universal Branch 1 Path-Length Lower Bound**:
If `H = complComp G p w₀` satisfies `2 ≤ |H|` and `2 ≤ |attachSet G p H|`, then
`deg(a) + deg(b) + (|attachSet G p H| - 1) ≤ L`. -/
theorem longestPath_length_ge_endpoints_add_attach_sub_one
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH2 : 2 ≤ (complComp G p w₀).card)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card) :
    G.degree a + G.degree b + ((attachSet G p (complComp G p w₀)).card - 1) ≤ L := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let I_A : Finset ℕ := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A
  have hIA_card : I_A.card = A.card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj' : j ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro x hxA
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hxA).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hxA⟩, hi_eq⟩
  have hI_edge : ∀ i ∈ I_A, ∃ u v : α, u ∈ H ∧ v ∉ p.support ∧ G.Adj u v ∧
      G.Adj u (p.getVert i) ∧ i ≤ L := by
    intro i hi
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    obtain ⟨v', hv'H, hv'_ne⟩ := Finset.exists_mem_ne (by dsimp only [H]; omega : 1 < H.card) u
    obtain ⟨q₀, _, hq₀_disj⟩ := exists_disjoint_path_of_mem_complComp huH hv'H
    obtain ⟨v, huv, hv_np⟩ : ∃ v : α, G.Adj u v ∧ v ∉ p.support := by
      cases q₀ with
      | nil => exact absurd rfl hv'_ne.symm
      | @cons _ v _ huv q₁ =>
          exact ⟨v, huv, hq₀_disj v (List.mem_cons_of_mem u q₁.start_mem_support)⟩
    exact ⟨u, v, huH, hv_np, huv, hui, hi_le⟩
  have hIb : ∀ i ∈ I_A, 1 ≤ i ∧ i + 1 < L := by
    intro i hi
    obtain ⟨u, v, huH, hv_np, huv, hui, hi_le⟩ := hI_edge i hi
    have hb := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen
      (complComp_disjoint_support huH) hv_np huv (by omega) hui
    omega
  have hIgap : ∀ i ∈ I_A, ∀ j ∈ I_A, i < j → i + 2 ≤ j := by
    intro i hi j hj hij
    obtain ⟨u, _, huH, _, _, hui, _⟩ := hI_edge i hi
    obtain ⟨v, _, hvH, _, _, hvj, _⟩ := hI_edge j hj
    have hbi := hIb i hi
    have hbj := hIb j hj
    by_contra hlt
    have hjeq : j = i + 1 := by omega
    subst hjeq
    obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hvH
    exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
      (by omega : i < p.length) hui hvj
  have hnA : ∀ i ∈ I_A, ¬ G.Adj a (p.getVert (i + 2)) := by
    intro i hi
    obtain ⟨u, v, huH, hv_np, huv, hui, hi_le⟩ := hI_edge i hi
    have hbi := hIb i hi
    let q_uv : G.Walk u v := Walk.cons huv .nil
    have hq_path : q_uv.IsPath := Walk.IsPath.cons Walk.IsPath.nil (fun hm => huv.ne (by simpa using hm))
    have hq_disj : ∀ z ∈ q_uv.support, z ∉ p.support := fun z hz => by
      rcases (by simpa [q_uv] using hz : z = u ∨ z = v) with rfl | rfl
      · exact complComp_disjoint_support huH
      · exact hv_np
    exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_path hq_disj
      (by omega : 1 ≤ 2) (by simp [q_uv]) (by omega : i + 2 ≤ L) hui
  have hnB1 : ∀ i ∈ I_A, ¬ G.Adj b (p.getVert (i - 1)) := by
    intro i hi
    obtain ⟨u, _, huH, _, _, hui, hi_le⟩ := hI_edge i hi
    have hbi := hIb i hi
    exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen (complComp_disjoint_support huH)
      hbi.1 (by omega : i ≤ p.length) hui
  have hnB2 : ∀ i ∈ I_A, 2 ≤ i → ¬ G.Adj b (p.getVert (i - 2)) := by
    intro i hi hi2
    obtain ⟨u, v, huH, hv_np, huv, hui, hi_le⟩ := hI_edge i hi
    let q_uv : G.Walk u v := Walk.cons huv .nil
    have hq_path : q_uv.IsPath := Walk.IsPath.cons Walk.IsPath.nil (fun hm => huv.ne (by simpa using hm))
    have hq_disj : ∀ z ∈ q_uv.support, z ∉ p.support := fun z hz => by
      rcases (by simpa [q_uv] using hz : z = u ∨ z = v) with rfl | rfl
      · exact complComp_disjoint_support huH
      · exact hv_np
    exact not_adj_end_sub_of_disjoint_path hmax hp hlen hq_path hq_disj
      (by omega : 1 ≤ 2) (by simp [q_uv]) hi2 hi_le hui
  have hnc2 : ∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)) :=
    fun k hk => not_cycle_cross_stride_two_of_complComp_card_ge_two hmax hp hlen hw₀ hH2 hA2 hk
  have hres := card_endpoints_add_gaps_of_stride_two h hmax hp hlen hw₀ hnc2 I_A hIb hIgap hnA hnB1 hnB2
  rwa [hIA_card] at hres

/-- **Universal Branch 2 Path-Length Lower Bound**:
If `w` misses every path of maximum length `L`, has all its neighbors on `p`, and `deg(w) ≥ 2`,
then `deg(a) + deg(b) + (deg(w) - 1) ≤ L`. -/
theorem longestPath_length_ge_endpoints_add_deg_sub_one_of_universal_missed
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    (hdw : 2 ≤ G.degree w) :
    G.degree a + G.degree b + (G.degree w - 1) ≤ L := by
  classical
  let I : Finset ℕ := (Finset.range (L + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj' : j ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hw_nbrs v hwv)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have hIb_strict : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := by
    intro i hi
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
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
  have hIb : ∀ i ∈ I, 1 ≤ i ∧ i + 1 < L := fun i hi => by
    have := hIb_strict i hi; omega
  have hIgap : ∀ i ∈ I, ∀ j ∈ I, i < j → i + 2 ≤ j := fun i hi j hj hij => by
    by_contra hlt
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    have hbi := hIb i hi
    exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hnA : ∀ i ∈ I, ¬ G.Adj a (p.getVert (i + 2)) := fun i hi =>
    not_adj_start_add_two_of_universal_missed hp hlen hw hw_all (hIb_strict i hi).2
      (Finset.mem_filter.mp hi).2
  have hnB1 : ∀ i ∈ I, ¬ G.Adj b (p.getVert (i - 1)) := fun i hi =>
    longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (hIb i hi).1
      (by have := hIb_strict i hi; omega : i ≤ p.length) (Finset.mem_filter.mp hi).2
  have hnB2 : ∀ i ∈ I, 2 ≤ i → ¬ G.Adj b (p.getVert (i - 2)) := fun i hi hi2 =>
    not_adj_end_sub_two_of_universal_missed hp hlen hw hw_all hi2
      (by have := hIb_strict i hi; omega) (Finset.mem_filter.mp hi).2
  have hnc2 : ∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)) :=
    fun k hk => not_cycle_cross_stride_two_of_universal_missed hmax hp hlen hw hw_nbrs hw_all hdw hk
  have hres := card_endpoints_add_gaps_of_stride_two h hmax hp hlen hw hnc2 I hIb hIgap hnA hnB1 hnB2
  rwa [hI_card] at hres

/-- **Tight Branch 2 `3.5σ` Lower Bound**: when `2 * deg(w) = σ(G)` (`deg(w) ≥ 2`), `w` misses
every path of maximum length `L`, and both endpoints `a, b` of `p` have degree `≥ σ(G)`:
`3 * σ + deg(w) - 1 ≤ L`, `7 * σ - 2 ≤ 2 * L`, and `7 * σ + 2 ≤ 2 * |V(G)|`. -/
theorem longestPath_length_ge_seven_halves_sigma_of_two_mul_deg_eq_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    (hdw : 2 ≤ G.degree w)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hb_deg : secondSmallestDegree G ≤ G.degree b)
    (h2d : 2 * G.degree w = secondSmallestDegree G) :
    3 * secondSmallestDegree G + G.degree w - 1 ≤ L ∧
      7 * secondSmallestDegree G - 2 ≤ 2 * L ∧
      7 * secondSmallestDegree G + 2 ≤ 2 * Fintype.card α := by
  classical
  let σ := secondSmallestDegree G
  let I : Finset ℕ := (Finset.range (L + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj' : j ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hw_nbrs v hwv)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have hIb_strict : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := by
    intro i hi
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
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
  have hIgap3 : ∀ i ∈ I, ∀ j ∈ I, i < j → i + 3 ≤ j := by
    intro i hi j hj hij
    have hbi := hIb_strict i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    have h1 : j ≠ i + 1 := fun heq =>
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi (heq ▸ hwj)
    have h2 : j ≠ i + 2 := fun heq =>
      not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbi.2 hwi (heq ▸ hwj)
    omega
  let M₁ := I.image fun i => p.getVert (i - 1)
  let M₂ := I.image fun i => p.getVert (i + 1)
  have hM₁_card : M₁.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hIb_strict i hi; have := hIb_strict j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM₂_card : M₂.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hIb_strict i hi; have := hIb_strict j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, hi, heq1⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, hj, heq2⟩ := Finset.mem_image.mp hv2
    have := hIb_strict i hi; have := hIb_strict j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (heq1.trans heq2.symm)
    have hij : j < i := by omega
    have := hIgap3 j hj i hi hij
    omega
  have hM₁_sub : M₁ ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hIb_strict i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i - 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i - 1 ≤ p.length))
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
    have hbi := hIb_strict i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i + 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
    exact mem_secondNeighbors.mpr
      ⟨hv_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (i := i) (by omega)⟩
  have hM_sub_E : M₁ ∪ M₂ ⊆ posEvenDist G w :=
    (Finset.union_subset hM₁_sub hM₂_sub).trans (secondNeighbors_subset_posEvenDist h w)
  have hM_card : (M₁ ∪ M₂).card = σ := by
    rw [Finset.card_union_of_disjoint hM_disj, hM₁_card, hM₂_card, hI_card]
    dsimp only [σ]; omega
  have hM_eq_E : M₁ ∪ M₂ = posEvenDist G w := by
    refine Finset.eq_of_subset_of_card_le hM_sub_E ?_
    rw [hM_card]
    exact card_posEvenDist_le_sigma G hσ w
  have ha_nM : a ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hIb_strict i hi
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hIb_strict i hi
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
  have hb_nM : b ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hIb_strict i hi
      have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hIb_strict i hi
      have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
      omega
  have ha_nadj_I : ∀ i ∈ I, ¬ G.Adj a (p.getVert i) := fun i hi hai => by
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have haw : a ≠ w := fun heq => hw (heq ▸ p.start_mem_support)
    have hnwa : ¬ G.Adj w a := longestPath_not_adj_start_of_not_mem hmax hp hlen hw
    have haE := secondNeighbors_subset_posEvenDist h w
      (mem_secondNeighbors.mpr ⟨haw, hnwa, p.getVert i, hwi, hai.symm⟩)
    exact ha_nM (hM_eq_E ▸ haE)
  have hb_nadj_I : ∀ i ∈ I, ¬ G.Adj b (p.getVert i) := fun i hi hbi_adj => by
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hbw : b ≠ w := fun heq => hw (heq ▸ p.end_mem_support)
    have hnwb : ¬ G.Adj w b := longestPath_not_adj_end_of_not_mem hmax hp hlen hw
    have hbE := secondNeighbors_subset_posEvenDist h w
      (mem_secondNeighbors.mpr ⟨hbw, hnwb, p.getVert i, hwi, hbi_adj.symm⟩)
    exact hb_nM (hM_eq_E ▸ hbE)
  let S_a : Finset ℕ := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let S_b : Finset ℕ := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  have hSa_card : S_a.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hnx hax.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hm0 : m ≠ 0 := by
        intro h0; subst h0
        rw [Walk.getVert_zero] at hm_eq
        exact hax.ne hm_eq
      refine ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [show m - 1 + 1 = m by omega, hm_eq]; exact hax
      · rw [show m - 1 + 1 = m by omega]; exact hm_eq
  have hSb_card : S_b.card = G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert j) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_end_of_not_mem hmax hp hlen hnx hbx.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hmL : m ≠ L := by
        intro hL; subst hL
        rw [← hlen, Walk.getVert_length] at hm_eq
        exact hbx.ne hm_eq
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_eq ▸ hbx⟩, hm_eq⟩
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hw
  have hSaSb_disj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    exact hnc.2 j hj_lt ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
  have hS_nc2 : ∀ t, t + 1 < L → ¬ (t ∈ S_b ∧ t + 1 ∈ S_a) := fun t ht ⟨htB, htA⟩ => by
    have hbt : G.Adj b (p.getVert t) := (Finset.mem_filter.mp htB).2
    have hat : G.Adj a (p.getVert (t + 2)) := by
      have h1 := (Finset.mem_filter.mp htA).2
      rwa [show t + 1 + 1 = t + 2 by omega] at h1
    exact not_cycle_cross_stride_two_of_universal_missed hmax hp hlen hw hw_nbrs hw_all hdw
      (by omega) ⟨hat, hbt⟩
  have hnSa1 : ∀ i ∈ I, i + 1 ∉ S_a := fun i hi hm =>
    not_adj_start_add_two_of_universal_missed hp hlen hw hw_all (hIb_strict i hi).2
      (Finset.mem_filter.mp hi).2 (by have h1 := (Finset.mem_filter.mp hm).2; rwa [show i + 1 + 1 = i + 2 by omega] at h1)
  have hnSb1 : ∀ i ∈ I, i - 1 ∉ S_b := fun i hi hm =>
    longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by have := hIb_strict i hi; omega)
      (by have := hIb_strict i hi; omega : i ≤ p.length) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hm).2
  have hnSb2 : ∀ i ∈ I, 2 ≤ i → i - 2 ∉ S_b := fun i hi hi2 hm =>
    not_adj_end_sub_two_of_universal_missed hp hlen hw hw_all hi2
      (by have := hIb_strict i hi; omega) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hm).2
  obtain ⟨Gap, hGap_card, hGap_sub, hGap_disj, _, hGap_st3⟩ :=
    exists_gaps_set_ind I.card hS_nc2 3 ⟨by omega, le_rfl⟩ I rfl
      (fun i hi => by have := hIb_strict i hi; omega) hIgap3 hnSa1 hnSb1 hnSb2
  let I_pred := I.image (· - 1)
  have hIpred_card : I_pred.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hIb_strict i hi; have := hIb_strict j hj
    dsimp only at heq; omega
  have hIpred_disj_I : Disjoint I_pred I := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk1
    have hbi := hIb_strict i hi
    rcases lt_or_gt_of_ne (by omega : i ≠ i - 1) with hlt | hgt
    · exact absurd (hIgap3 i hi (i - 1) hk2 hlt) (by omega)
    · exact absurd (hIgap3 (i - 1) hk2 i hi hgt) (by omega)
  have hI_range : I ⊆ Finset.range L := fun i hi =>
    Finset.mem_range.mpr (by have := hIb_strict i hi; omega)
  have hIpred_range : I_pred ⊆ Finset.range L := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have := hIb_strict i hi; exact Finset.mem_range.mpr (by omega)
  have hI_disj_ab : Disjoint I (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    have hbi := hIb_strict i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : i < p.length)
        hwi (Finset.mem_filter.mp hSa).2
    · exact hb_nadj_I i hi (Finset.mem_filter.mp hSb).2
  have hIpred_disj_ab : Disjoint I_pred (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro k hk hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hbi := hIb_strict i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · have hadj := (Finset.mem_filter.mp hSa).2
      rw [show i - 1 + 1 = i by omega] at hadj
      exact ha_nadj_I i hi hadj
    · exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by omega)
        (by omega : i ≤ p.length) hwi (Finset.mem_filter.mp hSb).2
  have hGap_disj_IIpred : Disjoint Gap (I_pred ∪ I) := by
    rw [Finset.disjoint_left]
    intro g hg hmem
    rcases Finset.mem_union.mp hmem with hIp | hI
    · obtain ⟨z, hzI, heq⟩ := Finset.mem_image.mp hIp
      exact (hGap_st3 rfl g hg z hzI).2 heq.symm
    · exact (hGap_st3 rfl g hg g hI).1 rfl
  have htot_sub : Gap ∪ ((I_pred ∪ I) ∪ (S_a ∪ S_b)) ⊆ Finset.range L :=
    Finset.union_subset hGap_sub (Finset.union_subset (Finset.union_subset hIpred_range hI_range)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have hdisj_all : Disjoint Gap ((I_pred ∪ I) ∪ (S_a ∪ S_b)) :=
    Finset.disjoint_union_right.mpr ⟨hGap_disj_IIpred, hGap_disj⟩
  have hdisj_IIab : Disjoint (I_pred ∪ I) (S_a ∪ S_b) :=
    Finset.disjoint_union_left.mpr ⟨hIpred_disj_ab, hI_disj_ab⟩
  have hc_L := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj_IIab,
    Finset.card_union_of_disjoint hIpred_disj_I, Finset.card_union_of_disjoint hSaSb_disj,
    hGap_card, hIpred_card, hI_card, hSa_card, hSb_card, Finset.card_range] at hc_L
  have hcard_p : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hw_nmem_fin : w ∉ p.support.toFinset := fun hm => hw (List.mem_toFinset.mp hm)
  have hc_card : (insert w p.support.toFinset).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hw_nmem_fin, hcard_p] at hc_card
  omega

/-! ## Section 3: Universal Tight-Component Saturation for `2 * |H| = σ + 2` -/

private lemma secondNeighbors_eq_sigma_and_endpoints_not_adj [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∈ complComp G p w₀) (hv : v ∈ complComp G p w₀) (huv : G.Adj u v)
    (_hne : (pathNbrs G p u).Nonempty)
    (hsum : (pathNbrs G p u).card + (pathNbrs G p v).card = secondSmallestDegree G) :
    (secondNeighbors G u).card = secondSmallestDegree G ∧
      ∀ x ∈ pathNbrs G p u, ¬ G.Adj a x ∧ ¬ G.Adj b x := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  have hu_nmem : u ∉ p.support := complComp_disjoint_support hu
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj u (p.getVert i)
  let I_both := I.filter fun i => G.Adj v (p.getVert i)
  have hI_card : I.card = (pathNbrs G p u).card := card_pathNbrs_eq_filter_index hp u
  have hI_bounds : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ p.length := fun i hi => by
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    exact longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hu_nmem hv_nmem huv hle
      (Finset.mem_filter.mp hi).2
  have hIb_card : I_both.card = (pathNbrs G p u ∩ pathNbrs G p v).card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      have hm := Finset.mem_filter.mp hi
      have hi_supp : p.getVert i ∈ p.support := Walk.getVert_mem_support p _
      exact Finset.mem_inter.mpr
        ⟨mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hm.1).2, hi_supp⟩,
         mem_pathNbrs.mpr ⟨hm.2, hi_supp⟩⟩
    · intro i hi j hj heq
      have hi_le : i ≤ p.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
      have hj_le : j ≤ p.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
      exact getVert_inj_of_isPath hp hi_le hj_le heq
    · intro x hx
      obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
      obtain ⟨hadju, hx_supp⟩ := mem_pathNbrs.mp hxu
      have hadjv := (mem_pathNbrs.mp hxv).1
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hadju⟩,
         hi_eq ▸ hadjv⟩, hi_eq⟩
  let B_left := I.image fun i => p.getVert (i - 1)
  let B_right := I_both.image fun i => p.getVert (i + 1)
  let A_only := pathNbrs G p v \ pathNbrs G p u
  have hB_left_card : B_left.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hI_bounds i hi; have := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hB_right_card : B_right.card = I_both.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hI_bounds i (Finset.mem_filter.mp hi).1
    have := hI_bounds j (Finset.mem_filter.mp hj).1
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hB_left_sub : B_left ⊆
      (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
    intro x hx
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    have hi_b := hI_bounds i hiI
    have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i - 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u (p.getVert (i - 1)) := by
      intro hadj
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem
        (by omega : i - 1 < p.length) hadj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    have hnatt : p.getVert (i - 1) ∉ attachSet G p H := by
      intro hatt
      obtain ⟨_, w', hw'H, hw'_adj⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hw'H
      have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hw'_adj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hedge⟩, hx_supp, hnatt⟩
  have hB_right_sub : B_right ⊆
      (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
    intro x hx
    obtain ⟨i, hiIb, rfl⟩ := Finset.mem_image.mp hx
    have hiI := (Finset.mem_filter.mp hiIb).1
    have hi_b := hI_bounds i hiI
    have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hiI).2
    have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
    have hxu : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega : i < p.length) hui
    have hnatt : p.getVert (i + 1) ∉ attachSet G p H := by
      intro hatt
      obtain ⟨_, w', hw'H, hw'_adj⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hw'H
      exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
        (by omega : i < p.length) hui hw'_adj
    exact Finset.mem_filter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, p.adj_getVert_succ (by omega)⟩,
       hx_supp, hnatt⟩
  have hBLR_disj : Disjoint B_left B_right := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hxL
    obtain ⟨i, hiIb, hi_eq⟩ := Finset.mem_image.mp hxR
    have hiI := (Finset.mem_filter.mp hiIb).1
    have hj_b := hI_bounds j hjI
    have hi_b := hI_bounds i hiI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
    have hj_eq_i2 : j = i + 2 := by omega
    have hvi : G.Adj v (p.getVert i) := (Finset.mem_filter.mp hiIb).2
    have huj : G.Adj u (p.getVert (i + 2)) := hj_eq_i2 ▸ (Finset.mem_filter.mp hjI).2
    exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hv_nmem hu_nmem huv.symm
      (by omega) hvi huj
  have hA_sub : A_only ⊆ secondNeighbors G u := by
    intro x hx
    obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hx).1
    have hnxu := (Finset.mem_sdiff.mp hx).2
    have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnadj : ¬ G.Adj u x := fun hadj => hnxu (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
    exact mem_secondNeighbors.mpr ⟨hxu, hnadj, v, huv, hvx⟩
  have hBLA_disj : Disjoint B_left A_only := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    have hnatt := (Finset.mem_filter.mp (hB_left_sub hxB)).2.2
    obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
    exact hnatt (mem_attachSet.mpr ⟨hx_supp, v, hv, hvx⟩)
  have hBRA_disj : Disjoint B_right A_only := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    have hnatt := (Finset.mem_filter.mp (hB_right_sub hxB)).2.2
    obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
    exact hnatt (mem_attachSet.mpr ⟨hx_supp, v, hv, hvx⟩)
  let S := B_left ∪ (B_right ∪ A_only)
  have hS_sub : S ⊆ secondNeighbors G u :=
    Finset.union_subset (hB_left_sub.trans (Finset.filter_subset _ _))
      (Finset.union_subset (hB_right_sub.trans (Finset.filter_subset _ _)) hA_sub)
  have hS_card : S.card = σ := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hBLR_disj, hBLA_disj⟩),
      Finset.card_union_of_disjoint hBRA_disj, hB_left_card, hB_right_card, hI_card, hIb_card]
    have hsplit : A_only.card + (pathNbrs G p u ∩ pathNbrs G p v).card = (pathNbrs G p v).card := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter (pathNbrs G p v) (pathNbrs G p u)
    dsimp only [σ] at hsum ⊢; omega
  have hN2_le := card_secondNeighbors_le_sigma G h hσ u
  have hS_eq : S = secondNeighbors G u :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; exact hN2_le)
  have ha_nS : a ∉ S := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
    · rcases Finset.mem_union.mp hm2 with hm2a | hm2b
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2a
        have := hI_bounds i (Finset.mem_filter.mp hi).1
        have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
        omega
      · obtain ⟨hva, _⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hm2b).1
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv_nmem hva
  have hb_nS : b ∉ S := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have := hI_bounds i hi
      have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
      omega
    · rcases Finset.mem_union.mp hm2 with hm2a | hm2b
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2a
        have := hI_bounds i (Finset.mem_filter.mp hi).1
        have := getVert_inj_of_isPath hp (by omega) le_rfl (heq.trans (Walk.getVert_length p).symm)
        omega
      · obtain ⟨hvb, _⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hm2b).1
        exact longestPath_not_adj_end_of_not_mem hmax hp hlen hv_nmem hvb
  refine ⟨by rw [← hS_eq, hS_card], fun x hx => ?_⟩
  obtain ⟨hux, _⟩ := mem_pathNbrs.mp hx
  constructor
  · intro hax
    have hau : a ≠ u := fun heq => hu_nmem (heq ▸ p.start_mem_support)
    have hnua : ¬ G.Adj u a := longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nmem
    exact ha_nS (hS_eq ▸ mem_secondNeighbors.mpr ⟨hau, hnua, x, hux, hax.symm⟩)
  · intro hbx
    have hbu : b ≠ u := fun heq => hu_nmem (heq ▸ p.end_mem_support)
    have hnub : ¬ G.Adj u b := longestPath_not_adj_end_of_not_mem hmax hp hlen hu_nmem
    exact hb_nS (hS_eq ▸ mem_secondNeighbors.mpr ⟨hbu, hnub, x, hux, hbx.symm⟩)

/-- **Universal Tight-Component Saturation Theorem (`2 * |H| = σ + 2`)**:
In any connected WOWII 189 graph with `σ(G) ≥ 4`, if a longest path `p` with high-degree
endpoints (`deg(a), deg(b) ≥ σ`) misses a component `H` of size `2 * |H| = σ + 2`, then `H`
contains an edge `u ~ v` such that:
- `|N_2(u)| = σ(G)` (so `G.dist u x ≤ 3` for all `x`),
- `attachSet G p H = pathNbrs G p u ∪ pathNbrs G p v`,
- `3 * σ(G) ≤ L` and `7 * σ(G) + 4 ≤ 2 * |V(G)|`. -/
theorem tight_complComp_bounds_of_two_mul_card_eq_sigma_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 2)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hb_deg : secondSmallestDegree G ≤ G.degree b) :
    ∃ u ∈ complComp G p w₀, ∃ v ∈ complComp G p w₀,
      G.Adj u v ∧
      (secondNeighbors G u).card = secondSmallestDegree G ∧
      (∀ x : α, G.dist u x ≤ 3) ∧
      attachSet G p (complComp G p w₀) = pathNbrs G p u ∪ pathNbrs G p v ∧
      3 * secondSmallestDegree G ≤ L ∧
      7 * secondSmallestDegree G + 4 ≤ 2 * Fintype.card α := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  have hH3 : 3 ≤ H.card := by dsimp only [H, σ] at *; omega
  obtain ⟨u, huH, v, hvH, huv, hu_deg, hv_deg⟩ :=
    exists_adj_high_deg_in_complComp G h hσ (by omega) hmax hp hlen hw₀ hH3
  have hNH_le : ∀ w ∈ H, ((G.neighborFinset w).filter fun z => z ∈ H).card ≤ H.card - 1 := by
    intro w hw
    have hsub : (G.neighborFinset w).filter (fun z => z ∈ H) ⊆ H.erase w := by
      intro z hz
      have hzm := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp hzm.1).ne.symm, hzm.2⟩
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hw] at hc
  have hdu_split := complComp_deg_eq_add_pathNbrs huH
  have hdv_split := complComp_deg_eq_add_pathNbrs hvH
  have hNHu_le := hNH_le u huH
  have hNHv_le := hNH_le v hvH
  have hPu_ge : σ ≤ 2 * (pathNbrs G p u).card := by
    dsimp only [H, σ] at *; omega
  have hPv_ge : σ ≤ 2 * (pathNbrs G p v).card := by
    dsimp only [H, σ] at *; omega
  have hsum_le := degP_add_degP_le_sigma_of_adj_in_complComp G h hσ hmax hp hlen huH hvH huv
  have hPu_eq : 2 * (pathNbrs G p u).card = σ := by dsimp only [H, σ] at *; omega
  have hPv_eq : 2 * (pathNbrs G p v).card = σ := by dsimp only [H, σ] at *; omega
  have hNHu_eq : ((G.neighborFinset u).filter fun z => z ∈ H).card = H.card - 1 := by
    dsimp only [H, σ] at *; omega
  have hNHu_sub : (G.neighborFinset u).filter (fun z => z ∈ H) ⊆ H.erase u := fun z hz => by
    have hzm := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u z).mp hzm.1).ne.symm, hzm.2⟩
  have hNHu_full : (G.neighborFinset u).filter (fun z => z ∈ H) = H.erase u :=
    Finset.eq_of_subset_of_card_le hNHu_sub (by rw [hNHu_eq, Finset.card_erase_of_mem huH])
  have hu_univ : ∀ z ∈ H, z ≠ u → G.Adj u z := fun z hz hzu => by
    have hz_mem : z ∈ (G.neighborFinset u).filter (fun z => z ∈ H) := by
      rw [hNHu_full]; exact Finset.mem_erase.mpr ⟨hzu, hz⟩
    exact (G.mem_neighborFinset u z).mp (Finset.mem_filter.mp hz_mem).1
  have hcl_eq : closedNbhdAttach G p H u = attachSet G p H :=
    closedNbhdAttach_eq_attachSet_of_univ huH hu_univ
  have hsh_bound := card_closedNbhdAttach_add_shared_add_compN2_le_sigma G h hσ hmax hp hlen huH
  let shared_u := (pathNbrs G p u).filter fun x => ∃ w' ∈ H, G.Adj u w' ∧ G.Adj w' x
  have hinter_sub_sh : pathNbrs G p u ∩ pathNbrs G p v ⊆ shared_u := fun x hx => by
    obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hxu, v, hvH, huv, (mem_pathNbrs.mp hxv).1⟩
  have hunion_sub_A : pathNbrs G p u ∪ pathNbrs G p v ⊆ attachSet G p H := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxu | hxv
    · obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hxu
      exact mem_attachSet.mpr ⟨hx_supp, u, huH, hux⟩
    · obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp hxv
      exact mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩
  have hcard_ui := Finset.card_union_add_card_inter (pathNbrs G p u) (pathNbrs G p v)
  have hA_eq_union : attachSet G p H = pathNbrs G p u ∪ pathNbrs G p v := by
    refine (Finset.eq_of_subset_of_card_le hunion_sub_A ?_).symm
    have h1 := Finset.card_le_card hinter_sub_sh
    dsimp only [H, shared_u, σ] at hcl_eq hsh_bound h1 hcard_ui hPu_eq hPv_eq ⊢
    rw [hcl_eq] at hsh_bound
    omega
  have hPu_ne : (pathNbrs G p u).Nonempty := Finset.card_pos.mp (by dsimp only [σ] at hPu_eq; omega)
  have hPv_ne : (pathNbrs G p v).Nonempty := Finset.card_pos.mp (by dsimp only [σ] at hPv_eq; omega)
  have hsum_uv : (pathNbrs G p u).card + (pathNbrs G p v).card = σ := by
    dsimp only [σ] at *; omega
  obtain ⟨hu_N2_eq, hu_ab_nadj⟩ :=
    secondNeighbors_eq_sigma_and_endpoints_not_adj G h hσ hmax hp hlen huH hvH huv hPu_ne hsum_uv
  obtain ⟨_, hv_ab_nadj⟩ :=
    secondNeighbors_eq_sigma_and_endpoints_not_adj G h hσ hmax hp hlen hvH huH huv.symm hPv_ne
      (by omega)
  have hecc_u : ∀ x : α, G.dist u x ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ hu_N2_eq
  have hA_ab_nadj : ∀ x ∈ attachSet G p H, ¬ G.Adj a x ∧ ¬ G.Adj b x := fun x hx => by
    rw [hA_eq_union, Finset.mem_union] at hx
    exact hx.elim (hu_ab_nadj x) (hv_ab_nadj x)
  let I_A : Finset ℕ := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ attachSet G p H
  have hIA_card : I_A.card = (attachSet G p H).card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj' : j ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro x hxA
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hxA).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hxA⟩, hi_eq⟩
  have hIA_bounds : ∀ i ∈ I_A, 2 ≤ i ∧ i + 2 ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
    have hxA := (Finset.mem_filter.mp hi).2
    rw [hA_eq_union, Finset.mem_union] at hxA
    rcases hxA with hxu | hxv
    · have := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen
        (complComp_disjoint_support huH) (complComp_disjoint_support hvH) huv hi_le
        (mem_pathNbrs.mp hxu).1
      omega
    · have := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen
        (complComp_disjoint_support hvH) (complComp_disjoint_support huH) huv.symm hi_le
        (mem_pathNbrs.mp hxv).1
      omega
  have hIA_no_consec : ∀ i ∈ I_A, ∀ j ∈ I_A, i < j → i + 2 ≤ j := fun i hi j hj hij => by
    by_contra hlt
    have hjeq : j = i + 1 := by omega
    subst hjeq
    obtain ⟨_, w₁, hw₁H, hw₁i⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    obtain ⟨_, w₂, hw₂H, hw₂j⟩ := mem_attachSet.mp (Finset.mem_filter.mp hj).2
    have hbi := hIA_bounds i hi
    obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw₁H hw₂H
    exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
      (by omega : i < p.length) hw₁i hw₂j
  let I_pred := I_A.image (· - 1)
  have hIpred_card : I_pred.card = I_A.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have := hIA_bounds i hi; have := hIA_bounds j hj
    dsimp only at heq; omega
  have hIpred_disj_IA : Disjoint I_pred I_A := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk1
    have := hIA_bounds i hi
    rcases lt_or_gt_of_ne (by omega : i ≠ i - 1) with hlt | hgt
    · exact absurd (hIA_no_consec i hi (i - 1) hk2 hlt) (by omega)
    · exact absurd (hIA_no_consec (i - 1) hk2 i hi hgt) (by omega)
  let S_a : Finset ℕ := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let S_b : Finset ℕ := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  have hSa_card : S_a.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hnx hax.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hm0 : m ≠ 0 := by
        intro h0; subst h0
        rw [Walk.getVert_zero] at hm_eq
        exact hax.ne hm_eq
      refine ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [show m - 1 + 1 = m by omega, hm_eq]; exact hax
      · rw [show m - 1 + 1 = m by omega]; exact hm_eq
  have hSb_card : S_b.card = G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert j) ?_ ?_ ?_
    · intro j hj; exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_end_of_not_mem hmax hp hlen hnx hbx.symm
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hmL : m ≠ L := by
        intro hL; subst hL
        rw [← hlen, Walk.getVert_length] at hm_eq
        exact hbx.ne hm_eq
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_eq ▸ hbx⟩, hm_eq⟩
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hw₀
  have hSaSb_disj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    exact hnc.2 j hj_lt ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
  have hIA_range : I_A ⊆ Finset.range L := fun i hi =>
    Finset.mem_range.mpr (by have := hIA_bounds i hi; omega)
  have hIpred_range : I_pred ⊆ Finset.range L := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have := hIA_bounds i hi; exact Finset.mem_range.mpr (by omega)
  have hIA_disj_ab : Disjoint I_A (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    have hbi := hIA_bounds i hi
    obtain ⟨_, w', hw'H, hw'i⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen
        (complComp_disjoint_support hw'H) (by omega : i < p.length) hw'i (Finset.mem_filter.mp hSa).2
    · exact (hA_ab_nadj _ (Finset.mem_filter.mp hi).2).2 (Finset.mem_filter.mp hSb).2
  have hIpred_disj_ab : Disjoint I_pred (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro k hk hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hbi := hIA_bounds i hi
    obtain ⟨_, w', hw'H, hw'i⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · have hadj := (Finset.mem_filter.mp hSa).2
      rw [show i - 1 + 1 = i by omega] at hadj
      exact (hA_ab_nadj _ (Finset.mem_filter.mp hi).2).1 hadj
    · exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen
        (complComp_disjoint_support hw'H) (by omega) (by omega : i ≤ p.length) hw'i
        (Finset.mem_filter.mp hSb).2
  have htot_sub : (I_pred ∪ I_A) ∪ (S_a ∪ S_b) ⊆ Finset.range L :=
    Finset.union_subset (Finset.union_subset hIpred_range hIA_range)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have htot_disj : Disjoint (I_pred ∪ I_A) (S_a ∪ S_b) :=
    Finset.disjoint_union_left.mpr ⟨hIpred_disj_ab, hIA_disj_ab⟩
  have hc_L := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint htot_disj, Finset.card_union_of_disjoint hIpred_disj_IA,
    Finset.card_union_of_disjoint hSaSb_disj, hIpred_card, hIA_card, hSa_card, hSb_card,
    Finset.card_range] at hc_L
  have hPu_sub_A : pathNbrs G p u ⊆ attachSet G p H := fun x hx => by
    obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hx
    exact mem_attachSet.mpr ⟨hx_supp, u, huH, hux⟩
  have hA_ge_Pu := Finset.card_le_card hPu_sub_A
  have hL_ge : 3 * σ ≤ L := by dsimp only [H, σ] at *; omega
  have hdisj_Hp : Disjoint H p.support.toFinset := by
    rw [Finset.disjoint_left]
    intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hsum_card := Finset.card_le_univ (H ∪ p.support.toFinset)
  rw [Finset.card_union_of_disjoint hdisj_Hp,
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen] at hsum_card
  have h7_le : 7 * σ + 4 ≤ 2 * Fintype.card α := by dsimp only [H, σ] at *; omega
  exact ⟨u, huH, v, hvH, huv, hu_N2_eq, hecc_u, hA_eq_union, hL_ge, h7_le⟩

end GapAndSaturation

end Wowii189
