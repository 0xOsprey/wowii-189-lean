module

public import Wowii189.DegTwoCompl
public import Wowii189.SigmaOne

/-!
# All-`σ ≥ 1` Elimination of Degree-2 Vertices with Non-Adjacent Neighbors

Proves the unconditional elimination of degree-2 vertices with non-adjacent neighbors
in any nontrivial `2`-connected non-traceable WOWII 189 graph for all `σ(G) ≥ 1`,
together with reusable `G - {w}` independence, `SimpleCycle`, and circumference
(`|C| ≥ 2σ(G)`) infrastructure:

1. **Universal `α(G - {w}) ≤ σ(G)` Bound (Section 1)**:
   - `no_indep_ge_sigma_add_one_of_deg_two`: when `σ(G) ≥ 5`, `2σ + 4 ≤ |V(G)| ≤ 3σ`,
     and `deg(w) = 2`, every independent set `I ⊆ V(G) \ {w}` satisfies `|I| ≤ σ(G)`.
2. **`SimpleCycle` Infrastructure & `|C| ≥ 2σ(G)` Circumference (Section 2)**:
   - `SimpleCycle` with `vertSet`, `ofPath`, `arcWalk`, and Hamiltonian-path assembly
     lemmas (`hamiltonian_of_cycle_avoiding_deg_two`,
     `hamiltonian_of_cycle_missing_one_nbr`,
     `hamiltonian_of_cycle_missing_two_nbrs_adj_succ`).
   - `exists_cycle_ge_two_sigma_of_hamPath_avoiding`: Dirac/Pósa-style longest-cycle
     lower bound `|C| ≥ 2σ(G)` in `G - {w}` when `|V(G)| ≤ 3σ(G)` and `G - {w}` is
     `2`-connected, traceable, and non-Hamiltonian.
3. **Cyclic Arc-Gap Bound & Complement Independence (Section 3)**:
   - `cyclic_gap_sum_bound`: exact cyclic interval-gap lower bounds for two endpoint
     attachment sets on a cycle.
   - `longest_cycle_compl_indep_of_deg_two_nonadj`: under `deg(w) = 2`, `N(w) = {x, y}`
     with `¬ G.Adj x y`, `σ(G) ≥ 7`, and `2|V(G)| ≤ 5σ(G) + 1`, the complement outside a
     longest cycle `C` in `G - {w}` is an independent set.
4. **Main Theorem (Section 4)**:
   - `not_exists_deg_two_nonadj_of_not_traceable`: for all `σ(G) ≥ 1`, no nontrivial
     `2`-connected non-traceable WOWII 189 graph has a degree-2 vertex with
     non-adjacent neighbors.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DegTwoNonAdjElim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Local Walk & Distance Helpers -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_support_eq_cons_tail_dn {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

omit [Fintype α] [DecidableEq α] in
private lemma append_isPath_of_disjoint_dn {G : SimpleGraph α} {u v w : α}
    {q₁ : G.Walk u v} {q₂ : G.Walk v w}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdisj : ∀ x ∈ q₁.support, x ∈ q₂.support → x = v) :
    (q₁.append q₂).IsPath ∧
      (∀ x, x ∈ (q₁.append q₂).support ↔ x ∈ q₁.support ∨ x ∈ q₂.support) := by
  have hhead : q₂.support = v :: q₂.support.tail := walk_support_eq_cons_tail_dn q₂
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
  refine ⟨Walk.IsPath.mk' (hsupp ▸ hnodup_app), fun x => ?_⟩
  rw [hsupp, List.mem_append]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (by rw [hhead]; exact List.mem_cons_of_mem v hx)
  · rintro (hx | hx)
    · exact Or.inl hx
    · rw [hhead, List.mem_cons] at hx
      rcases hx with hx_eq | hx_tail
      · exact Or.inl (hx_eq ▸ q₁.end_mem_support)
      · exact Or.inr hx_tail

omit [Fintype α] [DecidableEq α] in
private lemma walk_suffix_from_dn {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) b,
      q.IsPath ∧ q.length = p.length - i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, i ≤ t ∧ t ≤ p.length ∧ p.getVert t = x) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [Walk.getVert_zero]
    refine ⟨p, hp, by simp, fun x => ?_⟩
    rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨t, ht_eq, ht_le⟩
      exact ⟨t, Nat.zero_le t, ht_le, ht_eq⟩
    · rintro ⟨t, _, ht_le, ht_eq⟩
      exact ⟨t, ht_eq, ht_le⟩
  · have hi_lt : i - 1 < p.length := by omega
    obtain ⟨p₁, _, p₂, _, hp₂_len, hsupp_p, _, hget2⟩ := walk_split_at_path p (i - 1) hi_lt
    have hp₂_nodup : p₂.support.Nodup := by
      have hp_nodup : (p₁.support ++ p₂.support).Nodup := hsupp_p ▸ hp.support_nodup
      exact hp_nodup.of_append_right
    have hi_step : i - 1 + 1 = i := by omega
    have h_eq : p.getVert (i - 1 + 1) = p.getVert i := congrArg p.getVert hi_step
    rw [← h_eq]
    refine ⟨p₂, Walk.IsPath.mk' hp₂_nodup, by omega, fun x => ?_⟩
    rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      refine ⟨i + k, by omega, by omega, ?_⟩
      rw [hget2 k hk_le, show i - 1 + 1 + k = i + k by omega] at hk_eq
      exact hk_eq
    · rintro ⟨t, hti, htp, ht_eq⟩
      refine ⟨t - i, ?_, by omega⟩
      rw [hget2 (t - i) (by omega), show i - 1 + 1 + (t - i) = t by omega, ht_eq]

omit [Fintype α] [DecidableEq α] in
private lemma walk_subpath_dn {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = j - i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = x) := by
  by_cases hjL : j = p.length
  · subst hjL
    rw [Walk.getVert_length]
    exact walk_suffix_from_dn hp hij
  · have hj_lt : j < p.length := by omega
    obtain ⟨p_left, _, _, hpL_len, _, hsupp_p, hgetL, _⟩ := walk_split_at_path p j hj_lt
    have hpL_nodup : p_left.support.Nodup := by
      have hp_nodup : (p_left.support ++ _).Nodup := hsupp_p ▸ hp.support_nodup
      exact hp_nodup.of_append_left
    have hpL_path : p_left.IsPath := Walk.IsPath.mk' hpL_nodup
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ := walk_suffix_from_dn hpL_path (by omega : i ≤ p_left.length)
    have hget_i : p_left.getVert i = p.getVert i := hgetL i hij
    rw [← hget_i]
    refine ⟨q, hq_path, by omega, fun x => ?_⟩
    rw [hq_supp x]
    constructor
    · rintro ⟨t, hti, _, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [← hgetL t (by omega), ht_eq]
    · rintro ⟨t, hti, htj, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [hgetL t htj, ht_eq]

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj_dn {G : SimpleGraph α} (h : G.Connected)
    {u v m : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hum : G.Adj u m) (hmv : G.Adj m v) :
    G.dist u v = 2 := by
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hum (Walk.cons hmv .nil))
  have hpos : 0 < G.dist u v := h.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnadj
  omega

private lemma degree_ge_sigma_of_deg_two_dn [Nontrivial α]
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

/-! ## Section 1: Universal `α(G - {w}) ≤ σ(G)` Bound under `deg(w) = 2` -/

private lemma indep_deg_two_adj_xy_absurd [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard_lo : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    {I : Finset α} (hw_nI : w ∉ I) (hxI : x ∈ I) (hy_nI : y ∉ I)
    (hposE_eq : ∀ u ∈ I, posEvenDist G u = I.erase u) :
    False := by
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hsub : (G.neighborFinset y \ {w, x}) ⊆ (G.neighborFinset x \ {w, y}) := by
    intro v hv
    obtain ⟨hv_Ny, hv_n⟩ := Finset.mem_sdiff.mp hv
    have hv_ne_w : v ≠ w := fun heq => hv_n (by rw [heq]; simp)
    have hv_ne_x : v ≠ x := fun heq => hv_n (by rw [heq]; simp)
    have hyv : G.Adj y v := (G.mem_neighborFinset y v).mp hv_Ny
    have hv_nI : v ∉ I := by
      intro hvI
      have hnwv : ¬ G.Adj v w := fun hvw => by
        have hvm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hvw.symm
        rcases Finset.mem_insert.mp hvm with rfl | hvy
        · exact hv_ne_x rfl
        · exact hy_nI ((Finset.mem_singleton.mp hvy) ▸ hvI)
      have hd2 : G.dist v w = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hv_ne_w hnwv hyv.symm hwy.symm
      have hw_E : w ∈ posEvenDist G v := mem_posEvenDist.mpr ⟨hv_ne_w.symm, hd2 ▸ ⟨1, rfl⟩⟩
      rw [hposE_eq v hvI] at hw_E
      exact hw_nI (Finset.mem_of_mem_erase hw_E)
    have hxv : G.Adj x v := by
      by_contra hnxv
      have hv_ne_y : v ≠ y := hyv.ne.symm
      have hd2 : G.dist x v = 2 := by
        have hxy_adj : G.Adj x y := by
          by_contra hnxy
          have hd2xy : G.dist x y = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hxy hnxy hwx.symm hwy
          have hy_E : y ∈ posEvenDist G x := mem_posEvenDist.mpr ⟨hxy.symm, hd2xy ▸ ⟨1, rfl⟩⟩
          rw [hposE_eq x hxI] at hy_E
          exact hy_nI (Finset.mem_of_mem_erase hy_E)
        exact dist_eq_two_of_adj_adj_not_adj_dn h hv_ne_x.symm hnxv hxy_adj hyv
      have hv_E : v ∈ posEvenDist G x := mem_posEvenDist.mpr ⟨hv_ne_x, hd2 ▸ ⟨1, rfl⟩⟩
      rw [hposE_eq x hxI] at hv_E
      exact hv_nI (Finset.mem_of_mem_erase hv_E)
    have hv_ne_y : v ≠ y := hyv.ne.symm
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, fun hm => by
      rcases Finset.mem_insert.mp hm with heq | heq
      · exact hv_ne_w heq
      · exact hv_ne_y (Finset.mem_singleton.mp heq)⟩
  have hle := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm
    (by rw [hnbr, Finset.pair_comm]) hsub
  omega

/-- **Universal `α(G - {w}) ≤ σ(G)` Bound**:
When `σ(G) ≥ 5`, `2σ + 4 ≤ |V(G)| ≤ 3σ`, and `G.degree w = 2`, every independent set
`I ⊆ V(G) \ {w}` satisfies `|I| ≤ σ(G)`. -/
theorem no_indep_ge_sigma_add_one_of_deg_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hcard_lo : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α)
    (hcard_hi : Fintype.card α ≤ 3 * secondSmallestDegree G)
    {w : α} (hw2 : G.degree w = 2)
    {I : Finset α} (hw_nI : w ∉ I) (hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ secondSmallestDegree G := by
  classical
  let σ := secondSmallestDegree G
  by_contra hgt
  have hI_ge : σ + 1 ≤ I.card := Nat.lt_of_not_le hgt
  have hcard_nbr : (G.neighborFinset w).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hw2]
  obtain ⟨x, y, hxy, hnbr⟩ := Finset.card_eq_two.mp hcard_nbr
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hw2_lt : G.degree w < secondSmallestDegree G := by omega
  have hdeg_ge : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv =>
    degree_ge_sigma_of_deg_two_dn G hw2_lt hv
  let S : Finset α := (Finset.univ \ I).erase w
  have hw_sdiff : w ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_nI⟩
  have hS_card : S.card + I.card + 1 = Fintype.card α := by
    have h1 := Finset.card_erase_add_one hw_sdiff
    have h2 := Finset.card_sdiff_add_card_inter Finset.univ I
    rw [Finset.univ_inter, Finset.card_univ] at h2
    dsimp only [S]
    omega
  have hS_le : S.card ≤ 2 * σ - 2 := by dsimp only [σ] at *; omega
  have hI_dist2 : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.dist u v = 2 := by
    intro u hu v hv huv
    have hnadj : ¬ G.Adj u v := hI_ind u hu v hv
    by_cases huxy : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases huxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact dist_eq_two_of_adj_adj_not_adj_dn h huv hnadj hwx.symm hwy
      · exact dist_eq_two_of_adj_adj_not_adj_dn h huv hnadj hwy.symm hwx
    · have hu_ne_w : u ≠ w := fun heq => hw_nI (heq ▸ hu)
      have hv_ne_w : v ≠ w := fun heq => hw_nI (heq ▸ hv)
      have hNu_sub_Sw : G.neighborFinset u ⊆ insert w S := by
        intro z hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        by_cases hzw : z = w
        · subst hzw; exact Finset.mem_insert_self _ _
        · have hz_nI : z ∉ I := fun hzI => hI_ind u hu z hzI huz
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_nI⟩⟩)
      have hNv_sub_Sw : G.neighborFinset v ⊆ insert w S := by
        intro z hz
        have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
        by_cases hzw : z = w
        · subst hzw; exact Finset.mem_insert_self _ _
        · have hz_nI : z ∉ I := fun hzI => hI_ind v hv z hzI hvz
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_nI⟩⟩)
      have hsum_er : ((G.neighborFinset u).erase w).card + ((G.neighborFinset v).erase w).card > S.card := by
        have hdu := hdeg_ge u hu_ne_w
        have hdv := hdeg_ge v hv_ne_w
        have hw_u : w ∈ G.neighborFinset u → u = x ∨ u = y := fun hm => by
          have h1 : u ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hm).symm
          simpa using h1
        have hw_v : w ∈ G.neighborFinset v → v = x ∨ v = y := fun hm => by
          have h1 : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hm).symm
          simpa using h1
        by_cases hmu : w ∈ G.neighborFinset u <;> by_cases hmv : w ∈ G.neighborFinset v
        · rcases hw_u hmu with rfl | rfl <;> rcases hw_v hmv with rfl | rfl
          · exact absurd rfl huv
          · exact absurd (Or.inl ⟨rfl, rfl⟩) huxy
          · exact absurd (Or.inr ⟨rfl, rfl⟩) huxy
          · exact absurd rfl huv
        · rw [Finset.card_erase_of_mem hmu, Finset.erase_eq_of_notMem hmv,
            G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
          omega
        · rw [Finset.erase_eq_of_notMem hmu, Finset.card_erase_of_mem hmv,
            G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
          omega
        · rw [Finset.erase_eq_of_notMem hmu, Finset.erase_eq_of_notMem hmv,
            G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
          omega
      have hu_er_sub : (G.neighborFinset u).erase w ⊆ S := fun z hz => by
        obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
        exact Finset.mem_of_mem_insert_of_ne (hNu_sub_Sw hzN) hzw
      have hv_er_sub : (G.neighborFinset v).erase w ⊆ S := fun z hz => by
        obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
        exact Finset.mem_of_mem_insert_of_ne (hNv_sub_Sw hzN) hzw
      have hinter_ne : ((G.neighborFinset u).erase w ∩ (G.neighborFinset v).erase w).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc_un := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
        have hc_le := Finset.card_le_card (Finset.union_subset hu_er_sub hv_er_sub)
        omega
      obtain ⟨m, hm⟩ := hinter_ne
      obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
      have hum : G.Adj u m := (G.mem_neighborFinset u m).mp (Finset.mem_erase.mp hm1).2
      have hmv : G.Adj m v := ((G.mem_neighborFinset v m).mp (Finset.mem_erase.mp hm2).2).symm
      exact dist_eq_two_of_adj_adj_not_adj_dn h huv hnadj hum hmv
  have hposE_eq : ∀ u ∈ I, posEvenDist G u = I.erase u := by
    intro u hu
    have hsub : I.erase u ⊆ posEvenDist G u := by
      intro v hv
      obtain ⟨hvu, hvI⟩ := Finset.mem_erase.mp hv
      exact mem_posEvenDist.mpr ⟨hvu, hI_dist2 u hu v hvI hvu.symm ▸ ⟨1, rfl⟩⟩
    have hc_le := card_posEvenDist_le_sigma G hσ u
    have hc_er : (I.erase u).card + 1 = I.card := Finset.card_erase_add_one hu
    exact (Finset.eq_of_subset_of_card_le hsub (by dsimp only [σ] at hI_ge ⊢; omega)).symm
  have hI_card_eq : I.card = σ + 1 := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hc_le := card_posEvenDist_le_sigma G hσ u
    rw [hposE_eq u hu, Finset.card_erase_of_mem hu] at hc_le
    dsimp only [σ] at *; omega
  have hxy_in_I : x ∈ I ∨ y ∈ I := by
    have hpos_er : 0 < ((I.erase x).erase y).card := by
      have h1 : I.card - 1 ≤ (I.erase x).card := by
        by_cases hx : x ∈ I
        · rw [Finset.card_erase_of_mem hx]
        · rw [Finset.erase_eq_of_notMem hx]; omega
      have h2 : (I.erase x).card - 1 ≤ ((I.erase x).erase y).card := by
        by_cases hy : y ∈ I.erase x
        · rw [Finset.card_erase_of_mem hy]
        · rw [Finset.erase_eq_of_notMem hy]; omega
      omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos_er
    obtain ⟨hu₀_y, hu₀_erx⟩ := Finset.mem_erase.mp hu₀
    obtain ⟨hu₀_x, hu₀_I⟩ := Finset.mem_erase.mp hu₀_erx
    have hu₀_w : u₀ ≠ w := fun heq => hw_nI (heq ▸ hu₀_I)
    have hnu₀w : ¬ G.Adj u₀ w := fun hadj => by
      have hm : u₀ ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w u₀).mpr hadj.symm
      rcases Finset.mem_insert.mp hm with rfl | hu₀'
      · exact hu₀_x rfl
      · exact hu₀_y (Finset.mem_singleton.mp hu₀')
    have hw_nE : w ∉ posEvenDist G u₀ := by
      rw [hposE_eq u₀ hu₀_I]; exact fun hm => hw_nI (Finset.mem_of_mem_erase hm)
    have hdu₀w_odd : ¬ Even (G.dist u₀ w) := fun hev =>
      hw_nE (mem_posEvenDist.mpr ⟨hu₀_w.symm, hev⟩)
    have hdu₀w_pos : 0 < G.dist u₀ w := h.pos_dist_of_ne hu₀_w
    have hdu₀w_ne1 : G.dist u₀ w ≠ 1 := by
      rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnu₀w
    have hdu₀w_ne2 : G.dist u₀ w ≠ 2 := fun h2 => hdu₀w_odd (h2 ▸ ⟨1, rfl⟩)
    have hdu₀w_ge3 : 3 ≤ G.dist u₀ w := by omega
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u₀ w
    let z := q.getVert (q.length - 1)
    have hzw : G.Adj z w := by
      have ha := q.adj_getVert_succ (i := q.length - 1) (by omega)
      have hlen_eq : q.getVert (q.length - 1 + 1) = w := by
        rw [show q.length - 1 + 1 = q.length by omega, Walk.getVert_length]
      rwa [hlen_eq] at ha
    have hdz : G.dist u₀ z = q.length - 1 := dist_getVert_of_shortest hq (by omega)
    have hdz_pos : 0 < G.dist u₀ z := by omega
    have hdz_even : Even (G.dist u₀ z) := by
      rw [hdz]
      rcases Nat.even_or_odd (G.dist u₀ w) with hev | ⟨k, hk⟩
      · exact absurd hev hdu₀w_odd
      · rw [hq, hk]
        exact ⟨k, by omega⟩
    have hz_ne_u₀ : z ≠ u₀ := fun heq => by rw [heq, SimpleGraph.dist_self] at hdz_pos; omega
    have hz_E : z ∈ posEvenDist G u₀ := mem_posEvenDist.mpr ⟨hz_ne_u₀, hdz_even⟩
    rw [hposE_eq u₀ hu₀_I] at hz_E
    have hz_I : z ∈ I := Finset.mem_of_mem_erase hz_E
    have hz_nbr : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hzw.symm
    rcases Finset.mem_insert.mp hz_nbr with rfl | hz'
    · exact Or.inl hz_I
    · exact Or.inr ((Finset.mem_singleton.mp hz') ▸ hz_I)
  by_cases hadj_xy : G.Adj x y
  · rcases hxy_in_I with hxI | hyI
    · have hy_nI : y ∉ I := fun hyI => hI_ind x hxI y hyI hadj_xy
      exact indep_deg_two_adj_xy_absurd G h hσ hcard_lo hxy hnbr hw_nI hxI hy_nI hposE_eq
    · have hx_nI : x ∉ I := fun hxI => hI_ind x hxI y hyI hadj_xy
      exact indep_deg_two_adj_xy_absurd G h hσ hcard_lo hxy.symm
        (by rw [hnbr, Finset.pair_comm]) hw_nI hyI hx_nI hposE_eq
  · have hxI : x ∈ I := by
      rcases hxy_in_I with hxI | hyI
      · exact hxI
      · have hy_ne_x : y ≠ x := hxy.symm
        have hd2 : G.dist y x = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hy_ne_x (fun hyx => hadj_xy hyx.symm) hwy.symm hwx
        have hx_E : x ∈ posEvenDist G y := mem_posEvenDist.mpr ⟨hxy, hd2 ▸ ⟨1, rfl⟩⟩
        rw [hposE_eq y hyI] at hx_E
        exact Finset.mem_of_mem_erase hx_E
    have hyI : y ∈ I := by
      have hd2 : G.dist x y = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hxy hadj_xy hwx.symm hwy
      have hy_E : y ∈ posEvenDist G x := mem_posEvenDist.mpr ⟨hxy.symm, hd2 ▸ ⟨1, rfl⟩⟩
      rw [hposE_eq x hxI] at hy_E
      exact Finset.mem_of_mem_erase hy_E
    let S₀ : Finset α := (G.neighborFinset x ∪ G.neighborFinset y) ∩ S
    have hno_cross_u : ∀ u ∈ I, ∀ s ∈ S \ G.neighborFinset u, ∀ t ∈ G.neighborFinset u ∩ S, ¬ G.Adj s t := by
      intro u hu s hs t ht hst
      obtain ⟨hs_S, hs_nNu⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨ht_Nu, _⟩ := Finset.mem_inter.mp ht
      have hs_nI : s ∉ I := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hs_S)).2
      have hsu_ne : s ≠ u := fun heq => hs_nI (heq ▸ hu)
      have hnus : ¬ G.Adj u s := fun hadj => hs_nNu ((G.mem_neighborFinset u s).mpr hadj)
      have hut : G.Adj u t := (G.mem_neighborFinset u t).mp ht_Nu
      have hd2 : G.dist u s = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hsu_ne.symm hnus hut hst.symm
      have hs_E : s ∈ posEvenDist G u := mem_posEvenDist.mpr ⟨hsu_ne, hd2 ▸ ⟨1, rfl⟩⟩
      rw [hposE_eq u hu] at hs_E
      exact hs_nI (Finset.mem_of_mem_erase hs_E)
    have hno_cross : ∀ s ∈ S \ S₀, ∀ t ∈ S₀, ¬ G.Adj s t := by
      intro s hs t ht hst
      obtain ⟨hs_S, hs_nS₀⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨ht_un, ht_S⟩ := Finset.mem_inter.mp ht
      have hs_nNu : ∀ u, u = x ∨ u = y → s ∉ G.neighborFinset u := by
        rintro u (rfl | rfl) hmem
        · exact hs_nS₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hmem, hs_S⟩)
        · exact hs_nS₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hmem, hs_S⟩)
      rcases Finset.mem_union.mp ht_un with htx | hty
      · exact hno_cross_u x hxI s (Finset.mem_sdiff.mpr ⟨hs_S, hs_nNu x (Or.inl rfl)⟩)
          t (Finset.mem_inter.mpr ⟨htx, ht_S⟩) hst
      · exact hno_cross_u y hyI s (Finset.mem_sdiff.mpr ⟨hs_S, hs_nNu y (Or.inr rfl)⟩)
          t (Finset.mem_inter.mpr ⟨hty, ht_S⟩) hst
    have hBx_eq : G.neighborFinset x \ {w, y} = G.neighborFinset x ∩ S := by
      ext z
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter,
        Finset.mem_erase, Finset.mem_univ, true_and, not_or]
      refine ⟨fun ⟨hzx, hzw, hzy⟩ => ⟨hzx, hzw, fun hzI => hI_ind x hxI z hzI ((G.mem_neighborFinset x z).mp hzx)⟩,
        fun ⟨hzx, hzw, hz_nI⟩ => ⟨hzx, hzw, fun hzy => hz_nI (hzy ▸ hyI)⟩⟩
    have hBy_eq : G.neighborFinset y \ {w, x} = G.neighborFinset y ∩ S := by
      ext z
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter,
        Finset.mem_erase, Finset.mem_univ, true_and, not_or]
      refine ⟨fun ⟨hzy, hzw, hzx⟩ => ⟨hzy, hzw, fun hzI => hI_ind y hyI z hzI ((G.mem_neighborFinset y z).mp hzy)⟩,
        fun ⟨hzy, hzw, hz_nI⟩ => ⟨hzy, hzw, fun hzx => hz_nI (hzx ▸ hxI)⟩⟩
    have hnot_sub_yx : ¬ (G.neighborFinset y \ {w, x} ⊆ G.neighborFinset x \ {w, y}) := fun hsub =>
      have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm
        (by rw [hnbr, Finset.pair_comm]) hsub
      by omega
    obtain ⟨zy, hzy⟩ := Finset.not_subset.mp hnot_sub_yx
    rw [hBy_eq, hBx_eq] at hzy
    have hBx_card : σ - 1 ≤ (G.neighborFinset x ∩ S).card := by
      rw [← hBx_eq]
      have h1 : (G.neighborFinset x \ {w, y}) = (G.neighborFinset x).erase w := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
        refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
        rw [heq] at hz; exact hadj_xy ((G.mem_neighborFinset x y).mp hz)
      rw [h1, Finset.card_erase_of_mem ((G.mem_neighborFinset x w).mpr hwx.symm),
        G.card_neighborFinset_eq_degree]
      have := hdeg_ge x hwx.ne.symm
      omega
    have hS₀_eq : S₀ = (G.neighborFinset x ∩ S) ∪ (G.neighborFinset y ∩ S) := by
      ext z; simp only [S₀, Finset.mem_inter, Finset.mem_union]; tauto
    have hS₀_ge : σ ≤ S₀.card := by
      have hsub : insert zy (G.neighborFinset x ∩ S) ⊆ S₀ := by
        intro z hz
        rw [hS₀_eq]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_union_right _ hzy.1
        · exact Finset.mem_union_left _ hz'
      have hzy_nmem : zy ∉ G.neighborFinset x ∩ S := hzy.2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hzy_nmem] at hc
      omega
    have hS₀_sub_Ew : S₀ ⊆ posEvenDist G w := by
      intro z hz
      obtain ⟨hz_un, hz_S⟩ := Finset.mem_inter.mp hz
      have hz_ne_w : z ≠ w := (Finset.mem_erase.mp hz_S).1
      have hnzw : ¬ G.Adj w z := fun hadj => by
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj
        have hz_nI : z ∉ I := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz_S)).2
        rcases Finset.mem_insert.mp hm with rfl | hz'
        · exact hz_nI hxI
        · exact hz_nI ((Finset.mem_singleton.mp hz') ▸ hyI)
      rcases Finset.mem_union.mp hz_un with hzx | hzy'
      · have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzx
        have hd2 : G.dist w z = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hz_ne_w.symm hnzw hwx hxz
        exact mem_posEvenDist.mpr ⟨hz_ne_w, hd2 ▸ ⟨1, rfl⟩⟩
      · have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy'
        have hd2 : G.dist w z = 2 := dist_eq_two_of_adj_adj_not_adj_dn h hz_ne_w.symm hnzw hwy hyz
        exact mem_posEvenDist.mpr ⟨hz_ne_w, hd2 ▸ ⟨1, rfl⟩⟩
    have hEw_eq : posEvenDist G w = S₀ :=
      (Finset.eq_of_subset_of_card_le hS₀_sub_Ew (by
        have := card_posEvenDist_le_sigma G hσ w
        dsimp only [σ] at hS₀_ge ⊢
        omega)).symm
    have hS₀_card : S₀.card = σ := by
      have := card_posEvenDist_le_sigma G hσ w
      rw [hEw_eq] at this
      dsimp only [σ] at hS₀_ge ⊢; omega
    have hdiff_pos : 0 < (S \ S₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter S S₀
      have h2 : S₀ ⊆ S := Finset.inter_subset_right
      rw [Finset.inter_eq_right.mpr h2] at h1
      dsimp only [σ] at *; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hs_S, hs_nS₀⟩ := Finset.mem_sdiff.mp hs
    have hs_ne_w : s ≠ w := (Finset.mem_erase.mp hs_S).1
    have hs_nI : s ∉ I := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hs_S)).2
    have hnws : ¬ G.Adj w s := fun hadj => by
      have hm : s ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w s).mpr hadj
      rcases Finset.mem_insert.mp hm with rfl | hs'
      · exact hs_nI hxI
      · exact hs_nI ((Finset.mem_singleton.mp hs') ▸ hyI)
    have hdw_pos : 0 < G.dist w s := h.pos_dist_of_ne hs_ne_w.symm
    have hdw_ne1 : G.dist w s ≠ 1 := by rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnws
    have hdw_ne2 : G.dist w s ≠ 2 := fun h2 =>
      hs_nS₀ (hEw_eq ▸ mem_posEvenDist.mpr ⟨hs_ne_w, h2 ▸ ⟨1, rfl⟩⟩)
    have hdw_ne3 : G.dist w s ≠ 3 := by
      intro h3
      obtain ⟨r, hr⟩ := h.exists_walk_length_eq_dist w s
      have hr3 : r.length = 3 := hr.trans h3
      let t := r.getVert 2
      have hts : G.Adj t s := by
        have ha := r.adj_getVert_succ (i := 2) (by omega)
        have hl3 : r.getVert 3 = s := by rw [← hr3, Walk.getVert_length]
        rwa [hl3] at ha
      have hdt : G.dist w t = 2 := dist_getVert_of_shortest hr (by omega)
      have htw : t ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdt; omega
      have ht_S₀ : t ∈ S₀ := hEw_eq ▸ mem_posEvenDist.mpr ⟨htw, hdt ▸ ⟨1, rfl⟩⟩
      exact hno_cross s hs t ht_S₀ hts.symm
    have hdw_ge4 : 4 ≤ G.dist w s := by omega
    obtain ⟨r, hr⟩ := h.exists_walk_length_eq_dist w s
    let z4 := r.getVert 4
    have hd4 : G.dist w z4 = 4 := dist_getVert_of_shortest hr (by omega)
    have hz4_ne : z4 ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd4; omega
    have hz4_S₀ : z4 ∈ S₀ := hEw_eq ▸ mem_posEvenDist.mpr ⟨hz4_ne, hd4 ▸ ⟨2, rfl⟩⟩
    obtain ⟨hz4_un, _⟩ := Finset.mem_inter.mp hz4_S₀
    have hd4_le2 : G.dist w z4 ≤ 2 := by
      rcases Finset.mem_union.mp hz4_un with hzx | hzy'
      · exact SimpleGraph.dist_le (Walk.cons hwx (Walk.cons ((G.mem_neighborFinset x z4).mp hzx) .nil))
      · exact SimpleGraph.dist_le (Walk.cons hwy (Walk.cons ((G.mem_neighborFinset y z4).mp hzy') .nil))
    omega

/-! ## Section 2: `SimpleCycle` Infrastructure & `|C| ≥ 2σ` Circumference Bound -/

/-- A simple cycle in `G` represented by `len ≥ 3` distinct vertices `verts : Fin len → α`
with consecutive modular adjacency. -/
structure SimpleCycle (G : SimpleGraph α) where
  len : ℕ
  hlen : 3 ≤ len
  verts : Fin len → α
  inj : Function.Injective verts
  adj_succ : ∀ i : Fin len,
    G.Adj (verts i) (verts ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)

omit [Fintype α] [DecidableEq α] in
lemma SimpleCycle.adj_pred {G : SimpleGraph α} (C : SimpleCycle G) (i : Fin C.len) :
    G.Adj (C.verts ⟨(i.val + C.len - 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩) (C.verts i) := by
  have hm : 0 < C.len := by have := C.hlen; omega
  let j : Fin C.len := ⟨(i.val + C.len - 1) % C.len, Nat.mod_lt _ hm⟩
  have hmod : (j.val + 1) % C.len = i.val := by
    dsimp only [j]
    have h2 : ((i.val + C.len - 1) % C.len + 1) % C.len = (i.val + C.len) % C.len := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      have := C.hlen
      omega
    rw [h2]
    have hi := i.isLt
    rw [show i.val + C.len = C.len * 1 + i.val by omega, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hi
  have hj_eq : (⟨(j.val + 1) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = i := Fin.ext hmod
  simpa [hj_eq] using C.adj_succ j

omit [Fintype α] in
def SimpleCycle.vertSet {G : SimpleGraph α} (C : SimpleCycle G) : Finset α :=
  Finset.univ.image C.verts

omit [Fintype α] in
lemma SimpleCycle.card_vertSet {G : SimpleGraph α} (C : SimpleCycle G) :
    C.vertSet.card = C.len := by
  dsimp only [SimpleCycle.vertSet]
  rw [Finset.card_image_of_injective _ C.inj, Finset.card_fin]

omit [Fintype α] in
lemma SimpleCycle.mem_vertSet {G : SimpleGraph α} (C : SimpleCycle G) {v : α} :
    v ∈ C.vertSet ↔ ∃ i : Fin C.len, C.verts i = v := by
  simp [SimpleCycle.vertSet]

omit [Fintype α] [DecidableEq α] in
/-- Construct a `SimpleCycle` from a simple path `r : G.Walk u v` of length `≥ 2`
together with the closing edge `v ~ u`. -/
def SimpleCycle.ofPath {G : SimpleGraph α} {u v : α} (r : G.Walk u v)
    (hr : r.IsPath) (hlen : 2 ≤ r.length) (hclose : G.Adj v u) : SimpleCycle G where
  len := r.length + 1
  hlen := by omega
  verts i := r.getVert i.val
  inj i j hij := Fin.ext (getVert_inj_of_isPath hr (by omega) (by omega) hij)
  adj_succ i := by
    by_cases hlast : i.val = r.length
    · have hmod : (i.val + 1) % (r.length + 1) = 0 := by rw [hlast, Nat.mod_self]
      have hi_eq : r.getVert i.val = v := by rw [hlast, Walk.getVert_length]
      have h0_eq : r.getVert ((i.val + 1) % (r.length + 1)) = u := by
        rw [hmod, Walk.getVert_zero]
      dsimp only
      rw [hi_eq, h0_eq]
      exact hclose
    · have hilt : i.val < r.length := by omega
      have hmod : (i.val + 1) % (r.length + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only
      rw [hmod]
      exact r.adj_getVert_succ hilt

omit [Fintype α] in
lemma SimpleCycle.vertSet_ofPath {G : SimpleGraph α} {u v : α} (r : G.Walk u v)
    (hr : r.IsPath) (hlen : 2 ≤ r.length) (hclose : G.Adj v u) :
    (SimpleCycle.ofPath r hr hlen hclose).vertSet = r.support.toFinset := by
  ext z
  simp only [SimpleCycle.mem_vertSet, SimpleCycle.ofPath, List.mem_toFinset,
    Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, rfl, by omega⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨⟨t, by omega⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
private lemma add_mod_succ_eq_dn (a m : ℕ) : (a % m + 1) % m = (a + 1) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

omit [Fintype α] [DecidableEq α] in
/-- Walk along `C` clockwise for `k < C.len` steps starting at index `start`. -/
def SimpleCycle.arcWalk {G : SimpleGraph α} (C : SimpleCycle G) :
    ∀ (start k : ℕ), k < C.len →
      G.Walk (C.verts ⟨start % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩)
             (C.verts ⟨(start + k) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩)
  | start, 0, _ =>
      Walk.copy Walk.nil rfl (congrArg C.verts (Fin.ext (congrArg (· % C.len) (Nat.add_zero start)).symm))
  | start, k + 1, hk =>
      Walk.cons
        (by
          have hm : 0 < C.len := by have := C.hlen; omega
          have := C.adj_succ ⟨start % C.len, Nat.mod_lt _ hm⟩
          have hidx : (⟨((start % C.len) + 1) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) =
              ⟨(start + 1) % C.len, Nat.mod_lt _ hm⟩ := Fin.ext (add_mod_succ_eq_dn start C.len)
          simpa [hidx] using this)
        ((C.arcWalk (start + 1) k (by omega)).copy rfl
          (congrArg C.verts (Fin.ext (congrArg (· % C.len) (by omega)))))

omit [Fintype α] [DecidableEq α] in
lemma SimpleCycle.arcWalk_length {G : SimpleGraph α} (C : SimpleCycle G) :
    ∀ (start k : ℕ) (hk : k < C.len), (C.arcWalk start k hk).length = k
  | _, 0, _ => by simp [SimpleCycle.arcWalk]
  | start, k + 1, hk => by
      have ih := C.arcWalk_length (start + 1) k (by omega)
      simp only [SimpleCycle.arcWalk, Walk.length_cons, Walk.length_copy, ih]

omit [Fintype α] [DecidableEq α] in
lemma SimpleCycle.arcWalk_getVert {G : SimpleGraph α} (C : SimpleCycle G) :
    ∀ (start k : ℕ) (hk : k < C.len) (t : ℕ), t ≤ k →
      (C.arcWalk start k hk).getVert t =
        C.verts ⟨(start + t) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩
  | start, 0, _, t, ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      simp [SimpleCycle.arcWalk]
  | start, k + 1, hk, 0, _ => by
      simp [SimpleCycle.arcWalk]
  | start, k + 1, hk, t + 1, ht => by
      have ih := C.arcWalk_getVert (start + 1) k (by omega) t (by omega)
      simp only [SimpleCycle.arcWalk, Walk.getVert_cons_succ, Walk.getVert_copy]
      rw [ih]
      exact congrArg C.verts (Fin.ext (congrArg (· % C.len) (by omega)))

omit [Fintype α] [DecidableEq α] in
lemma SimpleCycle.arcWalk_mem_support {G : SimpleGraph α} (C : SimpleCycle G)
    (start k : ℕ) (hk : k < C.len) (z : α) :
    z ∈ (C.arcWalk start k hk).support ↔
      ∃ t ≤ k, C.verts ⟨(start + t) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩ = z := by
  rw [Walk.mem_support_iff_exists_getVert, C.arcWalk_length start k hk]
  constructor
  · rintro ⟨t, ht_eq, ht_le⟩
    exact ⟨t, ht_le, (C.arcWalk_getVert start k hk t ht_le).symm.trans ht_eq⟩
  · rintro ⟨t, ht_le, ht_eq⟩
    exact ⟨t, (C.arcWalk_getVert start k hk t ht_le).trans ht_eq, ht_le⟩

omit [Fintype α] [DecidableEq α] in
private lemma mod_add_ne_mod_of_pos_lt_dn (a d m : ℕ) (hd0 : 0 < d) (hdm : d < m) :
    a % m ≠ (a + d) % m := by
  intro heq
  have hm : 0 < m := by omega
  have h1 : (a + d) % m = (a % m + d) % m := by
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1] at heq
  set r := a % m
  have hr : r < m := Nat.mod_lt a hm
  by_cases hlt : r + d < m
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hlt2 : r + d - m < m := by omega
    rw [show r + d = m * 1 + (r + d - m) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hlt2] at heq
    omega

omit [Fintype α] [DecidableEq α] in
lemma SimpleCycle.arcWalk_isPath {G : SimpleGraph α} (C : SimpleCycle G) :
    ∀ (start k : ℕ) (hk : k < C.len), (C.arcWalk start k hk).IsPath
  | _, 0, _ => by
      refine Walk.IsPath.mk' ?_
      simp [SimpleCycle.arcWalk]
  | start, k + 1, hk => by
      have ih := C.arcWalk_isPath (start + 1) k (by omega)
      simp only [SimpleCycle.arcWalk]
      refine Walk.IsPath.cons (Walk.IsPath.mk' (by rw [Walk.support_copy]; exact ih.support_nodup)) ?_
      rw [Walk.support_copy, C.arcWalk_mem_support]
      rintro ⟨t, ht_le, ht_eq⟩
      have hinj := Fin.val_eq_of_eq (C.inj ht_eq)
      dsimp only at hinj
      exact mod_add_ne_mod_of_pos_lt_dn start (1 + t) C.len (by omega) (by omega)
        (hinj.symm.trans (by congr 1; omega))

omit [Fintype α] in
lemma SimpleCycle.arcWalk_mem_vertSet {G : SimpleGraph α} (C : SimpleCycle G)
    (start k : ℕ) (hk : k < C.len) {z : α} (hz : z ∈ (C.arcWalk start k hk).support) :
    z ∈ C.vertSet := by
  obtain ⟨t, _, rfl⟩ := (C.arcWalk_mem_support start k hk z).mp hz
  exact C.mem_vertSet.mpr ⟨_, rfl⟩

private lemma walk_isHamiltonian_of_length_eq_card_sub_one_dn {G : SimpleGraph α} {a b : α}
    (p : G.Walk a b) (hp : p.IsPath) (hlen : p.length + 1 = Fintype.card α) :
    p.IsHamiltonian := by
  have hcard : p.support.toFinset.card = Fintype.card α := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact Walk.IsPath.isHamiltonian_of_mem hp fun v => by
    rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ v

/-- If a `SimpleCycle` `C` avoids `w` and covers `V(G) \ {w}`, and `w` has a neighbor on `C`,
then `G` admits a Hamiltonian path. -/
lemma hamiltonian_of_cycle_avoiding_deg_two {G : SimpleGraph α}
    (C : SimpleCycle G) {w : α} (havoid : ∀ i : Fin C.len, C.verts i ≠ w)
    (hlen : C.len + 1 = Fintype.card α) {i₀ : Fin C.len} (hadj : G.Adj w (C.verts i₀)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hk : C.len - 1 < C.len := by have := C.hlen; omega
  let arc := C.arcWalk i₀.val (C.len - 1) hk
  have harc_p : arc.IsPath := C.arcWalk_isPath i₀.val (C.len - 1) hk
  have hstart : (⟨i₀.val % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩ : Fin C.len) = i₀ :=
    Fin.ext (Nat.mod_eq_of_lt i₀.isLt)
  let arc' : G.Walk (C.verts i₀) _ := arc.copy (congrArg C.verts hstart) rfl
  have harc'_p : arc'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact harc_p.support_nodup)
  have harc'_len : arc'.length = C.len - 1 := by
    rw [Walk.length_copy]; exact C.arcWalk_length i₀.val (C.len - 1) hk
  have hw_n : w ∉ arc'.support := fun hm => by
    rw [Walk.support_copy] at hm
    obtain ⟨t, _, ht_eq⟩ := (C.arcWalk_mem_support i₀.val (C.len - 1) hk w).mp hm
    exact havoid _ ht_eq
  let p := Walk.cons hadj arc'
  have hp : p.IsPath := Walk.IsPath.cons harc'_p hw_n
  have hp_len : p.length + 1 = Fintype.card α := by
    rw [Walk.length_cons, harc'_len]; have := C.hlen; omega
  exact ⟨w, _, p, walk_isHamiltonian_of_length_eq_card_sub_one_dn p hp hp_len⟩

/-- If `C` avoids `w` and `x` (`w ≠ x`), `|C| = |V(G)| - 2`, `G.Adj x w`, and `w` has a
neighbor on `C`, then `G` admits a Hamiltonian path. -/
lemma hamiltonian_of_cycle_missing_one_nbr {G : SimpleGraph α}
    (C : SimpleCycle G) {w x : α} (havoid : ∀ i : Fin C.len, C.verts i ≠ w)
    (hx_nC : x ∉ C.vertSet) (hxw : x ≠ w) (hlen : C.len + 2 = Fintype.card α)
    (hadj_xw : G.Adj x w) {i₀ : Fin C.len} (hadj_wy : G.Adj w (C.verts i₀)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hk : C.len - 1 < C.len := by have := C.hlen; omega
  let arc := C.arcWalk i₀.val (C.len - 1) hk
  have harc_p : arc.IsPath := C.arcWalk_isPath i₀.val (C.len - 1) hk
  have hstart : (⟨i₀.val % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩ : Fin C.len) = i₀ :=
    Fin.ext (Nat.mod_eq_of_lt i₀.isLt)
  let arc' : G.Walk (C.verts i₀) _ := arc.copy (congrArg C.verts hstart) rfl
  have harc'_p : arc'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact harc_p.support_nodup)
  have harc'_len : arc'.length = C.len - 1 := by
    rw [Walk.length_copy]; exact C.arcWalk_length i₀.val (C.len - 1) hk
  have hw_n : w ∉ arc'.support := fun hm => by
    rw [Walk.support_copy] at hm
    obtain ⟨t, _, ht_eq⟩ := (C.arcWalk_mem_support i₀.val (C.len - 1) hk w).mp hm
    exact havoid _ ht_eq
  let p₁ := Walk.cons hadj_wy arc'
  have hp₁ : p₁.IsPath := Walk.IsPath.cons harc'_p hw_n
  have hx_n : x ∉ p₁.support := by
    intro hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hxw rfl
    · rw [Walk.support_copy] at hm'
      exact hx_nC (C.arcWalk_mem_vertSet i₀.val (C.len - 1) hk hm')
  let p := Walk.cons hadj_xw p₁
  have hp : p.IsPath := Walk.IsPath.cons hp₁ hx_n
  have hp_len : p.length + 1 = Fintype.card α := by
    simp only [p, p₁, Walk.length_cons, harc'_len]; have := C.hlen; omega
  exact ⟨x, _, p, walk_isHamiltonian_of_length_eq_card_sub_one_dn p hp hp_len⟩

/-- If `C` avoids `{w, x, y}`, `|C| = |V(G)| - 3`, `w ~ x`, `w ~ y`, and `x ~ C.verts i`,
`y ~ C.verts (i + 1)`, then `G` admits a Hamiltonian path. -/
lemma hamiltonian_of_cycle_missing_two_nbrs_adj_succ {G : SimpleGraph α}
    (C : SimpleCycle G) {w x y : α}
    (havoid : ∀ i : Fin C.len, C.verts i ≠ w)
    (hx_nC : x ∉ C.vertSet) (hy_nC : y ∉ C.vertSet)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hlen : C.len + 3 = Fintype.card α)
    (hwx : G.Adj w x) (_hwy : G.Adj w y)
    {i : Fin C.len} (hxi : G.Adj x (C.verts i))
    (hyj : G.Adj y (C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hm : 0 < C.len := by have := C.hlen; omega
  have hk : C.len - 1 < C.len := by have := C.hlen; omega
  let arc := (C.arcWalk (i.val + 1) (C.len - 1) hk).reverse
  have harc_p : arc.IsPath := (C.arcWalk_isPath (i.val + 1) (C.len - 1) hk).reverse
  have hmod_start : (i.val + 1 + (C.len - 1)) % C.len = i.val := by
    rw [show i.val + 1 + (C.len - 1) = C.len * 1 + i.val by have := C.hlen; omega,
      Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt i.isLt
  have hstart_fin : (⟨(i.val + 1 + (C.len - 1)) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = i :=
    Fin.ext hmod_start
  let arc' : G.Walk (C.verts i) (C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ hm⟩) :=
    arc.copy (congrArg C.verts hstart_fin) rfl
  have harc'_p : arc'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact harc_p.support_nodup)
  have harc'_len : arc'.length = C.len - 1 := by
    rw [Walk.length_copy]; simpa [arc] using C.arcWalk_length (i.val + 1) (C.len - 1) hk
  have harc'_subC : ∀ z ∈ arc'.support, z ∈ C.vertSet := fun z hz => by
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
    exact C.arcWalk_mem_vertSet (i.val + 1) (C.len - 1) hk hz
  let q_end : G.Walk (C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ hm⟩) y :=
    Walk.cons hyj.symm .nil
  have hdisj : ∀ z ∈ arc'.support, z ∈ q_end.support →
      z = C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ hm⟩ := by
    intro z hz1 hz2
    simp only [q_end, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz2
    rcases hz2 with rfl | hzy
    · rfl
    · exact absurd (hzy ▸ harc'_subC z hz1) hy_nC
  obtain ⟨r₁, hr₁_supp⟩ := append_isPath_of_disjoint_dn harc'_p
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hyj.ne.symm])) hdisj
  have hx_nr1 : x ∉ (arc'.append q_end).support := fun hm' => by
    rcases (hr₁_supp x).mp hm' with h1 | h2
    · exact hx_nC (harc'_subC x h1)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with heq | heq
      · exact hx_nC (heq ▸ C.mem_vertSet.mpr ⟨_, rfl⟩)
      · exact hxy heq
  let r₂ := Walk.cons hxi (arc'.append q_end)
  have hr₂ : r₂.IsPath := Walk.IsPath.cons r₁ hx_nr1
  have hw_nr2 : w ∉ r₂.support := fun hm' => by
    rw [Walk.support_cons, List.mem_cons] at hm'
    rcases hm' with rfl | hm''
    · exact hxw.symm rfl
    · rcases (hr₁_supp w).mp hm'' with h1 | h2
      · obtain ⟨k₀, hk₀⟩ := C.mem_vertSet.mp (harc'_subC w h1)
        exact havoid k₀ hk₀
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with heq | heq
        · exact havoid _ heq.symm
        · exact hyw.symm heq
  let p := Walk.cons hwx r₂
  have hp : p.IsPath := Walk.IsPath.cons hr₂ hw_nr2
  have hp_len : p.length + 1 = Fintype.card α := by
    simp only [p, r₂, Walk.length_cons, Walk.length_append, harc'_len, q_end, Walk.length_nil]
    have := C.hlen; omega
  exact ⟨w, y, p, walk_isHamiltonian_of_length_eq_card_sub_one_dn p hp hp_len⟩

/-! ### Longest-Cycle `|C| ≥ 2σ` Circumference Machinery -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_crossing_edge_split_dn {G : SimpleGraph α} {S : Set α}
    (P : α → Prop) [DecidablePred P] :
    ∀ {u v : {z : α // z ∈ S}}, (G.induce S).Walk u v →
      P u.val → ¬ P v.val →
      ∃ a b : α, a ∈ S ∧ b ∈ S ∧ P a ∧ ¬ P b ∧ G.Adj a b
  | _, _, .nil, ha, hnb => absurd ha hnb
  | u, v, .cons (v := m) hum q', hu, hnv => by
      by_cases hm : P m.val
      · exact walk_crossing_edge_split_dn P q' hm hnv
      · exact ⟨u.val, m.val, u.property, m.property, hu, hm, hum⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_getVert_append_left_dn {G : SimpleGraph α} :
    ∀ {u v w : α} (p₁ : G.Walk u v) (p₂ : G.Walk v w) (t : ℕ), t ≤ p₁.length →
      (p₁.append p₂).getVert t = p₁.getVert t
  | _, _, _, .nil, _, t, ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; simp
  | _, _, _, .cons hadj p₁', p₂, 0, _ => rfl
  | _, _, _, .cons hadj p₁', p₂, t + 1, ht => by
      simp only [Walk.cons_append, Walk.getVert_cons_succ]
      exact walk_getVert_append_left_dn p₁' p₂ t (by simp only [Walk.length_cons] at ht; omega)

omit [Fintype α] [DecidableEq α] in
private lemma walk_getVert_append_right_dn {G : SimpleGraph α} :
    ∀ {u v w : α} (p₁ : G.Walk u v) (p₂ : G.Walk v w) (t : ℕ),
      (p₁.append p₂).getVert (p₁.length + t) = p₂.getVert t
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons hadj p₁', p₂, t => by
      simp only [Walk.length_cons, Nat.add_right_comm, Walk.cons_append, Walk.getVert_cons_succ]
      exact walk_getVert_append_right_dn p₁' p₂ t

omit [Fintype α] [DecidableEq α] in
private lemma hamPath_avoiding_prefix_rev_dn {G : SimpleGraph α}
    {w : α} {L : ℕ} {a₀ b₀ : α} {p : G.Walk a₀ b₀}
    (hp : p.IsPath) (hlen : p.length = L) (hw : w ∉ p.support)
    {k : ℕ} (hk_lt : k < L) (hadj : G.Adj (p.getVert 0) (p.getVert (k + 1))) :
    ∃ p' : G.Walk (p.getVert k) b₀,
      p'.IsPath ∧ p'.length = L ∧ w ∉ p'.support ∧
      (∀ t ≤ k, p'.getVert t = p.getVert (k - t)) ∧
      (∀ t, k + 1 ≤ t → t ≤ L → p'.getVert t = p.getVert t) := by
  obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_p, hget1, hget2⟩ :=
    walk_split_at_path p k (by omega)
  have hp_nodup : (p₁.support ++ p₂.support).Nodup := hsupp_p ▸ hp.support_nodup
  have hp₁_p : p₁.IsPath := Walk.IsPath.mk' hp_nodup.of_append_left
  have hp₂_p : p₂.IsPath := Walk.IsPath.mk' hp_nodup.of_append_right
  have hadj0 : G.Adj a₀ (p.getVert (k + 1)) := by simpa [Walk.getVert_zero] using hadj
  have hdisj12 : ∀ z ∈ p₁.reverse.support, z ∈ p₂.support → False := fun z hz1 hz2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    exact ((List.nodup_append.mp hp_nodup).2.2 z hz1 z hz2) rfl
  have ha0_np2 : a₀ ∉ p₂.support := fun hm =>
    hdisj12 a₀ (by rw [Walk.support_reverse, List.mem_reverse]; exact p₁.start_mem_support) hm
  let q : G.Walk a₀ b₀ := Walk.cons hadj0 p₂
  have hq_p : q.IsPath := Walk.IsPath.cons hp₂_p ha0_np2
  have hdisj1q : ∀ z ∈ p₁.reverse.support, z ∈ q.support → z = a₀ := by
    intro z hz1 hzq
    rw [Walk.support_cons, List.mem_cons] at hzq
    rcases hzq with rfl | hz2
    · rfl
    · exact False.elim (hdisj12 z hz1 hz2)
  obtain ⟨hp'_p, hp'_supp⟩ := append_isPath_of_disjoint_dn hp₁_p.reverse hq_p hdisj1q
  let p' : G.Walk (p.getVert k) b₀ := p₁.reverse.append q
  have hp'_len : p'.length = L := by
    simp only [p', q, Walk.length_append, Walk.length_reverse, Walk.length_cons, hp₁_len, hp₂_len]
    omega
  have hw_np' : w ∉ p'.support := fun hm => by
    rcases (hp'_supp w).mp hm with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      exact hw (hsupp_p ▸ List.mem_append_left _ h1)
    · rw [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact hw p.start_mem_support
      · exact hw (hsupp_p ▸ List.mem_append_right _ h2')
  have hleft : ∀ t ≤ k, p'.getVert t = p.getVert (k - t) := by
    intro t ht
    have ht_rev : t ≤ p₁.reverse.length := by rw [Walk.length_reverse, hp₁_len]; exact ht
    rw [show p'.getVert t = p₁.reverse.getVert t from walk_getVert_append_left_dn p₁.reverse q t ht_rev,
      Walk.getVert_reverse, hp₁_len]
    exact hget1 (k - t) (by omega)
  have hright : ∀ t, k + 1 ≤ t → t ≤ L → p'.getVert t = p.getVert t := by
    intro t ht_lo ht_hi
    have hlen_rev : p₁.reverse.length = k := by rw [Walk.length_reverse, hp₁_len]
    have ht_eq : p₁.reverse.length + (t - k) = t := by omega
    have hgetR := walk_getVert_append_right_dn p₁.reverse q (t - k)
    rw [ht_eq] at hgetR
    rw [hgetR, show t - k = (t - k - 1) + 1 by omega]
    simp only [q, Walk.getVert_cons_succ]
    rw [hget2 (t - k - 1) (by omega)]
    congr 1; omega
  exact ⟨p', hp'_p, hp'_len, hw_np', hleft, hright⟩

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_bounds_dn {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

omit [Fintype α] [DecidableEq α] in
private lemma hamPath_leftPath_dn {G : SimpleGraph α}
    {L : ℕ} {a₀ b₀ : α} {p : G.Walk a₀ b₀} (hp : p.IsPath) (hlen : p.length = L)
    (I₀ : Finset ℕ) (hI₀_def : ∀ j, j ∈ I₀ ↔ j ≤ L ∧ G.Adj (p.getVert 0) (p.getVert j))
    (hI₀_ne : I₀.Nonempty)
    {a : ℕ} (ha_lt : a < I₀.max' hI₀_ne) :
    ∃ lp : G.Walk (p.getVert a) (p.getVert (I₀.max' hI₀_ne)),
      lp.IsPath ∧ I₀.card ≤ lp.length ∧
      (∀ z, z ∈ lp.support → ∃ t ≤ I₀.max' hI₀_ne, p.getVert t = z) := by
  classical
  let r := I₀.max' hI₀_ne
  have hr_mem : r ∈ I₀ := Finset.max'_mem I₀ hI₀_ne
  have hr_le : r ≤ L := (hI₀_def r).mp hr_mem |>.1
  let I_gt := I₀.filter fun j => a < j
  have hIgt_ne : I_gt.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr_mem, ha_lt⟩⟩
  let j' := I_gt.min' hIgt_ne
  have hj'_mem : j' ∈ I_gt := Finset.min'_mem I_gt hIgt_ne
  have hj'_I₀ : j' ∈ I₀ := (Finset.mem_filter.mp hj'_mem).1
  have hj'_gt : a < j' := (Finset.mem_filter.mp hj'_mem).2
  have hj'_le_r : j' ≤ r := Finset.le_max' I₀ j' hj'_I₀
  have hadj0j' : G.Adj (p.getVert 0) (p.getVert j') := (hI₀_def j').mp hj'_I₀ |>.2
  obtain ⟨p₁, hp₁, _, hp₁_supp⟩ := walk_subpath_dn hp (Nat.zero_le a) (by omega)
  obtain ⟨p₂, hp₂, _, hp₂_supp⟩ := walk_subpath_dn hp (Nat.zero_le r |> fun _ => hj'_le_r) (by omega)
  have hdisj12 : ∀ z ∈ p₁.reverse.support, z ∈ p₂.support → False := fun z hz1 hz2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := (hp₁_supp z).mp hz1
    obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
    have := getVert_inj_of_isPath hp (by omega) (by omega) (ht1_eq.trans ht2_eq.symm)
    omega
  have hp0_np2 : p.getVert 0 ∉ p₂.support := fun hm =>
    hdisj12 (p.getVert 0) (by rw [Walk.support_reverse, List.mem_reverse]; exact (hp₁_supp _).mpr ⟨0, le_rfl, Nat.zero_le _, rfl⟩) hm
  let q₂ := Walk.cons hadj0j' p₂
  have hq₂_p : q₂.IsPath := Walk.IsPath.cons hp₂ hp0_np2
  have hdisj1q : ∀ z ∈ p₁.reverse.support, z ∈ q₂.support → z = p.getVert 0 := by
    intro z hz1 hzq
    rw [Walk.support_cons, List.mem_cons] at hzq
    rcases hzq with rfl | hz2
    · rfl
    · exact False.elim (hdisj12 z hz1 hz2)
  obtain ⟨hlp_p, hlp_supp⟩ := append_isPath_of_disjoint_dn hp₁.reverse hq₂_p hdisj1q
  let lp := p₁.reverse.append q₂
  have hsupp_sub : ∀ z ∈ lp.support, ∃ t ≤ r, p.getVert t = z := by
    intro z hz
    rcases (hlp_supp z).mp hz with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨t, _, ht_hi, ht_eq⟩ := (hp₁_supp z).mp h1
      exact ⟨t, by omega, ht_eq⟩
    · rw [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨t, _, ht_hi, ht_eq⟩ := (hp₂_supp z).mp h2'
        exact ⟨t, ht_hi, ht_eq⟩
  have hsupp_inj : insert 0 I₀ ⊆ (Finset.range (r + 1)).filter fun t => p.getVert t ∈ lp.support := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · rcases Finset.mem_insert.mp ht with rfl | htI
      · omega
      · exact Nat.lt_succ_of_le (Finset.le_max' I₀ t htI)
    · rcases Finset.mem_insert.mp ht with rfl | htI
      · rw [hlp_supp]; left; rw [Walk.support_reverse, List.mem_reverse]
        exact (hp₁_supp _).mpr ⟨0, le_rfl, Nat.zero_le _, rfl⟩
      · by_cases hta : t ≤ a
        · rw [hlp_supp]; left; rw [Walk.support_reverse, List.mem_reverse]
          exact (hp₁_supp _).mpr ⟨t, Nat.zero_le _, hta, rfl⟩
        · have hj'_le_t : j' ≤ t := Finset.min'_le I_gt t (Finset.mem_filter.mpr ⟨htI, by omega⟩)
          have ht_le_r : t ≤ r := Finset.le_max' I₀ t htI
          rw [hlp_supp]; right; rw [Walk.support_cons, List.mem_cons]; right
          exact (hp₂_supp _).mpr ⟨t, hj'_le_t, ht_le_r, rfl⟩
  have h0_nI₀ : 0 ∉ I₀ := fun h0 => G.loopless.irrefl _ ((hI₀_def 0).mp h0).2
  have hcard_map : I₀.card + 1 ≤ lp.support.toFinset.card := by
    rw [← Finset.card_insert_of_notMem h0_nI₀]
    refine Finset.card_le_card_of_injOn p.getVert ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, List.mem_toFinset]
      exact (Finset.mem_filter.mp (hsupp_inj ht)).2
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (hsupp_inj ht₁)).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (hsupp_inj ht₂)).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
  have hcard_supp : lp.support.toFinset.card = lp.length + 1 := by
    rw [List.toFinset_card_of_nodup hlp_p.support_nodup, Walk.length_support]
  exact ⟨lp, hlp_p, by omega, hsupp_sub⟩

/-- **Dirac / Pósa Circumference Bound in `G - {w}`**:
When `|V(G)| ≤ 3σ(G)` (`σ ≥ 3`), `G - {w}` is `2`-connected, traceable (with endpoint degrees
in `G - {w}` at least `σ`), non-Hamiltonian-cycle, and every vertex `v ≠ w` has
`deg_{G-w}(v) ≥ σ - 1`, `G - {w}` admits a `SimpleCycle` of length at least `2σ(G)`. -/
theorem exists_cycle_ge_two_sigma_of_hamPath_avoiding
    (G : SimpleGraph α) [DecidableRel G.Adj] (σ : ℕ) (hσ3 : 3 ≤ σ)
    {w : α} (hn' : Fintype.card α ≤ 3 * σ)
    (h2c_w : ∀ c : α, c ≠ w → (G.induce {v : α | v ≠ w ∧ v ≠ c}).Connected)
    (hdeg_min : ∀ v : α, v ≠ w → σ - 1 ≤ ((G.neighborFinset v).erase w).card)
    (hex_ham : ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 2 = Fintype.card α ∧ w ∉ p.support)
    (hend_deg : ∀ a b : α, ∀ q : G.Walk a b, q.IsPath → q.length + 2 = Fintype.card α →
      w ∉ q.support → σ ≤ ((G.neighborFinset a).erase w).card ∧ σ ≤ ((G.neighborFinset b).erase w).card)
    (hno_ham_cycle : ¬ ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧
      C.len + 1 = Fintype.card α) :
    ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧ 2 * σ ≤ C.len := by
  classical
  obtain ⟨a₀, b₀, p₀, hp₀, hlen₀, hw₀⟩ := hex_ham
  let L := Fintype.card α - 2
  have hL_card : L + 2 = Fintype.card α := by omega
  have hsupp_eq_erase : ∀ {a b : α} (q : G.Walk a b), q.IsPath → q.length = L → w ∉ q.support →
      q.support.toFinset = Finset.univ.erase w := by
    intro a b q hq hq_len hqw
    have hsub : q.support.toFinset ⊆ Finset.univ.erase w := fun z hz =>
      Finset.mem_erase.mpr ⟨fun hzw => hqw (hzw ▸ List.mem_toFinset.mp hz), Finset.mem_univ _⟩
    have hcard_q : q.support.toFinset.card = L + 1 := by
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hq_len]
    have hcard_er : (Finset.univ.erase w : Finset α).card = L + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]; omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  let I₀Fn := fun {a b : α} (q : G.Walk a b) =>
    (Finset.range (L + 1)).filter fun j => G.Adj (q.getVert 0) (q.getVert j)
  let I₁Fn := fun {a b : α} (q : G.Walk a b) =>
    (Finset.range (L + 1)).filter fun i => G.Adj (q.getVert L) (q.getVert i)
  have hI_props : ∀ {a b : α} (q : G.Walk a b), q.IsPath → q.length = L → w ∉ q.support →
      (I₀Fn q).card = ((G.neighborFinset a).erase w).card ∧
      (I₁Fn q).card = ((G.neighborFinset b).erase w).card ∧
      (I₀Fn q).Nonempty ∧ (I₁Fn q).Nonempty ∧
      (∀ j ∈ I₀Fn q, 1 ≤ j ∧ j ≤ L) ∧
      (∀ i ∈ I₁Fn q, i < L) := by
    intro a b q hq hq_len hqw
    have hsupp_q := hsupp_eq_erase q hq hq_len hqw
    have hc0 : (I₀Fn q).card = ((G.neighborFinset a).erase w).card := by
      refine Finset.card_bij (fun j _ => q.getVert j) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj_r, hadj⟩ := Finset.mem_filter.mp hj
        have hj_le : j ≤ q.length := by rw [hq_len]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
        have hm_supp := getVert_mem_supp_of_bounds_dn hj_le
        have hne_w : q.getVert j ≠ w := fun heq => hqw (heq ▸ hm_supp)
        rw [Walk.getVert_zero] at hadj
        exact Finset.mem_erase.mpr ⟨hne_w, (G.mem_neighborFinset a _).mpr hadj⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1)
        exact getVert_inj_of_isPath hq (by omega) (by omega) heq
      · intro v hv
        obtain ⟨hvw, hv_N⟩ := Finset.mem_erase.mp hv
        have hv_supp : v ∈ q.support := by
          rw [← List.mem_toFinset, hsupp_q]; exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hj_eq⟩
        rw [Walk.getVert_zero, hj_eq]; exact (G.mem_neighborFinset a v).mp hv_N
    have hc1 : (I₁Fn q).card = ((G.neighborFinset b).erase w).card := by
      refine Finset.card_bij (fun i _ => q.getVert i) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hi_r, hadj⟩ := Finset.mem_filter.mp hi
        have hi_le : i ≤ q.length := by rw [hq_len]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
        have hm_supp := getVert_mem_supp_of_bounds_dn hi_le
        have hne_w : q.getVert i ≠ w := fun heq => hqw (heq ▸ hm_supp)
        rw [← hq_len, Walk.getVert_length] at hadj
        exact Finset.mem_erase.mpr ⟨hne_w, (G.mem_neighborFinset b _).mpr hadj⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1)
        exact getVert_inj_of_isPath hq (by omega) (by omega) heq
      · intro v hv
        obtain ⟨hvw, hv_N⟩ := Finset.mem_erase.mp hv
        have hv_supp : v ∈ q.support := by
          rw [← List.mem_toFinset, hsupp_q]; exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hi_eq⟩
        rw [← hq_len, Walk.getVert_length, hi_eq]; exact (G.mem_neighborFinset b v).mp hv_N
    obtain ⟨hda, hdb⟩ := hend_deg a b q hq (by omega) hqw
    have h0ne : (I₀Fn q).Nonempty := Finset.card_pos.mp (by omega)
    have h1ne : (I₁Fn q).Nonempty := Finset.card_pos.mp (by omega)
    have hb0 : ∀ j ∈ I₀Fn q, 1 ≤ j ∧ j ≤ L := fun j hj => by
      obtain ⟨hj_r, hadj⟩ := Finset.mem_filter.mp hj
      have hj_le : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
      have hj0 : j ≠ 0 := fun h0 => G.loopless.irrefl _ (by subst h0; exact hadj)
      omega
    have hb1 : ∀ i ∈ I₁Fn q, i < L := fun i hi => by
      obtain ⟨hi_r, hadj⟩ := Finset.mem_filter.mp hi
      have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
      have hiL : i ≠ L := fun hL => G.loopless.irrefl _ (by subst hL; exact hadj)
      omega
    exact ⟨hc0, hc1, h0ne, h1ne, hb0, hb1⟩
  have hno_cross_common : ∀ {a b : α} (q : G.Walk a b), q.IsPath → q.length = L → w ∉ q.support →
      Disjoint ((I₀Fn q).image (· - 1)) (I₁Fn q) := by
    intro a b q hq hq_len hqw
    obtain ⟨_, _, _, _, hb0, hb1⟩ := hI_props q hq hq_len hqw
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    obtain ⟨j, hj0, hjk⟩ := Finset.mem_image.mp hk0
    have hjb := hb0 j hj0
    have hj_eq : j = k + 1 := by omega
    subst hj_eq
    have hadj0 : G.Adj (q.getVert 0) (q.getVert (k + 1)) := (Finset.mem_filter.mp hj0).2
    have hadjL : G.Adj (q.getVert L) (q.getVert k) := (Finset.mem_filter.mp hk1).2
    have hL2 : 2 ≤ L := by
      have ⟨hc0, _, _, _, _, _⟩ := hI_props q hq hq_len hqw
      have ⟨hda, _⟩ := hend_deg a b q hq (by omega) hqw
      have hc0_le : (I₀Fn q).card ≤ L := by
        have hsub : I₀Fn q ⊆ (Finset.range (L + 1)).erase 0 := fun x hx =>
          Finset.mem_erase.mpr ⟨by have := (hb0 x hx).1; omega, (Finset.mem_filter.mp hx).1⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at h1
        exact h1
      omega
    obtain ⟨q', hq'_p, hq'_len, hq'_nw, _, _⟩ :=
      hamPath_avoiding_prefix_rev_dn hq hq_len hqw (by omega : k < L) hadj0
    have hadj_end : G.Adj b (q.getVert k) := by
      rw [← hq_len, Walk.getVert_length] at hadjL
      exact hadjL
    let C := SimpleCycle.ofPath q' hq'_p (by omega) hadj_end
    refine hno_ham_cycle ⟨C, fun i => ?_, by simp [C, SimpleCycle.ofPath, hq'_len, hL_card]⟩
    intro hiw
    have hi_le : i.val ≤ q'.length := by
      have := i.isLt
      simp only [C, SimpleCycle.ofPath] at this
      omega
    have hm : w ∈ q'.support := by
      rw [← hiw]
      exact getVert_mem_supp_of_bounds_dn hi_le
    exact hq'_nw hm
  have hL_ge : 2 * σ ≤ L := by
    obtain ⟨hc0, hc1, _, _, hb0, hb1⟩ := hI_props p₀ hp₀ (by omega) hw₀
    obtain ⟨hda, hdb⟩ := hend_deg a₀ b₀ p₀ hp₀ hlen₀ hw₀
    have hdisj := hno_cross_common p₀ hp₀ (by omega) hw₀
    have hinj : ((I₀Fn p₀).image (· - 1)).card = (I₀Fn p₀).card := by
      refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
      have := hb0 x hx; have := hb0 y hy; omega
    have hsub_un : ((I₀Fn p₀).image (· - 1)) ∪ I₁Fn p₀ ⊆ Finset.range L := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht0 | ht1
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht0
        exact Finset.mem_range.mpr (by have := hb0 j hj; omega)
      · exact Finset.mem_range.mpr (hb1 t ht1)
    have hc := Finset.card_le_card hsub_un
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hinj] at hc
    omega
  let Scores : Finset ℕ := (Finset.range (2 * L + 1)).filter fun s =>
    ∃ a b : α, ∃ q : G.Walk a b, q.IsPath ∧ q.length = L ∧ w ∉ q.support ∧
      ∃ h0 : (I₀Fn q).Nonempty, ∃ h1 : (I₁Fn q).Nonempty,
        (I₀Fn q).max' h0 + (L - (I₁Fn q).min' h1) = s
  have hScores_ne : Scores.Nonempty := by
    obtain ⟨_, _, h0, h1, hb0, hb1⟩ := hI_props p₀ hp₀ (by omega) hw₀
    have hr_le : (I₀Fn p₀).max' h0 ≤ L := (hb0 _ (Finset.max'_mem _ h0)).2
    have hsc_lt : (I₀Fn p₀).max' h0 + (L - (I₁Fn p₀).min' h1) < 2 * L + 1 := by omega
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsc_lt,
      ⟨a₀, b₀, p₀, hp₀, by omega, hw₀, h0, h1, rfl⟩⟩⟩
  let s_max := Scores.max' hScores_ne
  obtain ⟨_, a, b, q, hq, hq_len, hqw, h0, h1, hsc_eq⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem Scores hScores_ne)
  obtain ⟨hc0, hc1, _, _, hb0, hb1⟩ := hI_props q hq hq_len hqw
  obtain ⟨hda, hdb⟩ := hend_deg a b q hq (by omega) hqw
  let I₀ := I₀Fn q
  let I₁ := I₁Fn q
  have hI₀_ge : σ ≤ I₀.card := by dsimp only [I₀]; omega
  have hI₁_ge : σ ≤ I₁.card := by dsimp only [I₁]; omega
  let I₀m := I₀.image (· - 1)
  have hI₀m_card : I₀m.card = I₀.card := Finset.card_image_of_injOn fun x hx y hy heq => by
    have := hb0 x hx; have := hb0 y hy; omega
  have hdisj01 : Disjoint I₀m I₁ := hno_cross_common q hq hq_len hqw
  let r := I₀.max' h0
  let ℓ := I₁.min' h1
  have hr_mem : r ∈ I₀ := Finset.max'_mem I₀ h0
  have hℓ_mem : ℓ ∈ I₁ := Finset.min'_mem I₁ h1
  have hr_bounds : 1 ≤ r ∧ r ≤ L := hb0 r hr_mem
  have hℓ_lt : ℓ < L := hb1 ℓ hℓ_mem
  by_cases hcross : ∃ i ∈ I₁, ∃ k ∈ I₀m, i < k
  · let Gaps : Finset ℕ := (Finset.range (L + 1)).filter fun d =>
      0 < d ∧ ∃ i ∈ I₁, ∃ k ∈ I₀m, k = i + d
    have hGaps_ne : Gaps.Nonempty := by
      obtain ⟨i, hi, k, hk, hik⟩ := hcross
      have hk_lt : k < L := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have := hb0 j hj; omega
      exact ⟨k - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, i, hi, k, hk, by omega⟩⟩
    let d_min := Gaps.min' hGaps_ne
    obtain ⟨_, hd_pos, i, hi, k, hk, hkid⟩ := Finset.mem_filter.mp (Finset.min'_mem Gaps hGaps_ne)
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
    have hjb := hb0 j hj
    have hj_eq : j = k + 1 := by omega
    have hi_lt_k : i < k := by omega
    have hno_between : ∀ t, i < t → t < k → t ∉ I₀m ∪ I₁ := by
      intro t hti htk hm
      rcases Finset.mem_union.mp hm with hm0 | hm1
      · have hd' : t - i ∈ Gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := hb1 i hi; omega), by omega, i, hi, t, hm0, by omega⟩
        have := Finset.min'_le Gaps (t - i) hd'
        omega
      · have hd' : k - t ∈ Gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, t, hm1, k, hk, by omega⟩
        have := Finset.min'_le Gaps (k - t) hd'
        omega
    let Mid := (Finset.range k).filter fun t => i < t
    have hMid_disj : Disjoint Mid (I₀m ∪ I₁) := Finset.disjoint_left.mpr fun t ht hm => by
      have ht_b := Finset.mem_filter.mp ht
      exact hno_between t ht_b.2 (Finset.mem_range.mp ht_b.1) hm
    have hMid_card : Mid.card = k - i - 1 := by
      have hsub_eq : Mid = Finset.Ioo i k := by
        ext t; simp [Mid, Finset.mem_Ioo]; omega
      rw [hsub_eq, Nat.card_Ioo]
    have hsub_range : Mid ∪ (I₀m ∪ I₁) ⊆ Finset.range L := fun t ht => by
      rcases Finset.mem_union.mp ht with hm | hm
      · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega)
      · rcases Finset.mem_union.mp hm with hm0 | hm1
        · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hm0
          exact Finset.mem_range.mpr (by have := hb0 j' hj'; omega)
        · exact Finset.mem_range.mpr (hb1 t hm1)
    have hcard_range := Finset.card_le_card hsub_range
    rw [Finset.card_union_of_disjoint hMid_disj, Finset.card_union_of_disjoint hdisj01,
      Finset.card_range, hMid_card, hI₀m_card] at hcard_range
    have hd_bound : k - i ≤ L + 1 - 2 * σ := by omega
    obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath_dn hq (Nat.zero_le i) (by omega)
    obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath_dn hq (by omega : k + 1 ≤ q.length) le_rfl
    have hdisj12 : ∀ z ∈ p₁.support, z ∈ p₂.reverse.support → False := fun z hz1 hz2 => by
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := (hp₁_supp z).mp hz1
      obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
      have := getVert_inj_of_isPath hq (by omega) ht2_hi (ht1_eq.trans ht2_eq.symm)
      omega
    have hadj_iL : G.Adj (q.getVert i) (q.getVert q.length) := by
      rw [hq_len]; exact ((Finset.mem_filter.mp hi).2).symm
    have hadj_0k1 : G.Adj (q.getVert (k + 1)) (q.getVert 0) := by
      have hadj := (Finset.mem_filter.mp hj).2
      rw [hj_eq] at hadj; exact hadj.symm
    let p₂r_app := Walk.cons hadj_iL p₂.reverse
    have hp₂r_p : p₂r_app.IsPath := Walk.IsPath.cons hp₂.reverse fun hm =>
      hdisj12 _ ((hp₁_supp _).mpr ⟨i, Nat.zero_le _, le_rfl, rfl⟩) hm
    have hdisj1_2r : ∀ z ∈ p₁.support, z ∈ p₂r_app.support → z = q.getVert i := by
      intro z hz1 hz2
      rw [Walk.support_cons, List.mem_cons] at hz2
      rcases hz2 with rfl | hz2'
      · rfl
      · exact False.elim (hdisj12 z hz1 hz2')
    obtain ⟨hc_p, hc_supp⟩ := append_isPath_of_disjoint_dn hp₁ hp₂r_p hdisj1_2r
    let cycPath := p₁.append p₂r_app
    have hcyc_len : cycPath.length = L - (k - i) := by
      simp only [cycPath, p₂r_app, Walk.length_append, Walk.length_cons, Walk.length_reverse,
        hp₁_len, hp₂_len, hq_len]
      omega
    have hcyc_len_ge : 2 ≤ cycPath.length := by omega
    let C := SimpleCycle.ofPath cycPath hc_p hcyc_len_ge hadj_0k1
    refine ⟨C, fun idx => ?_, ?_⟩
    · intro hiw
      have hidx_le : idx.val ≤ cycPath.length := by
        have := idx.isLt; simp only [C, SimpleCycle.ofPath] at this; omega
      have hm : w ∈ cycPath.support := by
        rw [← hiw]
        exact getVert_mem_supp_of_bounds_dn hidx_le
      rcases (hc_supp w).mp hm with h1 | h2
      · obtain ⟨t, _, ht_hi, ht_eq⟩ := (hp₁_supp w).mp h1
        exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
      · rw [Walk.support_cons, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact hqw (getVert_mem_supp_of_bounds_dn (by omega : i ≤ q.length))
        · rw [Walk.support_reverse, List.mem_reverse] at h2'
          obtain ⟨t, _, ht_hi, ht_eq⟩ := (hp₂_supp w).mp h2'
          exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn ht_hi)
    · simp only [C, SimpleCycle.ofPath, hcyc_len]; omega
  · push Not at hcross
    have hr_le_ℓ : r ≤ ℓ := by
      have hm : r - 1 ∈ I₀m := Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩
      have h1 := hcross ℓ hℓ_mem (r - 1) hm
      have hne : r - 1 ≠ ℓ := fun heq => Finset.disjoint_left.mp hdisj01 hm (heq ▸ hℓ_mem)
      omega
    have hqr_len : q.reverse.length = L := by simp [hq_len]
    have hqr_nw : w ∉ q.reverse.support := by simpa using hqw
    have hq_rev_props := hI_props q.reverse hq.reverse hqr_len hqr_nw
    have hI₀_rev_eq : I₀Fn q.reverse = I₁.image (L - ·) := by
      ext j
      simp only [I₀Fn, I₁, I₁Fn, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, hadj⟩
        refine ⟨L - j, ⟨by omega, ?_⟩, by omega⟩
        rw [Walk.getVert_reverse, Walk.getVert_reverse, hq_len, Nat.sub_zero] at hadj
        exact hadj
      · rintro ⟨i, ⟨hi_r, hadj⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [Walk.getVert_reverse, Walk.getVert_reverse, hq_len, Nat.sub_zero,
          show L - (L - i) = i by omega]
        exact hadj
    have hrev_ne : (I₀Fn q.reverse).Nonempty := hq_rev_props.2.2.1
    have hrev_max : (I₀Fn q.reverse).max' hrev_ne = L - ℓ := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun j hj => ?_
        rw [hI₀_rev_eq] at hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have := Finset.min'_le I₁ i hi
        omega
      · exact Finset.le_max' _ (L - ℓ) (by rw [hI₀_rev_eq]; exact Finset.mem_image.mpr ⟨ℓ, hℓ_mem, rfl⟩)
    have hrightPath : ∀ b_idx, ℓ < b_idx → b_idx ≤ L →
        ∃ rp : G.Walk (q.getVert b_idx) (q.getVert ℓ),
          rp.IsPath ∧ I₁.card ≤ rp.length ∧
          (∀ z, z ∈ rp.support → ∃ t, ℓ ≤ t ∧ t ≤ L ∧ q.getVert t = z) := by
      intro b_idx hb_lo hb_hi
      have hb'_lt : L - b_idx < (I₀Fn q.reverse).max' hrev_ne := by rw [hrev_max]; omega
      obtain ⟨rp0, hrp0_p, hrp0_len, hrp0_supp⟩ := hamPath_leftPath_dn hq.reverse hqr_len
        (I₀Fn q.reverse)
        (fun j => by simp only [I₀Fn, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff])
        hrev_ne hb'_lt
      have hstart_eq : q.reverse.getVert (L - b_idx) = q.getVert b_idx := by
        rw [Walk.getVert_reverse, hq_len]; congr 1; omega
      have hend_eq : q.reverse.getVert ((I₀Fn q.reverse).max' hrev_ne) = q.getVert ℓ := by
        rw [hrev_max, Walk.getVert_reverse, hq_len]; congr 1; omega
      have hcard_rev : (I₀Fn q.reverse).card = I₁.card := by
        rw [hI₀_rev_eq]
        refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
        have := hb1 x hx; have := hb1 y hy; omega
      let rp : G.Walk (q.getVert b_idx) (q.getVert ℓ) := rp0.copy hstart_eq hend_eq
      refine ⟨rp, Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hrp0_p.support_nodup), ?_, fun z hz => ?_⟩
      · have hlen_eq : rp.length = rp0.length := Walk.length_copy _ _ _
        omega
      · rw [Walk.support_copy] at hz
        obtain ⟨t, ht_le, ht_eq⟩ := hrp0_supp z hz
        rw [hrev_max] at ht_le
        rw [Walk.getVert_reverse, hq_len] at ht_eq
        exact ⟨L - t, by omega, by omega, ht_eq⟩
    let S_w : Set α := {v : α | v ≠ w}
    by_cases hrℓ : r = ℓ
    · have hqr_nw : q.getVert r ≠ w := fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega))
      let P : α → Prop := fun z => ∃ t ≤ r, q.getVert t = z
      have h0_mem : q.getVert 0 ≠ w ∧ q.getVert 0 ≠ q.getVert r :=
        ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (Nat.zero_le _)),
         fun heq => by have := getVert_inj_of_isPath hq (Nat.zero_le _) (by omega) heq; omega⟩
      have hL_mem : q.getVert L ≠ w ∧ q.getVert L ≠ q.getVert r :=
        ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega)),
         fun heq => by have := getVert_inj_of_isPath hq (by omega) (by omega) heq; omega⟩
      obtain ⟨wc⟩ := (h2c_w (q.getVert r) hqr_nw) ⟨q.getVert 0, h0_mem⟩ ⟨q.getVert L, hL_mem⟩
      obtain ⟨u, v, hu_m, hv_m, hPu, hnPv, huv⟩ := walk_crossing_edge_split_dn P wc
        ⟨0, Nat.zero_le _, rfl⟩ fun ⟨t, ht_le, ht_eq⟩ => by
          have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq; omega
      obtain ⟨a_idx, ha_le, rfl⟩ := hPu
      have ha_lt : a_idx < r := by
        by_contra hge
        have har : a_idx = r := by omega
        rw [har] at hu_m
        exact hu_m.2 rfl
      have hv_supp : v ∈ q.support := by
        rw [← List.mem_toFinset, hsupp_eq_erase q hq hq_len hqw]
        exact Finset.mem_erase.mpr ⟨hv_m.1, Finset.mem_univ _⟩
      obtain ⟨b_idx, hb_eq, hb_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
      subst hb_eq
      have hb_gt : ℓ < b_idx := by
        by_contra hle
        exact hnPv ⟨b_idx, by omega, rfl⟩
      obtain ⟨lp, hlp_p, hlp_len, hlp_supp⟩ := hamPath_leftPath_dn hq hq_len
        I₀ (fun j => by simp only [I₀, I₀Fn, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]) h0 ha_lt
      obtain ⟨rp, hrp_p, hrp_len, hrp_supp⟩ := hrightPath b_idx hb_gt (by omega)
      have hqr_eq : q.getVert ℓ = q.getVert r := by rw [hrℓ]
      let rpr : G.Walk (q.getVert r) (q.getVert b_idx) := rp.reverse.copy hqr_eq rfl
      have hrpr_p : rpr.IsPath := Walk.IsPath.mk' (by
        rw [Walk.support_copy, Walk.support_reverse, List.nodup_reverse]
        exact hrp_p.support_nodup)
      have hdisj_lr : ∀ z ∈ lp.support, z ∈ rpr.support → z = q.getVert r := by
        intro z hz1 hz2
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz2
        obtain ⟨t₁, ht1_le, ht1_eq⟩ := hlp_supp z hz1
        obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := hrp_supp z hz2
        have := getVert_inj_of_isPath hq (by omega) (by omega) (ht1_eq.trans ht2_eq.symm)
        rw [← ht1_eq]; congr 1; omega
      obtain ⟨hcyc_p, hcyc_supp⟩ := append_isPath_of_disjoint_dn hlp_p hrpr_p hdisj_lr
      let cycPath := lp.append rpr
      have hcyc_len : cycPath.length = lp.length + rp.length := by
        have hrpr_len : rpr.length = rp.length := by rw [Walk.length_copy, Walk.length_reverse]
        simp [cycPath, Walk.length_append, hrpr_len]
      let C := SimpleCycle.ofPath cycPath hcyc_p (by omega) huv.symm
      refine ⟨C, fun idx => ?_, ?_⟩
      · intro hiw
        have hidx_le : idx.val ≤ cycPath.length := by
          have := idx.isLt; simp only [C, SimpleCycle.ofPath] at this; omega
        have hm : w ∈ cycPath.support := by
          rw [← hiw]
          exact getVert_mem_supp_of_bounds_dn hidx_le
        rcases (hcyc_supp w).mp hm with h1 | h2
        · obtain ⟨t, ht_le, ht_eq⟩ := hlp_supp w h1
          exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
        · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at h2
          obtain ⟨t, _, ht_hi, ht_eq⟩ := hrp_supp w h2
          exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
      · simp only [C, SimpleCycle.ofPath, hcyc_len]; omega
    · have hr_lt_ℓ : r < ℓ := by omega
      by_cases hadj_step : r + 1 = ℓ
      · have hqr_nw : q.getVert r ≠ w := fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega))
        have hqℓ_nw : q.getVert ℓ ≠ w := fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega))
        let P : α → Prop := fun z => ∃ t ≤ r, q.getVert t = z
        have h0_mem : q.getVert 0 ≠ w ∧ q.getVert 0 ≠ q.getVert r :=
          ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (Nat.zero_le _)),
           fun heq => by have := getVert_inj_of_isPath hq (Nat.zero_le _) (by omega) heq; omega⟩
        have hL_mem : q.getVert L ≠ w ∧ q.getVert L ≠ q.getVert r :=
          ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega)),
           fun heq => by have := getVert_inj_of_isPath hq (by omega) (by omega) heq; omega⟩
        obtain ⟨wc⟩ := (h2c_w (q.getVert r) hqr_nw) ⟨q.getVert 0, h0_mem⟩ ⟨q.getVert L, hL_mem⟩
        obtain ⟨u, v, hu_m, hv_m, hPu, hnPv, huv⟩ := walk_crossing_edge_split_dn P wc
          ⟨0, Nat.zero_le _, rfl⟩ fun ⟨t, ht_le, ht_eq⟩ => by
            have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq; omega
        obtain ⟨a_idx, ha_le, rfl⟩ := hPu
        have ha_lt : a_idx < r := by
          by_contra hge
          have har : a_idx = r := by omega
          rw [har] at hu_m
          exact hu_m.2 rfl
        have hv_supp : v ∈ q.support := by
          rw [← List.mem_toFinset, hsupp_eq_erase q hq hq_len hqw]
          exact Finset.mem_erase.mpr ⟨hv_m.1, Finset.mem_univ _⟩
        obtain ⟨b_idx, hb_eq, hb_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
        subst hb_eq
        have hb_ge : ℓ ≤ b_idx := by
          by_contra hlt
          exact hnPv ⟨b_idx, by omega, rfl⟩
        obtain ⟨lp, hlp_p, hlp_len, hlp_supp⟩ := hamPath_leftPath_dn hq hq_len
          I₀ (fun j => by simp only [I₀, I₀Fn, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]) h0 ha_lt
        have hadj_rℓ : G.Adj (q.getVert r) (q.getVert ℓ) := by
          rw [← hadj_step]; exact q.adj_getVert_succ (by omega)
        by_cases hblt : ℓ < b_idx
        · obtain ⟨rp, hrp_p, hrp_len, hrp_supp⟩ := hrightPath b_idx hblt (by omega)
          let rp_ext := Walk.cons hadj_rℓ rp.reverse
          have hrp_ext_p : rp_ext.IsPath := Walk.IsPath.cons hrp_p.reverse fun hm => by
            rw [Walk.support_reverse, List.mem_reverse] at hm
            obtain ⟨t, ht_lo, _, ht_eq⟩ := hrp_supp (q.getVert r) hm
            have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq
            omega
          have hdisj_lr : ∀ z ∈ lp.support, z ∈ rp_ext.support → z = q.getVert r := by
            intro z hz1 hz2
            rw [Walk.support_cons, List.mem_cons] at hz2
            rcases hz2 with rfl | hz2'
            · rfl
            · rw [Walk.support_reverse, List.mem_reverse] at hz2'
              obtain ⟨t₁, ht1_le, ht1_eq⟩ := hlp_supp z hz1
              obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := hrp_supp z hz2'
              have := getVert_inj_of_isPath hq (by omega) (by omega) (ht1_eq.trans ht2_eq.symm)
              omega
          obtain ⟨hcyc_p, hcyc_supp⟩ := append_isPath_of_disjoint_dn hlp_p hrp_ext_p hdisj_lr
          let cycPath := lp.append rp_ext
          have hcyc_len : cycPath.length = lp.length + 1 + rp.length := by
            simp [cycPath, rp_ext, Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
          let C := SimpleCycle.ofPath cycPath hcyc_p (by omega) huv.symm
          refine ⟨C, fun idx => ?_, ?_⟩
          · intro hiw
            have hidx_le : idx.val ≤ cycPath.length := by
              have := idx.isLt; simp only [C, SimpleCycle.ofPath] at this; omega
            have hm : w ∈ cycPath.support := by
              rw [← hiw]; exact getVert_mem_supp_of_bounds_dn hidx_le
            rcases (hcyc_supp w).mp hm with h1 | h2
            · obtain ⟨t, ht_le, ht_eq⟩ := hlp_supp w h1
              exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
            · rw [Walk.support_cons, List.mem_cons] at h2
              rcases h2 with rfl | h2'
              · exact hqr_nw rfl
              · rw [Walk.support_reverse, List.mem_reverse] at h2'
                obtain ⟨t, _, ht_hi, ht_eq⟩ := hrp_supp w h2'
                exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
          · simp only [C, SimpleCycle.ofPath, hcyc_len]; omega
        · have hbeℓ : b_idx = ℓ := by omega
          rw [hbeℓ] at huv
          let P' : α → Prop := fun z => ∃ t ≤ r, q.getVert t = z
          have h0_mem' : q.getVert 0 ≠ w ∧ q.getVert 0 ≠ q.getVert ℓ :=
            ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (Nat.zero_le _)),
             fun heq => by have := getVert_inj_of_isPath hq (Nat.zero_le _) (by omega) heq; omega⟩
          have hL_mem' : q.getVert L ≠ w ∧ q.getVert L ≠ q.getVert ℓ :=
            ⟨fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega)),
             fun heq => by have := getVert_inj_of_isPath hq (by omega) (by omega) heq; omega⟩
          obtain ⟨wc'⟩ := (h2c_w (q.getVert ℓ) hqℓ_nw) ⟨q.getVert 0, h0_mem'⟩ ⟨q.getVert L, hL_mem'⟩
          obtain ⟨u', v', hu'_m, hv'_m, hPu', hnPv', hu'v'⟩ := walk_crossing_edge_split_dn P' wc'
            ⟨0, Nat.zero_le _, rfl⟩ fun ⟨t, ht_le, ht_eq⟩ => by
              have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq; omega
          obtain ⟨a', ha'_le, rfl⟩ := hPu'
          have hv'_supp : v' ∈ q.support := by
            rw [← List.mem_toFinset, hsupp_eq_erase q hq hq_len hqw]
            exact Finset.mem_erase.mpr ⟨hv'_m.1, Finset.mem_univ _⟩
          obtain ⟨b', hb'_eq, hb'_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv'_supp
          subst hb'_eq
          have hb'_gt : ℓ < b' := by
            by_contra hle
            have hle' : b' ≤ ℓ := by omega
            by_cases hbe : b' = ℓ
            · rw [hbe] at hv'_m; exact hv'_m.2 rfl
            · exact hnPv' ⟨b', by omega, rfl⟩
          obtain ⟨rp', hrp'_p, hrp'_len, hrp'_supp⟩ := hrightPath b' hb'_gt (by omega)
          by_cases ha'r : a' < r
          · obtain ⟨lp', hlp'_p, hlp'_len, hlp'_supp⟩ := hamPath_leftPath_dn hq hq_len
              I₀ (fun j => by simp only [I₀, I₀Fn, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]) h0 ha'r
            let rp_ext := Walk.cons hadj_rℓ rp'.reverse
            have hrp_ext_p : rp_ext.IsPath := Walk.IsPath.cons hrp'_p.reverse fun hm => by
              rw [Walk.support_reverse, List.mem_reverse] at hm
              obtain ⟨t, ht_lo, _, ht_eq⟩ := hrp'_supp (q.getVert r) hm
              have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq
              omega
            have hdisj_lr : ∀ z ∈ lp'.support, z ∈ rp_ext.support → z = q.getVert r := by
              intro z hz1 hz2
              rw [Walk.support_cons, List.mem_cons] at hz2
              rcases hz2 with rfl | hz2'
              · rfl
              · rw [Walk.support_reverse, List.mem_reverse] at hz2'
                obtain ⟨t₁, ht1_le, ht1_eq⟩ := hlp'_supp z hz1
                obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := hrp'_supp z hz2'
                have := getVert_inj_of_isPath hq (by omega) (by omega) (ht1_eq.trans ht2_eq.symm)
                omega
            obtain ⟨hcyc_p, hcyc_supp⟩ := append_isPath_of_disjoint_dn hlp'_p hrp_ext_p hdisj_lr
            let cycPath := lp'.append rp_ext
            have hcyc_len : cycPath.length = lp'.length + 1 + rp'.length := by
              simp [cycPath, rp_ext, Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
            let C := SimpleCycle.ofPath cycPath hcyc_p (by omega) hu'v'.symm
            refine ⟨C, fun idx => ?_, ?_⟩
            · intro hiw
              have hidx_le : idx.val ≤ cycPath.length := by
                have := idx.isLt; simp only [C, SimpleCycle.ofPath] at this; omega
              have hm : w ∈ cycPath.support := by
                rw [← hiw]; exact getVert_mem_supp_of_bounds_dn hidx_le
              rcases (hcyc_supp w).mp hm with h1 | h2
              · obtain ⟨t, ht_le, ht_eq⟩ := hlp'_supp w h1
                exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
              · rw [Walk.support_cons, List.mem_cons] at h2
                rcases h2 with rfl | h2'
                · exact hqr_nw rfl
                · rw [Walk.support_reverse, List.mem_reverse] at h2'
                  obtain ⟨t, _, ht_hi, ht_eq⟩ := hrp'_supp w h2'
                  exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
            · simp only [C, SimpleCycle.ofPath, hcyc_len]; omega
          · have ha'eq : a' = r := by omega
            rw [ha'eq] at hu'v'
            let rp_ext := Walk.cons hu'v' rp'
            have hrp_ext_p : rp_ext.IsPath := Walk.IsPath.cons hrp'_p fun hm => by
              obtain ⟨t, ht_lo, _, ht_eq⟩ := hrp'_supp (q.getVert r) hm
              have := getVert_inj_of_isPath hq (by omega) (by omega) ht_eq
              omega
            have hdisj_lr : ∀ z ∈ lp.support, z ∈ rp_ext.support → z = q.getVert r := by
              intro z hz1 hz2
              rw [Walk.support_cons, List.mem_cons] at hz2
              rcases hz2 with rfl | hz2'
              · rfl
              · obtain ⟨t₁, ht1_le, ht1_eq⟩ := hlp_supp z hz1
                obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := hrp'_supp z hz2'
                have := getVert_inj_of_isPath hq (by omega) (by omega) (ht1_eq.trans ht2_eq.symm)
                omega
            obtain ⟨hcyc_p, hcyc_supp⟩ := append_isPath_of_disjoint_dn hlp_p hrp_ext_p hdisj_lr
            let cycPath := lp.append rp_ext
            have hcyc_len : cycPath.length = lp.length + 1 + rp'.length := by
              simp [cycPath, rp_ext, Walk.length_append, Walk.length_cons]; omega
            let C := SimpleCycle.ofPath cycPath hcyc_p (by omega) huv.symm
            refine ⟨C, fun idx => ?_, ?_⟩
            · intro hiw
              have hidx_le : idx.val ≤ cycPath.length := by
                have := idx.isLt; simp only [C, SimpleCycle.ofPath] at this; omega
              have hm : w ∈ cycPath.support := by
                rw [← hiw]; exact getVert_mem_supp_of_bounds_dn hidx_le
              rcases (hcyc_supp w).mp hm with h1 | h2
              · obtain ⟨t, ht_le, ht_eq⟩ := hlp_supp w h1
                exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
              · rw [Walk.support_cons, List.mem_cons] at h2
                rcases h2 with rfl | h2'
                · exact hqr_nw rfl
                · obtain ⟨t, _, ht_hi, ht_eq⟩ := hrp'_supp w h2'
                  exact hqw (ht_eq ▸ getVert_mem_supp_of_bounds_dn (by omega : t ≤ q.length))
            · simp only [C, SimpleCycle.ofPath, hcyc_len]; omega
      · -- Subcase 2c: r + 2 ≤ ℓ
        let m := r + 1
        have hm_bounds : r < m ∧ m < ℓ := by omega
        have hno_left : ∀ a_idx ∈ I₀m, ¬ G.Adj (q.getVert a_idx) (q.getVert m) := by
          intro a_idx ha_mem hadj_am
          obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ha_mem
          have hjb := hb0 j hj
          have hj_eq : j = a_idx + 1 := by omega
          have ha_lt_r : a_idx ≤ r - 1 := by
            have := Finset.le_max' I₀ j hj; omega
          have hadj0 : G.Adj (q.getVert 0) (q.getVert (a_idx + 1)) := by
            rw [← hj_eq]; exact (Finset.mem_filter.mp hj).2
          obtain ⟨q', hq'_p, hq'_len, hq'_nw, hq'_left, hq'_right⟩ :=
            hamPath_avoiding_prefix_rev_dn hq hq_len hqw (by omega : a_idx < L) hadj0
          obtain ⟨_, _, h0', h1', _, _⟩ := hI_props q' hq'_p hq'_len hq'_nw
          have hm_in_I0' : m ∈ I₀Fn q' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rw [Walk.getVert_zero, hq'_right m (by omega) (by omega)]
            exact hadj_am
          have hr'_ge : m ≤ (I₀Fn q').max' h0' := Finset.le_max' (I₀Fn q') m hm_in_I0'
          have hr'_gt : r < (I₀Fn q').max' h0' := by dsimp only [m] at hr'_ge; omega
          have hI1'_eq : I₁Fn q' = I₁ := by
            ext t
            simp only [I₁, I₁Fn, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨ht_r, hadj⟩
              refine ⟨ht_r, ?_⟩
              rw [hq'_right L (by omega) le_rfl] at hadj
              by_cases hta : a_idx + 1 ≤ t
              · rwa [hq'_right t hta (Nat.lt_succ_iff.mp ht_r)] at hadj
              · have hta_le : t ≤ a_idx := by omega
                rw [hq'_left t hta_le] at hadj
                have hbad : a_idx - t ∈ I₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩
                have := Finset.min'_le I₁ (a_idx - t) hbad
                omega
            · rintro ⟨ht_r, hadj⟩
              refine ⟨ht_r, ?_⟩
              have ht_ge_ℓ : ℓ ≤ t := Finset.min'_le I₁ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_r, hadj⟩)
              rw [hq'_right L (by omega) le_rfl, hq'_right t (by omega) (Nat.lt_succ_iff.mp ht_r)]
              exact hadj
          have hℓ'_eq : (I₁Fn q').min' h1' = ℓ := by
            have hmin_eq : ∀ (s₁ s₂ : Finset ℕ) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty),
                s₁ = s₂ → s₁.min' hs₁ = s₂.min' hs₂ := by rintro _ _ _ _ rfl; rfl
            exact hmin_eq (I₁Fn q') I₁ h1' h1 hI1'_eq
          have hsc'_gt : s_max < (I₀Fn q').max' h0' + (L - (I₁Fn q').min' h1') := by
            dsimp only [r, ℓ, I₀, I₁] at hr'_gt
            dsimp only [s_max]
            rw [← hsc_eq, hℓ'_eq]
            dsimp only [ℓ, I₁]
            omega
          have hr'_le : (I₀Fn q').max' h0' ≤ L :=
            (hI_props q' hq'_p hq'_len hq'_nw).2.2.2.2.1 _ (Finset.max'_mem _ h0') |>.2
          have hsc'_mem : (I₀Fn q').max' h0' + (L - (I₁Fn q').min' h1') ∈ Scores :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              ⟨q.getVert a_idx, b, q', hq'_p, hq'_len, hq'_nw, h0', h1', rfl⟩⟩
          have := Finset.le_max' Scores _ hsc'_mem
          omega
        let I₁p := I₁.image (· + 1)
        have hI₁p_card : I₁p.card = I₁.card := Finset.card_image_of_injOn fun x _ y _ heq => by omega
        have hno_right : ∀ b_idx ∈ I₁p, ¬ G.Adj (q.getVert m) (q.getVert b_idx) := by
          intro b_idx hb_mem hadj_mb
          obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp hb_mem
          have hib_lt : i < L := hb1 i hi
          have hb_eq : b_idx = i + 1 := by omega
          have hi_ge_ℓ : ℓ ≤ i := Finset.min'_le I₁ i hi
          let k' := L - b_idx
          have hk'_lt : k' < L := by omega
          have hadj_rev : G.Adj (q.reverse.getVert 0) (q.reverse.getVert (k' + 1)) := by
            rw [Walk.getVert_reverse, Walk.getVert_reverse, hq_len, Nat.sub_zero,
              show L - (k' + 1) = i by omega]
            exact (Finset.mem_filter.mp hi).2
          obtain ⟨q'rev, hq'r_p, hq'r_len, hq'r_nw, hq'r_left, hq'r_right⟩ :=
            hamPath_avoiding_prefix_rev_dn hq.reverse (by simp [hq_len]) (by simpa using hqw) hk'_lt hadj_rev
          let q'' := q'rev.reverse
          have hq''_p : q''.IsPath := hq'r_p.reverse
          have hq''_len : q''.length = L := by simp [q'', hq'r_len]
          have hq''_nw : w ∉ q''.support := by simpa [q''] using hq'r_nw
          have hq''_left : ∀ t ≤ b_idx - 1, q''.getVert t = q.getVert t := by
            intro t ht
            dsimp only [q'']
            rw [Walk.getVert_reverse, hq'r_len, hq'r_right (L - t) (by omega) (by omega),
              Walk.getVert_reverse, hq_len]
            congr 1; omega
          have hq''_right : ∀ t, b_idx ≤ t → t ≤ L → q''.getVert t = q.getVert (b_idx + L - t) := by
            intro t ht_lo ht_hi
            dsimp only [q'']
            rw [Walk.getVert_reverse, hq'r_len, hq'r_left (L - t) (by omega),
              Walk.getVert_reverse, hq_len]
            congr 1; omega
          obtain ⟨_, _, h0'', h1'', _, _⟩ := hI_props q'' hq''_p hq''_len hq''_nw
          have hm_in_I1'' : m ∈ I₁Fn q'' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have hq''_end : q''.getVert L = q.getVert b_idx := by
              rw [← hq''_len, Walk.getVert_length, Walk.getVert_reverse, hq_len]
              congr 1; omega
            rw [hq''_end, hq''_left m (by omega)]
            exact hadj_mb.symm
          have hℓ''_le : (I₁Fn q'').min' h1'' ≤ m := Finset.min'_le (I₁Fn q'') m hm_in_I1''
          have hℓ''_lt : (I₁Fn q'').min' h1'' < ℓ := by dsimp only [m] at hℓ''_le; omega
          have hI0''_eq : I₀Fn q'' = I₀ := by
            ext t
            simp only [I₀, I₀Fn, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨ht_r, hadj⟩
              refine ⟨ht_r, ?_⟩
              rw [hq''_left 0 (Nat.zero_le _)] at hadj
              by_cases htb : t ≤ b_idx - 1
              · rwa [hq''_left t htb] at hadj
              · have ht_ge : b_idx ≤ t := by omega
                rw [hq''_right t ht_ge (Nat.lt_succ_iff.mp ht_r)] at hadj
                have hbad : b_idx + L - t ∈ I₀ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩
                have := Finset.le_max' I₀ (b_idx + L - t) hbad
                omega
            · rintro ⟨ht_r, hadj⟩
              refine ⟨ht_r, ?_⟩
              have ht_le_r : t ≤ r := Finset.le_max' I₀ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_r, hadj⟩)
              rw [hq''_left 0 (Nat.zero_le _), hq''_left t (by omega)]
              exact hadj
          have hr''_eq : (I₀Fn q'').max' h0'' = r := by
            have hmax_eq : ∀ (s₁ s₂ : Finset ℕ) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty),
                s₁ = s₂ → s₁.max' hs₁ = s₂.max' hs₂ := by rintro _ _ _ _ rfl; rfl
            exact hmax_eq (I₀Fn q'') I₀ h0'' h0 hI0''_eq
          have hsc''_gt : s_max < (I₀Fn q'').max' h0'' + (L - (I₁Fn q'').min' h1'') := by
            dsimp only [r, ℓ, I₀, I₁] at hℓ''_lt
            dsimp only [s_max]
            rw [← hsc_eq, hr''_eq]
            dsimp only [r, I₀]
            omega
          have hr''_le : (I₀Fn q'').max' h0'' ≤ L :=
            (hI_props q'' hq''_p hq''_len hq''_nw).2.2.2.2.1 _ (Finset.max'_mem _ h0'') |>.2
          have hsc''_mem : (I₀Fn q'').max' h0'' + (L - (I₁Fn q'').min' h1'') ∈ Scores :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              ⟨a, q.reverse.getVert k', q'', hq''_p, hq''_len, hq''_nw, h0'', h1'', rfl⟩⟩
          have := Finset.le_max' Scores _ hsc''_mem
          omega
        let V₀ := I₀m.image q.getVert
        let V₁ := I₁p.image q.getVert
        have hV₀_card : V₀.card = I₀.card := by
          rw [← hI₀m_card]
          refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
          obtain ⟨jx, hjx, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨jy, hjy, rfl⟩ := Finset.mem_image.mp hy
          have := hb0 jx hjx; have := hb0 jy hjy
          exact getVert_inj_of_isPath hq (by omega) (by omega) heq
        have hV₁_card : V₁.card = I₁.card := by
          rw [← hI₁p_card]
          refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
          obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
          have := hb1 ix hix; have := hb1 iy hiy
          exact getVert_inj_of_isPath hq (by omega) (by omega) heq
        have hV₀_le : ∀ z ∈ V₀, ∃ t ≤ r - 1, q.getVert t = z := fun z hz => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          exact ⟨j - 1, by have := Finset.le_max' I₀ j hj; omega, rfl⟩
        have hV₁_ge : ∀ z ∈ V₁, ∃ t, ℓ + 1 ≤ t ∧ t ≤ L ∧ q.getVert t = z := fun z hz => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
          exact ⟨i + 1, by have := Finset.min'_le I₁ i hi; omega, by have := hb1 i hi; omega, rfl⟩
        have hqm_nw : q.getVert m ≠ w := fun heq => hqw (heq ▸ getVert_mem_supp_of_bounds_dn (by omega))
        have hNqm_sub : ((G.neighborFinset (q.getVert m)).erase w) ⊆
            ((Finset.univ.erase w).erase (q.getVert m)) \ (V₀ ∪ V₁) := by
          intro z hz
          obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
          have hadj_mz : G.Adj (q.getVert m) z := (G.mem_neighborFinset (q.getVert m) z).mp hzN
          have hz_ne_m : z ≠ q.getVert m := hadj_mz.ne.symm
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hz_ne_m, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ _⟩⟩, ?_⟩
          intro hzv
          rcases Finset.mem_union.mp hzv with hz0 | hz1
          · obtain ⟨a_idx, ha_mem, rfl⟩ := Finset.mem_image.mp hz0
            exact hno_left a_idx ha_mem hadj_mz.symm
          · obtain ⟨b_idx, hb_mem, rfl⟩ := Finset.mem_image.mp hz1
            exact hno_right b_idx hb_mem hadj_mz
        have hV_disj : Disjoint V₀ V₁ := Finset.disjoint_left.mpr fun z hz0 hz1 => by
          obtain ⟨t₀, ht0_le, ht0_eq⟩ := hV₀_le z hz0
          obtain ⟨t₁, ht1_lo, ht1_hi, ht1_eq⟩ := hV₁_ge z hz1
          have := getVert_inj_of_isPath hq (by omega) (by omega) (ht0_eq.trans ht1_eq.symm)
          omega
        have hV_sub : V₀ ∪ V₁ ⊆ (Finset.univ.erase w).erase (q.getVert m) := fun z hz => by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · rcases Finset.mem_union.mp hz with hz0 | hz1
            · obtain ⟨t₀, ht0_le, ht0_eq⟩ := hV₀_le z hz0
              intro heq; have := getVert_inj_of_isPath hq (by omega) (by omega) (ht0_eq.trans heq); omega
            · obtain ⟨t₁, ht1_lo, ht1_hi, ht1_eq⟩ := hV₁_ge z hz1
              intro heq; have := getVert_inj_of_isPath hq (by omega) (by omega) (ht1_eq.trans heq); omega
          · rcases Finset.mem_union.mp hz with hz0 | hz1
            · obtain ⟨t₀, ht0_le, ht0_eq⟩ := hV₀_le z hz0
              exact fun heq => hqw (heq ▸ ht0_eq ▸ getVert_mem_supp_of_bounds_dn (by omega))
            · obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := hV₁_ge z hz1
              exact fun heq => hqw (heq ▸ ht1_eq ▸ getVert_mem_supp_of_bounds_dn (by omega))
        have hcard_er2 : ((Finset.univ.erase w).erase (q.getVert m) : Finset α).card = Fintype.card α - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqm_nw, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
          omega
        have hcard_diff := Finset.card_le_card hNqm_sub
        have hsdiff := Finset.card_sdiff_add_card_inter ((Finset.univ.erase w).erase (q.getVert m)) (V₀ ∪ V₁)
        rw [Finset.inter_eq_right.mpr hV_sub, Finset.card_union_of_disjoint hV_disj,
          hV₀_card, hV₁_card, hcard_er2] at hsdiff
        have hm_deg := hdeg_min (q.getVert m) hqm_nw
        omega

/-! ## Section 3: Cyclic Arc-Gap Bound & Complement Independence (`x ≁ y`, `σ ≥ 7`) -/

omit [Fintype α] [DecidableEq α] in
/-- Clockwise modular distance on `Fin len` (`1 ≤ cycDist C i j < C.len` when `i ≠ j`). -/
def SimpleCycle.cycDist {G : SimpleGraph α} (C : SimpleCycle G) (i j : Fin C.len) : ℕ :=
  (j.val + C.len - i.val) % C.len

omit [Fintype α] [DecidableEq α] in
private lemma cycDist_props_dn {G : SimpleGraph α} (C : SimpleCycle G) {i j : Fin C.len}
    (hne : i ≠ j) :
    1 ≤ C.cycDist i j ∧ C.cycDist i j < C.len ∧
    C.cycDist i j + C.cycDist j i = C.len ∧
    (i.val + C.cycDist i j) % C.len = j.val := by
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases hlt : i.val < j.val
  · have h1 : C.cycDist i j = j.val - i.val := by
      dsimp only [SimpleCycle.cycDist]
      rw [show j.val + C.len - i.val = C.len * 1 + (j.val - i.val) by omega, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : C.cycDist j i = i.val + C.len - j.val := by
      dsimp only [SimpleCycle.cycDist]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [h1, show i.val + (j.val - i.val) = j.val by omega]
    exact Nat.mod_eq_of_lt hj
  · have hgt : j.val < i.val := by omega
    have h1 : C.cycDist i j = j.val + C.len - i.val := by
      dsimp only [SimpleCycle.cycDist]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : C.cycDist j i = i.val - j.val := by
      dsimp only [SimpleCycle.cycDist]
      rw [show i.val + C.len - j.val = C.len * 1 + (i.val - j.val) by omega, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [h1, show i.val + (j.val + C.len - i.val) = C.len * 1 + j.val by omega, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hj

omit [Fintype α] in
private lemma longest_cycle_gap_of_disjoint_path {G : SimpleGraph α}
    {w : α} (C : SimpleCycle G) (havoid : ∀ idx : Fin C.len, C.verts idx ≠ w)
    (hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len)
    {u v : α} (r : G.Walk u v) (hr : r.IsPath)
    (hr_disj : ∀ z ∈ r.support, z ∉ C.vertSet) (hr_nw : w ∉ r.support)
    {i j : Fin C.len} (hne : i ≠ j) (hui : G.Adj (C.verts i) u) (hvj : G.Adj v (C.verts j)) :
    r.length + 2 ≤ C.cycDist i j := by
  have hm : 0 < C.len := by have := C.hlen; omega
  obtain ⟨hd_ji_pos, hd_ji_lt, hd_sum, hmod_ji⟩ := cycDist_props_dn C hne.symm
  let d := C.cycDist j i
  let arc := C.arcWalk j.val d hd_ji_lt
  have harc_p : arc.IsPath := C.arcWalk_isPath j.val d hd_ji_lt
  have hstart : (⟨j.val % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hend : (⟨(j.val + d) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = i := Fin.ext hmod_ji
  let arc' : G.Walk (C.verts j) (C.verts i) := arc.copy (congrArg C.verts hstart) (congrArg C.verts hend)
  have harc'_p : arc'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact harc_p.support_nodup)
  have harc'_len : arc'.length = d := by rw [Walk.length_copy]; exact C.arcWalk_length j.val d hd_ji_lt
  have harc'_subC : ∀ z ∈ arc'.support, z ∈ C.vertSet := fun z hz => by
    rw [Walk.support_copy] at hz
    exact C.arcWalk_mem_vertSet j.val d hd_ji_lt hz
  have hdisj : ∀ z ∈ arc'.support, z ∈ r.support → False := fun z hz1 hz2 =>
    hr_disj z hz2 (harc'_subC z hz1)
  have hCi_nr : C.verts i ∉ r.support := fun hm' => hr_disj _ hm' (C.mem_vertSet.mpr ⟨i, rfl⟩)
  let r_ext := Walk.cons hui r
  have hr_ext_p : r_ext.IsPath := Walk.IsPath.cons hr hCi_nr
  have hdisj_ar : ∀ z ∈ arc'.support, z ∈ r_ext.support → z = C.verts i := by
    intro z hz1 hz2
    rw [Walk.support_cons, List.mem_cons] at hz2
    rcases hz2 with rfl | hz2'
    · rfl
    · exact False.elim (hdisj z hz1 hz2')
  obtain ⟨hcyc_p, hcyc_supp⟩ := append_isPath_of_disjoint_dn harc'_p hr_ext_p hdisj_ar
  let cycPath := arc'.append r_ext
  have hcyc_len : cycPath.length = d + 1 + r.length := by
    simp [cycPath, r_ext, Walk.length_append, Walk.length_cons, harc'_len]; omega
  let C' := SimpleCycle.ofPath cycPath hcyc_p (by omega) hvj
  have havoid' : ∀ idx : Fin C'.len, C'.verts idx ≠ w := by
    intro idx hiw
    have hidx_le : idx.val ≤ cycPath.length := by
      have := idx.isLt
      simp only [C', SimpleCycle.ofPath] at this
      omega
    have hm' : w ∈ cycPath.support := by
      rw [← hiw]; exact getVert_mem_supp_of_bounds_dn hidx_le
    rcases (hcyc_supp w).mp hm' with h1 | h2
    · obtain ⟨k, hk⟩ := C.mem_vertSet.mp (harc'_subC w h1)
      exact havoid k hk
    · rw [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with heq | h2'
      · exact havoid i heq.symm
      · exact hr_nw h2'
  have hle := hC_max C' havoid'
  simp only [C', SimpleCycle.ofPath, hcyc_len] at hle
  omega

omit [Fintype α] in
private lemma longest_cycle_no_consec_nbr {G : SimpleGraph α}
    {w : α} (C : SimpleCycle G) (havoid : ∀ idx : Fin C.len, C.verts idx ≠ w)
    (hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len)
    {z : α} (hz_nC : z ∉ C.vertSet) (hzw : z ≠ w) (i : Fin C.len) :
    ¬ (G.Adj z (C.verts i) ∧ G.Adj z (C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩)) := by
  rintro ⟨hzi, hzj⟩
  have hm : 0 < C.len := by have := C.hlen; omega
  let j : Fin C.len := ⟨(i.val + 1) % C.len, Nat.mod_lt _ hm⟩
  have hij : i ≠ j := fun heq => by
    have hval := congrArg Fin.val heq
    dsimp only [j] at hval
    have := mod_add_ne_mod_of_pos_lt_dn i.val 1 C.len (by omega) (by have := C.hlen; omega)
    rw [Nat.mod_eq_of_lt i.isLt] at this
    exact this hval
  have hgap := longest_cycle_gap_of_disjoint_path C havoid hC_max (.nil : G.Walk z z) Walk.IsPath.nil
    (fun z' hm' => by simp only [Walk.support_nil, List.mem_singleton] at hm'; exact hm' ▸ hz_nC)
    (by simp [hzw.symm]) hij hzi.symm hzj
  have hcyc : C.cycDist i j = 1 := by
    dsimp only [SimpleCycle.cycDist, j]
    have hi := i.isLt
    by_cases hilt : i.val + 1 < C.len
    · rw [Nat.mod_eq_of_lt hilt, show i.val + 1 + C.len - i.val = C.len * 1 + 1 by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := C.hlen; omega)]
    · have hi_last : i.val + 1 = C.len := by omega
      rw [hi_last, Nat.mod_self, Nat.zero_add,
        show C.len - i.val = 1 by omega, Nat.mod_eq_of_lt (by have := C.hlen; omega)]
  simp only [Walk.length_nil] at hgap
  omega

omit [Fintype α] [DecidableEq α] in
private lemma cycDist_eq_of_add_mod_dn {G : SimpleGraph α} (C : SimpleCycle G)
    {a b : Fin C.len} {d : ℕ} (hd0 : 0 < d) (hdlt : d < C.len)
    (hmod : (a.val + d) % C.len = b.val) :
    C.cycDist a b = d := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a ≠ b := fun heq =>
    mod_add_ne_mod_of_pos_lt_dn a.val d C.len hd0 hdlt
      ((Nat.mod_eq_of_lt ha).trans (congrArg Fin.val heq |>.trans hmod.symm))
  by_cases hsum : a.val + d < C.len
  · have hb_eq : b.val = a.val + d := hmod.symm.trans (Nat.mod_eq_of_lt hsum)
    have h1 : C.cycDist a b = b.val - a.val := by
      dsimp only [SimpleCycle.cycDist]
      rw [show b.val + C.len - a.val = C.len * 1 + (b.val - a.val) by omega, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have heq_sum : a.val + d = C.len * 1 + (a.val + d - C.len) := by omega
    have hmod' : (a.val + d) % C.len = a.val + d - C.len := by
      conv_lhs => rw [heq_sum, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hb_eq : b.val = a.val + d - C.len := hmod.symm.trans hmod'
    have hlt : b.val < a.val := by omega
    have h1 : C.cycDist a b = b.val + C.len - a.val := by
      dsimp only [SimpleCycle.cycDist]
      exact Nat.mod_eq_of_lt (by omega)
    omega

omit [Fintype α] in
private lemma longest_cycle_succ_indep {G : SimpleGraph α}
    {w : α} (C : SimpleCycle G) (havoid : ∀ idx : Fin C.len, C.verts idx ≠ w)
    (hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len)
    {z : α} (hz_nC : z ∉ C.vertSet) (hzw : z ≠ w) {i j : Fin C.len} (hij : i ≠ j)
    (hzi : G.Adj z (C.verts i)) (hzj : G.Adj z (C.verts j)) :
    ¬ G.Adj (C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩)
            (C.verts ⟨(j.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩) := by
  intro hadj_succ
  have hm : 0 < C.len := by have := C.hlen; omega
  let i₁ : Fin C.len := ⟨(i.val + 1) % C.len, Nat.mod_lt _ hm⟩
  let j₁ : Fin C.len := ⟨(j.val + 1) % C.len, Nat.mod_lt _ hm⟩
  have hji₁ : i₁ ≠ j := fun heq =>
    longest_cycle_no_consec_nbr C havoid hC_max hz_nC hzw i ⟨hzi, show G.Adj z (C.verts i₁) from heq ▸ hzj⟩
  have hij₁ : j₁ ≠ i := fun heq =>
    longest_cycle_no_consec_nbr C havoid hC_max hz_nC hzw j ⟨hzj, show G.Adj z (C.verts j₁) from heq ▸ hzi⟩
  have hgap_ij : 2 ≤ C.cycDist i j := by
    have h := longest_cycle_gap_of_disjoint_path C havoid hC_max (.nil : G.Walk z z) Walk.IsPath.nil
      (fun z' hm' => by simp only [Walk.support_nil, List.mem_singleton] at hm'; exact hm' ▸ hz_nC)
      (by simp [hzw.symm]) hij hzi.symm hzj
    simpa using h
  have hgap_ji : 2 ≤ C.cycDist j i := by
    have h := longest_cycle_gap_of_disjoint_path C havoid hC_max (.nil : G.Walk z z) Walk.IsPath.nil
      (fun z' hm' => by simp only [Walk.support_nil, List.mem_singleton] at hm'; exact hm' ▸ hz_nC)
      (by simp [hzw.symm]) hij.symm hzj.symm hzi
    simpa using h
  obtain ⟨_, hcij_lt, hsum_ij, hmod_ij⟩ := cycDist_props_dn C hij
  obtain ⟨_, hcji_lt, _, hmod_ji⟩ := cycDist_props_dn C hij.symm
  have hd₁_eq : C.cycDist i₁ j = C.cycDist i j - 1 := by
    refine cycDist_eq_of_add_mod_dn C (by omega) (by omega) ?_
    dsimp only [i₁]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (C.cycDist i j - 1) = i.val + C.cycDist i j by omega, hmod_ij]
  have hd₂_eq : C.cycDist j₁ i = C.cycDist j i - 1 := by
    refine cycDist_eq_of_add_mod_dn C (by omega) (by omega) ?_
    dsimp only [j₁]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.val + 1 + (C.cycDist j i - 1) = j.val + C.cycDist j i by omega, hmod_ji]
  let d₁ := C.cycDist i₁ j
  let d₂ := C.cycDist j₁ i
  have hd₁_lt : d₁ < C.len := by omega
  have hd₂_lt : d₂ < C.len := by omega
  let arc₁ := C.arcWalk i₁.val d₁ hd₁_lt
  let arc₂ := C.arcWalk j₁.val d₂ hd₂_lt
  have hmod₁ : (i₁.val + d₁) % C.len = j.val := (cycDist_props_dn C hji₁).2.2.2
  have hmod₂ : (j₁.val + d₂) % C.len = i.val := (cycDist_props_dn C hij₁).2.2.2
  have hs₁ : (⟨i₁.val % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = i₁ := Fin.ext (Nat.mod_eq_of_lt i₁.isLt)
  have he₁ : (⟨(i₁.val + d₁) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = j := Fin.ext hmod₁
  have hs₂ : (⟨j₁.val % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = j₁ := Fin.ext (Nat.mod_eq_of_lt j₁.isLt)
  have he₂ : (⟨(j₁.val + d₂) % C.len, Nat.mod_lt _ hm⟩ : Fin C.len) = i := Fin.ext hmod₂
  let arc₁' : G.Walk (C.verts i₁) (C.verts j) := arc₁.copy (congrArg C.verts hs₁) (congrArg C.verts he₁)
  let arc₂' : G.Walk (C.verts j₁) (C.verts i) := arc₂.copy (congrArg C.verts hs₂) (congrArg C.verts he₂)
  have harc₁'_p : arc₁'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact (C.arcWalk_isPath i₁.val d₁ hd₁_lt).support_nodup)
  have harc₂'_p : arc₂'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact (C.arcWalk_isPath j₁.val d₂ hd₂_lt).support_nodup)
  have harc₁'_len : arc₁'.length = d₁ := by rw [Walk.length_copy]; exact C.arcWalk_length i₁.val d₁ hd₁_lt
  have harc₂'_len : arc₂'.length = d₂ := by rw [Walk.length_copy]; exact C.arcWalk_length j₁.val d₂ hd₂_lt
  have hdisj_arcs : ∀ v ∈ arc₁'.reverse.support, v ∈ arc₂'.support → False := by
    intro v hv1 hv2
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hv1
    rw [Walk.support_copy] at hv2
    obtain ⟨t₁, ht1_le, ht1_eq⟩ := (C.arcWalk_mem_support i₁.val d₁ hd₁_lt v).mp hv1
    obtain ⟨t₂, ht2_le, ht2_eq⟩ := (C.arcWalk_mem_support j₁.val d₂ hd₂_lt v).mp hv2
    have hidx := Fin.val_eq_of_eq (C.inj (ht1_eq.trans ht2_eq.symm))
    dsimp only [i₁, j₁] at hidx
    have hLHS : ((i.val + 1) % C.len + t₁) % C.len = (i.val + (1 + t₁)) % C.len := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hRHS : ((j.val + 1) % C.len + t₂) % C.len = (i.val + (C.cycDist i j + 1 + t₂)) % C.len := by
      have hj_eq : ((j.val + 1) % C.len + t₂) % C.len = (j.val + 1 + t₂) % C.len := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hj_eq, show j.val + 1 + t₂ = j.val + (1 + t₂) by omega,
        Nat.add_mod, ← hmod_ij, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hLHS, hRHS] at hidx
    have hgap_diff : 0 < C.cycDist i j + 1 + t₂ - (1 + t₁) ∧
        C.cycDist i j + 1 + t₂ - (1 + t₁) < C.len := by omega
    refine mod_add_ne_mod_of_pos_lt_dn (i.val + (1 + t₁))
      (C.cycDist i j + 1 + t₂ - (1 + t₁)) C.len hgap_diff.1 hgap_diff.2 ?_
    rw [show i.val + (1 + t₁) + (C.cycDist i j + 1 + t₂ - (1 + t₁)) =
      i.val + (C.cycDist i j + 1 + t₂) by omega]
    exact hidx
  let seg₂ := Walk.cons hadj_succ arc₂'
  have hseg₂_p : seg₂.IsPath := Walk.IsPath.cons harc₂'_p fun hm' =>
    hdisj_arcs (C.verts i₁) (by
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy]
      exact (C.arcWalk_mem_support i₁.val d₁ hd₁_lt _).mpr ⟨0, Nat.zero_le _, by simp [hs₁]⟩) hm'
  have hdisj_1s : ∀ v ∈ arc₁'.reverse.support, v ∈ seg₂.support → v = C.verts i₁ := by
    intro v hv1 hv2
    rw [Walk.support_cons, List.mem_cons] at hv2
    rcases hv2 with rfl | hv2'
    · rfl
    · exact False.elim (hdisj_arcs v hv1 hv2')
  obtain ⟨hmid_p, hmid_supp⟩ := append_isPath_of_disjoint_dn harc₁'_p.reverse hseg₂_p hdisj_1s
  let mid := arc₁'.reverse.append seg₂
  have hz_nmid : z ∉ mid.support := fun hm' => by
    rcases (hmid_supp z).mp hm' with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h1
      exact hz_nC (C.arcWalk_mem_vertSet i₁.val d₁ hd₁_lt h1)
    · rw [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact hz_nC (C.mem_vertSet.mpr ⟨_, rfl⟩)
      · rw [Walk.support_copy] at h2'
        exact hz_nC (C.arcWalk_mem_vertSet j₁.val d₂ hd₂_lt h2')
  let cycPath := Walk.cons hzj mid
  have hcyc_p : cycPath.IsPath := Walk.IsPath.cons hmid_p hz_nmid
  have hcyc_len : cycPath.length = C.len := by
    simp only [cycPath, mid, seg₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      harc₁'_len, harc₂'_len]
    omega
  let C' := SimpleCycle.ofPath cycPath hcyc_p (by have := C.hlen; omega) hzi.symm
  have havoid' : ∀ idx : Fin C'.len, C'.verts idx ≠ w := fun idx hiw => by
    have hidx_le : idx.val ≤ cycPath.length := by
      have := idx.isLt; simp only [C', SimpleCycle.ofPath] at this; omega
    have hm' : w ∈ cycPath.support := by
      rw [← hiw]; exact getVert_mem_supp_of_bounds_dn hidx_le
    rw [Walk.support_cons, List.mem_cons] at hm'
    rcases hm' with rfl | hm''
    · exact hzw rfl
    · rcases (hmid_supp w).mp hm'' with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h1
        obtain ⟨k, hk⟩ := C.mem_vertSet.mp (C.arcWalk_mem_vertSet i₁.val d₁ hd₁_lt h1)
        exact havoid k hk
      · rw [Walk.support_cons, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact havoid i₁ rfl
        · rw [Walk.support_copy] at h2'
          obtain ⟨k, hk⟩ := C.mem_vertSet.mp (C.arcWalk_mem_vertSet j₁.val d₂ hd₂_lt h2')
          exact havoid k hk
  have hle := hC_max C' havoid'
  simp only [C', SimpleCycle.ofPath, hcyc_len] at hle
  omega

/-- **Cyclic Arc-Gap Bound**: on a cycle of length `N ≥ 3`, let `A = A_u ∪ A_v` have size
`m ≥ 2` with `c₀ = |A_u ∩ A_v|`, `A_u, A_v` nonempty. If every distinct pair in `A` has
clockwise distance `≥ 2` and every cross-pair has clockwise distance `≥ ℓ + 2`:
- if `c₀ = 0`: `2 * m + 2 * ℓ ≤ N`;
- if `c₀ = m`: `m * (ℓ + 2) ≤ N`;
- if `1 ≤ c₀ ∧ c₀ < m`: `2 * m + (c₀ + 1) * ℓ ≤ N`. -/
private lemma cyclic_gap_sum_bound_aux (N : ℕ) (hN : 3 ≤ N) (A_u A_v : Finset (Fin N))
    (m : ℕ) (hm_eq : (A_u ∪ A_v).card = m) (hm2 : 2 ≤ m)
    (hu_ne : A_u.Nonempty) (hv_ne : A_v.Nonempty) (ℓ : ℕ)
    (hgap2 : ∀ i j : Fin N, i ∈ A_u ∪ A_v → j ∈ A_u ∪ A_v → i ≠ j →
      2 ≤ (j.val + N - i.val) % N)
    (hgap_cross : ∀ i j : Fin N, ((i ∈ A_u ∧ j ∈ A_v) ∨ (i ∈ A_v ∧ j ∈ A_u)) → i ≠ j →
      ℓ + 2 ≤ (j.val + N - i.val) % N) :
    ((A_u ∩ A_v).card = 0 → 2 * m + 2 * ℓ ≤ N) ∧
    ((A_u ∩ A_v).card = m → m * (ℓ + 2) ≤ N) ∧
    (1 ≤ (A_u ∩ A_v).card → (A_u ∩ A_v).card < m →
      2 * m + ((A_u ∩ A_v).card + 1) * ℓ ≤ N) := by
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
    have hlt_f : (f t).val < (f ⟨t.val + 1, ht⟩).val :=
      f.strictMono (by simp [Fin.lt_def])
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
  refine ⟨?_, ?_, ?_⟩
  · intro hc0
    have hinter_empty : A_u ∩ A_v = ∅ := Finset.card_eq_zero.mp hc0
    obtain ⟨xu, hxu⟩ := hu_ne
    obtain ⟨xv, hxv⟩ := hv_ne
    obtain ⟨tu, htu⟩ := hmem_ex xu (Finset.mem_union_left _ hxu)
    obtain ⟨tv, htv⟩ := hmem_ex xv (Finset.mem_union_right _ hxv)
    have hnu : ∀ t, f t ∈ A_u → f t ∉ A_v := fun t h1 h2 => by
      have : f t ∈ A_u ∩ A_v := Finset.mem_inter.mpr ⟨h1, h2⟩
      rw [hinter_empty] at this; exact Finset.notMem_empty _ this
    obtain ⟨t₁, ht1u, ht1nv⟩ := hex_step (fun t => f t ∈ A_u) tu tv (htu ▸ hxu) (fun hm => by
      have : f tv ∈ A_u ∩ A_v := Finset.mem_inter.mpr ⟨hm, htv ▸ hxv⟩
      rw [hinter_empty] at this; exact Finset.notMem_empty _ this)
    have ht1_v : f (next t₁) ∈ A_v := by
      rcases Finset.mem_union.mp (hf_mem (next t₁)) with h | h
      · exact absurd h ht1nv
      · exact h
    obtain ⟨t₂, ht2v, ht2nu⟩ := hex_step (fun t => f t ∈ A_v) tv tu (htv ▸ hxv) (hnu tu (htu ▸ hxu))
    have ht2_u : f (next t₂) ∈ A_u := by
      rcases Finset.mem_union.mp (hf_mem (next t₂)) with h | h
      · exact h
      · exact absurd h ht2nu
    have ht12 : t₁ ≠ t₂ := fun heq => hnu t₁ ht1u (heq ▸ ht2v)
    have hbound := hsum_of_crossSet {t₁, t₂} fun t ht => by
      rcases Finset.mem_insert.mp ht with ht_eq | ht'
      · rw [ht_eq]; exact hstep_cross t₁ (Or.inl ⟨ht1u, ht1_v⟩)
      · rw [Finset.mem_singleton.mp ht']
        exact hstep_cross t₂ (Or.inr ⟨ht2v, ht2_u⟩)
    rw [Finset.card_pair ht12] at hbound
    omega
  · intro hcm
    have hinter_eq : A_u ∩ A_v = A := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left.trans Finset.subset_union_left)
      (by rw [hA_card]; omega)
    have hsub_u : A ⊆ A_u := by rw [← hinter_eq]; exact Finset.inter_subset_left
    have hsub_v : A ⊆ A_v := by rw [← hinter_eq]; exact Finset.inter_subset_right
    have hbound := hsum_of_crossSet Finset.univ fun t _ =>
      hstep_cross t (Or.inl ⟨hsub_u (hf_mem t), hsub_v (hf_mem (next t))⟩)
    rw [Finset.card_fin] at hbound
    nlinarith
  · intro hclo hchi
    let S₀ : Finset (Fin m) := Finset.univ.filter fun t : Fin m => f t ∈ A_u ∩ A_v
    have hS₀_card : S₀.card = (A_u ∩ A_v).card := by
      refine Finset.card_bij (fun t _ => f t) ?_ ?_ ?_
      · intro t ht; exact (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ heq; exact f.injective heq
      · intro x hx
        obtain ⟨t, rfl⟩ := hmem_ex x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    obtain ⟨t_in, ht_in⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
    have hsdiff_pos : 0 < (Finset.univ \ S₀).card := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) S₀
      rw [Finset.univ_inter, Finset.card_fin] at this
      omega
    obtain ⟨t_out, ht_out⟩ := Finset.card_pos.mp hsdiff_pos
    have ht_out_n : t_out ∉ S₀ := (Finset.mem_sdiff.mp ht_out).2
    obtain ⟨t₀, ht₀_nS, ht₀_next⟩ := hex_step (fun t => t ∉ S₀) t_out t_in ht_out_n (by simp [ht_in])
    have ht₀_next_S : next t₀ ∈ S₀ := by by_contra h; exact ht₀_next h
    have hbound := hsum_of_crossSet (insert t₀ S₀) fun t ht => by
      rcases Finset.mem_insert.mp ht with ht_eq | htS
      · rw [ht_eq]
        have hnext_inter : f (next t₀) ∈ A_u ∩ A_v := (Finset.mem_filter.mp ht₀_next_S).2
        obtain ⟨hnu, hnv⟩ := Finset.mem_inter.mp hnext_inter
        rcases Finset.mem_union.mp (hf_mem t₀) with htu | htv
        · exact hstep_cross t₀ (Or.inl ⟨htu, hnv⟩)
        · exact hstep_cross t₀ (Or.inr ⟨htv, hnu⟩)
      · have ht_inter : f t ∈ A_u ∩ A_v := (Finset.mem_filter.mp htS).2
        obtain ⟨htu, htv⟩ := Finset.mem_inter.mp ht_inter
        rcases Finset.mem_union.mp (hf_mem (next t)) with hnu | hnv
        · exact hstep_cross t (Or.inr ⟨htv, hnu⟩)
        · exact hstep_cross t (Or.inl ⟨htu, hnv⟩)
    rw [Finset.card_insert_of_notMem ht₀_nS, hS₀_card] at hbound
    linarith

theorem cyclic_gap_sum_bound (N : ℕ) (hN : 3 ≤ N) (A_u A_v : Finset (Fin N))
    (hm2 : 2 ≤ (A_u ∪ A_v).card) (hu_ne : A_u.Nonempty) (hv_ne : A_v.Nonempty) (ℓ : ℕ)
    (hgap2 : ∀ i j : Fin N, i ∈ A_u ∪ A_v → j ∈ A_u ∪ A_v → i ≠ j →
      2 ≤ (j.val + N - i.val) % N)
    (hgap_cross : ∀ i j : Fin N, ((i ∈ A_u ∧ j ∈ A_v) ∨ (i ∈ A_v ∧ j ∈ A_u)) → i ≠ j →
      ℓ + 2 ≤ (j.val + N - i.val) % N) :
    ((A_u ∩ A_v).card = 0 → 2 * (A_u ∪ A_v).card + 2 * ℓ ≤ N) ∧
    ((A_u ∩ A_v).card = (A_u ∪ A_v).card → (A_u ∪ A_v).card * (ℓ + 2) ≤ N) ∧
    (1 ≤ (A_u ∩ A_v).card → (A_u ∩ A_v).card < (A_u ∪ A_v).card →
      2 * (A_u ∪ A_v).card + ((A_u ∩ A_v).card + 1) * ℓ ≤ N) :=
  cyclic_gap_sum_bound_aux N hN A_u A_v (A_u ∪ A_v).card rfl hm2 hu_ne hv_ne ℓ hgap2 hgap_cross

private lemma longest_path_in_finset_dn {G : SimpleGraph α} [DecidableRel G.Adj]
    (O : Finset α) {u₀ v₀ : α} (hu₀ : u₀ ∈ O) (hv₀ : v₀ ∈ O) (huv₀ : G.Adj u₀ v₀) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ u v : α, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = ℓ ∧ (∀ z ∈ q.support, z ∈ O) ∧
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
  refine ⟨ℓ, hℓ_ge, u, v, q, hq, hq_len, hq_O, fun z hzO hz_nq => ⟨?_, ?_⟩⟩
  · intro huz
    let q' := Walk.cons huz.symm q
    have hq' : q'.IsPath := Walk.IsPath.cons hq hz_nq
    have hq'_len : q'.length = ℓ + 1 := by simp [q', hq_len, ℓ]
    have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with rfl | hz''
      · exact hzO
      · exact hq_O z' hz''
    have hlen_le : q'.support.toFinset.card ≤ O.card :=
      Finset.card_le_card fun z' hz' => hq'_O z' (List.mem_toFinset.mp hz')
    rw [List.toFinset_card_of_nodup hq'.support_nodup, Walk.length_support, hq'_len] at hlen_le
    have hm' : ℓ + 1 ∈ Lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨z, v, q', hq', hq'_len, hq'_O⟩⟩
    have := Finset.le_max' Lens (ℓ + 1) hm'
    omega
  · intro hvz
    let q' := Walk.cons hvz.symm q.reverse
    have hq' : q'.IsPath := Walk.IsPath.cons hq.reverse (by simpa using hz_nq)
    have hq'_len : q'.length = ℓ + 1 := by simp [q', hq_len, ℓ]
    have hq'_O : ∀ z' ∈ q'.support, z' ∈ O := fun z' hz' => by
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with rfl | hz''
      · exact hzO
      · rw [Walk.support_reverse, List.mem_reverse] at hz''
        exact hq_O z' hz''
    have hlen_le : q'.support.toFinset.card ≤ O.card :=
      Finset.card_le_card fun z' hz' => hq'_O z' (List.mem_toFinset.mp hz')
    rw [List.toFinset_card_of_nodup hq'.support_nodup, Walk.length_support, hq'_len] at hlen_le
    have hm' : ℓ + 1 ∈ Lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨z, u, q', hq', hq'_len, hq'_O⟩⟩
    have := Finset.le_max' Lens (ℓ + 1) hm'
    omega

/-- **Complement Independence Outside Longest Cycle (`x ≁ y`, `σ ≥ 7`)**:
Under `7 ≤ σ(G)`, `2|V(G)| ≤ 5σ(G) + 1`, `N(w) = {x, y}` with `¬ G.Adj x y`, and a maximum-length
cycle `C` in `G - {w}` of length `|C| ≥ 2σ(G)`, no two vertices outside `C ∪ {w}` are adjacent. -/
theorem longest_cycle_compl_indep_of_deg_two_nonadj [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ7 : 7 ≤ secondSmallestDegree G)
    (hcard_hi : 2 * Fintype.card α ≤ 5 * secondSmallestDegree G + 1)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hnadj : ¬ G.Adj x y)
    (hdeg_ge : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v)
    (C : SimpleCycle G) (havoid : ∀ i : Fin C.len, C.verts i ≠ w)
    (hC_len : 2 * secondSmallestDegree G ≤ C.len)
    (hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len) :
    ∀ u v : α, u ∉ C.vertSet → v ∉ C.vertSet → u ≠ w → v ≠ w → ¬ G.Adj u v := by
  classical
  let σ := secondSmallestDegree G
  let O : Finset α := (Finset.univ \ C.vertSet).erase w
  have hw_sdiff : w ∈ Finset.univ \ C.vertSet :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
      obtain ⟨i, hi⟩ := C.mem_vertSet.mp hm; exact havoid i hi⟩
  have hO_card : O.card + C.len + 1 = Fintype.card α := by
    have h1 := Finset.card_erase_add_one hw_sdiff
    have h2 := Finset.card_sdiff_add_card_inter Finset.univ C.vertSet
    rw [Finset.univ_inter, Finset.card_univ, C.card_vertSet] at h2
    dsimp only [O] at h1 ⊢; omega
  have h2O_le : 2 * O.card ≤ σ - 1 := by dsimp only [σ] at *; omega
  intro u₀ v₀ hu₀ hv₀ hu₀w hv₀w hu₀v₀
  have hu₀_O : u₀ ∈ O := Finset.mem_erase.mpr ⟨hu₀w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  have hv₀_O : v₀ ∈ O := Finset.mem_erase.mpr ⟨hv₀w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  obtain ⟨ℓ, hℓ_pos, u, v, q, hq, hq_len, hq_O, hq_max⟩ :=
    longest_path_in_finset_dn O hu₀_O hv₀_O hu₀v₀
  have hℓ_bound : ℓ + 1 ≤ O.card := by
    have hsub : q.support.toFinset ⊆ O := fun z hz => hq_O z (List.mem_toFinset.mp hz)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hq_len] at hc
    exact hc
  have h2ℓ_le : 2 * ℓ ≤ σ - 3 := by omega
  have hu_O : u ∈ O := hq_O u q.start_mem_support
  have hv_O : v ∈ O := hq_O v q.end_mem_support
  have hu_w : u ≠ w := (Finset.mem_erase.mp hu_O).1
  have hv_w : v ≠ w := (Finset.mem_erase.mp hv_O).1
  have hu_nC : u ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu_O)).2
  have hv_nC : v ∉ C.vertSet := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv_O)).2
  have hq_nw : w ∉ q.support := fun hm => (Finset.mem_erase.mp (hq_O w hm)).1 rfl
  have hq_disj : ∀ z ∈ q.support, z ∉ C.vertSet := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hq_O z hz))).2
  have huv_ne : u ≠ v := fun heq => by
    have h0_eq : q.getVert 0 = q.getVert q.length := by
      rw [Walk.getVert_zero, Walk.getVert_length]; exact heq
    have := getVert_inj_of_isPath hq (Nat.zero_le _) le_rfl h0_eq
    omega
  have hN_O_le : ∀ z₀, z₀ = u ∨ z₀ = v → ((G.neighborFinset z₀) ∩ O).card ≤ ℓ := by
    intro z₀ hz₀
    have hsub : (G.neighborFinset z₀) ∩ O ⊆ (q.support.toFinset).erase z₀ := by
      intro z hz
      obtain ⟨hzN, hzO⟩ := Finset.mem_inter.mp hz
      have hadj : G.Adj z₀ z := (G.mem_neighborFinset z₀ z).mp hzN
      refine Finset.mem_erase.mpr ⟨hadj.ne.symm, List.mem_toFinset.mpr ?_⟩
      by_contra hnq
      rcases hz₀ with rfl | rfl
      · exact (hq_max z hzO hnq).1 hadj
      · exact (hq_max z hzO hnq).2 hadj
    have hc := Finset.card_le_card hsub
    have hz₀_supp : z₀ ∈ q.support.toFinset := List.mem_toFinset.mpr (by
      rcases hz₀ with rfl | rfl <;> [exact q.start_mem_support; exact q.end_mem_support])
    rw [Finset.card_erase_of_mem hz₀_supp, List.toFinset_card_of_nodup hq.support_nodup,
      Walk.length_support, hq_len] at hc
    omega
  let Au : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj u (C.verts i)
  let Av : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj v (C.verts i)
  have hdeg_split : ∀ z₀, z₀ ≠ w → z₀ ∉ C.vertSet → z₀ ∈ O →
      G.degree z₀ ≤ 1 + ((G.neighborFinset z₀) ∩ O).card +
        (Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).card := by
    intro z₀ hz₀_w hz₀_nC _
    have hcov : G.neighborFinset z₀ ⊆
        insert w ((G.neighborFinset z₀ ∩ O) ∪
          (Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).image C.verts) := by
      intro z hz
      by_cases hzw : z = w
      · subst hzw; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hzC : z ∈ C.vertSet
        · obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (G.mem_neighborFinset z₀ _).mp hz⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨hz, Finset.mem_erase.mpr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩⟩⟩)
    have hc := Finset.card_le_card hcov
    rw [G.card_neighborFinset_eq_degree] at hc
    have h1 := Finset.card_insert_le w ((G.neighborFinset z₀ ∩ O) ∪
      (Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).image C.verts)
    have h2 := Finset.card_union_le (G.neighborFinset z₀ ∩ O)
      ((Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).image C.verts)
    have h3 := Finset.card_image_le (s := Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i))
      (f := C.verts)
    omega
  have hdeg_split_nw : ∀ z₀, z₀ ≠ w → ¬ G.Adj w z₀ → z₀ ∉ C.vertSet → z₀ ∈ O →
      G.degree z₀ ≤ ((G.neighborFinset z₀) ∩ O).card +
        (Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).card := by
    intro z₀ hz₀_w hnwz₀ hz₀_nC _
    have hcov : G.neighborFinset z₀ ⊆
        (G.neighborFinset z₀ ∩ O) ∪
          (Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).image C.verts := by
      intro z hz
      have hzw : z ≠ w := fun heq => hnwz₀ (heq ▸ ((G.mem_neighborFinset z₀ z).mp hz).symm)
      by_cases hzC : z ∈ C.vertSet
      · obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (G.mem_neighborFinset z₀ _).mp hz⟩, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hz, Finset.mem_erase.mpr ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩⟩⟩)
    have hc := Finset.card_le_card hcov
    rw [G.card_neighborFinset_eq_degree] at hc
    have h2 := Finset.card_union_le (G.neighborFinset z₀ ∩ O)
      ((Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i)).image C.verts)
    have h3 := Finset.card_image_le (s := Finset.univ.filter fun i : Fin C.len => G.Adj z₀ (C.verts i))
      (f := C.verts)
    omega
  have hAu_ge : σ - 1 - ℓ ≤ Au.card := by
    have h1 := hdeg_split u hu_w hu_nC hu_O
    have h2 := hN_O_le u (Or.inl rfl)
    have h3 := hdeg_ge u hu_w
    dsimp only [σ, Au] at *; omega
  have hAv_ge : σ - 1 - ℓ ≤ Av.card := by
    have h1 := hdeg_split v hv_w hv_nC hv_O
    have h2 := hN_O_le v (Or.inr rfl)
    have h3 := hdeg_ge v hv_w
    dsimp only [σ, Av] at *; omega
  have hAu_Av_sum : ℓ = 1 → 2 * σ - 3 ≤ Au.card + Av.card := by
    intro hℓ1
    have hq_edge : G.Adj u v := by
      have ha := q.adj_getVert_succ (i := 0) (by omega)
      have hl1 : q.getVert 1 = v := by rw [← hℓ1, ← hq_len, Walk.getVert_length]
      rwa [Walk.getVert_zero, hl1] at ha
    have hnot_both : ¬ (G.Adj w u ∧ G.Adj w v) := fun ⟨hwu, hwv⟩ => by
      have hmu : u ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr hwu
      have hmv : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hmu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hmv with rfl | hv'
      · exact huv_ne rfl
      · exact hnadj ((Finset.mem_singleton.mp hv') ▸ hq_edge)
      · exact hnadj ((Finset.mem_singleton.mp hu') ▸ hq_edge.symm)
      · exact huv_ne ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)
    by_cases hwu : G.Adj w u
    · have hnwv : ¬ G.Adj w v := fun hwv => hnot_both ⟨hwu, hwv⟩
      have h1 := hdeg_split_nw v hv_w hnwv hv_nC hv_O
      have h2 := hN_O_le v (Or.inr rfl)
      have h3 := hdeg_ge v hv_w
      dsimp only [σ, Av] at *; omega
    · have h1 := hdeg_split_nw u hu_w hwu hu_nC hu_O
      have h2 := hN_O_le u (Or.inl rfl)
      have h3 := hdeg_ge u hu_w
      dsimp only [σ, Au] at *; omega
  have hAu_ne : Au.Nonempty := Finset.card_pos.mp (by omega)
  have hAv_ne : Av.Nonempty := Finset.card_pos.mp (by omega)
  have hm_ge2 : 2 ≤ (Au ∪ Av).card := by
    have := Finset.card_le_card (Finset.subset_union_left : Au ⊆ Au ∪ Av)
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
    · exact longest_cycle_no_consec_nbr C havoid hC_max hu_nC hu_w i
        ⟨(Finset.mem_filter.mp hiu).2, hj_eq ▸ (Finset.mem_filter.mp hju).2⟩
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q hq hq_disj hq_nw hij
        ((Finset.mem_filter.mp hiu).2.symm) (Finset.mem_filter.mp hjv).2
      dsimp only [SimpleCycle.cycDist] at h; omega
    · have h := longest_cycle_gap_of_disjoint_path C havoid hC_max q.reverse hq.reverse
        (fun z hz => hq_disj z (by simpa using hz)) (by simpa using hq_nw) hij
        ((Finset.mem_filter.mp hiv).2.symm) (Finset.mem_filter.mp hju).2
      dsimp only [SimpleCycle.cycDist] at h; omega
    · exact longest_cycle_no_consec_nbr C havoid hC_max hv_nC hv_w i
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
  obtain ⟨hb0, hbm, hbmi⟩ := cyclic_gap_sum_bound C.len C.hlen Au Av hm_ge2 hAu_ne hAv_ne ℓ hgap2 hgap_cross
  have hC_upper : 2 * C.len + 2 * (ℓ + 1) ≤ 5 * σ - 1 := by dsimp only [σ] at *; omega
  have hunion_add := Finset.card_union_add_card_inter Au Av
  let c₀ := (Au ∩ Av).card
  let m := (Au ∪ Av).card
  have hAu_le_m : Au.card ≤ m := Finset.card_le_card Finset.subset_union_left
  have hAv_le_m : Av.card ≤ m := Finset.card_le_card Finset.subset_union_right
  have hc0_le_Au : c₀ ≤ Au.card := Finset.card_le_card Finset.inter_subset_left
  by_cases hc0 : c₀ = 0
  · have h1 := hb0 hc0
    by_cases hℓ1 : ℓ = 1
    · have := hAu_Av_sum hℓ1; dsimp only [m, c₀] at *; omega
    · dsimp only [m, c₀] at *; omega
  · by_cases hcm : c₀ = m
    · have h1 := hbm hcm
      have hAu_eq : Au.card = m := by omega
      by_cases hℓ1 : ℓ = 1
      · have hs := hAu_Av_sum hℓ1
        have hm_lb : σ - 1 ≤ m := by omega
        have h1' : (σ - 1) * 3 ≤ m * (ℓ + 2) := by
          rw [hℓ1]; exact Nat.mul_le_mul_right 3 hm_lb
        rw [hℓ1] at h1
        dsimp only [m] at h1'
        omega
      · have hm_lb : σ - 1 - ℓ ≤ m := by rw [← hAu_eq]; exact hAu_ge
        have hℓ2 : 2 ≤ ℓ := by omega
        have hprod : (σ - 1 - ℓ) * (ℓ + 2) ≤ C.len :=
          (Nat.mul_le_mul_right (ℓ + 2) hm_lb).trans h1
        have h1z : (ℓ : ℤ) ≥ 2 := by omega
        have h2z : 2 * (ℓ : ℤ) ≤ (σ : ℤ) - 3 := by omega
        have h3z : 7 ≤ (σ : ℤ) := by omega
        have h4z : 2 * (C.len : ℤ) + 2 * ((ℓ : ℤ) + 1) ≤ 5 * (σ : ℤ) - 1 := by omega
        have h5z : ((σ : ℤ) - 1 - (ℓ : ℤ)) * ((ℓ : ℤ) + 2) ≤ (C.len : ℤ) := by
          have hsub_z : ((σ - 1 - ℓ : ℕ) : ℤ) = (σ : ℤ) - 1 - (ℓ : ℤ) := by omega
          rw [← hsub_z]
          exact_mod_cast hprod
        have hquad : 0 ≤ ((ℓ : ℤ) - 2) * (2 * (σ : ℤ) - 2 * (ℓ : ℤ) - 8) :=
          mul_nonneg (by omega) (by omega)
        linarith
    · have h1 := hbmi (by omega) (by omega)
      by_cases hℓ1 : ℓ = 1
      · have hs := hAu_Av_sum hℓ1
        rw [hℓ1] at h1
        dsimp only [m, c₀] at hc0 hcm
        have hm_gt_c0 : (Au ∩ Av).card + 1 ≤ (Au ∪ Av).card := by omega
        omega
      · have hℓ2 : 2 ≤ ℓ := by omega
        have h1z : 2 * (m : ℤ) + ((c₀ : ℤ) + 1) * (ℓ : ℤ) ≤ (C.len : ℤ) := by exact_mod_cast h1
        have h2z : 2 * (ℓ : ℤ) ≤ (σ : ℤ) - 3 := by omega
        have hσz : 7 ≤ (σ : ℤ) := by omega
        have h3z : (σ : ℤ) - 1 - (ℓ : ℤ) ≤ (Au.card : ℤ) := by omega
        have h4z : (σ : ℤ) - 1 - (ℓ : ℤ) ≤ (Av.card : ℤ) := by omega
        have h5z : (m : ℤ) + (c₀ : ℤ) = (Au.card : ℤ) + (Av.card : ℤ) := by exact_mod_cast hunion_add
        have h6z : 2 * (C.len : ℤ) + 2 * ((ℓ : ℤ) + 1) ≤ 5 * (σ : ℤ) - 1 := by omega
        have hquad1 : 0 ≤ ((c₀ : ℤ) - 1) * ((ℓ : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        linarith

/-! ## Section 4: Main Theorem — All-`σ ≥ 1` Elimination of `deg(w) = 2`, `x ≁ y` -/

/-- **All-`σ ≥ 1` Degree-2 Non-Adjacent Neighbor Elimination**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph (`∀ v, distEven v ≤ 1 + σ`),
no vertex `w` of degree `2` has non-adjacent neighbors (`N(w) = {x, y}` with `¬ G.Adj x y`). -/
theorem not_exists_deg_two_nonadj_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hnadj : ¬ G.Adj x y) :
    False := by
  classical
  let σ := secondSmallestDegree G
  have hσ_pos : 1 ≤ σ := secondSmallestDegree_pos_of_connected G hG
  by_cases hσ1 : σ = 1
  · exact hnt (conjecture189_of_sigma_eq_one G hG hσ hσ1)
  by_cases hσ6 : σ ≤ 6
  · have hle := card_le_two_sigma_add_three_of_deg_two_nonadj_of_sigma_le_six G hG hσ
      (by omega) hσ6 hxy hnbr hnadj
    exact hnt (conjecture189_of_card_le_two_sigma_add_three G hG hσ hle)
  have hσ7 : 7 ≤ σ := by omega
  have hσ5 : 5 ≤ σ := by omega
  have hcard_lo : 2 * σ + 4 ≤ Fintype.card α := by
    by_contra hlt
    exact hnt (conjecture189_of_card_le_two_sigma_add_three G hG hσ (by omega))
  have h5_2 : 2 * Fintype.card α ≤ 5 * σ + 1 :=
    two_mul_card_le_five_sigma_add_one_of_deg_two_nonadj G hG hσ hσ5 hxy hnbr hnadj
  have hcard_hi : Fintype.card α ≤ 3 * σ := by omega
  have hw2 : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hw2_lt : G.degree w < secondSmallestDegree G := by omega
  have hdeg_ge : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv =>
    degree_ge_sigma_of_deg_two_dn G hw2_lt hv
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
    have hnw_a : ¬ G.Adj w a := fun hwa => by
      let q' := Walk.cons hwa q
      have hq' : q'.IsPath := Walk.IsPath.cons hq hqw
      have hq'_len : q'.length + 1 = Fintype.card α := by simp [q', hq_len]
      exact hnt ⟨w, b, q', walk_isHamiltonian_of_length_eq_card_sub_one_dn q' hq' hq'_len⟩
    have hnw_b : ¬ G.Adj w b := fun hwb => by
      let q' := Walk.cons hwb q.reverse
      have hq' : q'.IsPath := Walk.IsPath.cons hq.reverse (by simpa using hqw)
      have hq'_len : q'.length + 1 = Fintype.card α := by simp [q', hq_len]
      exact hnt ⟨w, a, q', walk_isHamiltonian_of_length_eq_card_sub_one_dn q' hq' hq'_len⟩
    have haw : a ≠ w := fun heq => hqw (heq ▸ q.start_mem_support)
    have hbw : b ≠ w := fun heq => hqw (heq ▸ q.end_mem_support)
    have hna : w ∉ G.neighborFinset a := fun hm => hnw_a ((G.mem_neighborFinset a w).mp hm).symm
    have hnb : w ∉ G.neighborFinset b := fun hm => hnw_b ((G.mem_neighborFinset b w).mp hm).symm
    rw [Finset.erase_eq_of_notMem hna, Finset.erase_eq_of_notMem hnb,
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
    exact ⟨hdeg_ge a haw, hdeg_ge b hbw⟩
  have hno_ham_cycle : ¬ ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧
      C.len + 1 = Fintype.card α := by
    rintro ⟨C, hc_av, hc_len⟩
    have hx_inC : x ∈ C.vertSet := by
      have hc_sub : C.vertSet ⊆ Finset.univ.erase w := fun z hz => by
        obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hz
        exact Finset.mem_erase.mpr ⟨hc_av i, Finset.mem_univ _⟩
      have hc_card : (Finset.univ.erase w : Finset α).card ≤ C.vertSet.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, C.card_vertSet]; omega
      have heq := Finset.eq_of_subset_of_card_le hc_sub hc_card
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwx.ne.symm, Finset.mem_univ _⟩
    obtain ⟨i₀, hi₀⟩ := C.mem_vertSet.mp hx_inC
    exact hnt (hamiltonian_of_cycle_avoiding_deg_two C hc_av hc_len (hi₀ ▸ hwx))
  obtain ⟨C₀, hC₀_av, hC₀_ge⟩ := exists_cycle_ge_two_sigma_of_hamPath_avoiding G σ
    (by omega) hcard_hi h2c_w hdeg_min ⟨a₀, b₀, p₀, hp₀, by omega, hw₀⟩ hend_deg hno_ham_cycle
  let CycLens : Finset ℕ := (Finset.range (Fintype.card α)).filter fun k =>
    ∃ C : SimpleCycle G, (∀ i : Fin C.len, C.verts i ≠ w) ∧ C.len = k
  have hC₀_lt : C₀.len < Fintype.card α := by
    have hc_sub : C₀.vertSet ⊆ Finset.univ.erase w := fun z hz => by
      obtain ⟨i, rfl⟩ := C₀.mem_vertSet.mp hz
      exact Finset.mem_erase.mpr ⟨hC₀_av i, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hc_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, C₀.card_vertSet] at hc
    omega
  have hC₀_mem : C₀.len ∈ CycLens :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hC₀_lt, ⟨C₀, hC₀_av, rfl⟩⟩
  let maxLen := CycLens.max' ⟨C₀.len, hC₀_mem⟩
  have hmax_ge : C₀.len ≤ maxLen := Finset.le_max' CycLens C₀.len hC₀_mem
  obtain ⟨_, C, hC_av, hC_len_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem CycLens ⟨C₀.len, hC₀_mem⟩)
  have hC_ge : 2 * σ ≤ C.len := by omega
  have hC_max : ∀ C' : SimpleCycle G, (∀ idx : Fin C'.len, C'.verts idx ≠ w) → C'.len ≤ C.len := by
    intro C' hC'_av
    have hc_sub : C'.vertSet ⊆ Finset.univ.erase w := fun z hz => by
      obtain ⟨i, rfl⟩ := C'.mem_vertSet.mp hz
      exact Finset.mem_erase.mpr ⟨hC'_av i, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hc_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, C'.card_vertSet] at hc
    have hm : C'.len ∈ CycLens := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨C', hC'_av, rfl⟩⟩
    have := Finset.le_max' CycLens C'.len hm
    omega
  have hC_ne_all : C.len + 1 ≠ Fintype.card α := fun heq => hno_ham_cycle ⟨C, hC_av, heq⟩
  have hC_lt_all : C.len + 2 ≤ Fintype.card α := by
    have hc_sub : C.vertSet ⊆ Finset.univ.erase w := fun z hz => by
      obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hz
      exact Finset.mem_erase.mpr ⟨hC_av i, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hc_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, C.card_vertSet] at hc
    omega
  have hO_indep : ∀ u v : α, u ∉ C.vertSet → v ∉ C.vertSet → u ≠ w → v ≠ w → ¬ G.Adj u v :=
    longest_cycle_compl_indep_of_deg_two_nonadj G hσ7 h5_2 hxy hnbr hnadj hdeg_ge C hC_av hC_ge hC_max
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
        intro hadj
        exact longest_cycle_no_consec_nbr C hC_av hC_max hv_nC hvw i ⟨(Finset.mem_filter.mp hi).2, hadj⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
        intro hadj
        exact longest_cycle_no_consec_nbr C hC_av hC_max hv_nC hvw i ⟨(Finset.mem_filter.mp hi).2, hadj.symm⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs₂
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact longest_cycle_succ_indep C hC_av hC_max hv_nC hvw hij
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hI_le := no_indep_ge_sigma_add_one_of_deg_two G hG hσ hσ5 hcard_lo hcard_hi hw2 hw_nI hI_ind
    rw [Finset.card_insert_of_notMem hv_ns, hsucc_card] at hI_le
    dsimp only [σ] at hI_le hIv_ge
    omega
  · push Not at hex_other
    have hO_sub : O ⊆ {x, y} := fun v hv => by
      by_cases hvx : v = x
      · subst hvx; simp
      · have hvy := hex_other v hv hvx
        simp [hvy]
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
      have hC_len3 : C.len + 3 = Fintype.card α := by omega
      let Ix : Finset (Fin C.len) := Finset.univ.filter fun i => G.Adj x (C.verts i)
      have hx_N_sub : (G.neighborFinset x).erase w ⊆ Ix.image C.verts := by
        intro z hz
        obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
        have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzN
        have hzC : z ∈ C.vertSet := by
          by_contra hz_nC
          exact hO_indep x z hx_nC hz_nC hwx.ne.symm hzw hxz
        obtain ⟨i, rfl⟩ := C.mem_vertSet.mp hzC
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, rfl⟩
      have hIx_ge : σ - 1 ≤ Ix.card := by
        have hc := (Finset.card_le_card hx_N_sub).trans Finset.card_image_le
        have := hdeg_min x hwx.ne.symm
        omega
      let succ_x : Finset α := Ix.image fun i =>
        C.verts ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩
      have hsucc_card : succ_x.card = Ix.card := by
        refine Finset.card_image_of_injOn fun i _ j _ heq => ?_
        have hval := congrArg Fin.val (C.inj heq)
        dsimp only at hval
        by_contra hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine mod_add_ne_mod_of_pos_lt_dn (i.val + 1) (j.val - i.val) C.len (by omega)
            (by have := j.isLt; omega) ?_
          rw [show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]; exact hval
        · refine mod_add_ne_mod_of_pos_lt_dn (j.val + 1) (i.val - j.val) C.len (by omega)
            (by have := i.isLt; omega) ?_
          rw [show j.val + 1 + (i.val - j.val) = i.val + 1 by omega]; exact hval.symm
      let I := insert x (insert y succ_x)
      have hx_ns : x ∉ insert y succ_x := fun hm => by
        rcases Finset.mem_insert.mp hm with heq | hs
        · exact hxy heq
        · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hs
          exact hx_nC (hi_eq ▸ C.mem_vertSet.mpr ⟨_, rfl⟩)
      have hy_ns : y ∉ succ_x := fun hm => by
        obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hm
        exact hy_nC (hi_eq ▸ C.mem_vertSet.mpr ⟨_, rfl⟩)
      have hw_nI : w ∉ I := fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hwx.ne rfl
        · rcases Finset.mem_insert.mp hm' with rfl | hs
          · exact hwy.ne rfl
          · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hs
            exact hC_av _ hi_eq
      have hy_nadj_succ : ∀ z ∈ succ_x, ¬ G.Adj y z := fun z hz hyz => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact hnt (hamiltonian_of_cycle_missing_two_nbrs_adj_succ C hC_av hx_nC hy_nC
          hwx.ne.symm hwy.ne.symm hxy hC_len3 hwx hwy (Finset.mem_filter.mp hi).2 hyz)
      have hI_ind : ∀ u₁ ∈ I, ∀ u₂ ∈ I, ¬ G.Adj u₁ u₂ := by
        intro u₁ hu₁ u₂ hu₂
        rcases Finset.mem_insert.mp hu₁ with rfl | hu₁'
        · rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
          · exact G.loopless.irrefl _
          · rcases Finset.mem_insert.mp hu₂' with rfl | hs₂
            · exact hnadj
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₂
              intro hadj
              exact longest_cycle_no_consec_nbr C hC_av hC_max hx_nC hwx.ne.symm i
                ⟨(Finset.mem_filter.mp hi).2, hadj⟩
        · rcases Finset.mem_insert.mp hu₁' with rfl | hs₁
          · rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
            · exact fun h => hnadj h.symm
            · rcases Finset.mem_insert.mp hu₂' with rfl | hs₂
              · exact G.loopless.irrefl _
              · exact hy_nadj_succ _ hs₂
          · rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
              intro hadj
              exact longest_cycle_no_consec_nbr C hC_av hC_max hx_nC hwx.ne.symm i
                ⟨(Finset.mem_filter.mp hi).2, hadj.symm⟩
            · rcases Finset.mem_insert.mp hu₂' with rfl | hs₂
              · intro hadj; exact hy_nadj_succ _ hs₁ hadj.symm
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs₁
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs₂
                by_cases hij : i = j
                · subst hij; exact G.loopless.irrefl _
                · exact longest_cycle_succ_indep C hC_av hC_max hx_nC hwx.ne.symm hij
                    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hI_le := no_indep_ge_sigma_add_one_of_deg_two G hG hσ hσ5 hcard_lo hcard_hi hw2 hw_nI hI_ind
      rw [Finset.card_insert_of_notMem hx_ns, Finset.card_insert_of_notMem hy_ns, hsucc_card] at hI_le
      dsimp only [σ] at hI_le hIx_ge
      omega

end DegTwoNonAdjElim

end Wowii189

