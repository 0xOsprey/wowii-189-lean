module

public import Wowii189.ComponentBounds
public import Wowii189.LongestPathBounds
public import Wowii189.GapAndSaturation

/-!
# Branch 1 Component Gap, Private-Attachment, and Attachment Bottleneck Bounds

Proves universal all-`σ` structural theorems on a longest path `p : G.Walk a b` of maximum
length `L` and a connected component `H = complComp G p w₀` of `G - V(P)`:

1. **Disjoint-Path & Connected-Component Attachment Gaps (Section 1)**:
   - `path_len_add_two_le_index_sub_of_disjoint_path`: any disjoint path `q : G.Walk u v`
     attaching `u ~ p_i` and `v ~ p_j` (`i < j`) forces `q.length + 2 ≤ j - i`.
   - `index_bounds_of_disjoint_path`: if `q : G.Walk u v` attaches `u ~ p_i`, then
     `q.length + 1 ≤ i` and `i + q.length + 1 ≤ p.length`.
   - `not_adj_stride_one_or_two_of_ne_in_complComp`: distinct `u ≠ v` in `H` cannot attach
     at distance `1` or `2` along `p`.
   - `not_adj_stride_three_of_not_adj_in_complComp`: non-adjacent `u, v ∈ H` cannot attach at
     distance `3` along `p`.
   - `attach_stride_two_unique_neighbor`: any stride-2 attachment pair `p_i, p_{i+2} ∈ N_P(H)`
     has a unique shared neighbor `u ∈ H`.
   - `not_adj_complComp_of_pred_or_succ_attach`: if `p_i ∈ N_P(H)`, neither `p_{i-1}` nor
     `p_{i+1}` has any neighbor in `H`.
2. **Sharpened Closed-Neighborhood-Plus-AllShared-Plus-Private Bound (Section 2)**:
   - `card_closedNbhdAttach_add_allShared_add_compN2_add_private_le_sigma`:
     `|closedNbhdAttach u| + |allSharedAttach u| + |compN2 u| + [privateAttach u ≠ ∅] ≤ σ(G)`.
3. **Attachment Second-Neighborhood Bottleneck Bound (Section 3)**:
   - `card_attach_compN2_le_nonComp_deg` & `card_attach_compN2_le_nonComp_deg_uncond`:
     for every internal attachment `x = p_i ∈ N_P(H)`,
     `|N_2(x) ∩ H| ≤ |N(x) \ H|`, and `|N_2(x) ∩ H| + 1 ≤ |N(x) \ H|` whenever
     `¬ G.Adj p_{i-1} p_{i+1}`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section Branch1Gaps

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Local Private Walk Helpers -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_support_eq_cons_tail {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

omit [Fintype α] [DecidableEq α] in
private lemma append_isPath_of_disjoint {G : SimpleGraph α} {u v w : α}
    {q₁ : G.Walk u v} {q₂ : G.Walk v w}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdisj : ∀ x ∈ q₁.support, x ∈ q₂.support → x = v) :
    (q₁.append q₂).IsPath ∧
      (∀ x, x ∈ (q₁.append q₂).support ↔ x ∈ q₁.support ∨ x ∈ q₂.support) := by
  have hhead : q₂.support = v :: q₂.support.tail := walk_support_eq_cons_tail q₂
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
private lemma walk_suffix_from {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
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
private lemma walk_prefix_to {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i < p.length) :
    ∃ q : G.Walk a (p.getVert i),
      q.IsPath ∧ q.length = i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, t ≤ i ∧ p.getVert t = x) := by
  obtain ⟨p₁, _, _, hp₁_len, _, hsupp_p, hget1, _⟩ := walk_split_at_path p i hi
  have hp₁_nodup : p₁.support.Nodup := by
    have hp_nodup : (p₁.support ++ _).Nodup := hsupp_p ▸ hp.support_nodup
    exact hp_nodup.of_append_left
  refine ⟨p₁, Walk.IsPath.mk' hp₁_nodup, hp₁_len, fun x => ?_⟩
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨t, ht_eq, ht_le⟩
    refine ⟨t, by omega, ?_⟩
    rw [← hget1 t (by omega), ht_eq]
  · rintro ⟨t, ht_le, ht_eq⟩
    refine ⟨t, ?_, by omega⟩
    rw [hget1 t (by omega), ht_eq]

/-! ## Section 1: Disjoint-Path & Connected-Component Attachment Gaps -/

omit [Fintype α] [DecidableEq α] in
/-- If a path `q : G.Walk u v` disjoint from a longest path `p` attaches `u ~ p_i` and `v ~ p_j`
with `i < j ≤ p.length`, then `q.length + 2 ≤ j - i`. -/
theorem path_len_add_two_le_index_sub_of_disjoint_path {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hui : G.Adj u (p.getVert i)) (hvj : G.Adj v (p.getVert j)) :
    q.length + 2 ≤ j - i := by
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_prefix_to hp (by omega : i < p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_suffix_from hp hj
  have hv_np₂ : v ∉ p₂.support := fun hm =>
    hq_disj v q.end_mem_support (by
      obtain ⟨t, _, ht_le, ht_eq⟩ := (hp₂_supp v).mp hm
      exact ht_eq ▸ Walk.getVert_mem_support p t)
  let s₁ : G.Walk v b := Walk.cons hvj p₂
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₂ hv_np₂
  have hdisj_qs : ∀ x ∈ q.support, x ∈ s₁.support → x = v := by
    intro x hxq hxs₁
    rw [Walk.support_cons, List.mem_cons] at hxs₁
    rcases hxs₁ with heq | hxp₂
    · exact heq
    · obtain ⟨t, _, _, ht_eq⟩ := (hp₂_supp x).mp hxp₂
      exact absurd (ht_eq ▸ Walk.getVert_mem_support p t) (hq_disj x hxq)
  obtain ⟨hs₂, hs₂_supp⟩ := append_isPath_of_disjoint hq hs₁ hdisj_qs
  let s₂ := q.append s₁
  have hs₂_sub : ∀ x ∈ s₂.support, x ∈ q.support ∨ ∃ t, j ≤ t ∧ t ≤ p.length ∧ p.getVert t = x := by
    intro x hx
    rw [hs₂_supp] at hx
    rcases hx with hxq | hxs₁
    · exact Or.inl hxq
    · rw [Walk.support_cons, List.mem_cons] at hxs₁
      rcases hxs₁ with rfl | hxp₂
      · exact Or.inl q.end_mem_support
      · exact Or.inr ((hp₂_supp x).mp hxp₂)
  have hpi_ns₂ : p.getVert i ∉ s₂.support := by
    intro hm
    rcases hs₂_sub (p.getVert i) hm with hpiq | ⟨t, hjt, htp, ht_eq⟩
    · exact hq_disj (p.getVert i) hpiq (Walk.getVert_mem_support p i)
    · have hinj := getVert_inj_of_isPath hp (by omega : i ≤ p.length) htp ht_eq.symm
      omega
  let s₃ : G.Walk (p.getVert i) b := Walk.cons hui.symm s₂
  have hs₃ : s₃.IsPath := Walk.IsPath.cons hs₂ hpi_ns₂
  have hdisj_13 : ∀ x ∈ p₁.support, x ∈ s₃.support → x = p.getVert i := by
    intro x hxp₁ hxs₃
    obtain ⟨t₁, ht₁_le, ht₁_eq⟩ := (hp₁_supp x).mp hxp₁
    rw [Walk.support_cons, List.mem_cons] at hxs₃
    rcases hxs₃ with heq | hxs₂
    · exact heq
    · rcases hs₂_sub x hxs₂ with hxq | ⟨t₂, hjt₂, ht₂_p, ht₂_eq⟩
      · exact absurd (ht₁_eq ▸ Walk.getVert_mem_support p t₁) (hq_disj x hxq)
      · have hinj := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₂_p
          (ht₁_eq.trans ht₂_eq.symm)
        omega
  obtain ⟨hr, _⟩ := append_isPath_of_disjoint hp₁ hs₃ hdisj_13
  let r := p₁.append s₃
  have hr_len : r.length = i + 1 + q.length + 1 + (p.length - j) := by
    simp only [r, s₃, s₂, s₁, Walk.length_append, Walk.length_cons, hp₁_len, hp₂_len]
    omega
  have hle := hmax a b r hr
  omega

omit [Fintype α] [DecidableEq α] in
/-- If a path `q : G.Walk u v` disjoint from a longest path `p` attaches `u ~ p_i`, then
`q.length + 1 ≤ i` and `i + q.length + 1 ≤ p.length`. -/
theorem index_bounds_of_disjoint_path {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (hui : G.Adj u (p.getVert i)) :
    q.length + 1 ≤ i ∧ i + q.length + 1 ≤ p.length := by
  have hleft : ∀ {a' b' : α} {p' : G.Walk a' b'}, p'.IsPath → p'.length = L →
      (∀ z ∈ q.support, z ∉ p'.support) → ∀ {k : ℕ}, k ≤ p'.length →
      G.Adj u (p'.getVert k) → q.length + 1 ≤ k := by
    intro a' b' p' hp' hlen' hdisj' k hk huk
    obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_suffix_from hp' hk
    have hu_np₂ : u ∉ p₂.support := fun hm =>
      hdisj' u q.start_mem_support (by
        obtain ⟨t, _, _, ht_eq⟩ := (hp₂_supp u).mp hm
        exact ht_eq ▸ Walk.getVert_mem_support p' t)
    let s : G.Walk u b' := Walk.cons huk p₂
    have hs : s.IsPath := Walk.IsPath.cons hp₂ hu_np₂
    have hdisj_qs : ∀ x ∈ q.reverse.support, x ∈ s.support → x = u := by
      intro x hxq hxs
      have hxq' : x ∈ q.support := by simpa using hxq
      rw [Walk.support_cons, List.mem_cons] at hxs
      rcases hxs with heq | hxp₂
      · exact heq
      · obtain ⟨t, _, _, ht_eq⟩ := (hp₂_supp x).mp hxp₂
        exact absurd (ht_eq ▸ Walk.getVert_mem_support p' t) (hdisj' x hxq')
    obtain ⟨hr, _⟩ := append_isPath_of_disjoint hq.reverse hs hdisj_qs
    let r := q.reverse.append s
    have hr_len : r.length = q.length + 1 + (p'.length - k) := by
      simp only [r, s, Walk.length_append, Walk.length_reverse, Walk.length_cons, hp₂_len]
      omega
    have hle := hmax v b' r hr
    omega
  refine ⟨hleft hp hlen hq_disj hi hui, ?_⟩
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hdisj_rev : ∀ z ∈ q.support, z ∉ p.reverse.support := fun z hz hzp =>
    hq_disj z hz (by simpa using hzp)
  have hget : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [Walk.getVert_reverse]
    congr 1; omega
  have hbound := hleft hp_rev hlen_rev hdisj_rev (by simp)
    (hget ▸ hui)
  omega

omit [DecidableEq α] in
/-- Distinct vertices `u ≠ v` of a connected component `H = complComp G p w₀` cannot have
neighbors along `p` at distance `1` or `2`. -/
theorem not_adj_stride_one_or_two_of_ne_in_complComp {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w₀ u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∈ complComp G p w₀) (hv : v ∈ complComp G p w₀) (hne : u ≠ v)
    {i : ℕ} (hi : i ≤ p.length) (hui : G.Adj u (p.getVert i)) :
    (i + 1 ≤ p.length → ¬ G.Adj v (p.getVert (i + 1))) ∧
      (i + 2 ≤ p.length → ¬ G.Adj v (p.getVert (i + 2))) ∧
      (1 ≤ i → ¬ G.Adj v (p.getVert (i - 1))) ∧
      (2 ≤ i → ¬ G.Adj v (p.getVert (i - 2))) := by
  obtain ⟨q, hq, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
  have hq_pos : 1 ≤ q.length := by
    cases q with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hi1 hv1
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq hq_disj
      (by omega : i < i + 1) hi1 hui hv1
    omega
  · intro hi2 hv2
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq hq_disj
      (by omega : i < i + 2) hi2 hui hv2
    omega
  · intro hi1 hv1
    have hq_rev_disj : ∀ z ∈ q.reverse.support, z ∉ p.support := fun z hz =>
      hq_disj z (by simpa using hz)
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq.reverse hq_rev_disj
      (by omega : i - 1 < i) hi hv1 hui
    rw [Walk.length_reverse] at h
    omega
  · intro hi2 hv2
    have hq_rev_disj : ∀ z ∈ q.reverse.support, z ∉ p.support := fun z hz =>
      hq_disj z (by simpa using hz)
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq.reverse hq_rev_disj
      (by omega : i - 2 < i) hi hv2 hui
    rw [Walk.length_reverse] at h
    omega

omit [DecidableEq α] in
/-- Non-adjacent vertices `u, v` of a connected component `H = complComp G p w₀` cannot have
neighbors along `p` at distance `3`. -/
theorem not_adj_stride_three_of_not_adj_in_complComp {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w₀ u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∈ complComp G p w₀) (hv : v ∈ complComp G p w₀) (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    {i : ℕ} (hi : i ≤ p.length) (hui : G.Adj u (p.getVert i)) :
    (i + 3 ≤ p.length → ¬ G.Adj v (p.getVert (i + 3))) ∧
      (3 ≤ i → ¬ G.Adj v (p.getVert (i - 3))) := by
  obtain ⟨q, hq, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
  have hq_ge2 : 2 ≤ q.length := by
    cases q with
    | nil => exact absurd rfl hne
    | cons hadj q' =>
        cases q' with
        | nil => exact absurd hadj hnadj
        | cons _ _ => simp
  refine ⟨?_, ?_⟩
  · intro hi3 hv3
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq hq_disj
      (by omega : i < i + 3) hi3 hui hv3
    omega
  · intro hi3 hv3
    have hq_rev_disj : ∀ z ∈ q.reverse.support, z ∉ p.support := fun z hz =>
      hq_disj z (by simpa using hz)
    have h := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq.reverse hq_rev_disj
      (by omega : i - 3 < i) hi hv3 hui
    rw [Walk.length_reverse] at h
    omega

/-- If both `p_i` and `p_{i+2}` lie in `attachSet G p (complComp G p w₀)`, then there is a
unique `u ∈ complComp G p w₀` adjacent to both, and no other vertex of `H` is adjacent to
either `p_i` or `p_{i+2}`. -/
theorem attach_stride_two_unique_neighbor {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {i : ℕ} (hi2 : i + 2 ≤ p.length)
    (hiA : p.getVert i ∈ attachSet G p (complComp G p w₀))
    (hi2A : p.getVert (i + 2) ∈ attachSet G p (complComp G p w₀)) :
    ∃ u ∈ complComp G p w₀, G.Adj u (p.getVert i) ∧ G.Adj u (p.getVert (i + 2)) ∧
      ∀ v ∈ complComp G p w₀, (G.Adj v (p.getVert i) ∨ G.Adj v (p.getVert (i + 2))) → v = u := by
  obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp hiA
  obtain ⟨_, u', hu'H, hu'i2⟩ := mem_attachSet.mp hi2A
  have hu'_eq : u' = u := by
    by_contra hne
    have h := (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen huH hu'H (Ne.symm hne)
      (by omega : i ≤ p.length) hui).2.1 hi2
    exact h hu'i2
  subst u'
  refine ⟨u, huH, hui, hu'i2, fun v hvH hv_or => ?_⟩
  by_contra hne
  rcases hv_or with hvi | hvi2
  · have h := (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen hvH huH hne
      (by omega : i ≤ p.length) hvi).2.1 hi2
    exact h hu'i2
  · have h := (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen huH hvH (Ne.symm hne)
      (by omega : i ≤ p.length) hui).2.1 hi2
    exact h hvi2

/-- If `p_i ∈ attachSet G p (complComp G p w₀)`, then neither `p_{i+1}` (when `i + 1 ≤ p.length`)
nor `p_{i-1}` (when `1 ≤ i`) can have any neighbor in `complComp G p w₀`. -/
theorem not_adj_complComp_of_pred_or_succ_attach {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {i : ℕ} (hi : i ≤ p.length)
    (hiA : p.getVert i ∈ attachSet G p (complComp G p w₀)) :
    (i + 1 ≤ p.length → ∀ v ∈ complComp G p w₀, ¬ G.Adj v (p.getVert (i + 1))) ∧
      (1 ≤ i → ∀ v ∈ complComp G p w₀, ¬ G.Adj v (p.getVert (i - 1))) := by
  obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp hiA
  have hu_supp : u ∉ p.support := complComp_disjoint_support huH
  refine ⟨fun hi1 v hvH hvi1 => ?_, fun hi1 v hvH hvi1 => ?_⟩
  · by_cases hvu : v = u
    · subst hvu
      exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_supp (by omega : i < p.length)
        hui hvi1
    · exact (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen huH hvH (Ne.symm hvu)
        hi hui).1 hi1 hvi1
  · by_cases hvu : v = u
    · subst hvu
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_supp
        (by omega : i - 1 < p.length) hvi1
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hui
    · exact (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen huH hvH (Ne.symm hvu)
        hi hui).2.2.1 hi1 hvi1

/-! ## Section 2: Sharpened Closed-Neighborhood-Plus-AllShared-Plus-Private Bound -/

/-- Neighbors of `u` along `p` that are also adjacent to at least one other vertex `v ≠ u` of `H`. -/
noncomputable def allSharedAttach (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (H : Finset α) (u : α) : Finset α :=
  open scoped Classical in
  (pathNbrs G p u).filter fun x => ∃ v ∈ H, v ≠ u ∧ G.Adj v x

/-- Neighbors of `u` along `p` adjacent to NO other vertex `v ≠ u` of `H`. -/
noncomputable def privateAttach (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (H : Finset α) (u : α) : Finset α :=
  open scoped Classical in
  pathNbrs G p u \ allSharedAttach G p H u

/-- **Sharpened Closed-Neighborhood-Plus-AllShared-Plus-Private Bound**:
For any `u ∈ complComp G p w₀` on a longest path `p`,
`|closedNbhdAttach G p H u| + |allSharedAttach G p H u| + |compN2 G H u| + [privateAttach ≠ ∅] ≤ σ(G)`. -/
theorem card_closedNbhdAttach_add_allShared_add_compN2_add_private_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∈ complComp G p w₀) :
    (closedNbhdAttach G p (complComp G p w₀) u).card +
      (allSharedAttach G p (complComp G p w₀) u).card +
      (compN2 G (complComp G p w₀) u).card +
      (if (privateAttach G p (complComp G p w₀) u).Nonempty then 1 else 0) ≤
        secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let shared := allSharedAttach G p H u
  let priv := privateAttach G p H u
  have hu_nmem : u ∉ p.support := complComp_disjoint_support hu
  by_cases hne : (pathNbrs G p u).Nonempty
  · let I := (Finset.range (p.length + 1)).filter fun i => G.Adj u (p.getVert i)
    let I_sh := I.filter fun i => ∃ v ∈ H, v ≠ u ∧ G.Adj v (p.getVert i)
    let I_pr := I \ I_sh
    have hI_card : I.card = (pathNbrs G p u).card := card_pathNbrs_eq_filter_index hp u
    have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
      intro i hi
      have hm := Finset.mem_filter.mp hi
      have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
      have h0 : i ≠ 0 := fun h0 =>
        longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
      have hL : i ≠ p.length := fun hL =>
        longestPath_not_adj_end_of_not_mem hmax hp hlen hu_nmem ((hL ▸ Walk.getVert_length p) ▸ hm.2)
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
        obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hxm.1
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hux⟩,
           hi_eq ▸ hxm.2⟩, hi_eq⟩
    have hIpr_eq_priv : I_pr.Nonempty ↔ priv.Nonempty := by
      have hsub_sh : I_sh ⊆ I := Finset.filter_subset _ _
      have hsub_pr : shared ⊆ pathNbrs G p u := Finset.filter_subset _ _
      have h1 : I_pr.card + I_sh.card = I.card := Finset.card_sdiff_add_card_eq_card hsub_sh
      have h2 : priv.card + shared.card = (pathNbrs G p u).card :=
        Finset.card_sdiff_add_card_eq_card hsub_pr
      rw [← Finset.card_pos, ← Finset.card_pos]
      omega
    let S₁ := I.image fun i => p.getVert (i + 1)
    let S₂ := I_sh.image fun i => p.getVert (i - 1)
    let S₃ := closedNbhdAttach G p H u \ pathNbrs G p u
    let S₄ := compN2 G H u
    have hS₁_card : S₁.card = I.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i hi
      have hj_b := hI_bounds j hj
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hS₂_card : S₂.card = I_sh.card := by
      refine Finset.card_image_of_injOn ?_
      intro i hi j hj heq
      have hi_b := hI_bounds i (Finset.mem_filter.mp hi).1
      have hj_b := hI_bounds j (Finset.mem_filter.mp hj).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    have hsucc_mem_N2_nonAtt : ∀ i ∈ I, p.getVert (i + 1) ∈
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro i hiI
      have hi_b := hI_bounds i hiI
      have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hiI).2
      have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hxu : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem hi_b.2 hui
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi_b.2
      have hnatt : p.getVert (i + 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, v, hvH, hv_adj⟩ := mem_attachSet.mp hatt
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, u, hu, hui⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega : i ≤ p.length) hiA).1
          (by omega) v hvH hv_adj
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpath_edge⟩, hx_supp, hnatt⟩
    have hpred_mem_N2_nonAtt : ∀ i ∈ I, p.getVert (i - 1) ∈
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro i hiI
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
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        exact h1.symm
      have hnatt : p.getVert (i - 1) ∉ attachSet G p H := by
        intro hatt
        obtain ⟨_, v, hvH, hv_adj⟩ := mem_attachSet.mp hatt
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, u, hu, hui⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega : i ≤ p.length) hiA).2
          hi_b.1 v hvH hv_adj
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hpath_edge⟩, hx_supp, hnatt⟩
    have hS₁_sub : S₁ ⊆
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      exact hsucc_mem_N2_nonAtt i hiI
    have hS₂_sub : S₂ ⊆
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiIsh, rfl⟩ := Finset.mem_image.mp hx
      exact hpred_mem_N2_nonAtt i (Finset.mem_filter.mp hiIsh).1
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hx1
      obtain ⟨i, hiIsh, hi_eq⟩ := Finset.mem_image.mp hx2
      have hiI := (Finset.mem_filter.mp hiIsh).1
      have hj_b := hI_bounds j hjI
      have hi_b := hI_bounds i hiI
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
      have hi_eq_j2 : i = j + 2 := by omega
      obtain ⟨v, hvH, hvu, hvi⟩ := (Finset.mem_filter.mp hiIsh).2
      have huj : G.Adj u (p.getVert j) := (Finset.mem_filter.mp hjI).2
      have hbad := (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen hu hvH hvu.symm
        (by omega : j ≤ p.length) huj).2.1 (by omega : j + 2 ≤ p.length)
      exact hbad (hi_eq_j2 ▸ hvi)
    have hS₃_sub : S₃ ⊆ secondNeighbors G u := by
      intro x hx
      have hx_cl := (Finset.mem_sdiff.mp hx).1
      have hx_nP := (Finset.mem_sdiff.mp hx).2
      obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx_cl
      have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u x := fun hadj => hx_nP (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
      rcases hdisj with hadj | ⟨v, _, huv, hvx⟩
      · exact absurd hadj hnadj
      · exact mem_secondNeighbors.mpr ⟨hxu, hnadj, v, huv, hvx⟩
    have hS₄_sub : S₄ ⊆ secondNeighbors G u := Finset.filter_subset _ _
    have hS₁₃_disj : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      exact (Finset.mem_filter.mp (hS₁_sub hx1)).2.2
        (closedNbhdAttach_subset_attachSet hu (Finset.mem_sdiff.mp hx3).1)
    have hS₂₃_disj : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      exact (Finset.mem_filter.mp (hS₂_sub hx2)).2.2
        (closedNbhdAttach_subset_attachSet hu (Finset.mem_sdiff.mp hx3).1)
    have hS₁₄_disj : Disjoint S₁ S₄ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx4
      exact complComp_disjoint_support (mem_compN2.mp hx4).2 (Finset.mem_filter.mp (hS₁_sub hx1)).2.1
    have hS₂₄_disj : Disjoint S₂ S₄ := by
      rw [Finset.disjoint_left]
      intro x hx2 hx4
      exact complComp_disjoint_support (mem_compN2.mp hx4).2 (Finset.mem_filter.mp (hS₂_sub hx2)).2.1
    have hS₃₄_disj : Disjoint S₃ S₄ := by
      rw [Finset.disjoint_left]
      intro x hx3 hx4
      have hx_supp := (mem_closedNbhdAttach.mp (Finset.mem_sdiff.mp hx3).1).1
      exact complComp_disjoint_support (mem_compN2.mp hx4).2 hx_supp
    have hP_sub_cl : pathNbrs G p u ⊆ closedNbhdAttach G p H u := fun x hx => by
      obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hx
      exact mem_closedNbhdAttach.mpr ⟨hx_supp, Or.inl hux⟩
    have hcl_split : (pathNbrs G p u).card + S₃.card = (closedNbhdAttach G p H u).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hP_sub_cl
    have hsub_tot : S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)) ⊆ secondNeighbors G u :=
      Finset.union_subset (hS₁_sub.trans (Finset.filter_subset _ _))
        (Finset.union_subset (hS₂_sub.trans (Finset.filter_subset _ _))
          (Finset.union_subset hS₃_sub hS₄_sub))
    have hU_card : (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄))).card = S₁.card + S₂.card + S₃.card + S₄.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
            ⟨hS₁₂_disj, Finset.disjoint_union_right.mpr ⟨hS₁₃_disj, hS₁₄_disj⟩⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS₂₃_disj, hS₂₄_disj⟩),
          Finset.card_union_of_disjoint hS₃₄_disj]
      omega
    by_cases hpr : priv.Nonempty
    · have hIpr_ne : I_pr.Nonempty := hIpr_eq_priv.mpr hpr
      let i₀ := I_pr.min' hIpr_ne
      have hi₀_pr : i₀ ∈ I_pr := Finset.min'_mem I_pr hIpr_ne
      have hi₀_I : i₀ ∈ I := (Finset.mem_sdiff.mp hi₀_pr).1
      have hi₀_nsh : i₀ ∉ I_sh := (Finset.mem_sdiff.mp hi₀_pr).2
      have hi₀_b := hI_bounds i₀ hi₀_I
      let z₀ := p.getVert (i₀ - 1)
      have hz₀_info := hpred_mem_N2_nonAtt i₀ hi₀_I
      have hz₀_N2 : z₀ ∈ secondNeighbors G u := (Finset.mem_filter.mp hz₀_info).1
      have hz₀_supp : z₀ ∈ p.support := (Finset.mem_filter.mp hz₀_info).2.1
      have hz₀_natt : z₀ ∉ attachSet G p H := (Finset.mem_filter.mp hz₀_info).2.2
      have hz₀_nS₁ : z₀ ∉ S₁ := by
        intro hm
        obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hm
        have hj_b := hI_bounds j hjI
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans rfl)
        have hi₀_eq : i₀ = j + 2 := by omega
        by_cases hj_sh : j ∈ I_sh
        · obtain ⟨v, hvH, hvu, hvj⟩ := (Finset.mem_filter.mp hj_sh).2
          have hui₀ : G.Adj u (p.getVert (j + 2)) :=
            hi₀_eq ▸ (Finset.mem_filter.mp hi₀_I).2
          have hbad := (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen hvH hu hvu
            (by omega : j ≤ p.length) hvj).2.1 (by omega : j + 2 ≤ p.length)
          exact hbad hui₀
        · have hj_pr : j ∈ I_pr := Finset.mem_sdiff.mpr ⟨hjI, hj_sh⟩
          have hmin := Finset.min'_le I_pr j hj_pr
          change i₀ ≤ j at hmin
          omega
      have hz₀_nS₂ : z₀ ∉ S₂ := by
        intro hm
        obtain ⟨j, hjIsh, hj_eq⟩ := Finset.mem_image.mp hm
        have hj_b := hI_bounds j (Finset.mem_filter.mp hjIsh).1
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans rfl)
        have heq : j = i₀ := by omega
        exact hi₀_nsh (heq ▸ hjIsh)
      have hz₀_nS₃ : z₀ ∉ S₃ := fun hm =>
        hz₀_natt (closedNbhdAttach_subset_attachSet hu (Finset.mem_sdiff.mp hm).1)
      have hz₀_nS₄ : z₀ ∉ S₄ := fun hm =>
        complComp_disjoint_support (mem_compN2.mp hm).2 hz₀_supp
      have hz₀_nU : z₀ ∉ S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)) := by
        simp only [Finset.mem_union]
        tauto
      have hsub_ins : insert z₀ (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄))) ⊆ secondNeighbors G u :=
        Finset.insert_subset_iff.mpr ⟨hz₀_N2, hsub_tot⟩
      have hc := (Finset.card_le_card hsub_ins).trans (card_secondNeighbors_le_sigma G h hσ u)
      rw [Finset.card_insert_of_notMem hz₀_nU, hU_card] at hc
      dsimp only [H, S₄, shared, priv] at hc hcl_split hIsh_card hpr ⊢
      simp only [hpr, ↓reduceIte]
      omega
    · have hc := (Finset.card_le_card hsub_tot).trans (card_secondNeighbors_le_sigma G h hσ u)
      rw [hU_card] at hc
      dsimp only [H, S₄, shared, priv] at hc hcl_split hIsh_card hpr ⊢
      simp only [hpr, ↓reduceIte]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP0 : (pathNbrs G p u).card = 0 := by simp [hne]
    have hsh0 : shared.card = 0 := by
      have hc : shared.card ≤ (pathNbrs G p u).card :=
        Finset.card_le_card (Finset.filter_subset _ (pathNbrs G p u))
      dsimp only [shared] at hc ⊢
      omega
    have hpr_empty : ¬ priv.Nonempty := by
      intro hpr
      obtain ⟨x, hx⟩ := hpr
      have hm := (Finset.mem_sdiff.mp hx).1
      rw [hne] at hm
      simp at hm
    have hA_sub : closedNbhdAttach G p H u ⊆ secondNeighbors G u := by
      intro x hx
      obtain ⟨hx_supp, hdisj⟩ := mem_closedNbhdAttach.mp hx
      have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u x := fun hadj => by
        have hm : x ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨hadj, hx_supp⟩
        rw [hne] at hm; simp at hm
      rcases hdisj with hadj | ⟨v, _, huv, hvx⟩
      · exact absurd hadj hnadj
      · exact mem_secondNeighbors.mpr ⟨hxu, hnadj, v, huv, hvx⟩
    have hC_sub : compN2 G H u ⊆ secondNeighbors G u := Finset.filter_subset _ _
    have hdisj : Disjoint (closedNbhdAttach G p H u) (compN2 G H u) := by
      rw [Finset.disjoint_left]
      intro x hxCl hxC
      exact complComp_disjoint_support (mem_compN2.mp hxC).2 (mem_closedNbhdAttach.mp hxCl).1
    have hsub := Finset.union_subset hA_sub hC_sub
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ u)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    dsimp only [H, shared, priv] at hc hsh0 hpr_empty ⊢
    simp only [hpr_empty, ↓reduceIte]
    omega

/-! ## Section 3: Attachment Second-Neighborhood Bottleneck Bound -/

private lemma card_compN2_le_nonComp_deg_of_nonComp_nbr [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (H : Finset α) {x y y' : α}
    (hxy : G.Adj x y) (hxy' : G.Adj x y') (hyy' : y ≠ y')
    (hyH : y ∉ H) (hy'H : y' ∉ H)
    (hy_nH : ∀ v ∈ H, ¬ G.Adj v y)
    (hy_deg : secondSmallestDegree G ≤ G.degree y) :
    (secondNeighbors G x ∩ H).card ≤ (G.neighborFinset x \ H).card ∧
      (¬ G.Adj y y' → (secondNeighbors G x ∩ H).card + 1 ≤ (G.neighborFinset x \ H).card) := by
  classical
  let σ := secondSmallestDegree G
  have hcov : G.neighborFinset y ⊆
      insert x ((G.neighborFinset x \ H).erase y ∪ (secondNeighbors G x \ H)) := by
    intro z hz
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hzH : z ∉ H := fun hzH => hy_nH z hzH hyz.symm
    by_cases hzx : z = x
    · subst hzx; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      by_cases hxz : G.Adj x z
      · exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hyz.ne.symm,
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzH⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨mem_secondNeighbors.mpr ⟨hzx, hxz, y, hxy, hyz⟩, hzH⟩)
  have hy_mem : y ∈ G.neighborFinset x \ H :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyH⟩
  have hdisj_N2 : Disjoint (secondNeighbors G x \ H) (secondNeighbors G x ∩ H) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
  have hun_N2 : (secondNeighbors G x \ H) ∪ (secondNeighbors G x ∩ H) = secondNeighbors G x := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hN2_split : (secondNeighbors G x \ H).card + (secondNeighbors G x ∩ H).card ≤ σ := by
    rw [← Finset.card_union_of_disjoint hdisj_N2, hun_N2]
    exact card_secondNeighbors_le_sigma G h hσ x
  have hbase : (secondNeighbors G x ∩ H).card ≤ (G.neighborFinset x \ H).card := by
    have h1 := Finset.card_le_card hcov
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_insert_le x ((G.neighborFinset x \ H).erase y ∪ (secondNeighbors G x \ H))
    have h3 := Finset.card_union_le ((G.neighborFinset x \ H).erase y) (secondNeighbors G x \ H)
    have he1 := Finset.card_erase_add_one hy_mem
    dsimp only [σ] at hN2_split hy_deg
    omega
  refine ⟨hbase, fun hnyy' => ?_⟩
  have hcov' : G.neighborFinset y ⊆
      insert x (((G.neighborFinset x \ H).erase y).erase y' ∪ (secondNeighbors G x \ H)) := by
    intro z hz
    have hm := hcov hz
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rcases Finset.mem_union.mp hm' with h1 | h2
      · have hzy' : z ≠ y' := fun heq => hnyy' (heq ▸ (G.mem_neighborFinset y z).mp hz)
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzy', h1⟩)
      · exact Finset.mem_union_right _ h2
  have hy'_mem : y' ∈ (G.neighborFinset x \ H).erase y :=
    Finset.mem_erase.mpr ⟨hyy'.symm, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y').mpr hxy', hy'H⟩⟩
  have h1 := Finset.card_le_card hcov'
  rw [G.card_neighborFinset_eq_degree] at h1
  have h2 := Finset.card_insert_le x (((G.neighborFinset x \ H).erase y).erase y' ∪ (secondNeighbors G x \ H))
  have h3 := Finset.card_union_le (((G.neighborFinset x \ H).erase y).erase y') (secondNeighbors G x \ H)
  have he1 := Finset.card_erase_add_one hy_mem
  have he2 := Finset.card_erase_add_one hy'_mem
  dsimp only [σ] at hN2_split hy_deg
  omega

/-- **Attachment Second-Neighborhood Bottleneck Bound**:
At any internal attachment vertex `x = p_i ∈ attachSet G p (complComp G p w₀)` (`1 ≤ i < p.length`),
if either neighbor `p_{i+1}` or `p_{i-1}` along `p` has degree `≥ σ(G)`, then
`|N_2(x) ∩ H| ≤ |N(x) \ H|`, and if `¬ G.Adj p_{i-1} p_{i+1}` then
`|N_2(x) ∩ H| + 1 ≤ |N(x) \ H|`. -/
theorem card_attach_compN2_le_nonComp_deg [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < p.length)
    (hiA : p.getVert i ∈ attachSet G p (complComp G p w₀))
    (hdeg : secondSmallestDegree G ≤ G.degree (p.getVert (i + 1)) ∨
      secondSmallestDegree G ≤ G.degree (p.getVert (i - 1))) :
    (secondNeighbors G (p.getVert i) ∩ complComp G p w₀).card ≤
        (G.neighborFinset (p.getVert i) \ complComp G p w₀).card ∧
      (¬ G.Adj (p.getVert (i - 1)) (p.getVert (i + 1)) →
        (secondNeighbors G (p.getVert i) ∩ complComp G p w₀).card + 1 ≤
          (G.neighborFinset (p.getVert i) \ complComp G p w₀).card) := by
  let H := complComp G p w₀
  let x := p.getVert i
  let x_prev := p.getVert (i - 1)
  let x_next := p.getVert (i + 1)
  have hx_next : G.Adj x x_next := p.adj_getVert_succ hiL
  have hx_prev : G.Adj x x_prev := by
    have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h1
    exact h1.symm
  have hne : x_next ≠ x_prev := by
    intro heq
    have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (by omega : i - 1 ≤ p.length) heq
    omega
  have hprev_nH : x_prev ∉ H := fun hm =>
    complComp_disjoint_support hm (Walk.getVert_mem_support p _)
  have hnext_nH : x_next ∉ H := fun hm =>
    complComp_disjoint_support hm (Walk.getVert_mem_support p _)
  have hno := not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega : i ≤ p.length) hiA
  rcases hdeg with hnext_deg | hprev_deg
  · obtain ⟨h1, h2⟩ := card_compN2_le_nonComp_deg_of_nonComp_nbr G h hσ H hx_next hx_prev hne
      hnext_nH hprev_nH (hno.1 (by omega)) hnext_deg
    exact ⟨h1, fun hn => h2 (fun ha => hn ha.symm)⟩
  · exact card_compN2_le_nonComp_deg_of_nonComp_nbr G h hσ H hx_prev hx_next hne.symm
      hprev_nH hnext_nH (hno.2 hi1) hprev_deg

/-- **Unconditional Attachment Second-Neighborhood Bottleneck Bound**:
Since `p_{i-1} ≠ p_{i+1}` and at most one vertex in `G` has degree `< σ(G)`, the bottleneck
bound of `card_attach_compN2_le_nonComp_deg` holds unconditionally at every internal attachment
vertex `p_i ∈ attachSet G p (complComp G p w₀)`. -/
theorem card_attach_compN2_le_nonComp_deg_uncond [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < p.length)
    (hiA : p.getVert i ∈ attachSet G p (complComp G p w₀)) :
    (secondNeighbors G (p.getVert i) ∩ complComp G p w₀).card ≤
        (G.neighborFinset (p.getVert i) \ complComp G p w₀).card ∧
      (¬ G.Adj (p.getVert (i - 1)) (p.getVert (i + 1)) →
        (secondNeighbors G (p.getVert i) ∩ complComp G p w₀).card + 1 ≤
          (G.neighborFinset (p.getVert i) \ complComp G p w₀).card) := by
  classical
  have hne : p.getVert (i + 1) ≠ p.getVert (i - 1) := by
    intro heq
    have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (by omega : i - 1 ≤ p.length) heq
    omega
  have hdeg : secondSmallestDegree G ≤ G.degree (p.getVert (i + 1)) ∨
      secondSmallestDegree G ≤ G.degree (p.getVert (i - 1)) := by
    by_contra hboth
    push Not at hboth
    have hsub : ({p.getVert (i + 1), p.getVert (i - 1)} : Finset α) ⊆
        Finset.univ.filter fun z => G.degree z < secondSmallestDegree G := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hne] at hc
    omega
  exact card_attach_compN2_le_nonComp_deg G h hσ hmax hp hlen hi1 hiL hiA hdeg

end Branch1Gaps

end Wowii189
