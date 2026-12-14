module

public import Wowii189.SecondNeighborhood

/-!
# Unique-Missed-Vertex Invariance and Singleton-Swap Exclusions

Proves the all-$\sigma$ structural theorems when a longest path $P$ in a connected
WOWII 189 graph misses only a single vertex $w \notin V(P)$ and every vertex on $P$ has
degree at least $\sigma(G)$:

1. `unique_missed_vertex_of_singleton_compl`: every longest path $Q$ of the same length $L$
   also misses $w$.
2. `not_adj_one_of_singleton_compl`, `not_adj_pred_length_of_singleton_compl`, and
   `not_adj_stride_two_of_singleton_compl`: $w$ cannot be adjacent to $p_1$, $p_{L-1}$,
   or two vertices at distance $2$ along $P$.
3. `two_mul_deg_le_sigma_of_singleton_compl`: unconditionally $2 \deg(w) \le \sigma(G)$.
4. `not_tight_outside_all`: eliminates $\deg(w) = \sigma(G) - 1$ for all $\sigma(G) \ge 3$
   (extending `TightOutside.not_tight_outside_of_sigma_le_five` to arbitrary $\sigma$).
5. `not_adj_start_add_two_of_singleton_compl`, `not_adj_end_sub_two_of_singleton_compl`,
   `not_cycle_cross_stride_two_of_singleton_compl`, and
   `not_adj_succ_add_two_of_singleton_compl`: stride-2 swap exclusions for $2 \le \deg(w) \le \sigma(G)/2$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SingletonSwap

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Subpath Extraction and Disjoint Walk Append Helpers -/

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
private lemma walk_subpath {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = j - i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = x) := by
  by_cases hjL : j = p.length
  · subst hjL
    rw [Walk.getVert_length]
    exact walk_suffix_from hp hij
  · have hj_lt : j < p.length := by omega
    obtain ⟨p_left, _, _, hpL_len, _, hsupp_p, hgetL, _⟩ := walk_split_at_path p j hj_lt
    have hpL_nodup : p_left.support.Nodup := by
      have hp_nodup : (p_left.support ++ _).Nodup := hsupp_p ▸ hp.support_nodup
      exact hp_nodup.of_append_left
    have hpL_path : p_left.IsPath := Walk.IsPath.mk' hpL_nodup
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ := walk_suffix_from hpL_path (by omega : i ≤ p_left.length)
    have hget_i : p_left.getVert i = p.getVert i := hgetL i hij
    rw [← hget_i]
    refine ⟨q, hq_path, by omega, fun x => ?_⟩
    rw [hq_supp x]
    constructor
    · rintro ⟨t, hti, htp, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [← hgetL t (by omega), ht_eq]
    · rintro ⟨t, hti, htj, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [hgetL t htj, ht_eq]

/-! ## Section 2: Unique Missed Vertex Invariance -/

/-- If a longest path `P` of length `L` misses only a single vertex `w` and all vertices on `P`
have degree at least `σ(G)`, then **every** path `Q` of length `L` also misses `w`. -/
theorem unique_missed_vertex_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {a' b' : α} {q : G.Walk a' b'} (hq : q.IsPath) (hqlen : q.length = L) :
    w ∉ q.support := by
  classical
  have hp_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have huniv_eq : insert w p.support.toFinset = Finset.univ := by
    ext z
    simp only [Finset.mem_insert, List.mem_toFinset, Finset.mem_univ, iff_true]
    by_cases hz : z ∈ p.support
    · exact Or.inr hz
    · exact Or.inl (hW_eq z hz)
  have hcard_α : Fintype.card α = L + 2 := by
    have h1 := congrArg Finset.card huniv_eq
    rw [Finset.card_insert_of_notMem (by simpa using hw), hp_card, Finset.card_univ] at h1
    omega
  have hq_card : q.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hqlen]
  have hsdiff_card : (Finset.univ \ q.support.toFinset).card = 1 := by
    rw [Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_univ, hcard_α, hq_card]
    omega
  obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw'_nmem : w' ∉ q.support := by
    have hm : w' ∈ Finset.univ \ q.support.toFinset := by rw [hw'_eq]; exact Finset.mem_singleton_self w'
    simpa using (Finset.mem_sdiff.mp hm).2
  have hQ_eq : ∀ z : α, z ∉ q.support → z = w' := by
    intro z hz
    have hm : z ∈ Finset.univ \ q.support.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa using hz⟩
    rw [hw'_eq] at hm
    exact Finset.mem_singleton.mp hm
  have hN_w' : ∀ v : α, G.Adj w' v → v ∈ q.support := by
    intro v hv
    by_contra hnv
    exact hv.ne (hQ_eq v hnv).symm
  have hdeg_w' := degree_lt_sigma_of_neighbors_on_path G h hσ hmax hq hqlen hw'_nmem hN_w'
  have hw'_np : w' ∉ p.support := fun hm => by
    have := hdeg_P w' hm
    omega
  have hw'_w : w' = w := hW_eq w' hw'_np
  exact hw'_w ▸ hw'_nmem

/-! ## Section 3: Boundary & Stride-2 Exclusions and `2 * deg(w) ≤ σ(G)` -/

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_bounds {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support := by
  exact Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

theorem not_adj_one_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    (hL1 : 1 ≤ L) : ¬ G.Adj w (p.getVert 1) := by
  intro hadj
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show 1 ≤ p.length by omega) le_rfl
  have hw_p₂ : w ∉ p₂.support := by
    intro hm
    obtain ⟨t, _, htL, hteq⟩ := (hp₂_supp w).mp hm
    exact hw (hteq ▸ getVert_mem_supp_of_bounds htL)
  let q : G.Walk w (p.getVert p.length) := Walk.cons hadj p₂
  have hq : q.IsPath := Walk.IsPath.cons hp₂ hw_p₂
  have hq_len : q.length = L := by
    simp only [q, Walk.length_cons, hp₂_len, hlen]
    omega
  exact unique_missed_vertex_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hq hq_len
    (Walk.start_mem_support q)

theorem not_adj_pred_length_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    (hL1 : 1 ≤ L) : ¬ G.Adj w (p.getVert (L - 1)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  have hdeg_rev : ∀ v ∈ p.reverse.support, secondSmallestDegree G ≤ G.degree v := by
    intro v hv
    exact hdeg_P v (by simpa using hv)
  have hW_rev : ∀ z : α, z ∉ p.reverse.support → z = w := by
    intro z hz
    exact hW_eq z (by simpa using hz)
  have hget : p.reverse.getVert 1 = p.getVert (L - 1) := by
    rw [Walk.getVert_reverse, hlen]
  rw [← hget]
  exact not_adj_one_of_singleton_compl G h hσ hmax hp_rev hlen_rev hw_rev hdeg_rev hW_rev hL1

theorem not_adj_stride_two_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {i : ℕ} (hi : i + 2 ≤ L) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj w (p.getVert (i + 2)) := by
  intro hwi2
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 2 ≤ p.length by omega) le_rfl
  have hw_p₂ : w ∉ p₂.support := by
    intro hm
    obtain ⟨t, _, htL, hteq⟩ := (hp₂_supp w).mp hm
    exact hw (hteq ▸ getVert_mem_supp_of_bounds htL)
  let r : G.Walk w (p.getVert p.length) := Walk.cons hwi2 p₂
  have hr : r.IsPath := Walk.IsPath.cons hp₂ hw_p₂
  have hpi_nmem_r : p.getVert i ∉ r.support := by
    intro hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with heq | hm₂
    · exact hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i ≤ p.length))
    · obtain ⟨t, ht1, ht2, hteq⟩ := (hp₂_supp (p.getVert i)).mp hm₂
      have hinj := getVert_inj_of_isPath hp ht2 (by omega : i ≤ p.length) hteq
      omega
  let s : G.Walk (p.getVert i) (p.getVert p.length) := Walk.cons hwi.symm r
  have hs : s.IsPath := Walk.IsPath.cons hr hpi_nmem_r
  have hdisj : ∀ x ∈ p₁.support, x ∈ s.support → x = p.getVert i := by
    intro x hx₁ hxs
    obtain ⟨t₁, _, ht₁_i, ht₁_eq⟩ := (hp₁_supp x).mp hx₁
    rw [Walk.support_cons, List.mem_cons] at hxs
    rcases hxs with heq | hxr
    · exact heq
    · rw [Walk.support_cons, List.mem_cons] at hxr
      rcases hxr with heqw | hx₂
      · exact absurd (heqw ▸ ht₁_eq ▸ getVert_mem_supp_of_bounds (by omega : t₁ ≤ p.length)) hw
      · obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂
        have hinj := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₂_high (ht₁_eq.trans ht₂_eq.symm)
        omega
  obtain ⟨hq, hq_supp⟩ := append_isPath_of_disjoint hp₁ hs hdisj
  let q := p₁.append s
  have hq_len : q.length = L := by
    simp only [q, Walk.length_append, s, r, Walk.length_cons, hp₁_len, hp₂_len, hlen]
    omega
  have hw_q : w ∈ q.support := by
    rw [hq_supp]
    exact Or.inr (by simp [s, r])
  exact unique_missed_vertex_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hq hq_len hw_q

/-- **All-`σ` Singleton Degree Bound**: If a longest path `P` misses only a single vertex `w`
and all vertices on `P` have degree at least `σ(G)`, then `2 * G.degree w ≤ σ(G)`. -/
theorem two_mul_deg_le_sigma_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w) :
    2 * G.degree w ≤ secondSmallestDegree G := by
  classical
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hv_supp : v ∈ p.support := by
        by_contra hnv
        exact hwv.ne (hW_eq v hnv).symm
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have hI_bounds : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := by
    intro i hi
    have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      rw [Walk.getVert_zero] at hwi
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hwi
    have hi1 : i ≠ 1 := by
      intro h1
      subst h1
      exact not_adj_one_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq (by omega) hwi
    have hiL : i ≠ L := by
      intro hL
      rw [hL, ← hlen, Walk.getVert_length] at hwi
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwi
    have hiL1 : i ≠ L - 1 := by
      intro hL1
      rw [hL1] at hwi
      exact not_adj_pred_length_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq (by omega) hwi
    omega
  let Aminus := I.image fun i => p.getVert (i - 1)
  let Aplus := I.image fun i => p.getVert (i + 1)
  have hAm_card : Aminus.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hAp_card : Aplus.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hAm_sub : Aminus ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i - 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i - 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
      intro hadj
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i - 1 < p.length) hadj
      rw [show i - 1 + 1 = i by omega] at hbad
      exact hbad hwi
    have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    exact mem_secondNeighbors.mpr ⟨hv_ne, hnadj, p.getVert i, hwi, hedge⟩
  have hAp_sub : Aplus ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i + 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
    exact mem_secondNeighbors.mpr
      ⟨hv_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (i := i) (by omega)⟩
  have hdisj : Disjoint Aminus Aplus := by
    rw [Finset.disjoint_left]
    intro v hvm hvp
    obtain ⟨i, hi, heq1⟩ := Finset.mem_image.mp hvm
    obtain ⟨j, hj, heq2⟩ := Finset.mem_image.mp hvp
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega : i - 1 ≤ p.length) (by omega : j + 1 ≤ p.length)
      (heq1.trans heq2.symm)
    have hij : i = j + 2 := by omega
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    rw [hij] at hwi
    exact not_adj_stride_two_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hbj.2 hwj hwi
  have hsub : Aminus ∪ Aplus ⊆ secondNeighbors G w := Finset.union_subset hAm_sub hAp_sub
  have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w)
  rw [Finset.card_union_of_disjoint hdisj, hAm_card, hAp_card, hI_card] at hc
  omega

/-- **Universal `TightOutside` Elimination (All `σ ≥ 3`)**: For every `3 ≤ σ(G)`,
no connected WOWII 189 graph has a longest path `P` missing only a single vertex `w`
of degree `σ(G) - 1`. -/
theorem not_tight_outside_all [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_w : G.degree w = secondSmallestDegree G - 1)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w) : False := by
  have h2 := two_mul_deg_le_sigma_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq
  omega

/-! ## Section 4: Stride-2 Swap Exclusions -/

theorem not_adj_start_add_two_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {i : ℕ} (hi : i + 2 ≤ L) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj a (p.getVert (i + 2)) := by
  intro hadj
  have hadj0 : G.Adj (p.getVert 0) (p.getVert (i + 2)) := by
    rw [Walk.getVert_zero]; exact hadj
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 2 ≤ p.length by omega) le_rfl
  have hp0_nmem_p₂ : p.getVert 0 ∉ p₂.support := by
    intro hm
    obtain ⟨t, ht1, ht2, hteq⟩ := (hp₂_supp (p.getVert 0)).mp hm
    have hinj := getVert_inj_of_isPath hp ht2 (Nat.zero_le _) hteq
    omega
  let r₂ : G.Walk (p.getVert 0) (p.getVert p.length) := Walk.cons hadj0 p₂
  have hr₂ : r₂.IsPath := Walk.IsPath.cons hp₂ hp0_nmem_p₂
  let r₁ : G.Walk (p.getVert i) (p.getVert 0) := p₁.reverse
  have hr₁ : r₁.IsPath := hp₁.reverse
  have hdisj : ∀ x ∈ r₁.support, x ∈ r₂.support → x = p.getVert 0 := by
    intro x hx₁ hx₂
    have hxp₁ : x ∈ p₁.support := by simpa [r₁] using hx₁
    obtain ⟨t₁, _, ht₁_i, ht₁_eq⟩ := (hp₁_supp x).mp hxp₁
    rw [Walk.support_cons, List.mem_cons] at hx₂
    rcases hx₂ with heq | hxm₂
    · exact heq
    · obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hxm₂
      have hinj := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₂_high (ht₁_eq.trans ht₂_eq.symm)
      omega
  obtain ⟨hr₃, hr₃_supp⟩ := append_isPath_of_disjoint hr₁ hr₂ hdisj
  let r₃ := r₁.append r₂
  have hw_nmem_r₃ : w ∉ r₃.support := by
    intro hm
    rw [hr₃_supp] at hm
    rcases hm with hxm₁ | hxm₂
    · have hxp₁ : w ∈ p₁.support := by simpa [r₁] using hxm₁
      obtain ⟨t₁, _, ht₁_i, ht₁_eq⟩ := (hp₁_supp w).mp hxp₁
      exact hw (ht₁_eq ▸ getVert_mem_supp_of_bounds (by omega))
    · rw [Walk.support_cons, List.mem_cons] at hxm₂
      rcases hxm₂ with heq0 | hxp₂
      · exact hw (heq0 ▸ getVert_mem_supp_of_bounds (Nat.zero_le _))
      · obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp w).mp hxp₂
        exact hw (ht₂_eq ▸ getVert_mem_supp_of_bounds ht₂_high)
  let q : G.Walk w (p.getVert p.length) := Walk.cons hwi r₃
  have hq : q.IsPath := Walk.IsPath.cons hr₃ hw_nmem_r₃
  have hq_len : q.length = L := by
    simp only [q, Walk.length_cons, r₃, Walk.length_append, r₁, Walk.length_reverse,
      r₂, hp₁_len, hp₂_len, hlen]
    omega
  exact unique_missed_vertex_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hq hq_len
    (Walk.start_mem_support q)

theorem not_adj_end_sub_two_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {i : ℕ} (hi2 : 2 ≤ i) (hiL : i ≤ L) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj b (p.getVert (i - 2)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  have hdeg_rev : ∀ v ∈ p.reverse.support, secondSmallestDegree G ≤ G.degree v := fun v hv =>
    hdeg_P v (by simpa using hv)
  have hW_rev : ∀ z : α, z ∉ p.reverse.support → z = w := fun z hz =>
    hW_eq z (by simpa using hz)
  have hget1 : p.reverse.getVert (L - i) = p.getVert i := by
    rw [Walk.getVert_reverse, hlen]
    congr 1; omega
  have hget2 : p.reverse.getVert ((L - i) + 2) = p.getVert (i - 2) := by
    rw [Walk.getVert_reverse, hlen]
    congr 1; omega
  rw [← hget2]
  exact not_adj_start_add_two_of_singleton_compl G h hσ hmax hp_rev hlen_rev hw_rev hdeg_rev hW_rev
    (by omega : (L - i) + 2 ≤ L) (hget1 ▸ hwi)

private lemma not_cycle_cross_stride_two_of_lt [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {k i : ℕ} (hik : i < k) (hk : k + 2 ≤ L)
    (hwi : G.Adj w (p.getVert i))
    (ha : G.Adj a (p.getVert (k + 2))) (hb : G.Adj b (p.getVert k)) : False := by
  have ha0 : G.Adj (p.getVert 0) (p.getVert (k + 2)) := by rw [Walk.getVert_zero]; exact ha
  have hbL : G.Adj (p.getVert p.length) (p.getVert k) := by rw [Walk.getVert_length]; exact hb
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 1 ≤ k by omega) (by omega : k ≤ p.length)
  obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath hp (show k + 2 ≤ p.length by omega) le_rfl
  let s₂ : G.Walk (p.getVert p.length) (p.getVert (i + 1)) := Walk.cons hbL p₂.reverse
  have hpk_nmem_p₂ : p.getVert p.length ∉ p₂.reverse.support := by
    intro hm
    have hm' : p.getVert p.length ∈ p₂.support := by simpa using hm
    obtain ⟨t, _, ht2, hteq⟩ := (hp₂_supp _).mp hm'
    have hinj := getVert_inj_of_isPath hp le_rfl (by omega : t ≤ p.length) hteq.symm
    omega
  have hs₂ : s₂.IsPath := Walk.IsPath.cons hp₂.reverse hpk_nmem_p₂
  have hdisj₃₂ : ∀ x ∈ p₃.support, x ∈ s₂.support → x = p.getVert p.length := by
    intro x hx₃ hxs₂
    obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
    rw [Walk.support_cons, List.mem_cons] at hxs₂
    rcases hxs₂ with heq | hxm₂
    · exact heq
    · have hxm₂' : x ∈ p₂.support := by simpa using hxm₂
      obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hxm₂'
      have hinj := getVert_inj_of_isPath hp ht₃_high (by omega : t₂ ≤ p.length)
        (ht₃_eq.trans ht₂_eq.symm)
      omega
  obtain ⟨hs₃₂, hs₃₂_supp⟩ := append_isPath_of_disjoint hp₃ hs₂ hdisj₃₂
  let s₃₂ := p₃.append s₂
  have hp0_nmem_s₃₂ : p.getVert 0 ∉ s₃₂.support := by
    intro hm
    rw [hs₃₂_supp] at hm
    rcases hm with hx₃ | hxs₂
    · obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hx₃
      have := getVert_inj_of_isPath hp (Nat.zero_le _) ht₃_high ht₃_eq.symm
      omega
    · rw [Walk.support_cons, List.mem_cons] at hxs₂
      rcases hxs₂ with heq | hxm₂
      · have := getVert_inj_of_isPath hp (Nat.zero_le _) le_rfl heq
        omega
      · have hxm₂' : p.getVert 0 ∈ p₂.support := by simpa using hxm₂
        obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp _).mp hxm₂'
        have := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega : t₂ ≤ p.length) ht₂_eq.symm
        omega
  let s₀ : G.Walk (p.getVert 0) (p.getVert (i + 1)) := Walk.cons ha0 s₃₂
  have hs₀ : s₀.IsPath := Walk.IsPath.cons hs₃₂ hp0_nmem_s₃₂
  have hdisj₁₀ : ∀ x ∈ p₁.reverse.support, x ∈ s₀.support → x = p.getVert 0 := by
    intro x hx₁ hxs₀
    have hx₁' : x ∈ p₁.support := by simpa using hx₁
    obtain ⟨t₁, _, ht₁_high, ht₁_eq⟩ := (hp₁_supp x).mp hx₁'
    rw [Walk.support_cons, List.mem_cons] at hxs₀
    rcases hxs₀ with heq | hxm₃₂
    · exact heq
    · rw [hs₃₂_supp] at hxm₃₂
      rcases hxm₃₂ with hx₃ | hxs₂
      · obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
        have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₃_high (ht₁_eq.trans ht₃_eq.symm)
        omega
      · rw [Walk.support_cons, List.mem_cons] at hxs₂
        rcases hxs₂ with heqL | hxm₂
        · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) le_rfl (ht₁_eq.trans heqL)
          omega
        · have hxm₂' : x ∈ p₂.support := by simpa using hxm₂
          obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hxm₂'
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht₁_eq.trans ht₂_eq.symm)
          omega
  obtain ⟨hr, hr_supp⟩ := append_isPath_of_disjoint hp₁.reverse hs₀ hdisj₁₀
  let r := p₁.reverse.append s₀
  have hw_nmem_r : w ∉ r.support := by
    intro hm
    rw [hr_supp] at hm
    rcases hm with hx₁ | hxs₀
    · have hx₁' : w ∈ p₁.support := by simpa using hx₁
      obtain ⟨t₁, _, ht₁_high, ht₁_eq⟩ := (hp₁_supp w).mp hx₁'
      exact hw (ht₁_eq ▸ getVert_mem_supp_of_bounds (by omega))
    · rw [Walk.support_cons, List.mem_cons] at hxs₀
      rcases hxs₀ with heq0 | hxm₃₂
      · exact hw (heq0 ▸ getVert_mem_supp_of_bounds (Nat.zero_le _))
      · rw [hs₃₂_supp] at hxm₃₂
        rcases hxm₃₂ with hx₃ | hxs₂
        · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp w).mp hx₃
          exact hw (ht₃_eq ▸ getVert_mem_supp_of_bounds ht₃_high)
        · rw [Walk.support_cons, List.mem_cons] at hxs₂
          rcases hxs₂ with heqL | hxm₂
          · exact hw (heqL ▸ getVert_mem_supp_of_bounds le_rfl)
          · have hxm₂' : w ∈ p₂.support := by simpa using hxm₂
            obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp w).mp hxm₂'
            exact hw (ht₂_eq ▸ getVert_mem_supp_of_bounds (by omega))
  let q : G.Walk w (p.getVert (i + 1)) := Walk.cons hwi r
  have hq : q.IsPath := Walk.IsPath.cons hr hw_nmem_r
  have hq_len : q.length = L := by
    simp only [q, Walk.length_cons, r, Walk.length_append, Walk.length_reverse,
      s₀, s₃₂, s₂, hp₁_len, hp₂_len, hp₃_len, hlen]
    omega
  exact unique_missed_vertex_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hq hq_len
    (Walk.start_mem_support q)

theorem not_cycle_cross_stride_two_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    (hdw : 2 ≤ G.degree w) {k : ℕ} (hk : k + 2 ≤ L) :
    ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)) := by
  classical
  rintro ⟨ha, hb⟩
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hv_supp : v ∈ p.support := by
        by_contra hnv
        exact hwv.ne (hW_eq v hnv).symm
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have herase_pos : 0 < (I.erase (k + 1)).card := by
    have := Finset.card_erase_le (s := I) (a := k + 1)
    by_cases hmem : k + 1 ∈ I
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨i, hi_er⟩ := Finset.card_pos.mp herase_pos
  have hi_ne : i ≠ k + 1 := (Finset.mem_erase.mp hi_er).1
  have hi_I : i ∈ I := (Finset.mem_erase.mp hi_er).2
  have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_I).1)
  have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi_I).2
  have hsplit : i < k ∨ i = k ∨ i = k + 2 ∨ k + 2 < i := by omega
  rcases hsplit with hik | rfl | rfl | hki
  · exact not_cycle_cross_stride_two_of_lt G h hσ hmax hp hlen hw hdeg_P hW_eq hik hk hwi ha hb
  · exact not_adj_start_add_two_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hk hwi ha
  · exact not_adj_end_sub_two_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq
      (by omega) hk hwi (by simpa using hb)
  · have hp_rev : p.reverse.IsPath := hp.reverse
    have hlen_rev : p.reverse.length = L := by simp [hlen]
    have hw_rev : w ∉ p.reverse.support := by simpa using hw
    have hdeg_rev : ∀ v ∈ p.reverse.support, secondSmallestDegree G ≤ G.degree v := fun v hv =>
      hdeg_P v (by simpa using hv)
    have hW_rev : ∀ z : α, z ∉ p.reverse.support → z = w := fun z hz =>
      hW_eq z (by simpa using hz)
    let k' := L - (k + 2)
    let i' := L - i
    have hk' : k' + 2 ≤ L := by omega
    have hik' : i' < k' := by omega
    have hget_i' : p.reverse.getVert i' = p.getVert i := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    have hget_k' : p.reverse.getVert k' = p.getVert (k + 2) := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    have hget_k'2 : p.reverse.getVert (k' + 2) = p.getVert k := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    exact not_cycle_cross_stride_two_of_lt G h hσ hmax hp_rev hlen_rev hw_rev hdeg_rev hW_rev
      hik' hk' (hget_i' ▸ hwi) (hget_k'2 ▸ hb) (hget_k' ▸ ha)

theorem not_adj_succ_add_two_of_singleton_compl [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    {i j : ℕ} (hij : i < j) (hj : j + 2 ≤ L)
    (hwi : G.Adj w (p.getVert i)) (hwj : G.Adj w (p.getVert j)) :
    ¬ G.Adj (p.getVert (i + 1)) (p.getVert (j + 2)) := by
  intro hadj
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 1 ≤ j by omega) (by omega : j ≤ p.length)
  obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath hp (show j + 2 ≤ p.length by omega) le_rfl
  have hpi1_nmem_p₃ : p.getVert (i + 1) ∉ p₃.support := by
    intro hm
    obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hm
    have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) ht₃_high ht₃_eq.symm
    omega
  let s₁ : G.Walk (p.getVert (i + 1)) (p.getVert p.length) := Walk.cons hadj p₃
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₃ hpi1_nmem_p₃
  have hdisj₂₁ : ∀ x ∈ p₂.reverse.support, x ∈ s₁.support → x = p.getVert (i + 1) := by
    intro x hx₂ hxs₁
    have hx₂' : x ∈ p₂.support := by simpa using hx₂
    obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
    rw [Walk.support_cons, List.mem_cons] at hxs₁
    rcases hxs₁ with heq | hx₃
    · exact heq
    · obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
      have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) ht₃_high (ht₂_eq.trans ht₃_eq.symm)
      omega
  obtain ⟨hs₂, hs₂_supp⟩ := append_isPath_of_disjoint hp₂.reverse hs₁ hdisj₂₁
  let s₂ := p₂.reverse.append s₁
  have hw_nmem_s₂ : w ∉ s₂.support := by
    intro hm
    rw [hs₂_supp] at hm
    rcases hm with hx₂ | hxs₁
    · have hx₂' : w ∈ p₂.support := by simpa using hx₂
      obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp w).mp hx₂'
      exact hw (ht₂_eq ▸ getVert_mem_supp_of_bounds (by omega))
    · rw [Walk.support_cons, List.mem_cons] at hxs₁
      rcases hxs₁ with heq | hx₃
      · exact hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 1 ≤ p.length))
      · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp w).mp hx₃
        exact hw (ht₃_eq ▸ getVert_mem_supp_of_bounds ht₃_high)
  let s₃ : G.Walk w (p.getVert p.length) := Walk.cons hwj s₂
  have hs₃ : s₃.IsPath := Walk.IsPath.cons hs₂ hw_nmem_s₂
  have hpi_nmem_s₃ : p.getVert i ∉ s₃.support := by
    intro hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with heqw | hm₂
    · exact hw (heqw ▸ getVert_mem_supp_of_bounds (by omega : i ≤ p.length))
    · rw [hs₂_supp] at hm₂
      rcases hm₂ with hx₂ | hxs₁
      · have hx₂' : p.getVert i ∈ p₂.support := by simpa using hx₂
        obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp _).mp hx₂'
        have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) (by omega : i ≤ p.length) ht₂_eq
        omega
      · rw [Walk.support_cons, List.mem_cons] at hxs₁
        rcases hxs₁ with heq1 | hx₃
        · have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (by omega : i ≤ p.length) heq1.symm
          omega
        · obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hx₃
          have := getVert_inj_of_isPath hp ht₃_high (by omega : i ≤ p.length) ht₃_eq
          omega
  let s₄ : G.Walk (p.getVert i) (p.getVert p.length) := Walk.cons hwi.symm s₃
  have hs₄ : s₄.IsPath := Walk.IsPath.cons hs₃ hpi_nmem_s₃
  have hdisj₁₄ : ∀ x ∈ p₁.support, x ∈ s₄.support → x = p.getVert i := by
    intro x hx₁ hxs₄
    obtain ⟨t₁, _, ht₁_high, ht₁_eq⟩ := (hp₁_supp x).mp hx₁
    rw [Walk.support_cons, List.mem_cons] at hxs₄
    rcases hxs₄ with heqi | hxs₃
    · exact heqi
    · rw [Walk.support_cons, List.mem_cons] at hxs₃
      rcases hxs₃ with heqw | hm₂
      · exact absurd (heqw ▸ ht₁_eq ▸ getVert_mem_supp_of_bounds (by omega : t₁ ≤ p.length)) hw
      · rw [hs₂_supp] at hm₂
        rcases hm₂ with hx₂ | hxs₁
        · have hx₂' : x ∈ p₂.support := by simpa using hx₂
          obtain ⟨t₂, ht₂_low, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht₁_eq.trans ht₂_eq.symm)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hxs₁
          rcases hxs₁ with heq1 | hx₃
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : i + 1 ≤ p.length)
              (ht₁_eq.trans heq1)
            omega
          · obtain ⟨t₃, ht₃_low, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
            have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₃_high
              (ht₁_eq.trans ht₃_eq.symm)
            omega
  obtain ⟨hq, hq_supp⟩ := append_isPath_of_disjoint hp₁ hs₄ hdisj₁₄
  let q := p₁.append s₄
  have hq_len : q.length = L := by
    simp only [q, Walk.length_append, s₄, s₃, s₂, s₁, Walk.length_cons, Walk.length_reverse,
      hp₁_len, hp₂_len, hp₃_len, hlen]
    omega
  have hw_q : w ∈ q.support := by
    rw [hq_supp]
    refine Or.inr ?_
    simp only [s₄, Walk.support_cons, List.mem_cons]
    exact Or.inr (Walk.start_mem_support s₃)
  exact unique_missed_vertex_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq hq hq_len hw_q

/-- **All-`σ` Tight-Singleton Order Lower Bound**: If a longest path `P` misses only a single
vertex `w`, all vertices on `P` have degree at least `σ(G)`, and `2 * G.degree w = σ(G)`,
then `3 * σ(G) + 2 ≤ |V(G)|`. -/
theorem card_ge_three_sigma_add_two_of_two_mul_deg_eq_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    (h2d : 2 * G.degree w = secondSmallestDegree G) :
    3 * secondSmallestDegree G + 2 ≤ Fintype.card α := by
  classical
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_card : I.card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact (G.mem_neighborFinset w _).mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro v hv
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hv_supp : v ∈ p.support := by
        by_contra hnv
        exact hwv.ne (hW_eq v hnv).symm
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have hI_bounds : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := by
    intro i hi
    have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      rw [Walk.getVert_zero] at hwi
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hwi
    have hi1 : i ≠ 1 := by
      intro h1
      subst h1
      exact not_adj_one_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq (by omega) hwi
    have hiL : i ≠ L := by
      intro hL
      rw [hL, ← hlen, Walk.getVert_length] at hwi
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwi
    have hiL1 : i ≠ L - 1 := by
      intro hL1
      rw [hL1] at hwi
      exact not_adj_pred_length_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq (by omega) hwi
    omega
  have hI_gap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 3 ≤ j ∨ j + 3 ≤ i := by
    intro i hi j hj hij
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hwj : G.Adj w (p.getVert j) := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hne1 : j ≠ i + 1 := by
        intro heq
        exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
          (heq ▸ hwj)
      have hne2 : j ≠ i + 2 := by
        intro heq
        exact not_adj_stride_two_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq
          hbi.2 hwi (heq ▸ hwj)
      exact Or.inl (by omega)
    · have hne1 : i ≠ j + 1 := by
        intro heq
        exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : j < p.length) hwj
          (heq ▸ hwi)
      have hne2 : i ≠ j + 2 := by
        intro heq
        exact not_adj_stride_two_of_singleton_compl G h hσ hmax hp hlen hw hdeg_P hW_eq
          hbj.2 hwj (heq ▸ hwi)
      exact Or.inr (by omega)
  let M₁ := I.image fun i => p.getVert (i - 1)
  let M₂ := I.image fun i => p.getVert (i + 1)
  have hM₁_card : M₁.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM₂_card : M₂.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, hi, heq1⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, hj, heq2⟩ := Finset.mem_image.mp hv2
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega : i - 1 ≤ p.length) (by omega : j + 1 ≤ p.length)
      (heq1.trans heq2.symm)
    have hij_ne : i ≠ j := by omega
    rcases hI_gap i hi j hj hij_ne with h1 | h2 <;> omega
  have hM₁_sub : M₁ ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i - 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i - 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
      intro hadj
      have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i - 1 < p.length) hadj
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
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
    exact mem_secondNeighbors.mpr
      ⟨hv_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (i := i) (by omega)⟩
  have hM_sub : M₁ ∪ M₂ ⊆ secondNeighbors G w := Finset.union_subset hM₁_sub hM₂_sub
  have hM_card : (M₁ ∪ M₂).card = secondSmallestDegree G := by
    rw [Finset.card_union_of_disjoint hM_disj, hM₁_card, hM₂_card, hI_card]
    omega
  have hN2_le := card_secondNeighbors_le_sigma G h hσ w
  have hM_eq : M₁ ∪ M₂ = secondNeighbors G w :=
    Finset.eq_of_subset_of_card_le hM_sub (by omega)
  have ha_nadj_I : ∀ i ∈ I, ¬ G.Adj a (p.getVert i) := by
    intro i hi hadj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have haw : a ≠ w := fun heq => hw (heq ▸ p.start_mem_support)
    have hnwa : ¬ G.Adj w a := longestPath_not_adj_start_of_not_mem hmax hp hlen hw
    have ha_N2 : a ∈ secondNeighbors G w :=
      mem_secondNeighbors.mpr ⟨haw, hnwa, p.getVert i, hwi, hadj.symm⟩
    rw [← hM_eq, Finset.mem_union] at ha_N2
    rcases ha_N2 with hm₁ | hm₂
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hm₁
      have hbj := hI_bounds j hj
      have h0 : p.getVert (j - 1) = p.getVert 0 := by simpa [Walk.getVert_zero] using hj_eq
      have hinj := getVert_inj_of_isPath hp (by omega : j - 1 ≤ p.length) (Nat.zero_le _) h0
      omega
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hm₂
      have hbj := hI_bounds j hj
      have h0 : p.getVert (j + 1) = p.getVert 0 := by simpa [Walk.getVert_zero] using hj_eq
      have hinj := getVert_inj_of_isPath hp (by omega : j + 1 ≤ p.length) (Nat.zero_le _) h0
      omega
  have hb_nadj_I : ∀ i ∈ I, ¬ G.Adj b (p.getVert i) := by
    intro i hi hadj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hbw : b ≠ w := fun heq => hw (heq ▸ p.end_mem_support)
    have hnwb : ¬ G.Adj w b := longestPath_not_adj_end_of_not_mem hmax hp hlen hw
    have hb_N2 : b ∈ secondNeighbors G w :=
      mem_secondNeighbors.mpr ⟨hbw, hnwb, p.getVert i, hwi, hadj.symm⟩
    rw [← hM_eq, Finset.mem_union] at hb_N2
    rcases hb_N2 with hm₁ | hm₂
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hm₁
      have hbj := hI_bounds j hj
      have hL : p.getVert (j - 1) = p.getVert p.length := by
        simpa [Walk.getVert_length] using hj_eq
      have hinj := getVert_inj_of_isPath hp (by omega : j - 1 ≤ p.length) le_rfl hL
      omega
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hm₂
      have hbj := hI_bounds j hj
      have hL : p.getVert (j + 1) = p.getVert p.length := by
        simpa [Walk.getVert_length] using hj_eq
      have hinj := getVert_inj_of_isPath hp (by omega : j + 1 ≤ p.length) le_rfl hL
      omega
  let A_shift := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let B_idx := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  let F := I ∪ I.image fun i => i - 1
  have hA_card : A_shift.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj
      exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt : j₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt : j₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega : j₁ + 1 ≤ p.length)
        (by omega : j₂ + 1 ≤ p.length) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hxw : x ≠ w := fun heq =>
        longestPath_not_adj_start_of_not_mem hmax hp hlen hw (heq ▸ hax.symm)
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact hxw (hW_eq x hnx)
      obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        rw [Walk.getVert_zero] at hk_eq
        exact hax.ne hk_eq
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simpa [show k - 1 + 1 = k by omega, hk_eq] using hax
      · simp [show k - 1 + 1 = k by omega, hk_eq]
  have hB_card : B_idx.card = G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert j) ?_ ?_ ?_
    · intro j hj
      exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt : j₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt : j₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx
      have hxw : x ≠ w := fun heq =>
        longestPath_not_adj_end_of_not_mem hmax hp hlen hw (heq ▸ hbx.symm)
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact hxw (hW_eq x hnx)
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hjL : j ≠ p.length := by
        intro hL
        rw [hL, Walk.getVert_length] at hj_eq
        exact hbx.ne hj_eq
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_eq ▸ hbx⟩, hj_eq⟩
  have hI_pred_card : (I.image fun i => i - 1).card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    dsimp only at heq
    omega
  have hF_disj : Disjoint I (I.image fun i => i - 1) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hm
    have hbj := hI_bounds j hj
    have hne : i ≠ j := by omega
    rcases hI_gap i hi j hj hne with h1 | h2 <;> omega
  have hF_card : F.card = secondSmallestDegree G := by
    dsimp only [F]
    rw [Finset.card_union_of_disjoint hF_disj, hI_pred_card, hI_card]
    omega
  have hw_pos : 0 < G.degree w := h.preconnected.degree_pos_of_nontrivial w
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hI_ne
  have hbi₀ := hI_bounds i₀ hi₀
  have hwi₀ : G.Adj w (p.getVert i₀) := (Finset.mem_filter.mp hi₀).2
  have hAB_disj : Disjoint A_shift B_idx := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    have haj1 : G.Adj a (p.getVert (j + 1)) := (Finset.mem_filter.mp hjA).2
    have hbj : G.Adj b (p.getVert j) := (Finset.mem_filter.mp hjB).2
    obtain ⟨a', b', q, hq_path, hq_len⟩ :=
      exists_longer_path_of_cycle_cross p hp hw (getVert_mem_supp_of_bounds (by omega : i₀ ≤ p.length))
        hwi₀ (by omega : j < p.length) hbj haj1
    have hle := hmax a' b' q hq_path
    omega
  have hFA_disj : Disjoint F A_shift := by
    rw [Finset.disjoint_left]
    intro j hjF hjA
    have haj1 : G.Adj a (p.getVert (j + 1)) := (Finset.mem_filter.mp hjA).2
    rcases Finset.mem_union.mp hjF with hjI | hj_im
    · have hbj := hI_bounds j hjI
      exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : j < p.length)
        (Finset.mem_filter.mp hjI).2 haj1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj_im
      have hbi := hI_bounds i hi
      rw [show i - 1 + 1 = i by omega] at haj1
      exact ha_nadj_I i hi haj1
  have hFB_disj : Disjoint F B_idx := by
    rw [Finset.disjoint_left]
    intro j hjF hjB
    have hbj : G.Adj b (p.getVert j) := (Finset.mem_filter.mp hjB).2
    rcases Finset.mem_union.mp hjF with hjI | hj_im
    · exact hb_nadj_I j hjI hbj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj_im
      have hbi := hI_bounds i hi
      exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by omega : 1 ≤ i)
        (by omega : i ≤ p.length) (Finset.mem_filter.mp hi).2 hbj
  have hF_sub : F ⊆ Finset.range L := by
    intro j hjF
    rcases Finset.mem_union.mp hjF with hjI | hj_im
    · have hbj := hI_bounds j hjI
      exact Finset.mem_range.mpr (by omega)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj_im
      have hbi := hI_bounds i hi
      exact Finset.mem_range.mpr (by omega)
  have hunion_sub : A_shift ∪ (B_idx ∪ F) ⊆ Finset.range L :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) hF_sub)
  have hc_union := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB_disj, hFA_disj.symm⟩),
    Finset.card_union_of_disjoint hFB_disj.symm, Finset.card_range] at hc_union
  have hdeg_a := hdeg_P a p.start_mem_support
  have hdeg_b := hdeg_P b p.end_mem_support
  have hL_ge : 3 * secondSmallestDegree G ≤ L := by omega
  have hp_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hp_sub : p.support.toFinset ⊆ Finset.univ.erase w := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun hzw => hw (hzw ▸ List.mem_toFinset.mp hz), Finset.mem_univ z⟩
  have hcard_p := Finset.card_le_card hp_sub
  rw [hp_card, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hcard_p
  omega

/-- Corollary: for any `σ(G)`, no singleton complement `w` of a longest path `P` (with
all path vertices of degree `≥ σ(G)`) can have `2 * G.degree w = σ(G)` when
`|V(G)| ≤ 3 * σ(G) + 1`. -/
theorem not_two_mul_deg_eq_sigma_of_card_le_three_sigma_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w)
    (h2d : 2 * G.degree w = secondSmallestDegree G)
    (hcard : Fintype.card α ≤ 3 * secondSmallestDegree G + 1) : False := by
  have := card_ge_three_sigma_add_two_of_two_mul_deg_eq_sigma G h hσ hmax hp hlen hw hdeg_P hW_eq h2d
  omega

end SingletonSwap

end Wowii189
