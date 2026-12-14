module

public import Wowii189.TwoAttachComp
public import Wowii189.SingletonSwap
public import Wowii189.LongestPath

/-!
# Arbitrary Singleton Components & Universal Longest-Path Dichotomy

Generalizes the singleton-swap exclusions of `Wowii189.SingletonSwap` from unique missed vertices
to arbitrary singleton components of $G - V(P)$ (without assuming $V(G) \setminus V(P) = \{w\}$),
and combines them with `Wowii189.TwoAttachComp` and `Wowii189.ComponentBounds` to prove the
universal all-$\sigma \ge 4$ longest-path dichotomy `longestPath_dichotomy_of_not_traceable`:

In any nontrivial $2$-connected non-traceable WOWII 189 graph with $\sigma(G) \ge 4$, letting $L$
be the maximum path length:
1. Either some longest path $P$ has only components $H$ of size $|H| \ge 3$ with $2|H| \ge \sigma + 2$
   and $|N_P(H)| \ge 3$; or
2. There is a unique low-degree vertex $w$ ($\deg(w) < \sigma$, $2\deg(w) \le \sigma$, all other
   vertices of degree $\ge \sigma$) that forms a singleton component of $G - V(P)$ in **every**
   path $P$ of length $L$ (with all non-$\{w\}$ components satisfying $|H| \ge 3$,
   $2|H| \ge \sigma + 2$, $|N_P(H)| \ge 3$).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SingletonComp

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Walk Helpers, 2-Connected Degree Lower Bound, and Max Path Existence -/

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

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_bounds {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_first_adj_avoiding {G : SimpleGraph α} {c : α} :
    ∀ {v z : α} (p : G.Walk v z), v ≠ z → c ∉ p.support → ∃ m : α, m ≠ c ∧ G.Adj v m
  | _, _, .nil, hne, _ => absurd rfl hne
  | _, _, .cons (v := m) hvm p', _, hnc =>
      ⟨m, fun heq => hnc (heq ▸ List.mem_cons_of_mem _ p'.start_mem_support), hvm⟩

/-- Every nontrivial `2`-connected graph on at least `3` vertices has minimum degree `≥ 2`. -/
theorem minDeg_ge_two_of_twoConn [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (h3 : 3 ≤ Fintype.card α) :
    ∀ v : α, 2 ≤ G.degree v := by
  classical
  intro v
  have hdeg_pos : 1 ≤ G.degree v := by
    obtain ⟨y, hy⟩ := exists_ne v
    obtain ⟨q⟩ := h v y
    cases q with
    | nil => exact absurd rfl hy
    | cons hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hcard1 : (G.neighborFinset v).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hdeg1]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
  have hu_nbr : u ∈ G.neighborFinset v := by rw [hu_eq]; exact Finset.mem_singleton_self u
  have hvu : v ≠ u := ((G.mem_neighborFinset v u).mp hu_nbr).ne
  have hdiff_pos : 0 < (Finset.univ \ ({v, u} : Finset α)).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) ({v, u} : Finset α)
    have h2 := Finset.card_le_card (Finset.inter_subset_right : Finset.univ ∩ ({v, u} : Finset α) ⊆ {v, u})
    have hpair := Finset.card_le_two (a := v) (b := u)
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
  have hz_not := (Finset.mem_sdiff.mp hz).2
  have hzv : z ≠ v := fun heq => hz_not (by simp [heq])
  have hzu : z ≠ u := fun heq => hz_not (by simp [heq])
  obtain ⟨q_ind⟩ := (h2c u) ⟨v, hvu⟩ ⟨z, hzu⟩
  let p : G.Walk v z := q_ind.map ⟨Subtype.val, fun hadj => hadj⟩
  have hu_np : u ∉ p.support := by
    intro hm
    dsimp only [p] at hm
    rw [Walk.support_map] at hm
    obtain ⟨⟨x, hxu⟩, _, hxe⟩ := List.mem_map.mp hm
    exact hxu hxe
  obtain ⟨m, hmu, hvm⟩ := walk_first_adj_avoiding p hzv.symm hu_np
  have hm_nbr : m ∈ G.neighborFinset v := (G.mem_neighborFinset v m).mpr hvm
  rw [hu_eq] at hm_nbr
  exact hmu (Finset.mem_singleton.mp hm_nbr)

/-- Every nonempty finite simple graph admits a longest simple path of maximum length `L`. -/
theorem longestPath_exists_max_len [Nonempty α] (G : SimpleGraph α) :
    ∃ L : ℕ,
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) ∧
      (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L) := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card α)).filter fun k =>
    ∃ a b : α, ∃ q : G.Walk a b, q.IsPath ∧ q.length = k
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, ?_⟩
    let v₀ : α := Classical.arbitrary α
    exact ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  let L := S.max' ⟨0, h0S⟩
  have hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
    intro a' b' q hq
    have hcard : q.support.toFinset.card = q.length + 1 := by
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]
    have hle : q.support.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
    have hqS : q.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), a', b', q, hq, rfl⟩
    exact Finset.le_max' S q.length hqS
  have hmem : L ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  exact ⟨L, hmax, (Finset.mem_filter.mp hmem).2⟩

/-! ## Section 2: Singleton Component Characterization & Degree Bound -/

/-- A component `complComp G p w` of `G - V(P)` has size `1` if and only if all neighbors of `w`
in `G` lie on `p`. -/
theorem complComp_card_eq_one_iff_nbrs_subset
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b w : α} (p : G.Walk a b) (hw : w ∉ p.support) :
    (complComp G p w).card = 1 ↔ ∀ z : α, G.Adj w z → z ∈ p.support := by
  classical
  constructor
  · intro h1 z hwz
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hwu : w = u := by
      have hm := mem_complComp_self G hw
      rw [hu_eq] at hm
      exact Finset.mem_singleton.mp hm
    by_contra hz_np
    have hz_comp : z ∈ complComp G p w :=
      complComp_adj_mem (mem_complComp_self G hw) hz_np hwz
    rw [hu_eq, ← hwu] at hz_comp
    exact hwz.ne (Finset.mem_singleton.mp hz_comp).symm
  · intro hnbrs
    have h_eq : complComp G p w = {w} := by
      ext u
      constructor
      · intro hu
        obtain ⟨q, hq_disj⟩ := (Finset.mem_filter.mp hu).2
        match q, hq_disj with
        | .nil, _ => exact Finset.mem_singleton_self _
        | .cons (v := m) hwm _, hq' => exact absurd (hnbrs m hwm) (hq' m (by simp))
      · intro hu
        rw [Finset.mem_singleton.mp hu]
        exact mem_complComp_self G hw
    rw [h_eq, Finset.card_singleton]

/-- Every singleton component `{w}` of `G - V(P)` for a longest path `P` has `G.degree w < σ(G)`. -/
theorem deg_lt_sigma_of_singleton_complComp [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hcard1 : (complComp G p w).card = 1) :
    G.degree w < secondSmallestDegree G := by
  by_contra hlt
  have hge : secondSmallestDegree G ≤ G.degree w := Nat.le_of_not_lt hlt
  obtain ⟨z, hz_np, hwz⟩ := exists_adj_outside_of_longestPath_of_degree_ge G h hσ p hp
    (fun a' b' q hq => hlen ▸ hmax a' b' q hq) hw hge
  exact hz_np ((complComp_card_eq_one_iff_nbrs_subset G p hw).mp hcard1 z hwz)

/-! ## Section 3: Universal-Missed Singleton Swap Exclusions and `2 * deg(w) ≤ σ(G)` -/

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L`, then `w` is not adjacent to `p.getVert 1`. -/
theorem not_adj_one_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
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
  exact hw_all w (p.getVert p.length) q hq hq_len (Walk.start_mem_support q)

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L`, then `w` is not adjacent to `p.getVert (L - 1)`. -/
theorem not_adj_pred_length_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    (hL1 : 1 ≤ L) : ¬ G.Adj w (p.getVert (L - 1)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  have hget : p.reverse.getVert 1 = p.getVert (L - 1) := by
    rw [Walk.getVert_reverse, hlen]
  rw [← hget]
  exact not_adj_one_of_universal_missed hp_rev hlen_rev hw_rev hw_all hL1

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L`, then `w` cannot be adjacent to both
`p.getVert i` and `p.getVert (i + 2)`. -/
theorem not_adj_stride_two_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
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
  exact hw_all (p.getVert 0) (p.getVert p.length) q hq hq_len hw_q

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L` and `w ~ p.getVert i`, then
`a` cannot be adjacent to `p.getVert (i + 2)`. -/
theorem not_adj_start_add_two_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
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
  exact hw_all w (p.getVert p.length) q hq hq_len (Walk.start_mem_support q)

omit [Fintype α] [DecidableEq α] in
/-- Symmetric stride-2 endpoint exclusion: if `w` misses every path of maximum length `L` and
`w ~ p.getVert i`, then `b` cannot be adjacent to `p.getVert (i - 2)`. -/
theorem not_adj_end_sub_two_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    {i : ℕ} (hi2 : 2 ≤ i) (hiL : i ≤ L) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj b (p.getVert (i - 2)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  have hget1 : p.reverse.getVert (L - i) = p.getVert i := by
    rw [Walk.getVert_reverse, hlen]
    congr 1; omega
  have hget2 : p.reverse.getVert ((L - i) + 2) = p.getVert (i - 2) := by
    rw [Walk.getVert_reverse, hlen]
    congr 1; omega
  rw [← hget2]
  exact not_adj_start_add_two_of_universal_missed hp_rev hlen_rev hw_rev hw_all
    (by omega : (L - i) + 2 ≤ L) (hget1 ▸ hwi)

/-- **Universal Singleton-Component Degree Bound**: if `w` has all its neighbors on a longest path
`P` of length `L` and `w` is missed by every path of length `L`, then `2 * G.degree w ≤ σ(G)`. -/
theorem two_mul_deg_le_sigma_of_universal_missed [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support) :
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
      have hv_supp : v ∈ p.support := hw_nbrs v hwv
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
      exact not_adj_one_of_universal_missed hp hlen hw hw_all (by omega) hwi
    have hiL : i ≠ L := by
      intro hL
      rw [hL, ← hlen, Walk.getVert_length] at hwi
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwi
    have hiL1 : i ≠ L - 1 := by
      intro hL1
      rw [hL1] at hwi
      exact not_adj_pred_length_of_universal_missed hp hlen hw hw_all (by omega) hwi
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
    exact not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbj.2 hwj hwi
  have hsub : Aminus ∪ Aplus ⊆ secondNeighbors G w := Finset.union_subset hAm_sub hAp_sub
  have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ w)
  rw [Finset.card_union_of_disjoint hdisj, hAm_card, hAp_card, hI_card] at hc
  omega

/-! ## Section 4: Master All-`σ ≥ 4` Longest-Path Structural Dichotomy -/

/-- **All-`σ ≥ 4` Longest-Path Structural Dichotomy**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 4` and maximum path
length `L`:
1. Either some longest path `p` has only complement components `H` satisfying `3 ≤ |H|`,
   `σ(G) + 2 ≤ 2 * |H|`, and `3 ≤ |N_p(H)|`; or
2. There is a unique low-degree vertex `w` (`G.degree w < σ(G)`, `2 * G.degree w ≤ σ(G)`, all
   other vertices of degree `≥ σ(G)`) such that in **every** path `p` of length `L`, `w` forms
   a singleton component `{w}` of `G - V(p)` (with all neighbors on `p`) and every other
   component `H` satisfies `3 ≤ |H|`, `σ(G) + 2 ≤ 2 * |H|`, and `3 ≤ |N_p(H)|`. -/
theorem longestPath_dichotomy_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = Fintype.card α) :
    ∃ L : ℕ,
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) ∧
      (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L) ∧
      (
        (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L ∧
          (∃ u : α, u ∉ p.support) ∧
          ∀ u : α, u ∉ p.support →
            3 ≤ (complComp G p u).card ∧
            secondSmallestDegree G + 2 ≤ 2 * (complComp G p u).card ∧
            3 ≤ (attachSet G p (complComp G p u)).card)
        ∨
        (∃ w : α,
          G.degree w < secondSmallestDegree G ∧
          2 * G.degree w ≤ secondSmallestDegree G ∧
          (∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v) ∧
          ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L →
            w ∉ p.support ∧
            (∀ z : α, G.Adj w z → z ∈ p.support) ∧
            ∀ u : α, u ∉ p.support → u ≠ w →
              3 ≤ (complComp G p u).card ∧
              secondSmallestDegree G + 2 ≤ 2 * (complComp G p u).card ∧
              3 ≤ (attachSet G p (complComp G p u)).card)
      ) := by
  classical
  let σ := secondSmallestDegree G
  have hcard5 : 5 ≤ Fintype.card α := by
    by_contra hlt5
    have hle4 : Fintype.card α ≤ 4 := by omega
    have hall_lt : (Finset.univ : Finset α) ⊆ Finset.univ.filter fun v : α => G.degree v < σ := by
      intro v _
      have hdeg_lt : G.degree v < Fintype.card α := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hc
        have hpos : 0 < Fintype.card α := Fintype.card_pos
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
    have hc := (Finset.card_le_card hall_lt).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_univ] at hc
    have h2 : 1 < Fintype.card α := Fintype.one_lt_card
    omega
  have hδ : ∀ v : α, 2 ≤ G.degree v := minDeg_ge_two_of_twoConn G h h2c (by omega)
  obtain ⟨L, hmax, hexL⟩ := longestPath_exists_max_len G
  have hex_miss : ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L → ∃ u : α, u ∉ p.support := by
    intro a b p hp hlen
    by_contra hall
    push Not at hall
    have huniv : p.support.toFinset = Finset.univ := by
      ext u; simp [hall u]
    have hcard_p : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    rw [huniv, Finset.card_univ] at hcard_p
    exact hnt ⟨a, b, p, hp, hcard_p.symm⟩
  have hcomp_props :
      ∀ {a b : α} {p : G.Walk a b}, p.IsPath → p.length = L →
        ∀ {u : α}, u ∉ p.support → 2 ≤ (complComp G p u).card →
          3 ≤ (complComp G p u).card ∧
          σ + 2 ≤ 2 * (complComp G p u).card ∧
          3 ≤ (attachSet G p (complComp G p u)).card := by
    intro a b p hp hlen u hu hge2
    have hne2 : (complComp G p u).card ≠ 2 :=
      complComp_card_ne_two G h hσ (by omega) hδ hmax hp hlen
    have h3 : 3 ≤ (complComp G p u).card := by omega
    have h2m : σ + 2 ≤ 2 * (complComp G p u).card :=
      two_mul_complComp_card_ge_sigma_add_two G h hσ (by omega) hδ hmax hp hlen hge2
    have h3att : 3 ≤ (attachSet G p (complComp G p u)).card :=
      not_twoAttach_complComp_of_card_ge_two G h h2c hσ hσ4 hmax hp hlen hu hge2
    exact ⟨h3, h2m, h3att⟩
  refine ⟨L, hmax, hexL, ?_⟩
  by_cases hno_sing : ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L ∧
      ∀ u : α, u ∉ p.support → 2 ≤ (complComp G p u).card
  · obtain ⟨a, b, p, hp, hlen, hall2⟩ := hno_sing
    exact Or.inl ⟨a, b, p, hp, hlen, hex_miss a b p hp hlen,
      fun u hu => hcomp_props hp hlen hu (hall2 u hu)⟩
  · push Not at hno_sing
    obtain ⟨a₀, b₀, p₀, hp₀, hlen₀⟩ := hexL
    obtain ⟨w, hw₀, hw₀_lt2⟩ := hno_sing a₀ b₀ p₀ hp₀ hlen₀
    have hw₀_ge1 : 1 ≤ (complComp G p₀ w).card :=
      Finset.card_pos.mpr ⟨w, mem_complComp_self G hw₀⟩
    have hw₀_card1 : (complComp G p₀ w).card = 1 := by omega
    have hw_deg : G.degree w < σ :=
      deg_lt_sigma_of_singleton_complComp G h hσ hmax hp₀ hlen₀ hw₀ hw₀_card1
    have hdeg_other : ∀ v : α, v ≠ w → σ ≤ G.degree v := by
      intro v hvw
      by_contra hlt_v
      have hsub : ({w, v} : Finset α) ⊆ Finset.univ.filter fun z : α => G.degree z < σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt_v⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hvw.symm] at hc
      omega
    have hw_all : ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L → w ∉ p.support := by
      intro a b p hp hlen
      obtain ⟨w', hw'_np, hw'_lt2⟩ := hno_sing a b p hp hlen
      have hw'_ge1 : 1 ≤ (complComp G p w').card :=
        Finset.card_pos.mpr ⟨w', mem_complComp_self G hw'_np⟩
      have hw'_card1 : (complComp G p w').card = 1 := by omega
      have hw'_deg : G.degree w' < σ :=
        deg_lt_sigma_of_singleton_complComp G h hσ hmax hp hlen hw'_np hw'_card1
      have hw'_eq : w' = w := by
        by_contra hne
        exact absurd (hdeg_other w' hne) (Nat.not_le_of_lt hw'_deg)
      exact hw'_eq ▸ hw'_np
    have hw_nbrs₀ : ∀ z : α, G.Adj w z → z ∈ p₀.support :=
      (complComp_card_eq_one_iff_nbrs_subset G p₀ hw₀).mp hw₀_card1
    have h2dw : 2 * G.degree w ≤ σ :=
      two_mul_deg_le_sigma_of_universal_missed G h hσ hmax hp₀ hlen₀ hw₀ hw_nbrs₀ hw_all
    refine Or.inr ⟨w, hw_deg, h2dw, hdeg_other, fun a b p hp hlen => ?_⟩
    obtain ⟨w', hw'_np, hw'_lt2⟩ := hno_sing a b p hp hlen
    have hw'_ge1 : 1 ≤ (complComp G p w').card :=
      Finset.card_pos.mpr ⟨w', mem_complComp_self G hw'_np⟩
    have hw'_card1 : (complComp G p w').card = 1 := by omega
    have hw'_deg : G.degree w' < σ :=
      deg_lt_sigma_of_singleton_complComp G h hσ hmax hp hlen hw'_np hw'_card1
    have hw'_eq : w' = w := by
      by_contra hne
      exact absurd (hdeg_other w' hne) (Nat.not_le_of_lt hw'_deg)
    have hwp : w ∉ p.support := hw'_eq ▸ hw'_np
    have hw_card1 : (complComp G p w).card = 1 := hw'_eq ▸ hw'_card1
    have hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support :=
      (complComp_card_eq_one_iff_nbrs_subset G p hwp).mp hw_card1
    refine ⟨hwp, hw_nbrs, fun u hu huw => ?_⟩
    have hu_ge1 : 1 ≤ (complComp G p u).card := Finset.card_pos.mpr ⟨u, mem_complComp_self G hu⟩
    have hu_ne1 : (complComp G p u).card ≠ 1 := by
      intro h1
      have hdu := deg_lt_sigma_of_singleton_complComp G h hσ hmax hp hlen hu h1
      exact absurd (hdeg_other u huw) (Nat.not_le_of_lt hdu)
    exact hcomp_props hp hlen hu (by omega)

end SingletonComp

end Wowii189
