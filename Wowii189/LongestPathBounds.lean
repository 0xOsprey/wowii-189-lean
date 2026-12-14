module

public import Wowii189.SingletonComp
public import Wowii189.SecondNeighborhood
public import Wowii189.ComponentBounds
public import Wowii189.LongestPath

/-!
# Universal Longest-Path Structural Bounds for All $\sigma \ge 4$

Proves universal all-$\sigma$ longest-path structural theorems without requiring
$V(G) \setminus V(P) = \{w\}$:

1. **Universal Flandrin–Jung–Li Longest-Path Inequality & Traceability (Section 1)**:
   - `deg_endpoints_add_path_nbrs_le_length_add_common`:
     $\deg(a) + \deg(b) + |N(u) \cap V(P)| \le L + |N(a) \cap N(b) \cap N(u)|$.
   - `deg_triple_le_length_add_complComp_add_common` and
     `deg_triple_le_card_sub_two_add_common`.
   - `traceable_of_flandr_jung_li`: if every independent triple $\{x,y,z\}$ satisfies
     $\deg x + \deg y + \deg z - |N(x)\cap N(y)\cap N(z)| \ge n - 1$, then $G$ is traceable.
2. **Universal Branch 1 Multi-Step & Stride-2 Exclusions (Section 2)**:
   - `not_adj_start_add_of_disjoint_path` and `not_adj_end_sub_of_disjoint_path`.
   - `not_cycle_cross_stride_two_of_complComp_card_ge_two`.
3. **Universal Branch 2 Stride-2 Exclusions & Tight-Saturation Bound (Section 3)**:
   - `not_adj_start_add_two_of_universal_missed`, `not_adj_end_sub_two_of_universal_missed`,
     `not_cycle_cross_stride_two_of_universal_missed`,
     `not_adj_succ_add_two_of_universal_missed`, `not_adj_add_two_succ_of_universal_missed`.
   - `longestPath_length_ge_three_sigma_of_two_mul_deg_eq_sigma_of_universal_missed`:
     $2\deg(w) = \sigma$ implies $L \ge 3\sigma$, $|V(G)| \ge 3\sigma + 2$, and
     $L_4(w) = L_6(w) = \emptyset$.
4. **Unified Master Stride-2 Cycle-Cross Exclusion (Section 4)**:
   - `not_cycle_cross_stride_two_of_not_traceable`: eliminates endpoint adjacency,
     stride-1 cycle-crosses, and stride-2 cycle-crosses uniformly across both branches of
     `longestPath_dichotomy_of_not_traceable` for all $\sigma(G) \ge 4$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section LongestPathBounds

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
private lemma walk_first_exit_to_supp {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ {u v : α}, G.Walk u v → u ∉ p.support → v ∈ p.support →
      ∃ (w x : α), w ∉ p.support ∧ x ∈ p.support ∧ G.Adj w x
  | u, _, .nil, hu, hv => absurd hv hu
  | u, _, .cons (v := m) h q₀, hu, hv => by
      by_cases hm : m ∈ p.support
      · exact ⟨u, m, hu, hm, h⟩
      · exact walk_first_exit_to_supp p q₀ hm hv

omit [Fintype α] [DecidableEq α] in
private lemma exists_outside_adj_path {G : SimpleGraph α} (h : G.Connected)
    {a b u : α} (p : G.Walk a b) (hu : u ∉ p.support) :
    ∃ v : α, v ∉ p.support ∧ ∃ i ≤ p.length, G.Adj v (p.getVert i) := by
  obtain ⟨q⟩ := h.preconnected u a
  obtain ⟨v, x, hv, hx, hvx⟩ := walk_first_exit_to_supp p q hu p.start_mem_support
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨v, hv, i, hi_le, hi_eq ▸ hvx⟩

omit [Fintype α] [DecidableEq α] in
private lemma not_cycle_cross_of_le {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hv : v ∉ p.support) {i k : ℕ} (hik : i ≤ k) (hk : k < L)
    (hvi : G.Adj v (p.getVert i))
    (ha : G.Adj a (p.getVert (k + 1))) (hb : G.Adj b (p.getVert k)) : False := by
  rcases eq_or_lt_of_le hik with rfl | hik_lt
  · exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hv (by omega : i < p.length) hvi ha
  · obtain ⟨p_left, _, p₃, hpL_len, hp₃_len, hsupp_p, hgetL, _⟩ :=
      walk_split_at_path p k (by omega)
    have hiL : i < p_left.length := by omega
    obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_pL, _, _⟩ := walk_split_at_path p_left i hiL
    have hvi' : G.Adj v (p_left.getVert i) := (hgetL i (by omega)).symm ▸ hvi
    let r : G.Walk v (p_left.getVert (i + 1)) :=
      Walk.cons hvi' (p₁.reverse.append (Walk.cons ha (p₃.append (Walk.cons hb p₂.reverse))))
    have hr_len : r.length = L + 1 := by
      simp only [r, Walk.length_cons, Walk.length_append, Walk.length_reverse]
      omega
    have hr_supp : r.support =
        v :: (p₁.support.reverse ++ p₃.support ++ p₂.support.reverse) := by
      simp only [r, Walk.support_cons, Walk.support_append, Walk.support_reverse,
        List.tail_cons, List.append_assoc]
    have hp_supp : p.support = p₁.support ++ p₂.support ++ p₃.support := by
      rw [hsupp_p, hsupp_pL]
    have hr_perm : r.support.Perm (v :: p.support) := by
      rw [hr_supp, hp_supp]
      refine List.Perm.cons v ?_
      have h1 : (p₁.support.reverse ++ p₃.support ++ p₂.support.reverse).Perm
          (p₁.support ++ p₃.support ++ p₂.support) := by
        have h1a : (p₁.support.reverse ++ p₃.support ++ p₂.support.reverse).Perm
            (p₁.support.reverse ++ p₃.support ++ p₂.support) :=
          List.Perm.append_left _ p₂.support.reverse_perm
        have h1b : (p₁.support.reverse ++ p₃.support ++ p₂.support).Perm
            (p₁.support ++ p₃.support ++ p₂.support) :=
          List.Perm.append_right p₂.support
            (List.Perm.append_right p₃.support p₁.support.reverse_perm)
        exact h1a.trans h1b
      refine h1.trans ?_
      simpa [List.append_assoc] using
        List.Perm.append_left p₁.support
          (List.perm_append_comm : (p₃.support ++ p₂.support).Perm (p₂.support ++ p₃.support))
    have hr_nodup : r.support.Nodup :=
      hr_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hv, hp.support_nodup⟩)
    have hle := hmax v (p_left.getVert (i + 1)) r (Walk.IsPath.mk' hr_nodup)
    omega

omit [Fintype α] [DecidableEq α] in
/-- In a connected graph, a longest path `p` with a vertex `u ∉ p.support` cannot join its
endpoints `a ~ b` nor contain a stride-1 cycle-cross `a ~ p_{k+1}` and `b ~ p_k`. -/
lemma longestPath_not_adj_endpoints_and_no_cycle_cross {G : SimpleGraph α} (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    ¬ G.Adj a b ∧ ∀ k < L, ¬ (G.Adj a (p.getVert (k + 1)) ∧ G.Adj b (p.getVert k)) := by
  obtain ⟨v, hv, i, hi_le, hvi⟩ := exists_outside_adj_path h p hu
  have hi0 : i ≠ 0 := by
    intro h0; subst h0
    rw [Walk.getVert_zero] at hvi
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv hvi
  have hiL : i ≠ L := by
    intro hL; subst hL
    rw [← hlen, Walk.getVert_length] at hvi
    exact longestPath_not_adj_end_of_not_mem hmax hp hlen hv hvi
  have hi_lt : i < p.length := by omega
  constructor
  · intro hab
    obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_p, _, _⟩ := walk_split_at_path p i hi_lt
    let r : G.Walk v (p.getVert (i + 1)) :=
      Walk.cons hvi (p₁.reverse.append (Walk.cons hab p₂.reverse))
    have hr_len : r.length = L + 1 := by
      simp only [r, Walk.length_cons, Walk.length_append, Walk.length_reverse]
      omega
    have hr_supp : r.support = v :: (p₁.support.reverse ++ p₂.support.reverse) := by
      simp only [r, Walk.support_cons, Walk.support_append, Walk.support_reverse, List.tail_cons]
    have hr_perm : r.support.Perm (v :: p.support) := by
      rw [hr_supp, hsupp_p]
      refine List.Perm.cons v ?_
      exact (List.Perm.append_right _ p₁.support.reverse_perm).trans
        (List.Perm.append_left _ p₂.support.reverse_perm)
    have hr_nodup : r.support.Nodup :=
      hr_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hv, hp.support_nodup⟩)
    have hle := hmax v (p.getVert (i + 1)) r (Walk.IsPath.mk' hr_nodup)
    omega
  · intro k hk ⟨ha, hb⟩
    by_cases hik : i ≤ k
    · exact not_cycle_cross_of_le hmax hp hlen hv hik hk hvi ha hb
    · have hp_rev : p.reverse.IsPath := hp.reverse
      have hlen_rev : p.reverse.length = L := by simp [hlen]
      have hv_rev : v ∉ p.reverse.support := by simpa using hv
      let k' := L - 1 - k
      let i' := L - i
      have hik' : i' ≤ k' := by omega
      have hk' : k' < L := by omega
      have hget_i' : p.reverse.getVert i' = p.getVert i := by
        rw [Walk.getVert_reverse, hlen]; congr 1; omega
      have hget_k' : p.reverse.getVert k' = p.getVert (k + 1) := by
        rw [Walk.getVert_reverse, hlen]; congr 1; omega
      have hget_k'1 : p.reverse.getVert (k' + 1) = p.getVert k := by
        rw [Walk.getVert_reverse, hlen]; congr 1; omega
      exact not_cycle_cross_of_le hmax hp_rev hlen_rev hv_rev hik' hk'
        (hget_i' ▸ hvi) (hget_k'1 ▸ hb) (hget_k' ▸ ha)

omit [Fintype α] [DecidableEq α] in
private lemma walk_subpath_stride_two_lt {G : SimpleGraph α} {L : ℕ}
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {k i : ℕ} (hik : i < k) (hk : k + 2 ≤ L)
    (ha : G.Adj a (p.getVert (k + 2))) (hb : G.Adj b (p.getVert k)) :
    ∃ r : G.Walk (p.getVert i) (p.getVert (i + 1)),
      r.IsPath ∧ r.length = L - 1 ∧ ∀ z ∈ r.support, z ∈ p.support := by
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
  have hr_len : r.length = L - 1 := by
    simp only [r, Walk.length_append, Walk.length_reverse, s₀, s₃₂, s₂, Walk.length_cons,
      hp₁_len, hp₂_len, hp₃_len, hlen]
    omega
  refine ⟨r, hr, hr_len, fun z hz => ?_⟩
  rw [hr_supp] at hz
  rcases hz with hx₁ | hxs₀
  · have hx₁' : z ∈ p₁.support := by simpa using hx₁
    obtain ⟨t₁, _, ht₁_high, ht₁_eq⟩ := (hp₁_supp z).mp hx₁'
    exact ht₁_eq ▸ getVert_mem_supp_of_bounds (by omega)
  · rw [Walk.support_cons, List.mem_cons] at hxs₀
    rcases hxs₀ with rfl | hxm₃₂
    · exact getVert_mem_supp_of_bounds (Nat.zero_le _)
    · rw [hs₃₂_supp] at hxm₃₂
      rcases hxm₃₂ with hx₃ | hxs₂
      · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp z).mp hx₃
        exact ht₃_eq ▸ getVert_mem_supp_of_bounds ht₃_high
      · rw [Walk.support_cons, List.mem_cons] at hxs₂
        rcases hxs₂ with rfl | hxm₂
        · exact getVert_mem_supp_of_bounds le_rfl
        · have hxm₂' : z ∈ p₂.support := by simpa using hxm₂
          obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp z).mp hxm₂'
          exact ht₂_eq ▸ getVert_mem_supp_of_bounds (by omega)

/-! ## Section 1: Universal Flandrin–Jung–Li Longest-Path Inequality & Traceability -/

/-- **Universal Flandrin–Jung–Li Longest-Path Inequality**:
For any longest path `p` from `a` to `b` of length `L` in a connected graph `G`, and any vertex
`u ∉ p.support`,
`deg(a) + deg(b) + |N(u) ∩ V(P)| ≤ L + |N(a) ∩ N(b) ∩ N(u)|`. -/
theorem deg_endpoints_add_path_nbrs_le_length_add_common
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    G.degree a + G.degree b + (G.neighborFinset u ∩ p.support.toFinset).card ≤
      L + (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset u).card := by
  classical
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hu
  let S_a : Finset ℕ := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let S_b : Finset ℕ := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  have hSa_card : S_a.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj
      exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        have hq : (Walk.cons hax.symm p).IsPath := Walk.IsPath.cons hp hnx
        have hle := hmax x b (Walk.cons hax.symm p) hq
        simp only [Walk.length_cons, hlen] at hle
        omega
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
    · intro j hj
      exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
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
  have hSaSb_disj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    exact hnc.2 j hj_lt ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
  let Gap : Finset ℕ := Finset.range L \ (S_a ∪ S_b)
  have hGap_eq : Gap.card + (S_a.card + S_b.card) = L := by
    have hsub : S_a ∪ S_b ⊆ Finset.range L :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsplit := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range, Finset.card_union_of_disjoint hSaSb_disj] at hsplit
    exact hsplit
  let I_u : Finset ℕ := (Finset.range (L + 1)).filter fun i => G.Adj u (p.getVert i)
  have hIu_card : I_u.card = (G.neighborFinset u ∩ p.support.toFinset).card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      have hi_le : i ≤ p.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u _).mpr (Finset.mem_filter.mp hi).2,
         List.mem_toFinset.mpr (getVert_mem_supp_of_bounds hi_le)⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ≤ p.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have hi₂' : i₂ ≤ p.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      exact getVert_inj_of_isPath hp hi₁' hi₂' heq
    · intro x hx
      obtain ⟨hxN, hxP⟩ := Finset.mem_inter.mp hx
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hxN
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hxP)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hux⟩, hi_eq⟩
  have hIu_bounds : ∀ i ∈ I_u, 1 ≤ i ∧ i < L := by
    intro i hi
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      rw [Walk.getVert_zero] at hui
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hu hui
    have hiL : i ≠ L := by
      intro hL; subst hL
      rw [← hlen, Walk.getVert_length] at hui
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hu hui
    omega
  have hIu_no_consec : ∀ i ∈ I_u, i + 1 ∉ I_u := by
    intro i hi hi1
    have hbi := hIu_bounds i hi
    exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hu (by omega : i < p.length)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2
  have hIu_nSa : ∀ i ∈ I_u, i ∉ S_a := by
    intro i hi hmem
    have hbi := hIu_bounds i hi
    exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hu (by omega : i < p.length)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmem).2
  have hIu_nSb_pred : ∀ i ∈ I_u, i - 1 ∉ S_b := by
    intro i hi hmem
    have hbi := hIu_bounds i hi
    exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hu hbi.1 (by omega : i ≤ p.length)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmem).2
  let I_common : Finset ℕ := I_u.filter fun i => G.Adj a (p.getVert i) ∧ G.Adj b (p.getVert i)
  let I_rest : Finset ℕ := I_u \ I_common
  have hIu_split : I_common.card + I_rest.card = I_u.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hIcommon_le : I_common.card ≤
      (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset u).card := by
    refine Finset.card_le_card_of_injOn (fun i => p.getVert i) ?_ ?_
    · intro i hi
      have hm := Finset.mem_filter.mp hi
      have hui : G.Adj u (p.getVert i) := (Finset.mem_filter.mp hm.1).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset a _).mpr hm.2.1, (G.mem_neighborFinset b _).mpr hm.2.2⟩,
        (G.mem_neighborFinset u _).mpr hui⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have hb₁ := hIu_bounds i₁ (Finset.mem_filter.mp hi₁).1
      have hb₂ := hIu_bounds i₂ (Finset.mem_filter.mp hi₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
  let f : ℕ → ℕ := fun i => if i ∈ Gap then i else i - 1
  have hIrest_le : I_rest.card ≤ Gap.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hi_Iu : i ∈ I_u := (Finset.mem_sdiff.mp hi).1
      have hi_nc : i ∉ I_common := (Finset.mem_sdiff.mp hi).2
      have hbi := hIu_bounds i hi_Iu
      dsimp only [f]
      split_ifs with hgap
      · exact hgap
      · have hi_in_ab : i ∈ S_a ∪ S_b := by
          by_contra hnot
          exact hgap (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hbi.2, hnot⟩)
        have hi_Sb : i ∈ S_b := (Finset.mem_union.mp hi_in_ab).resolve_left (hIu_nSa i hi_Iu)
        have hbi_adj : G.Adj b (p.getVert i) := (Finset.mem_filter.mp hi_Sb).2
        have hn_ai : ¬ G.Adj a (p.getVert i) := by
          intro hai
          exact hi_nc (Finset.mem_filter.mpr ⟨hi_Iu, hai, hbi_adj⟩)
        have him1_nSa : i - 1 ∉ S_a := by
          intro hmem
          have hadj := (Finset.mem_filter.mp hmem).2
          rw [show i - 1 + 1 = i by omega] at hadj
          exact hn_ai hadj
        have him1_nSb : i - 1 ∉ S_b := hIu_nSb_pred i hi_Iu
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), fun hmem =>
            (Finset.mem_union.mp hmem).elim him1_nSa him1_nSb⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁_Iu : i₁ ∈ I_u := (Finset.mem_sdiff.mp hi₁).1
      have hi₂_Iu : i₂ ∈ I_u := (Finset.mem_sdiff.mp hi₂).1
      have hb₁ := hIu_bounds i₁ hi₁_Iu
      have hb₂ := hIu_bounds i₂ hi₂_Iu
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hne_succ : i₁ + 1 ≠ i₂ := fun hsucc => hIu_no_consec i₁ hi₁_Iu (hsucc ▸ hi₂_Iu)
        dsimp only [f] at heq
        split_ifs at heq <;> omega
      · have hne_succ : i₂ + 1 ≠ i₁ := fun hsucc => hIu_no_consec i₂ hi₂_Iu (hsucc ▸ hi₁_Iu)
        dsimp only [f] at heq
        split_ifs at heq <;> omega
  omega

/-- Degree triple upper bound via longest path length and outside component size:
`deg(a) + deg(b) + deg(u) ≤ L + (|complComp G p u| - 1) + |N(a) ∩ N(b) ∩ N(u)|`. -/
theorem deg_triple_le_length_add_complComp_add_common
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    G.degree a + G.degree b + G.degree u ≤
      L + ((complComp G p u).card - 1) +
        (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset u).card := by
  classical
  have h1 := deg_endpoints_add_path_nbrs_le_length_add_common h hmax hp hlen hu
  have hsplit : (G.neighborFinset u \ p.support.toFinset).card +
      (G.neighborFinset u ∩ p.support.toFinset).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_sdiff_add_card_inter (G.neighborFinset u) p.support.toFinset
  have hsub_out : G.neighborFinset u \ p.support.toFinset ⊆ (complComp G p u).erase u := by
    intro z hz
    have hzN := (Finset.mem_sdiff.mp hz).1
    have hz_np : z ∉ p.support := fun hm => (Finset.mem_sdiff.mp hz).2 (List.mem_toFinset.mpr hm)
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hzN
    exact Finset.mem_erase.mpr
      ⟨huz.ne.symm, complComp_adj_mem (mem_complComp_self G hu) hz_np huz⟩
  have hcard_out := Finset.card_le_card hsub_out
  rw [Finset.card_erase_of_mem (mem_complComp_self G hu)] at hcard_out
  omega

/-- Universal order-based degree triple bound for any longest path `p` and outside vertex `u`:
`deg(a) + deg(b) + deg(u) ≤ |V(G)| - 2 + |N(a) ∩ N(b) ∩ N(u)|`. -/
theorem deg_triple_le_card_sub_two_add_common
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    G.degree a + G.degree b + G.degree u ≤
      Fintype.card α - 2 +
        (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset u).card := by
  classical
  have h1 := deg_triple_le_length_add_complComp_add_common h hmax hp hlen hu
  have hdisj : Disjoint (complComp G p u) p.support.toFinset := by
    rw [Finset.disjoint_left]
    intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hsum_le : (complComp G p u).card + p.support.toFinset.card ≤ Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hp_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hH_pos : 1 ≤ (complComp G p u).card := Finset.card_pos.mpr ⟨u, mem_complComp_self G hu⟩
  omega

/-- **Flandrin–Jung–Li Traceability Theorem**: If `G` is a nontrivial connected graph in which
every independent triple `{x, y, z}` satisfies
`|V(G)| - 1 + |N(x) ∩ N(y) ∩ N(z)| ≤ deg(x) + deg(y) + deg(z)`, then `G` is traceable. -/
theorem traceable_of_flandr_jung_li [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hfjl : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z →
      ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      Fintype.card α - 1 +
        (G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z).card ≤
        G.degree x + G.degree y + G.degree z) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨L, hmax, a, b, p, hp, hlen⟩ := longestPath_exists_max_len G
  by_cases hall : ∀ w : α, w ∈ p.support
  · exact ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp hall⟩
  · exfalso
    push Not at hall
    obtain ⟨u, hu⟩ := hall
    have hua : u ≠ a := fun heq => hu (heq ▸ p.start_mem_support)
    have hub : u ≠ b := fun heq => hu (heq ▸ p.end_mem_support)
    have hL_pos : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      have hp0 : p.length = 0 := hlen.trans hL0
      have hva_pos : 0 < G.degree a := h.preconnected.degree_pos_of_nontrivial a
      have hva_card : 0 < (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hva_pos
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hva_card
      have hva : G.Adj a v := (G.mem_neighborFinset a v).mp hv_mem
      have hv_np : v ∉ p.support := by
        intro hm
        obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm
        have hk0 : k = 0 := by omega
        subst hk0
        rw [Walk.getVert_zero] at hk_eq
        exact hva.ne hk_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv_np hva.symm
    have hab : a ≠ b := fun heq => by
      have h0L := getVert_inj_of_isPath hp (Nat.zero_le _) le_rfl
        (by rw [Walk.getVert_zero, Walk.getVert_length, heq])
      omega
    have hn_ua : ¬ G.Adj u a := longestPath_not_adj_start_of_not_mem hmax hp hlen hu
    have hn_ub : ¬ G.Adj u b := longestPath_not_adj_end_of_not_mem hmax hp hlen hu
    have hn_ab : ¬ G.Adj a b := (longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hu).1
    have h3 : 3 ≤ Fintype.card α := by
      have hsub : ({a, b, u} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hua.symm]),
        Finset.card_pair hub.symm, Finset.card_univ] at hc
      exact hc
    have hlow := hfjl a b u hab hua.symm hub.symm hn_ab
      (fun h => hn_ua h.symm) (fun h => hn_ub h.symm)
    have hhigh := deg_triple_le_card_sub_two_add_common h hmax hp hlen hu
    omega

/-! ## Section 2: Universal Branch 1 Multi-Step & Stride-2 Exclusions -/

omit [Fintype α] [DecidableEq α] in
/-- Multi-step longest-path endpoint exclusion: if a path `q : G.Walk u v` disjoint from `p`
attaches `u ~ p_i`, then for any `1 ≤ t ≤ q.length + 1` with `i + t ≤ L`, `a` cannot be adjacent
to `p_{i + t}`. -/
theorem not_adj_start_add_of_disjoint_path
    {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i t : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ q.length + 1) (hit : i + t ≤ L)
    (hui : G.Adj u (p.getVert i)) :
    ¬ G.Adj a (p.getVert (i + t)) := by
  intro ha
  have ha0 : G.Adj (p.getVert 0) (p.getVert (i + t)) := by rw [Walk.getVert_zero]; exact ha
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + t ≤ p.length by omega) le_rfl
  have hp0_nmem_p₂ : p.getVert 0 ∉ p₂.support := by
    intro hm
    obtain ⟨m, hm_low, hm_high, hm_eq⟩ := (hp₂_supp _).mp hm
    have hinj := getVert_inj_of_isPath hp (Nat.zero_le _) hm_high hm_eq.symm
    omega
  let s₁ : G.Walk (p.getVert 0) (p.getVert p.length) := Walk.cons ha0 p₂
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₂ hp0_nmem_p₂
  have hdisj₁ : ∀ x ∈ p₁.reverse.support, x ∈ s₁.support → x = p.getVert 0 := by
    intro x hx₁ hxs₁
    have hx₁' : x ∈ p₁.support := by simpa using hx₁
    obtain ⟨m₁, _, hm₁_high, hm₁_eq⟩ := (hp₁_supp x).mp hx₁'
    rw [Walk.support_cons, List.mem_cons] at hxs₁
    rcases hxs₁ with heq | hx₂
    · exact heq
    · obtain ⟨m₂, hm₂_low, hm₂_high, hm₂_eq⟩ := (hp₂_supp x).mp hx₂
      have := getVert_inj_of_isPath hp (by omega : m₁ ≤ p.length) hm₂_high (hm₁_eq.trans hm₂_eq.symm)
      omega
  obtain ⟨hs₂, hs₂_supp⟩ := append_isPath_of_disjoint hp₁.reverse hs₁ hdisj₁
  let s₂ := p₁.reverse.append s₁
  have hs₂_sub_p : ∀ x ∈ s₂.support, x ∈ p.support := by
    intro x hx
    rw [hs₂_supp] at hx
    rcases hx with hx₁ | hxs₁
    · have hx₁' : x ∈ p₁.support := by simpa using hx₁
      obtain ⟨m₁, _, hm₁_high, hm₁_eq⟩ := (hp₁_supp x).mp hx₁'
      exact hm₁_eq ▸ getVert_mem_supp_of_bounds (by omega)
    · rw [Walk.support_cons, List.mem_cons] at hxs₁
      rcases hxs₁ with rfl | hx₂
      · exact getVert_mem_supp_of_bounds (Nat.zero_le _)
      · obtain ⟨m₂, _, hm₂_high, hm₂_eq⟩ := (hp₂_supp x).mp hx₂
        exact hm₂_eq ▸ getVert_mem_supp_of_bounds hm₂_high
  have hu_nmem_s₂ : u ∉ s₂.support := fun hm =>
    hq_disj u q.start_mem_support (hs₂_sub_p u hm)
  let s₃ : G.Walk u (p.getVert p.length) := Walk.cons hui s₂
  have hs₃ : s₃.IsPath := Walk.IsPath.cons hs₂ hu_nmem_s₂
  have hdisj_qs : ∀ x ∈ q.reverse.support, x ∈ s₃.support → x = u := by
    intro x hxq hxs₃
    have hxq' : x ∈ q.support := by simpa using hxq
    rw [Walk.support_cons, List.mem_cons] at hxs₃
    rcases hxs₃ with heq | hxs₂
    · exact heq
    · exact absurd (hs₂_sub_p x hxs₂) (hq_disj x hxq')
  obtain ⟨hr, _⟩ := append_isPath_of_disjoint hq.reverse hs₃ hdisj_qs
  let r := q.reverse.append s₃
  have hr_len : r.length = q.length + 1 + i + 1 + (L - (i + t)) := by
    simp only [r, Walk.length_append, Walk.length_reverse, s₃, s₂, s₁, Walk.length_cons,
      hp₁_len, hp₂_len, hlen]
    omega
  have hle := hmax v (p.getVert p.length) r hr
  omega

omit [Fintype α] [DecidableEq α] in
/-- Symmetric multi-step longest-path endpoint exclusion: if a path `q : G.Walk u v` disjoint
from `p` attaches `u ~ p_i`, then for any `1 ≤ t ≤ q.length + 1` with `t ≤ i ≤ L`, `b` cannot be
adjacent to `p_{i - t}`. -/
theorem not_adj_end_sub_of_disjoint_path
    {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i t : ℕ} (ht1 : 1 ≤ t) (htq : t ≤ q.length + 1) (hti : t ≤ i) (hiL : i ≤ L)
    (hui : G.Adj u (p.getVert i)) :
    ¬ G.Adj b (p.getVert (i - t)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hdisj_rev : ∀ z ∈ q.support, z ∉ p.reverse.support := fun z hz hzp =>
    hq_disj z hz (by simpa using hzp)
  have hget1 : p.reverse.getVert (L - i) = p.getVert i := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget2 : p.reverse.getVert ((L - i) + t) = p.getVert (i - t) := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  rw [← hget2]
  exact not_adj_start_add_of_disjoint_path hmax hp_rev hlen_rev hq hdisj_rev ht1 htq
    (by omega : (L - i) + t ≤ L) (hget1 ▸ hui)

omit [Fintype α] [DecidableEq α] in
private lemma not_cycle_cross_stride_two_of_lt_disjoint_edge
    {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) (hv : v ∉ p.support) (huv : G.Adj u v)
    {r i : ℕ} (hir : i < r) (hr : r + 2 ≤ L)
    (hui : G.Adj u (p.getVert i))
    (ha : G.Adj a (p.getVert (r + 2))) (hb : G.Adj b (p.getVert r)) : False := by
  obtain ⟨w_r, hw_r, hw_r_len, hw_r_sub⟩ := walk_subpath_stride_two_lt hp hlen hir hr ha hb
  have hu_nr : u ∉ w_r.support := fun hm => hu (hw_r_sub u hm)
  let s : G.Walk u (p.getVert (i + 1)) := Walk.cons hui w_r
  have hs : s.IsPath := Walk.IsPath.cons hw_r hu_nr
  have hv_ns : v ∉ s.support := by
    intro hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact huv.ne rfl
    · exact hv (hw_r_sub v hm')
  let q : G.Walk v (p.getVert (i + 1)) := Walk.cons huv.symm s
  have hq : q.IsPath := Walk.IsPath.cons hs hv_ns
  have hq_len : q.length = L + 1 := by
    simp only [q, s, Walk.length_cons, hw_r_len]
    omega
  have hle := hmax v (p.getVert (i + 1)) q hq
  omega

/-- **Universal Branch 1 Stride-2 Cycle-Cross Exclusion**:
If a complement component `H = complComp G p w₀` has `2 ≤ |H|` and `2 ≤ |attachSet G p H|`,
then no stride-2 cycle-cross `a ~ p_{r+2}` and `b ~ p_r` can occur on `p`. -/
theorem not_cycle_cross_stride_two_of_complComp_card_ge_two
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (_hw₀ : w₀ ∉ p.support)
    (hH2 : 2 ≤ (complComp G p w₀).card)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    {r : ℕ} (hr : r + 2 ≤ L) :
    ¬ (G.Adj a (p.getVert (r + 2)) ∧ G.Adj b (p.getVert r)) := by
  classical
  rintro ⟨ha, hb⟩
  let H := complComp G p w₀
  let A := attachSet G p H
  obtain ⟨x, hxA, hx_ne⟩ := Finset.exists_mem_ne (by dsimp only [A, H]; omega : 1 < A.card)
    (p.getVert (r + 1))
  obtain ⟨hx_supp, u, huH, hux⟩ := mem_attachSet.mp hxA
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
  have hui : G.Adj u (p.getVert i) := hi_eq ▸ hux
  have hi_ne : i ≠ r + 1 := fun h => hx_ne (hi_eq.symm.trans (congrArg p.getVert h))
  obtain ⟨v', hv'H, hv'_ne⟩ := Finset.exists_mem_ne (by dsimp only [H]; omega : 1 < H.card) u
  obtain ⟨q₀, hq₀_path, hq₀_disj⟩ := exists_disjoint_path_of_mem_complComp huH hv'H
  obtain ⟨v, huv, hv_supp⟩ : ∃ v : α, G.Adj u v ∧ v ∉ p.support := by
    cases q₀ with
    | nil => exact absurd rfl hv'_ne.symm
    | @cons _ v _ huv q₁ =>
        exact ⟨v, huv, hq₀_disj v (List.mem_cons_of_mem u q₁.start_mem_support)⟩
  have hu_supp : u ∉ p.support := complComp_disjoint_support huH
  let q_uv : G.Walk u v := Walk.cons huv .nil
  have hq_uv_path : q_uv.IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (fun hm => huv.ne (by simpa using hm))
  have hq_uv_disj : ∀ z ∈ q_uv.support, z ∉ p.support := by
    intro z hz
    rcases (by simpa [q_uv] using hz : z = u ∨ z = v) with rfl | rfl
    · exact hu_supp
    · exact hv_supp
  have hq_uv_len : q_uv.length = 1 := rfl
  have hsplit : i < r ∨ i = r ∨ i = r + 2 ∨ r + 2 < i := by omega
  rcases hsplit with hir | rfl | rfl | hri
  · exact not_cycle_cross_stride_two_of_lt_disjoint_edge hmax hp hlen hu_supp hv_supp huv
      hir hr hui ha hb
  · exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_uv_path hq_uv_disj
      (by omega : 1 ≤ 2) (by omega : 2 ≤ q_uv.length + 1) hr hui ha
  · exact not_adj_end_sub_of_disjoint_path hmax hp hlen hq_uv_path hq_uv_disj
      (by omega : 1 ≤ 2) (by omega : 2 ≤ q_uv.length + 1) (by omega : 2 ≤ r + 2)
      (by omega : r + 2 ≤ L) hui (by simpa using hb)
  · have hp_rev : p.reverse.IsPath := hp.reverse
    have hlen_rev : p.reverse.length = L := by simp [hlen]
    have hu_rev : u ∉ p.reverse.support := by simpa using hu_supp
    have hv_rev : v ∉ p.reverse.support := by simpa using hv_supp
    let r' := L - (r + 2)
    let i' := L - i
    have hir' : i' < r' := by omega
    have hr' : r' + 2 ≤ L := by omega
    have hget_i' : p.reverse.getVert i' = p.getVert i := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    have hget_r' : p.reverse.getVert r' = p.getVert (r + 2) := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    have hget_r'2 : p.reverse.getVert (r' + 2) = p.getVert r := by
      rw [Walk.getVert_reverse, hlen]; congr 1; omega
    exact not_cycle_cross_stride_two_of_lt_disjoint_edge hmax hp_rev hlen_rev hu_rev hv_rev huv
      hir' hr' (hget_i' ▸ hui) (hget_r'2 ▸ hb) (hget_r' ▸ ha)

/-! ## Section 3: Universal Branch 2 Stride-2 Exclusions & Tight-Saturation Bound -/

omit [DecidableEq α] in
/-- **Universal-Missed Stride-2 Cycle-Cross Exclusion**: if `w` misses every path of maximum
length `L`, has all its neighbors on `p`, and `deg(w) ≥ 2`, then no stride-2 cycle-cross
`a ~ p_{k+2}` and `b ~ p_k` can occur on `p`. -/
theorem not_cycle_cross_stride_two_of_universal_missed
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (_hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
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
      have hv_supp : v ∈ p.support := hw_nbrs v hwv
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
  · obtain ⟨r, hr, hr_len, hr_sub⟩ := walk_subpath_stride_two_lt hp hlen hik hk ha hb
    have hw_nr : w ∉ r.support := fun hm => hw (hr_sub w hm)
    let q : G.Walk w (p.getVert (i + 1)) := Walk.cons hwi r
    have hq : q.IsPath := Walk.IsPath.cons hr hw_nr
    have hq_len : q.length = L := by simp only [q, Walk.length_cons, hr_len]; omega
    exact hw_all w (p.getVert (i + 1)) q hq hq_len (Walk.start_mem_support q)
  · exact not_adj_start_add_two_of_universal_missed hp hlen hw hw_all hk hwi ha
  · exact not_adj_end_sub_two_of_universal_missed hp hlen hw hw_all (by omega) (by omega) hwi
      (by simpa using hb)
  · have hp_rev : p.reverse.IsPath := hp.reverse
    have hlen_rev : p.reverse.length = L := by simp [hlen]
    have hw_rev : w ∉ p.reverse.support := by simpa using hw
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
    obtain ⟨r, hr, hr_len, hr_sub⟩ := walk_subpath_stride_two_lt hp_rev hlen_rev hik' hk'
      (hget_k'2 ▸ hb) (hget_k' ▸ ha)
    have hw_nr : w ∉ r.support := fun hm => hw_rev (hr_sub w hm)
    let q : G.Walk w (p.reverse.getVert (i' + 1)) := Walk.cons (hget_i' ▸ hwi) r
    have hq : q.IsPath := Walk.IsPath.cons hr hw_nr
    have hq_len : q.length = L := by simp only [q, Walk.length_cons, hr_len]; omega
    exact hw_all w (p.reverse.getVert (i' + 1)) q hq hq_len (Walk.start_mem_support q)

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L`, `w ~ p_i`, and `w ~ p_j` with `i < j`,
`j + 2 ≤ L`, then `p_{i+1}` cannot be adjacent to `p_{j+2}`. -/
theorem not_adj_succ_add_two_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    {i j : ℕ} (hij : i < j) (hj : j + 2 ≤ L)
    (hwi : G.Adj w (p.getVert i)) (hwj : G.Adj w (p.getVert j)) :
    ¬ G.Adj (p.getVert (i + 1)) (p.getVert (j + 2)) := by
  intro hadj
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 1 ≤ j by omega) (by omega : j ≤ p.length)
  obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath hp (show j + 2 ≤ p.length by omega) le_rfl
  have hpi1_nmem_p₃ : p.getVert (i + 1) ∉ p₃.support := by
    intro hm
    obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hm
    have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) ht₃_high ht₃_eq.symm
    omega
  let s₁ : G.Walk (p.getVert (i + 1)) (p.getVert p.length) := Walk.cons hadj p₃
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₃ hpi1_nmem_p₃
  have hdisj₂₁ : ∀ x ∈ p₂.reverse.support, x ∈ s₁.support → x = p.getVert (i + 1) := by
    intro x hx₂ hxs₁
    have hx₂' : x ∈ p₂.support := by simpa using hx₂
    obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
    rw [Walk.support_cons, List.mem_cons] at hxs₁
    rcases hxs₁ with heq | hx₃
    · exact heq
    · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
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
        obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp _).mp hx₂'
        have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) (by omega : i ≤ p.length) ht₂_eq
        omega
      · rw [Walk.support_cons, List.mem_cons] at hxs₁
        rcases hxs₁ with heq1 | hx₃
        · have := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (by omega : i ≤ p.length) heq1.symm
          omega
        · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hx₃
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
          obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht₁_eq.trans ht₂_eq.symm)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hxs₁
          rcases hxs₁ with heq1 | hx₃
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : i + 1 ≤ p.length)
              (ht₁_eq.trans heq1)
            omega
          · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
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
  exact hw_all (p.getVert 0) (p.getVert p.length) q hq hq_len hw_q

omit [Fintype α] [DecidableEq α] in
/-- If `w` misses every path of maximum length `L`, `w ~ p_i`, and `w ~ p_j` with `i + 3 ≤ j`,
`j + 2 ≤ L`, then `p_{i+2}` cannot be adjacent to `p_{j+1}`. -/
theorem not_adj_add_two_succ_of_universal_missed
    {G : SimpleGraph α} {L : ℕ}
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    {i j : ℕ} (hij : i + 3 ≤ j) (hj : j + 2 ≤ L)
    (hwi : G.Adj w (p.getVert i)) (hwj : G.Adj w (p.getVert j)) :
    ¬ G.Adj (p.getVert (i + 2)) (p.getVert (j + 1)) := by
  intro hadj
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath hp (Nat.zero_le i) (by omega : i ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath hp (show i + 2 ≤ j by omega) (by omega : j ≤ p.length)
  obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath hp (show j + 1 ≤ p.length by omega) le_rfl
  have hpi2_nmem_p₃ : p.getVert (i + 2) ∉ p₃.support := by
    intro hm
    obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hm
    have := getVert_inj_of_isPath hp (by omega : i + 2 ≤ p.length) ht₃_high ht₃_eq.symm
    omega
  let s₁ : G.Walk (p.getVert (i + 2)) (p.getVert p.length) := Walk.cons hadj p₃
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₃ hpi2_nmem_p₃
  have hdisj₂₁ : ∀ x ∈ p₂.reverse.support, x ∈ s₁.support → x = p.getVert (i + 2) := by
    intro x hx₂ hxs₁
    have hx₂' : x ∈ p₂.support := by simpa using hx₂
    obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
    rw [Walk.support_cons, List.mem_cons] at hxs₁
    rcases hxs₁ with heq | hx₃
    · exact heq
    · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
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
      · exact hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 2 ≤ p.length))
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
        obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp _).mp hx₂'
        have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) (by omega : i ≤ p.length) ht₂_eq
        omega
      · rw [Walk.support_cons, List.mem_cons] at hxs₁
        rcases hxs₁ with heq2 | hx₃
        · have := getVert_inj_of_isPath hp (by omega : i + 2 ≤ p.length) (by omega : i ≤ p.length) heq2.symm
          omega
        · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp _).mp hx₃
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
          obtain ⟨t₂, _, ht₂_high, ht₂_eq⟩ := (hp₂_supp x).mp hx₂'
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht₁_eq.trans ht₂_eq.symm)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hxs₁
          rcases hxs₁ with heq2 | hx₃
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : i + 2 ≤ p.length)
              (ht₁_eq.trans heq2)
            omega
          · obtain ⟨t₃, _, ht₃_high, ht₃_eq⟩ := (hp₃_supp x).mp hx₃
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
  exact hw_all (p.getVert 0) (p.getVert p.length) q hq hq_len hw_q

/-- **All-`σ` Tight-Singleton Saturation Bound (Without `V(G) = V(P) ∪ {w}`)**:
If a universally-missed vertex `w` with all neighbors on `p` satisfies `2 * deg(w) = σ(G)` and
both endpoints `a, b` of `p` have degree `≥ σ(G)`, then:
1. `3 * σ(G) ≤ L`,
2. `3 * σ(G) + 2 ≤ |V(G)|`, and
3. no vertex lies at distance `4` or `6` from `w` (`L_4(w) = L_6(w) = ∅`). -/
theorem longestPath_length_ge_three_sigma_of_two_mul_deg_eq_sigma_of_universal_missed [Nontrivial α]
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
    3 * secondSmallestDegree G ≤ L ∧
      3 * secondSmallestDegree G + 2 ≤ Fintype.card α ∧
      ∀ v : α, G.dist w v ≠ 4 ∧ G.dist w v ≠ 6 := by
  classical
  let σ := secondSmallestDegree G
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
      intro h0; subst h0
      rw [Walk.getVert_zero] at hwi
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hwi
    have hi1 : i ≠ 1 := by
      intro h1; subst h1
      exact not_adj_one_of_universal_missed hp hlen hw hw_all (by omega) hwi
    have hiL : i ≠ L := by
      intro hL; subst hL
      rw [← hlen, Walk.getVert_length] at hwi
      exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwi
    have hiL1 : i ≠ L - 1 := by
      intro hL1; rw [hL1] at hwi
      exact not_adj_pred_length_of_universal_missed hp hlen hw hw_all (by omega) hwi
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
        exact not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbi.2 hwi (heq ▸ hwj)
      exact Or.inl (by omega)
    · have hne1 : i ≠ j + 1 := by
        intro heq
        exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : j < p.length) hwj
          (heq ▸ hwi)
      have hne2 : i ≠ j + 2 := by
        intro heq
        exact not_adj_stride_two_of_universal_missed hp hlen hw hw_all hbj.2 hwj (heq ▸ hwi)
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
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (heq1.trans heq2.symm)
    have hne : i ≠ j := by omega
    rcases hI_gap i hi j hj hne with h1 | h2 <;> omega
  have hM₁_sub : M₁ ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hbi := hI_bounds i hi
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
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hv_ne : p.getVert (i + 1) ≠ w := fun heq =>
      hw (heq ▸ getVert_mem_supp_of_bounds (by omega : i + 1 ≤ p.length))
    have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : i < p.length) hwi
    exact mem_secondNeighbors.mpr
      ⟨hv_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (i := i) (by omega)⟩
  have hM_sub_N2 : M₁ ∪ M₂ ⊆ secondNeighbors G w := Finset.union_subset hM₁_sub hM₂_sub
  have hM_sub_E : M₁ ∪ M₂ ⊆ posEvenDist G w :=
    hM_sub_N2.trans (secondNeighbors_subset_posEvenDist h w)
  have hM_card : (M₁ ∪ M₂).card = σ := by
    rw [Finset.card_union_of_disjoint hM_disj, hM₁_card, hM₂_card, hI_card]
    dsimp only [σ]; omega
  have hM_eq_E : M₁ ∪ M₂ = posEvenDist G w := by
    refine Finset.eq_of_subset_of_card_le hM_sub_E ?_
    rw [hM_card]
    exact card_posEvenDist_le_sigma G hσ w
  have hdist_ne_4_6 : ∀ v : α, G.dist w v ≠ 4 ∧ G.dist w v ≠ 6 := by
    intro v
    have hmem_of_even : ∀ d : ℕ, d = 4 ∨ d = 6 → G.dist w v = d → False := by
      intro d hd hdv
      have hv_ne : v ≠ w := by
        intro heq; subst heq
        simp only [SimpleGraph.dist_self] at hdv
        rcases hd with h4 | h6 <;> omega
      have hv_ev : Even (G.dist w v) := by
        rcases hd with h4 | h6
        · exact hdv ▸ h4 ▸ ⟨2, rfl⟩
        · exact hdv ▸ h6 ▸ ⟨3, rfl⟩
      have hv_E : v ∈ posEvenDist G w := mem_posEvenDist.mpr ⟨hv_ne, hv_ev⟩
      rw [← hM_eq_E] at hv_E
      have hd2 := dist_eq_two_of_mem_secondNeighbors h (hM_sub_N2 hv_E)
      rcases hd with h4 | h6 <;> omega
    exact ⟨fun h4 => hmem_of_even 4 (Or.inl rfl) h4, fun h6 => hmem_of_even 6 (Or.inr rfl) h6⟩
  have ha_nM : a ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hI_bounds i hi
      have heq0 : p.getVert (i - 1) = p.getVert 0 := heq.trans (Walk.getVert_zero p).symm
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) heq0
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hI_bounds i hi
      have heq0 : p.getVert (i + 1) = p.getVert 0 := heq.trans (Walk.getVert_zero p).symm
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) heq0
      omega
  have hb_nM : b ∉ M₁ ∪ M₂ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm1
      have hbi := hI_bounds i hi
      have heqL : p.getVert (i - 1) = p.getVert p.length := heq.trans (Walk.getVert_length p).symm
      have := getVert_inj_of_isPath hp (by omega) le_rfl heqL
      omega
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm2
      have hbi := hI_bounds i hi
      have heqL : p.getVert (i + 1) = p.getVert p.length := heq.trans (Walk.getVert_length p).symm
      have := getVert_inj_of_isPath hp (by omega) le_rfl heqL
      omega
  have ha_nE : a ∉ posEvenDist G w := hM_eq_E ▸ ha_nM
  have hb_nE : b ∉ posEvenDist G w := hM_eq_E ▸ hb_nM
  have ha_nadj_I : ∀ i ∈ I, ¬ G.Adj a (p.getVert i) := by
    intro i hi hai
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have haw : a ≠ w := fun heq => hw (heq ▸ p.start_mem_support)
    have hnwa : ¬ G.Adj w a := longestPath_not_adj_start_of_not_mem hmax hp hlen hw
    have haN2 : a ∈ secondNeighbors G w :=
      mem_secondNeighbors.mpr ⟨haw, hnwa, p.getVert i, hwi, hai.symm⟩
    exact ha_nE (secondNeighbors_subset_posEvenDist h w haN2)
  have hb_nadj_I : ∀ i ∈ I, ¬ G.Adj b (p.getVert i) := by
    intro i hi hbi_adj
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hbw : b ≠ w := fun heq => hw (heq ▸ p.end_mem_support)
    have hnwb : ¬ G.Adj w b := longestPath_not_adj_end_of_not_mem hmax hp hlen hw
    have hbN2 : b ∈ secondNeighbors G w :=
      mem_secondNeighbors.mpr ⟨hbw, hnwb, p.getVert i, hwi, hbi_adj.symm⟩
    exact hb_nE (secondNeighbors_subset_posEvenDist h w hbN2)
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hw
  let S_a : Finset ℕ := (Finset.range L).filter fun j => G.Adj a (p.getVert (j + 1))
  let S_b : Finset ℕ := (Finset.range L).filter fun j => G.Adj b (p.getVert j)
  have hSa_card : S_a.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => p.getVert (j + 1)) ?_ ?_ ?_
    · intro j hj
      exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        have hq : (Walk.cons hax.symm p).IsPath := Walk.IsPath.cons hp hnx
        have hle := hmax x b (Walk.cons hax.symm p) hq
        simp only [Walk.length_cons, hlen] at hle
        omega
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
    · intro j hj
      exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hj).2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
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
  have hSaSb_disj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
    exact hnc.2 j hj_lt ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
  let I_pred := I.image (· - 1)
  have hIpred_card : I_pred.card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hI_bounds i hi
    have hbj := hI_bounds j hj
    dsimp only at heq
    omega
  have hIpred_disj_I : Disjoint I_pred I := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk1
    have hbi := hI_bounds i hi
    have hne : i ≠ i - 1 := by omega
    rcases hI_gap i hi (i - 1) hk2 hne with h1 | h2 <;> omega
  have hI_range : I ⊆ Finset.range L := fun i hi =>
    Finset.mem_range.mpr (by have := hI_bounds i hi; omega)
  have hIpred_range : I_pred ⊆ Finset.range L := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have := hI_bounds i hi
    exact Finset.mem_range.mpr (by omega)
  have hI_disj_ab : Disjoint I (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : i < p.length)
        hwi (Finset.mem_filter.mp hSa).2
    · exact hb_nadj_I i hi (Finset.mem_filter.mp hSb).2
  have hIpred_disj_ab : Disjoint I_pred (S_a ∪ S_b) := by
    rw [Finset.disjoint_left]
    intro k hk hmem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hbi := hI_bounds i hi
    have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hmem with hSa | hSb
    · have hadj := (Finset.mem_filter.mp hSa).2
      rw [show i - 1 + 1 = i by omega] at hadj
      exact ha_nadj_I i hi hadj
    · exact longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by omega : 1 ≤ i)
        (by omega : i ≤ p.length) hwi (Finset.mem_filter.mp hSb).2
  have htot_sub : I_pred ∪ I ∪ (S_a ∪ S_b) ⊆ Finset.range L :=
    Finset.union_subset (Finset.union_subset hIpred_range hI_range)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have htot_disj : Disjoint (I_pred ∪ I) (S_a ∪ S_b) :=
    Finset.disjoint_union_left.mpr ⟨hIpred_disj_ab, hI_disj_ab⟩
  have hc_L := Finset.card_le_card htot_sub
  rw [Finset.card_union_of_disjoint htot_disj,
    Finset.card_union_of_disjoint hIpred_disj_I,
    Finset.card_union_of_disjoint hSaSb_disj,
    hIpred_card, hI_card, hSa_card, hSb_card, Finset.card_range] at hc_L
  have hL_ge : 3 * σ ≤ L := by dsimp only [σ] at *; omega
  have hcard_p : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hw_nmem_fin : w ∉ p.support.toFinset := fun hm => hw (List.mem_toFinset.mp hm)
  have hc_card : (insert w p.support.toFinset).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hw_nmem_fin, hcard_p] at hc_card
  exact ⟨hL_ge, by omega, hdist_ne_4_6⟩

/-! ## Section 4: Unified Master Stride-2 Cycle-Cross Theorem -/

/-- **Unified Master Stride-2 Cycle-Cross Theorem**:
Every nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 4` admits a longest
path `p` of maximum length `L` missing at least one vertex, with non-adjacent endpoints and
neither stride-1 nor stride-2 cycle-crosses. -/
theorem not_cycle_cross_stride_two_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = Fintype.card α) :
    ∃ L : ℕ, ∃ a b : α, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = L ∧
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) ∧
      (∃ u : α, u ∉ p.support) ∧
      ¬ G.Adj a b ∧
      (∀ k < L, ¬ (G.Adj a (p.getVert (k + 1)) ∧ G.Adj b (p.getVert k))) ∧
      (∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k))) := by
  classical
  obtain ⟨L, hmax, hexL, hbranch⟩ := longestPath_dichotomy_of_not_traceable G h h2c hσ hσ4 hnt
  rcases hbranch with ⟨a, b, p, hp, hlen, ⟨u, hu⟩, hcomp⟩ | ⟨w, _, _, _, hall⟩
  · obtain ⟨hH3, _, hA3⟩ := hcomp u hu
    have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hu
    have hnc2 : ∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)) :=
      fun k hk => not_cycle_cross_stride_two_of_complComp_card_ge_two hmax hp hlen hu
        (by omega) (by omega) hk
    exact ⟨L, a, b, p, hp, hlen, hmax, ⟨u, hu⟩, hnc.1, hnc.2, hnc2⟩
  · obtain ⟨a, b, p, hp, hlen⟩ := hexL
    obtain ⟨hw, hw_nbrs, _⟩ := hall a b p hp hlen
    have hcard3 : 3 ≤ Fintype.card α := by
      by_contra hlt3
      have hle2 : Fintype.card α ≤ 2 := by omega
      have hdeg_le : G.degree a ≤ 1 := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := fun z hz =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a z).mp hz).ne.symm, Finset.mem_univ z⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hc
        have hpos : 0 < Fintype.card α := Fintype.card_pos
        omega
      have hdeg_lt : G.degree a < secondSmallestDegree G := by omega
      have hdeg_w_lt : G.degree w < secondSmallestDegree G := by omega
      have hwa : w ≠ a := fun heq => hw (heq ▸ p.start_mem_support)
      have hsub : ({w, a} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_w_lt⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_lt⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hwa] at hc
      omega
    have hdw : 2 ≤ G.degree w := minDeg_ge_two_of_twoConn G h h2c hcard3 w
    have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross h hmax hp hlen hw
    have hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support :=
      fun a' b' q hq hq_len => (hall a' b' q hq hq_len).1
    have hnc2 : ∀ k, k + 2 ≤ L → ¬ (G.Adj a (p.getVert (k + 2)) ∧ G.Adj b (p.getVert k)) :=
      fun k hk => not_cycle_cross_stride_two_of_universal_missed hmax hp hlen hw hw_nbrs hw_all hdw hk
    exact ⟨L, a, b, p, hp, hlen, hmax, ⟨w, hw⟩, hnc.1, hnc.2, hnc2⟩

end LongestPathBounds

end Wowii189
