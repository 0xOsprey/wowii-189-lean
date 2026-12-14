module

public import Wowii189.LayerBounds
public import Wowii189.DegTwoOrder

/-!
# Complete Resolution of WOWII Conjecture 189 for `σ(G) = 4`

Closes 100% of connected finite simple graphs satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ with $\sigma(G) = 4$:

1. **Universal Longest-Path Gap & Cover Lemmas (Section 1)**:
   - `longestPath_index_ge_pathLen_add_one` and `longestPath_index_add_pathLen_add_one_le`:
     a vertex $u \notin V(P)$ starting a path of length $k$ inside $V \setminus V(P)$ cannot
     attach within distance $k$ of either endpoint of a longest path $P$.
   - `longestPath_gap_ge_pathLen_add_two`: vertices $u_1, u_2 \notin V(P)$ joined by a path of
     length $k$ in $V \setminus V(P)$ have attachment gap $\ge k + 2$ along $P$.
   - `exists_complComp_path_len_two` and `card_path_ge_ten_of_complComp_card_ge_three`:
     any $2$-connected component $H$ of size $\ge 3$ forces $|V(P)| \ge 10$ ($L \ge 9$).
   - `L3_all_path_cover`: full cover of $L_3(u) \cap V(P)$ via $A \cap L_3(u)$,
     $\bigcup_{x \in N_P(u)} N_2(x)$, and $\bigcup_{x \in N_H(u),\, \exists y \in A \cap N_2(u)} N_2(x)$.
2. **Attachment Second-Neighborhood Bound & Length-3 Paths in `H` (Section 2)**:
   - `card_pathN2_of_attach_le` and `exists_complComp_path_len_three_of_degH_ge_three`.
3. **Elimination of `|V(H)| ≥ 4` at `σ(G) = 4` (Section 3)**:
   - `not_complComp_card_ge_four_of_sigma_eq_four`: splits into Case 1 ($\exists u \in H,\, d_P(u) = 2$,
     with Subcases 1a $i_1 + 2 < i_2$ and 1b $i_2 = i_1 + 2$) and Case 2 ($\forall v \in H,\, d_P(v) \le 1$,
     with Subcases 2a $|A_2| = 0$, 2b $|A_2| = 1$, 2c $|A_2| \ge 2$).
4. **Main Theorem at `σ(G) = 4` (Section 4)**:
   - `conjecture189_of_sigma_eq_four`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Universal Longest-Path Index, Gap, Length ≥ 10, and L₃ Cover -/

omit [Fintype α] [DecidableEq α] in
/-- Splitting a path `p : G.Walk a b` at index `i ≤ p.length` into two paths with explicit
vertex-index ranges. -/
private lemma walk_split_at_index {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b), p.IsPath → ∀ {i : ℕ}, i ≤ p.length →
      ∃ (q₁ : G.Walk a (p.getVert i)) (q₂ : G.Walk (p.getVert i) b),
        q₁.IsPath ∧ q₂.IsPath ∧ q₁.length = i ∧ q₂.length = p.length - i ∧
        (∀ z ∈ q₁.support, z ∈ p.support) ∧ (∀ z ∈ q₂.support, z ∈ p.support) ∧
        (∀ z ∈ q₁.support, ∃ j ≤ i, z = p.getVert j) ∧
        (∀ z ∈ q₂.support, ∃ j, i ≤ j ∧ j ≤ p.length ∧ z = p.getVert j)
  | a, _, .nil, hp, i, hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      refine ⟨.nil, .nil, Walk.IsPath.nil, Walk.IsPath.nil, rfl, rfl,
        fun z hz => by simpa using hz, fun z hz => by simpa using hz,
        fun z hz => ⟨0, le_rfl, by simpa using hz⟩,
        fun z hz => ⟨0, le_rfl, le_rfl, by simpa using hz⟩⟩
  | a, b, .cons (v := x) hax p', hp, i, hi => by
      cases i with
      | zero =>
        refine ⟨.nil, .cons hax p', Walk.IsPath.nil, hp, rfl, (Nat.sub_zero _).symm,
          fun z hz => by
            have hz' : z = a := List.mem_singleton.mp hz
            rw [hz']
            exact Walk.start_mem_support _,
          fun z hz => hz,
          fun z hz => ⟨0, le_rfl, List.mem_singleton.mp hz⟩,
          fun z hz => by
            obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
            exact ⟨j, Nat.zero_le _, hj, rfl⟩⟩
      | succ i' =>
        have hi' : i' ≤ p'.length := by simp at hi; omega
        have hp' : p'.IsPath := hp.of_cons
        obtain ⟨q₁', q₂, hq₁', hq₂, hlen₁, hlen₂, hsub₁, hsub₂, hidx₁, hidx₂⟩ :=
          walk_split_at_index p' hp' hi'
        have ha_nmem : a ∉ p'.support := by
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hq₁_path : (Walk.cons hax q₁').IsPath := by
          rw [Walk.cons_isPath_iff]
          exact ⟨hq₁', fun ha => ha_nmem (hsub₁ a ha)⟩
        refine ⟨Walk.cons hax q₁', q₂, hq₁_path, hq₂, by simp [hlen₁],
          by simp [hlen₂],
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (hsub₁ z hz'),
          fun z hz => List.mem_cons_of_mem _ (hsub₂ z hz),
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨0, Nat.zero_le _, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := hidx₁ z hz'
              exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩,
          fun z hz => by
            obtain ⟨j, hj1, hj2, rfl⟩ := hidx₂ z hz
            exact ⟨j + 1, Nat.succ_le_succ hj1, by simp [hj2], rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- Appending two paths that meet only at their shared endpoint yields a path. -/
private lemma walk_append_isPath {G : SimpleGraph α} :
    ∀ {x y z : α} (q₁ : G.Walk x y) (q₂ : G.Walk y z),
      q₁.IsPath → q₂.IsPath → (∀ w ∈ q₁.support, w ∈ q₂.support → w = y) →
      (q₁.append q₂).IsPath
  | x, _, z, .nil, q₂, _, hq₂, _ => by simpa using hq₂
  | x, y, z, .cons (v := m) hxm q₁', q₂, hq₁, hq₂, hinter => by
      have hnd := hq₁.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hsub : (q₁'.append q₂).IsPath :=
        walk_append_isPath q₁' q₂ hq₁.of_cons hq₂ fun w hw₁ hw₂ =>
          hinter w (List.mem_cons_of_mem _ hw₁) hw₂
      rw [Walk.cons_append, Walk.cons_isPath_iff]
      refine ⟨hsub, fun hx_app => ?_⟩
      rw [Walk.mem_support_append_iff] at hx_app
      rcases hx_app with hx₁ | hx₂
      · exact hnd.1 hx₁
      · have hxy : x = y := hinter x (Walk.start_mem_support _) hx₂
        exact hnd.1 (hxy ▸ q₁'.end_mem_support)

omit [Fintype α] [DecidableEq α] in
private lemma isPath_edge {G : SimpleGraph α} {u v : α} (huv : G.Adj u v) :
    (Walk.cons huv .nil).IsPath := by
  rw [Walk.cons_isPath_iff]
  exact ⟨Walk.IsPath.nil, by simp [huv.ne]⟩

omit [Fintype α] [DecidableEq α] in
/-- If `u ∉ V(P)` starts a path `q` in `V \ V(P)` and attaches to `p.getVert i`, then
`q.length + 1 ≤ i`. -/
theorem longestPath_index_ge_pathLen_add_one {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (hadj : G.Adj u (p.getVert i)) :
    q.length + 1 ≤ i := by
  obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, _⟩ := walk_split_at_index p hp hi
  have hcons_isPath : (Walk.cons hadj.symm q).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq, fun hmem => hq_disj _ hmem (Walk.getVert_mem_support p i)⟩
  have hfull_isPath : (q₂.reverse.append (Walk.cons hadj.symm q)).IsPath := by
    refine walk_append_isPath q₂.reverse (Walk.cons hadj.symm q) hq₂.reverse hcons_isPath ?_
    intro w hw₁ hw₂
    rw [Walk.support_cons, List.mem_cons] at hw₂
    rcases hw₂ with rfl | hwq
    · rfl
    · have hw_p : w ∈ p.support := hsub₂ w (by simpa using hw₁)
      exact False.elim (hq_disj w hwq hw_p)
  have hle := hmax b v (q₂.reverse.append (Walk.cons hadj.symm q)) hfull_isPath
  have hlen_full : (q₂.reverse.append (Walk.cons hadj.symm q)).length =
      (p.length - i) + (q.length + 1) := by
    simp [Walk.length_append, Walk.length_reverse, hlen₂]
  omega

omit [Fintype α] [DecidableEq α] in
/-- Symmetric endpoint bound: if `u ∉ V(P)` starts a path `q` in `V \ V(P)` and attaches to
`p.getVert i`, then `i + q.length + 1 ≤ p.length`. -/
theorem longestPath_index_add_pathLen_add_one_le {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u v} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (hadj : G.Adj u (p.getVert i)) :
    i + q.length + 1 ≤ p.length := by
  obtain ⟨q₁, _, hq₁, _, hlen₁, _, hsub₁, _, _, _⟩ := walk_split_at_index p hp hi
  have hcons_isPath : (Walk.cons hadj.symm q).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq, fun hmem => hq_disj _ hmem (Walk.getVert_mem_support p i)⟩
  have hfull_isPath : (q₁.append (Walk.cons hadj.symm q)).IsPath := by
    refine walk_append_isPath q₁ (Walk.cons hadj.symm q) hq₁ hcons_isPath ?_
    intro w hw₁ hw₂
    rw [Walk.support_cons, List.mem_cons] at hw₂
    rcases hw₂ with rfl | hwq
    · rfl
    · exact False.elim (hq_disj w hwq (hsub₁ w hw₁))
  have hle := hmax a v (q₁.append (Walk.cons hadj.symm q)) hfull_isPath
  have hlen_full : (q₁.append (Walk.cons hadj.symm q)).length = i + (q.length + 1) := by
    simp [Walk.length_append, hlen₁]
  omega

omit [Fintype α] [DecidableEq α] in
/-- Universal longest-path attachment gap bound: if `u₁, u₂ ∉ V(P)` are joined by a path `q`
in `V \ V(P)` and attach at `p.getVert i₁` and `p.getVert i₂` (`i₁ < i₂`), then
`i₁ + q.length + 2 ≤ i₂`. -/
theorem longestPath_gap_ge_pathLen_add_two {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u₁ u₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u₁ u₂} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ ≤ p.length)
    (h₁ : G.Adj u₁ (p.getVert i₁)) (h₂ : G.Adj u₂ (p.getVert i₂)) :
    i₁ + q.length + 2 ≤ i₂ := by
  have hi₁ : i₁ ≤ p.length := by omega
  obtain ⟨q₁, _, hq₁, _, hlen₁, _, hsub₁, _, hidx₁, _⟩ := walk_split_at_index p hp hi₁
  obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, hidx₂⟩ := walk_split_at_index p hp hi₂
  have htail_isPath : (Walk.cons h₂ q₂).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq₂, fun hmem => hq_disj _ q.end_mem_support (hsub₂ _ hmem)⟩
  have hmid_isPath : (q.append (Walk.cons h₂ q₂)).IsPath := by
    refine walk_append_isPath q (Walk.cons h₂ q₂) hq htail_isPath ?_
    intro w hwq hwt
    rw [Walk.support_cons, List.mem_cons] at hwt
    rcases hwt with rfl | hw₂
    · rfl
    · exact False.elim (hq_disj w hwq (hsub₂ w hw₂))
  have hbridge_isPath : (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂))).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hmid_isPath, fun hmem => ?_⟩
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with hp_q | hp_t
    · exact hq_disj _ hp_q (Walk.getVert_mem_support p i₁)
    · rw [Walk.support_cons, List.mem_cons] at hp_t
      rcases hp_t with hp_u2 | hp_q2
      · exact hq_disj _ q.end_mem_support (hp_u2 ▸ Walk.getVert_mem_support p i₁)
      · obtain ⟨j, hj1, hj2, heq⟩ := hidx₂ _ hp_q2
        have h_inj := getVert_inj_of_isPath hp hi₁ hj2 heq
        omega
  have hfull_isPath : (q₁.append (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂)))).IsPath := by
    refine walk_append_isPath q₁ _ hq₁ hbridge_isPath ?_
    intro w hw₁ hwb
    rw [Walk.support_cons, List.mem_cons] at hwb
    rcases hwb with rfl | hwb'
    · rfl
    · rw [Walk.mem_support_append_iff] at hwb'
      rcases hwb' with hwq | hwt
      · exact False.elim (hq_disj w hwq (hsub₁ w hw₁))
      · rw [Walk.support_cons, List.mem_cons] at hwt
        rcases hwt with hwu2 | hw₂
        · exact False.elim (hq_disj w (hwu2 ▸ q.end_mem_support) (hsub₁ w hw₁))
        · obtain ⟨j₁, hj₁, heq₁⟩ := hidx₁ w hw₁
          obtain ⟨j₂, hj₂a, hj₂b, heq₂⟩ := hidx₂ w hw₂
          have heq' : p.getVert j₁ = p.getVert j₂ := heq₁.symm.trans heq₂
          have hj_eq := getVert_inj_of_isPath hp (by omega) hj₂b heq'
          omega
  have hle := hmax a b _ hfull_isPath
  have hlen_full :
      (q₁.append (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂)))).length =
      i₁ + 1 + q.length + 1 + (p.length - i₂) := by
    simp [Walk.length_append, hlen₁, hlen₂]; omega
  omega

/-- Every component `H = complComp G p w₀` of size `≥ 3` contains a path of length `2`. -/
theorem exists_complComp_path_len_two (G : SimpleGraph α) {a b w₀ : α} {p : G.Walk a b}
    (hw₀ : w₀ ∉ p.support) (hH3 : 3 ≤ (complComp G p w₀).card) :
    ∃ x ∈ complComp G p w₀, ∃ y ∈ complComp G p w₀, ∃ z ∈ complComp G p w₀,
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Adj x y ∧ G.Adj y z := by
  classical
  let H := complComp G p w₀
  have hw₀H : w₀ ∈ H := mem_complComp_self G hw₀
  have hH_er_ge : 2 ≤ (H.erase w₀).card := by
    rw [Finset.card_erase_of_mem hw₀H]
    dsimp only [H] at *
    omega
  obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (by omega : 0 < (H.erase w₀).card)
  have hu_ne : u ≠ w₀ := (Finset.mem_erase.mp hu_er).1
  have huH : u ∈ H := (Finset.mem_erase.mp hu_er).2
  obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw₀H huH
  rcases q with _ | ⟨hw₀x, q'⟩
  · exact absurd rfl hu_ne.symm
  rename_i x
  have hx_mem : x ∈ complComp G p w₀ := complComp_adj_mem hw₀H (hq_disj x (by simp)) hw₀x
  have hxw₀ : x ≠ w₀ := hw₀x.ne.symm
  have hH_er2_pos : 0 < ((H.erase w₀).erase x).card := by
    have hcard1 : (H.erase w₀).card ≥ 2 := hH_er_ge
    by_cases hx_in : x ∈ H.erase w₀
    · rw [Finset.card_erase_of_mem hx_in]; omega
    · exact absurd (Finset.mem_erase.mpr ⟨hxw₀, hx_mem⟩) hx_in
  obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hH_er2_pos
  have hvx : v ≠ x := (Finset.mem_erase.mp hv_er).1
  have hvw₀ : v ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_er).2).1
  have hvH : v ∈ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_er).2).2
  obtain ⟨r, hr_path, hr_disj⟩ := exists_disjoint_path_of_mem_complComp hw₀H hvH
  rcases r with _ | ⟨hw₀y, r'⟩
  · exact absurd rfl hvw₀.symm
  rcases r' with _ | ⟨hyz, r''⟩
  · -- `r'` is `.nil`, so `w₀ ~ v` and `x ≠ v` is also a neighbor of `w₀`!
    by_cases hxv : x = v
    · exact absurd hxv hvx.symm
    · exact ⟨x, hx_mem, w₀, hw₀H, v, hvH, hxw₀, hvw₀.symm, hxv, hw₀x.symm, hw₀y⟩
  · rename_i y z
    have hy_mem : y ∈ complComp G p w₀ := complComp_adj_mem hw₀H (hr_disj y (by simp)) hw₀y
    have hyw₀ : y ≠ w₀ := hw₀y.ne.symm
    have hz_mem : z ∈ complComp G p w₀ :=
      complComp_adj_mem hy_mem (hr_disj z (List.mem_cons_of_mem _ (by simp))) hyz
    have hnd := hr_path.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    have hw₀z : w₀ ≠ z := fun heq => hnd.1 (List.mem_cons_of_mem _ (by rw [heq]; simp))
    have hyz_ne : y ≠ z := hyz.ne
    exact ⟨w₀, hw₀H, y, hy_mem, z, hz_mem, hyw₀.symm, hyz_ne, hw₀z, hw₀y, hyz⟩

/-- In a `2`-connected WOWII 189 graph with `|V(H)| ≥ 3`, every vertex `u ∈ H` starts a path of
length `2` inside `H`. -/
lemma exists_path_len_two_from_mem_complComp [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) (hH3 : 3 ≤ (complComp G p w₀).card) (hu : u ∈ complComp G p w₀) :
    ∃ v ∈ complComp G p w₀, ∃ w ∈ complComp G p w₀,
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w := by
  classical
  by_contra hnone
  push Not at hnone
  have hstar : ∀ x ∈ (complComp G p w₀).erase u, ∀ y ∈ (complComp G p w₀).erase u, ¬ G.Adj x y := by
    intro x hx y hy hadj
    obtain ⟨hxu, hxH⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyu, hyH⟩ := Finset.mem_erase.mp hy
    obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hxH
    rcases q with _ | ⟨hux₁, q₁⟩
    · exact absurd rfl hxu
    rename_i x₁
    have hx₁H : x₁ ∈ complComp G p w₀ := complComp_adj_mem hu (hq_disj x₁ (by simp)) hux₁
    rcases q₁ with _ | ⟨hx₁x₂, q₂⟩
    · -- `x₁ = x`, so `u ~ x ~ y`!
      exact hnone x hxH y hyH hxu.symm hadj.ne hyu.symm hux₁ hadj
    · rename_i x₂
      have hx₂H : x₂ ∈ complComp G p w₀ :=
        complComp_adj_mem hx₁H (hq_disj x₂ (List.mem_cons_of_mem _ (by simp))) hx₁x₂
      have hnd := hq_path.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      have hux₂ : u ≠ x₂ := fun heq => hnd.1 (List.mem_cons_of_mem _ (by rw [heq]; simp))
      exact hnone x₁ hx₁H x₂ hx₂H hux₁.ne hx₁x₂.ne hux₂ hux₁ hx₁x₂
  exact not_star_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ hH3 hu hstar

/-- In any `2`-connected WOWII 189 graph (`σ ≥ 3`), a component `H` of size `≥ 3` forces
`10 ≤ p.support.length` (i.e., `9 ≤ p.length`). -/
theorem card_path_ge_ten_of_complComp_card_ge_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) (hH3 : 3 ≤ (complComp G p w₀).card) :
    10 ≤ p.support.length := by
  classical
  have hp_pos : 1 ≤ p.length := by
    obtain ⟨x, y, hxy⟩ : ∃ x y : α, G.Adj x y := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne α
      obtain ⟨w⟩ := h.preconnected u v
      rcases w with _ | ⟨hux, _⟩
      · exact absurd rfl huv
      · exact ⟨u, _, hux⟩
    have hle := hmax x y (Walk.cons hxy .nil) (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
    simp at hle; omega
  obtain ⟨i₁, i₂, hi₁_pos, hi₁₂, hi₂_lt, ⟨w₁, hw₁H, hw₁i₁⟩, ⟨w₂, hw₂H, hw₂i₂⟩⟩ :=
    two_attachments_of_two_connected G h h2conn hmax hp hlen hp_pos hw₀
  obtain ⟨u₁, hu₁H, u₂, hu₂H, hu₁₂, ⟨x₁, hx₁_mem, hu₁x₁⟩, ⟨x₂, hx₂_mem, hu₂x₂⟩⟩ :=
    two_boundary_verts_of_two_connected G h h2conn hw₀ (by omega)
  -- Helper: pick distinct `(v₁, j₁)` and `(v₂, j₂)` with `v₁ ≠ v₂`, `j₁ < j₂`, `v₁ ~ p_{j₁}`, `v₂ ~ p_{j₂}`.
  obtain ⟨j₁, j₂, hj₁₂, hj₂_le, v₁, hv₁H, v₂, hv₂H, hv₁₂, hv₁j₁, hv₂j₂⟩ :
      ∃ j₁ j₂, j₁ < j₂ ∧ j₂ ≤ p.length ∧
        ∃ v₁ ∈ complComp G p w₀, ∃ v₂ ∈ complComp G p w₀, v₁ ≠ v₂ ∧
          G.Adj v₁ (p.getVert j₁) ∧ G.Adj v₂ (p.getVert j₂) := by
    by_cases hw_eq : w₁ = w₂
    · subst hw_eq
      have hsel : ∃ v ∈ complComp G p w₀, v ≠ w₁ ∧ ∃ j ≤ p.length, G.Adj v (p.getVert j) := by
        by_cases h1 : u₁ = w₁
        · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx₂_mem
          exact ⟨u₂, hu₂H, fun h => hu₁₂ (h1 ▸ h.symm), j, hj, hu₂x₂⟩
        · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁_mem
          exact ⟨u₁, hu₁H, h1, j, hj, hu₁x₁⟩
      obtain ⟨v, hvH, hvw₁, j, hj, hvj⟩ := hsel
      by_cases hj1 : j = i₁
      · refine ⟨j, i₂, by omega, by omega, v, hvH, w₁, hw₁H, hvw₁, hvj, hw₂i₂⟩
      · rcases Nat.lt_or_gt_of_ne hj1 with hlt | hgt
        · exact ⟨j, i₁, hlt, by omega, v, hvH, w₁, hw₁H, hvw₁, hvj, hw₁i₁⟩
        · exact ⟨i₁, j, hgt, hj, w₁, hw₁H, v, hvH, hvw₁.symm, hw₁i₁, hvj⟩
    · exact ⟨i₁, i₂, hi₁₂, by omega, w₁, hw₁H, w₂, hw₂H, hw_eq, hw₁i₁, hw₂i₂⟩
  -- Every vertex in `H` starts a length-2 path in `H`!
  obtain ⟨v₁', hv₁'H, v₁'', hv₁''H, h1a, h1b, h1c, ha1, hb1⟩ :=
    exists_path_len_two_from_mem_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ hH3 hv₁H
  let q₁ : G.Walk v₁ v₁'' := Walk.cons ha1 (Walk.cons hb1 .nil)
  have hq₁_path : q₁.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [h1b]⟩, by simp [h1a, h1c]⟩
  have hq₁_disj : ∀ z ∈ q₁.support, z ∉ p.support := fun z hz => by
    rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact complComp_disjoint_support hv₁H
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · exact complComp_disjoint_support hv₁'H
      · simp only [List.mem_singleton] at hz''
        exact complComp_disjoint_support (hz'' ▸ hv₁''H)
  have hj₁_ge3 : 3 ≤ j₁ := by
    have hidx := longestPath_index_ge_pathLen_add_one hmax hp hlen hq₁_path hq₁_disj (by omega) hv₁j₁
    simp only [q₁, Walk.length_cons, Walk.length_nil] at hidx; omega
  obtain ⟨v₂', hv₂'H, v₂'', hv₂''H, h2a, h2b, h2c, ha2, hb2⟩ :=
    exists_path_len_two_from_mem_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ hH3 hv₂H
  let q₂ : G.Walk v₂ v₂'' := Walk.cons ha2 (Walk.cons hb2 .nil)
  have hq₂_path : q₂.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [h2b]⟩, by simp [h2a, h2c]⟩
  have hq₂_disj : ∀ z ∈ q₂.support, z ∉ p.support := fun z hz => by
    rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact complComp_disjoint_support hv₂H
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · exact complComp_disjoint_support hv₂'H
      · simp only [List.mem_singleton] at hz''
        exact complComp_disjoint_support (hz'' ▸ hv₂''H)
  have hj₂_le' : j₂ + 3 ≤ p.length := by
    have hidx := longestPath_index_add_pathLen_add_one_le hmax hp hlen hq₂_path hq₂_disj hj₂_le hv₂j₂
    simp only [q₂, Walk.length_cons, Walk.length_nil] at hidx; omega
  -- Path from `v₁` to `v₂` in `H` has length `≥ 1` (since `v₁ ≠ v₂`), giving `j₁ + 3 ≤ j₂`.
  obtain ⟨q₁₂, hq₁₂_path, hq₁₂_disj⟩ := exists_disjoint_path_of_mem_complComp hv₁H hv₂H
  have hq₁₂_pos : 1 ≤ q₁₂.length := by
    cases hlen0 : q₁₂.length with
    | zero =>
      rcases q₁₂ with _ | _
      · exact absurd rfl hv₁₂
      · simp at hlen0
    | succ k => omega
  have hgap := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq₁₂_path hq₁₂_disj
    hj₁₂ hj₂_le hv₁j₁ hv₂j₂
  rw [Walk.length_support]
  omega

/-- Full cover of `distLayer G u 3 ∩ V(P)` (including attachments in `A`). -/
theorem L3_all_path_cover
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b w₀ u z : α} {p : G.Walk a b}
    (hu : u ∈ complComp G p w₀)
    (hz_dist : z ∈ distLayer G u 3)
    (hz_supp : z ∈ p.support) :
    z ∈ attachSet G p (complComp G p w₀) ∨
    (∃ x ∈ pathNbrs G p u, z ∈ secondNeighbors G x) ∨
    (∃ x ∈ complComp G p w₀, ∃ y ∈ attachSet G p (complComp G p w₀) ∩ secondNeighbors G u,
      G.Adj u x ∧ G.Adj x y ∧ G.Adj y z ∧ z ∈ secondNeighbors G x) := by
  classical
  by_cases hz_att : z ∈ attachSet G p (complComp G p w₀)
  · exact Or.inl hz_att
  · right
    have hd : G.dist u z = 3 := mem_distLayer.mp hz_dist
    rcases L3_path_cover_of_complComp G h hu hd hz_supp hz_att with hL | hR
    · exact Or.inl hL
    · obtain ⟨x, hxH, y, hyA, hux, hxy, hyz, hyN2, hzN2⟩ := hR
      exact Or.inr ⟨x, hxH, y, Finset.mem_inter.mpr ⟨hyA, hyN2⟩, hux, hxy, hyz, hzN2⟩

/-! ## Section 2: Attachment `N_2` Cap & Length-3 Paths from `deg_H ≥ 3` -/

omit [DecidableEq α] in
/-- Shared walk helper: finds a vertex in `H` not adjacent to `x` that has a neighbor in `H` adjacent to `x`. -/
private lemma exists_complComp_diff_adj_step {G : SimpleGraph α} {a b w₀ : α} {p : G.Walk a b}
    (x : α) :
    ∀ {s t : α} (r : G.Walk s t), s ∈ complComp G p w₀ → G.Adj s x → ¬ G.Adj t x →
      (∀ y ∈ r.support, y ∉ p.support) →
      ∃ v ∈ complComp G p w₀, ¬ G.Adj v x ∧ ∃ w ∈ complComp G p w₀, G.Adj w x ∧ G.Adj w v
  | _, _, .nil, _, hsx, hntx, _ => absurd hsx hntx
  | s, _, .cons (v := m) hsm r', hsH, hsx, hntx, hr_disj => by
      have hmH : m ∈ complComp G p w₀ :=
        complComp_adj_mem hsH (hr_disj m (List.mem_cons_of_mem _ (by simp))) hsm
      by_cases hmx : G.Adj m x
      · exact exists_complComp_diff_adj_step x r' hmH hmx hntx
          (fun y hy => hr_disj y (List.mem_cons_of_mem _ hy))
      · exact ⟨m, hmH, hmx, s, hsH, hsx, hsm⟩

/-- For an attachment `x` of a component `H` of size `≥ 3` at `σ(G) = 4` (more generally when
`|N_H(x)| < |H|`), `|N_2(x) ∩ V(P)| + 1 ≤ σ(G)`. -/
theorem card_pathN2_of_attach_le [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH_gt : secondSmallestDegree G - 2 < (complComp G p w₀).card)
    {i : ℕ} (hi0 : 0 < i) (hiL : i < p.length)
    (hatt : ∃ w ∈ complComp G p w₀, G.Adj w (p.getVert i)) :
    ((secondNeighbors G (p.getVert i)).filter (· ∈ p.support)).card + 1 ≤
      secondSmallestDegree G := by
  classical
  let x := p.getVert i
  let H := complComp G p w₀
  have hNH_le := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
    hp_pos hw₀ hi0 hiL hatt
  have hNH_lt : (H.filter fun w => G.Adj w x).card < H.card := by
    dsimp only [H, x]
    omega
  obtain ⟨u, huH, hux⟩ := hatt
  have hsdiff_ne : (H \ (H.filter fun w => G.Adj w x)).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub =>
      Nat.not_lt_of_le (Finset.card_le_card hsub) hNH_lt
  obtain ⟨z, hz_sdiff⟩ := hsdiff_ne
  obtain ⟨hzH, hz_nfilt⟩ := Finset.mem_sdiff.mp hz_sdiff
  have hnzx : ¬ G.Adj z x := fun hadj => hz_nfilt (Finset.mem_filter.mpr ⟨hzH, hadj⟩)
  obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hzH
  obtain ⟨v, hvH, hnvx, w, _, hwx, hwv⟩ :=
    exists_complComp_diff_adj_step x q huH hux hnzx hq_disj
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
  have hvx_ne : v ≠ x := fun heq => hv_nmem (heq ▸ Walk.getVert_mem_support p i)
  have hv_N2x : v ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨hvx_ne, fun h => hnvx h.symm, w, hwx.symm, hwv⟩
  have hsub : insert v ((secondNeighbors G x).filter (· ∈ p.support)) ⊆ secondNeighbors G x := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyf
    · exact hv_N2x
    · exact (Finset.mem_filter.mp hyf).1
  have hv_nfilt : v ∉ (secondNeighbors G x).filter (· ∈ p.support) :=
    fun hmem => hv_nmem (Finset.mem_filter.mp hmem).2
  have hcard_le :
      ((secondNeighbors G x).filter (· ∈ p.support)).card + 1 ≤ (secondNeighbors G x).card := by
    rw [← Finset.card_insert_of_notMem hv_nfilt]
    exact Finset.card_le_card hsub
  have hN2_le := card_secondNeighbors_le_sigma G h hσ x
  dsimp only [x] at hcard_le hN2_le
  omega

/-- If `|V(H)| ≥ 4` and some `u ∈ H` has `3 ≤ d_H(u)`, then `H` contains a path of length `3`. -/
theorem exists_complComp_path_len_three_of_degH_ge_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) (hH4 : 4 ≤ (complComp G p w₀).card) (hu : u ∈ complComp G p w₀)
    (hdegH : 3 ≤ ((complComp G p w₀).filter (G.Adj u)).card) :
    ∃ x₁ ∈ complComp G p w₀, ∃ x₂ ∈ complComp G p w₀, ∃ x₃ ∈ complComp G p w₀,
      ∃ x₄ ∈ complComp G p w₀,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
      G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ := by
  classical
  let H := complComp G p w₀
  let NH := H.filter (G.Adj u)
  have hNH3 : 3 ≤ NH.card := hdegH
  -- Since `H` is not a star centered at `u`, there exist `x, y ∈ H \ {u}` with `G.Adj x y`.
  by_contra hnone
  push Not at hnone
  have hstar : ∀ x ∈ H.erase u, ∀ y ∈ H.erase u, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxu, hxH⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyu, hyH⟩ := Finset.mem_erase.mp hy
    obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hxH
    -- Check if `q` starts at `u` and reaches `x` in `k` steps (`1 ≤ k`).
    -- First, if `x ∈ NH` and `y ∈ NH`, pick a 3rd vertex `z ∈ NH \ {x, y}`: `z ~ u ~ x ~ y`.
    by_cases hxN : x ∈ NH
    · by_cases hyN : y ∈ NH
      · have hNH_er : 0 < ((NH.erase x).erase y).card := by
          by_cases hx_in : x ∈ NH
          · have h1 : 2 ≤ (NH.erase x).card := by rw [Finset.card_erase_of_mem hx_in]; omega
            by_cases hy_in : y ∈ NH.erase x
            · rw [Finset.card_erase_of_mem hy_in]; omega
            · exact absurd (Finset.mem_erase.mpr ⟨hxy.ne.symm, hyN⟩) hy_in
          · exact absurd hxN hx_in
        obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hNH_er
        have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).1
        have hzNH : z ∈ NH := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).2
        have hzH : z ∈ H := (Finset.mem_filter.mp hzNH).1
        have huz : G.Adj u z := (Finset.mem_filter.mp hzNH).2
        have hux : G.Adj u x := (Finset.mem_filter.mp hxN).2
        have hzu : z ≠ u := huz.ne.symm
        exact hnone z hzH u hu x hxH y hyH hzu hzx hzy hxu.symm hyu.symm hxy.ne huz.symm hux hxy
      · -- `x ∈ NH`, `y ∉ NH`, pick `z ∈ NH \ {x}`: `z ~ u ~ x ~ y`.
        have hNH_er : 0 < (NH.erase x).card := by rw [Finset.card_erase_of_mem hxN]; omega
        obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hNH_er
        have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
        have hzNH : z ∈ NH := (Finset.mem_erase.mp hz_er).2
        have hzH : z ∈ H := (Finset.mem_filter.mp hzNH).1
        have huz : G.Adj u z := (Finset.mem_filter.mp hzNH).2
        have hux : G.Adj u x := (Finset.mem_filter.mp hxN).2
        have hzy : z ≠ y := fun heq => hyN (heq ▸ hzNH)
        exact hnone z hzH u hu x hxH y hyH huz.ne.symm hzx hzy hxu.symm hyu.symm hxy.ne huz.symm hux hxy
    · by_cases hyN : y ∈ NH
      · -- Symmetric: pick `z ∈ NH \ {y}`: `z ~ u ~ y ~ x`.
        have hNH_er : 0 < (NH.erase y).card := by rw [Finset.card_erase_of_mem hyN]; omega
        obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hNH_er
        have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
        have hzNH : z ∈ NH := (Finset.mem_erase.mp hz_er).2
        have hzH : z ∈ H := (Finset.mem_filter.mp hzNH).1
        have huz : G.Adj u z := (Finset.mem_filter.mp hzNH).2
        have huy : G.Adj u y := (Finset.mem_filter.mp hyN).2
        have hzx : z ≠ x := fun heq => hxN (heq ▸ hzNH)
        exact hnone z hzH u hu y hyH x hxH huz.ne.symm hzy hzx hyu.symm hxu.symm hxy.ne.symm
          huz.symm huy hxy.symm
      · -- Neither `x` nor `y` is in `NH`: path `q` from `u` to `x` has length `≥ 2` (`u ~ v₁ ~ v₂ ...`).
        rcases q with _ | ⟨huv₁, q₁⟩
        · exact absurd rfl hxu
        rename_i v₁
        have hv₁H : v₁ ∈ H := complComp_adj_mem hu (hq_disj v₁ (by simp)) huv₁
        have hv₁NH : v₁ ∈ NH := Finset.mem_filter.mpr ⟨hv₁H, huv₁⟩
        have hv₁x : v₁ ≠ x := fun heq => hxN (heq ▸ hv₁NH)
        rcases q₁ with _ | ⟨hv₁v₂, q₂⟩
        · exact absurd rfl hv₁x
        rename_i v₂
        have hv₂H : v₂ ∈ H := complComp_adj_mem hv₁H (hq_disj v₂ (List.mem_cons_of_mem _ (by simp))) hv₁v₂
        have hnd := hq_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        have huv₂ : u ≠ v₂ := fun heq => hnd.1 (List.mem_cons_of_mem _ (by rw [heq]; simp))
        have hNH_er : 0 < (NH.erase v₁).card := by rw [Finset.card_erase_of_mem hv₁NH]; omega
        obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hNH_er
        have hzv₁ : z ≠ v₁ := (Finset.mem_erase.mp hz_er).1
        have hzNH : z ∈ NH := (Finset.mem_erase.mp hz_er).2
        have hzH : z ∈ H := (Finset.mem_filter.mp hzNH).1
        have huz : G.Adj u z := (Finset.mem_filter.mp hzNH).2
        -- Wait: could `z = v₂`? If `z = v₂` (`v₂ ∈ NH`), pick another `z' ∈ NH \ {v₁, v₂}`!
        by_cases hzv₂ : z = v₂
        · have hNH_er2 : 0 < ((NH.erase v₁).erase v₂).card := by
            have h1 : 2 ≤ (NH.erase v₁).card := by rw [Finset.card_erase_of_mem hv₁NH]; omega
            rw [Finset.card_erase_of_mem (hzv₂ ▸ hz_er)]; omega
          obtain ⟨z', hz'_er⟩ := Finset.card_pos.mp hNH_er2
          have hz'v₂ : z' ≠ v₂ := (Finset.mem_erase.mp hz'_er).1
          have hz'v₁ : z' ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz'_er).2).1
          have hz'NH : z' ∈ NH := (Finset.mem_erase.mp (Finset.mem_erase.mp hz'_er).2).2
          have hz'H : z' ∈ H := (Finset.mem_filter.mp hz'NH).1
          have huz' : G.Adj u z' := (Finset.mem_filter.mp hz'NH).2
          exact hnone z' hz'H u hu v₁ hv₁H v₂ hv₂H huz'.ne.symm hz'v₁ hz'v₂ huv₁.ne huv₂
            hv₁v₂.ne huz'.symm huv₁ hv₁v₂
        · exact hnone z hzH u hu v₁ hv₁H v₂ hv₂H huz.ne.symm hzv₁ hzv₂ huv₁.ne huv₂ hv₁v₂.ne
            huz.symm huv₁ hv₁v₂
  exact not_star_complComp G h hσ hσ3 h2conn hmax hp hlen hw₀ (by omega) hu hstar

/-! ## Section 3: Elimination of `|V(H)| ≥ 4` at `σ(G) = 4` -/

/-- `distLayer G u 2` equals `secondNeighbors G u`. -/
private lemma distLayer_two_eq_secondNeighbors (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (u : α) :
    distLayer G u 2 = secondNeighbors G u := by
  classical
  ext v
  rw [mem_distLayer, mem_secondNeighbors]
  constructor
  · intro hd
    have hvu : v ≠ u := fun heq => by rw [heq, SimpleGraph.dist_self] at hd; omega
    have hnadj : ¬ G.Adj u v := fun hadj => by
      have h1 : G.dist u v ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    obtain ⟨q, hq_len⟩ := h.exists_walk_length_eq_dist u v
    have hq2 : q.length = 2 := hq_len.trans hd
    rcases q with _ | ⟨hux, q₁⟩
    · simp at hq2
    rcases q₁ with _ | ⟨hxv, q₂⟩
    · simp at hq2
    rcases q₂ with _ | _
    · rename_i x
      exact ⟨hvu, hnadj, x, hux, hxv⟩
    · simp at hq2
  · rintro ⟨hvu, hnadj, x, hux, hxv⟩
    have hle2 : G.dist u v ≤ 2 := by
      have hle := SimpleGraph.dist_le (Walk.cons hux (Walk.cons hxv .nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle; omega
    have hpos : 0 < G.dist u v := h.pos_dist_of_ne hvu.symm
    have hne1 : G.dist u v ≠ 1 := fun h1 =>
      hnadj ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
    omega

/-- At `σ(G) = 4`, `(secondNeighbors G u).card + (distLayer G u 4).card ≤ 4`. -/
private lemma card_secondNeighbors_add_distLayer_four_le [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (u : α) :
    (secondNeighbors G u).card + (distLayer G u 4).card ≤ secondSmallestDegree G := by
  classical
  have hsub : secondNeighbors G u ∪ distLayer G u 4 ⊆ posEvenDist G u := by
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with h2 | h4
    · rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer] at h2
      have hne : v ≠ u := fun heq => by rw [heq, SimpleGraph.dist_self] at h2; omega
      exact mem_posEvenDist.mpr ⟨hne, h2 ▸ ⟨1, rfl⟩⟩
    · rw [mem_distLayer] at h4
      have hne : v ≠ u := fun heq => by rw [heq, SimpleGraph.dist_self] at h4; omega
      exact mem_posEvenDist.mpr ⟨hne, h4 ▸ ⟨2, rfl⟩⟩
  have hdisj : Disjoint (secondNeighbors G u) (distLayer G u 4) := by
    rw [Finset.disjoint_left]
    intro v hv2 hv4
    rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer] at hv2
    rw [mem_distLayer] at hv4
    omega
  calc
    (secondNeighbors G u).card + (distLayer G u 4).card
        = (secondNeighbors G u ∪ distLayer G u 4).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (posEvenDist G u).card := Finset.card_le_card hsub
    _ ≤ secondSmallestDegree G := card_posEvenDist_le_sigma G hσ u

/-- Universal `N_2` cap with an explicit subset `S ⊆ secondNeighbors G x` disjoint from `T`. -/
private lemma card_secondNeighbors_inter_add_le [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (x : α) (T S : Finset α) (hS_sub : S ⊆ secondNeighbors G x)
    (hdisj : Disjoint T S) :
    (secondNeighbors G x ∩ T).card + S.card ≤ secondSmallestDegree G := by
  classical
  have hsub : (secondNeighbors G x ∩ T) ∪ S ⊆ secondNeighbors G x :=
    Finset.union_subset Finset.inter_subset_left hS_sub
  have hd : Disjoint (secondNeighbors G x ∩ T) S :=
    Disjoint.mono_left Finset.inter_subset_right hdisj
  calc
    (secondNeighbors G x ∩ T).card + S.card
        = ((secondNeighbors G x ∩ T) ∪ S).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ (secondNeighbors G x).card := Finset.card_le_card hsub
    _ ≤ secondSmallestDegree G := card_secondNeighbors_le_sigma G h hσ x

/-- When `H` has universal vertex `u` (`∀ v ∈ H, v ≠ u → G.Adj u v`), either `u` starts a
length-3 path in `H`, or (if `∃ v₃` with `d_H(v₃) = 1`) `v₃` starts a length-3 path in `H`. -/
private lemma complComp_univ_indices_ge_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hmin3 : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH4 : 4 ≤ (complComp G p w₀).card) (hu : u ∈ complComp G p w₀)
    (hUniv : ∀ v ∈ complComp G p w₀, v ≠ u → G.Adj u v)
    (hA_sub : attachSet G p (complComp G p w₀) ⊆ pathNbrs G p u)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ ≤ p.length)
    (hui₁ : G.Adj u (p.getVert i₁)) (hui₂ : G.Adj u (p.getVert i₂)) :
    4 ≤ i₁ ∧ i₂ + 4 ≤ L := by
  classical
  let H := complComp G p w₀
  -- Check if ANY vertex `v ∈ H` starts a length-3 path in `H` AND attaches to both `p_{i₁}` and `p_{i₂}`.
  by_cases hex3 : ∃ x₁ x₂ x₃ : α, x₁ ∈ H ∧ x₂ ∈ H ∧ x₃ ∈ H ∧
      x₁ ≠ u ∧ x₂ ≠ u ∧ x₃ ≠ u ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃
  · obtain ⟨x₁, x₂, x₃, hx₁H, hx₂H, hx₃H, h1u, h2u, h3u, h12, h13, h23, hu1, ha12, ha23⟩ := hex3
    let q : G.Walk u x₃ := Walk.cons hu1 (Walk.cons ha12 (Walk.cons ha23 .nil))
    have hq_path : q.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨⟨Walk.IsPath.nil, by simp [h23]⟩, by simp [h12, h13]⟩,
        by simp [h1u.symm, h2u.symm, h3u.symm]⟩
    have hq_disj : ∀ z ∈ q.support, z ∉ p.support := fun z hz => by
      rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
      rcases List.mem_cons.mp hz with rfl | hz₁
      · exact complComp_disjoint_support hu
      · rcases List.mem_cons.mp hz₁ with rfl | hz₂
        · exact complComp_disjoint_support hx₁H
        · rcases List.mem_cons.mp hz₂ with rfl | hz₃
          · exact complComp_disjoint_support hx₂H
          · simp only [List.mem_singleton] at hz₃
            exact complComp_disjoint_support (hz₃ ▸ hx₃H)
    have h4a := longestPath_index_ge_pathLen_add_one hmax hp hlen hq_path hq_disj (by omega) hui₁
    have h4b := longestPath_index_add_pathLen_add_one_le hmax hp hlen hq_path hq_disj hi₂ hui₂
    simp only [q, Walk.length_cons, Walk.length_nil] at h4a h4b
    omega
  · push Not at hex3
    -- No vertex `x ∈ H \ {u}` starts a length-2 path in `H \ {u}`!
    have hno_len2_in_Hu : ∀ x₁ x₂ x₃ : α, x₁ ∈ H → x₂ ∈ H → x₃ ∈ H →
        x₁ ≠ u → x₂ ≠ u → x₃ ≠ u → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        G.Adj x₁ x₂ → ¬ G.Adj x₂ x₃ := by
      intro x₁ x₂ x₃ hx₁ hx₂ hx₃ h1u h2u h3u h12 h13 h23 ha12 ha23
      exact hex3 x₁ x₂ x₃ hx₁ hx₂ hx₃ h1u h2u h3u h12 h13 h23 (hUniv x₁ hx₁ h1u) ha12 ha23
    -- Obtain an edge `v₁ ~ v₂` in `H \ {u}` from `not_star_complComp`.
    have h_edge : ∃ v₁ ∈ H.erase u, ∃ v₂ ∈ H.erase u, G.Adj v₁ v₂ := by
      by_contra hnone
      push Not at hnone
      exact not_star_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hu hnone
    obtain ⟨v₁, hv₁er, v₂, hv₂er, hv₁₂⟩ := h_edge
    have hv₁u : v₁ ≠ u := (Finset.mem_erase.mp hv₁er).1
    have hv₁H : v₁ ∈ H := (Finset.mem_erase.mp hv₁er).2
    have hv₂u : v₂ ≠ u := (Finset.mem_erase.mp hv₂er).1
    have hv₂H : v₂ ∈ H := (Finset.mem_erase.mp hv₂er).2
    -- Check if there is `v₃ ∈ H \ {u}` with `d_H(v₃) = 1` (i.e., `N_H(v₃) = {u}`).
    by_cases hv3_ex : ∃ v₃ ∈ H.erase u, ∀ w ∈ H.erase u, ¬ G.Adj v₃ w
    · obtain ⟨v₃, hv₃er, hv₃_iso⟩ := hv3_ex
      have hv₃u : v₃ ≠ u := (Finset.mem_erase.mp hv₃er).1
      have hv₃H : v₃ ∈ H := (Finset.mem_erase.mp hv₃er).2
      -- `v₃` has `d_H(v₃) = 1`, so `d_P(v₃) ≥ 2`, hence `N_P(v₃) = {p_{i₁}, p_{i₂}}`!
      have hv₃_degH : (G.neighborFinset v₃ ∩ H).card ≤ 1 := by
        have hsub : G.neighborFinset v₃ ∩ H ⊆ {u} := fun w hw => by
          rw [Finset.mem_inter, mem_neighborFinset] at hw
          by_cases hwu : w = u
          · exact Finset.mem_singleton.mpr hwu
          · exact absurd hw.1 (hv₃_iso w (Finset.mem_erase.mpr ⟨hwu, hw.2⟩))
        exact (Finset.card_le_card hsub).trans (by simp)
      have hv₃_degP : 2 ≤ (pathNbrs G p v₃).card := by
        have hdeg := complComp_deg_eq_add_pathNbrs (p := p) (w₀ := w₀) hv₃H
        have h3 := hmin3 v₃
        have hflt : ({x ∈ G.neighborFinset v₃ | x ∈ H} : Finset α) = G.neighborFinset v₃ ∩ H := by
          ext x; simp
        rw [hflt] at hdeg
        dsimp only [H] at hdeg hv₃_degH
        omega
      have hv₃_sub : pathNbrs G p v₃ ⊆ {p.getVert i₁, p.getVert i₂} := fun y hy => by
        rw [mem_pathNbrs] at hy
        have hyA : y ∈ attachSet G p H := mem_attachSet.mpr ⟨hy.2, v₃, hv₃H, hy.1⟩
        have hyP := hA_sub hyA
        rw [mem_pathNbrs] at hyP
        -- Wait: `pathNbrs G p u` could equal `{p_{i₁}, p_{i₂}}` since `degP ≤ 2`!
        have hu_degP : (pathNbrs G p u).card ≤ 2 := by
          have := degP_le_sigma_sub_two_of_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hu
          omega
        have hpair_sub : {p.getVert i₁, p.getVert i₂} ⊆ pathNbrs G p u := fun z hz => by
          rcases Finset.mem_insert.mp hz with hz1 | hz2
          · rw [hz1]
            exact mem_pathNbrs.mpr ⟨hui₁, Walk.getVert_mem_support p i₁⟩
          · rw [Finset.mem_singleton.mp hz2]
            exact mem_pathNbrs.mpr ⟨hui₂, Walk.getVert_mem_support p i₂⟩
        have hne12 : p.getVert i₁ ≠ p.getVert i₂ := fun heq =>
          Nat.ne_of_lt hi₁₂ (getVert_inj_of_isPath hp (by omega) hi₂ heq)
        have hpair_eq : pathNbrs G p u = {p.getVert i₁, p.getVert i₂} :=
          (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hne12]; omega)).symm
        rw [← hpair_eq]
        exact mem_pathNbrs.mpr hyP
      have hv₃i₁ : G.Adj v₃ (p.getVert i₁) := by
        have hne12 : p.getVert i₁ ≠ p.getVert i₂ := fun heq =>
          Nat.ne_of_lt hi₁₂ (getVert_inj_of_isPath hp (by omega) hi₂ heq)
        have heq : pathNbrs G p v₃ = {p.getVert i₁, p.getVert i₂} :=
          Finset.eq_of_subset_of_card_le hv₃_sub (by rw [Finset.card_pair hne12]; exact hv₃_degP)
        have hm : p.getVert i₁ ∈ pathNbrs G p v₃ := by rw [heq]; simp
        exact (mem_pathNbrs.mp hm).1
      have hv₃i₂ : G.Adj v₃ (p.getVert i₂) := by
        have hne12 : p.getVert i₁ ≠ p.getVert i₂ := fun heq =>
          Nat.ne_of_lt hi₁₂ (getVert_inj_of_isPath hp (by omega) hi₂ heq)
        have heq : pathNbrs G p v₃ = {p.getVert i₁, p.getVert i₂} :=
          Finset.eq_of_subset_of_card_le hv₃_sub (by rw [Finset.card_pair hne12]; exact hv₃_degP)
        have hm : p.getVert i₂ ∈ pathNbrs G p v₃ := by rw [heq]; simp
        exact (mem_pathNbrs.mp hm).1
      have hv₃₁ : v₃ ≠ v₁ := fun heq => hv₃_iso v₂ hv₂er (heq ▸ hv₁₂)
      have hv₃₂ : v₃ ≠ v₂ := fun heq => hv₃_iso v₁ hv₁er (heq ▸ hv₁₂.symm)
      let q₃ : G.Walk v₃ v₂ :=
        Walk.cons (hUniv v₃ hv₃H hv₃u).symm (Walk.cons (hUniv v₁ hv₁H hv₁u) (Walk.cons hv₁₂ .nil))
      have hq₃_path : q₃.IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨⟨Walk.IsPath.nil, by simp [hv₁₂.ne]⟩, by simp [hv₁u.symm, hv₂u.symm]⟩,
          by simp [hv₃u, hv₃₁, hv₃₂]⟩
      have hq₃_disj : ∀ z ∈ q₃.support, z ∉ p.support := fun z hz => by
        rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
        rcases List.mem_cons.mp hz with rfl | hz₁
        · exact complComp_disjoint_support hv₃H
        · rcases List.mem_cons.mp hz₁ with rfl | hz₂
          · exact complComp_disjoint_support hu
          · rcases List.mem_cons.mp hz₂ with rfl | hz₃
            · exact complComp_disjoint_support hv₁H
            · simp only [List.mem_singleton] at hz₃
              exact complComp_disjoint_support (hz₃ ▸ hv₂H)
      have h4a := longestPath_index_ge_pathLen_add_one hmax hp hlen hq₃_path hq₃_disj (by omega) hv₃i₁
      have h4b := longestPath_index_add_pathLen_add_one_le hmax hp hlen hq₃_path hq₃_disj hi₂ hv₃i₂
      simp only [q₃, Walk.length_cons, Walk.length_nil] at h4a h4b
      omega
    · -- No vertex in `H \ {u}` is isolated in `H \ {u}` AND no length-2 path in `H \ {u}`:
      -- every vertex in `H \ {u}` has unique neighbor in `H \ {u}`, so `d_H(x) = 2` -> `d_P(x) ≥ 1`,
      -- AND `|H \ {u}|` is at least 3 (`v₁ ~ v₂` plus a 3rd vertex `v₃` with a neighbor `v₄ ≠ v₁, v₂`!).
      push Not at hv3_ex
      exfalso
      -- First show there are 4 distinct vertices in `H \ {u}`, all having `d_P ≥ 1`!
      have hex_other : ∃ v₃ ∈ H.erase u, v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
        have h1 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
        have h2 : 0 < (((H.erase u).erase v₁).erase v₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₁₂.ne.symm, hv₂er⟩),
              Finset.card_erase_of_mem hv₁er]
          omega
        obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp h2
        exact ⟨v₃, (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).1, (Finset.mem_erase.mp hv₃).1⟩
      obtain ⟨v₃, hv₃er, hv₃₁, hv₃₂⟩ := hex_other
      obtain ⟨v₄, hv₄er, hv₃₄⟩ := hv3_ex v₃ hv₃er
      have hv₃u : v₃ ≠ u := (Finset.mem_erase.mp hv₃er).1
      have hv₃H : v₃ ∈ H := (Finset.mem_erase.mp hv₃er).2
      have hv₄u : v₄ ≠ u := (Finset.mem_erase.mp hv₄er).1
      have hv₄H : v₄ ∈ H := (Finset.mem_erase.mp hv₄er).2
      have hv₄₁ : v₄ ≠ v₁ := fun heq =>
        hno_len2_in_Hu v₃ v₁ v₂ hv₃H hv₁H hv₂H hv₃u hv₁u hv₂u hv₃₁ hv₃₂ hv₁₂.ne (heq ▸ hv₃₄) hv₁₂
      have hv₄₂ : v₄ ≠ v₂ := fun heq =>
        hno_len2_in_Hu v₃ v₂ v₁ hv₃H hv₂H hv₁H hv₃u hv₂u hv₁u hv₃₂ hv₃₁ hv₁₂.ne.symm (heq ▸ hv₃₄) hv₁₂.symm
      -- Every `x ∈ {v₁, v₂, v₃, v₄}` has `d_H(x) = 2`, hence `(pathNbrs G p x).card ≥ 1`!
      have hdP_ge1 : ∀ x ∈ ({v₁, v₂, v₃, v₄} : Finset α), 1 ≤ (pathNbrs G p x).card := by
        intro x hx
        have hxH : x ∈ H := by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hv₁H
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hv₂H
            · rcases Finset.mem_insert.mp hx2 with rfl | hx3
              · exact hv₃H
              · exact Finset.mem_singleton.mp hx3 ▸ hv₄H
        have hxu : x ≠ u := fun heq => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hv₁u heq
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hv₂u heq
            · rcases Finset.mem_insert.mp hx2 with rfl | hx3
              · exact hv₃u heq
              · exact hv₄u (Finset.mem_singleton.mp hx3 ▸ heq)
        -- `x` has a partner `y ∈ H \ {u}`, and can't have any OTHER neighbor in `H \ {u}`!
        have hx_degH : {w ∈ G.neighborFinset x | w ∈ H}.card ≤ 2 := by
          obtain ⟨y, hyer, hxy⟩ := hv3_ex x (Finset.mem_erase.mpr ⟨hxu, hxH⟩)
          have hyu : y ≠ u := (Finset.mem_erase.mp hyer).1
          have hyH : y ∈ H := (Finset.mem_erase.mp hyer).2
          have hsub : {w ∈ G.neighborFinset x | w ∈ H} ⊆ {u, y} := fun w hw => by
            rw [Finset.mem_filter, mem_neighborFinset] at hw
            by_cases hwu : w = u
            · rw [hwu]; exact Finset.mem_insert_self _ _
            · by_cases hwy : w = y
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hwy)
              · exact absurd hw.1 (hno_len2_in_Hu y x w hyH hxH hw.2 hyu hxu hwu hxy.ne.symm
                  (fun h => hwy h.symm) hw.1.ne hxy.symm)
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hdeg := complComp_deg_eq_add_pathNbrs (p := p) (w₀ := w₀) hxH
        have h3 := hmin3 x
        dsimp only [H] at hdeg hx_degH
        omega
      -- Every `x ∈ {v₁, v₂, v₃, v₄}` attaches to `p_{i₁}` or `p_{i₂}`, while `|N_H(p_{i_k})| ≤ 2`
      -- and both already contain `u`!
      have hi₁_pos : 0 < i₁ := by
        by_contra h0
        have hi0 : i₁ = 0 := by omega
        have hna := longestPath_not_adj_start_of_not_mem hmax hp hlen (complComp_disjoint_support hu)
        rw [hi0, Walk.getVert_zero] at hui₁
        exact hna hui₁
      have hi₂_lt : i₂ < p.length := by
        by_contra hL
        have hiL : i₂ = p.length := by omega
        have hnb := longestPath_not_adj_end_of_not_mem hmax hp hlen (complComp_disjoint_support hu)
        rw [hiL, Walk.getVert_length] at hui₂
        exact hnb hui₂
      have hN1 := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen hp_pos hw₀
        hi₁_pos (by omega) ⟨u, hu, hui₁⟩
      have hN2 := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen hp_pos hw₀
        (by omega) hi₂_lt ⟨u, hu, hui₂⟩
      let S₄ : Finset α := {v₁, v₂, v₃, v₄}
      have hS₄_card : S₄.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hv₁₂.ne, hv₃₁.symm, hv₄₁.symm]),
            Finset.card_insert_of_notMem (by simp [hv₃₂.symm, hv₄₂.symm]),
            Finset.card_pair hv₃₄.ne]
      have hS₄_sub : S₄ ⊆ (H.filter fun w => G.Adj w (p.getVert i₁)).erase u ∪
          (H.filter fun w => G.Adj w (p.getVert i₂)).erase u := fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hdP_ge1 x hx; omega : 0 < (pathNbrs G p x).card)
        rw [mem_pathNbrs] at hy
        have hxH : x ∈ H := by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hv₁H
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hv₂H
            · rcases Finset.mem_insert.mp hx2 with rfl | hx3
              · exact hv₃H
              · exact Finset.mem_singleton.mp hx3 ▸ hv₄H
        have hxu : x ≠ u := fun heq => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hv₁u heq
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hv₂u heq
            · rcases Finset.mem_insert.mp hx2 with rfl | hx3
              · exact hv₃u heq
              · exact hv₄u (Finset.mem_singleton.mp hx3 ▸ heq)
        have hyA : y ∈ attachSet G p H := mem_attachSet.mpr ⟨hy.2, x, hxH, hy.1⟩
        have hyP := hA_sub hyA
        rw [mem_pathNbrs] at hyP
        have hu_degP : (pathNbrs G p u).card ≤ 2 := by
          have := degP_le_sigma_sub_two_of_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hu
          omega
        have hne12 : p.getVert i₁ ≠ p.getVert i₂ := fun heq =>
          Nat.ne_of_lt hi₁₂ (getVert_inj_of_isPath hp (by omega) hi₂ heq)
        have hpair_sub : {p.getVert i₁, p.getVert i₂} ⊆ pathNbrs G p u := fun z hz => by
          rcases Finset.mem_insert.mp hz with hz1 | hz2
          · rw [hz1]; exact mem_pathNbrs.mpr ⟨hui₁, Walk.getVert_mem_support p i₁⟩
          · rw [Finset.mem_singleton.mp hz2]; exact mem_pathNbrs.mpr ⟨hui₂, Walk.getVert_mem_support p i₂⟩
        have hpair_eq : pathNbrs G p u = {p.getVert i₁, p.getVert i₂} :=
          (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hne12]; omega)).symm
        have hy_pair : y ∈ ({p.getVert i₁, p.getVert i₂} : Finset α) := by
          rw [← hpair_eq]; exact mem_pathNbrs.mpr hyP
        rcases Finset.mem_insert.mp hy_pair with hy1 | hy2
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨hxH, hy1 ▸ hy.1⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨hxu, Finset.mem_filter.mpr ⟨hxH, Finset.mem_singleton.mp hy2 ▸ hy.1⟩⟩)
      have hcard_un : ((H.filter fun w => G.Adj w (p.getVert i₁)).erase u ∪
          (H.filter fun w => G.Adj w (p.getVert i₂)).erase u).card ≤ 2 := by
        have h1 : ((H.filter fun w => G.Adj w (p.getVert i₁)).erase u).card ≤ 1 := by
          have hu_in : u ∈ H.filter fun w => G.Adj w (p.getVert i₁) := Finset.mem_filter.mpr ⟨hu, hui₁⟩
          rw [Finset.card_erase_of_mem hu_in]
          dsimp only [H] at *
          omega
        have h2 : ((H.filter fun w => G.Adj w (p.getVert i₂)).erase u).card ≤ 1 := by
          have hu_in : u ∈ H.filter fun w => G.Adj w (p.getVert i₂) := Finset.mem_filter.mpr ⟨hu, hui₂⟩
          rw [Finset.card_erase_of_mem hu_in]
          dsimp only [H] at *
          omega
        exact (Finset.card_union_le _ _).trans (by omega)
      have := (Finset.card_le_card hS₄_sub).trans hcard_un
      omega

/-- If `u ∈ H` has no second neighbors inside `H`, then `u` is adjacent to every other vertex of `H`. -/
private lemma univ_adj_of_secondNeighbors_complComp_empty (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b w₀ u : α} {p : G.Walk a b}
    (hu : u ∈ complComp G p w₀)
    (h_empty : ∀ w ∈ complComp G p w₀, w ∉ secondNeighbors G u) :
    ∀ v ∈ complComp G p w₀, v ≠ u → G.Adj u v := by
  intro v hv hvu
  obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
  have key : ∀ {s t : α} (r : G.Walk s t), s ∈ complComp G p w₀ → (s = u ∨ G.Adj u s) →
      (∀ z ∈ r.support, z ∉ p.support) → t = u ∨ G.Adj u t := by
    intro s t r hs hs_u hr_disj
    induction r with
    | nil => exact hs_u
    | @cons _ m _ hsm r' ih =>
      have hmH : m ∈ complComp G p w₀ :=
        complComp_adj_mem hs (hr_disj m (List.mem_cons_of_mem _ (by simp))) hsm
      have hm_u : m = u ∨ G.Adj u m := by
        rcases hs_u with rfl | hus
        · exact Or.inr hsm
        · by_cases hmu : m = u
          · exact Or.inl hmu
          · by_cases hum : G.Adj u m
            · exact Or.inr hum
            · exact absurd (mem_secondNeighbors.mpr ⟨hmu, hum, _, hus, hsm⟩) (h_empty m hmH)
      exact ih hmH hm_u (fun z hz => hr_disj z (List.mem_cons_of_mem _ hz))
  rcases key q hu (Or.inl rfl) hq_disj with rfl | huv
  · exact absurd rfl hvu
  · exact huv

/-- Helper for attachment `N_2` bounds: produces an explicit vertex in `H ∩ secondNeighbors G (p.getVert i)`. -/
private lemma exists_complComp_mem_secondNeighbors_of_attach [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH_gt : secondSmallestDegree G - 2 < (complComp G p w₀).card)
    {i : ℕ} (hi0 : 0 < i) (hiL : i < p.length)
    (hatt : ∃ w ∈ complComp G p w₀, G.Adj w (p.getVert i)) :
    ∃ v ∈ complComp G p w₀, v ∈ secondNeighbors G (p.getVert i) := by
  classical
  let x := p.getVert i
  let H := complComp G p w₀
  have hNH_le := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
    hp_pos hw₀ hi0 hiL hatt
  have hNH_lt : (H.filter fun w => G.Adj w x).card < H.card := by
    dsimp only [H, x]; omega
  obtain ⟨u, huH, hux⟩ := hatt
  obtain ⟨z, hz_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub =>
    Nat.not_lt_of_le (Finset.card_le_card hsub) hNH_lt
  obtain ⟨hzH, hz_nfilt⟩ := Finset.mem_sdiff.mp hz_sdiff
  have hnzx : ¬ G.Adj z x := fun hadj => hz_nfilt (Finset.mem_filter.mpr ⟨hzH, hadj⟩)
  obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hzH
  obtain ⟨v, hvH, hnvx, w, _, hwx, hwv⟩ :=
    exists_complComp_diff_adj_step x q huH hux hnzx hq_disj
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
  have hvx_ne : v ≠ x := fun heq => hv_nmem (heq ▸ Walk.getVert_mem_support p i)
  exact ⟨v, hvH, mem_secondNeighbors.mpr ⟨hvx_ne, fun h => hnvx h.symm, w, hwx.symm, hwv⟩⟩

/-- Case 1 of eliminating `|V(H)| ≥ 4` at `σ(G) = 4`: some vertex `u ∈ H` has `d_P(u) = 2`. -/
private lemma not_complComp_card_ge_four_case1 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hmin3 : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH4 : 4 ≤ (complComp G p w₀).card)
    (hCase1 : ∃ u ∈ complComp G p w₀, (pathNbrs G p u).card = 2) : False := by
  classical
  let H := complComp G p w₀
  let Pset := p.support.toFinset
  have hPset_card : Pset.card = L + 1 := by
    dsimp only [Pset]
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hL9 : 9 ≤ L := by
    have h10 := card_path_ge_ten_of_complComp_card_ge_three G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega)
    rw [Walk.length_support, hlen] at h10
    omega
  -- Universal helper: every vertex in `H` has `(pathNbrs G p v).card ≤ 2`.
  have hdegP_le2 : ∀ v ∈ H, (pathNbrs G p v).card ≤ 2 := fun v hv => by
    have := degP_le_sigma_sub_two_of_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hv
    omega
  · obtain ⟨u, hu, hu_dP⟩ := hCase1
    obtain ⟨x₁, x₂, hx₁₂, hNPu_eq⟩ := Finset.card_eq_two.mp hu_dP
    have hx₁_mem : x₁ ∈ pathNbrs G p u := by rw [hNPu_eq]; simp
    have hx₂_mem : x₂ ∈ pathNbrs G p u := by rw [hNPu_eq]; simp
    obtain ⟨hux₁, hx₁_supp⟩ := mem_pathNbrs.mp hx₁_mem
    obtain ⟨hux₂, hx₂_supp⟩ := mem_pathNbrs.mp hx₂_mem
    obtain ⟨j₁, rfl, hj₁_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁_supp
    obtain ⟨j₂, rfl, hj₂_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx₂_supp
    have hj₁₂_ne : j₁ ≠ j₂ := fun heq => hx₁₂ (congrArg p.getVert heq)
    -- WLOG order `i₁ < i₂`.
    obtain ⟨i₁, i₂, hi₁₂, hi₂_le, hui₁, hui₂⟩ :
        ∃ i₁ i₂, i₁ < i₂ ∧ i₂ ≤ p.length ∧ G.Adj u (p.getVert i₁) ∧ G.Adj u (p.getVert i₂) := by
      rcases Nat.lt_or_gt_of_ne hj₁₂_ne with hlt | hgt
      · exact ⟨j₁, j₂, hlt, hj₂_le, hux₁, hux₂⟩
      · exact ⟨j₂, j₁, hgt, hj₁_le, hux₂, hux₁⟩
    have hNPu_eq' : pathNbrs G p u = {p.getVert i₁, p.getVert i₂} := by
      have hsub : {p.getVert i₁, p.getVert i₂} ⊆ pathNbrs G p u := fun z hz => by
        rcases Finset.mem_insert.mp hz with h1 | h2
        · exact h1 ▸ mem_pathNbrs.mpr ⟨hui₁, Walk.getVert_mem_support p i₁⟩
        · exact (Finset.mem_singleton.mp h2) ▸ mem_pathNbrs.mpr ⟨hui₂, Walk.getVert_mem_support p i₂⟩
      have hne12 : p.getVert i₁ ≠ p.getVert i₂ := fun heq =>
        Nat.ne_of_lt hi₁₂ (getVert_inj_of_isPath hp (by omega) hi₂_le heq)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, hu_dP])).symm
    -- `u` starts a length-2 path in `H`, so `3 ≤ i₁` and `i₂ + 3 ≤ L`.
    obtain ⟨u', hu'H, u'', hu''H, hu_a, hu_b, hu_c, hua, hub⟩ :=
      exists_path_len_two_from_mem_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hu
    let qu : G.Walk u u'' := Walk.cons hua (Walk.cons hub .nil)
    have hqu_path : qu.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [hu_b]⟩, by simp [hu_a, hu_c]⟩
    have hqu_disj : ∀ z ∈ qu.support, z ∉ p.support := fun z hz => by
      rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact complComp_disjoint_support hu
      · rcases List.mem_cons.mp hz' with rfl | hz''
        · exact complComp_disjoint_support hu'H
        · simp only [List.mem_singleton] at hz''
          exact complComp_disjoint_support (hz'' ▸ hu''H)
    have hi₁_ge3 : 3 ≤ i₁ := by
      have hidx := longestPath_index_ge_pathLen_add_one hmax hp hlen hqu_path hqu_disj (by omega) hui₁
      simpa [qu] using hidx
    have hi₂_le' : i₂ + 3 ≤ L := by
      have hidx := longestPath_index_add_pathLen_add_one_le hmax hp hlen hqu_path hqu_disj hi₂_le hui₂
      simp only [qu, Walk.length_cons, Walk.length_nil] at hidx
      omega
    -- Gap `i₁ + 2 ≤ i₂` from `longestPath_gap_ge_pathLen_add_two` with `.nil`.
    have hgap2 : i₁ + 2 ≤ i₂ := by
      have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen Walk.IsPath.nil
        (fun z hz => by simp at hz; exact hz ▸ complComp_disjoint_support hu)
        hi₁₂ hi₂_le hui₁ hui₂
      simpa using hg
    -- Helper: `u` has no path neighbor other than `p_{i₁}` and `p_{i₂}`, so `p_{i_k ± 1} ∉ N(u)`.
    have hu_nadj : ∀ j ≤ p.length, j ≠ i₁ → j ≠ i₂ → ¬ G.Adj u (p.getVert j) := by
      intro j hj h1 h2 hadj
      have hmem : p.getVert j ∈ pathNbrs G p u :=
        mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p j⟩
      rw [hNPu_eq'] at hmem
      rcases Finset.mem_insert.mp hmem with heq | heq'
      · exact h1 (getVert_inj_of_isPath hp hj (by omega) heq)
      · exact h2 (getVert_inj_of_isPath hp hj hi₂_le (Finset.mem_singleton.mp heq'))
    -- Also no `v ∈ H` adjacent to `u` can attach at `p_{i_k ± 1}`!
    have hNH_nadj_adj : ∀ v ∈ H, G.Adj u v →
        ¬ G.Adj v (p.getVert (i₁ - 1)) ∧ ¬ G.Adj v (p.getVert (i₁ + 1)) ∧
        ¬ G.Adj v (p.getVert (i₂ - 1)) ∧ ¬ G.Adj v (p.getVert (i₂ + 1)) := by
      intro v hv huv
      have h1a : ¬ G.Adj v (p.getVert (i₁ - 1)) := by
        intro hbad
        have hstep : i₁ - 1 + 2 = i₁ + 1 := by omega
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv.symm)
          (fun z hz => by
            rw [Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hv
            · simp only [List.mem_singleton] at hz'; exact hz' ▸ complComp_disjoint_support hu)
          (by omega : i₁ - 1 < i₁) (by omega) hbad hui₁
        simp at hg; omega
      have h1b : ¬ G.Adj v (p.getVert (i₁ + 1)) := by
        intro hbad
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv)
          (fun z hz => by
            rw [Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hu
            · simp only [List.mem_singleton] at hz'; exact hz' ▸ complComp_disjoint_support hv)
          (by omega : i₁ < i₁ + 1) (by omega) hui₁ hbad
        simp at hg
      have h2a : ¬ G.Adj v (p.getVert (i₂ - 1)) := by
        intro hbad
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv.symm)
          (fun z hz => by
            rw [Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hv
            · simp only [List.mem_singleton] at hz'; exact hz' ▸ complComp_disjoint_support hu)
          (by omega : i₂ - 1 < i₂) hi₂_le hbad hui₂
        simp at hg; omega
      have h2b : ¬ G.Adj v (p.getVert (i₂ + 1)) := by
        intro hbad
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv)
          (fun z hz => by
            rw [Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hu
            · simp only [List.mem_singleton] at hz'; exact hz' ▸ complComp_disjoint_support hv)
          (by omega : i₂ < i₂ + 1) (by omega) hui₂ hbad
        simp at hg
      exact ⟨h1a, h1b, h2a, h2b⟩
    -- Neighbor along `p` helper.
    have hp_adj_succ : ∀ j, j + 1 ≤ p.length → G.Adj (p.getVert j) (p.getVert (j + 1)) :=
      fun j hj => p.adj_getVert_succ (Nat.lt_of_succ_le hj)
    have hp_adj_pred : ∀ j, 0 < j → j ≤ p.length → G.Adj (p.getVert j) (p.getVert (j - 1)) :=
      fun j hj0 hjL => by
        have h1 : j - 1 + 1 = j := by omega
        have hstep := hp_adj_succ (j - 1) (by omega)
        have heq : p.getVert (j - 1 + 1) = p.getVert j := congrArg p.getVert h1
        rw [← heq]
        exact hstep.symm
    -- Universal check for `4` vertices when `N_H(u) = H \ {u}` and `A ⊆ N_P(u)`.
    have h_univ_cover_contra :
        (∀ v ∈ H, v ≠ u → G.Adj u v) → (attachSet G p H ⊆ pathNbrs G p u) →
        (∀ v, G.dist u v ≤ 4) →
        (secondNeighbors G u ∩ Pset).card ≤ 4 →
        (distLayer G u 4).card ≤ 4 - (secondNeighbors G u).card →
        False := by
      intro hUniv hA_sub hecc4 hN2P_le hL4_le
      have ⟨h4a, h4b⟩ := complComp_univ_indices_ge_four G h hσ hσ4 h2conn hmin3 hmax hp hlen hp_pos hw₀
        hH4 hu hUniv hA_sub hi₁₂ hi₂_le hui₁ hui₂
      -- Each of `p_{i₁}` and `p_{i₂}` has `|N_2(p_{i_k}) ∩ H| ≥ 2`!
      have hN2_p_H2 : ∀ k, k ≤ p.length → G.Adj u (p.getVert k) → 0 < k → k < p.length →
          ((secondNeighbors G (p.getVert k)).filter (· ∈ Pset)).card ≤ 2 := by
        intro k hk hk_adj hk0 hkL
        have hNk := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
          hp_pos hw₀ hk0 hkL ⟨u, hu, hk_adj⟩
        let H_non := H.filter fun v => v ≠ u ∧ ¬ G.Adj v (p.getVert k)
        have hH_sub_er : H.erase u ⊆ (H.filter fun w => G.Adj w (p.getVert k)).erase u ∪ H_non := by
          intro v hv
          obtain ⟨hvu, hvH⟩ := Finset.mem_erase.mp hv
          by_cases hadj : G.Adj v (p.getVert k)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨hvH, hadj⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvH, hvu, hadj⟩)
        have hu_in_Nk : u ∈ H.filter fun w => G.Adj w (p.getVert k) := Finset.mem_filter.mpr ⟨hu, hk_adj⟩
        have hNk_er : ((H.filter fun w => G.Adj w (p.getVert k)).erase u).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hu_in_Nk]; dsimp only [H] at *; rw [hσ4] at hNk; omega
        have hHer_ge3 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; dsimp only [H] at *; omega
        have hHnon_ge2 : 2 ≤ H_non.card := by
          have := (Finset.card_le_card hH_sub_er).trans (Finset.card_union_le _ _)
          omega
        have hHnon_sub : H_non ⊆ secondNeighbors G (p.getVert k) := fun v hv => by
          obtain ⟨hvH, hvu, hnv⟩ := Finset.mem_filter.mp hv
          have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
          have hvk : v ≠ p.getVert k := fun heq => hv_nmem (heq ▸ Walk.getVert_mem_support p k)
          exact mem_secondNeighbors.mpr ⟨hvk, fun h => hnv h.symm, u, hk_adj.symm, hUniv v hvH hvu⟩
        have hdisj : Disjoint Pset H_non := by
          rw [Finset.disjoint_left]
          intro v hvP hvH
          rw [List.mem_toFinset] at hvP
          exact complComp_disjoint_support (Finset.mem_filter.mp hvH).1 hvP
        have hbound := card_secondNeighbors_inter_add_le G h hσ (p.getVert k) Pset H_non hHnon_sub hdisj
        have hfilt_eq : ((secondNeighbors G (p.getVert k)).filter (· ∈ Pset)) =
            secondNeighbors G (p.getVert k) ∩ Pset := by ext z; simp
        rw [hfilt_eq]
        omega
      have hN2_i1_le2 := hN2_p_H2 i₁ (by omega) hui₁ (by omega) (by omega)
      have hN2_i2_le2 := hN2_p_H2 i₂ hi₂_le hui₂ (by omega) (by omega)
      -- Every `z ∈ distLayer G u 3 ∩ Pset` lies in `N_2(p_{i₁}) ∪ N_2(p_{i₂})`, so `|L_3(u) ∩ Pset| ≤ 4`!
      have hL3_sub : distLayer G u 3 ∩ Pset ⊆
          (secondNeighbors G (p.getVert i₁)).filter (· ∈ Pset) ∪
          (secondNeighbors G (p.getVert i₂)).filter (· ∈ Pset) := by
        intro z hz
        rw [Finset.mem_inter] at hz
        have hz_supp : z ∈ p.support := List.mem_toFinset.mp hz.2
        rcases L3_all_path_cover G h hu hz.1 hz_supp with hzA | ⟨x, hx, hzN2⟩ | ⟨x, _, y, hy, _⟩
        · have hxP := hA_sub hzA
          rw [mem_pathNbrs] at hxP
          have hd1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hxP.1 .nil)
          rw [mem_distLayer.mp hz.1] at hd1; omega
        · rw [hNPu_eq'] at hx
          rcases Finset.mem_insert.mp hx with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1 ▸ hzN2, hz.2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_singleton.mp h2) ▸ hzN2, hz.2⟩)
        · have hyA := (Finset.mem_inter.mp hy).1
          have hyN2 := (Finset.mem_inter.mp hy).2
          have hyP := hA_sub hyA
          rw [mem_pathNbrs] at hyP
          rw [mem_secondNeighbors] at hyN2
          exact absurd hyP.1 hyN2.2.1
      have hL3_le4 : (distLayer G u 3 ∩ Pset).card ≤ 4 :=
        (Finset.card_le_card hL3_sub).trans ((Finset.card_union_le _ _).trans (by omega))
      -- Meanwhile `{p_0, p_1, p_2, p_{L-2}, p_{L-1}, p_L} ⊆ (distLayer G u 3 ∩ Pset) ∪ distLayer G u 4`
      -- (WAIT: unless one of them is in `N_2(u) ∩ Pset` if `|N_2(u) ∩ Pset| = 4`, so count via `Pset`!).
      -- Check: at least 6 vertices of `Pset` are NOT in `N_P(u)` AND either:
      -- if `L_4 = ∅` (`hecc3` / `|N_2(u)| = 4`), `|N_2(u) ∩ Pset| ≤ 4` and `{p_0, p_1, p_2, p_{L-2}, p_{L-1}, p_L}`
      --Wait: if `|N_2(u) ∩ Pset| = 3` (`L_4` can have size 1), those 6 vertices are ALL disjoint from `N_2(u)`!
      -- Even simpler: compute `|{p_0, p_1, p_2, p_{L-2}, p_{L-1}, p_L} \ (N_2(u) ∩ Pset)|` vs `|L_3 ∩ Pset| + |L_4|`!
      let S6 : Finset α := {p.getVert 0, p.getVert 1, p.getVert 2,
        p.getVert (L - 2), p.getVert (L - 1), p.getVert L}
      have hL_ge10 : 10 ≤ L := by omega
      have hS6_card : S6.card = 6 := by
        have h01 : p.getVert 0 ≠ p.getVert 1 := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h02 : p.getVert 0 ≠ p.getVert 2 := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h0a : p.getVert 0 ≠ p.getVert (L - 2) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h0b : p.getVert 0 ≠ p.getVert (L - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h0c : p.getVert 0 ≠ p.getVert L := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h12 : p.getVert 1 ≠ p.getVert 2 := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h1a : p.getVert 1 ≠ p.getVert (L - 2) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h1b : p.getVert 1 ≠ p.getVert (L - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h1c : p.getVert 1 ≠ p.getVert L := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h2a : p.getVert 2 ≠ p.getVert (L - 2) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h2b : p.getVert 2 ≠ p.getVert (L - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h2c : p.getVert 2 ≠ p.getVert L := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have hab : p.getVert (L - 2) ≠ p.getVert (L - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have hac : p.getVert (L - 2) ≠ p.getVert L := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have hbc : p.getVert (L - 1) ≠ p.getVert L := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h01, h02, h0a, h0b, h0c⟩),
            Finset.card_insert_of_notMem (by simp [h12, h1a, h1b, h1c]),
            Finset.card_insert_of_notMem (by simp [h2a, h2b, h2c]),
            Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_pair hbc]
      -- If `(secondNeighbors G u ∩ Pset).card = 4`, then `(secondNeighbors G u).card = 4`, `L_4 = ∅`,
      -- and at most 1 element of `S₆` is in `N_2(u)` (since `p_{i₁-1}, p_{i₁+1}, p_{i₂-1}, p_{i₂+1}` or
      -- `{p_{i₁-1}, p_{i₁+1}, p_{i₁+3}}` already take 3 slots NOT in `S₆`!).
      have hS6_cover : S6 ⊆ secondNeighbors G u ∪ (distLayer G u 3 ∩ Pset) ∪ distLayer G u 4 := by
        intro z hz
        have hzP : z ∈ Pset := by
          dsimp only [Pset]
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hz with h0 | hz1
          · exact h0 ▸ Walk.getVert_mem_support p 0
          · rcases Finset.mem_insert.mp hz1 with h1 | hz2
            · exact h1 ▸ Walk.getVert_mem_support p 1
            · rcases Finset.mem_insert.mp hz2 with h2 | hz3
              · exact h2 ▸ Walk.getVert_mem_support p 2
              · rcases Finset.mem_insert.mp hz3 with ha | hz4
                · exact ha ▸ Walk.getVert_mem_support p (L - 2)
                · rcases Finset.mem_insert.mp hz4 with hb | hc
                  · exact hb ▸ Walk.getVert_mem_support p (L - 1)
                  · exact (Finset.mem_singleton.mp hc) ▸ Walk.getVert_mem_support p L
        have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ List.mem_toFinset.mp hzP)
        have hnz_u : ¬ G.Adj u z := fun hadj => by
          have hm := mem_pathNbrs.mpr ⟨hadj, List.mem_toFinset.mp hzP⟩
          rw [hNPu_eq'] at hm
          have h_idx_contra : ∀ {j}, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = L - 2 ∨ j = L - 1 ∨ j = L →
              p.getVert j ≠ p.getVert i₁ ∧ p.getVert j ≠ p.getVert i₂ := by
            intro j hj
            refine ⟨fun heq => ?_, fun heq => ?_⟩
            · have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
            · have := getVert_inj_of_isPath hp (by omega) hi₂_le heq; omega
          rcases Finset.mem_insert.mp hz with h0 | hz1
          · rcases Finset.mem_insert.mp hm with h_1 | h_2
            · exact (h_idx_contra (Or.inl rfl)).1 (h0 ▸ h_1)
            · exact (h_idx_contra (Or.inl rfl)).2 (h0 ▸ Finset.mem_singleton.mp h_2)
          · rcases Finset.mem_insert.mp hz1 with h1 | hz2
            · rcases Finset.mem_insert.mp hm with h_1 | h_2
              · exact (h_idx_contra (Or.inr (Or.inl rfl))).1 (h1 ▸ h_1)
              · exact (h_idx_contra (Or.inr (Or.inl rfl))).2 (h1 ▸ Finset.mem_singleton.mp h_2)
            · rcases Finset.mem_insert.mp hz2 with h2 | hz3
              · rcases Finset.mem_insert.mp hm with h_1 | h_2
                · exact (h_idx_contra (Or.inr (Or.inr (Or.inl rfl)))).1 (h2 ▸ h_1)
                · exact (h_idx_contra (Or.inr (Or.inr (Or.inl rfl)))).2 (h2 ▸ Finset.mem_singleton.mp h_2)
              · rcases Finset.mem_insert.mp hz3 with ha | hz4
                · rcases Finset.mem_insert.mp hm with h_1 | h_2
                  · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1 (ha ▸ h_1)
                  · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2 (ha ▸ Finset.mem_singleton.mp h_2)
                · rcases Finset.mem_insert.mp hz4 with hb | hc
                  · rcases Finset.mem_insert.mp hm with h_1 | h_2
                    · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1 (hb ▸ h_1)
                    · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2 (hb ▸ Finset.mem_singleton.mp h_2)
                  · have hcc := Finset.mem_singleton.mp hc
                    rcases Finset.mem_insert.mp hm with h_1 | h_2
                    · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1 (hcc ▸ h_1)
                    · exact (h_idx_contra (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2 (hcc ▸ Finset.mem_singleton.mp h_2)
        have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
        have hne1 : G.dist u z ≠ 1 := fun h1 => hnz_u ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
        have hle4 := hecc4 z
        have hcases : G.dist u z = 2 ∨ G.dist u z = 3 ∨ G.dist u z = 4 := by omega
        rcases hcases with hd2 | hd3 | hd4
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact hd2))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨mem_distLayer.mpr hd3, hzP⟩))
        · exact Finset.mem_union_right _ (mem_distLayer.mpr hd4)
      -- `{p_{i₁-1}, p_{i₁+1}, p_{i₂+1}} ⊆ secondNeighbors G u \ S6`, so `(S6 ∩ secondNeighbors G u).card ≤ 1`!
      have hmid_in_N2 : {p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ + 1)} ⊆
          secondNeighbors G u := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
              (heq ▸ Walk.getVert_mem_support p _),
            hu_nadj (i₁ - 1) (by omega) (by omega) (by omega),
            p.getVert i₁, hui₁, hp_adj_pred i₁ (by omega) (by omega)⟩
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                (heq ▸ Walk.getVert_mem_support p _),
              hu_nadj (i₁ + 1) (by omega) (by omega) (by omega),
              p.getVert i₁, hui₁, hp_adj_succ i₁ (by omega)⟩
          · rw [Finset.mem_singleton.mp hy2]
            exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                (heq ▸ Walk.getVert_mem_support p _),
              hu_nadj (i₂ + 1) (by omega) (by omega) (by omega),
              p.getVert i₂, hui₂, hp_adj_succ i₂ (by omega)⟩
      have hmid_card : ({p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ + 1)} : Finset α).card = 3 := by
        have h_ab : p.getVert (i₁ - 1) ≠ p.getVert (i₁ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h_ac : p.getVert (i₁ - 1) ≠ p.getVert (i₂ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h_bc : p.getVert (i₁ + 1) ≠ p.getVert (i₂ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        rw [Finset.card_insert_of_notMem (by simp [h_ab, h_ac]), Finset.card_pair h_bc]
      have hmid_disj : Disjoint S6 {p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ + 1)} := by
        rw [Finset.disjoint_left]
        intro y hyS hyM
        have hy_not : ∀ j, 3 ≤ j → j ≤ L - 3 → p.getVert j ∉ S6 := fun j hj1 hj2 hm => by
          rcases Finset.mem_insert.mp hm with h0 | hm1
          · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
          · rcases Finset.mem_insert.mp hm1 with h1 | hm2
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
            · rcases Finset.mem_insert.mp hm2 with h2 | hm3
              · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
              · rcases Finset.mem_insert.mp hm3 with ha | hm4
                · have := getVert_inj_of_isPath hp (by omega) (by omega) ha; omega
                · rcases Finset.mem_insert.mp hm4 with hb | hc
                  · have := getVert_inj_of_isPath hp (by omega) (by omega) hb; omega
                  · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp hc); omega
        rcases Finset.mem_insert.mp hyM with rfl | hyM1
        · exact hy_not (i₁ - 1) (by omega) (by omega) hyS
        · rcases Finset.mem_insert.mp hyM1 with rfl | hyM2
          · exact hy_not (i₁ + 1) (by omega) (by omega) hyS
          · rw [Finset.mem_singleton.mp hyM2] at hyS
            exact hy_not (i₂ + 1) (by omega) (by omega) hyS
      -- Now count `S₆`: `(S6 ∩ secondNeighbors G u).card + (S6 ∩ L_4(u)).card ≤ 4 - 3 = 1`!!
      have hS6_even : (S6 ∩ (secondNeighbors G u ∪ distLayer G u 4)).card ≤ 1 := by
        have hsub_pos : (S6 ∩ (secondNeighbors G u ∪ distLayer G u 4)) ∪
            {p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ + 1)} ⊆
            secondNeighbors G u ∪ distLayer G u 4 := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact (Finset.mem_inter.mp hy1).2
          · exact Finset.mem_union_left _ (hmid_in_N2 hy2)
        have hdisj_union : Disjoint (S6 ∩ (secondNeighbors G u ∪ distLayer G u 4))
            {p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ + 1)} :=
          Disjoint.mono_left Finset.inter_subset_left hmid_disj
        have hcard_pos := card_secondNeighbors_add_distLayer_four_le G h hσ u
        have hunion_le : (secondNeighbors G u ∪ distLayer G u 4).card ≤ 4 := by
          have := (Finset.card_union_le (secondNeighbors G u) (distLayer G u 4)).trans hcard_pos
          omega
        have hc := (Finset.card_le_card hsub_pos).trans hunion_le
        rw [Finset.card_union_of_disjoint hdisj_union, hmid_card] at hc
        omega
      have hS6_sub2 : S6 ⊆ (S6 ∩ (secondNeighbors G u ∪ distLayer G u 4)) ∪
          (distLayer G u 3 ∩ Pset) := by
        intro z hz
        have hc := hS6_cover hz
        rw [Finset.mem_union, Finset.mem_union] at hc
        rcases hc with (h2 | h3) | h4
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_left _ h2⟩)
        · exact Finset.mem_union_right _ h3
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_union_right _ h4⟩)
      have hc := (Finset.card_le_card hS6_sub2).trans (Finset.card_union_le _ _)
      omega
    -- NOW SPLIT INTO SUBCASE 1a (`i₁ + 2 < i₂`) AND SUBCASE 1b (`i₂ = i₁ + 2`).
    by_cases hi₁₂_gap : i₁ + 2 < i₂
    · -- **SUBCASE 1a: `i₁ + 2 < i₂`**.
      -- `p_{i₁-1}, p_{i₁+1}, p_{i₂-1}, p_{i₂+1}` are 4 distinct vertices in `secondNeighbors G u ∩ Pset`!
      let M4 : Finset α :=
        {p.getVert (i₁ - 1), p.getVert (i₁ + 1), p.getVert (i₂ - 1), p.getVert (i₂ + 1)}
      have hM4_card : M4.card = 4 := by
        have h1 : p.getVert (i₁ - 1) ≠ p.getVert (i₁ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h2 : p.getVert (i₁ - 1) ≠ p.getVert (i₂ - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h3 : p.getVert (i₁ - 1) ≠ p.getVert (i₂ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h4 : p.getVert (i₁ + 1) ≠ p.getVert (i₂ - 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h5 : p.getVert (i₁ + 1) ≠ p.getVert (i₂ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h6 : p.getVert (i₂ - 1) ≠ p.getVert (i₂ + 1) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
            Finset.card_insert_of_notMem (by simp [h4, h5]),
            Finset.card_pair h6]
      have hM4_sub : M4 ⊆ secondNeighbors G u := fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
              (heq ▸ Walk.getVert_mem_support p _),
            hu_nadj (i₁ - 1) (by omega) (by omega) (by omega),
            p.getVert i₁, hui₁, hp_adj_pred i₁ (by omega) (by omega)⟩
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                (heq ▸ Walk.getVert_mem_support p _),
              hu_nadj (i₁ + 1) (by omega) (by omega) (by omega),
              p.getVert i₁, hui₁, hp_adj_succ i₁ (by omega)⟩
          · rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                  (heq ▸ Walk.getVert_mem_support p _),
                hu_nadj (i₂ - 1) (by omega) (by omega) (by omega),
                p.getVert i₂, hui₂, hp_adj_pred i₂ (by omega) hi₂_le⟩
            · rw [Finset.mem_singleton.mp hy3]
              exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                  (heq ▸ Walk.getVert_mem_support p _),
                hu_nadj (i₂ + 1) (by omega) (by omega) (by omega),
                p.getVert i₂, hui₂, hp_adj_succ i₂ (by omega)⟩
      have hN2_le4 := card_secondNeighbors_le_sigma G h hσ u
      have hN2_eq4 : (secondNeighbors G u).card = 4 := by
        have := Finset.card_le_card hM4_sub
        omega
      have hN2_eqM4 : secondNeighbors G u = M4 :=
        (Finset.eq_of_subset_of_card_le hM4_sub (by omega)).symm
      have hecc3 : ∀ v, G.dist u v ≤ 3 :=
        ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2_eq4, hσ4])
      have hUniv : ∀ v ∈ H, v ≠ u → G.Adj u v :=
        univ_adj_of_secondNeighbors_complComp_empty G hu fun w hwH hwN2 => by
          rw [hN2_eqM4] at hwN2
          have hw_nmem : w ∉ p.support := complComp_disjoint_support hwH
          rcases Finset.mem_insert.mp hwN2 with rfl | h1
          · exact hw_nmem (Walk.getVert_mem_support p _)
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hw_nmem (Walk.getVert_mem_support p _)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact hw_nmem (Walk.getVert_mem_support p _)
              · exact hw_nmem ((Finset.mem_singleton.mp h3) ▸ Walk.getVert_mem_support p _)
      have hA_sub : attachSet G p H ⊆ pathNbrs G p u := fun y hy => by
        obtain ⟨hy_supp, v, hvH, hvy⟩ := mem_attachSet.mp hy
        by_cases hvu : v = u
        · exact mem_pathNbrs.mpr ⟨hvu ▸ hvy, hy_supp⟩
        · have huv := hUniv v hvH hvu
          obtain ⟨h1a, h1b, h2a, h2b⟩ := hNH_nadj_adj v hvH huv
          have hyN2 : y ∉ secondNeighbors G u := fun hy2 => by
            rw [hN2_eqM4] at hy2
            rcases Finset.mem_insert.mp hy2 with rfl | hy1
            · exact h1a hvy
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2'
              · exact h1b hvy
              · rcases Finset.mem_insert.mp hy2' with rfl | hy3
                · exact h2a hvy
                · exact h2b ((Finset.mem_singleton.mp hy3) ▸ hvy)
          by_cases huy : G.Adj u y
          · exact mem_pathNbrs.mpr ⟨huy, hy_supp⟩
          · have hyu : y ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hy_supp)
            exact absurd (mem_secondNeighbors.mpr ⟨hyu, huy, v, huv, hvy⟩) hyN2
      have hN2P_le : (secondNeighbors G u ∩ Pset).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
      have hL4_le : (distLayer G u 4).card ≤ 4 - (secondNeighbors G u).card := by
        have := card_secondNeighbors_add_distLayer_four_le G h hσ u
        omega
      exact h_univ_cover_contra hUniv hA_sub (fun v => (hecc3 v).trans (by omega)) hN2P_le hL4_le
    · -- **SUBCASE 1b: `i₂ = i₁ + 2`**.
      have hi2_eq : i₂ = i₁ + 2 := by omega
      subst hi2_eq
      let m := p.getVert (i₁ + 1)
      have hm_supp : m ∈ p.support := Walk.getVert_mem_support p (i₁ + 1)
      have hm_nadj_u : ¬ G.Adj u m := hu_nadj (i₁ + 1) (by omega) (by omega) (by omega)
      have hM3_sub : ({p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)} : Finset α) ⊆ secondNeighbors G u := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
              (heq ▸ Walk.getVert_mem_support p _),
            hu_nadj (i₁ - 1) (by omega) (by omega) (by omega),
            p.getVert i₁, hui₁, hp_adj_pred i₁ (by omega) (by omega)⟩
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu (heq ▸ hm_supp),
              hm_nadj_u, p.getVert i₁, hui₁, hp_adj_succ i₁ (by omega)⟩
          · rw [Finset.mem_singleton.mp hy2]
            exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu
                (heq ▸ Walk.getVert_mem_support p _),
              hu_nadj (i₁ + 3) (by omega) (by omega) (by omega),
              p.getVert (i₁ + 2), hui₂, hp_adj_succ (i₁ + 2) (by omega)⟩
      have hM3_card : ({p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)} : Finset α).card = 3 := by
        have h1 : p.getVert (i₁ - 1) ≠ m := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h2 : p.getVert (i₁ - 1) ≠ p.getVert (i₁ + 3) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        have h3 : m ≠ p.getVert (i₁ + 3) := fun h => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      have hN2_ge3 : 3 ≤ (secondNeighbors G u).card := by
        have := Finset.card_le_card hM3_sub
        omega
      have hecc4 : ∀ v, G.dist u v ≤ 4 :=
        ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one G h hσ h2conn (by omega)
      -- No vertex of `H` is adjacent to `m`.
      have hm_nadj_H : ∀ v ∈ H, ¬ G.Adj v m := by
        intro v hv hvm
        by_cases hvu : v = u
        · exact hm_nadj_u (hvu ▸ hvm)
        · obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
          have hq_pos : 1 ≤ q.length := by
            rcases q with _ | _
            · exact False.elim (hvu rfl)
            · simp
          have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path hq_disj
            (by omega : i₁ < i₁ + 1) (by omega) hui₁ hvm
          omega
      -- `m` cannot be adjacent to `p_{i₁-1}` or `p_{i₁+3}` (either gives a path of length `L + 1`).
      have hm_nadj_left : ¬ G.Adj m (p.getVert (i₁ - 1)) := by
        intro hml
        -- `a ⇝ p_{i₁-1} → m → p_{i₁} → u → p_{i₁+2} ⇝ b`
        obtain ⟨q₁, _, hq₁, _, hlen₁, _, hsub₁, _, hidx₁, _⟩ :=
          walk_split_at_index p hp (by omega : i₁ - 1 ≤ p.length)
        obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, hidx₂⟩ :=
          walk_split_at_index p hp (by omega : i₁ + 2 ≤ p.length)
        have hm_left := (hp_adj_pred i₁ (by omega) (by omega)).symm -- `p_{i₁-1} ~ p_{i₁}`
        have hstep_m_i1 : G.Adj m (p.getVert i₁) := (hp_adj_succ i₁ (by omega)).symm
        let tail : G.Walk m b :=
          Walk.cons hstep_m_i1 (Walk.cons hui₁.symm (Walk.cons hui₂ q₂))
        have h_not_q2 : ∀ j, j ≤ i₁ + 1 → p.getVert j ∉ q₂.support := fun j hj hm2 => by
          obtain ⟨k, hk1, hk2, heq⟩ := hidx₂ _ hm2
          have := getVert_inj_of_isPath hp (by omega) hk2 heq
          omega
        have htail_isPath : tail.IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨⟨hq₂, fun hmem => complComp_disjoint_support hu (hsub₂ _ hmem)⟩,
              fun hmem => ?_⟩, fun hmem => ?_⟩
          · rw [Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with h1 | h2
            · exact complComp_disjoint_support hu (h1 ▸ Walk.getVert_mem_support p i₁)
            · exact h_not_q2 i₁ (by omega) h2
          · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hmem
            rcases hmem with h1 | h2 | h3
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
            · exact complComp_disjoint_support hu (h2 ▸ hm_supp)
            · exact h_not_q2 (i₁ + 1) (by omega) h3
        have hfull_isPath : (q₁.append (Walk.cons hml.symm tail)).IsPath := by
          refine walk_append_isPath q₁ (Walk.cons hml.symm tail) hq₁ ?_ ?_
          · rw [Walk.cons_isPath_iff]
            refine ⟨htail_isPath, fun hmem => ?_⟩
            rw [Walk.support_cons, Walk.support_cons, Walk.support_cons] at hmem
            rcases List.mem_cons.mp hmem with h1 | hmem1
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
            · rcases List.mem_cons.mp hmem1 with h2 | hmem2
              · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
              · rcases List.mem_cons.mp hmem2 with h3 | h4
                · exact complComp_disjoint_support hu (h3 ▸ Walk.getVert_mem_support p _)
                · exact h_not_q2 (i₁ - 1) (by omega) h4
          · intro w hw₁ hw₂
            rw [Walk.support_cons, List.mem_cons] at hw₂
            rcases hw₂ with rfl | hwt
            · rfl
            · obtain ⟨j, hj, rfl⟩ := hidx₁ w hw₁
              rw [Walk.support_cons, Walk.support_cons, Walk.support_cons,
                  List.mem_cons, List.mem_cons, List.mem_cons] at hwt
              rcases hwt with h1 | h2 | h3 | h4
              · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
              · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
              · exact False.elim (complComp_disjoint_support hu (h3 ▸ Walk.getVert_mem_support p j))
              · exact False.elim (h_not_q2 j (by omega) h4)
        have hle := hmax a b _ hfull_isPath
        have hlen_full : (q₁.append (Walk.cons hml.symm tail)).length =
            (i₁ - 1) + 4 + (p.length - (i₁ + 2)) := by
          simp [Walk.length_append, tail, hlen₁, hlen₂]; omega
        omega
      have hm_nadj_right : ¬ G.Adj m (p.getVert (i₁ + 3)) := by
        intro hmr
        -- `a ⇝ p_{i₁} → u → p_{i₁+2} → m → p_{i₁+3} ⇝ b`
        obtain ⟨q₁, _, hq₁, _, hlen₁, _, hsub₁, _, hidx₁, _⟩ :=
          walk_split_at_index p hp (by omega : i₁ ≤ p.length)
        obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, hidx₂⟩ :=
          walk_split_at_index p hp (by omega : i₁ + 3 ≤ p.length)
        have hstep_i2_m : G.Adj (p.getVert (i₁ + 2)) m := hp_adj_pred (i₁ + 2) (by omega) (by omega)
        let tail : G.Walk (p.getVert i₁) b :=
          Walk.cons hui₁.symm (Walk.cons hui₂ (Walk.cons hstep_i2_m (Walk.cons hmr q₂)))
        have h_not_q2 : ∀ j, j ≤ i₁ + 2 → p.getVert j ∉ q₂.support := fun j hj hm2 => by
          obtain ⟨k, hk1, hk2, heq⟩ := hidx₂ _ hm2
          have := getVert_inj_of_isPath hp (by omega) hk2 heq; omega
        have htail_isPath : tail.IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨⟨⟨hq₂, fun hm => h_not_q2 (i₁ + 1) (by omega) hm⟩,
              fun hm => ?_⟩, fun hm => ?_⟩, fun hm => ?_⟩
          · rw [Walk.support_cons, List.mem_cons] at hm
            rcases hm with h1 | h2
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
            · exact h_not_q2 (i₁ + 2) (by omega) h2
          · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hm
            rcases hm with h1 | h2 | h3
            · exact complComp_disjoint_support hu (h1 ▸ Walk.getVert_mem_support p _)
            · exact complComp_disjoint_support hu (h2 ▸ hm_supp)
            · exact complComp_disjoint_support hu (hsub₂ _ h3)
          · rw [Walk.support_cons, Walk.support_cons, Walk.support_cons,
                List.mem_cons, List.mem_cons, List.mem_cons] at hm
            rcases hm with h1 | h2 | h3 | h4
            · exact complComp_disjoint_support hu (h1 ▸ Walk.getVert_mem_support p _)
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
            · have := getVert_inj_of_isPath hp (by omega) (by omega) h3; omega
            · exact h_not_q2 i₁ (by omega) h4
        have hfull_isPath : (q₁.append tail).IsPath := by
          refine walk_append_isPath q₁ tail hq₁ htail_isPath ?_
          intro w hw₁ hw₂
          obtain ⟨j, hj, rfl⟩ := hidx₁ w hw₁
          rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_cons,
              List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons] at hw₂
          rcases hw₂ with h0 | h1 | h2 | h3 | h4
          · exact h0
          · exact False.elim (complComp_disjoint_support hu (h1 ▸ Walk.getVert_mem_support p j))
          · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
          · have := getVert_inj_of_isPath hp (by omega) (by omega) h3; omega
          · exact False.elim (h_not_q2 j (by omega) h4)
        have hle := hmax a b _ hfull_isPath
        have hlen_full : (q₁.append tail).length = i₁ + 4 + (p.length - (i₁ + 3)) := by
          simp [Walk.length_append, tail, hlen₁, hlen₂]; omega
        omega
      -- Now split on whether `N_2(u) ∩ H` is empty or nonempty!
      by_cases hN2H_empty : (secondNeighbors G u ∩ H).card = 0
      · -- **Branch 1b-I (`N_2(u) ∩ H = ∅`)**: `hUniv` holds!
        have hN2H_none : ∀ w ∈ H, w ∉ secondNeighbors G u := fun w hwH hwN2 => by
          have : 0 < (secondNeighbors G u ∩ H).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwN2, hwH⟩⟩
          omega
        have hUniv := univ_adj_of_secondNeighbors_complComp_empty G hu hN2H_none
        by_cases hA_sub : attachSet G p H ⊆ pathNbrs G p u
        · have hN2P_le : (secondNeighbors G u ∩ Pset).card ≤ 4 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (card_secondNeighbors_le_sigma G h hσ u |>.trans (by omega))
          have hL4_le : (distLayer G u 4).card ≤ 4 - (secondNeighbors G u).card := by
            have := card_secondNeighbors_add_distLayer_four_le G h hσ u
            omega
          exact h_univ_cover_contra hUniv hA_sub hecc4 hN2P_le hL4_le
        · -- There is `y ∈ attachSet G p H \ pathNbrs G p u`, so `y ∈ secondNeighbors G u`, `|N_2(u)| = 4`, `ecc(u) ≤ 3`.
          rw [Finset.not_subset] at hA_sub
          obtain ⟨y, hyA, hy_nP⟩ := hA_sub
          obtain ⟨hy_supp, v, hvH, hvy⟩ := mem_attachSet.mp hyA
          have hvu : v ≠ u := fun heq => hy_nP (mem_pathNbrs.mpr ⟨heq ▸ hvy, hy_supp⟩)
          have huv := hUniv v hvH hvu
          have hy_ne_u : y ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hy_supp)
          have hnuy : ¬ G.Adj u y := fun hadj => hy_nP (mem_pathNbrs.mpr ⟨hadj, hy_supp⟩)
          have hyN2 : y ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨hy_ne_u, hnuy, v, huv, hvy⟩
          obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp
          obtain ⟨h1a, h1b, h2a, h2b⟩ := hNH_nadj_adj v hvH huv
          have hy_nmem_M3 : p.getVert j ∉ ({p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)} : Finset α) := fun hm3 => by
            rcases Finset.mem_insert.mp hm3 with heq | hm3'
            · exact h1a (heq ▸ hvy)
            · rcases Finset.mem_insert.mp hm3' with heq | heq'
              · dsimp only [m] at heq; exact h1b (heq ▸ hvy)
              · exact h2b ((Finset.mem_singleton.mp heq') ▸ hvy)
          let M4 : Finset α := insert (p.getVert j) {p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)}
          have hM4_sub : M4 ⊆ secondNeighbors G u := Finset.insert_subset_iff.mpr ⟨hyN2, hM3_sub⟩
          have hM4_card : M4.card = 4 := by
            rw [Finset.card_insert_of_notMem hy_nmem_M3, hM3_card]
          have hN2_le4 := card_secondNeighbors_le_sigma G h hσ u
          have hN2_eq4 : (secondNeighbors G u).card = 4 := by
            have := Finset.card_le_card hM4_sub; omega
          have hN2_eqM4 : secondNeighbors G u = M4 :=
            (Finset.eq_of_subset_of_card_le hM4_sub (by omega)).symm
          have hecc3 : ∀ z, G.dist u z ≤ 3 :=
            ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2_eq4, hσ4])
          -- `A ⊆ {p_{i₁}, p_{i₁+2}, p_j}`!
          have hA_sub3 : attachSet G p H ⊆ {p.getVert i₁, p.getVert (i₁ + 2), p.getVert j} := by
            intro z hzA
            obtain ⟨hz_supp, w, hwH, hwz⟩ := mem_attachSet.mp hzA
            by_cases huz : G.Adj u z
            · have hzP := mem_pathNbrs.mpr ⟨huz, hz_supp⟩
              rw [hNPu_eq'] at hzP
              rcases Finset.mem_insert.mp hzP with h1 | h2
              · exact h1 ▸ Finset.mem_insert_self _ _
              · exact (Finset.mem_singleton.mp h2) ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · have hwu : w ≠ u := fun heq => huz (heq ▸ hwz)
              have huw := hUniv w hwH hwu
              have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
              have hzN2 : z ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨hzu, huz, w, huw, hwz⟩
              rw [hN2_eqM4] at hzN2
              obtain ⟨wa, wb, _, wd⟩ := hNH_nadj_adj w hwH huw
              rcases Finset.mem_insert.mp hzN2 with h0 | hzN2'
              · exact h0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · rcases Finset.mem_insert.mp hzN2' with h1 | hzN2''
                · exact absurd (h1 ▸ hwz) wa
                · rcases Finset.mem_insert.mp hzN2'' with h2 | h3
                  · dsimp only [m] at h2; exact absurd (h2 ▸ hwz) wb
                  · exact absurd ((Finset.mem_singleton.mp h3) ▸ hwz) wd
          -- Bounds on `j`: `v` starts a length-2 path -> `3 ≤ j ∧ j + 3 ≤ L`; gap from `i₁, i₁+2` -> `j + 3 ≤ i₁ ∨ i₁ + 5 ≤ j`.
          obtain ⟨v', hv'H, v'', hv''H, hva, hvb, hvc, hvv', hv'v''⟩ :=
            exists_path_len_two_from_mem_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hvH
          let qv : G.Walk v v'' := Walk.cons hvv' (Walk.cons hv'v'' .nil)
          have hqv_path : qv.IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.nil, by simp [hvb]⟩, by simp [hva, hvc]⟩
          have hqv_disj : ∀ z ∈ qv.support, z ∉ p.support := fun z hz => by
            rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hvH
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact complComp_disjoint_support hv'H
              · have hzw : z = v'' := by simpa using hz''
                exact complComp_disjoint_support (hzw ▸ hv''H)
          have hj_ge3 : 3 ≤ j := by
            have := longestPath_index_ge_pathLen_add_one hmax hp hlen hqv_path hqv_disj hj_le hvy
            simpa [qv] using this
          have hj_le' : j + 3 ≤ L := by
            have hidx := longestPath_index_add_pathLen_add_one_le hmax hp hlen hqv_path hqv_disj hj_le hvy
            simp only [qv, Walk.length_cons, Walk.length_nil] at hidx
            omega
          have hj_neq : j ≠ i₁ ∧ j ≠ i₁ + 2 := by
            refine ⟨fun heq => hnuy (heq ▸ hui₁), fun heq => hnuy (heq ▸ hui₂)⟩
          have hj_gap : j + 3 ≤ i₁ ∨ i₁ + 5 ≤ j := by
            rcases Nat.lt_or_gt_of_ne hj_neq.1 with hlt | hgt
            · left
              exact longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv.symm)
                (fun z hz => by
                  rw [Walk.support_cons, Walk.support_nil] at hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact complComp_disjoint_support hvH
                  · have hzw : z = u := by simpa using hz'
                    exact complComp_disjoint_support (hzw ▸ hu))
                hlt (by omega) hvy hui₁
            · right
              have hgt2 : i₁ + 2 < j := by
                have hne2 := hj_neq.2.symm
                by_contra hle
                have hi1j : j = i₁ + 1 := by omega
                exact h1b (hi1j ▸ hvy)
              exact longestPath_gap_ge_pathLen_add_two hmax hp hlen (isPath_edge huv)
                (fun z hz => by
                  rw [Walk.support_cons, Walk.support_nil] at hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact complComp_disjoint_support hu
                  · have hzw : z = v := by simpa using hz'
                    exact complComp_disjoint_support (hzw ▸ hvH))
                hgt2 hj_le hui₂ hvy
          have hL11 : 11 ≤ L := by omega
          -- Count `distLayer G u 3 ∩ Pset`: `Pset` minus `(N_P(u) ∪ M4)` has size `L + 1 - 6 = L - 5 ≥ 6`!
          let L3P := distLayer G u 3 ∩ Pset
          have hL3P_sub_Pset : Pset \ (pathNbrs G p u ∪ M4) ⊆ L3P := fun z hz => by
            obtain ⟨hzP, hz_not⟩ := Finset.mem_sdiff.mp hz
            rw [Finset.mem_union] at hz_not
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
            have hnzu : ¬ G.Adj u z := fun hadj => hz_not (Or.inl (mem_pathNbrs.mpr ⟨hadj, hz_supp⟩))
            have hz_nN2 : z ∉ secondNeighbors G u := fun h => hz_not (Or.inr (hN2_eqM4 ▸ h))
            have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
            have hne1 : G.dist u z ≠ 1 := fun h1 => hnzu ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
            have hne2 : G.dist u z ≠ 2 := fun h2 =>
              hz_nN2 (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2)
            have hle3 := hecc3 z
            exact Finset.mem_inter.mpr ⟨mem_distLayer.mpr (by omega), hzP⟩
          have hL3P_ge : L - 5 ≤ L3P.card := by
            have hu_union : (pathNbrs G p u ∪ M4).card ≤ 6 :=
              (Finset.card_union_le _ _).trans (by rw [hu_dP, hM4_card])
            have hc := Finset.card_le_card hL3P_sub_Pset
            have hs := Finset.card_le_card_sdiff_add_card (s := Pset) (t := pathNbrs G p u ∪ M4)
            omega
          -- Cover `L3P ⊆ (N_2(p_{i₁}) ∩ L3P) ∪ (N_2(p_{i₁+2}) ∩ L3P) ∪ (N_2(v) ∩ L3P)`!
          have hL3P_cover : L3P ⊆ (secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
              (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P) ∪ (secondNeighbors G v ∩ L3P) := by
            intro z hz
            obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
            have hnz_u : ¬ G.Adj u z := fun hadj => by
              have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hadj .nil)
              omega
            rcases L3_all_path_cover G h hu hz3 hz_supp with hzA | ⟨x, hx, hzN2⟩ | ⟨x, hxH, y, hy, hux, hxy, hyz, hzN2⟩
            · have hz3' := hA_sub3 hzA
              exfalso
              rcases Finset.mem_insert.mp hz3' with rfl | hz'
              · exact hnz_u hui₁
              · rcases Finset.mem_insert.mp hz' with rfl | hz''
                · exact hnz_u hui₂
                · have hzeq : z = p.getVert j := Finset.mem_singleton.mp hz''
                  have h2 : G.dist u z ≤ 2 := by
                    rw [hzeq]
                    simpa using SimpleGraph.dist_le (Walk.cons huv (Walk.cons hvy .nil))
                  omega
            · rw [hNPu_eq'] at hx
              rcases Finset.mem_insert.mp hx with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨h1 ▸ hzN2, hz⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(Finset.mem_singleton.mp h2) ▸ hzN2, hz⟩))
            · have hyA := (Finset.mem_inter.mp hy).1
              have hyN2 := (Finset.mem_inter.mp hy).2
              have hy3 := hA_sub3 hyA
              rcases Finset.mem_insert.mp hy3 with rfl | hy'
              · exact absurd hui₁ (mem_secondNeighbors.mp hyN2).2.1
              · rcases Finset.mem_insert.mp hy' with rfl | hy''
                · exact absurd hui₂ (mem_secondNeighbors.mp hyN2).2.1
                · have hy_eq : y = p.getVert j := Finset.mem_singleton.mp hy''
                  rw [hy_eq] at hyz
                  have hnvz : ¬ G.Adj v z := fun hadj => by
                    have h2 : G.dist u z ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons huv (Walk.cons hadj .nil))
                    omega
                  have hvz_ne : v ≠ z := fun heq => complComp_disjoint_support hvH (heq ▸ hz_supp)
                  have hzN2v : z ∈ secondNeighbors G v :=
                    mem_secondNeighbors.mpr ⟨hvz_ne.symm, hnvz, p.getVert j, hvy, hyz⟩
                  exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzN2v, hz⟩)
          -- Bound each of the three pieces by `≤ 2`!
          have h_pN2_le2 : ∀ k, k ≤ p.length → G.Adj u (p.getVert k) → 0 < k → k < p.length →
              (secondNeighbors G (p.getVert k) ∩ L3P).card ≤ 2 := by
            intro k hk hk_adj hk0 hkL
            have hNk := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
              hp_pos hw₀ hk0 hkL ⟨u, hu, hk_adj⟩
            let H_non := H.filter fun w => w ≠ u ∧ ¬ G.Adj w (p.getVert k)
            have hH_sub_er : H.erase u ⊆ (H.filter fun w => G.Adj w (p.getVert k)).erase u ∪ H_non := by
              intro w hw
              obtain ⟨hwu, hwH⟩ := Finset.mem_erase.mp hw
              by_cases hadj : G.Adj w (p.getVert k)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨hwH, hadj⟩⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwH, hwu, hadj⟩)
            have hu_in_Nk : u ∈ H.filter fun w => G.Adj w (p.getVert k) := Finset.mem_filter.mpr ⟨hu, hk_adj⟩
            have hNk_er : ((H.filter fun w => G.Adj w (p.getVert k)).erase u).card ≤ 1 := by
              rw [Finset.card_erase_of_mem hu_in_Nk]; dsimp only [H] at *; rw [hσ4] at hNk; omega
            have hHer_ge3 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; dsimp only [H] at *; omega
            have hHnon_ge2 : 2 ≤ H_non.card := by
              have := (Finset.card_le_card hH_sub_er).trans (Finset.card_union_le _ _); omega
            have hHnon_sub : H_non ⊆ secondNeighbors G (p.getVert k) := fun w hw => by
              obtain ⟨hwH, hwu, hnw⟩ := Finset.mem_filter.mp hw
              have hw_nmem : w ∉ p.support := complComp_disjoint_support hwH
              have hwk : w ≠ p.getVert k := fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p k)
              exact mem_secondNeighbors.mpr ⟨hwk, fun h => hnw h.symm, u, hk_adj.symm, hUniv w hwH hwu⟩
            have hdisj : Disjoint L3P H_non := by
              rw [Finset.disjoint_left]
              intro w hwL hwH
              have hwP := List.mem_toFinset.mp (Finset.mem_inter.mp hwL).2
              exact complComp_disjoint_support (Finset.mem_filter.mp hwH).1 hwP
            have hbound := card_secondNeighbors_inter_add_le G h hσ (p.getVert k) L3P H_non hHnon_sub hdisj
            omega
          have hN2_i1_le2 := h_pN2_le2 i₁ (by omega) hui₁ (by omega) (by omega)
          have hN2_i2_le2 := h_pN2_le2 (i₁ + 2) hi₂_le hui₂ (by omega) (by omega)
          -- Also `(secondNeighbors G v ∩ L3P).card ≤ 2`!
          have hv_not_L3P : ∀ k, k ≤ p.length → G.Adj u (p.getVert k) → p.getVert k ∉ L3P := fun k hk hku hmem => by
            have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hmem).1
            have h1 : G.dist u (p.getVert k) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hku .nil)
            omega
          have hN2_v_le2 : (secondNeighbors G v ∩ L3P).card ≤ 2 := by
            have hp_not_L3P : ∀ k, k ∈ ({i₁ - 1, i₁ + 1, i₁ + 3} : Finset ℕ) → p.getVert k ∉ L3P := fun k hk hmem => by
              have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hmem).1
              have hm3 : p.getVert k ∈ secondNeighbors G u := hM3_sub (by
                rcases Finset.mem_insert.mp hk with rfl | hk1
                · exact Finset.mem_insert_self _ _
                · rcases Finset.mem_insert.mp hk1 with rfl | hk2
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · exact (Finset.mem_singleton.mp hk2) ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer] at hm3
              omega
            by_cases hvi1 : G.Adj v (p.getVert i₁)
            · let S2 : Finset α := {p.getVert (i₁ - 1), m}
              have hS2_card : S2.card = 2 := Finset.card_pair fun h => by
                have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
              have hS2_sub : S2 ⊆ secondNeighbors G v := fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                      (heq ▸ Walk.getVert_mem_support p _), h1a, p.getVert i₁, hvi1, hp_adj_pred i₁ (by omega) (by omega)⟩
                · rw [Finset.mem_singleton.mp hz']
                  exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                      (heq ▸ hm_supp), h1b, p.getVert i₁, hvi1, hp_adj_succ i₁ (by omega)⟩
              have hdisj : Disjoint L3P S2 := by
                rw [Finset.disjoint_left]
                intro z hzL hzS
                rcases Finset.mem_insert.mp hzS with rfl | hz'
                · exact hp_not_L3P (i₁ - 1) (by simp) hzL
                · have hz_eq : z = p.getVert (i₁ + 1) := Finset.mem_singleton.mp hz'
                  exact hp_not_L3P (i₁ + 1) (by simp) (hz_eq ▸ hzL)
              have hb := card_secondNeighbors_inter_add_le G h hσ v L3P S2 hS2_sub hdisj
              omega
            · by_cases hvi2 : G.Adj v (p.getVert (i₁ + 2))
              · let S2 : Finset α := {m, p.getVert (i₁ + 3)}
                have hS2_card : S2.card = 2 := Finset.card_pair fun h => by
                  have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
                have hS2_sub : S2 ⊆ secondNeighbors G v := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                        (heq ▸ hm_supp), h1b, p.getVert (i₁ + 2), hvi2, hp_adj_pred (i₁ + 2) (by omega) (by omega)⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                        (heq ▸ Walk.getVert_mem_support p _), h2b, p.getVert (i₁ + 2), hvi2, hp_adj_succ (i₁ + 2) (by omega)⟩
                have hdisj : Disjoint L3P S2 := by
                  rw [Finset.disjoint_left]
                  intro z hzL hzS
                  rcases Finset.mem_insert.mp hzS with hz0 | hz'
                  · have hz_eq : z = p.getVert (i₁ + 1) := hz0
                    exact hp_not_L3P (i₁ + 1) (by simp) (hz_eq ▸ hzL)
                  · exact hp_not_L3P (i₁ + 3) (by simp) ((Finset.mem_singleton.mp hz') ▸ hzL)
                have hb := card_secondNeighbors_inter_add_le G h hσ v L3P S2 hS2_sub hdisj
                omega
              · let S2 : Finset α := {p.getVert i₁, p.getVert (i₁ + 2)}
                have hS2_card : S2.card = 2 := Finset.card_pair fun h => by
                  have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
                have hS2_sub : S2 ⊆ secondNeighbors G v := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                        (heq ▸ Walk.getVert_mem_support p _), hvi1, u, huv.symm, hui₁⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvH
                        (heq ▸ Walk.getVert_mem_support p _), hvi2, u, huv.symm, hui₂⟩
                have hdisj : Disjoint L3P S2 := by
                  rw [Finset.disjoint_left]
                  intro z hzL hzS
                  rcases Finset.mem_insert.mp hzS with rfl | hz'
                  · exact hv_not_L3P i₁ (by omega) hui₁ hzL
                  · exact hv_not_L3P (i₁ + 2) hi₂_le hui₂ ((Finset.mem_singleton.mp hz') ▸ hzL)
                have hb := card_secondNeighbors_inter_add_le G h hσ v L3P S2 hS2_sub hdisj
                omega
          by_cases hL12 : 12 ≤ L
          · have hcov : L3P.card ≤ 6 := (Finset.card_le_card hL3P_cover).trans
              ((Finset.card_union_le _ _).trans (by
                have := Finset.card_union_le (secondNeighbors G (p.getVert i₁) ∩ L3P)
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)
                omega))
            omega
          · -- `L = 11`: overlap at `p_{i₁-2}` (if `j = 3 ∧ i₁ = 6`) or `p_{i₁+4}` (if `i₁ = 3 ∧ j = 8`)!
            have hL11_eq : L = 11 := by omega
            have h_ov : (∃ x ∈ secondNeighbors G (p.getVert i₁) ∩ L3P,
                  x ∈ secondNeighbors G v ∩ L3P) ∨
                (∃ x ∈ secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P,
                  x ∈ secondNeighbors G v ∩ L3P) := by
              rcases hj_gap with hjL | hjR
              · left
                have hi1_eq : i₁ = 6 := by omega
                have hj_eq : j = 3 := by omega
                refine ⟨p.getVert 4, Finset.mem_inter.mpr ⟨?_, ?_⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                · -- `p_4 ∈ N_2(p_6)` because `p_6 ~ p_5 ~ p_4` and `p_4 ∈ L_3(u) -> ¬ p_6 ~ p_4`.
                  have hp4_L3 : p.getVert 4 ∈ L3P := by
                    apply hL3P_sub_Pset
                    rw [Finset.mem_sdiff]
                    refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 4), fun hm => ?_⟩
                    rw [Finset.mem_union] at hm
                    rcases hm with hm1 | hm2
                    · rw [hNPu_eq'] at hm1
                      rcases Finset.mem_insert.mp hm1 with h1 | h2
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
                    · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                      · rcases Finset.mem_insert.mp hm2' with h1 | hm2''
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                        · rcases Finset.mem_insert.mp hm2'' with h2 | h3
                          · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
                          · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h3); omega
                  have h4_ne_6 : p.getVert 4 ≠ p.getVert i₁ := fun h => by
                    have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
                  have hn64 : ¬ G.Adj (p.getVert i₁) (p.getVert 4) := fun hadj => by
                    have hd2 : G.dist u (p.getVert 4) ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons hui₁ (Walk.cons hadj .nil))
                    have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp4_L3).1
                    omega
                  have h65 : G.Adj (p.getVert i₁) (p.getVert 5) := by
                    have heq : i₁ = 6 := hi1_eq
                    rw [heq]; exact hp_adj_pred 6 (by omega) (by omega)
                  have h54 : G.Adj (p.getVert 5) (p.getVert 4) := hp_adj_pred 5 (by omega) (by omega)
                  exact mem_secondNeighbors.mpr ⟨h4_ne_6, hn64, p.getVert 5, h65, h54⟩
                · apply hL3P_sub_Pset
                  rw [Finset.mem_sdiff]
                  refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 4), fun hm => ?_⟩
                  rw [Finset.mem_union] at hm
                  rcases hm with hm1 | hm2
                  · rw [hNPu_eq'] at hm1
                    rcases Finset.mem_insert.mp hm1 with h1 | h2
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
                  · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                    · rcases Finset.mem_insert.mp hm2' with h1 | hm2''
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                      · rcases Finset.mem_insert.mp hm2'' with h2 | h3
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h3); omega
                · have hp4_L3 : p.getVert 4 ∈ L3P := by
                    apply hL3P_sub_Pset
                    rw [Finset.mem_sdiff]
                    refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 4), fun hm => ?_⟩
                    rw [Finset.mem_union] at hm
                    rcases hm with hm1 | hm2
                    · rw [hNPu_eq'] at hm1
                      rcases Finset.mem_insert.mp hm1 with h1 | h2
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
                    · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                      · rcases Finset.mem_insert.mp hm2' with h1 | hm2''
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                        · rcases Finset.mem_insert.mp hm2'' with h2 | h3
                          · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
                          · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h3); omega
                  have h4_ne_v : p.getVert 4 ≠ v := fun heq =>
                    complComp_disjoint_support hvH (heq ▸ Walk.getVert_mem_support p 4)
                  have hnv4 : ¬ G.Adj v (p.getVert 4) := fun hadj => by
                    have hd2 : G.dist u (p.getVert 4) ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons huv (Walk.cons hadj .nil))
                    have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp4_L3).1
                    omega
                  have hv3 : G.Adj v (p.getVert 3) := hj_eq ▸ hvy
                  have h34 : G.Adj (p.getVert 3) (p.getVert 4) := hp_adj_succ 3 (by omega)
                  exact mem_secondNeighbors.mpr ⟨h4_ne_v, hnv4, p.getVert 3, hv3, h34⟩
                · apply hL3P_sub_Pset
                  rw [Finset.mem_sdiff]
                  refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 4), fun hm => ?_⟩
                  rw [Finset.mem_union] at hm
                  rcases hm with hm1 | hm2
                  · rw [hNPu_eq'] at hm1
                    rcases Finset.mem_insert.mp hm1 with h1 | h2
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
                  · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                    · rcases Finset.mem_insert.mp hm2' with h1 | hm2''
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                      · rcases Finset.mem_insert.mp hm2'' with h2 | h3
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h3); omega
              · right
                have hi1_eq : i₁ = 3 := by omega
                have hj_eq : j = 8 := by omega
                have hp7_L3 : p.getVert 7 ∈ L3P := by
                  apply hL3P_sub_Pset
                  rw [Finset.mem_sdiff]
                  refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 7), fun hm => ?_⟩
                  rw [Finset.mem_union] at hm
                  rcases hm with hm1 | hm2
                  · rw [hNPu_eq'] at hm1
                    rcases Finset.mem_insert.mp hm1 with h1 | h2
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
                  · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                    · rcases Finset.mem_insert.mp hm2' with h1 | hm2''
                      · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                      · rcases Finset.mem_insert.mp hm2'' with h2 | h3
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) h2; omega
                        · have := getVert_inj_of_isPath hp (by omega) (by omega) (Finset.mem_singleton.mp h3); omega
                refine ⟨p.getVert 7, Finset.mem_inter.mpr ⟨?_, hp7_L3⟩, Finset.mem_inter.mpr ⟨?_, hp7_L3⟩⟩
                · have h7_ne_5 : p.getVert 7 ≠ p.getVert (i₁ + 2) := fun h => by
                    have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
                  have hn57 : ¬ G.Adj (p.getVert (i₁ + 2)) (p.getVert 7) := fun hadj => by
                    have hd2 : G.dist u (p.getVert 7) ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons hui₂ (Walk.cons hadj .nil))
                    have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp7_L3).1
                    omega
                  have h56 : G.Adj (p.getVert (i₁ + 2)) (p.getVert 6) := by
                    have heq : i₁ + 2 = 5 := by omega
                    rw [heq]; exact hp_adj_succ 5 (by omega)
                  exact mem_secondNeighbors.mpr ⟨h7_ne_5, hn57, p.getVert 6, h56, hp_adj_succ 6 (by omega)⟩
                · have h7_ne_v : p.getVert 7 ≠ v := fun heq =>
                    complComp_disjoint_support hvH (heq ▸ Walk.getVert_mem_support p 7)
                  have hnv7 : ¬ G.Adj v (p.getVert 7) := fun hadj => by
                    have hd2 : G.dist u (p.getVert 7) ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons huv (Walk.cons hadj .nil))
                    have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp7_L3).1
                    omega
                  exact mem_secondNeighbors.mpr ⟨h7_ne_v, hnv7, p.getVert 8, hj_eq ▸ hvy,
                    hp_adj_pred 8 (by omega) (by omega)⟩
            -- Strict overlap drops union size to `≤ 5 < 6 ≤ L3P.card`!
            have hunion_le5 : ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P) ∪
                (secondNeighbors G v ∩ L3P)).card ≤ 5 := by
              rcases h_ov with ⟨x, hx1, hxv⟩ | ⟨x, hx2, hxv⟩
              · have hx_in : x ∈ ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)) ∩ (secondNeighbors G v ∩ L3P) :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx1, hxv⟩
                have hpos : 1 ≤ (((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)) ∩ (secondNeighbors G v ∩ L3P)).card :=
                  Finset.card_pos.mpr ⟨x, hx_in⟩
                have hi := Finset.card_union_add_card_inter
                  ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪ (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P))
                  (secondNeighbors G v ∩ L3P)
                have h12 := Finset.card_union_le (secondNeighbors G (p.getVert i₁) ∩ L3P)
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)
                omega
              · have hx_in : x ∈ ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)) ∩ (secondNeighbors G v ∩ L3P) :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx2, hxv⟩
                have hpos : 1 ≤ (((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)) ∩ (secondNeighbors G v ∩ L3P)).card :=
                  Finset.card_pos.mpr ⟨x, hx_in⟩
                have hi := Finset.card_union_add_card_inter
                  ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪ (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P))
                  (secondNeighbors G v ∩ L3P)
                have h12 := Finset.card_union_le (secondNeighbors G (p.getVert i₁) ∩ L3P)
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)
                omega
            have := (Finset.card_le_card hL3P_cover).trans hunion_le5
            omega
      · -- **Branch 1b-II (`∃ q ∈ H, q ∈ secondNeighbors G u`)**.
        obtain ⟨q, hq_in⟩ := Finset.card_pos.mp (by omega : 0 < (secondNeighbors G u ∩ H).card)
        obtain ⟨hqN2, hqH⟩ := Finset.mem_inter.mp hq_in
        have hq_nmem_M3 : q ∉ ({p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)} : Finset α) := fun hm3 => by
          have hqn := complComp_disjoint_support hqH
          rcases Finset.mem_insert.mp hm3 with heq | hm3'
          · exact hqn (heq ▸ Walk.getVert_mem_support p _)
          · rcases Finset.mem_insert.mp hm3' with heq | heq'
            · exact hqn (heq ▸ hm_supp)
            · exact hqn ((Finset.mem_singleton.mp heq') ▸ Walk.getVert_mem_support p _)
        let M4 : Finset α := insert q {p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)}
        have hM4_sub : M4 ⊆ secondNeighbors G u := Finset.insert_subset_iff.mpr ⟨hqN2, hM3_sub⟩
        have hM4_card : M4.card = 4 := by rw [Finset.card_insert_of_notMem hq_nmem_M3, hM3_card]
        have hN2_le4 := card_secondNeighbors_le_sigma G h hσ u
        have hN2_eq4 : (secondNeighbors G u).card = 4 := by
          have := Finset.card_le_card hM4_sub; omega
        have hN2_eqM4 : secondNeighbors G u = M4 := (Finset.eq_of_subset_of_card_le hM4_sub (by omega)).symm
        have hecc3 : ∀ z, G.dist u z ≤ 3 :=
          ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2_eq4, hσ4])
        let L3P := distLayer G u 3 ∩ Pset
        let M3 : Finset α := {p.getVert (i₁ - 1), m, p.getVert (i₁ + 3)}
        have hM3_P : pathNbrs G p u ∪ M3 ⊆ Pset := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact List.mem_toFinset.mpr (mem_pathNbrs.mp hz1).2
          · dsimp only [Pset]; rw [List.mem_toFinset]
            rcases Finset.mem_insert.mp hz2 with rfl | h1
            · exact Walk.getVert_mem_support p _
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact hm_supp
              · exact (Finset.mem_singleton.mp h2) ▸ Walk.getVert_mem_support p _
        have hL3P_sub_Pset : Pset \ (pathNbrs G p u ∪ M3) ⊆ L3P := fun z hz => by
          obtain ⟨hzP, hz_not⟩ := Finset.mem_sdiff.mp hz
          rw [Finset.mem_union] at hz_not
          have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
          have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
          have hnzu : ¬ G.Adj u z := fun hadj => hz_not (Or.inl (mem_pathNbrs.mpr ⟨hadj, hz_supp⟩))
          have hz_nN2 : z ∉ secondNeighbors G u := fun h => by
            rw [hN2_eqM4] at h
            rcases Finset.mem_insert.mp h with rfl | hM
            · exact complComp_disjoint_support hqH hz_supp
            · exact hz_not (Or.inr hM)
          have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
          have hne1 : G.dist u z ≠ 1 := fun h1 => hnzu ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
          have hne2 : G.dist u z ≠ 2 := fun h2 =>
            hz_nN2 (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2)
          have hle3 := hecc3 z
          exact Finset.mem_inter.mpr ⟨mem_distLayer.mpr (by omega), hzP⟩
        have hL3P_ge : L - 4 ≤ L3P.card := by
          have hunion_le5 : (pathNbrs G p u ∪ M3).card ≤ 5 :=
            (Finset.card_union_le _ _).trans (by rw [hu_dP, hM3_card])
          have hs := Finset.card_le_card_sdiff_add_card (s := Pset) (t := pathNbrs G p u ∪ M3)
          have hc := Finset.card_le_card hL3P_sub_Pset
          omega
        -- Cover `L3P ⊆ (N_2(p_{i₁}) ∩ L3P) ∪ (N_2(p_{i₁+2}) ∩ L3P) ∪ (pathNbrs G p q ∩ L3P)`.
        have hL3P_cover : L3P ⊆ (secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
            (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P) ∪ (pathNbrs G p q ∩ L3P) := by
          intro z hz
          obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
          have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
          have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
          obtain ⟨qwalk, hqwalk_len⟩ := h.exists_walk_length_eq_dist u z
          have hlen3 : qwalk.length = 3 := hqwalk_len.trans hd3
          rcases qwalk with _ | ⟨hux, qw₁⟩
          · simp at hlen3
          rcases qw₁ with _ | ⟨hxy, qw₂⟩
          · simp at hlen3
          rcases qw₂ with _ | ⟨hyz, qw₃⟩
          · simp at hlen3
          have hq3_len : qw₃.length = 0 := by simpa using hlen3
          rcases qw₃ with _ | _
          · rename_i x y
            by_cases hxP : x ∈ p.support
            · have hx_PN : x ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨hux, hxP⟩
              have hzx : z ≠ x := fun heq => by
                have h1 : G.dist u x ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hux .nil)
                rw [← heq, hd3] at h1; omega
              have hnzx : ¬ G.Adj x z := fun hadj => by
                have h2 : G.dist u z ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hux (Walk.cons hadj .nil))
                omega
              have hzN2x : z ∈ secondNeighbors G x := mem_secondNeighbors.mpr ⟨hzx, hnzx, y, hxy, hyz⟩
              rw [hNPu_eq'] at hx_PN
              rcases Finset.mem_insert.mp hx_PN with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨h1 ▸ hzN2x, hz⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(Finset.mem_singleton.mp h2) ▸ hzN2x, hz⟩))
            · have hxH : x ∈ H := complComp_adj_mem hu hxP hux
              have hy_nP : y ∉ p.support := by
                intro hyP
                have hyu : y ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hyP)
                have hnuy : ¬ G.Adj u y := fun hadj => by
                  have h2 : G.dist u z ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
                  omega
                have hyN2 : y ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨hyu, hnuy, x, hux, hxy⟩
                rw [hN2_eqM4] at hyN2
                obtain ⟨wa, wb, _, wd⟩ := hNH_nadj_adj x hxH hux
                rcases Finset.mem_insert.mp hyN2 with h0 | hyM
                · exact complComp_disjoint_support hqH (h0 ▸ hyP)
                · rcases Finset.mem_insert.mp hyM with h1 | hyM'
                  · exact wa (h1 ▸ hxy)
                  · rcases Finset.mem_insert.mp hyM' with h2 | h3
                    · dsimp only [m] at h2; exact wb (h2 ▸ hxy)
                    · exact wd ((Finset.mem_singleton.mp h3) ▸ hxy)
              have hyH : y ∈ H := complComp_adj_mem hxH hy_nP hxy
              have hyu : y ≠ u := fun heq => by
                have huyz : G.Adj u z := heq ▸ hyz
                have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons huyz .nil)
                omega
              have hnuy : ¬ G.Adj u y := fun hadj => by
                have h2 : G.dist u z ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
                omega
              have hyN2 : y ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨hyu, hnuy, x, hux, hxy⟩
              rw [hN2_eqM4] at hyN2
              rcases Finset.mem_insert.mp hyN2 with hyq | hyM
              · exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨mem_pathNbrs.mpr ⟨hyq ▸ hyz, hz_supp⟩, hz⟩)
              · exfalso
                have hy_nmem := complComp_disjoint_support hyH
                rcases Finset.mem_insert.mp hyM with h1 | hyM'
                · exact hy_nmem (h1 ▸ Walk.getVert_mem_support p _)
                · rcases Finset.mem_insert.mp hyM' with h2 | h3
                  · exact hy_nmem (h2 ▸ hm_supp)
                  · exact hy_nmem ((Finset.mem_singleton.mp h3) ▸ Walk.getVert_mem_support p _)
          · simp at hq3_len
        -- Each of `N_2(p_{i₁}) ∩ L3P` and `N_2(p_{i₁+2}) ∩ L3P` has `≤ 3`, and their union has `≤ 4`!
        have hpN2_le3 : ∀ k, k ≤ p.length → G.Adj u (p.getVert k) → 0 < k → k < p.length →
            (secondNeighbors G (p.getVert k) ∩ L3P).card ≤ 3 := fun k hk hk_adj hk0 hkL => by
          have hb := card_pathN2_of_attach_le G h hσ h2conn hmax hp hlen hp_pos hw₀
            (by dsimp only [H]; omega : secondSmallestDegree G - 2 < H.card) hk0 hkL ⟨u, hu, hk_adj⟩
          have hsub : secondNeighbors G (p.getVert k) ∩ L3P ⊆
              (secondNeighbors G (p.getVert k)).filter (· ∈ p.support) := fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).1,
              List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).2⟩
          have hc := Finset.card_le_card hsub
          omega
        have hN2_i1_le3 := hpN2_le3 i₁ (by omega) hui₁ (by omega) (by omega)
        have hN2_i2_le3 := hpN2_le3 (i₁ + 2) hi₂_le hui₂ (by omega) (by omega)
        have h_pi_not_L3P : p.getVert i₁ ∉ L3P := fun hm => by
          have h1 : G.dist u (p.getVert i₁) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui₁ .nil)
          have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
        have h_pi2_not_L3P : p.getVert (i₁ + 2) ∉ L3P := fun hm => by
          have h1 : G.dist u (p.getVert (i₁ + 2)) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui₂ .nil)
          have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
        have h_pL_not_L3P : p.getVert (i₁ - 1) ∉ L3P := fun hm => by
          have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1
          have h2 : p.getVert (i₁ - 1) ∈ secondNeighbors G u := hM3_sub (by simp)
          rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer] at h2; omega
        have h_pR_not_L3P : p.getVert (i₁ + 3) ∉ L3P := fun hm => by
          have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1
          have h2 : p.getVert (i₁ + 3) ∈ secondNeighbors G u := hM3_sub (by simp)
          rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer] at h2; omega
        have h_side_drop : ∀ k₁ k₂ k_ext : ℕ, 0 < k₁ → k₁ < p.length →
            G.Adj u (p.getVert k₁) → G.Adj (p.getVert k₁) (p.getVert k₂) →
            G.Adj (p.getVert k₂) (p.getVert k_ext) → ¬ G.Adj (p.getVert k₁) (p.getVert k_ext) →
            p.getVert k_ext ≠ p.getVert k₁ → p.getVert k_ext ∉ L3P →
            (secondNeighbors G (p.getVert k₁) ∩ L3P).card ≤ 2 := by
          intro k₁ k₂ k_ext hk₁0 hk₁L hku h12 h2e hn1e hne hnotL3
          obtain ⟨vH, hvHH, hvHN2⟩ := exists_complComp_mem_secondNeighbors_of_attach G h hσ h2conn
            hmax hp hlen hp_pos hw₀ (by omega) hk₁0 hk₁L ⟨u, hu, hku⟩
          have hext_N2 : p.getVert k_ext ∈ secondNeighbors G (p.getVert k₁) :=
            mem_secondNeighbors.mpr ⟨hne, hn1e, p.getVert k₂, h12, h2e⟩
          let S2 : Finset α := {vH, p.getVert k_ext}
          have hS2_ne : vH ≠ p.getVert k_ext := fun heq =>
            complComp_disjoint_support hvHH (heq ▸ Walk.getVert_mem_support p k_ext)
          have hS2_card : S2.card = 2 := Finset.card_pair hS2_ne
          have hS2_sub : S2 ⊆ secondNeighbors G (p.getVert k₁) := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvHN2
            · exact (Finset.mem_singleton.mp hz') ▸ hext_N2
          have hdisj : Disjoint L3P S2 := by
            rw [Finset.disjoint_left]
            intro z hzL hzS
            rcases Finset.mem_insert.mp hzS with rfl | hz'
            · exact complComp_disjoint_support hvHH (List.mem_toFinset.mp (Finset.mem_inter.mp hzL).2)
            · exact hnotL3 ((Finset.mem_singleton.mp hz') ▸ hzL)
          have hb := card_secondNeighbors_inter_add_le G h hσ (p.getVert k₁) L3P S2 hS2_sub hdisj
          omega
        have hN2_pair_le4 : ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
            (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)).card ≤ 4 := by
          by_cases hadj12 : G.Adj (p.getVert i₁) (p.getVert (i₁ + 2))
          · -- Check `G.Adj p_{i₁} p_{i₁+3}` and `G.Adj p_{i₁+2} p_{i₁-1}`!
            -- Helper using `m`'s 3rd neighbor `t ∉ {p_{i₁}, p_{i₁+2}}`:
            have hm_third_contra : (secondNeighbors G (p.getVert i₁) ∩ L3P).card ≤ 2 ∨
                (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P).card ≤ 2 →
                ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∪
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)).card ≤ 4 := by
              intro hdrop
              have hm_deg : 3 ≤ G.degree m := hmin3 m
              have hm_nbr_card : 3 ≤ (G.neighborFinset m).card := by rwa [G.card_neighborFinset_eq_degree]
              have hm_pair_in : ({p.getVert i₁, p.getVert (i₁ + 2)} : Finset α) ⊆ G.neighborFinset m := by
                intro z hz
                rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact (hp_adj_succ i₁ (by omega)).symm
                · rw [Finset.mem_singleton.mp hz']
                  exact hp_adj_succ (i₁ + 1) (by omega)
              have h_er_pos : 0 < ((G.neighborFinset m).erase (p.getVert i₁) |>.erase (p.getVert (i₁ + 2))).card := by
                have h1 := hm_pair_in (Finset.mem_insert_self _ _)
                have h2 : p.getVert (i₁ + 2) ∈ (G.neighborFinset m).erase (p.getVert i₁) :=
                  Finset.mem_erase.mpr ⟨fun h => by
                    have := getVert_inj_of_isPath hp hi₂_le (by omega) h; omega,
                    hm_pair_in (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega
              obtain ⟨t, ht_er⟩ := Finset.card_pos.mp h_er_pos
              have hti2 : t ≠ p.getVert (i₁ + 2) := (Finset.mem_erase.mp ht_er).1
              have hti1 : t ≠ p.getVert i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).1
              have hmt : G.Adj m t := ((mem_neighborFinset G m t).mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht_er).2).2)
              have ht_nH : t ∉ H := fun htH => hm_nadj_H t htH hmt.symm
              by_cases htP : t ∈ Pset
              · have ht_supp : t ∈ p.support := List.mem_toFinset.mp htP
                have htu : t ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ ht_supp)
                have hntu : ¬ G.Adj u t := fun hadj => by
                  have hm := mem_pathNbrs.mpr ⟨hadj, ht_supp⟩
                  rw [hNPu_eq'] at hm
                  rcases Finset.mem_insert.mp hm with h1 | h2
                  · exact hti1 h1
                  · exact hti2 (Finset.mem_singleton.mp h2)
                have ht_nN2 : t ∉ secondNeighbors G u := fun hm2 => by
                  rw [hN2_eqM4] at hm2
                  rcases Finset.mem_insert.mp hm2 with rfl | hm2'
                  · exact ht_nH hqH
                  · rcases Finset.mem_insert.mp hm2' with rfl | hm2''
                    · exact hm_nadj_left hmt
                    · rcases Finset.mem_insert.mp hm2'' with rfl | heq
                      · exact G.loopless.irrefl _ hmt
                      · exact hm_nadj_right ((Finset.mem_singleton.mp heq) ▸ hmt)
                have ht_L3P : t ∈ L3P := by
                  have hpos : 0 < G.dist u t := h.pos_dist_of_ne htu.symm
                  have hne1 : G.dist u t ≠ 1 := fun h1 => hntu ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
                  have hne2 : G.dist u t ≠ 2 := fun h2 =>
                    ht_nN2 (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2)
                  have hle3 := hecc3 t
                  exact Finset.mem_inter.mpr ⟨mem_distLayer.mpr (by omega), htP⟩
                have hnt1 : ¬ G.Adj (p.getVert i₁) t := fun hadj => by
                  have hd2 : G.dist u t ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₁ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp ht_L3P).1; omega
                have hnt2 : ¬ G.Adj (p.getVert (i₁ + 2)) t := fun hadj => by
                  have hd2 : G.dist u t ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₂ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp ht_L3P).1; omega
                have ht1 : t ∈ secondNeighbors G (p.getVert i₁) ∩ L3P :=
                  Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hti1, hnt1, m, hp_adj_succ i₁ (by omega), hmt⟩, ht_L3P⟩
                have ht2 : t ∈ secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P :=
                  Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hti2, hnt2, m, (hp_adj_succ (i₁ + 1) (by omega)).symm, hmt⟩, ht_L3P⟩
                have hinter : 1 ≤ ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∩
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)).card :=
                  Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr ⟨ht1, ht2⟩⟩
                have hci := Finset.card_union_add_card_inter (secondNeighbors G (p.getVert i₁) ∩ L3P)
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)
                rcases hdrop with hle2 | hle2 <;> omega
              · -- `t ∉ Pset` and `t ∉ H`: `t` cannot be adjacent to `p_{i₁}` or `p_{i₁+2}` (else `t ∈ secondNeighbors G u`)!
                have hnut : ¬ G.Adj u t := fun hadj => by
                  have htP' : t ∉ p.support := fun hmem => htP (List.mem_toFinset.mpr hmem)
                  exact ht_nH (complComp_adj_mem hu htP' hadj)
                have hnt1 : ¬ G.Adj (p.getVert i₁) t := fun hadj => by
                  have htu : t ≠ u := fun heq => ht_nH (heq ▸ hu)
                  have htN2 : t ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨htu, hnut, p.getVert i₁, hui₁, hadj⟩
                  rw [hN2_eqM4] at htN2
                  rcases Finset.mem_insert.mp htN2 with rfl | hm2'
                  · exact ht_nH hqH
                  · rcases Finset.mem_insert.mp hm2' with rfl | hm2''
                    · exact htP (List.mem_toFinset.mpr (Walk.getVert_mem_support p _))
                    · rcases Finset.mem_insert.mp hm2'' with rfl | heq
                      · exact htP (List.mem_toFinset.mpr hm_supp)
                      · exact htP (List.mem_toFinset.mpr ((Finset.mem_singleton.mp heq) ▸ Walk.getVert_mem_support p _))
                have hnt2 : ¬ G.Adj (p.getVert (i₁ + 2)) t := fun hadj => by
                  have htu : t ≠ u := fun heq => ht_nH (heq ▸ hu)
                  have htN2 : t ∈ secondNeighbors G u := mem_secondNeighbors.mpr ⟨htu, hnut, p.getVert (i₁ + 2), hui₂, hadj⟩
                  rw [hN2_eqM4] at htN2
                  rcases Finset.mem_insert.mp htN2 with rfl | hm2'
                  · exact ht_nH hqH
                  · rcases Finset.mem_insert.mp hm2' with rfl | hm2''
                    · exact htP (List.mem_toFinset.mpr (Walk.getVert_mem_support p _))
                    · rcases Finset.mem_insert.mp hm2'' with rfl | heq
                      · exact htP (List.mem_toFinset.mpr hm_supp)
                      · exact htP (List.mem_toFinset.mpr ((Finset.mem_singleton.mp heq) ▸ Walk.getVert_mem_support p _))
                obtain ⟨vH1, hvH1, hv1N2⟩ := exists_complComp_mem_secondNeighbors_of_attach G h hσ h2conn
                  hmax hp hlen hp_pos hw₀ (by omega) (by omega) (by omega) ⟨u, hu, hui₁⟩
                obtain ⟨vH2, hvH2, hv2N2⟩ := exists_complComp_mem_secondNeighbors_of_attach G h hσ h2conn
                  hmax hp hlen hp_pos hw₀ (by omega) (by omega) (by omega : i₁ + 2 < p.length) ⟨u, hu, hui₂⟩
                have htN2_1 : t ∈ secondNeighbors G (p.getVert i₁) :=
                  mem_secondNeighbors.mpr ⟨hti1, hnt1, m, hp_adj_succ i₁ (by omega), hmt⟩
                have htN2_2 : t ∈ secondNeighbors G (p.getVert (i₁ + 2)) :=
                  mem_secondNeighbors.mpr ⟨hti2, hnt2, m, (hp_adj_succ (i₁ + 1) (by omega)).symm, hmt⟩
                have h_pair1 : (secondNeighbors G (p.getVert i₁) ∩ L3P).card ≤ 2 := by
                  let S2 : Finset α := {vH1, t}
                  have hS2_ne : vH1 ≠ t := fun heq => ht_nH (heq ▸ hvH1)
                  have hS2_card : S2.card = 2 := Finset.card_pair hS2_ne
                  have hS2_sub : S2 ⊆ secondNeighbors G (p.getVert i₁) := fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact hv1N2
                    · exact (Finset.mem_singleton.mp hz') ▸ htN2_1
                  have hdisj : Disjoint L3P S2 := by
                    rw [Finset.disjoint_left]; intro z hzL hzS
                    rcases Finset.mem_insert.mp hzS with rfl | hz'
                    · exact complComp_disjoint_support hvH1 (List.mem_toFinset.mp (Finset.mem_inter.mp hzL).2)
                    · exact htP ((Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hzL).2)
                  have hb := card_secondNeighbors_inter_add_le G h hσ (p.getVert i₁) L3P S2 hS2_sub hdisj
                  omega
                have h_pair2 : (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P).card ≤ 2 := by
                  let S2 : Finset α := {vH2, t}
                  have hS2_ne : vH2 ≠ t := fun heq => ht_nH (heq ▸ hvH2)
                  have hS2_card : S2.card = 2 := Finset.card_pair hS2_ne
                  have hS2_sub : S2 ⊆ secondNeighbors G (p.getVert (i₁ + 2)) := fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact hv2N2
                    · exact (Finset.mem_singleton.mp hz') ▸ htN2_2
                  have hdisj : Disjoint L3P S2 := by
                    rw [Finset.disjoint_left]; intro z hzL hzS
                    rcases Finset.mem_insert.mp hzS with rfl | hz'
                    · exact complComp_disjoint_support hvH2 (List.mem_toFinset.mp (Finset.mem_inter.mp hzL).2)
                    · exact htP ((Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hzL).2)
                  have hb := card_secondNeighbors_inter_add_le G h hσ (p.getVert (i₁ + 2)) L3P S2 hS2_sub hdisj
                  omega
                exact (Finset.card_union_le _ _).trans (by omega)
            by_cases hadj1_R : G.Adj (p.getVert i₁) (p.getVert (i₁ + 3))
            · by_cases hadj2_L : G.Adj (p.getVert (i₁ + 2)) (p.getVert (i₁ - 1))
              · -- BOTH `p_{i₁-2}` and `p_{i₁+4}` lie in `(N_2(p_{i₁}) ∩ L3P) ∩ (N_2(p_{i₁+2}) ∩ L3P)`!
                have h_mk_L3P : ∀ k, k ≤ p.length → k ≠ i₁ → k ≠ i₁ + 2 →
                    k ≠ i₁ - 1 → k ≠ i₁ + 1 → k ≠ i₁ + 3 → p.getVert k ∈ L3P := fun k hk h1 h2 h3 h4 h5 => by
                  apply hL3P_sub_Pset
                  rw [Finset.mem_sdiff]
                  refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p k), fun hm => ?_⟩
                  rw [Finset.mem_union] at hm
                  rcases hm with hm1 | hm2
                  · rw [hNPu_eq'] at hm1
                    rcases Finset.mem_insert.mp hm1 with h | h'
                    · exact h1 (getVert_inj_of_isPath hp hk (by omega) h)
                    · exact h2 (getVert_inj_of_isPath hp hk hi₂_le (Finset.mem_singleton.mp h'))
                  · rcases Finset.mem_insert.mp hm2 with h | hm2'
                    · exact h3 (getVert_inj_of_isPath hp hk (by omega) h)
                    · rcases Finset.mem_insert.mp hm2' with h | h'
                      · exact h4 (getVert_inj_of_isPath hp hk (by omega) h)
                      · exact h5 (getVert_inj_of_isPath hp hk (by omega) (Finset.mem_singleton.mp h'))
                have hpL2_L3P := h_mk_L3P (i₁ - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                have hpR2_L3P := h_mk_L3P (i₁ + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                have hn_1_L2 : ¬ G.Adj (p.getVert i₁) (p.getVert (i₁ - 2)) := fun hadj => by
                  have hd2 : G.dist u (p.getVert (i₁ - 2)) ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₁ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hpL2_L3P).1; omega
                have hn_2_L2 : ¬ G.Adj (p.getVert (i₁ + 2)) (p.getVert (i₁ - 2)) := fun hadj => by
                  have hd2 : G.dist u (p.getVert (i₁ - 2)) ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₂ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hpL2_L3P).1; omega
                have hn_1_R2 : ¬ G.Adj (p.getVert i₁) (p.getVert (i₁ + 4)) := fun hadj => by
                  have hd2 : G.dist u (p.getVert (i₁ + 4)) ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₁ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hpR2_L3P).1; omega
                have hn_2_R2 : ¬ G.Adj (p.getVert (i₁ + 2)) (p.getVert (i₁ + 4)) := fun hadj => by
                  have hd2 : G.dist u (p.getVert (i₁ + 4)) ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui₂ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hpR2_L3P).1; omega
                have hL2_1 : p.getVert (i₁ - 2) ∈ secondNeighbors G (p.getVert i₁) ∩ L3P := by
                  refine Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                      have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega,
                    hn_1_L2, p.getVert (i₁ - 1), hp_adj_pred i₁ (by omega) (by omega),
                    hp_adj_pred (i₁ - 1) (by omega) (by omega)⟩, hpL2_L3P⟩
                have hL2_2 : p.getVert (i₁ - 2) ∈ secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P := by
                  refine Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                      have := getVert_inj_of_isPath hp (by omega) hi₂_le h; omega,
                    hn_2_L2, p.getVert (i₁ - 1), hadj2_L,
                    hp_adj_pred (i₁ - 1) (by omega) (by omega)⟩, hpL2_L3P⟩
                have hR2_1 : p.getVert (i₁ + 4) ∈ secondNeighbors G (p.getVert i₁) ∩ L3P := by
                  refine Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                      have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega,
                    hn_1_R2, p.getVert (i₁ + 3), hadj1_R,
                    hp_adj_succ (i₁ + 3) (by omega)⟩, hpR2_L3P⟩
                have hR2_2 : p.getVert (i₁ + 4) ∈ secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P := by
                  refine Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                      have := getVert_inj_of_isPath hp (by omega) hi₂_le h; omega,
                    hn_2_R2, p.getVert (i₁ + 3), hp_adj_succ (i₁ + 2) (by omega),
                    hp_adj_succ (i₁ + 3) (by omega)⟩, hpR2_L3P⟩
                have hinter : 2 ≤ ((secondNeighbors G (p.getVert i₁) ∩ L3P) ∩
                    (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)).card := by
                  have hsub : ({p.getVert (i₁ - 2), p.getVert (i₁ + 4)} : Finset α) ⊆
                      (secondNeighbors G (p.getVert i₁) ∩ L3P) ∩
                      (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P) := fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact Finset.mem_inter.mpr ⟨hL2_1, hL2_2⟩
                    · exact (Finset.mem_singleton.mp hz') ▸ Finset.mem_inter.mpr ⟨hR2_1, hR2_2⟩
                  have hne : p.getVert (i₁ - 2) ≠ p.getVert (i₁ + 4) := fun h => by
                    have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
                  exact (by rw [Finset.card_pair hne] : 2 ≤ ({p.getVert (i₁ - 2), p.getVert (i₁ + 4)} : Finset α).card).trans
                    (Finset.card_le_card hsub)
                have hci := Finset.card_union_add_card_inter (secondNeighbors G (p.getVert i₁) ∩ L3P)
                  (secondNeighbors G (p.getVert (i₁ + 2)) ∩ L3P)
                omega
              · have hd2 := h_side_drop (i₁ + 2) i₁ (i₁ - 1) (by omega) (by omega) hui₂ hadj12.symm
                  (hp_adj_pred i₁ (by omega) (by omega)) hadj2_L (fun h => by
                    have := getVert_inj_of_isPath hp (by omega) hi₂_le h; omega) h_pL_not_L3P
                exact hm_third_contra (Or.inr hd2)
            · have hd1 := h_side_drop i₁ (i₁ + 2) (i₁ + 3) (by omega) (by omega) hui₁ hadj12
                (hp_adj_succ (i₁ + 2) (by omega)) hadj1_R (fun h => by
                  have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega) h_pR_not_L3P
              exact hm_third_contra (Or.inl hd1)
          · have hne12 : p.getVert (i₁ + 2) ≠ p.getVert i₁ := fun h => by
              have := getVert_inj_of_isPath hp hi₂_le (by omega) h; omega
            have hd1 := h_side_drop i₁ (i₁ + 1) (i₁ + 2) (by omega) (by omega) hui₁
              (hp_adj_succ i₁ (by omega)) (hp_adj_succ (i₁ + 1) (by omega)) hadj12 hne12 h_pi2_not_L3P
            have hd2 := h_side_drop (i₁ + 2) (i₁ + 1) i₁ (by omega) (by omega) hui₂
              (hp_adj_pred (i₁ + 2) (by omega) (by omega)) (hp_adj_pred (i₁ + 1) (by omega) (by omega))
              (fun h => hadj12 h.symm) hne12.symm h_pi_not_L3P
            exact (Finset.card_union_le _ _).trans (by omega)
        obtain ⟨qH, hqH_path, hqH_disj⟩ := exists_disjoint_path_of_mem_complComp hu hqH
        have hqH_ge2 : 2 ≤ qH.length := by
          have hqu : q ≠ u := (mem_secondNeighbors.mp hqN2).1
          have hnuq : ¬ G.Adj u q := (mem_secondNeighbors.mp hqN2).2.1
          rcases qH with _ | ⟨hux, qH'⟩
          · exact absurd rfl hqu.symm
          · rcases qH' with _ | _
            · exact absurd hux hnuq
            · simp
        have hq_gap : ∀ k ≤ p.length, G.Adj q (p.getVert k) → (k + 4 ≤ i₁ ∨ i₁ + 6 ≤ k) := by
          intro k hk hqk
          have hne1 : k ≠ i₁ := fun heq => by
            have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hqH_path.reverse
              (fun z hz => hqH_disj z (by simpa using hz))
              (by omega : i₁ < i₁ + 2) hi₂_le (heq ▸ hqk) hui₂
            simp only [Walk.length_reverse] at hg; omega
          have hne2 : k ≠ i₁ + 2 := fun heq => by
            have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hqH_path hqH_disj
              (by omega : i₁ < i₁ + 2) hi₂_le hui₁ (heq ▸ hqk)
            omega
          rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
          · left
            have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hqH_path.reverse
              (fun z hz => hqH_disj z (by simpa using hz))
              hlt (by omega) hqk hui₁
            simp only [Walk.length_reverse] at hg; omega
          · right
            have hgt2 : i₁ + 2 < k := by
              by_contra hle
              have hk_eq : k = i₁ + 1 := by omega
              dsimp only [m] at hm_nadj_H
              exact hm_nadj_H q hqH (hk_eq ▸ hqk)
            have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hqH_path hqH_disj
              hgt2 hk hui₂ hqk
            omega
        have hq_dP_le2 := hdegP_le2 q hqH
        by_cases hqdP2 : (pathNbrs G p q).card = 2
        · obtain ⟨y₁, y₂, hy₁₂, hNPq_eq⟩ := Finset.card_eq_two.mp hqdP2
          have hy₁_mem : y₁ ∈ pathNbrs G p q := by rw [hNPq_eq]; simp
          have hy₂_mem : y₂ ∈ pathNbrs G p q := by rw [hNPq_eq]; simp
          obtain ⟨hqy₁, hy₁_supp⟩ := mem_pathNbrs.mp hy₁_mem
          obtain ⟨hqy₂, hy₂_supp⟩ := mem_pathNbrs.mp hy₂_mem
          obtain ⟨r₁, rfl, hr₁⟩ := Walk.mem_support_iff_exists_getVert.mp hy₁_supp
          obtain ⟨r₂, rfl, hr₂⟩ := Walk.mem_support_iff_exists_getVert.mp hy₂_supp
          have hr₁₂_ne : r₁ ≠ r₂ := fun heq => hy₁₂ (congrArg p.getVert heq)
          obtain ⟨j₁, j₂, hj₁₂, hj₂_le, hqj₁, hqj₂⟩ :
              ∃ j₁ j₂, j₁ < j₂ ∧ j₂ ≤ p.length ∧ G.Adj q (p.getVert j₁) ∧ G.Adj q (p.getVert j₂) := by
            rcases Nat.lt_or_gt_of_ne hr₁₂_ne with hlt | hgt
            · exact ⟨r₁, r₂, hlt, hr₂, hqy₁, hqy₂⟩
            · exact ⟨r₂, r₁, hgt, hr₁, hqy₂, hqy₁⟩
          obtain ⟨q', hq'H, q'', hq''H, hqa, hqb, hqc, hqq', hq'q''⟩ :=
            exists_path_len_two_from_mem_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hqH
          let qq : G.Walk q q'' := Walk.cons hqq' (Walk.cons hq'q'' .nil)
          have hqq_path : qq.IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.nil, by simp [hqb]⟩, by simp [hqa, hqc]⟩
          have hqq_disj : ∀ z ∈ qq.support, z ∉ p.support := fun z hz => by
            rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact complComp_disjoint_support hqH
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact complComp_disjoint_support hq'H
              · have hzw : z = q'' := by simpa using hz''
                exact complComp_disjoint_support (hzw ▸ hq''H)
          have hj₁_ge3 : 3 ≤ j₁ := by
            have := longestPath_index_ge_pathLen_add_one hmax hp hlen hqq_path hqq_disj (by omega) hqj₁
            simpa [qq] using this
          have hj₂_le' : j₂ + 3 ≤ L := by
            have hj2 := longestPath_index_add_pathLen_add_one_le hmax hp hlen hqq_path hqq_disj hj₂_le hqj₂
            simp only [qq, Walk.length_cons, Walk.length_nil] at hj2
            omega
          have hgap_q := longestPath_gap_ge_pathLen_add_two hmax hp hlen Walk.IsPath.nil
            (fun z hz => by simp at hz; exact hz ▸ complComp_disjoint_support hqH)
            hj₁₂ hj₂_le hqj₁ hqj₂
          simp at hgap_q
          have hgap_1 := hq_gap j₁ (by omega) hqj₁
          have hgap_2 := hq_gap j₂ hj₂_le hqj₂
          have hL14 : 14 ≤ L := by omega
          have hcov : L3P.card ≤ 6 := (Finset.card_le_card hL3P_cover).trans
            ((Finset.card_union_le _ _).trans (by
              have := (Finset.card_le_card (Finset.inter_subset_left : pathNbrs G p q ∩ L3P ⊆ pathNbrs G p q))
              omega))
          omega
        · have hqdP_le1 : (pathNbrs G p q).card ≤ 1 := by omega
          by_cases hL10 : 10 ≤ L
          · have hcov : L3P.card ≤ 5 := (Finset.card_le_card hL3P_cover).trans
              ((Finset.card_union_le _ _).trans (by
                have := (Finset.card_le_card (Finset.inter_subset_left : pathNbrs G p q ∩ L3P ⊆ pathNbrs G p q))
                omega))
            omega
          · have hL9_eq : L = 9 := by omega
            have hNPq_empty : pathNbrs G p q ∩ L3P = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              obtain ⟨hzP, hzL⟩ := Finset.mem_inter.mp hz
              obtain ⟨hqz, hz_supp⟩ := mem_pathNbrs.mp hzP
              obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
              have hk_pos : 0 < k := by
                by_contra h0
                have h0' : k = 0 := by omega
                have hqa : G.Adj q a := by simpa [h0'] using hqz
                exact longestPath_not_adj_start_of_not_mem hmax hp hlen (complComp_disjoint_support hqH) hqa
              have hk_lt : k < p.length := by
                by_contra hL'
                have hL'' : k = p.length := by omega
                have hqb : G.Adj q b := by simpa [hL''] using hqz
                exact longestPath_not_adj_end_of_not_mem hmax hp hlen (complComp_disjoint_support hqH) hqb
              have := hq_gap k hk hqz
              omega
            have hcov : L3P.card ≤ 4 := (Finset.card_le_card hL3P_cover).trans
              ((Finset.card_union_le _ _).trans (by rw [hNPq_empty, Finset.card_empty]; omega))
            omega

/-- Case 2 of eliminating `|V(H)| ≥ 4` at `σ(G) = 4`: every vertex `v ∈ H` has `d_P(v) ≤ 1`. -/
private lemma not_complComp_card_ge_four_case2 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hmin3 : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH4 : 4 ≤ (complComp G p w₀).card)
    (hCase1 : ∀ u ∈ complComp G p w₀, (pathNbrs G p u).card ≠ 2) : False := by
  classical
  let H := complComp G p w₀
  let Pset := p.support.toFinset
  have hPset_card : Pset.card = L + 1 := by
    dsimp only [Pset]
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hL9 : 9 ≤ L := by
    have h10 := card_path_ge_ten_of_complComp_card_ge_three G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega)
    rw [Walk.length_support, hlen] at h10
    omega
  have hdegP_le2 : ∀ v ∈ H, (pathNbrs G p v).card ≤ 2 := fun v hv => by
    have := degP_le_sigma_sub_two_of_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hv
    omega
  · -- **CASE 2: `∀ v ∈ H, (pathNbrs G p v).card ≤ 1`**.
    have hdP_le1 : ∀ v ∈ H, (pathNbrs G p v).card ≤ 1 := fun v hv => by
      have := hdegP_le2 v hv
      have hne2 := hCase1 v hv
      omega
    -- Hence every `v ∈ H` has `2 ≤ d_H(v)` and starts a length-2 path in `H`!
    have hdH_ge2 : ∀ v ∈ H, 2 ≤ {w ∈ G.neighborFinset v | w ∈ H}.card := fun v hv => by
      have hdeg := complComp_deg_eq_add_pathNbrs (p := p) (w₀ := w₀) hv
      have h3 := hmin3 v
      have h1 := hdP_le1 v hv
      dsimp only [H]
      omega
    obtain ⟨u₁, hu₁H, _, _, _, ⟨x₁, hx₁_supp, hu₁x₁⟩, _⟩ :=
      two_boundary_verts_of_two_connected G h h2conn hw₀ (by omega)
    let u := u₁
    have hu : u ∈ H := hu₁H
    have hu_dP_eq1 : (pathNbrs G p u).card = 1 := by
      have hpos : 0 < (pathNbrs G p u).card :=
        Finset.card_pos.mpr ⟨x₁, mem_pathNbrs.mpr ⟨hu₁x₁, hx₁_supp⟩⟩
      have hle1 := hdP_le1 u hu
      omega
    obtain ⟨i, hi_le, hui⟩ : ∃ i ≤ p.length, G.Adj u (p.getVert i) ∧ pathNbrs G p u = {p.getVert i} := by
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hu_dP_eq1
      have hy_mem : y ∈ pathNbrs G p u := by rw [hy_eq]; simp
      obtain ⟨huy, hy_supp⟩ := mem_pathNbrs.mp hy_mem
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp
      exact ⟨i, hi, huy, hy_eq⟩
    rcases hui with ⟨hui, hNPu_eq⟩
    have hp_adj_succ : ∀ j, j + 1 ≤ p.length → G.Adj (p.getVert j) (p.getVert (j + 1)) :=
      fun j hj => p.adj_getVert_succ (Nat.lt_of_succ_le hj)
    have hp_adj_pred : ∀ j, 0 < j → j ≤ p.length → G.Adj (p.getVert j) (p.getVert (j - 1)) :=
      fun j hj0 hjL => by
        have h1 : j - 1 + 1 = j := by omega
        have heq : p.getVert (j - 1 + 1) = p.getVert j := congrArg p.getVert h1
        rw [← heq]
        exact (hp_adj_succ (j - 1) (by omega)).symm
    -- Every attachment of `H` lies in `[3, L - 3]`!
    have hatt_bounds : ∀ w ∈ H, ∀ k ≤ p.length, G.Adj w (p.getVert k) → 3 ≤ k ∧ k + 3 ≤ L := by
      intro w hwH k hk hwk
      obtain ⟨w', hw'H, w'', hw''H, ha, hb, hc, ha1, hb1⟩ :=
        exists_path_len_two_from_mem_complComp G h hσ (by omega) h2conn hmax hp hlen hw₀ (by omega) hwH
      let qw : G.Walk w w'' := Walk.cons ha1 (Walk.cons hb1 .nil)
      have hqw_path : qw.IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨Walk.IsPath.nil, by simp [hb]⟩, by simp [ha, hc]⟩
      have hqw_disj : ∀ z ∈ qw.support, z ∉ p.support := fun z hz => by
        rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact complComp_disjoint_support hwH
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact complComp_disjoint_support hw'H
          · have hzw : z = w'' := by simpa using hz''
            exact complComp_disjoint_support (hzw ▸ hw''H)
      have h3a := longestPath_index_ge_pathLen_add_one hmax hp hlen hqw_path hqw_disj hk hwk
      have h3b := longestPath_index_add_pathLen_add_one_le hmax hp hlen hqw_path hqw_disj hk hwk
      simp only [qw, Walk.length_cons, Walk.length_nil] at h3a h3b
      omega
    have ⟨hi_ge3, hi_le'⟩ := hatt_bounds u hu i hi_le hui
    have hu_nadj : ∀ j ≤ p.length, j ≠ i → ¬ G.Adj u (p.getVert j) := fun j hj hne hadj => by
      have hm : p.getVert j ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p j⟩
      rw [hNPu_eq, Finset.mem_singleton] at hm
      exact hne (getVert_inj_of_isPath hp hj hi_le hm)
    -- `p_{i-1}` and `p_{i+1}` lie in `secondNeighbors G u ∩ Pset`, and neither is in `attachSet G p H`!
    have hL_in_N2 : p.getVert (i - 1) ∈ secondNeighbors G u :=
      mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu (heq ▸ Walk.getVert_mem_support p _),
        hu_nadj (i - 1) (by omega) (by omega), p.getVert i, hui, hp_adj_pred i (by omega) hi_le⟩
    have hR_in_N2 : p.getVert (i + 1) ∈ secondNeighbors G u :=
      mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hu (heq ▸ Walk.getVert_mem_support p _),
        hu_nadj (i + 1) (by omega) (by omega), p.getVert i, hui, hp_adj_succ i (by omega)⟩
    have hLR_not_att : p.getVert (i - 1) ∉ attachSet G p H ∧ p.getVert (i + 1) ∉ attachSet G p H := by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨_, w, hwH, hwL⟩ := mem_attachSet.mp hm
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hwH hu
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path hq_disj
          (by omega : i - 1 < i) hi_le hwL hui
        omega
      · obtain ⟨_, w, hwH, hwR⟩ := mem_attachSet.mp hm
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hwH
        have hg := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path hq_disj
          (by omega : i < i + 1) (by omega) hui hwR
        omega
    let A₂ := (attachSet G p H).filter fun y => y ≠ p.getVert i ∧ ∃ v ∈ H, G.Adj u v ∧ G.Adj v y
    -- Notice `A₂ ⊆ secondNeighbors G u ∩ Pset` and is disjoint from `{p_{i-1}, p_{i+1}}`,
    -- so `2 + A₂.card ≤ (secondNeighbors G u ∩ Pset).card`!
    have hLR_ne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h => by
      have := getVert_inj_of_isPath hp (by omega) (by omega) h; omega
    have hLR_sub_N2P : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset α) ⊆ secondNeighbors G u ∩ Pset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨hL_in_N2, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_inter.mpr ⟨hR_in_N2, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩
    have hA2_sub_N2P : A₂ ⊆ secondNeighbors G u ∩ Pset := fun z hz => by
      obtain ⟨hzA, hzne, v, _, huv, hvz⟩ := Finset.mem_filter.mp hz
      have hz_supp := (mem_attachSet.mp hzA).1
      have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
      have hnuz : ¬ G.Adj u z := fun hadj => by
        have hm := mem_pathNbrs.mpr ⟨hadj, hz_supp⟩
        rw [hNPu_eq, Finset.mem_singleton] at hm
        exact hzne hm
      exact Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hzu, hnuz, v, huv, hvz⟩, List.mem_toFinset.mpr hz_supp⟩
    have hLR_disj_A2 : Disjoint ({p.getVert (i - 1), p.getVert (i + 1)} : Finset α) A₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzA := (Finset.mem_filter.mp hz2).1
      rcases Finset.mem_insert.mp hz1 with rfl | hz'
      · exact hLR_not_att.1 hzA
      · exact hLR_not_att.2 ((Finset.mem_singleton.mp hz') ▸ hzA)
    have hN2P_ge : 2 + A₂.card ≤ (secondNeighbors G u ∩ Pset).card := by
      have hcard := Finset.card_le_card (Finset.union_subset hLR_sub_N2P hA2_sub_N2P)
      rw [Finset.card_union_of_disjoint hLR_disj_A2, Finset.card_pair hLR_ne] at hcard
      exact hcard
    have hN2_ge_add : (secondNeighbors G u ∩ Pset).card + (secondNeighbors G u ∩ H).card ≤
        (secondNeighbors G u).card := by
      have hdisj : Disjoint (secondNeighbors G u ∩ Pset) (secondNeighbors G u ∩ H) := by
        rw [Finset.disjoint_left]
        intro z hzP hzH
        exact complComp_disjoint_support (Finset.mem_inter.mp hzH).2
          (List.mem_toFinset.mp (Finset.mem_inter.mp hzP).2)
      have hsub : (secondNeighbors G u ∩ Pset) ∪ (secondNeighbors G u ∩ H) ⊆ secondNeighbors G u :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have := Finset.card_le_card hsub
      rwa [Finset.card_union_of_disjoint hdisj] at this
    have h_univ_len3_from_u : (∀ v ∈ H, v ≠ u → G.Adj u v) → (∃ a' ∈ Pset, attachSet G p H ⊆ {p.getVert i, a'}) →
        4 ≤ i ∧ i + 4 ≤ L := by
      intro hUniv ⟨a', _, hA_pair⟩
      by_cases hex3 : ∃ x₁ x₂ x₃ : α, x₁ ∈ H ∧ x₂ ∈ H ∧ x₃ ∈ H ∧
          x₁ ≠ u ∧ x₂ ≠ u ∧ x₃ ≠ u ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃
      · obtain ⟨x₁, x₂, x₃, hx₁H, hx₂H, hx₃H, h1u, h2u, h3u, h12, h13, h23, hu1, ha12, ha23⟩ := hex3
        let q : G.Walk u x₃ := Walk.cons hu1 (Walk.cons ha12 (Walk.cons ha23 .nil))
        have hq_path : q.IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨⟨Walk.IsPath.nil, by simp [h23]⟩, by simp [h12, h13]⟩,
            by simp [h1u.symm, h2u.symm, h3u.symm]⟩
        have hq_disj : ∀ z ∈ q.support, z ∉ p.support := fun z hz => by
          rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz
          rcases List.mem_cons.mp hz with rfl | hz₁
          · exact complComp_disjoint_support hu
          · rcases List.mem_cons.mp hz₁ with rfl | hz₂
            · exact complComp_disjoint_support hx₁H
            · rcases List.mem_cons.mp hz₂ with rfl | hz₃
              · exact complComp_disjoint_support hx₂H
              · have hzw : z = x₃ := by simpa using hz₃
                exact complComp_disjoint_support (hzw ▸ hx₃H)
        have h4a := longestPath_index_ge_pathLen_add_one hmax hp hlen hq_path hq_disj hi_le hui
        have h4b := longestPath_index_add_pathLen_add_one_le hmax hp hlen hq_path hq_disj hi_le hui
        simp only [q, Walk.length_cons, Walk.length_nil] at h4a h4b
        omega
      · push Not at hex3
        exfalso
        -- Every `x ∈ H \ {u}` has `d_H(x) ≥ 2`, hence at least one neighbor in `H \ {u}`.
        -- Since no length-2 path in `H \ {u}`, every `x ∈ H \ {u}` has unique partner in `H \ {u}`,
        -- hence `d_H(x) = 2` -> `d_P(x) = 1`! Pick 4 distinct vertices in `H \ {u}`...
        --Wait: if `|H \ {u}| ≥ 3` and every vertex in `H \ {u}` is paired with a unique partner in `H \ {u}`,
        -- there MUST be a 4th vertex in `H \ {u}`!
        have hex_edge : ∀ x ∈ H.erase u, ∃ y ∈ H.erase u, G.Adj x y := fun x hx => by
          obtain ⟨hxu, hxH⟩ := Finset.mem_erase.mp hx
          have h2 := hdH_ge2 x hxH
          have hpos : 0 < (({w ∈ G.neighborFinset x | w ∈ H}).erase u).card := by
            by_cases hu_in : u ∈ {w ∈ G.neighborFinset x | w ∈ H}
            · rw [Finset.card_erase_of_mem hu_in]; omega
            · exact absurd (Finset.mem_filter.mpr ⟨(mem_neighborFinset G x u).mpr (hUniv x hxH hxu).symm, hu⟩) hu_in
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
          have hyf := (Finset.mem_erase.mp hy).2
          exact ⟨y, Finset.mem_erase.mpr ⟨hyu, (Finset.mem_filter.mp hyf).2⟩,
            (mem_neighborFinset G x y).mp (Finset.mem_filter.mp hyf).1⟩
        have hHer3 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; dsimp only [H]; omega
        obtain ⟨v₁, hv₁er⟩ := Finset.card_pos.mp (by omega : 0 < (H.erase u).card)
        obtain ⟨v₂, hv₂er, hv₁₂⟩ := hex_edge v₁ hv₁er
        have hv₁u : v₁ ≠ u := (Finset.mem_erase.mp hv₁er).1
        have hv₁H : v₁ ∈ H := (Finset.mem_erase.mp hv₁er).2
        have hv₂u : v₂ ≠ u := (Finset.mem_erase.mp hv₂er).1
        have hv₂H : v₂ ∈ H := (Finset.mem_erase.mp hv₂er).2
        have hex_v3 : ∃ v₃ ∈ H.erase u, v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
          have h2 : 0 < (((H.erase u).erase v₁).erase v₂).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₁₂.ne.symm, hv₂er⟩),
                Finset.card_erase_of_mem hv₁er]
            omega
          obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp h2
          exact ⟨v₃, (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).1, (Finset.mem_erase.mp hv₃).1⟩
        obtain ⟨v₃, hv₃er, hv₃₁, hv₃₂⟩ := hex_v3
        obtain ⟨v₄, hv₄er, hv₃₄⟩ := hex_edge v₃ hv₃er
        have hv₃u : v₃ ≠ u := (Finset.mem_erase.mp hv₃er).1
        have hv₃H : v₃ ∈ H := (Finset.mem_erase.mp hv₃er).2
        have hv₄u : v₄ ≠ u := (Finset.mem_erase.mp hv₄er).1
        have hv₄H : v₄ ∈ H := (Finset.mem_erase.mp hv₄er).2
        have hv₄₁ : v₄ ≠ v₁ := fun heq =>
          hex3 v₃ v₁ v₂ hv₃H hv₁H hv₂H hv₃u hv₁u hv₂u hv₃₁ hv₃₂ hv₁₂.ne
            (hUniv v₃ hv₃H hv₃u) (heq ▸ hv₃₄) hv₁₂
        have hv₄₂ : v₄ ≠ v₂ := fun heq =>
          hex3 v₃ v₂ v₁ hv₃H hv₂H hv₁H hv₃u hv₂u hv₁u hv₃₂ hv₃₁ hv₁₂.ne.symm
            (hUniv v₃ hv₃H hv₃u) (heq ▸ hv₃₄) hv₁₂.symm
        -- Every `x ∈ {v₁, v₂, v₃, v₄}` has `d_H(x) = 2` -> `d_P(x) ≥ 1`, hence attaches to `p_i` or `a'`!
        let S₄ : Finset α := {v₁, v₂, v₃, v₄}
        have hS₄_card : S₄.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hv₁₂.ne, hv₃₁.symm, hv₄₁.symm]),
              Finset.card_insert_of_notMem (by simp [hv₃₂.symm, hv₄₂.symm]),
              Finset.card_pair hv₃₄.ne]
        have hdP_ge1 : ∀ x ∈ S₄, 1 ≤ (pathNbrs G p x).card := by
          intro x hx
          have hxH : x ∈ H := by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact hv₁H
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact hv₂H
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact hv₃H
                · exact Finset.mem_singleton.mp hx3 ▸ hv₄H
          have hxu : x ≠ u := fun heq => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact hv₁u heq
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact hv₂u heq
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact hv₃u heq
                · exact hv₄u (Finset.mem_singleton.mp hx3 ▸ heq)
          obtain ⟨y, hyer, hxy⟩ := hex_edge x (Finset.mem_erase.mpr ⟨hxu, hxH⟩)
          have hyu : y ≠ u := (Finset.mem_erase.mp hyer).1
          have hyH : y ∈ H := (Finset.mem_erase.mp hyer).2
          have hx_degH : {w ∈ G.neighborFinset x | w ∈ H}.card ≤ 2 := by
            have hsub : {w ∈ G.neighborFinset x | w ∈ H} ⊆ {u, y} := fun w hw => by
              rw [Finset.mem_filter, mem_neighborFinset] at hw
              by_cases hwu : w = u
              · rw [hwu]; exact Finset.mem_insert_self _ _
              · by_cases hwy : w = y
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hwy)
                · exact absurd hw.1 (fun hxw =>
                    hex3 y x w hyH hxH hw.2 hyu hxu hwu hxy.ne.symm (fun h => hwy h.symm)
                      hxw.ne (hUniv y hyH hyu) hxy.symm hxw)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          have hdeg := complComp_deg_eq_add_pathNbrs (p := p) (w₀ := w₀) hxH
          have h3 := hmin3 x
          dsimp only [H] at hdeg hx_degH
          omega
        -- Check if `a' = p_i` vs `a' ≠ p_i`: either way `|N_H(p_i) \ {u}| ≤ 1` and `|N_H(a')| ≤ 2`, total `≤ 3 < 4`!
        have ha'_in_P : a' ∈ p.support := by
          by_cases hA_ne : ∃ w ∈ S₄, ∃ z ∈ pathNbrs G p w, z ≠ p.getVert i
          · obtain ⟨w, hwS, z, hzP, hzi⟩ := hA_ne
            have hwH : w ∈ H := by
              rcases Finset.mem_insert.mp hwS with rfl | hw1
              · exact hv₁H
              · rcases Finset.mem_insert.mp hw1 with rfl | hw2
                · exact hv₂H
                · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                  · exact hv₃H
                  · exact Finset.mem_singleton.mp hw3 ▸ hv₄H
            have hzA : z ∈ attachSet G p H :=
              mem_attachSet.mpr ⟨(mem_pathNbrs.mp hzP).2, w, hwH, (mem_pathNbrs.mp hzP).1⟩
            have hz2 := hA_pair hzA
            rcases Finset.mem_insert.mp hz2 with hz_i | hz_a
            · exact absurd hz_i hzi
            · rw [Finset.mem_singleton.mp hz_a] at hzP
              exact (mem_pathNbrs.mp hzP).2
          · -- All `w ∈ S₄` attach to `p_i`, impossible since `|(H.filter (Adj · p_i)).erase u| ≤ 1 < 4`!
            push Not at hA_ne
            have hi_pos : 0 < i := by omega
            have hi_lt : i < p.length := by omega
            have hNi := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
              hp_pos hw₀ hi_pos hi_lt ⟨u, hu, hui⟩
            have hsub : S₄ ⊆ (H.filter fun w => G.Adj w (p.getVert i)).erase u := fun w hw => by
              obtain ⟨z, hzP⟩ := Finset.card_pos.mp (by have := hdP_ge1 w hw; omega : 0 < (pathNbrs G p w).card)
              have hzi := hA_ne w hw z hzP
              have hwH : w ∈ H := by
                rcases Finset.mem_insert.mp hw with rfl | hw1
                · exact hv₁H
                · rcases Finset.mem_insert.mp hw1 with rfl | hw2
                  · exact hv₂H
                  · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                    · exact hv₃H
                    · exact Finset.mem_singleton.mp hw3 ▸ hv₄H
              have hwu : w ≠ u := fun heq => by
                rcases Finset.mem_insert.mp hw with rfl | hw1
                · exact hv₁u heq
                · rcases Finset.mem_insert.mp hw1 with rfl | hw2
                  · exact hv₂u heq
                  · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                    · exact hv₃u heq
                    · exact hv₄u (Finset.mem_singleton.mp hw3 ▸ heq)
              exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨hwH, hzi ▸ (mem_pathNbrs.mp hzP).1⟩⟩
            have hu_in : u ∈ H.filter fun w => G.Adj w (p.getVert i) := Finset.mem_filter.mpr ⟨hu, hui⟩
            have hc := (Finset.card_le_card hsub)
            rw [Finset.card_erase_of_mem hu_in] at hc
            dsimp only [H] at hc
            omega
        obtain ⟨k, rfl, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha'_in_P
        have hi_pos : 0 < i := by omega
        have hi_lt : i < p.length := by omega
        have hNi := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
          hp_pos hw₀ hi_pos hi_lt ⟨u, hu, hui⟩
        have hu_in_i : u ∈ H.filter fun w => G.Adj w (p.getVert i) := Finset.mem_filter.mpr ⟨hu, hui⟩
        have hNi_er : ((H.filter fun w => G.Adj w (p.getVert i)).erase u).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hu_in_i]; dsimp only [H]; omega
        have hNk_le2 : (H.filter fun w => G.Adj w (p.getVert k)).card ≤ 2 := by
          by_cases hatt_k : ∃ w ∈ H, G.Adj w (p.getVert k)
          · have hk_pos : 0 < k := by
              by_contra h0; have hk0 : k = 0 := by omega
              obtain ⟨w, hwH, hwk⟩ := hatt_k
              have hwa : G.Adj w a := by simpa [hk0] using hwk
              exact longestPath_not_adj_start_of_not_mem hmax hp hlen (complComp_disjoint_support hwH) hwa
            have hk_lt : k < p.length := by
              by_contra hL'; have hkL : k = p.length := by omega
              obtain ⟨w, hwH, hwk⟩ := hatt_k
              have hwb : G.Adj w b := by simpa [hkL] using hwk
              exact longestPath_not_adj_end_of_not_mem hmax hp hlen (complComp_disjoint_support hwH) hwb
            have := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
              hp_pos hw₀ hk_pos hk_lt hatt_k
            dsimp only [H]; omega
          · push Not at hatt_k
            have he : H.filter (fun w => G.Adj w (p.getVert k)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw; exact hatt_k w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
            rw [he, Finset.card_empty]; omega
        have hS₄_sub : S₄ ⊆ (H.filter fun w => G.Adj w (p.getVert i)).erase u ∪
            (H.filter fun w => G.Adj w (p.getVert k)) := fun w hw => by
          obtain ⟨z, hzP⟩ := Finset.card_pos.mp (by have := hdP_ge1 w hw; omega : 0 < (pathNbrs G p w).card)
          have hwH : w ∈ H := by
            rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact hv₁H
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hv₂H
              · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                · exact hv₃H
                · exact Finset.mem_singleton.mp hw3 ▸ hv₄H
          have hwu : w ≠ u := fun heq => by
            rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact hv₁u heq
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hv₂u heq
              · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                · exact hv₃u heq
                · exact hv₄u (Finset.mem_singleton.mp hw3 ▸ heq)
          have hzA : z ∈ attachSet G p H :=
            mem_attachSet.mpr ⟨(mem_pathNbrs.mp hzP).2, w, hwH, (mem_pathNbrs.mp hzP).1⟩
          rcases Finset.mem_insert.mp (hA_pair hzA) with hzi | hzk
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
              ⟨hwu, Finset.mem_filter.mpr ⟨hwH, hzi ▸ (mem_pathNbrs.mp hzP).1⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hwH, (Finset.mem_singleton.mp hzk) ▸ (mem_pathNbrs.mp hzP).1⟩)
        have hc := (Finset.card_le_card hS₄_sub).trans (Finset.card_union_le _ _)
        omega
    -- NOW SPLIT INTO SUBCASES 2a (`A₂.card = 0`), 2b (`A₂.card = 1`), 2c (`2 ≤ A₂.card`).
    by_cases hA2_0 : A₂.card = 0
    · -- **SUBCASE 2a (`A₂ = ∅`)**:
      have hA2_empty : A₂ = ∅ := Finset.card_eq_zero.mp hA2_0
      -- `|A| ≥ 2` gives `a₁ ∈ A \ {p_i}` attached to some `z ∈ H \ ({u} ∪ N_H(u))`, so `1 ≤ |N_2(u) ∩ H|`.
      have hN2H_ge1 : 1 ≤ (secondNeighbors G u ∩ H).card := by
        by_contra h0
        have hN2H_0 : (secondNeighbors G u ∩ H).card = 0 := by omega
        have hUniv := univ_adj_of_secondNeighbors_complComp_empty G hu fun w hwH hwN2 => by
          have : 0 < (secondNeighbors G u ∩ H).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwN2, hwH⟩⟩
          omega
        obtain ⟨j₁, j₂, hj₁_pos, hj₁₂, hj₂_lt, ⟨w₁, hw₁H, hw₁j₁⟩, ⟨w₂, hw₂H, hw₂j₂⟩⟩ :=
          two_attachments_of_two_connected G h h2conn hmax hp hlen hp_pos hw₀
        -- Pick `j ≠ i` among `{j₁, j₂}`:
        obtain ⟨j, hj_le, w, hwH, hwj, hji⟩ :
            ∃ j ≤ p.length, ∃ w ∈ H, G.Adj w (p.getVert j) ∧ j ≠ i := by
          by_cases h1 : j₁ = i
          · exact ⟨j₂, by omega, w₂, hw₂H, hw₂j₂, by omega⟩
          · exact ⟨j₁, by omega, w₁, hw₁H, hw₁j₁, h1⟩
        have hwu : w ≠ u := fun heq => hji (by
          have hm : p.getVert j ∈ pathNbrs G p u :=
            mem_pathNbrs.mpr ⟨heq ▸ hwj, Walk.getVert_mem_support p j⟩
          rw [hNPu_eq, Finset.mem_singleton] at hm
          exact getVert_inj_of_isPath hp hj_le hi_le hm)
        have huw := hUniv w hwH hwu
        have hpj_ne_u : p.getVert j ≠ u := fun heq =>
          complComp_disjoint_support hu (heq ▸ Walk.getVert_mem_support p j)
        have hpj_nadj_u := hu_nadj j hj_le hji
        have hpj_in_A2 : p.getVert j ∈ A₂ := Finset.mem_filter.mpr
          ⟨mem_attachSet.mpr ⟨Walk.getVert_mem_support p j, w, hwH, hwj⟩,
           fun heq => hji (getVert_inj_of_isPath hp hj_le hi_le heq), w, hwH, huw, hwj⟩
        rw [hA2_empty] at hpj_in_A2
        exact absurd hpj_in_A2 (Finset.notMem_empty _)
      have hN2_ge3 : 3 ≤ (secondNeighbors G u).card := by omega
      have hecc4 : ∀ z, G.dist u z ≤ 4 :=
        ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one G h hσ h2conn (by omega)
      -- Every `z ∈ distLayer G u 3 ∩ Pset` lies in `(N_2(p_i) ∩ L_3) ∪ (N_2(u) ∩ H).biUnion (pathNbrs G p)`.
      let L3P := distLayer G u 3 ∩ Pset
      have hL3P_sub : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
          (secondNeighbors G u ∩ H).biUnion (pathNbrs G p) := by
        intro z hz
        obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
        have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
        have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
        obtain ⟨qw, hqw_len⟩ := h.exists_walk_length_eq_dist u z
        have hlen3 : qw.length = 3 := hqw_len.trans hd3
        rcases qw with _ | ⟨hux, qw₁⟩
        · simp at hlen3
        rcases qw₁ with _ | ⟨hxy, qw₂⟩
        · simp at hlen3
        rcases qw₂ with _ | ⟨hyz, qw₃⟩
        · simp at hlen3
        have hq3_len : qw₃.length = 0 := by simpa using hlen3
        rcases qw₃ with _ | _
        · rename_i x y
          by_cases hxP : x ∈ p.support
          · have hx_eq : x = p.getVert i := by
              have hm := mem_pathNbrs.mpr ⟨hux, hxP⟩
              rwa [hNPu_eq, Finset.mem_singleton] at hm
            rw [hx_eq] at hxy
            have hzi_ne : z ≠ p.getVert i := fun heq => by
              have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
              rw [← heq, hd3] at h1; omega
            have hniz : ¬ G.Adj (p.getVert i) z := fun hadj => by
              have h2 : G.dist u z ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
              omega
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hzi_ne, hniz, y, hxy, hyz⟩, hz⟩)
          · have hxH : x ∈ H := complComp_adj_mem hu hxP hux
            have hy_nP : y ∉ p.support := fun hyP => by
              have hy_ne_pi : y ≠ p.getVert i := fun heq => by
                have hpiz : G.Adj (p.getVert i) z := heq ▸ hyz
                have h2 : G.dist u z ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hpiz .nil))
                omega
              have hy_in_A2 : y ∈ A₂ := Finset.mem_filter.mpr
                ⟨mem_attachSet.mpr ⟨hyP, x, hxH, hxy⟩, hy_ne_pi, x, hxH, hux, hxy⟩
              rw [hA2_empty] at hy_in_A2
              exact absurd hy_in_A2 (Finset.notMem_empty _)
            have hyH : y ∈ H := complComp_adj_mem hxH hy_nP hxy
            have hyu : y ≠ u := fun heq => by
              have huz : G.Adj u z := heq ▸ hyz
              have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons huz .nil)
              omega
            have hnuy : ¬ G.Adj u y := fun hadj => by
              have h2 : G.dist u z ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
              omega
            have hyN2 : y ∈ secondNeighbors G u ∩ H :=
              Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hyu, hnuy, x, hux, hxy⟩, hyH⟩
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨y, hyN2, mem_pathNbrs.mpr ⟨hyz, hz_supp⟩⟩)
        · simp at hq3_len
      have hN2pi_le3 : (secondNeighbors G (p.getVert i) ∩ L3P).card ≤ 3 := by
        have hb := card_pathN2_of_attach_le G h hσ h2conn hmax hp hlen hp_pos hw₀
          (by dsimp only [H]; omega : secondSmallestDegree G - 2 < H.card) (by omega) (by omega) ⟨u, hu, hui⟩
        have hsub : secondNeighbors G (p.getVert i) ∩ L3P ⊆
            (secondNeighbors G (p.getVert i)).filter (· ∈ p.support) := fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).1,
            List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).2⟩
        have hc := Finset.card_le_card hsub
        omega
      have hbi_le : ((secondNeighbors G u ∩ H).biUnion (pathNbrs G p)).card ≤
          (secondNeighbors G u ∩ H).card := by
        calc
          ((secondNeighbors G u ∩ H).biUnion (pathNbrs G p)).card
              ≤ ∑ w ∈ secondNeighbors G u ∩ H, (pathNbrs G p w).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ secondNeighbors G u ∩ H, 1 :=
              Finset.sum_le_sum fun w hw => hdP_le1 w (Finset.mem_inter.mp hw).2
          _ = (secondNeighbors G u ∩ H).card := by simp
      have hL3P_le : L3P.card ≤ 3 + (secondNeighbors G u ∩ H).card :=
        (Finset.card_le_card hL3P_sub).trans ((Finset.card_union_le _ _).trans (by omega))
      -- Meanwhile `((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4).card + (secondNeighbors G u ∩ H).card ≤ 4`!
      have hN2P_L4_le : ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4).card +
          (secondNeighbors G u ∩ H).card ≤ 4 := by
        have hsub : ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4) ∪ (secondNeighbors G u ∩ H) ⊆
            secondNeighbors G u ∪ distLayer G u 4 := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_union.mp hz1 with hz1a | hz1b
            · exact Finset.mem_union_left _ (Finset.mem_inter.mp hz1a).1
            · exact Finset.mem_union_right _ hz1b
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp hz2).1
        have hdisj : Disjoint ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4)
            (secondNeighbors G u ∩ H) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzH := (Finset.mem_inter.mp hz2).2
          rcases Finset.mem_union.mp hz1 with hz1a | hz1b
          · exact complComp_disjoint_support hzH (List.mem_toFinset.mp (Finset.mem_inter.mp hz1a).2)
          · have hd2 := (mem_secondNeighbors.mp (Finset.mem_inter.mp hz2).1)
            have hle2 : G.dist u z ≤ 2 := by
              obtain ⟨_, _, x, hux, hxz⟩ := hd2
              simpa using SimpleGraph.dist_le (Walk.cons hux (Walk.cons hxz .nil))
            have hd4 := mem_distLayer.mp hz1b
            omega
        have hpos := card_secondNeighbors_add_distLayer_four_le G h hσ u
        have hun : (secondNeighbors G u ∪ distLayer G u 4).card ≤ 4 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hc := (Finset.card_le_card hsub).trans hun
        rwa [Finset.card_union_of_disjoint hdisj] at hc
      have hPset_cover : Pset ⊆ pathNbrs G p u ∪
          ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4) ∪ L3P := by
        intro z hzP
        have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
        have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
        by_cases huz : G.Adj u z
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pathNbrs.mpr ⟨huz, hz_supp⟩))
        · have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
          have hne1 : G.dist u z ≠ 1 := fun h1 => huz ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
          have hle4 := hecc4 z
          have hcases : G.dist u z = 2 ∨ G.dist u z = 3 ∨ G.dist u z = 4 := by omega
          rcases hcases with h2 | h3 | h4
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2, hzP⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_distLayer.mpr h3, hzP⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (mem_distLayer.mpr h4)))
      have hc : Pset.card ≤ 8 := (Finset.card_le_card hPset_cover).trans
        ((Finset.card_union_le _ _).trans (by
          have := Finset.card_union_le (pathNbrs G p u) ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4)
          omega))
      omega
    · by_cases hA2_1 : A₂.card = 1
      · -- **SUBCASE 2b (`A₂.card = 1`)**:
        obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hA2_1
        have ha₁_mem : a₁ ∈ A₂ := by rw [ha₁_eq]; simp
        obtain ⟨ha₁A, ha₁_ne_pi, v₁, hv₁H, huv₁, hv₁a₁⟩ := Finset.mem_filter.mp ha₁_mem
        have ha₁N2 : a₁ ∈ secondNeighbors G u := (Finset.mem_inter.mp (hA2_sub_N2P ha₁_mem)).1
        obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp ha₁A).1
        have hv₁u : v₁ ≠ u := huv₁.ne.symm
        have ⟨hj_ge3, hj_le'⟩ := hatt_bounds v₁ hv₁H j hj_le hv₁a₁
        have hji : j ≠ i := fun heq => ha₁_ne_pi (congrArg p.getVert heq)
        have hij_gap : j + 3 ≤ i ∨ i + 3 ≤ j := by
          obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hv₁H hu
          have hq_pos : 1 ≤ q.length := by
            rcases q with _ | _
            · exact absurd rfl hv₁u.symm
            · simp
          rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
          · left
            have := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path hq_disj hlt hi_le hv₁a₁ hui
            omega
          · right
            have := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path.reverse
              (fun z hz => hq_disj z (by simpa using hz)) hgt hj_le hui hv₁a₁
            simp only [Walk.length_reverse] at this; omega
        have hN2_ge3 : 3 ≤ (secondNeighbors G u).card := by omega
        have hecc4 : ∀ z, G.dist u z ≤ 4 :=
          ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one G h hσ h2conn (by omega)
        by_cases hN2H_empty : (secondNeighbors G u ∩ H).card = 0
        · -- **Branch 2b-I (`N_2(u) ∩ H = ∅`)**: `hUniv` holds and `A ⊆ {p_i, p_j}`!
          have hUniv := univ_adj_of_secondNeighbors_complComp_empty G hu fun w hwH hwN2 => by
            have : 0 < (secondNeighbors G u ∩ H).card :=
              Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwN2, hwH⟩⟩
            omega
          have hA_pair : attachSet G p H ⊆ {p.getVert i, p.getVert j} := fun z hzA => by
            obtain ⟨hz_supp, w, hwH, hwz⟩ := mem_attachSet.mp hzA
            by_cases huz : G.Adj u z
            · have hm := mem_pathNbrs.mpr ⟨huz, hz_supp⟩
              rw [hNPu_eq, Finset.mem_singleton] at hm
              exact hm ▸ Finset.mem_insert_self _ _
            · have hwu : w ≠ u := fun heq => huz (heq ▸ hwz)
              have huw := hUniv w hwH hwu
              have hy_ne_pi : z ≠ p.getVert i := fun heq => huz (heq ▸ hui)
              have hz_A2 : z ∈ A₂ := Finset.mem_filter.mpr ⟨hzA, hy_ne_pi, w, hwH, huw, hwz⟩
              rw [ha₁_eq, Finset.mem_singleton] at hz_A2
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hz_A2)
          have ⟨hi_ge4, hi_le4⟩ := h_univ_len3_from_u hUniv ⟨p.getVert j,
            List.mem_toFinset.mpr (Walk.getVert_mem_support p j), hA_pair⟩
          have hL10 : 10 ≤ L := by omega
          -- Count `L_3(u) ∩ Pset ⊆ (N_2(p_i) ∩ L_3) ∪ (N_2(v₁) ∩ L_3)`:
          let L3P := distLayer G u 3 ∩ Pset
          have huv₁ := hUniv v₁ hv₁H hv₁u
          have hL3P_sub : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
              (secondNeighbors G v₁ ∩ L3P) := by
            intro z hz
            obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
            have hnz_u : ¬ G.Adj u z := fun hadj => by
              have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hadj .nil)
              omega
            rcases L3_all_path_cover G h hu hz3 hz_supp with hzA | ⟨x, hx, hzN2⟩ | ⟨x, hxH, y, hy, hux, hxy, hyz, hzN2⟩
            · have hz2 := hA_pair hzA
              exfalso
              rcases Finset.mem_insert.mp hz2 with rfl | hz'
              · exact hnz_u hui
              · have hzeq := Finset.mem_singleton.mp hz'
                rw [hzeq] at hd3
                have h2 : G.dist u (p.getVert j) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hv₁a₁ .nil))
                omega
            · rw [hNPu_eq, Finset.mem_singleton] at hx
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx ▸ hzN2, hz⟩)
            · have hy_A2 : y ∈ A₂ := Finset.mem_filter.mpr
                ⟨(Finset.mem_inter.mp hy).1, fun heq => by
                    have hpiz : G.Adj (p.getVert i) z := heq ▸ hyz
                    have h2 : G.dist u z ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hpiz .nil))
                    omega,
                 x, hxH, hux, hxy⟩
              rw [ha₁_eq, Finset.mem_singleton] at hy_A2
              rw [hy_A2] at hyz
              have hnv₁z : ¬ G.Adj v₁ z := fun hadj => by
                have h2 : G.dist u z ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                omega
              have hv₁z_ne : v₁ ≠ z := fun heq => complComp_disjoint_support hv₁H (heq ▸ hz_supp)
              exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hv₁z_ne.symm, hnv₁z, p.getVert j, hv₁a₁, hyz⟩, hz⟩)
          -- `|N_2(p_i) ∩ L3P| ≤ 2` (`|N_2(p_i) ∩ H| ≥ 2`) and `|N_2(v₁) ∩ L3P| ≤ 3` (`p_i ∈ N_2(v₁) \ L3P`)!
          have hN2_pi_le2 : (secondNeighbors G (p.getVert i) ∩ L3P).card ≤ 2 := by
            have hNi := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
              hp_pos hw₀ (by omega) (by omega) ⟨u, hu, hui⟩
            let H_non := H.filter fun w => w ≠ u ∧ ¬ G.Adj w (p.getVert i)
            have hH_sub_er : H.erase u ⊆ (H.filter fun w => G.Adj w (p.getVert i)).erase u ∪ H_non := by
              intro w hw
              obtain ⟨hwu, hwH⟩ := Finset.mem_erase.mp hw
              by_cases hadj : G.Adj w (p.getVert i)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨hwH, hadj⟩⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwH, hwu, hadj⟩)
            have hu_in : u ∈ H.filter fun w => G.Adj w (p.getVert i) := Finset.mem_filter.mpr ⟨hu, hui⟩
            have hNi_er : ((H.filter fun w => G.Adj w (p.getVert i)).erase u).card ≤ 1 := by
              rw [Finset.card_erase_of_mem hu_in]; dsimp only [H]; omega
            have hHer3 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; dsimp only [H]; omega
            have hHnon2 : 2 ≤ H_non.card := by
              have := (Finset.card_le_card hH_sub_er).trans (Finset.card_union_le _ _); omega
            have hHnon_sub : H_non ⊆ secondNeighbors G (p.getVert i) := fun w hw => by
              obtain ⟨hwH, hwu, hnw⟩ := Finset.mem_filter.mp hw
              exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hwH
                  (heq ▸ Walk.getVert_mem_support p i),
                fun h => hnw h.symm, u, hui.symm, hUniv w hwH hwu⟩
            have hdisj : Disjoint L3P H_non := by
              rw [Finset.disjoint_left]; intro w hwL hwH
              exact complComp_disjoint_support (Finset.mem_filter.mp hwH).1
                (List.mem_toFinset.mp (Finset.mem_inter.mp hwL).2)
            have hb := card_secondNeighbors_inter_add_le G h hσ (p.getVert i) L3P H_non hHnon_sub hdisj
            omega
          have hv₁_nadj_pi : ¬ G.Adj v₁ (p.getVert i) := fun hadj => by
            have hsub : ({p.getVert i, p.getVert j} : Finset α) ⊆ pathNbrs G p v₁ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p i⟩
              · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨hv₁a₁, Walk.getVert_mem_support p j⟩
            have hne : p.getVert i ≠ p.getVert j := fun h =>
              hji.symm (getVert_inj_of_isPath hp hi_le hj_le h)
            have hc := (Finset.card_le_card hsub).trans (hdP_le1 v₁ hv₁H)
            rw [Finset.card_pair hne] at hc; omega
          have hN2_v1_le3 : (secondNeighbors G v₁ ∩ L3P).card ≤ 3 := by
            have hpi_N2 : p.getVert i ∈ secondNeighbors G v₁ :=
              mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hv₁H
                  (heq ▸ Walk.getVert_mem_support p i),
                hv₁_nadj_pi, u, huv₁.symm, hui⟩
            have hpi_not_L3P : p.getVert i ∉ L3P := fun hm => by
              have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
              have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
            have hdisj : Disjoint L3P {p.getVert i} := Finset.disjoint_singleton_right.mpr hpi_not_L3P
            have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P {p.getVert i}
              (Finset.singleton_subset_iff.mpr hpi_N2) hdisj
            rw [Finset.card_singleton] at hb; omega
          have hL3P_le5 : L3P.card ≤ 5 :=
            (Finset.card_le_card hL3P_sub).trans ((Finset.card_union_le _ _).trans (by omega))
          have hN2P_L4_le4 : ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4).card ≤ 4 := by
            have hsub : (secondNeighbors G u ∩ Pset) ∪ distLayer G u 4 ⊆ secondNeighbors G u ∪ distLayer G u 4 :=
              Finset.union_subset_union_left Finset.inter_subset_left
            have hpos := card_secondNeighbors_add_distLayer_four_le G h hσ u
            have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
            omega
          have hPset_cover : Pset ⊆ pathNbrs G p u ∪
              ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4) ∪ L3P := by
            intro z hzP
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
            by_cases huz : G.Adj u z
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pathNbrs.mpr ⟨huz, hz_supp⟩))
            · have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
              have hne1 : G.dist u z ≠ 1 := fun h1 => huz ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
              have hle4 := hecc4 z
              have hcases : G.dist u z = 2 ∨ G.dist u z = 3 ∨ G.dist u z = 4 := by omega
              rcases hcases with h2 | h3 | h4
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2, hzP⟩)))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_distLayer.mpr h3, hzP⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (mem_distLayer.mpr h4)))
          have hc : Pset.card ≤ 10 := (Finset.card_le_card hPset_cover).trans
            ((Finset.card_union_le _ _).trans (by
              have := Finset.card_union_le (pathNbrs G p u) ((secondNeighbors G u ∩ Pset) ∪ distLayer G u 4)
              omega))
          omega
        · -- **Branch 2b-II (`(N_2(u) ∩ H).card = 1`)**: `N_2(u) = {p_{i-1}, p_{i+1}, p_j, w}`, `ecc(u) ≤ 3`!
          have hN2_le4 := card_secondNeighbors_le_sigma G h hσ u
          have hN2H_eq1 : (secondNeighbors G u ∩ H).card = 1 := by omega
          obtain ⟨w, hw_eq_sing⟩ := Finset.card_eq_one.mp hN2H_eq1
          have hw_in : w ∈ secondNeighbors G u ∩ H := by rw [hw_eq_sing]; simp
          obtain ⟨hwN2, hwH⟩ := Finset.mem_inter.mp hw_in
          let M3P : Finset α := {p.getVert (i - 1), p.getVert (i + 1), p.getVert j}
          have hM3P_card : M3P.card = 3 := by
            have hne1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := hLR_ne
            have hne2 : p.getVert (i - 1) ≠ p.getVert j := fun heq =>
              hLR_not_att.1 (heq ▸ ha₁A)
            have hne3 : p.getVert (i + 1) ≠ p.getVert j := fun heq =>
              hLR_not_att.2 (heq ▸ ha₁A)
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
          have hM3P_sub : M3P ⊆ secondNeighbors G u := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hL_in_N2
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact hR_in_N2
              · exact (Finset.mem_singleton.mp hz2) ▸ ha₁N2
          have hw_nmem_M3P : w ∉ M3P := fun hm => by
            have hwn := complComp_disjoint_support hwH
            rcases Finset.mem_insert.mp hm with heq | hm1
            · exact hwn (heq ▸ Walk.getVert_mem_support p _)
            · rcases Finset.mem_insert.mp hm1 with heq | hm2
              · exact hwn (heq ▸ Walk.getVert_mem_support p _)
              · exact hwn ((Finset.mem_singleton.mp hm2) ▸ Walk.getVert_mem_support p _)
          let M4 : Finset α := insert w M3P
          have hM4_card : M4.card = 4 := by rw [Finset.card_insert_of_notMem hw_nmem_M3P, hM3P_card]
          have hM4_sub : M4 ⊆ secondNeighbors G u := Finset.insert_subset_iff.mpr ⟨hwN2, hM3P_sub⟩
          have hN2_eq4 : (secondNeighbors G u).card = 4 := by
            have := Finset.card_le_card hM4_sub; omega
          have hN2_eqM4 : secondNeighbors G u = M4 :=
          (Finset.eq_of_subset_of_card_le hM4_sub (by omega)).symm
          have hecc3 : ∀ z, G.dist u z ≤ 3 :=
            ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2_eq4, hσ4])
          let L3P := distLayer G u 3 ∩ Pset
          have hL3P_sub_Pset : Pset \ (pathNbrs G p u ∪ M3P) ⊆ L3P := fun z hz => by
            obtain ⟨hzP, hz_not⟩ := Finset.mem_sdiff.mp hz
            rw [Finset.mem_union] at hz_not
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
            have hnzu : ¬ G.Adj u z := fun hadj => hz_not (Or.inl (mem_pathNbrs.mpr ⟨hadj, hz_supp⟩))
            have hz_nN2 : z ∉ secondNeighbors G u := fun hm => by
              rw [hN2_eqM4] at hm
              rcases Finset.mem_insert.mp hm with rfl | hmM
              · exact complComp_disjoint_support hwH hz_supp
              · exact hz_not (Or.inr hmM)
            have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
            have hne1 : G.dist u z ≠ 1 := fun h1 => hnzu ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
            have hne2 : G.dist u z ≠ 2 := fun h2 =>
              hz_nN2 (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2)
            have hle3 := hecc3 z
            exact Finset.mem_inter.mpr ⟨mem_distLayer.mpr (by omega), hzP⟩
          have hL3P_ge : L - 3 ≤ L3P.card := by
            have hunion_le4 : (pathNbrs G p u ∪ M3P).card ≤ 4 :=
              (Finset.card_union_le _ _).trans (by rw [hu_dP_eq1, hM3P_card])
            have hs := Finset.card_le_card_sdiff_add_card (s := Pset) (t := pathNbrs G p u ∪ M3P)
            have hc := Finset.card_le_card hL3P_sub_Pset
            omega
          -- Here we ALREADY have `hv₁H, huv₁, hv₁a₁` directly from `A₂`!
          -- Cover `L3P ⊆ (N_2(p_i) ∩ L3P) ∪ (N_2(v₁) ∩ L3P) ∪ (pathNbrs G p w ∩ L3P)`.
          have hL3P_sub : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
              (secondNeighbors G v₁ ∩ L3P) ∪ (pathNbrs G p w ∩ L3P) := by
            intro z hz
            obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
            have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
            have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
            obtain ⟨qw, hqw_len⟩ := h.exists_walk_length_eq_dist u z
            have hlen3 : qw.length = 3 := hqw_len.trans hd3
            rcases qw with _ | ⟨hux, qw₁⟩
            · simp at hlen3
            rcases qw₁ with _ | ⟨hxy, qw₂⟩
            · simp at hlen3
            rcases qw₂ with _ | ⟨hyz, qw₃⟩
            · simp at hlen3
            have hq3_len : qw₃.length = 0 := by simpa using hlen3
            rcases qw₃ with _ | _
            · rename_i x y
              by_cases hxP : x ∈ p.support
              · have hx_eq : x = p.getVert i := by
                  have hm := mem_pathNbrs.mpr ⟨hux, hxP⟩
                  rwa [hNPu_eq, Finset.mem_singleton] at hm
                rw [hx_eq] at hxy
                have hzi_ne : z ≠ p.getVert i := fun heq => by
                  have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
                  rw [← heq, hd3] at h1; omega
                have hniz : ¬ G.Adj (p.getVert i) z := fun hadj => by
                  have h2 : G.dist u z ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
                  omega
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨mem_secondNeighbors.mpr ⟨hzi_ne, hniz, y, hxy, hyz⟩, hz⟩))
              · have hxH : x ∈ H := complComp_adj_mem hu hxP hux
                by_cases hyP : y ∈ p.support
                · have hy_ne_pi : y ≠ p.getVert i := fun heq => by
                    have hpiz : G.Adj (p.getVert i) z := heq ▸ hyz
                    have h2 : G.dist u z ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hpiz .nil))
                    omega
                  have hy_A2 : y ∈ A₂ := Finset.mem_filter.mpr
                    ⟨mem_attachSet.mpr ⟨hyP, x, hxH, hxy⟩, hy_ne_pi, x, hxH, hux, hxy⟩
                  rw [ha₁_eq, Finset.mem_singleton] at hy_A2
                  rw [hy_A2] at hyz
                  have hnv₁z : ¬ G.Adj v₁ z := fun hadj => by
                    have h2 : G.dist u z ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                    omega
                  have hv₁z_ne : v₁ ≠ z := fun heq => complComp_disjoint_support hv₁H (heq ▸ hz_supp)
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
                    ⟨mem_secondNeighbors.mpr ⟨hv₁z_ne.symm, hnv₁z, p.getVert j, hv₁a₁, hyz⟩, hz⟩))
                · have hyH : y ∈ H := complComp_adj_mem hxH hyP hxy
                  have hyu : y ≠ u := fun heq => by
                    have huz : G.Adj u z := heq ▸ hyz
                    have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons huz .nil)
                    omega
                  have hnuy : ¬ G.Adj u y := fun hadj => by
                    have h2 : G.dist u z ≤ 2 := by
                      simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
                    omega
                  have hy_N2H : y ∈ secondNeighbors G u ∩ H :=
                    Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hyu, hnuy, x, hux, hxy⟩, hyH⟩
                  rw [hw_eq_sing, Finset.mem_singleton] at hy_N2H
                  exact Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨mem_pathNbrs.mpr ⟨hy_N2H ▸ hyz, hz_supp⟩, hz⟩)
            · simp at hq3_len
          have hN2pi_le3 : (secondNeighbors G (p.getVert i) ∩ L3P).card ≤ 3 := by
            have hb := card_pathN2_of_attach_le G h hσ h2conn hmax hp hlen hp_pos hw₀
              (by dsimp only [H]; omega : secondSmallestDegree G - 2 < H.card) (by omega) (by omega) ⟨u, hu, hui⟩
            have hsub : secondNeighbors G (p.getVert i) ∩ L3P ⊆
                (secondNeighbors G (p.getVert i)).filter (· ∈ p.support) := fun z hz =>
              Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).1,
                List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).2⟩
            have hc := Finset.card_le_card hsub; omega
          have hv₁_nadj_pi : ¬ G.Adj v₁ (p.getVert i) := fun hadj => by
            have hsub : ({p.getVert i, p.getVert j} : Finset α) ⊆ pathNbrs G p v₁ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p i⟩
              · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨hv₁a₁, Walk.getVert_mem_support p j⟩
            have hne : p.getVert i ≠ p.getVert j := fun h => hji.symm (getVert_inj_of_isPath hp hi_le hj_le h)
            have hc := (Finset.card_le_card hsub).trans (hdP_le1 v₁ hv₁H)
            rw [Finset.card_pair hne] at hc; omega
          have hpi_N2_v1 : p.getVert i ∈ secondNeighbors G v₁ :=
            mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hv₁H (heq ▸ Walk.getVert_mem_support p i),
              hv₁_nadj_pi, u, huv₁.symm, hui⟩
          have hpi_not_L3P : p.getVert i ∉ L3P := fun hm => by
            have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
            have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
          have hN2v1_le3 : (secondNeighbors G v₁ ∩ L3P).card ≤ 3 := by
            have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P {p.getVert i}
              (Finset.singleton_subset_iff.mpr hpi_N2_v1) (Finset.disjoint_singleton_right.mpr hpi_not_L3P)
            rw [Finset.card_singleton] at hb; omega
          have hNPw_le1 : (pathNbrs G p w ∩ L3P).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (hdP_le1 w hwH)
          -- If `L = 9`, `p_i` and `v₁` overlap inside `L3P` at `p_5` (when `i=3, j=6`) or `p_4` (when `i=6, j=3`).
          have h_L9_ov : L = 9 → 1 ≤ ((secondNeighbors G (p.getVert i) ∩ L3P) ∩
              (secondNeighbors G v₁ ∩ L3P)).card := fun hL9 => by
            have h_cases : (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) := by omega
            rcases h_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hp5_L3P : p.getVert 5 ∈ L3P := by
                apply hL3P_sub_Pset; rw [Finset.mem_sdiff]
                refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 5), fun hm => ?_⟩
                rw [Finset.mem_union] at hm
                rcases hm with hm1 | hm2
                · rw [hNPu_eq, Finset.mem_singleton] at hm1
                  have := getVert_inj_of_isPath hp (by omega) hi_le hm1; omega
                · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                  · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                  · rcases Finset.mem_insert.mp hm2' with h1 | h2
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                    · have := getVert_inj_of_isPath hp (by omega) hj_le (Finset.mem_singleton.mp h2); omega
              have hn35 : ¬ G.Adj (p.getVert 3) (p.getVert 5) := fun hadj => by
                have hd2 : G.dist u (p.getVert 5) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
                have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp5_L3P).1; omega
              have hnv15 : ¬ G.Adj v₁ (p.getVert 5) := fun hadj => by
                have hd2 : G.dist u (p.getVert 5) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp5_L3P).1; omega
              have h53 : p.getVert 5 ∈ secondNeighbors G (p.getVert 3) ∩ L3P :=
                Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                    have := getVert_inj_of_isPath hp (by omega) hi_le h; omega,
                  hn35, p.getVert 4, hp_adj_succ 3 (by omega), hp_adj_succ 4 (by omega)⟩, hp5_L3P⟩
              have h5v : p.getVert 5 ∈ secondNeighbors G v₁ ∩ L3P :=
                Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun heq =>
                    complComp_disjoint_support hv₁H (heq ▸ Walk.getVert_mem_support p 5),
                  hnv15, p.getVert 6, hv₁a₁, hp_adj_pred 6 (by omega) hj_le⟩, hp5_L3P⟩
              exact Finset.card_pos.mpr ⟨p.getVert 5, Finset.mem_inter.mpr ⟨h53, h5v⟩⟩
            · have hp4_L3P : p.getVert 4 ∈ L3P := by
                apply hL3P_sub_Pset; rw [Finset.mem_sdiff]
                refine ⟨List.mem_toFinset.mpr (Walk.getVert_mem_support p 4), fun hm => ?_⟩
                rw [Finset.mem_union] at hm
                rcases hm with hm1 | hm2
                · rw [hNPu_eq, Finset.mem_singleton] at hm1
                  have := getVert_inj_of_isPath hp (by omega) hi_le hm1; omega
                · rcases Finset.mem_insert.mp hm2 with h0 | hm2'
                  · have := getVert_inj_of_isPath hp (by omega) (by omega) h0; omega
                  · rcases Finset.mem_insert.mp hm2' with h1 | h2
                    · have := getVert_inj_of_isPath hp (by omega) (by omega) h1; omega
                    · have := getVert_inj_of_isPath hp (by omega) hj_le (Finset.mem_singleton.mp h2); omega
              have hn64 : ¬ G.Adj (p.getVert 6) (p.getVert 4) := fun hadj => by
                have hd2 : G.dist u (p.getVert 4) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
                have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp4_L3P).1; omega
              have hnv14 : ¬ G.Adj v₁ (p.getVert 4) := fun hadj => by
                have hd2 : G.dist u (p.getVert 4) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                have hd3 := mem_distLayer.mp (Finset.mem_inter.mp hp4_L3P).1; omega
              have h46 : p.getVert 4 ∈ secondNeighbors G (p.getVert 6) ∩ L3P :=
                Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun h => by
                    have := getVert_inj_of_isPath hp (by omega) hi_le h; omega,
                  hn64, p.getVert 5, hp_adj_pred 6 (by omega) hi_le, hp_adj_pred 5 (by omega) (by omega)⟩, hp4_L3P⟩
              have h4v : p.getVert 4 ∈ secondNeighbors G v₁ ∩ L3P :=
                Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun heq =>
                    complComp_disjoint_support hv₁H (heq ▸ Walk.getVert_mem_support p 4),
                  hnv14, p.getVert 3, hv₁a₁, hp_adj_succ 3 (by omega)⟩, hp4_L3P⟩
              exact Finset.card_pos.mpr ⟨p.getVert 4, Finset.mem_inter.mpr ⟨h46, h4v⟩⟩
          -- Now analyze `pathNbrs G p w ∩ L3P` vs `N_2(v₁) ∩ L3P`:
          have hL3P_upper : L = 9 → L3P.card ≤ 5 := fun hL9 => by
            have hov := h_L9_ov hL9
            by_cases hw_empty : (pathNbrs G p w ∩ L3P).card = 0
            · have hc := (Finset.card_le_card hL3P_sub).trans (Finset.card_union_le _ _)
              have hci := Finset.card_union_add_card_inter (secondNeighbors G (p.getVert i) ∩ L3P)
                (secondNeighbors G v₁ ∩ L3P)
              omega
            · obtain ⟨a₂, ha₂_in⟩ := Finset.card_pos.mp (by omega : 0 < (pathNbrs G p w ∩ L3P).card)
              obtain ⟨ha₂P, ha₂L⟩ := Finset.mem_inter.mp ha₂_in
              obtain ⟨hwa₂, ha₂_supp⟩ := mem_pathNbrs.mp ha₂P
              by_cases hwv₁ : G.Adj w v₁
              · have hnv₁a₂ : ¬ G.Adj v₁ a₂ := fun hadj => by
                  have hd2 : G.dist u a₂ ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp ha₂L).1; omega
                have ha₂_N2v1 : a₂ ∈ secondNeighbors G v₁ ∩ L3P :=
                  Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun heq =>
                      complComp_disjoint_support hv₁H (heq ▸ ha₂_supp),
                    hnv₁a₂, w, hwv₁.symm, hwa₂⟩, ha₂L⟩
                have ha₂_eq1 : (pathNbrs G p w ∩ L3P) = {a₂} :=
                  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha₂_in) hNPw_le1).symm
                have hsub' : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
                    (secondNeighbors G v₁ ∩ L3P) := fun z hz => by
                  have hcz := hL3P_sub hz
                  rcases Finset.mem_union.mp hcz with hL | hR
                  · exact hL
                  · rw [ha₂_eq1, Finset.mem_singleton] at hR
                    exact Finset.mem_union_right _ (hR ▸ ha₂_N2v1)
                have hc := Finset.card_le_card hsub'
                have hci := Finset.card_union_add_card_inter (secondNeighbors G (p.getVert i) ∩ L3P)
                  (secondNeighbors G v₁ ∩ L3P)
                omega
              · have hN2v1_le2 : (secondNeighbors G v₁ ∩ L3P).card ≤ 2 := by
                  obtain ⟨_, _, x_w, huxw, hxww⟩ := mem_secondNeighbors.mp hwN2
                  have hx_nP : x_w ∉ p.support := fun hm => by
                    have hm' := mem_pathNbrs.mpr ⟨huxw, hm⟩
                    rw [hNPu_eq, Finset.mem_singleton] at hm'
                    have ha₂_eq_pi : a₂ = p.getVert i := by
                      have hsub : ({a₂, p.getVert i} : Finset α) ⊆ pathNbrs G p w := fun z hz => by
                        rcases Finset.mem_insert.mp hz with rfl | hz'
                        · exact ha₂P
                        · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨(hm' ▸ hxww).symm, Walk.getVert_mem_support p i⟩
                      by_cases heq : a₂ = p.getVert i
                      · exact heq
                      · have hc := (Finset.card_le_card hsub).trans (hdP_le1 w hwH)
                        rw [Finset.card_pair heq] at hc; omega
                    exact hpi_not_L3P (ha₂_eq_pi ▸ ha₂L)
                  have hxH : x_w ∈ H := complComp_adj_mem hu hx_nP huxw
                  have hxv₁ : x_w ≠ v₁ := fun heq => hwv₁ (heq ▸ hxww).symm
                  by_cases hv₁x : G.Adj v₁ x_w
                  · have hw_ne_v1 : w ≠ v₁ := fun heq => (mem_secondNeighbors.mp hwN2).2.1 (heq ▸ huv₁)
                    have hw_N2v1 : w ∈ secondNeighbors G v₁ :=
                      mem_secondNeighbors.mpr ⟨hw_ne_v1, fun h => hwv₁ h.symm, x_w, hv₁x, hxww⟩
                    let S2 : Finset α := {p.getVert i, w}
                    have hS2_card : S2.card = 2 := Finset.card_pair fun heq =>
                      complComp_disjoint_support hwH (heq ▸ Walk.getVert_mem_support p i)
                    have hS2_sub : S2 ⊆ secondNeighbors G v₁ := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact hpi_N2_v1
                      · exact (Finset.mem_singleton.mp hz') ▸ hw_N2v1
                    have hdisj : Disjoint L3P S2 := by
                      rw [Finset.disjoint_left]; intro z hzL hzS
                      rcases Finset.mem_insert.mp hzS with rfl | hz'
                      · exact hpi_not_L3P hzL
                      · exact complComp_disjoint_support hwH
                          (List.mem_toFinset.mp (Finset.mem_inter.mp ((Finset.mem_singleton.mp hz') ▸ hzL)).2)
                    have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P S2 hS2_sub hdisj
                    omega
                  · have hx_N2v1 : x_w ∈ secondNeighbors G v₁ :=
                      mem_secondNeighbors.mpr ⟨hxv₁, hv₁x, u, huv₁.symm, huxw⟩
                    let S2 : Finset α := {p.getVert i, x_w}
                    have hS2_card : S2.card = 2 := Finset.card_pair fun heq =>
                      complComp_disjoint_support hxH (heq ▸ Walk.getVert_mem_support p i)
                    have hS2_sub : S2 ⊆ secondNeighbors G v₁ := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact hpi_N2_v1
                      · exact (Finset.mem_singleton.mp hz') ▸ hx_N2v1
                    have hdisj : Disjoint L3P S2 := by
                      rw [Finset.disjoint_left]; intro z hzL hzS
                      rcases Finset.mem_insert.mp hzS with rfl | hz'
                      · exact hpi_not_L3P hzL
                      · exact complComp_disjoint_support hxH
                          (List.mem_toFinset.mp (Finset.mem_inter.mp ((Finset.mem_singleton.mp hz') ▸ hzL)).2)
                    have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P S2 hS2_sub hdisj
                    omega
                have hc := (Finset.card_le_card hL3P_sub).trans (Finset.card_union_le _ _)
                have hci := Finset.card_union_add_card_inter (secondNeighbors G (p.getVert i) ∩ L3P)
                  (secondNeighbors G v₁ ∩ L3P)
                omega
          have hL3P_upper10 : 10 ≤ L → L3P.card ≤ 6 := fun hL10 => by
            by_cases hw_empty : (pathNbrs G p w ∩ L3P).card = 0
            · have hc := (Finset.card_le_card hL3P_sub).trans (Finset.card_union_le _ _)
              have hc12 := Finset.card_union_le (secondNeighbors G (p.getVert i) ∩ L3P)
                (secondNeighbors G v₁ ∩ L3P)
              omega
            · obtain ⟨a₂, ha₂_in⟩ := Finset.card_pos.mp (by omega : 0 < (pathNbrs G p w ∩ L3P).card)
              obtain ⟨ha₂P, ha₂L⟩ := Finset.mem_inter.mp ha₂_in
              obtain ⟨hwa₂, ha₂_supp⟩ := mem_pathNbrs.mp ha₂P
              by_cases hwv₁ : G.Adj w v₁
              · have hnv₁a₂ : ¬ G.Adj v₁ a₂ := fun hadj => by
                  have hd2 : G.dist u a₂ ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                  have hd3 := mem_distLayer.mp (Finset.mem_inter.mp ha₂L).1; omega
                have ha₂_N2v1 : a₂ ∈ secondNeighbors G v₁ ∩ L3P :=
                  Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨fun heq =>
                      complComp_disjoint_support hv₁H (heq ▸ ha₂_supp),
                    hnv₁a₂, w, hwv₁.symm, hwa₂⟩, ha₂L⟩
                have ha₂_eq1 : (pathNbrs G p w ∩ L3P) = {a₂} :=
                  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha₂_in) hNPw_le1).symm
                have hsub' : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
                    (secondNeighbors G v₁ ∩ L3P) := fun z hz => by
                  have hcz := hL3P_sub hz
                  rcases Finset.mem_union.mp hcz with hL | hR
                  · exact hL
                  · rw [ha₂_eq1, Finset.mem_singleton] at hR
                    exact Finset.mem_union_right _ (hR ▸ ha₂_N2v1)
                have hc := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
                omega
              · have hN2v1_le2 : (secondNeighbors G v₁ ∩ L3P).card ≤ 2 := by
                  obtain ⟨_, _, x_w, huxw, hxww⟩ := mem_secondNeighbors.mp hwN2
                  have hx_nP : x_w ∉ p.support := fun hm => by
                    have hm' := mem_pathNbrs.mpr ⟨huxw, hm⟩
                    rw [hNPu_eq, Finset.mem_singleton] at hm'
                    have ha₂_eq_pi : a₂ = p.getVert i := by
                      have hsub : ({a₂, p.getVert i} : Finset α) ⊆ pathNbrs G p w := fun z hz => by
                        rcases Finset.mem_insert.mp hz with rfl | hz'
                        · exact ha₂P
                        · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨(hm' ▸ hxww).symm, Walk.getVert_mem_support p i⟩
                      by_cases heq : a₂ = p.getVert i
                      · exact heq
                      · have hc := (Finset.card_le_card hsub).trans (hdP_le1 w hwH)
                        rw [Finset.card_pair heq] at hc; omega
                    exact hpi_not_L3P (ha₂_eq_pi ▸ ha₂L)
                  have hxH : x_w ∈ H := complComp_adj_mem hu hx_nP huxw
                  have hxv₁ : x_w ≠ v₁ := fun heq => hwv₁ (heq ▸ hxww).symm
                  by_cases hv₁x : G.Adj v₁ x_w
                  · have hw_ne_v1 : w ≠ v₁ := fun heq => (mem_secondNeighbors.mp hwN2).2.1 (heq ▸ huv₁)
                    have hw_N2v1 : w ∈ secondNeighbors G v₁ :=
                      mem_secondNeighbors.mpr ⟨hw_ne_v1, fun h => hwv₁ h.symm, x_w, hv₁x, hxww⟩
                    let S2 : Finset α := {p.getVert i, w}
                    have hS2_card : S2.card = 2 := Finset.card_pair fun heq =>
                      complComp_disjoint_support hwH (heq ▸ Walk.getVert_mem_support p i)
                    have hS2_sub : S2 ⊆ secondNeighbors G v₁ := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact hpi_N2_v1
                      · exact (Finset.mem_singleton.mp hz') ▸ hw_N2v1
                    have hdisj : Disjoint L3P S2 := by
                      rw [Finset.disjoint_left]; intro z hzL hzS
                      rcases Finset.mem_insert.mp hzS with rfl | hz'
                      · exact hpi_not_L3P hzL
                      · exact complComp_disjoint_support hwH
                          (List.mem_toFinset.mp (Finset.mem_inter.mp ((Finset.mem_singleton.mp hz') ▸ hzL)).2)
                    have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P S2 hS2_sub hdisj
                    omega
                  · have hx_N2v1 : x_w ∈ secondNeighbors G v₁ :=
                      mem_secondNeighbors.mpr ⟨hxv₁, hv₁x, u, huv₁.symm, huxw⟩
                    let S2 : Finset α := {p.getVert i, x_w}
                    have hS2_card : S2.card = 2 := Finset.card_pair fun heq =>
                      complComp_disjoint_support hxH (heq ▸ Walk.getVert_mem_support p i)
                    have hS2_sub : S2 ⊆ secondNeighbors G v₁ := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact hpi_N2_v1
                      · exact (Finset.mem_singleton.mp hz') ▸ hx_N2v1
                    have hdisj : Disjoint L3P S2 := by
                      rw [Finset.disjoint_left]; intro z hzL hzS
                      rcases Finset.mem_insert.mp hzS with rfl | hz'
                      · exact hpi_not_L3P hzL
                      · exact complComp_disjoint_support hxH
                          (List.mem_toFinset.mp (Finset.mem_inter.mp ((Finset.mem_singleton.mp hz') ▸ hzL)).2)
                    have hb := card_secondNeighbors_inter_add_le G h hσ v₁ L3P S2 hS2_sub hdisj
                    omega
                have hc := (Finset.card_le_card hL3P_sub).trans (Finset.card_union_le _ _)
                have hc12 := Finset.card_union_le (secondNeighbors G (p.getVert i) ∩ L3P)
                  (secondNeighbors G v₁ ∩ L3P)
                omega
          by_cases hL10 : 10 ≤ L
          · have := hL3P_upper10 hL10; omega
          · have hL9 : L = 9 := by omega
            have := hL3P_upper hL9; omega
      · -- **SUBCASE 2c (`2 ≤ A₂.card`)**:
        have hA2_ge2 : 2 ≤ A₂.card := by omega
        have hA2_le2 : A₂.card ≤ 2 := by
          have := card_secondNeighbors_le_sigma G h hσ u
          omega
        have hA2_eq2 : A₂.card = 2 := by omega
        obtain ⟨a₁, a₂, ha₁₂, hA2_eq⟩ := Finset.card_eq_two.mp hA2_eq2
        have ha₁_mem : a₁ ∈ A₂ := by rw [hA2_eq]; simp
        have ha₂_mem : a₂ ∈ A₂ := by rw [hA2_eq]; simp
        obtain ⟨ha₁A, ha₁_ne_pi, v₁, hv₁H, huv₁, hv₁a₁⟩ := Finset.mem_filter.mp ha₁_mem
        obtain ⟨ha₂A, ha₂_ne_pi, v₂, hv₂H, huv₂, hv₂a₂⟩ := Finset.mem_filter.mp ha₂_mem
        have ha₁N2 : a₁ ∈ secondNeighbors G u := (Finset.mem_inter.mp (hA2_sub_N2P ha₁_mem)).1
        have ha₂N2 : a₂ ∈ secondNeighbors G u := (Finset.mem_inter.mp (hA2_sub_N2P ha₂_mem)).1
        obtain ⟨j₁, rfl, hj₁_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp ha₁A).1
        obtain ⟨j₂, rfl, hj₂_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp ha₂A).1
        have ⟨hj₁_ge3, hj₁_le'⟩ := hatt_bounds v₁ hv₁H j₁ hj₁_le hv₁a₁
        have ⟨hj₂_ge3, hj₂_le'⟩ := hatt_bounds v₂ hv₂H j₂ hj₂_le hv₂a₂
        have hv₁₂ : v₁ ≠ v₂ := fun heq => ha₁₂ (by
          have hsub : ({p.getVert j₁, p.getVert j₂} : Finset α) ⊆ pathNbrs G p v₁ := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact mem_pathNbrs.mpr ⟨hv₁a₁, Walk.getVert_mem_support p j₁⟩
            · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨heq ▸ hv₂a₂, Walk.getVert_mem_support p j₂⟩
          have hc := (Finset.card_le_card hsub).trans (hdP_le1 v₁ hv₁H)
          rw [Finset.card_pair ha₁₂] at hc; omega)
        have hv₁u : v₁ ≠ u := huv₁.ne.symm
        have hv₂u : v₂ ≠ u := huv₂.ne.symm
        have hij₁ : i ≠ j₁ := fun heq => ha₁_ne_pi (congrArg p.getVert heq.symm)
        have hij₂ : i ≠ j₂ := fun heq => ha₂_ne_pi (congrArg p.getVert heq.symm)
        have hj₁₂ : j₁ ≠ j₂ := fun heq => ha₁₂ (congrArg p.getVert heq)
        have hgap_pair : ∀ x₁ x₂ : α, x₁ ∈ H → x₂ ∈ H → x₁ ≠ x₂ →
            ∀ k₁ k₂, k₁ ≤ p.length → k₂ ≤ p.length → G.Adj x₁ (p.getVert k₁) → G.Adj x₂ (p.getVert k₂) →
            k₁ ≠ k₂ → k₁ + 3 ≤ k₂ ∨ k₂ + 3 ≤ k₁ := by
          intro x₁ x₂ hx₁ hx₂ hx₁₂ k₁ k₂ hk₁ hk₂ ha₁ ha₂ hk₁₂
          obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hx₁ hx₂
          have hq_pos : 1 ≤ q.length := by
            rcases q with _ | _
            · exact absurd rfl hx₁₂
            · simp
          rcases Nat.lt_or_gt_of_ne hk₁₂ with hlt | hgt
          · left
            have := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path hq_disj hlt hk₂ ha₁ ha₂
            omega
          · right
            have := longestPath_gap_ge_pathLen_add_two hmax hp hlen hq_path.reverse
              (fun z hz => hq_disj z (by simpa using hz)) hgt hk₁ ha₂ ha₁
            simp only [Walk.length_reverse] at this; omega
        have hg_ij1 := hgap_pair u v₁ hu hv₁H hv₁u.symm i j₁ hi_le hj₁_le hui hv₁a₁ hij₁
        have hg_ij2 := hgap_pair u v₂ hu hv₂H hv₂u.symm i j₂ hi_le hj₂_le hui hv₂a₂ hij₂
        have hg_j12 := hgap_pair v₁ v₂ hv₁H hv₂H hv₁₂ j₁ j₂ hj₁_le hj₂_le hv₁a₁ hv₂a₂ hj₁₂
        have hL12 : 12 ≤ L := by omega
        -- `M4 := {p_{i-1}, p_{i+1}, p_{j₁}, p_{j₂}} = secondNeighbors G u`, so `ecc(u) ≤ 3`, `N_2(u) ∩ H = ∅`!
        let M4 : Finset α := {p.getVert (i - 1), p.getVert (i + 1), p.getVert j₁, p.getVert j₂}
        have hM4_card : M4.card = 4 := by
          have h1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := hLR_ne
          have h2 : p.getVert (i - 1) ≠ p.getVert j₁ := fun h => hLR_not_att.1 (h ▸ ha₁A)
          have h3 : p.getVert (i - 1) ≠ p.getVert j₂ := fun h => hLR_not_att.1 (h ▸ ha₂A)
          have h4 : p.getVert (i + 1) ≠ p.getVert j₁ := fun h => hLR_not_att.2 (h ▸ ha₁A)
          have h5 : p.getVert (i + 1) ≠ p.getVert j₂ := fun h => hLR_not_att.2 (h ▸ ha₂A)
          rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
              Finset.card_insert_of_notMem (by simp [h4, h5]),
              Finset.card_pair ha₁₂]
        have hM4_sub : M4 ⊆ secondNeighbors G u := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hL_in_N2
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact hR_in_N2
            · rcases Finset.mem_insert.mp hz2 with rfl | hz3
              · exact ha₁N2
              · exact (Finset.mem_singleton.mp hz3) ▸ ha₂N2
        have hN2_le4 := card_secondNeighbors_le_sigma G h hσ u
        have hN2_eq4 : (secondNeighbors G u).card = 4 := by
          have := Finset.card_le_card hM4_sub; omega
        have hN2_eqM4 : secondNeighbors G u = M4 :=
          (Finset.eq_of_subset_of_card_le hM4_sub (by omega)).symm
        have hecc3 : ∀ z, G.dist u z ≤ 3 :=
          ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2_eq4, hσ4])
        have hUniv : ∀ v ∈ H, v ≠ u → G.Adj u v :=
          univ_adj_of_secondNeighbors_complComp_empty G hu fun w hwH hwN2 => by
            rw [hN2_eqM4] at hwN2
            have hwn := complComp_disjoint_support hwH
            rcases Finset.mem_insert.mp hwN2 with rfl | h1
            · exact hwn (Walk.getVert_mem_support p _)
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact hwn (Walk.getVert_mem_support p _)
              · rcases Finset.mem_insert.mp h2 with rfl | h3
                · exact hwn (Walk.getVert_mem_support p _)
                · exact hwn ((Finset.mem_singleton.mp h3) ▸ Walk.getVert_mem_support p _)
        have hA_sub3 : attachSet G p H ⊆ {p.getVert i, p.getVert j₁, p.getVert j₂} := fun z hzA => by
          obtain ⟨hz_supp, w, hwH, hwz⟩ := mem_attachSet.mp hzA
          by_cases huz : G.Adj u z
          · have hm := mem_pathNbrs.mpr ⟨huz, hz_supp⟩
            rw [hNPu_eq, Finset.mem_singleton] at hm
            exact hm ▸ Finset.mem_insert_self _ _
          · have hwu : w ≠ u := fun heq => huz (heq ▸ hwz)
            have hz_ne_pi : z ≠ p.getVert i := fun heq => huz (heq ▸ hui)
            have hz_A2 : z ∈ A₂ := Finset.mem_filter.mpr ⟨hzA, hz_ne_pi, w, hwH, hUniv w hwH hwu, hwz⟩
            rw [hA2_eq] at hz_A2
            exact Finset.mem_insert_of_mem hz_A2
        let L3P := distLayer G u 3 ∩ Pset
        have hL3P_sub_Pset : Pset \ (pathNbrs G p u ∪ M4) ⊆ L3P := fun z hz => by
          obtain ⟨hzP, hz_not⟩ := Finset.mem_sdiff.mp hz
          rw [Finset.mem_union] at hz_not
          have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
          have hzu : z ≠ u := fun heq => complComp_disjoint_support hu (heq ▸ hz_supp)
          have hnzu : ¬ G.Adj u z := fun hadj => hz_not (Or.inl (mem_pathNbrs.mpr ⟨hadj, hz_supp⟩))
          have hz_nN2 : z ∉ secondNeighbors G u := fun hm => hz_not (Or.inr (hN2_eqM4 ▸ hm))
          have hpos : 0 < G.dist u z := h.pos_dist_of_ne hzu.symm
          have hne1 : G.dist u z ≠ 1 := fun h1 => hnzu ((SimpleGraph.dist_eq_one_iff_adj).mp h1)
          have hne2 : G.dist u z ≠ 2 := fun h2 =>
            hz_nN2 (by rw [← distLayer_two_eq_secondNeighbors G h u, mem_distLayer]; exact h2)
          have hle3 := hecc3 z
          exact Finset.mem_inter.mpr ⟨mem_distLayer.mpr (by omega), hzP⟩
        have hL3P_ge8 : 8 ≤ L3P.card := by
          have hunion_le5 : (pathNbrs G p u ∪ M4).card ≤ 5 :=
            (Finset.card_union_le _ _).trans (by rw [hu_dP_eq1, hM4_card])
          have hs := Finset.card_le_card_sdiff_add_card (s := Pset) (t := pathNbrs G p u ∪ M4)
          have hc := Finset.card_le_card hL3P_sub_Pset
          omega
        -- Cover `L3P ⊆ (N_2(p_i) ∩ L3P) ∪ (N_2(v₁) ∩ L3P) ∪ (N_2(v₂) ∩ L3P)`!
        have hL3P_cover : L3P ⊆ (secondNeighbors G (p.getVert i) ∩ L3P) ∪
            (secondNeighbors G v₁ ∩ L3P) ∪ (secondNeighbors G v₂ ∩ L3P) := by
          intro z hz
          obtain ⟨hz3, hzP⟩ := Finset.mem_inter.mp hz
          have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
          have hd3 : G.dist u z = 3 := mem_distLayer.mp hz3
          have hnz_u : ¬ G.Adj u z := fun hadj => by
            have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hadj .nil)
            omega
          rcases L3_all_path_cover G h hu hz3 hz_supp with hzA | ⟨x, hx, hzN2⟩ | ⟨x, hxH, y, hy, hux, hxy, hyz, hzN2⟩
          · have hz3' := hA_sub3 hzA
            exfalso
            rcases Finset.mem_insert.mp hz3' with rfl | hz'
            · exact hnz_u hui
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · have h2 : G.dist u (p.getVert j₁) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hv₁a₁ .nil))
                omega
              · have hzeq := Finset.mem_singleton.mp hz''
                rw [hzeq] at hd3
                have h2 : G.dist u (p.getVert j₂) ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons huv₂ (Walk.cons hv₂a₂ .nil))
                omega
          · rw [hNPu_eq, Finset.mem_singleton] at hx
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx ▸ hzN2, hz⟩))
          · have hyA := (Finset.mem_inter.mp hy).1
            have hyN2 := (Finset.mem_inter.mp hy).2
            have hy3 := hA_sub3 hyA
            rcases Finset.mem_insert.mp hy3 with rfl | hy'
            · exact absurd hui (mem_secondNeighbors.mp hyN2).2.1
            · rcases Finset.mem_insert.mp hy' with rfl | hy''
              · have hnv₁z : ¬ G.Adj v₁ z := fun hadj => by
                  have h2 : G.dist u z ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons huv₁ (Walk.cons hadj .nil))
                  omega
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
                  ⟨mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hv₁H (heq ▸ hz_supp),
                    hnv₁z, p.getVert j₁, hv₁a₁, hyz⟩, hz⟩))
              · have hyeq : y = p.getVert j₂ := Finset.mem_singleton.mp hy''
                rw [hyeq] at hyz
                have hnv₂z : ¬ G.Adj v₂ z := fun hadj => by
                  have h2 : G.dist u z ≤ 2 := by
                    simpa using SimpleGraph.dist_le (Walk.cons huv₂ (Walk.cons hadj .nil))
                  omega
                exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                  ⟨mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hv₂H (heq ▸ hz_supp),
                    hnv₂z, p.getVert j₂, hv₂a₂, hyz⟩, hz⟩)
        have hN2_pi_le2 : (secondNeighbors G (p.getVert i) ∩ L3P).card ≤ 2 := by
          have hNi := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
            hp_pos hw₀ (by omega) (by omega) ⟨u, hu, hui⟩
          let H_non := H.filter fun w => w ≠ u ∧ ¬ G.Adj w (p.getVert i)
          have hH_sub_er : H.erase u ⊆ (H.filter fun w => G.Adj w (p.getVert i)).erase u ∪ H_non := by
            intro w hw
            obtain ⟨hwu, hwH⟩ := Finset.mem_erase.mp hw
            by_cases hadj : G.Adj w (p.getVert i)
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨hwH, hadj⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwH, hwu, hadj⟩)
          have hu_in : u ∈ H.filter fun w => G.Adj w (p.getVert i) := Finset.mem_filter.mpr ⟨hu, hui⟩
          have hNi_er : ((H.filter fun w => G.Adj w (p.getVert i)).erase u).card ≤ 1 := by
            rw [Finset.card_erase_of_mem hu_in]; dsimp only [H]; omega
          have hHer3 : 3 ≤ (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; dsimp only [H]; omega
          have hHnon2 : 2 ≤ H_non.card := by
            have := (Finset.card_le_card hH_sub_er).trans (Finset.card_union_le _ _); omega
          have hHnon_sub : H_non ⊆ secondNeighbors G (p.getVert i) := fun w hw => by
            obtain ⟨hwH, hwu, hnw⟩ := Finset.mem_filter.mp hw
            exact mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hwH
                (heq ▸ Walk.getVert_mem_support p i),
              fun h => hnw h.symm, u, hui.symm, hUniv w hwH hwu⟩
          have hdisj : Disjoint L3P H_non := by
            rw [Finset.disjoint_left]; intro w hwL hwH
            exact complComp_disjoint_support (Finset.mem_filter.mp hwH).1
              (List.mem_toFinset.mp (Finset.mem_inter.mp hwL).2)
          have hb := card_secondNeighbors_inter_add_le G h hσ (p.getVert i) L3P H_non hHnon_sub hdisj
          omega
        have hv_N2_le2 : ∀ v_a k_a v_b k_b, v_a ∈ H → v_b ∈ H → v_a ≠ v_b → v_a ≠ u → v_b ≠ u →
            k_a ≤ p.length → k_b ≤ p.length → i ≠ k_a → i ≠ k_b → k_a ≠ k_b →
            G.Adj u v_a → G.Adj u v_b → G.Adj v_a (p.getVert k_a) → G.Adj v_b (p.getVert k_b) →
            (secondNeighbors G v_a ∩ L3P).card ≤ 2 := by
          intro v_a k_a v_b k_b hvaH hvbH hvab hvau hvbu hka hkb hika hikb hkab huva huvb hvaka hvbkb
          have hva_nadj_pi : ¬ G.Adj v_a (p.getVert i) := fun hadj => by
            have hsub : ({p.getVert i, p.getVert k_a} : Finset α) ⊆ pathNbrs G p v_a := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p i⟩
              · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨hvaka, Walk.getVert_mem_support p k_a⟩
            have hne : p.getVert i ≠ p.getVert k_a := fun h => hika (getVert_inj_of_isPath hp hi_le hka h)
            have hc := (Finset.card_le_card hsub).trans (hdP_le1 v_a hvaH)
            rw [Finset.card_pair hne] at hc; omega
          have hpi_N2 : p.getVert i ∈ secondNeighbors G v_a :=
            mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvaH (heq ▸ Walk.getVert_mem_support p i),
              hva_nadj_pi, u, huva.symm, hui⟩
          have hpi_not_L3P : p.getVert i ∉ L3P := fun hm => by
            have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
            have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
          by_cases hvab_adj : G.Adj v_a v_b
          · have hva_nadj_kb : ¬ G.Adj v_a (p.getVert k_b) := fun hadj => by
              have hsub : ({p.getVert k_a, p.getVert k_b} : Finset α) ⊆ pathNbrs G p v_a := fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact mem_pathNbrs.mpr ⟨hvaka, Walk.getVert_mem_support p k_a⟩
                · exact (Finset.mem_singleton.mp hz') ▸ mem_pathNbrs.mpr ⟨hadj, Walk.getVert_mem_support p k_b⟩
              have hne : p.getVert k_a ≠ p.getVert k_b := fun h => hkab (getVert_inj_of_isPath hp hka hkb h)
              have hc := (Finset.card_le_card hsub).trans (hdP_le1 v_a hvaH)
              rw [Finset.card_pair hne] at hc; omega
            have hkb_N2 : p.getVert k_b ∈ secondNeighbors G v_a :=
              mem_secondNeighbors.mpr ⟨fun heq => complComp_disjoint_support hvaH (heq ▸ Walk.getVert_mem_support p k_b),
                hva_nadj_kb, v_b, hvab_adj, hvbkb⟩
            have hkb_not_L3P : p.getVert k_b ∉ L3P := fun hm => by
              have h2 : G.dist u (p.getVert k_b) ≤ 2 := by
                simpa using SimpleGraph.dist_le (Walk.cons huvb (Walk.cons hvbkb .nil))
              have h3 := mem_distLayer.mp (Finset.mem_inter.mp hm).1; omega
            let S2 : Finset α := {p.getVert i, p.getVert k_b}
            have hS2_card : S2.card = 2 := Finset.card_pair fun h => hikb (getVert_inj_of_isPath hp hi_le hkb h)
            have hS2_sub : S2 ⊆ secondNeighbors G v_a := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hpi_N2
              · exact (Finset.mem_singleton.mp hz') ▸ hkb_N2
            have hdisj : Disjoint L3P S2 := by
              rw [Finset.disjoint_left]; intro z hzL hzS
              rcases Finset.mem_insert.mp hzS with rfl | hz'
              · exact hpi_not_L3P hzL
              · exact hkb_not_L3P ((Finset.mem_singleton.mp hz') ▸ hzL)
            have hb := card_secondNeighbors_inter_add_le G h hσ v_a L3P S2 hS2_sub hdisj
            omega
          · have hvb_N2 : v_b ∈ secondNeighbors G v_a :=
              mem_secondNeighbors.mpr ⟨hvab.symm, hvab_adj, u, huva.symm, huvb⟩
            let S2 : Finset α := {p.getVert i, v_b}
            have hS2_card : S2.card = 2 := Finset.card_pair fun heq =>
              complComp_disjoint_support hvbH (heq ▸ Walk.getVert_mem_support p i)
            have hS2_sub : S2 ⊆ secondNeighbors G v_a := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hpi_N2
              · exact (Finset.mem_singleton.mp hz') ▸ hvb_N2
            have hdisj : Disjoint L3P S2 := by
              rw [Finset.disjoint_left]; intro z hzL hzS
              rcases Finset.mem_insert.mp hzS with rfl | hz'
              · exact hpi_not_L3P hzL
              · exact complComp_disjoint_support hvbH
                  (List.mem_toFinset.mp (Finset.mem_inter.mp ((Finset.mem_singleton.mp hz') ▸ hzL)).2)
            have hb := card_secondNeighbors_inter_add_le G h hσ v_a L3P S2 hS2_sub hdisj
            omega
        have hN2_v1_le2 := hv_N2_le2 v₁ j₁ v₂ j₂ hv₁H hv₂H hv₁₂ hv₁u hv₂u hj₁_le hj₂_le
          hij₁ hij₂ hj₁₂ huv₁ huv₂ hv₁a₁ hv₂a₂
        have hN2_v2_le2 := hv_N2_le2 v₂ j₂ v₁ j₁ hv₂H hv₁H hv₁₂.symm hv₂u hv₁u hj₂_le hj₁_le
          hij₂ hij₁ hj₁₂.symm huv₂ huv₁ hv₂a₂ hv₁a₁
        have hcov : L3P.card ≤ 6 := (Finset.card_le_card hL3P_cover).trans
          ((Finset.card_union_le _ _).trans (by
            have := Finset.card_union_le (secondNeighbors G (p.getVert i) ∩ L3P)
              (secondNeighbors G v₁ ∩ L3P)
            omega))
        omega

omit [DecidableEq α] in
/-- At `σ(G) = 4` with `δ(G) ≥ 3` and `2`-connectedness, no complement component can have
size `≥ 4`. -/
theorem not_complComp_card_ge_four_of_sigma_eq_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hmin3 : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    (hH4 : 4 ≤ (complComp G p w₀).card) : False := by
  classical
  by_cases hCase1 : ∃ u ∈ complComp G p w₀, (pathNbrs G p u).card = 2
  · exact not_complComp_card_ge_four_case1 G h hσ hσ4 h2conn hmin3 hmax hp hlen hp_pos hw₀ hH4 hCase1
  · push Not at hCase1
    exact not_complComp_card_ge_four_case2 G h hσ hσ4 h2conn hmin3 hmax hp hlen hp_pos hw₀ hH4 hCase1

/-! ## Section 4: Main Theorem for `σ(G) = 4` -/

/-- Every vertex in a `2`-connected graph on at least `3` vertices has degree `≥ 2`. -/
private lemma two_le_degree_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hcard : 3 ≤ Fintype.card α)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (v : α) : 2 ≤ G.degree v := by
  classical
  by_contra hlt
  have hv_le1 : G.degree v ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | h1
  · obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨w⟩ := h.preconnected v u
    rcases w with _ | ⟨hvu, _⟩
    · exact huv rfl
    · have hmem : _ ∈ G.neighborFinset v := (mem_neighborFinset G v _).mpr hvu
      have hpos : 0 < G.degree v := by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  · have hcard1 : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
    have hc_ne : v ≠ c := by
      have hm : c ∈ G.neighborFinset v := by rw [hc_eq]; simp
      exact ((mem_neighborFinset G v c).mp hm).ne
    have h_ex_w : ∃ w : α, w ≠ v ∧ w ≠ c := by
      have h0 : 0 < ((Finset.univ : Finset α).erase v |>.erase c).card := by
        have hv_in : v ∈ (Finset.univ : Finset α) := Finset.mem_univ _
        have hc_in : c ∈ (Finset.univ : Finset α).erase v := Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hv_in, Finset.card_univ]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
      exact ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨w, hwv, hwc⟩ := h_ex_w
    have hreach := (h2conn c).preconnected ⟨v, hc_ne⟩ ⟨w, hwc⟩
    obtain ⟨q⟩ := hreach
    rcases q with _ | ⟨hvm, q'⟩
    · exact hwv rfl
    · rename_i m
      have hm_nbr : m.1 ∈ G.neighborFinset v := (mem_neighborFinset G v m.1).mpr hvm
      rw [hc_eq, Finset.mem_singleton] at hm_nbr
      exact m.2 hm_nbr

/-- **Full Resolution of WOWII Conjecture 189 at `σ(G) = 4`**:
Every nontrivial connected finite simple graph `G` satisfying
`max_v distEven(v) ≤ 1 + σ(G)` and `σ(G) = 4` admits a Hamiltonian path. -/
theorem conjecture189_of_sigma_eq_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases h11 : Fintype.card α ≤ 11
  · exact conjecture189_of_card_le_two_sigma_add_three G h hσ (by omega)
  · by_cases hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected
    · exact conjecture189_of_cutVertex G h hσ hcut
    · push Not at hcut
      have hcard3 : 3 ≤ Fintype.card α := by omega
      have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
        fun v => two_le_degree_of_two_connected G h hcard3 hcut v
      by_contra hnt
      have hmin3 : ∀ v : α, 3 ≤ G.degree v :=
        minDeg_ge_three_of_sigma_eq_four_of_not_traceable G h hσ hσ4 hmin2 hnt
      let Good : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
      let L := Nat.findGreatest Good (Fintype.card α)
      obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
      have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
      have hLgood : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
      have hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
        intro a' b' q hq_path
        have hq_le : q.length + 1 ≤ Fintype.card α := by
          simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
        exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
      obtain ⟨a, b, p, hp, hlen⟩ := hLgood
      have hp_pos : 1 ≤ p.length := by
        obtain ⟨x, y, hxy⟩ : ∃ x y : α, G.Adj x y := by
          obtain ⟨u, v, huv⟩ := exists_pair_ne α
          obtain ⟨w⟩ := h.preconnected u v
          rcases w with _ | ⟨hux, _⟩
          · exact absurd rfl huv
          · exact ⟨u, _, hux⟩
        have hle := hmax_L x y (Walk.cons hxy .nil) (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
        simp at hle; omega
      have hex_miss : ∃ w₀ : α, w₀ ∉ p.support := by
        by_contra h_all
        push Not at h_all
        have hham : p.IsHamiltonian := fun v => by
          rw [hp.support_nodup.count]
          simp [h_all v]
        exact hnt ⟨a, b, p, hham⟩
      obtain ⟨w₀, hw₀⟩ := hex_miss
      have hcomp_one : ∀ z : α, z ∉ p.support → (complComp G p z).card = 1 := by
        intro z hz
        have hge1 : 1 ≤ (complComp G p z).card := Finset.card_pos.mpr ⟨z, mem_complComp_self G hz⟩
        have hne2 : (complComp G p z).card ≠ 2 :=
          complComp_card_ne_two G h hσ (by omega) hmin2 hmax_L hp hlen
        have hne3 : (complComp G p z).card ≠ 3 :=
          complComp_card_ne_three_of_sigma_eq_four G h hσ hσ4 hcut hmin3 hmax_L hp hlen hp_pos hz
        have hlt4 : ¬ 4 ≤ (complComp G p z).card :=
          not_complComp_card_ge_four_of_sigma_eq_four G h hσ hσ4 hcut hmin3 hmax_L hp hlen hp_pos hz
        omega
      have hdeg_lt : ∀ z : α, z ∉ p.support → G.degree z < secondSmallestDegree G := by
        intro z hz
        obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp (hcomp_one z hz)
        have hzz' : z = z' := by
          have hm : z ∈ ({z'} : Finset α) := by rw [← hz']; exact mem_complComp_self G hz
          exact Finset.mem_singleton.mp hm
        have hz_eq : complComp G p z = {z} := by rw [hz', hzz']
        have hnbr_on_P : ∀ v : α, G.Adj z v → v ∈ p.support := fun v hzv => by
          by_contra hnv
          have hv_in : v ∈ complComp G p z := complComp_adj_mem (mem_complComp_self G hz) hnv hzv
          rw [hz_eq, Finset.mem_singleton] at hv_in
          rw [hv_in] at hzv
          exact G.loopless.irrefl _ hzv
        exact degree_lt_sigma_of_neighbors_on_path G h hσ hmax_L hp hlen hz hnbr_on_P
      have hlt_le1 := card_degree_lt_sigma_le_one G
      have hW_eq : ∀ z : α, z ∉ p.support → z = w₀ := fun z hz => by
        by_contra hne
        have hsub : ({z, w₀} : Finset α) ⊆ Finset.univ.filter fun v => G.degree v < secondSmallestDegree G :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases Finset.mem_insert.mp hv with hvz | hv'
            · rw [hvz]; exact hdeg_lt z hz
            · rw [Finset.mem_singleton.mp hv']; exact hdeg_lt w₀ hw₀⟩
        have hc := (Finset.card_le_card hsub).trans hlt_le1
        rw [Finset.card_pair hne] at hc; omega
      exact not_singleton_compl_of_sigma_eq_four G h hσ hσ4 hmin2 hmax_L hp hlen hw₀ hW_eq

end Wowii189
