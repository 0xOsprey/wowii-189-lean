module

public import Wowii189.Defs
public import Wowii189.DiamTwo

/-!
# Universal Second-Neighborhood and Longest-Path Component Lemmas

Provides reusable structural tools for all $\sigma(G) \ge 2$ on branch `feat/full-resolution`:
- `secondNeighbors G u`: vertices at distance $2$ from `u` ($v \ne u$, $\neg u \sim v$, common neighbor).
- `card_secondNeighbors_le_sigma`: every WOWII 189 graph satisfies $|N_2(u)| \le \sigma(G)$.
- Pósa / longest-path disjoint-path exclusion lemmas on a longest path $P$.
- **Lemma 1** (`card_secondNeighbors_on_path_ge_deg_add_one`): for $w \notin V(P)$,
  $|N_2(w) \cap V(P)| \ge |N_P(w)| + 1$, and if $N(w) \subseteq V(P)$ then $\deg(w) < \sigma(G)$.
- **Lemma 2** (`card_secondNeighbors_on_path_ge_two_of_nonadj_both_sides`): an internal path
  vertex non-adjacent to some left and some right path vertex has $|N_2(p_j) \cap V(P)| \ge 2$.
- **Lemma 3** (`card_comp_neighbors_of_attach_le_sigma_sub_two`): for any component $H$ of
  $G - V(P)$ in a $2$-connected WOWII 189 graph, every attachment $p_i$ satisfies
  $|N_H(p_i)| \le \sigma(G) - 2$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SecondNeighborhood

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The second neighborhood $N_2(u)$ of `u`: vertices `v ≠ u` non-adjacent to `u`
that share a common neighbor with `u`. -/
noncomputable def secondNeighbors (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun v => v ≠ u ∧ ¬ G.Adj u v ∧ ∃ x : α, G.Adj u x ∧ G.Adj x v

theorem mem_secondNeighbors {G : SimpleGraph α} [DecidableRel G.Adj] {u v : α} :
    v ∈ secondNeighbors G u ↔ v ≠ u ∧ ¬ G.Adj u v ∧ ∃ x : α, G.Adj u x ∧ G.Adj x v := by
  classical
  simp [secondNeighbors]

theorem card_secondNeighbors_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (u : α) :
    (secondNeighbors G u).card ≤ secondSmallestDegree G := by
  classical
  have hsub : secondNeighbors G u ⊆
      Finset.univ.filter fun w => w ≠ u ∧ Even (G.dist u w) := by
    intro v hv
    obtain ⟨hvu, hnuv, x, hux, hxv⟩ := mem_secondNeighbors.mp hv
    have hle2 : G.dist u v ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hux (Walk.cons hxv .nil))
    have hpos : 0 < G.dist u v := h.pos_dist_of_ne hvu.symm
    have hne1 : G.dist u v ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnuv
    have hd2 : G.dist u v = 2 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hd2 ▸ ⟨1, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (card_pos_even_dist_le_sigma G hσ u)

omit [Fintype α] [DecidableEq α] in
lemma getVert_inj_of_isPath {G : SimpleGraph α} {a b : α}
    {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  have hget : p.support[i] = p.support[j] := by
    rw [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj]
    exact heq
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

omit [Fintype α] [DecidableEq α] in
lemma walk_split_at_path {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k < p.length →
      ∃ p₁ : G.Walk u (p.getVert k), ∃ _ : G.Adj (p.getVert k) (p.getVert (k + 1)),
        ∃ p₂ : G.Walk (p.getVert (k + 1)) v,
          p₁.length = k ∧ p₂.length = p.length - k - 1 ∧
          p.support = p₁.support ++ p₂.support ∧
          (∀ j ≤ k, p₁.getVert j = p.getVert j) ∧
          (∀ j ≤ p₂.length, p₂.getVert j = p.getVert (k + 1 + j))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h .nil, 0, _ =>
      ⟨.nil, h, .nil, rfl, by simp, rfl,
        fun j hj => by cases j with | zero => rfl | succ => omega,
        fun j hj => by cases j with | zero => rfl | succ => simp at hj⟩
  | _, _, .cons h (.cons h' q'), 0, _ =>
      ⟨.nil, h, .cons h' q', rfl, by rw [Walk.length_cons, Nat.sub_zero, Nat.add_sub_cancel]; rfl,
        rfl,
        fun j hj => by cases j with | zero => rfl | succ => omega,
        fun j _ => by
          conv_rhs => rw [Walk.getVert_cons _ h (by omega : 0 + 1 + j ≠ 0)]
          congr 1; omega⟩
  | _, _, .cons h q, k + 1, hk => by
      have hk' : k < q.length := by simpa using hk
      obtain ⟨q₁, hxy, q₂, hq₁, hq₂, hsupp, hget1, hget2⟩ := walk_split_at_path q k hk'
      refine ⟨Walk.cons h q₁, hxy, q₂, by simp [hq₁], ?_, congrArg (_ :: ·) hsupp, ?_, ?_⟩
      · calc q₂.length = q.length - k - 1 := hq₂
          _ = (Walk.cons h q).length - (k + 1) - 1 := by rw [Walk.length_cons]; omega
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' => exact hget1 j' (by omega)
      · intro j hj
        conv_rhs => rw [Walk.getVert_cons _ h (by omega : k + 1 + 1 + j ≠ 0)]
        rw [show k + 1 + 1 + j - 1 = k + 1 + j by omega]
        exact hget2 j hj

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_start_of_not_mem {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) : ¬ G.Adj w a := by
  intro hadj
  have hq : (Walk.cons hadj p).IsPath := Walk.IsPath.cons hp hw
  have hle := hmax w b (Walk.cons hadj p) hq
  simp only [Walk.length_cons, hlen] at hle
  omega

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_end_of_not_mem {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) : ¬ G.Adj w b := by
  intro hadj
  have hq : (p.concat hadj.symm).IsPath := hp.concat hw hadj.symm
  have hle := hmax a w (p.concat hadj.symm) hq
  simp only [Walk.length_concat, hlen] at hle
  omega

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_consec_of_disjoint_path {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk w₁ w₂} (hq : q.IsPath) (hdisj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i < p.length) (hw₁ : G.Adj w₁ (p.getVert i)) :
    ¬ G.Adj w₂ (p.getVert (i + 1)) := by
  intro hw₂
  obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_p, _, _⟩ := walk_split_at_path p i hi
  let r : G.Walk a b := p₁.append (Walk.cons hw₁.symm (q.append (Walk.cons hw₂ p₂)))
  have hr_len : r.length = p.length + q.length + 1 := by
    simp only [r, Walk.length_append, Walk.length_cons]
    omega
  have hr_supp : r.support = p₁.support ++ (q.support ++ p₂.support) := by
    simp only [r, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hp_nodup : (p₁.support ++ p₂.support).Nodup := by
    rw [← hsupp_p]; exact hp.support_nodup
  have hnodup_p₁₂ : p₁.support.Nodup ∧ p₂.support.Nodup :=
    ⟨hp_nodup.of_append_left, hp_nodup.of_append_right⟩
  have hr_perm : r.support.Perm (q.support ++ p.support) := by
    rw [hr_supp, hsupp_p]
    have h1 : (p₁.support ++ (q.support ++ p₂.support)).Perm ((p₁.support ++ q.support) ++ p₂.support) := by
      rw [List.append_assoc]
    have h2 : ((p₁.support ++ q.support) ++ p₂.support).Perm ((q.support ++ p₁.support) ++ p₂.support) :=
      List.Perm.append_right p₂.support List.perm_append_comm
    have h3 : ((q.support ++ p₁.support) ++ p₂.support).Perm (q.support ++ (p₁.support ++ p₂.support)) := by
      rw [List.append_assoc]
    exact (h1.trans h2).trans h3
  have hr_nodup : r.support.Nodup :=
    hr_perm.nodup_iff.mpr
      (List.nodup_append.mpr ⟨hq.support_nodup, hp.support_nodup, fun z hzq z' hzp heq =>
        hdisj z hzq (heq ▸ hzp)⟩)
  have hr_path : r.IsPath := Walk.IsPath.mk' hr_nodup
  have hle := hmax a b r hr_path
  omega

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_consec_of_not_mem {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) {i : ℕ} (hi : i < p.length) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj w (p.getVert (i + 1)) :=
  longestPath_not_adj_consec_of_disjoint_path hmax hp hlen Walk.IsPath.nil
    (fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hw)
    hi hwi

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_start_succ_of_not_mem {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) {i : ℕ} (hi : i < p.length) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj a (p.getVert (i + 1)) := by
  intro ha
  obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_p, _, _⟩ := walk_split_at_path p i hi
  let r : G.Walk w b := Walk.cons hwi (p₁.reverse.append (Walk.cons ha p₂))
  have hr_len : r.length = p.length + 1 := by
    simp only [r, Walk.length_cons, Walk.length_append, Walk.length_reverse]
    omega
  have hr_supp : r.support = w :: (p₁.support.reverse ++ p₂.support) := by
    simp only [r, Walk.support_cons, Walk.support_append, Walk.support_reverse, List.tail_cons]
  have hr_perm : r.support.Perm (w :: p.support) := by
    rw [hr_supp, hsupp_p]
    exact List.Perm.cons w (List.Perm.append_right p₂.support p₁.support.reverse_perm)
  have hr_nodup : r.support.Nodup :=
    hr_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hp.support_nodup⟩)
  have hle := hmax w b r (Walk.IsPath.mk' hr_nodup)
  omega

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_end_pred_of_not_mem {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p.length) (hwi : G.Adj w (p.getVert i)) :
    ¬ G.Adj b (p.getVert (i - 1)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hrev_len : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  have hk : p.length - i < p.reverse.length := by simp; omega
  have hget1 : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [Walk.getVert_reverse]
    congr 1; omega
  have hget2 : p.reverse.getVert (p.length - i + 1) = p.getVert (i - 1) := by
    rw [Walk.getVert_reverse]
    congr 1; omega
  rw [← hget2]
  exact longestPath_not_adj_start_succ_of_not_mem hmax hp_rev hrev_len hw_rev hk (hget1 ▸ hwi)

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_succ_of_disjoint_path {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk w₁ w₂} (hq : q.IsPath) (hdisj : ∀ z ∈ q.support, z ∉ p.support)
    {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (hw₁ : G.Adj w₁ (p.getVert i)) (hw₂ : G.Adj w₂ (p.getVert j)) :
    ¬ G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) := by
  intro hadj
  obtain ⟨p_left, _, p₃, hpL_len, hp₃_len, hsupp_p, hgetL, _⟩ := walk_split_at_path p j hj
  have hiL : i < p_left.length := by omega
  obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_pL, _, _⟩ := walk_split_at_path p_left i hiL
  have hpi : p_left.getVert i = p.getVert i := hgetL i (by omega)
  have hpi1 : p_left.getVert (i + 1) = p.getVert (i + 1) := hgetL (i + 1) (by omega)
  have hw₁' : G.Adj w₁ (p_left.getVert i) := hpi ▸ hw₁
  have hadj' : G.Adj (p_left.getVert (i + 1)) (p.getVert (j + 1)) := hpi1 ▸ hadj
  let r : G.Walk a b :=
    p₁.append (Walk.cons hw₁'.symm (q.append (Walk.cons hw₂ (p₂.reverse.append (Walk.cons hadj' p₃)))))
  have hr_len : r.length = p.length + q.length + 1 := by
    simp only [r, Walk.length_append, Walk.length_cons, Walk.length_reverse]
    omega
  have hr_supp : r.support = p₁.support ++ q.support ++ p₂.support.reverse ++ p₃.support := by
    simp only [r, Walk.support_append, Walk.support_cons, Walk.support_reverse, List.tail_cons,
      List.append_assoc]
  have hp_supp_eq : p.support = p₁.support ++ p₂.support ++ p₃.support := by
    rw [hsupp_p, hsupp_pL]
  have hr_perm : r.support.Perm (q.support ++ p.support) := by
    rw [hr_supp, hp_supp_eq]
    have h1 : (p₁.support ++ q.support ++ p₂.support.reverse ++ p₃.support).Perm
        (p₁.support ++ q.support ++ p₂.support ++ p₃.support) :=
      List.Perm.append_right p₃.support
        (List.Perm.append_left (p₁.support ++ q.support) p₂.support.reverse_perm)
    refine h1.trans ?_
    have h2 : (p₁.support ++ q.support ++ p₂.support ++ p₃.support).Perm
        (q.support ++ p₁.support ++ p₂.support ++ p₃.support) := by
      simpa [List.append_assoc] using
        List.Perm.append_right (p₂.support ++ p₃.support)
          (List.perm_append_comm : (p₁.support ++ q.support).Perm (q.support ++ p₁.support))
    simpa [List.append_assoc] using h2
  have hr_nodup : r.support.Nodup :=
    hr_perm.nodup_iff.mpr
      (List.nodup_append.mpr ⟨hq.support_nodup, hp.support_nodup, fun z hzq z' hzp heq =>
        hdisj z hzq (heq ▸ hzp)⟩)
  have hle := hmax a b r (Walk.IsPath.mk' hr_nodup)
  omega

omit [Fintype α] [DecidableEq α] in
lemma longestPath_not_adj_pred_of_disjoint_path {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk w₁ w₂} (hq : q.IsPath) (hdisj : ∀ z ∈ q.support, z ∉ p.support)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ p.length)
    (hw₁ : G.Adj w₁ (p.getVert i)) (hw₂ : G.Adj w₂ (p.getVert j)) :
    ¬ G.Adj (p.getVert (i - 1)) (p.getVert (j - 1)) := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hrev_len : p.reverse.length = L := by simp [hlen]
  have hdisj_rev : ∀ z ∈ q.reverse.support, z ∉ p.reverse.support := by
    intro z hz hzp
    exact hdisj z (by simpa using hz) (by simpa using hzp)
  have hj' : p.length - j < p.length - i := by omega
  have hi' : p.length - i < p.reverse.length := by simp; omega
  have hget_j : p.reverse.getVert (p.length - j) = p.getVert j := by
    rw [Walk.getVert_reverse]; congr 1; omega
  have hget_i : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [Walk.getVert_reverse]; congr 1; omega
  have hget_j1 : p.reverse.getVert (p.length - j + 1) = p.getVert (j - 1) := by
    rw [Walk.getVert_reverse]; congr 1; omega
  have hget_i1 : p.reverse.getVert (p.length - i + 1) = p.getVert (i - 1) := by
    rw [Walk.getVert_reverse]; congr 1; omega
  rw [← hget_i1, ← hget_j1, adj_comm]
  exact longestPath_not_adj_succ_of_disjoint_path hmax hp_rev hrev_len hq.reverse hdisj_rev
    hj' hi' (hget_j ▸ hw₂) (hget_i ▸ hw₁)

omit [Fintype α] [DecidableEq α] in
lemma longestPath_index_ge_two_of_adj_in_compl {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₁ w₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₁ : w₁ ∉ p.support) (hw₂ : w₂ ∉ p.support) (hw₁₂ : G.Adj w₁ w₂)
    {i : ℕ} (hi : i ≤ p.length) (hw₁i : G.Adj w₁ (p.getVert i)) :
    2 ≤ i ∧ i + 2 ≤ p.length := by
  have hi0 : i ≠ 0 := by
    intro h0
    subst h0
    rw [Walk.getVert_zero] at hw₁i
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw₁ hw₁i
  have hiL : i ≠ p.length := by
    intro hL
    rw [hL, Walk.getVert_length] at hw₁i
    exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw₁ hw₁i
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    have hi1 : i = 1 := by omega
    subst hi1
    obtain ⟨_, _, p₂, _, hp₂_len, hsupp_p, _, _⟩ := walk_split_at_path p 0 (by omega)
    let r : G.Walk w₂ b := Walk.cons hw₁₂.symm (Walk.cons hw₁i p₂)
    have hr_len : r.length = p.length + 1 := by
      simp only [r, Walk.length_cons]; omega
    have hr_supp : r.support = w₂ :: w₁ :: p₂.support := rfl
    have hp₂_sub : ∀ z ∈ p₂.support, z ∈ p.support := fun z hz => by
      rw [hsupp_p]; exact List.mem_append_right _ hz
    have hp₂_nodup : p₂.support.Nodup := by
      have hn := hp.support_nodup
      rw [hsupp_p] at hn
      exact hn.of_append_right
    have hw₁_np₂ : w₁ ∉ p₂.support := fun hmem => hw₁ (hp₂_sub _ hmem)
    have hw₂_np₂ : w₂ ∉ w₁ :: p₂.support := by
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hw₁₂.ne rfl
      · exact hw₂ (hp₂_sub _ hmem')
    have hr_nodup : r.support.Nodup := by
      rw [hr_supp]
      exact List.nodup_cons.mpr ⟨hw₂_np₂, List.nodup_cons.mpr ⟨hw₁_np₂, hp₂_nodup⟩⟩
    have hle := hmax w₂ b r (Walk.IsPath.mk' hr_nodup)
    omega
  have hi_leL2 : i + 2 ≤ p.length := by
    by_contra hlt
    have hiL1 : i = p.length - 1 := by omega
    have hp_rev : p.reverse.IsPath := hp.reverse
    have hrev_len : p.reverse.length = L := by simp [hlen]
    have hw₁_rev : w₁ ∉ p.reverse.support := by simpa using hw₁
    have hw₂_rev : w₂ ∉ p.reverse.support := by simpa using hw₂
    have h1_rev : p.reverse.getVert 1 = p.getVert i := by
      rw [Walk.getVert_reverse]
      congr 1; omega
    obtain ⟨_, _, p₂, _, hp₂_len, hsupp_p, _, _⟩ :=
      walk_split_at_path p.reverse 0 (by simp; omega)
    let r : G.Walk w₂ a := Walk.cons hw₁₂.symm (Walk.cons (h1_rev ▸ hw₁i) p₂)
    have hr_len : r.length = p.reverse.length + 1 := by
      simp only [r, Walk.length_cons]; omega
    have hp₂_sub : ∀ z ∈ p₂.support, z ∈ p.reverse.support := fun z hz => by
      rw [hsupp_p]; exact List.mem_append_right _ hz
    have hp₂_nodup : p₂.support.Nodup := by
      have hn := hp_rev.support_nodup
      rw [hsupp_p] at hn
      exact hn.of_append_right
    have hr_nodup : r.support.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun hmem => hw₁_rev (hp₂_sub _ hmem), hp₂_nodup⟩⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hw₁₂.ne rfl
      · exact hw₂_rev (hp₂_sub _ hmem')
    have hle := hmax w₂ a r (Walk.IsPath.mk' hr_nodup)
    rw [hr_len, hrev_len] at hle
    omega
  exact ⟨hi_ge2, hi_leL2⟩

/-- **Lemma 1**: Any outside vertex `w ∉ V(P)` with neighbors on `P` satisfies
`|N_2(w) ∩ V(P)| ≥ |N_P(w)| + 1`. -/
lemma card_secondNeighbors_on_path_ge_deg_add_one {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hI : ((Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)).Nonempty) :
    ((Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)).card + 1 ≤
      ((secondNeighbors G w) ∩ p.support.toFinset).card := by
  classical
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  let imax := I.max' hI
  have himax_mem : imax ∈ I := Finset.max'_mem I hI
  have himax_lt : imax < p.length := (hI_bounds imax himax_mem).2
  have himax_adj : G.Adj w (p.getVert imax) := (Finset.mem_filter.mp himax_mem).2
  let predImg := I.image fun i => p.getVert (i - 1)
  have hp_imax1_nmem : p.getVert (imax + 1) ∉ predImg := by
    intro hmem
    obtain ⟨i, hiI, heq⟩ := Finset.mem_image.mp hmem
    have hi_le : i ≤ imax := Finset.le_max' I i hiI
    have hi_bounds := hI_bounds i hiI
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
  have hS_sub : S ⊆ (secondNeighbors G w) ∩ p.support.toFinset := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_pred
    · have hv_supp : p.getVert (imax + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hvw : p.getVert (imax + 1) ≠ w := fun heq => hw (heq ▸ hv_supp)
      have hnadj : ¬ G.Adj w (p.getVert (imax + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw himax_lt himax_adj
      have hpath_edge : G.Adj (p.getVert imax) (p.getVert (imax + 1)) :=
        p.adj_getVert_succ himax_lt
      exact Finset.mem_inter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert imax, himax_adj, hpath_edge⟩,
         List.mem_toFinset.mpr hv_supp⟩
    · obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hv_pred
      have hi_b := hI_bounds i hiI
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hiI).2
      have hv_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
      have hvw : p.getVert (i - 1) ≠ w := fun heq => hw (heq ▸ hv_supp)
      have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := by
        intro hadj
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega) hadj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      have hpath_edge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h := p.adj_getVert_succ (i := i - 1) (by omega)
        have hstep : i - 1 + 1 = i := by omega
        exact (hstep ▸ h).symm
      exact Finset.mem_inter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert i, hwi, hpath_edge⟩,
         List.mem_toFinset.mpr hv_supp⟩
  have hS_card : S.card = I.card + 1 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hp_imax1_nmem, hpred_card]
  have hc := Finset.card_le_card hS_sub
  dsimp only [I] at hS_card
  omega

lemma degree_lt_sigma_of_neighbors_on_path [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) (hN : ∀ v : α, G.Adj w v → v ∈ p.support) :
    G.degree w < secondSmallestDegree G := by
  classical
  have hpos : 0 < G.degree w := h.preconnected.degree_pos_of_nontrivial w
  have hcard_pos : 0 < (G.neighborFinset w).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hpos
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard_pos
  have hwv₀ : G.Adj w v₀ := (G.mem_neighborFinset w v₀).mp hv₀
  obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hN v₀ hwv₀)
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hI_ne : I.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₀_eq ▸ hwv₀⟩⟩
  have hbij : I.card = G.degree w := by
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
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hN v hwv)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hwv⟩, hi_eq⟩
  have h1 := card_secondNeighbors_on_path_ge_deg_add_one hmax hp hlen hw hI_ne
  have h2 : ((secondNeighbors G w) ∩ p.support.toFinset).card ≤ (secondNeighbors G w).card :=
    Finset.card_le_card Finset.inter_subset_left
  have h3 := card_secondNeighbors_le_sigma G h hσ w
  dsimp only [I] at hbij
  omega

/-- **Lemma 2 (Path-Boundary Lemma)**: Any internal path vertex `p_j` (`1 ≤ j < p.length`)
with a non-neighbor to its left (`l < j`) and a non-neighbor to its right (`j < r ≤ p.length`)
has at least `2` second neighbors on `P`. -/
lemma card_secondNeighbors_on_path_ge_two_of_nonadj_both_sides
    {G : SimpleGraph α} [DecidableRel G.Adj] {a b : α}
    {p : G.Walk a b} (hp : p.IsPath) {j : ℕ} (_hj1 : 1 ≤ j) (hjL : j < p.length)
    (hl : ∃ l : ℕ, l < j ∧ ¬ G.Adj (p.getVert j) (p.getVert l))
    (hr : ∃ r : ℕ, j < r ∧ r ≤ p.length ∧ ¬ G.Adj (p.getVert j) (p.getVert r)) :
    2 ≤ ((secondNeighbors G (p.getVert j)) ∩ p.support.toFinset).card := by
  classical
  let Lset := (Finset.range j).filter fun l => ¬ G.Adj (p.getVert j) (p.getVert l)
  have hL_ne : Lset.Nonempty := by
    obtain ⟨l, hlj, hnl⟩ := hl
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlj, hnl⟩⟩
  let lstar := Lset.max' hL_ne
  have hlstar_mem : lstar ∈ Lset := Finset.max'_mem Lset hL_ne
  have hlstar_lt : lstar < j := Finset.mem_range.mp (Finset.mem_filter.mp hlstar_mem).1
  have hlstar_nadj : ¬ G.Adj (p.getVert j) (p.getVert lstar) :=
    (Finset.mem_filter.mp hlstar_mem).2
  have hlstar_ne_j1 : lstar + 1 ≠ j := by
    intro heq
    have hadj : G.Adj (p.getVert lstar) (p.getVert (lstar + 1)) :=
      p.adj_getVert_succ (by omega)
    exact hlstar_nadj ((heq ▸ hadj).symm)
  have hlstar1_lt : lstar + 1 < j := by omega
  have hlstar1_adj : G.Adj (p.getVert j) (p.getVert (lstar + 1)) := by
    by_contra hn
    have hmem : lstar + 1 ∈ Lset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlstar1_lt, hn⟩
    have hle := Finset.le_max' Lset (lstar + 1) hmem
    omega
  have hlstar_in_N2 : p.getVert lstar ∈ secondNeighbors G (p.getVert j) := by
    have hne : p.getVert lstar ≠ p.getVert j := fun heq =>
      hlstar_lt.ne (getVert_inj_of_isPath hp (by omega) (by omega) heq)
    exact mem_secondNeighbors.mpr
      ⟨hne, hlstar_nadj, p.getVert (lstar + 1), hlstar1_adj,
        (p.adj_getVert_succ (by omega : lstar < p.length)).symm⟩

  let Rset := (Finset.range (p.length + 1)).filter fun r =>
    j < r ∧ ¬ G.Adj (p.getVert j) (p.getVert r)
  have hR_ne : Rset.Nonempty := by
    obtain ⟨r, hjr, hrL, hnr⟩ := hr
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjr, hnr⟩⟩
  let rstar := Rset.min' hR_ne
  have hrstar_mem : rstar ∈ Rset := Finset.min'_mem Rset hR_ne
  have hrstar_le : rstar ≤ p.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrstar_mem).1)
  have hrstar_gt : j < rstar := (Finset.mem_filter.mp hrstar_mem).2.1
  have hrstar_nadj : ¬ G.Adj (p.getVert j) (p.getVert rstar) :=
    (Finset.mem_filter.mp hrstar_mem).2.2
  have hrstar_ne_j1 : j + 1 ≠ rstar := by
    intro heq
    have hadj : G.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ hjL
    exact hrstar_nadj (heq ▸ hadj)
  have hrstar_gt1 : j < rstar - 1 := by omega
  have hrstar1_adj : G.Adj (p.getVert j) (p.getVert (rstar - 1)) := by
    by_contra hn
    have hmem : rstar - 1 ∈ Rset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrstar_gt1, hn⟩
    have hle := Finset.min'_le Rset (rstar - 1) hmem
    omega
  have hrstar_in_N2 : p.getVert rstar ∈ secondNeighbors G (p.getVert j) := by
    have hne : p.getVert rstar ≠ p.getVert j := fun heq =>
      hrstar_gt.ne' (getVert_inj_of_isPath hp (by omega) (by omega) heq)
    have hadj_step : G.Adj (p.getVert (rstar - 1)) (p.getVert rstar) := by
      have h := p.adj_getVert_succ (i := rstar - 1) (by omega)
      have hstep : rstar - 1 + 1 = rstar := by omega
      exact hstep ▸ h
    exact mem_secondNeighbors.mpr
      ⟨hne, hrstar_nadj, p.getVert (rstar - 1), hrstar1_adj, hadj_step⟩

  have hdiff : p.getVert lstar ≠ p.getVert rstar := fun heq => by
    have := getVert_inj_of_isPath hp (by omega) hrstar_le heq
    omega
  have hsub : ({p.getVert lstar, p.getVert rstar} : Finset α) ⊆
      (secondNeighbors G (p.getVert j)) ∩ p.support.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_inter.mpr ⟨hlstar_in_N2, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_inter.mpr ⟨hrstar_in_N2, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair hdiff] at hc

/-- The connected component of `w₀` in `G - V(P)`. -/
noncomputable def complComp (G : SimpleGraph α) {a b : α} (p : G.Walk a b) (w₀ : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter fun w => ∃ q : G.Walk w₀ w, ∀ z ∈ q.support, z ∉ p.support

omit [DecidableEq α] in
lemma mem_complComp_self (G : SimpleGraph α) {a b : α} {p : G.Walk a b} {w₀ : α}
    (hw₀ : w₀ ∉ p.support) : w₀ ∈ complComp G p w₀ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.nil, fun z hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hw₀⟩

omit [DecidableEq α] in
lemma complComp_disjoint_support {G : SimpleGraph α} {a b : α} {p : G.Walk a b} {w₀ w : α}
    (hw : w ∈ complComp G p w₀) : w ∉ p.support := by
  classical
  obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hw).2
  exact hq w q.end_mem_support

omit [DecidableEq α] in
lemma complComp_adj_mem {G : SimpleGraph α} {a b : α} {p : G.Walk a b} {w₀ w w' : α}
    (hw : w ∈ complComp G p w₀) (hw' : w' ∉ p.support) (hadj : G.Adj w w') :
    w' ∈ complComp G p w₀ := by
  classical
  obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hw).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.concat hadj, fun z hz => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hzq | rfl
  · exact hq z hzq
  · exact hw'

omit [DecidableEq α] in
lemma exists_disjoint_path_of_mem_complComp {G : SimpleGraph α} {a b : α}
    {p : G.Walk a b} {w₀ w₁ w₂ : α}
    (h₁ : w₁ ∈ complComp G p w₀) (h₂ : w₂ ∈ complComp G p w₀) :
    ∃ q : G.Walk w₁ w₂, q.IsPath ∧ ∀ z ∈ q.support, z ∉ p.support := by
  classical
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨q₂, hq₂⟩ := (Finset.mem_filter.mp h₂).2
  let r := (q₁.reverse.append q₂).toPath
  refine ⟨r.1, r.2, fun z hz => ?_⟩
  have hsub := Walk.support_toPath_subset_support (q₁.reverse.append q₂) hz
  rw [Walk.support_append, List.mem_append] at hsub
  rcases hsub with h1 | h2
  · exact hq₁ z (by simpa using h1)
  · exact hq₂ z (List.mem_of_mem_tail h2)

omit [Fintype α] [DecidableEq α] in
private lemma walk_first_in_support {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ {u v : α} (q : G.Walk u v), u ∉ p.support → v ∈ p.support →
      ∃ (w : α) (q' : G.Walk u w) (x : α),
        (∀ z ∈ q'.support, z ∉ p.support) ∧ G.Adj w x ∧ x ∈ p.support ∧
        (∀ z ∈ q'.support, z ∈ q.support) ∧ x ∈ q.support
  | u, _, .nil, hu, hv => absurd hv hu
  | u, v, .cons h q₀, hu, hv => by
      rename_i m
      by_cases hm : m ∈ p.support
      · exact ⟨u, .nil, m, fun z hz => by simp at hz; exact hz ▸ hu, h, hm,
          fun z hz => by simp at hz; exact hz ▸ Walk.start_mem_support (.cons h q₀),
          by simp⟩
      · obtain ⟨w, q', x, hq', hwx, hx, hsub, hx_mem⟩ := walk_first_in_support p q₀ hm hv
        exact ⟨w, .cons h q', x,
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hu
            · exact hq' z hz',
          hwx, hx,
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (hsub z hz'),
          List.mem_cons_of_mem _ hx_mem⟩

omit [Fintype α] [DecidableEq α] in
private lemma induce_walk_to_graph {G : SimpleGraph α} {S : Set α} :
    ∀ {u v : {x : α // x ∈ S}}, (G.induce S).Walk u v →
      ∃ q : G.Walk u.1 v.1, ∀ z ∈ q.support, z ∈ S
  | u, _, .nil => ⟨.nil, fun _ hz => by
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ u.2⟩
  | u, _, .cons hadj q₀ => by
      obtain ⟨q', hq'⟩ := induce_walk_to_graph q₀
      exact ⟨.cons hadj q', fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact u.2
        · exact hq' z hz'⟩

lemma two_attachments_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support) :
    ∃ i₁ i₂ : ℕ, 0 < i₁ ∧ i₁ < i₂ ∧ i₂ < p.length ∧
      (∃ w₁ ∈ complComp G p w₀, G.Adj w₁ (p.getVert i₁)) ∧
      (∃ w₂ ∈ complComp G p w₀, G.Adj w₂ (p.getVert i₂)) := by
  classical
  obtain ⟨q₀⟩ := h.preconnected w₀ a
  obtain ⟨w₁, q₁, u₁, hq₁, hw₁u₁, hu₁_mem, _, _⟩ :=
    walk_first_in_support p q₀ hw₀ p.start_mem_support
  have hw₁_comp : w₁ ∈ complComp G p w₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁, hq₁⟩
  have hne_ab : a ≠ b := fun heq => by
    have h0L := getVert_inj_of_isPath hp (by omega : 0 ≤ p.length) le_rfl
      (by rw [Walk.getVert_zero, Walk.getVert_length, heq])
    omega
  obtain ⟨v_alt, hv_alt_mem, hv_alt_ne⟩ : ∃ v ∈ p.support, v ≠ u₁ := by
    by_cases h1 : a = u₁
    · exact ⟨b, p.end_mem_support, fun hbu => hne_ab (h1.trans hbu.symm)⟩
    · exact ⟨a, p.start_mem_support, h1⟩
  have hw₀_ne : w₀ ≠ u₁ := fun heq => hw₀ (heq ▸ hu₁_mem)
  obtain ⟨q_ind⟩ := (h2conn u₁).preconnected ⟨w₀, hw₀_ne⟩ ⟨v_alt, hv_alt_ne⟩
  obtain ⟨q₂_full, hq₂_avoid⟩ := induce_walk_to_graph q_ind
  obtain ⟨w₂, q₂, u₂, hq₂, hw₂u₂, hu₂_mem, _, hu₂_in_q⟩ :=
    walk_first_in_support p q₂_full hw₀ hv_alt_mem
  have hw₂_comp : w₂ ∈ complComp G p w₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₂, hq₂⟩
  have hu₁₂ : u₁ ≠ u₂ := fun heq => (hq₂_avoid u₂ hu₂_in_q) heq.symm
  obtain ⟨j₁, hj₁_eq, hj₁_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu₁_mem
  obtain ⟨j₂, hj₂_eq, hj₂_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu₂_mem
  have hj₁₂_ne : j₁ ≠ j₂ := fun heq => hu₁₂ (hj₁_eq.symm.trans (heq ▸ hj₂_eq))
  have hw₁_nj₁ : G.Adj w₁ (p.getVert j₁) := hj₁_eq ▸ hw₁u₁
  have hw₂_nj₂ : G.Adj w₂ (p.getVert j₂) := hj₂_eq ▸ hw₂u₂
  have hw₁_nmem : w₁ ∉ p.support := complComp_disjoint_support hw₁_comp
  have hw₂_nmem : w₂ ∉ p.support := complComp_disjoint_support hw₂_comp
  have hj₁_bounds : 0 < j₁ ∧ j₁ < p.length := by
    have h0 : j₁ ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw₁_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hw₁_nj₁)
    have hL : j₁ ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw₁_nmem ((hL ▸ Walk.getVert_length p) ▸ hw₁_nj₁)
    omega
  have hj₂_bounds : 0 < j₂ ∧ j₂ < p.length := by
    have h0 : j₂ ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw₂_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hw₂_nj₂)
    have hL : j₂ ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw₂_nmem ((hL ▸ Walk.getVert_length p) ▸ hw₂_nj₂)
    omega
  rcases lt_or_gt_of_ne hj₁₂_ne with hlt | hgt
  · exact ⟨j₁, j₂, hj₁_bounds.1, hlt, hj₂_bounds.2, ⟨w₁, hw₁_comp, hw₁_nj₁⟩, ⟨w₂, hw₂_comp, hw₂_nj₂⟩⟩
  · exact ⟨j₂, j₁, hj₂_bounds.1, hgt, hj₁_bounds.2, ⟨w₂, hw₂_comp, hw₂_nj₂⟩, ⟨w₁, hw₁_comp, hw₁_nj₁⟩⟩

lemma two_boundary_verts_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {a b w₀ : α} {p : G.Walk a b} (hw₀ : w₀ ∉ p.support)
    (hcard2 : 2 ≤ (complComp G p w₀).card) :
    ∃ w₁ ∈ complComp G p w₀, ∃ w₂ ∈ complComp G p w₀,
      w₁ ≠ w₂ ∧ (∃ x ∈ p.support, G.Adj w₁ x) ∧ (∃ y ∈ p.support, G.Adj w₂ y) := by
  classical
  obtain ⟨q₀⟩ := h.preconnected w₀ a
  obtain ⟨w₁, q₁, x, hq₁, hw₁x, hx_mem, _, _⟩ :=
    walk_first_in_support p q₀ hw₀ p.start_mem_support
  have hw₁_comp : w₁ ∈ complComp G p w₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁, hq₁⟩
  have hex_other : ∃ w' ∈ complComp G p w₀, w' ≠ w₁ := by
    by_contra hnone
    push Not at hnone
    have hsub : complComp G p w₀ ⊆ {w₁} := fun u hu => Finset.mem_singleton.mpr (hnone u hu)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  obtain ⟨w', hw'_comp, hw'_ne⟩ := hex_other
  have ha_ne : a ≠ w₁ := fun heq => (complComp_disjoint_support hw₁_comp) (heq ▸ p.start_mem_support)
  obtain ⟨q_ind⟩ := (h2conn w₁).preconnected ⟨w', hw'_ne⟩ ⟨a, ha_ne⟩
  obtain ⟨q₂_full, hq₂_avoid⟩ := induce_walk_to_graph q_ind
  have hw'_nmem : w' ∉ p.support := complComp_disjoint_support hw'_comp
  obtain ⟨w₂, q₂, y, hq₂, hw₂y, hy_mem, hsub_q₂, _⟩ :=
    walk_first_in_support p q₂_full hw'_nmem p.start_mem_support
  have hw₂_comp : w₂ ∈ complComp G p w₀ := by
    obtain ⟨qw', hqw'⟩ := (Finset.mem_filter.mp hw'_comp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, qw'.append q₂, fun z hz => ?_⟩
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hqw' z h1
    · exact hq₂ z (List.mem_of_mem_tail h2)
  have hw₁₂ : w₁ ≠ w₂ := fun heq => (hq₂_avoid w₂ (hsub_q₂ w₂ q₂.end_mem_support)) heq.symm
  exact ⟨w₁, hw₁_comp, w₂, hw₂_comp, hw₁₂, ⟨x, hx_mem, hw₁x⟩, ⟨y, hy_mem, hw₂y⟩⟩

/-- **Lemma 3**: In any $2$-connected WOWII 189 graph, every attachment vertex `p_i`
of a component `H = complComp G p w₀` satisfies `|N_H(p_i)| + 2 ≤ σ(G)`. -/
lemma card_comp_neighbors_of_attach_le_sigma_sub_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hp_pos : 1 ≤ p.length) (hw₀ : w₀ ∉ p.support)
    {i : ℕ} (hi0 : 0 < i) (hiL : i < p.length)
    (hatt : ∃ w ∈ complComp G p w₀, G.Adj w (p.getVert i)) :
    ((complComp G p w₀).filter fun w => G.Adj w (p.getVert i)).card + 2 ≤ secondSmallestDegree G := by
  classical
  obtain ⟨w_att, hw_att_comp, hw_att_adj⟩ := hatt
  obtain ⟨j₁, j₂, hj₁_0, hj₁₂, hj₂_L, ⟨u₁, hu₁_comp, hu₁_adj⟩, ⟨u₂, hu₂_comp, hu₂_adj⟩⟩ :=
    two_attachments_of_two_connected G h h2conn hmax hp hlen hp_pos hw₀
  obtain ⟨i', hi'_0, hi'_L, hi'_ne, w', hw'_comp, hw'_adj⟩ :
      ∃ i' : ℕ, 0 < i' ∧ i' < p.length ∧ i' ≠ i ∧
        ∃ w' ∈ complComp G p w₀, G.Adj w' (p.getVert i') := by
    by_cases h1 : j₁ = i
    · exact ⟨j₂, by omega, hj₂_L, by omega, u₂, hu₂_comp, hu₂_adj⟩
    · exact ⟨j₁, hj₁_0, by omega, h1, u₁, hu₁_comp, hu₁_adj⟩
  let H := complComp G p w₀
  rcases lt_or_gt_of_ne hi'_ne with hlt | hgt
  · -- i' < i: examine p.getVert (i - 1)
    let v := p.getVert (i - 1)
    have h_sub_N2 : H.filter (fun w => G.Adj w (p.getVert i)) ⊆
        secondNeighbors G v \ p.support.toFinset := by
      intro w hw
      have hw_H : w ∈ H := (Finset.mem_filter.mp hw).1
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hw).2
      have hw_nmem : w ∉ p.support := complComp_disjoint_support hw_H
      have hv_supp : v ∈ p.support := Walk.getVert_mem_support p _
      have hwv_ne : w ≠ v := fun heq => hw_nmem (heq ▸ hv_supp)
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw_att_comp hw_H
      have hw_nv : ¬ G.Adj w v := by
        intro hadj
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
          (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hadj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hw_att_adj)
      have hvi : G.Adj v (p.getVert i) := by
        have hstep : i - 1 + 1 = i := by omega
        exact hstep ▸ p.adj_getVert_succ (by omega : i - 1 < p.length)
      exact Finset.mem_sdiff.mpr
        ⟨mem_secondNeighbors.mpr ⟨hwv_ne, fun hadj => hw_nv hadj.symm, p.getVert i, hvi, hwi.symm⟩,
          fun hm => hw_nmem (List.mem_toFinset.mp hm)⟩
    have hl_nadj : ∃ l < i - 1, ¬ G.Adj v (p.getVert l) := by
      refine ⟨i' - 1, by omega, ?_⟩
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw'_comp hw_att_comp
      intro hadj
      exact longestPath_not_adj_pred_of_disjoint_path hmax hp hlen hq_path hq_disj
        (by omega) (by omega : i' < i) (by omega) hw'_adj hw_att_adj hadj.symm
    have hr_nadj : ∃ r, i - 1 < r ∧ r ≤ p.length ∧ ¬ G.Adj v (p.getVert r) := by
      refine ⟨p.length, by omega, le_rfl, ?_⟩
      intro hadj
      have hb := longestPath_not_adj_end_pred_of_not_mem hmax hp hlen
        (complComp_disjoint_support hw_att_comp) hi0 (by omega) hw_att_adj
      rw [Walk.getVert_length] at hadj
      exact hb hadj.symm
    have hP2 := card_secondNeighbors_on_path_ge_two_of_nonadj_both_sides hp (by omega) (by omega)
      hl_nadj hr_nadj
    have hdisj : Disjoint (secondNeighbors G v \ p.support.toFinset)
        (secondNeighbors G v ∩ p.support.toFinset) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hsub_tot : (secondNeighbors G v \ p.support.toFinset) ∪
        (secondNeighbors G v ∩ p.support.toFinset) ⊆ secondNeighbors G v :=
      Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
    have hc_part := Finset.card_le_card hsub_tot
    rw [Finset.card_union_of_disjoint hdisj] at hc_part
    have hc_N2 := card_secondNeighbors_le_sigma G h hσ v
    have hc_att := Finset.card_le_card h_sub_N2
    dsimp only [H] at hc_att
    dsimp only [v] at hP2 hc_part hc_N2 hc_att
    omega
  · -- i < i': examine p.getVert (i + 1)
    let v := p.getVert (i + 1)
    have h_sub_N2 : H.filter (fun w => G.Adj w (p.getVert i)) ⊆
        secondNeighbors G v \ p.support.toFinset := by
      intro w hw
      have hw_H : w ∈ H := (Finset.mem_filter.mp hw).1
      have hwi : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hw).2
      have hw_nmem : w ∉ p.support := complComp_disjoint_support hw_H
      have hv_supp : v ∈ p.support := Walk.getVert_mem_support p _
      have hwv_ne : w ≠ v := fun heq => hw_nmem (heq ▸ hv_supp)
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw_att_comp hw_H
      have hw_nv : ¬ G.Adj w v :=
        longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj hiL hw_att_adj
      have hvi : G.Adj v (p.getVert i) := (p.adj_getVert_succ hiL).symm
      exact Finset.mem_sdiff.mpr
        ⟨mem_secondNeighbors.mpr ⟨hwv_ne, fun hadj => hw_nv hadj.symm, p.getVert i, hvi, hwi.symm⟩,
          fun hm => hw_nmem (List.mem_toFinset.mp hm)⟩
    have hl_nadj : ∃ l < i + 1, ¬ G.Adj v (p.getVert l) := by
      refine ⟨0, by omega, ?_⟩
      have ha := longestPath_not_adj_start_succ_of_not_mem hmax hp hlen
        (complComp_disjoint_support hw_att_comp) hiL hw_att_adj
      intro hadj
      rw [Walk.getVert_zero] at hadj
      exact ha hadj.symm
    have hr_nadj : ∃ r, i + 1 < r ∧ r ≤ p.length ∧ ¬ G.Adj v (p.getVert r) := by
      refine ⟨i' + 1, by omega, by omega, ?_⟩
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hw_att_comp hw'_comp
      exact longestPath_not_adj_succ_of_disjoint_path hmax hp hlen hq_path hq_disj
        hgt hi'_L hw_att_adj hw'_adj
    have hP2 := card_secondNeighbors_on_path_ge_two_of_nonadj_both_sides hp (by omega) (by omega)
      hl_nadj hr_nadj
    have hdisj : Disjoint (secondNeighbors G v \ p.support.toFinset)
        (secondNeighbors G v ∩ p.support.toFinset) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hsub_tot : (secondNeighbors G v \ p.support.toFinset) ∪
        (secondNeighbors G v ∩ p.support.toFinset) ⊆ secondNeighbors G v :=
      Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
    have hc_part := Finset.card_le_card hsub_tot
    rw [Finset.card_union_of_disjoint hdisj] at hc_part
    have hc_N2 := card_secondNeighbors_le_sigma G h hσ v
    have hc_att := Finset.card_le_card h_sub_N2
    dsimp only [H] at hc_att
    dsimp only [v] at hP2 hc_part hc_N2 hc_att
    omega

end SecondNeighborhood

end Wowii189
