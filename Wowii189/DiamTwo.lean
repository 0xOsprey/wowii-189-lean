module

public import Wowii189.CutVertexTraceable

/-!
# Complete Diameter ≤ 2 Resolution of WOWII Conjecture 189

Proves `conjecture189_of_diam_le_two` unconditionally (without any minimum-degree hypothesis):
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and $\operatorname{diam}(G) \le 2$
admits a Hamiltonian path.

## Proof
1. Because every $w \ne v$ lies at distance $1$ or $2$ from $v$, any vertex $v$ has
   $|V| - 1 - \deg(v) \le |\{w \ne v : \operatorname{Even}(d(v, w))\}| \le \sigma(G)$.
2. By `card_degree_lt_sigma_le_one`, at most one vertex has $\deg < \sigma(G)$, so every pair of
   distinct vertices $x \ne y$ satisfies $\deg(x) + \deg(y) \ge |V| - 1$.
3. By Ore's condition for Hamiltonian paths (via longest-path pigeonhole + cycle rotation when a
   missing vertex exists in the connected graph), every connected graph satisfying
   $\forall x \ne y,\, \deg(x) + \deg(y) \ge |V| - 1$ admits a Hamiltonian path.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DiamTwo

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma walk_perm_append_three {β : Type*} (l₁ l₂ l₃ : List β) (u : β) :
    (l₃ ++ l₂.reverse ++ l₁ ++ [u]).Perm (u :: ((l₁ ++ l₃) ++ l₂)) := by
  have h1 : (l₃ ++ l₂.reverse ++ l₁ ++ [u]).Perm (u :: (l₃ ++ l₂.reverse ++ l₁)) :=
    List.perm_append_singleton u _
  refine h1.trans (List.Perm.cons u ?_)
  have h2 : (l₃ ++ l₂.reverse ++ l₁).Perm (l₃ ++ l₂ ++ l₁) :=
    List.Perm.append_right l₁ (List.Perm.append_left l₃ l₂.reverse_perm)
  refine h2.trans ?_
  have h3 : (l₃ ++ l₂ ++ l₁).Perm (l₁ ++ (l₃ ++ l₂)) := List.perm_append_comm
  refine h3.trans ?_
  have h4 : (l₁ ++ (l₃ ++ l₂)).Perm ((l₁ ++ l₃) ++ l₂) := by rw [List.append_assoc]
  exact h4

omit [Fintype α] [DecidableEq α] in
private lemma walk_perm_append_three_alt {β : Type*} (l₁ l₂ l₃ : List β) (u : β) :
    (l₃ ++ l₁.reverse ++ l₂ ++ [u]).Perm (u :: (l₁ ++ (l₂ ++ l₃))) := by
  have h1 : (l₃ ++ l₁.reverse ++ l₂ ++ [u]).Perm (u :: (l₃ ++ l₁.reverse ++ l₂)) :=
    List.perm_append_singleton u _
  refine h1.trans (List.Perm.cons u ?_)
  have h2 : (l₃ ++ l₁.reverse ++ l₂).Perm (l₃ ++ l₁ ++ l₂) :=
    List.Perm.append_right l₂ (List.Perm.append_left l₃ l₁.reverse_perm)
  refine h2.trans ?_
  have h3 : (l₃ ++ l₁ ++ l₂).Perm (l₂ ++ l₃ ++ l₁) := by
    simpa [List.append_assoc] using (List.perm_append_comm : ((l₃ ++ l₁) ++ l₂).Perm _)
  exact h3.trans List.perm_append_comm

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_at {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k < p.length →
      ∃ p₁ : G.Walk u (p.getVert k), ∃ _ : G.Adj (p.getVert k) (p.getVert (k + 1)),
        ∃ p₂ : G.Walk (p.getVert (k + 1)) v,
          p₁.length = k ∧ p₂.length = p.length - k - 1 ∧
          p.support = p₁.support ++ p₂.support
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h .nil, 0, _ => ⟨.nil, h, .nil, rfl, by simp, rfl⟩
  | _, _, .cons h (.cons h' q'), 0, _ =>
      ⟨.nil, h, .cons h' q', rfl, by rw [Walk.length_cons, Nat.sub_zero, Nat.add_sub_cancel]; rfl, rfl⟩
  | _, _, .cons h q, k + 1, hk => by
      have hk' : k < q.length := by simpa using hk
      obtain ⟨q₁, hxy, q₂, hq₁, hq₂, hsupp⟩ := walk_split_at q k hk'
      refine ⟨Walk.cons h q₁, hxy, q₂, by simp [hq₁], ?_, by exact congrArg (_ :: ·) hsupp⟩
      calc q₂.length = q.length - k - 1 := hq₂
        _ = (Walk.cons h q).length - (k + 1) - 1 := by rw [Walk.length_cons]; omega

omit [Fintype α] [DecidableEq α] in
private lemma walk_cases_end {G : SimpleGraph α} :
    ∀ {s t : α} (q : G.Walk s t),
      (s = t ∧ q.length = 0) ∨
      (∃ w : α, ∃ _ : G.Adj s w, ∃ q' : G.Walk w t,
        q.length = q'.length + 1 ∧ q.support = s :: q'.support)
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h q' => Or.inr ⟨_, h, q', by simp, rfl⟩

omit [Fintype α] in
private lemma exists_longer_path_of_cycle_cross {G : SimpleGraph α} {a b u x : α}
    (p : G.Walk a b) (hp_path : p.IsPath) (hu_nmem : u ∉ p.support)
    (hx_mem : x ∈ p.support) (hux : G.Adj u x)
    {k : ℕ} (hk : k < p.length)
    (h1 : G.Adj b (p.getVert k)) (h2 : G.Adj a (p.getVert (k + 1))) :
    ∃ a' b' : α, ∃ q : G.Walk a' b', q.IsPath ∧ q.length = p.length + 1 := by
  classical
  let y := p.getVert k
  let z := p.getVert (k + 1)
  obtain ⟨p₁, _, p₂', hp₁_len, hp₂'_len, hsupp_p⟩ := walk_split_at p k hk
  have h1' : G.Adj b y := h1
  have h2' : G.Adj a z := h2
  have hx_cases : x ∈ p₁.support ∨ x ∈ p₂'.support := by
    have hx' := hx_mem
    rw [hsupp_p, List.mem_append] at hx'
    exact hx'
  rcases hx_cases with hx₁ | hx₂
  · let r₁ := p₁.takeUntil x hx₁
    let r₂ := p₁.dropUntil x hx₁
    have hp₁_split : r₁.append r₂ = p₁ := Walk.take_spec p₁ hx₁
    rcases walk_cases_end r₂ with ⟨hxy, _⟩ | ⟨w, hxw, r₂', hr₂_len, hr₂_supp⟩
    · have huxy : G.Adj y u := by dsimp only [y]; rw [← hxy]; exact hux.symm
      let q : G.Walk b u := (p₂'.reverse.append (Walk.cons h2'.symm p₁)).concat huxy
      have hq_len : q.length = p.length + 1 := by
        simp only [q, Walk.length_concat, Walk.length_append, Walk.length_cons,
          Walk.length_reverse]
        omega
      have hq_supp : q.support = p₂'.support.reverse ++ p₁.support ++ [u] := by
        simp only [q, Walk.support_concat, Walk.support_append, Walk.support_cons,
          List.tail_cons, Walk.support_reverse, List.append_assoc]
      have hperm : q.support.Perm (u :: p.support) := by
        rw [hq_supp, hsupp_p]
        have ha := List.perm_append_singleton u (p₂'.support.reverse ++ p₁.support)
        refine ha.trans (List.Perm.cons u ?_)
        exact (List.Perm.append_right p₁.support p₂'.support.reverse_perm).trans
          List.perm_append_comm
      have hq_path : q.IsPath := Walk.IsPath.mk'
        (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nmem, hp_path.support_nodup⟩))
      exact ⟨b, u, q, hq_path, hq_len⟩
    · have hr_len : r₁.length + r₂.length = p₁.length := by
        have := congr_arg Walk.length hp₁_split
        rwa [Walk.length_append] at this
      have hsupp_p₁ : p₁.support = r₁.support ++ r₂'.support := by
        conv_lhs => rw [← hp₁_split]
        rw [Walk.support_append, hr₂_supp, List.tail_cons]
      let q : G.Walk w u :=
        (r₂'.append (Walk.cons h1'.symm (p₂'.reverse.append (Walk.cons h2'.symm r₁)))).concat hux.symm
      have hq_len : q.length = p.length + 1 := by
        simp only [q, Walk.length_concat, Walk.length_append, Walk.length_cons,
          Walk.length_reverse]
        omega
      have hq_supp : q.support =
          r₂'.support ++ p₂'.support.reverse ++ r₁.support ++ [u] := by
        simp only [q, Walk.support_concat, Walk.support_append, Walk.support_cons,
          List.tail_cons, Walk.support_reverse, List.append_assoc]
      have hperm : q.support.Perm (u :: p.support) := by
        rw [hq_supp, hsupp_p, hsupp_p₁]
        exact walk_perm_append_three r₁.support p₂'.support r₂'.support u
      have hq_path : q.IsPath := Walk.IsPath.mk'
        (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nmem, hp_path.support_nodup⟩))
      exact ⟨w, u, q, hq_path, hq_len⟩
  · let s₁ := p₂'.takeUntil x hx₂
    let s₂ := p₂'.dropUntil x hx₂
    have hp₂'_split : s₁.append s₂ = p₂' := Walk.take_spec p₂' hx₂
    rcases walk_cases_end s₂ with ⟨hxb, _⟩ | ⟨w, hxw, s₂', hs₂_len, hs₂_supp⟩
    · have hub : G.Adj b u := hxb ▸ hux.symm
      let q := p.concat hub
      exact ⟨a, u, q, hp_path.concat hu_nmem hub, by simp [q]⟩
    · have hs_len : s₁.length + s₂.length = p₂'.length := by
        have := congr_arg Walk.length hp₂'_split
        rwa [Walk.length_append] at this
      have hsupp_p₂' : p₂'.support = s₁.support ++ s₂'.support := by
        conv_lhs => rw [← hp₂'_split]
        rw [Walk.support_append, hs₂_supp, List.tail_cons]
      let q : G.Walk w u :=
        (s₂'.append (Walk.cons h1' (p₁.reverse.append (Walk.cons h2' s₁)))).concat hux.symm
      have hq_len : q.length = p.length + 1 := by
        simp only [q, Walk.length_concat, Walk.length_append, Walk.length_cons,
          Walk.length_reverse]
        omega
      have hq_supp : q.support =
          s₂'.support ++ p₁.support.reverse ++ s₁.support ++ [u] := by
        simp only [q, Walk.support_concat, Walk.support_append, Walk.support_cons,
          List.tail_cons, Walk.support_reverse, List.append_assoc]
      have hperm : q.support.Perm (u :: p.support) := by
        rw [hq_supp, hsupp_p, hsupp_p₂']
        exact walk_perm_append_three_alt p₁.support s₁.support s₂'.support u
      have hq_path : q.IsPath := Walk.IsPath.mk'
        (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nmem, hp_path.support_nodup⟩))
      exact ⟨w, u, q, hq_path, hq_len⟩

theorem traceable_of_connected_of_deg_sum_ge [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hore : ∀ x y : α, x ≠ y → Fintype.card α - 1 ≤ G.degree x + G.degree y) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let Good : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
  let L := Nat.findGreatest Good (Fintype.card α)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
  obtain ⟨v₁, hv₀₁⟩ := h.preconnected.exists_adj_of_nontrivial v₀
  have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  have hgood1 : Good 1 :=
    ⟨v₀, v₁, Walk.cons hv₀₁ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hv₀₁]), rfl⟩
  have h1le_card : 1 ≤ Fintype.card α := Fintype.card_pos
  have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
  have hLgood : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
  obtain ⟨a, b, p, hp_path, hp_len⟩ := hLgood
  have hmax_L : ∀ {a' b' : α} (q : G.Walk a' b'), q.IsPath → q.length ≤ L := by
    intro a' b' q hq_path
    have hq_le : q.length + 1 ≤ Fintype.card α := by
      simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
    exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
  by_cases hall : ∀ w : α, w ∈ p.support
  · exact ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hall⟩
  · exfalso
    push Not at hall
    obtain ⟨w₀, hw₀_nmem⟩ := hall
    have hab : a ≠ b := by
      rintro rfl
      have h0 : p.getVert 0 = p.getVert p.length := by simp
      have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) le_rfl h0
      have hp0 : p.length = 0 := heq.symm
      rw [hp_len] at hp0
      rw [hp0] at h1leL
      simp at h1leL
    have hp_card : p.support.toFinset.card = L + 1 := by
      rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
    have hL_le : L + 1 ≤ Fintype.card α - 1 := by
      have hw₀_diff : p.support.toFinset ⊆ Finset.univ.erase w₀ := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun hzw => hw₀_nmem (hzw ▸ List.mem_toFinset.mp hz),
          Finset.mem_univ _⟩
      have hc := Finset.card_le_card hw₀_diff
      rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hp_card] at hc
      exact hc
    have ha_nbr_supp : ∀ z ∈ G.neighborFinset a, z ∈ p.support := by
      intro z hz
      by_contra hzn
      have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      have hq_path : (Walk.cons hadj.symm p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hzn, hp_path.support_nodup])
      have hle := hmax_L (Walk.cons hadj.symm p) hq_path
      simp [hp_len] at hle
    have hb_nbr_supp : ∀ z ∈ G.neighborFinset b, z ∈ p.support := by
      intro z hz
      by_contra hzn
      have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
      have hle := hmax_L (p.concat hadj) (hp_path.concat hzn hadj)
      simp [hp_len] at hle
    let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
    let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
    have hb_sub : G.neighborFinset b ⊆ A.image fun k : Fin L => p.getVert k.1 := by
      intro z hz
      have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hb_nbr_supp z hz)
      have hm_le : m ≤ L := by have := p.length_support; omega
      have hm_ne : m ≠ L := by
        rintro rfl
        have hzb : z = b := by
          rw [← hget, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
        exact (G.ne_of_adj hadj).symm hzb
      refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
      · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
    have ha_sub : G.neighborFinset a ⊆ B.image fun k : Fin L => p.getVert (k.1 + 1) := by
      intro z hz
      have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ha_nbr_supp z hz)
      have hm_le : m ≤ L := by have := p.length_support; omega
      have hm_ne0 : m ≠ 0 := by
        rintro rfl
        have hza : z = a := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
        exact (G.ne_of_adj hadj).symm hza
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
      · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
    have hdeg_A : G.degree b ≤ A.card := by
      calc
        G.degree b = (G.neighborFinset b).card := (G.card_neighborFinset_eq_degree b).symm
        _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
        _ ≤ A.card := Finset.card_image_le
    have hdeg_B : G.degree a ≤ B.card := by
      calc
        G.degree a = (G.neighborFinset a).card := (G.card_neighborFinset_eq_degree a).symm
        _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
        _ ≤ B.card := Finset.card_image_le
    have hAB_n_disj : ¬ Disjoint A B := by
      intro hdisj
      have hsum : A.card + B.card ≤ L := by
        calc
          A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
          _ = L := by simp
      have hore_ab := hore a b hab
      omega
    obtain ⟨k, hkA, hkB⟩ := Finset.not_disjoint_iff.mp hAB_n_disj
    have h1 : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
    have h2 : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
    -- Find u ∉ p.support and x ∈ p.support with G.Adj u x along a walk from w₀ to a
    obtain ⟨q_wa⟩ := h.preconnected w₀ a
    have hex_edge : ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
      have hwalk : ∀ {s t : α} (q : G.Walk s t),
          s ∉ p.support → t ∈ p.support → ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
        intro s t q hs ht
        induction q with
        | nil => exact (hs ht).elim
        | @cons s y t hsy q' ih =>
            by_cases hy : y ∈ p.support
            · exact ⟨s, y, hs, hy, hsy⟩
            · exact ih hy ht
      exact hwalk q_wa hw₀_nmem p.start_mem_support
    obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
    obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
      exists_longer_path_of_cycle_cross p hp_path hu_nmem hx_mem hux (by omega) h1 h2
    have hle := hmax_L q' hq'_path
    omega

theorem conjecture189_of_diam_le_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hdiam : ∀ x y : α, G.dist x y ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let σ := secondSmallestDegree G
  have hdeg_add_sigma : ∀ v : α, Fintype.card α - 1 ≤ G.degree v + σ := by
    intro v
    let E_v := Finset.univ.filter fun w : α => w ≠ v ∧ Even (G.dist v w)
    have hsub : Finset.univ.erase v ⊆ G.neighborFinset v ∪ E_v := by
      intro w hw
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hpos : 0 < G.dist v w := h.pos_dist_of_ne hwv.symm
      have hle2 : G.dist v w ≤ 2 := hdiam v w
      rcases (by omega : G.dist v w = 1 ∨ G.dist v w = 2) with h1 | h2
      · exact Finset.mem_union_left _
          ((G.mem_neighborFinset v w).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, h2 ▸ ⟨1, rfl⟩⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
    have hu := Finset.card_union_le (G.neighborFinset v) E_v
    rw [G.card_neighborFinset_eq_degree] at hu
    have hE := card_pos_even_dist_le_sigma G hσ v
    change E_v.card ≤ σ at hE
    omega
  have hore : ∀ x y : α, x ≠ y → Fintype.card α - 1 ≤ G.degree x + G.degree y := by
    intro x y hxy
    have hlt1 := card_degree_lt_sigma_le_one G
    have hge_or : σ ≤ G.degree x ∨ σ ≤ G.degree y := by
      by_contra hboth
      push Not at hboth
      have hsub : ({x, y} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at hc
      omega
    rcases hge_or with hx | hy
    · have := hdeg_add_sigma y; omega
    · have := hdeg_add_sigma x; omega
  exact traceable_of_connected_of_deg_sum_ge G h hore

end DiamTwo

end Wowii189
