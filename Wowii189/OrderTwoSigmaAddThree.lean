module

public import Wowii189.CutVertexFull
public import Wowii189.DiamTwo
public import Wowii189.LongestPath
public import Wowii189.OrderTwoSigmaAddTwo

/-!
# Order $2\sigma(G) + 3$ Resolution for WOWII Conjecture 189

Proves `conjecture189_of_card_le_two_sigma_add_three` unconditionally on branch
`feat/full-resolution`: every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and
$|V(G)| \le 2\sigma(G) + 3$ admits a Hamiltonian path.

## Proof
1. Reduce to $|V(G)| = 2\sigma(G) + 3$ and $2$-connected $G$ ($\sigma(G) \ge 2$).
2. Assuming $G$ is non-traceable, `longestPath_length_ge_two_sigma` bounds the maximum
   path length $L \in \{2\sigma(G), 2\sigma(G) + 1\}$.
3. If $L = 2\sigma(G)$: either some length-$L$ path has both endpoints of degree $\ge \sigma(G)$
   (forcing $N(w_1), N(w_2) \subseteq N(a)$ and $z \in R \setminus E_a$ adjacent to $w_1$ or $w_2$)
   or every length-$L$ path has an endpoint $b$ of degree $< \sigma(G)$ (truncating $b$ and
   comparing $P_{\mathrm{pre}}$ against $w_1, w_2$ yields the same contradiction).
4. If $L = 2\sigma(G) + 1$: the missing vertex $w$ has $\deg(w) < \sigma(G)$, and the disjoint
   cycle-cross sets $A, B \subseteq \operatorname{Fin} L$ leave at most one gap $s \notin A \cup B$.
   If $A \cup B = \operatorname{Fin} L$, $N(w) \subseteq N(a)$ (after reversing if needed) yields a
   contradiction as at order $2\sigma(G) + 2$. If $\operatorname{Fin} L \setminus (A \cup B) = \{s\}$,
   one-step Pósa rotation onto $z \in R \setminus E_a$ forces $B = \{0, \dots, \sigma(G) - 1\}$,
   pinning $N(w) = \{P(\sigma(G)), P(s + 1)\}$ with $s \ge \sigma(G) + 1$; then
   $P(s) \in E_b$, and a symmetric vertex $y \in R_b \setminus E_b$ satisfies $y = P(j)$ with
   $1 \le j < \sigma(G)$ and $y \sim P(s)$, contradicting longest-path maximality under Pósa
   rotation at $s - 1$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section OrderTwoSigmaAddThree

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

omit [Fintype α] [DecidableEq α] in
private lemma walk_cases_cons {G : SimpleGraph α} :
    ∀ {s t : α} (q : G.Walk s t),
      (s = t ∧ q.length = 0) ∨
      (∃ w : α, ∃ _ : G.Adj s w, ∃ q' : G.Walk w t, q.length = q'.length + 1)
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h q' => Or.inr ⟨_, h, q', by simp⟩

omit [Fintype α] in
private lemma exists_longer_path_of_cycle_cross_perm {G : SimpleGraph α} {a b u x : α}
    (p : G.Walk a b) (hp_path : p.IsPath) (hu_nmem : u ∉ p.support)
    (hx_mem : x ∈ p.support) (hux : G.Adj u x)
    {k : ℕ} (hk : k < p.length)
    (h1 : G.Adj b (p.getVert k)) (h2 : G.Adj a (p.getVert (k + 1))) :
    ∃ a' b' : α, ∃ q : G.Walk a' b',
      q.IsPath ∧ q.length = p.length + 1 ∧ q.support.Perm (u :: p.support) := by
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
      exact ⟨b, u, q, hq_path, hq_len, hperm⟩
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
      exact ⟨w, u, q, hq_path, hq_len, hperm⟩
  · let s₁ := p₂'.takeUntil x hx₂
    let s₂ := p₂'.dropUntil x hx₂
    have hp₂'_split : s₁.append s₂ = p₂' := Walk.take_spec p₂' hx₂
    rcases walk_cases_end s₂ with ⟨hxb, _⟩ | ⟨w, hxw, s₂', hs₂_len, hs₂_supp⟩
    · have hub : G.Adj b u := hxb ▸ hux.symm
      let q := p.concat hub
      have hperm : q.support.Perm (u :: p.support) := by
        simp [q, Walk.support_concat]
      exact ⟨a, u, q, hp_path.concat hu_nmem hub, by simp [q], hperm⟩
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
      exact ⟨w, u, q, hq_path, hq_len, hperm⟩

omit [Fintype α] [DecidableEq α] in
private lemma posa_rot_end {G : SimpleGraph α} {a b : α}
    (p : G.Walk a b) (hp_path : p.IsPath)
    {k : ℕ} (hk : k < p.length) (hbk : G.Adj b (p.getVert k)) :
    ∃ q : G.Walk a (p.getVert (k + 1)),
      q.IsPath ∧ q.length = p.length ∧ q.support.Perm p.support ∧
      (∀ i ≤ k, q.getVert i = p.getVert i) ∧
      (∀ t, k + 1 ≤ t → t ≤ p.length → q.getVert (k + 1 + (p.length - t)) = p.getVert t) := by
  obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ := walk_split_at p k hk
  let q : G.Walk a (p.getVert (k + 1)) := p₁.append (Walk.cons hbk.symm p₂.reverse)
  have hq_supp : q.support = p₁.support ++ p₂.support.reverse := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  have hperm : q.support.Perm p.support := by
    rw [hq_supp, hsupp_split]
    exact List.Perm.append_left p₁.support p₂.support.reverse_perm
  have hq_path : q.IsPath := Walk.IsPath.mk' (hperm.nodup_iff.mpr hp_path.support_nodup)
  have hq_len : q.length = p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁_len, hp₂_len]
    omega
  refine ⟨q, hq_path, hq_len, hperm, ?_, ?_⟩
  · intro i hik
    have hiq : i < q.support.length := by rw [Walk.length_support, hq_len]; omega
    have hip : i < p.support.length := by rw [Walk.length_support]; omega
    have hip1 : i < p₁.support.length := by rw [Walk.length_support, hp₁_len]; omega
    have h1 : q.support[i] = p₁.support[i] := by simp only [hq_supp, List.getElem_append_left hip1]
    have h2 : p.support[i] = p₁.support[i] := by
      simp only [hsupp_split, List.getElem_append_left hip1]
    rw [← Walk.support_getElem_eq_getVert q hiq, h1, ← h2, Walk.support_getElem_eq_getVert p hip]
  · intro t ht1 ht2
    let idx := k + 1 + (p.length - t)
    have hidx_q : idx < q.support.length := by rw [Walk.length_support, hq_len]; omega
    have ht_p : t < p.support.length := by rw [Walk.length_support]; omega
    have hp1_slen : p₁.support.length = k + 1 := by rw [Walk.length_support, hp₁_len]
    have hp2_slen : p₂.support.length = p.length - k := by rw [Walk.length_support, hp₂_len]; omega
    have hp1_le_idx : p₁.support.length ≤ idx := by omega
    have hp1_le_t : p₁.support.length ≤ t := by omega
    have hq_elem : q.support[idx] = p₂.support.reverse[idx - p₁.support.length]'(by
        rw [List.length_reverse]; omega) := by
      simp only [hq_supp, List.getElem_append_right hp1_le_idx]
    have hrev_elem : (p₂.support.reverse[idx - p₁.support.length]'(by
        rw [List.length_reverse]; omega)) =
        p₂.support[p₂.support.length - 1 - (idx - p₁.support.length)]'(by omega) :=
      List.getElem_reverse (by rw [List.length_reverse]; omega)
    have hp_elem : p.support[t] = p₂.support[t - p₁.support.length]'(by omega) := by
      simp only [hsupp_split, List.getElem_append_right hp1_le_t]
    have heq_idx : p₂.support.length - 1 - (idx - p₁.support.length) = t - p₁.support.length := by
      omega
    have h12 : q.support[idx] = p.support[t] := by
      rw [hq_elem, hrev_elem, hp_elem]
      have hge_eq : ∀ (x y : ℕ) (hx : x < p₂.support.length) (hy : y < p₂.support.length),
          x = y → p₂.support[x]'hx = p₂.support[y]'hy := fun _ _ _ _ h => by subst h; rfl
      exact hge_eq _ _ _ _ heq_idx
    rw [← Walk.support_getElem_eq_getVert q hidx_q, h12, Walk.support_getElem_eq_getVert p ht_p]

private lemma two_le_degree_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hcard3 : 3 ≤ Fintype.card α)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (v : α) : 2 ≤ G.degree v := by
  have hpos : 0 < G.degree v := h.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hcard1 : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree]; exact hdeg1
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
  have hvc : v ≠ c := by
    have hcmem : c ∈ G.neighborFinset v := by rw [hc_eq]; exact Finset.mem_singleton_self c
    exact G.ne_of_adj ((G.mem_neighborFinset v c).mp hcmem)
  have hex_w : ∃ w : α, w ≠ v ∧ w ≠ c := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset α) ⊆ {v, c} := fun x _ => by
      by_cases hxv : x = v
      · simp [hxv]
      · simp [hnone x hxv]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_pair hvc] at hcard_le
    omega
  obtain ⟨w, hwv, hwc⟩ := hex_w
  obtain ⟨q⟩ := (h2conn c).preconnected ⟨v, hvc⟩ ⟨w, hwc⟩
  rcases walk_cases_cons q with ⟨hvw_eq, _⟩ | ⟨x, hvx, _, _⟩
  · exact hwv (congrArg Subtype.val hvw_eq).symm
  · have hadj : G.Adj v x.1 := hvx
    have hx_mem : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hadj
    rw [hc_eq, Finset.mem_singleton] at hx_mem
    exact x.2 hx_mem

omit [DecidableEq α] in
private lemma two_le_sigma_of_min_degree_ge_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hmin2 : ∀ v : α, 2 ≤ G.degree v) :
    2 ≤ secondSmallestDegree G := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨d₀, d₁, tail, hds⟩ : ∃ d₀ d₁ tail, ds = d₀ :: d₁ :: tail := by
    cases h_ds : ds with
    | nil => simp [h_ds] at hlen
    | cons d₀ rest =>
        cases h_rest : rest with
        | nil => simp [h_ds, h_rest] at hlen
        | cons d₁ tail => exact ⟨d₀, d₁, tail, rfl⟩
  have hmem : d₁ ∈ ds := by simp [hds]
  have hmem' : d₁ ∈ Finset.univ.val.map fun v : α => G.degree v := by
    simpa [ds, degreeSequence] using hmem
  obtain ⟨v, -, hv⟩ := Multiset.mem_map.mp hmem'
  have hsig : secondSmallestDegree G = d₁ := by simp [secondSmallestDegree, ds, hds]
  rw [hsig, ← hv]
  exact hmin2 v

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_common_nbr_not_adj {G : SimpleGraph α} (h : G.Connected)
    {u v x : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v) :
    G.dist u v = 2 := by
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hxu.symm (Walk.cons hxv .nil))
  have hpos : 0 < G.dist u v := h.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := by
    simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    exact hnadj
  omega

private lemma cycle_cross_partition [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    {w : α} (hw_nmem : w ∉ p.support) :
    let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
    let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
    A.card = G.degree b ∧ B.card = G.degree a ∧ Disjoint A B := by
  classical
  intro A B
  have ha_nbr_supp : ∀ z ∈ G.neighborFinset a, z ∈ p.support := by
    intro z hz
    by_contra hzn
    have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
    have hq_path : (Walk.cons hadj.symm p).IsPath :=
      Walk.IsPath.mk' (by simp [Walk.support_cons, hzn, hp_path.support_nodup])
    have hle := hmax_L z b (Walk.cons hadj.symm p) hq_path
    simp [hp_len] at hle
  have hb_nbr_supp : ∀ z ∈ G.neighborFinset b, z ∈ p.support := by
    intro z hz
    by_contra hzn
    have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
    have hle := hmax_L a z (p.concat hadj) (hp_path.concat hzn hadj)
    simp [hp_len] at hle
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
  have hdeg_le_A : G.degree b ≤ A.card := by
    calc
      G.degree b = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
      _ ≤ A.card := Finset.card_image_le
  have hdeg_le_B : G.degree a ≤ B.card := by
    calc
      G.degree a = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
      _ ≤ B.card := Finset.card_image_le
  have hA_le_deg : A.card ≤ G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun k : Fin L => p.getVert k.1) ?_ ?_
    · intro k hk
      exact (G.mem_neighborFinset b _).mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq
      have h12 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; exact Nat.le_of_lt k₁.2)
        (by rw [hp_len]; exact Nat.le_of_lt k₂.2) heq
      exact Fin.ext h12
  have hB_le_deg : B.card ≤ G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun k : Fin L => p.getVert (k.1 + 1)) ?_ ?_
    · intro k hk
      exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq
      have h12 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; exact k₁.2)
        (by rw [hp_len]; exact k₂.2) heq
      exact Fin.ext (by omega)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
    have h2 : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
    obtain ⟨q_wa⟩ := h.preconnected w a
    have hex_edge : ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
      have hwalk : ∀ {s t : α} (q : G.Walk s t),
          s ∉ p.support → t ∈ p.support →
          ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
        intro s t q hs ht
        induction q with
        | nil => exact (hs ht).elim
        | @cons s y t hsy q' ih =>
            by_cases hy : y ∈ p.support
            · exact ⟨s, y, hs, hy, hsy⟩
            · exact ih hy ht
      exact hwalk q_wa hw_nmem p.start_mem_support
    obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
    obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
      exists_longer_path_of_cycle_cross p hp_path hu_nmem hx_mem hux (by omega) h1 h2
    have hle := hmax_L a' b' q' hq'_path
    omega
  exact ⟨by omega, by omega, hAB_disj⟩

omit [Fintype α] in
private lemma no_adj_endpoints_of_longestPath [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {L : ℕ} (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    {w : α} (hw_nmem : w ∉ p.support) :
    ¬ G.Adj a b := by
  intro hab
  obtain ⟨q_wa⟩ := h.preconnected w a
  have hex_edge : ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
    have hwalk : ∀ {s t : α} (q : G.Walk s t),
        s ∉ p.support → t ∈ p.support →
        ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
      intro s t q hs ht
      induction q with
      | nil => exact (hs ht).elim
      | @cons s y t hsy q' ih =>
          by_cases hy : y ∈ p.support
          · exact ⟨s, y, hs, hy, hsy⟩
          · exact ih hy ht
    exact hwalk q_wa hw_nmem p.start_mem_support
  obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
  obtain ⟨j, hj_len, hj_get⟩ := List.mem_iff_getElem.mp hx_mem
  have hj_le : j ≤ L := by have := p.length_support; omega
  have hux' : G.Adj u (p.getVert j) := by
    rwa [← hj_get, Walk.support_getElem_eq_getVert p hj_len] at hux
  by_cases hj0 : j = 0
  · subst hj0
    have hua : G.Adj u a := by simpa using hux'
    have hq_path : (Walk.cons hua p).IsPath :=
      Walk.IsPath.mk' (by simp [Walk.support_cons, hu_nmem, hp_path.support_nodup])
    have hle := hmax_L u b (Walk.cons hua p) hq_path
    simp [hp_len] at hle
  · obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
      walk_split_at p (j - 1) (by rw [hp_len]; omega)
    have hjm1 : (j - 1) + 1 = j := by omega
    have hux'' : G.Adj u (p.getVert ((j - 1) + 1)) := by rwa [hjm1]
    let r₁ : G.Walk u b := Walk.cons hux'' p₂
    let r₂ : G.Walk b (p.getVert (j - 1)) := Walk.cons hab.symm p₁
    let q : G.Walk u (p.getVert (j - 1)) := r₁.append r₂
    have hq_supp : q.support = u :: (p₂.support ++ p₁.support) := by
      simp only [q, r₁, r₂, Walk.support_append, Walk.support_cons, List.tail_cons,
        List.cons_append]
    have hperm : (u :: (p₂.support ++ p₁.support)).Perm (u :: p.support) := by
      rw [hsupp_split]
      exact List.Perm.cons u List.perm_append_comm
    have hq_nodup : q.support.Nodup := by
      rw [hq_supp]
      exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nmem, hp_path.support_nodup⟩)
    have hq_len : q.length = L + 1 := by
      simp only [q, r₁, r₂, Walk.length_append, Walk.length_cons, hp₁_len, hp₂_len, hp_len]
      omega
    have hle := hmax_L u (p.getVert (j - 1)) q (Walk.IsPath.mk' hq_nodup)
    omega

private lemma case_L_two_sigma_good [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 3)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    (h2_le_σ : 2 ≤ secondSmallestDegree G)
    {L : ℕ} (hL_eq : L = 2 * secondSmallestDegree G)
    (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    (ha_sig : secondSmallestDegree G ≤ G.degree a)
    (hb_sig : secondSmallestDegree G ≤ G.degree b) : False := by
  classical
  let W : Finset α := Finset.univ \ p.support.toFinset
  have hp_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
  have hW_card : W.card = 2 := by
    have hdisj : Disjoint p.support.toFinset W := disjoint_sdiff_self_right
    have hun : p.support.toFinset ∪ W = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hp_card, hL_eq] at hc
    omega
  obtain ⟨w₁, w₂, hw₁₂, hW_eq⟩ := Finset.card_eq_two.mp hW_card
  have hw₁_nmem : w₁ ∉ p.support := by
    have hm : w₁ ∈ W := by rw [hW_eq]; simp
    exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
  have hw₂_nmem : w₂ ∉ p.support := by
    have hm : w₂ ∈ W := by rw [hW_eq]; simp
    exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
  obtain ⟨hA_eq_deg, hB_eq_deg, hAB_disj⟩ :=
    cycle_cross_partition G h hmax_L p hp_path hp_len hw₁_nmem
  let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
  let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
  change A.card = G.degree b at hA_eq_deg
  change B.card = G.degree a at hB_eq_deg
  change Disjoint A B at hAB_disj
  have hAB_le : A.card + B.card ≤ L := by
    calc
      A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  have hdeg_a_eq : G.degree a = secondSmallestDegree G := by omega
  have hAB_univ : A ∪ B = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin]
      omega)
  have hw_nbr_adj_a : ∀ w : α, w ∉ p.support → ∀ x ∈ p.support, G.Adj w x → G.Adj a x := by
    intro w hw_nmem x hx_supp hwx
    obtain ⟨m, hm_len, hm_get⟩ := List.mem_iff_getElem.mp hx_supp
    have hm_le : m ≤ L := by have := p.length_support; omega
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have hxa : x = a := by rw [← hm_get, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
      have hwa : G.Adj w a := hxa ▸ hwx
      have hq_path : (Walk.cons hwa p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hwa p) hq_path
      simp [hp_len] at hle
    have hm_neL : m ≠ L := by
      rintro rfl
      have hxb : x = b := by
        rw [← hm_get, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
      have hwb : G.Adj w b := hxb ▸ hwx
      have hle := hmax_L a w (p.concat hwb.symm) (hp_path.concat hw_nmem hwb.symm)
      simp [hp_len] at hle
    let k : Fin L := ⟨m - 1, by omega⟩
    have hk_mem : k ∈ A ∪ B := by rw [hAB_univ]; exact Finset.mem_univ k
    rcases Finset.mem_union.mp hk_mem with hkA | hkB
    · exfalso
      have h1 : G.Adj b (p.getVert (m - 1)) := (Finset.mem_filter.mp hkA).2
      obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
        walk_split_at p (m - 1) (by rw [hp_len]; omega)
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : p.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert p hm_len, hm_get]
      have h2 : G.Adj (p.getVert ((m - 1) + 1)) w := by
        rw [hget_x]; exact hwx.symm
      let r : G.Walk a (p.getVert ((m - 1) + 1)) :=
        p₁.append (Walk.cons h1.symm p₂.reverse)
      let q : G.Walk a w := r.concat h2
      have hq_supp : q.support = p₁.support ++ p₂.support.reverse ++ [w] := by
        simp only [q, r, Walk.support_concat, Walk.support_append, Walk.support_cons,
          List.tail_cons, Walk.support_reverse, List.append_assoc]
      have hperm : q.support.Perm (w :: p.support) := by
        rw [hq_supp, hsupp_split]
        refine (List.perm_append_singleton w _).trans (List.Perm.cons w ?_)
        exact List.Perm.append_left p₁.support p₂.support.reverse_perm
      have hq_path : q.IsPath := Walk.IsPath.mk'
        (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_nmem, hp_path.support_nodup⟩))
      have hq_len : q.length = L + 1 := by
        simp only [q, r, Walk.length_concat, Walk.length_append, Walk.length_cons,
          Walk.length_reverse, hp₁_len, hp₂_len, hp_len]
        omega
      have hle := hmax_L a w q hq_path
      omega
    · have h2 : G.Adj a (p.getVert ((m - 1) + 1)) := (Finset.mem_filter.mp hkB).2
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : p.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert p hm_len, hm_get]
      rwa [hget_x] at h2
  let E_a : Finset α := Finset.univ.filter fun v : α => v ≠ a ∧ Even (G.dist a v)
  have hEa_le : E_a.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ a
  have hw_in_Ea : ∀ w : α, w ∉ p.support → w ∈ E_a := by
    intro w hw_nmem
    have hwa : w ≠ a := fun heq => hw_nmem (heq ▸ p.start_mem_support)
    have hnaw : ¬ G.Adj a w := by
      intro hadj
      have hq_path : (Walk.cons hadj.symm p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hadj.symm p) hq_path
      simp [hp_len] at hle
    have hne_pair : ∃ x ∈ G.neighborFinset w, x ∈ p.support := by
      by_contra hnone
      push Not at hnone
      have hsub_W : G.neighborFinset w ⊆ W.erase w := by
        intro x hx
        have hxw : x ≠ w := (G.ne_of_adj ((G.mem_neighborFinset w x).mp hx)).symm
        have hx_np : x ∉ p.support := hnone x hx
        exact Finset.mem_erase.mpr ⟨hxw,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hx_np⟩⟩
      have hc := Finset.card_le_card hsub_W
      have hw_memW : w ∈ W := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hw_nmem⟩
      have he : (W.erase w).card + 1 = W.card := Finset.card_erase_add_one hw_memW
      rw [G.card_neighborFinset_eq_degree] at hc
      have := hmin2 w
      omega
    obtain ⟨x₀, hx₀_nbr, hx₀_p⟩ := hne_pair
    have hwx₀ : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp hx₀_nbr
    have hax₀ : G.Adj a x₀ := hw_nbr_adj_a w hw_nmem x₀ hx₀_p hwx₀
    have hd2 := dist_eq_two_of_common_nbr_not_adj h hwa.symm hnaw hax₀.symm hwx₀.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hd2 ▸ ⟨1, rfl⟩⟩
  have hw₁_Ea : w₁ ∈ E_a := hw_in_Ea w₁ hw₁_nmem
  have hw₂_Ea : w₂ ∈ E_a := hw_in_Ea w₂ hw₂_nmem
  let N_cl_a : Finset α := insert a (G.neighborFinset a)
  let R : Finset α := Finset.univ \ N_cl_a
  have ha_nmem : a ∉ G.neighborFinset a := by simp [G.mem_neighborFinset]
  have hNcl_card : N_cl_a.card = secondSmallestDegree G + 1 := by
    dsimp only [N_cl_a]
    rw [Finset.card_insert_of_notMem ha_nmem, G.card_neighborFinset_eq_degree, hdeg_a_eq]
  have hR_card : R.card = secondSmallestDegree G + 2 := by
    have hdisj : Disjoint N_cl_a R := disjoint_sdiff_self_right
    have hun : N_cl_a ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hNcl_card] at hc
    omega
  have hR_diff_ge2 : 2 ≤ (R \ E_a).card := by
    have hsub : R ⊆ (R \ E_a) ∪ E_a := fun x hx => by
      by_cases hxe : x ∈ E_a
      · exact Finset.mem_union_right _ hxe
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxe⟩)
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le (R \ E_a) E_a
    omega
  obtain ⟨z₁, hz₁_m, z₂, hz₂_m, hz₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (R \ E_a).card)
  have hsig_pick : ∃ z ∈ R \ E_a, secondSmallestDegree G ≤ G.degree z := by
    by_cases h1 : secondSmallestDegree G ≤ G.degree z₁
    · exact ⟨z₁, hz₁_m, h1⟩
    · have h2 : secondSmallestDegree G ≤ G.degree z₂ := by
        by_contra h2_lt
        have hlt1 : (Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G).card ≤ 1 :=
          card_degree_lt_sigma_le_one G
        have hm1 : z₁ ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hm2 : z₂ ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hsub2 : ({z₁, z₂} : Finset α) ⊆
            Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hz₁₂] at hc
        omega
      exact ⟨z₂, hz₂_m, h2⟩
  obtain ⟨z, hz_diff, hz_sig⟩ := hsig_pick
  have hz_R : z ∈ R := (Finset.mem_sdiff.mp hz_diff).1
  have hz_nEa : z ∉ E_a := (Finset.mem_sdiff.mp hz_diff).2
  have hz_nNcl : z ∉ N_cl_a := (Finset.mem_sdiff.mp hz_R).2
  have hza : z ≠ a := fun heq => hz_nNcl (by simp [N_cl_a, heq])
  have hnaz : ¬ G.Adj a z := fun hadj => hz_nNcl (by
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    exact Or.inr hadj)
  have hz_odd : ¬ Even (G.dist a z) := fun hev => hz_nEa
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hev⟩)
  have hz_d3 : 3 ≤ G.dist a z := by
    have hpos : 0 < G.dist a z := h.pos_dist_of_ne hza.symm
    have hne1 : G.dist a z ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnaz
    have hne2 : G.dist a z ≠ 2 := fun h2 => hz_odd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hz_p : z ∈ p.support := by
    by_contra hzn
    exact hz_nEa (hw_in_Ea z hzn)
  have hz_nbr_sub : G.neighborFinset z ⊆ R.erase z := by
    intro y hy
    have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
    have hyz_ne : y ≠ z := (G.ne_of_adj hzy).symm
    have htri : G.dist a z ≤ G.dist a y + G.dist y z := h.dist_triangle
    have hyz_le1 : G.dist y z ≤ 1 := SimpleGraph.dist_le (Walk.cons hzy.symm .nil)
    have hay_ge2 : 2 ≤ G.dist a y := by omega
    have hya : y ≠ a := fun heq => by rw [heq, SimpleGraph.dist_self] at hay_ge2; omega
    have hnay : ¬ G.Adj a y := fun hadj => by
      have hle1 : G.dist a y ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    refine Finset.mem_erase.mpr ⟨hyz_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hya rfl
    · exact hnay hadj
  have hw_R : ∀ w : α, w ∉ p.support → w ∈ R := by
    intro w hw_nmem
    have hwa : w ≠ a := fun heq => hw_nmem (heq ▸ p.start_mem_support)
    have hnaw : ¬ G.Adj a w := by
      intro hadj
      have hq_path : (Walk.cons hadj.symm p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hadj.symm p) hq_path
      simp [hp_len] at hle
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hwa rfl
    · exact hnaw hadj
  have hw₁_R : w₁ ∈ R := hw_R w₁ hw₁_nmem
  have hw₂_R : w₂ ∈ R := hw_R w₂ hw₂_nmem
  have hw₁z : w₁ ≠ z := fun heq => hw₁_nmem (heq ▸ hz_p)
  have hw₂z : w₂ ≠ z := fun heq => hw₂_nmem (heq ▸ hz_p)
  have hhit_w : w₁ ∈ G.neighborFinset z ∨ w₂ ∈ G.neighborFinset z := by
    by_contra hnone
    rw [not_or] at hnone
    have hsub : G.neighborFinset z ⊆ ((R.erase z).erase w₁).erase w₂ := fun y hy =>
      Finset.mem_erase.mpr ⟨fun heq => hnone.2 (heq ▸ hy),
        Finset.mem_erase.mpr ⟨fun heq => hnone.1 (heq ▸ hy), hz_nbr_sub hy⟩⟩
    have hc := Finset.card_le_card hsub
    have he1 := Finset.card_erase_add_one hz_R
    have he2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw₁z, hw₁_R⟩ : w₁ ∈ R.erase z)
    have he3 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hw₁₂.symm, Finset.mem_erase.mpr ⟨hw₂z, hw₂_R⟩⟩ : w₂ ∈ (R.erase z).erase w₁)
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  rcases hhit_w with hw₁z | hw₂z
  · have hzw₁ : G.Adj w₁ z := ((G.mem_neighborFinset z w₁).mp hw₁z).symm
    exact hnaz (hw_nbr_adj_a w₁ hw₁_nmem z hz_p hzw₁)
  · have hzw₂ : G.Adj w₂ z := ((G.mem_neighborFinset z w₂).mp hw₂z).symm
    exact hnaz (hw_nbr_adj_a w₂ hw₂_nmem z hz_p hzw₂)

private lemma case_L_two_sigma_bad [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 3)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    (h2_le_σ : 2 ≤ secondSmallestDegree G)
    {L : ℕ} (hL_eq : L = 2 * secondSmallestDegree G)
    (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    (hno_good : ¬ ∃ a b : α, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = L ∧
      secondSmallestDegree G ≤ G.degree a ∧ secondSmallestDegree G ≤ G.degree b)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    (hb_lt : G.degree b < secondSmallestDegree G) : False := by
  classical
  let W : Finset α := Finset.univ \ p.support.toFinset
  have hp_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
  have hW_card : W.card = 2 := by
    have hdisj : Disjoint p.support.toFinset W := disjoint_sdiff_self_right
    have hun : p.support.toFinset ∪ W = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hp_card, hL_eq] at hc
    omega
  obtain ⟨w₁, w₂, hw₁₂, hW_eq⟩ := Finset.card_eq_two.mp hW_card
  have hw₁_nmem : w₁ ∉ p.support := by
    have hm : w₁ ∈ W := by rw [hW_eq]; simp
    exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
  have hw₂_nmem : w₂ ∉ p.support := by
    have hm : w₂ ∈ W := by rw [hW_eq]; simp
    exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
  have hlt_le1 : ∀ v : α, v ≠ b → secondSmallestDegree G ≤ G.degree v := by
    intro v hvb
    by_contra hv_lt
    have hlt1 : (Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G).card ≤ 1 :=
      card_degree_lt_sigma_le_one G
    have hv_mem : v ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hb_mem : b ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lt⟩
    have hsub2 : ({v, b} : Finset α) ⊆
        Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hvb] at hc
    omega
  have hab_ne : a ≠ b := by
    intro heq
    have h0 := getVert_injOn_of_isPath hp_path (Nat.zero_le _) (by rw [hp_len]) (by
      rw [Walk.getVert_zero, ← hp_len, Walk.getVert_length, heq])
    omega
  have ha_sig : secondSmallestDegree G ≤ G.degree a := hlt_le1 a hab_ne
  have ha_nbr_supp : ∀ z ∈ G.neighborFinset a, z ∈ p.support := by
    intro z hz
    by_contra hzn
    have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
    have hq_path : (Walk.cons hadj.symm p).IsPath :=
      Walk.IsPath.mk' (by simp [Walk.support_cons, hzn, hp_path.support_nodup])
    have hle := hmax_L z b (Walk.cons hadj.symm p) hq_path
    simp [hp_len] at hle
  have hno_ab : ¬ G.Adj a b :=
    no_adj_endpoints_of_longestPath G h hmax_L p hp_path hp_len hw₁_nmem
  obtain ⟨P_pre, hadj_yb, p₂, hPre_len, hp₂_len, hsupp_split⟩ :=
    walk_split_at p (L - 1) (by rw [hp_len, hL_eq]; omega)
  let y := p.getVert (L - 1)
  have hp₂_len0 : p₂.length = 0 := by omega
  have hp₂_supp : p₂.support = [b] := by
    have hlen1 : p₂.support.length = 1 := by rw [Walk.length_support, hp₂_len0]
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen1
    have hbz : b ∈ [z] := hz ▸ p₂.end_mem_support
    rw [List.mem_singleton] at hbz
    rw [hz, hbz]
  have hPre_nodup : P_pre.support.Nodup := by
    have hnod := hp_path.support_nodup
    rw [hsupp_split, List.nodup_append] at hnod
    exact hnod.1
  have hPre_path : P_pre.IsPath := Walk.IsPath.mk' hPre_nodup
  have hb_nPre : b ∉ P_pre.support := by
    have hnod := hp_path.support_nodup
    rw [hsupp_split, hp₂_supp, List.nodup_append] at hnod
    intro hb_mem
    exact hnod.2.2 b hb_mem b (List.mem_singleton_self b) rfl
  have hy_neb : y ≠ b := by
    intro heq
    have hmem : y ∈ P_pre.support := P_pre.end_mem_support
    rw [heq] at hmem
    exact hb_nPre hmem
  have hy_sig : secondSmallestDegree G ≤ G.degree y := hlt_le1 y hy_neb
  have ha_nbr_Pre : ∀ z ∈ G.neighborFinset a, z ∈ P_pre.support := by
    intro z hz
    have hz_p := ha_nbr_supp z hz
    have hzb : z ≠ b := fun heq => hno_ab (heq ▸ (G.mem_neighborFinset a z).mp hz)
    rw [hsupp_split, hp₂_supp, List.mem_append, List.mem_singleton] at hz_p
    exact hz_p.elim id (fun h => (hzb h).elim)
  have hy_nbr_supp : ∀ z ∈ G.neighborFinset y, z ∈ p.support := by
    intro z hz
    by_contra hzn
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hz_nPre : z ∉ P_pre.support := fun hzm => hzn (by
      rw [hsupp_split]; exact List.mem_append_left _ hzm)
    have hz_neb : z ≠ b := fun heq => hzn (heq ▸ p.end_mem_support)
    have hz_sig : secondSmallestDegree G ≤ G.degree z := hlt_le1 z hz_neb
    let q_az := P_pre.concat hyz
    have hq_az_len : q_az.length = L := by simp [q_az, hPre_len]; omega
    exact hno_good ⟨a, z, q_az, hPre_path.concat hz_nPre hyz, hq_az_len, ha_sig, hz_sig⟩
  have hy_nbr_Pre : ∀ z ∈ (G.neighborFinset y).erase b, z ∈ P_pre.support := by
    intro z hz
    have hz_ne : z ≠ b := (Finset.mem_erase.mp hz).1
    have hz_p := hy_nbr_supp z (Finset.mem_erase.mp hz).2
    rw [hsupp_split, hp₂_supp, List.mem_append, List.mem_singleton] at hz_p
    exact hz_p.elim id (fun h => (hz_ne h).elim)
  let A' : Finset (Fin (L - 1)) :=
    Finset.univ.filter fun k : Fin (L - 1) => G.Adj y (P_pre.getVert k.1)
  let B' : Finset (Fin (L - 1)) :=
    Finset.univ.filter fun k : Fin (L - 1) => G.Adj a (P_pre.getVert (k.1 + 1))
  have hPre_end : P_pre.getVert (L - 1) = y := by
    have hgl := P_pre.getVert_length
    rwa [hPre_len] at hgl
  have hy_sub : (G.neighborFinset y).erase b ⊆
      A'.image fun k : Fin (L - 1) => P_pre.getVert k.1 := by
    intro z hz
    have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_erase.mp hz).2
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hy_nbr_Pre z hz)
    have hm_le : m ≤ L - 1 := by have := P_pre.length_support; omega
    have hm_ne : m ≠ L - 1 := by
      rintro rfl
      have hzy : z = y := by rw [← hget, Walk.support_getElem_eq_getVert, hPre_end]
      exact (G.ne_of_adj hadj).symm hzy
    refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
    · exact (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
  have ha_sub' : G.neighborFinset a ⊆
      B'.image fun k : Fin (L - 1) => P_pre.getVert (k.1 + 1) := by
    intro z hz
    have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ha_nbr_Pre z hz)
    have hm_le : m ≤ L - 1 := by have := P_pre.length_support; omega
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have hza : z = a := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
      exact (G.ne_of_adj hadj).symm hza
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
    · exact (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
  have hdeg_A' : secondSmallestDegree G - 1 ≤ A'.card := by
    have hcard_er : secondSmallestDegree G - 1 ≤ ((G.neighborFinset y).erase b).card := by
      have hcard_le := Finset.card_erase_le (s := G.neighborFinset y) (a := b)
      by_cases hbm : b ∈ G.neighborFinset y
      · have hc := Finset.card_erase_add_one hbm
        rw [G.card_neighborFinset_eq_degree] at hc
        omega
      · rw [Finset.erase_eq_of_notMem hbm, G.card_neighborFinset_eq_degree]
        omega
    calc
      secondSmallestDegree G - 1 ≤ ((G.neighborFinset y).erase b).card := hcard_er
      _ ≤ (A'.image fun k : Fin (L - 1) => P_pre.getVert k.1).card := Finset.card_le_card hy_sub
      _ ≤ A'.card := Finset.card_image_le
  have hdeg_B' : G.degree a ≤ B'.card := by
    calc
      G.degree a = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ (B'.image fun k : Fin (L - 1) => P_pre.getVert (k.1 + 1)).card :=
        Finset.card_le_card ha_sub'
      _ ≤ B'.card := Finset.card_image_le
  have hw₁_neb : w₁ ≠ b := fun heq => hw₁_nmem (heq ▸ p.end_mem_support)
  have hAB'_disj : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 : G.Adj y (P_pre.getVert k.1) := (Finset.mem_filter.mp hkA).2
    have h2 : G.Adj a (P_pre.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
    have hw₁_nPre : w₁ ∉ P_pre.support := fun hm => hw₁_nmem (by
      rw [hsupp_split]; exact List.mem_append_left _ hm)
    obtain ⟨q_ind⟩ := (h2conn b).preconnected ⟨w₁, hw₁_neb⟩ ⟨a, hab_ne⟩
    have hex_edge_ind : ∀ {s t : {v : α // v ≠ b}}
        (q : (G.induce {v : α | v ≠ b}).Walk s t),
        s.1 ∉ P_pre.support → t.1 ∈ P_pre.support →
        ∃ u x : α, u ≠ b ∧ u ∉ P_pre.support ∧ x ∈ P_pre.support ∧ G.Adj u x := by
      intro s t q
      induction q with
      | nil => intro hs ht; exact (hs ht).elim
      | @cons s z t hsz q' ih =>
          intro hs ht
          by_cases hz : z.1 ∈ P_pre.support
          · exact ⟨s.1, z.1, s.2, hs, hz, hsz⟩
          · exact ih hz ht
    obtain ⟨u, x, hu_neb, hu_nPre, hx_Pre, hux⟩ :=
      hex_edge_ind q_ind hw₁_nPre P_pre.start_mem_support
    obtain ⟨a', b', q', hq'_path, hq'_len, hq'_perm⟩ :=
      exists_longer_path_of_cycle_cross_perm P_pre hPre_path hu_nPre hx_Pre hux
        (by rw [hPre_len]; exact k.2) h1 h2
    have hb_nq' : b ∉ q'.support := by
      intro hb_mem
      have hb_perm := hq'_perm.subset hb_mem
      rcases List.mem_cons.mp hb_perm with hbu | hb_pre
      · exact hu_neb hbu.symm
      · exact hb_nPre hb_pre
    have ha'_neb : a' ≠ b := fun heq => hb_nq' (heq ▸ q'.start_mem_support)
    have hb'_neb : b' ≠ b := fun heq => hb_nq' (heq ▸ q'.end_mem_support)
    have ha'_sig : secondSmallestDegree G ≤ G.degree a' := hlt_le1 a' ha'_neb
    have hb'_sig : secondSmallestDegree G ≤ G.degree b' := hlt_le1 b' hb'_neb
    have hq'_lenL : q'.length = L := by omega
    exact hno_good ⟨a', b', q', hq'_path, hq'_lenL, ha'_sig, hb'_sig⟩
  have hAB'_le : A'.card + B'.card ≤ L - 1 := by
    calc
      A'.card + B'.card = (A' ∪ B').card := (Finset.card_union_of_disjoint hAB'_disj).symm
      _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
      _ = L - 1 := by simp
  have hdeg_a_eq : G.degree a = secondSmallestDegree G := by omega
  have hAB'_univ : A' ∪ B' = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hAB'_disj, Finset.card_univ, Fintype.card_fin]
      omega)
  have hw_nbr_adj_a : ∀ w : α, w ∉ p.support → ∀ x ∈ P_pre.support, G.Adj w x → G.Adj a x := by
    intro w hw_nmem x hx_Pre hwx
    have hw_nPre : w ∉ P_pre.support := fun hm => hw_nmem (by
      rw [hsupp_split]; exact List.mem_append_left _ hm)
    have hw_neb : w ≠ b := fun heq => hw_nmem (heq ▸ p.end_mem_support)
    have hw_sig : secondSmallestDegree G ≤ G.degree w := hlt_le1 w hw_neb
    obtain ⟨m, hm_len, hm_get⟩ := List.mem_iff_getElem.mp hx_Pre
    have hm_le : m ≤ L - 1 := by have := P_pre.length_support; omega
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have hxa : x = a := by rw [← hm_get, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
      have hwa : G.Adj w a := hxa ▸ hwx
      have hq_path : (Walk.cons hwa p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hwa p) hq_path
      simp [hp_len] at hle
    have hm_ney : m ≠ L - 1 := by
      rintro rfl
      have hxy : x = y := by rw [← hm_get, Walk.support_getElem_eq_getVert, hPre_end]
      have hyw : G.Adj y w := hxy ▸ hwx.symm
      let q_aw := P_pre.concat hyw
      have hq_len : q_aw.length = L := by simp [q_aw, hPre_len]; omega
      exact hno_good ⟨a, w, q_aw, hPre_path.concat hw_nPre hyw, hq_len, ha_sig, hw_sig⟩
    let k : Fin (L - 1) := ⟨m - 1, by omega⟩
    have hk_mem : k ∈ A' ∪ B' := by rw [hAB'_univ]; exact Finset.mem_univ k
    rcases Finset.mem_union.mp hk_mem with hkA | hkB
    · exfalso
      have h1 : G.Adj y (P_pre.getVert (m - 1)) := (Finset.mem_filter.mp hkA).2
      obtain ⟨r, hr_path, hr_len, hr_perm, _, _⟩ :=
        posa_rot_end P_pre hPre_path (by rw [hPre_len]; omega : m - 1 < P_pre.length) h1
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : P_pre.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert P_pre hm_len, hm_get]
      have hw_nr : w ∉ r.support := fun hm => hw_nPre (hr_perm.subset hm)
      have h2 : G.Adj (P_pre.getVert ((m - 1) + 1)) w := by
        rw [hget_x]; exact hwx.symm
      let q_aw := r.concat h2
      have hq_len : q_aw.length = L := by simp [q_aw, hr_len, hPre_len]; omega
      exact hno_good ⟨a, w, q_aw, hr_path.concat hw_nr h2, hq_len, ha_sig, hw_sig⟩
    · have h2 : G.Adj a (P_pre.getVert ((m - 1) + 1)) := (Finset.mem_filter.mp hkB).2
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : P_pre.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert P_pre hm_len, hm_get]
      rwa [hget_x] at h2
  let E_a : Finset α := Finset.univ.filter fun v : α => v ≠ a ∧ Even (G.dist a v)
  have hEa_le : E_a.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ a
  have hw_in_Ea : ∀ w : α, w ∉ p.support → w ∈ E_a := by
    intro w hw_nmem
    have hwa : w ≠ a := fun heq => hw_nmem (heq ▸ p.start_mem_support)
    have hnaw : ¬ G.Adj a w := by
      intro hadj
      have hq_path : (Walk.cons hadj.symm p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hadj.symm p) hq_path
      simp [hp_len] at hle
    have hnwb : ¬ G.Adj w b := by
      intro hadj
      have hle := hmax_L a w (p.concat hadj.symm) (hp_path.concat hw_nmem hadj.symm)
      simp [hp_len] at hle
    have hne_pair : ∃ x ∈ G.neighborFinset w, x ∈ P_pre.support := by
      by_contra hnone
      push Not at hnone
      have hsub_W : G.neighborFinset w ⊆ W.erase w := by
        intro x hx
        have hxw : x ≠ w := (G.ne_of_adj ((G.mem_neighborFinset w x).mp hx)).symm
        have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
        have hxb : x ≠ b := fun heq => hnwb (heq ▸ hwx)
        have hx_np : x ∉ p.support := by
          intro hxp
          rw [hsupp_split, hp₂_supp, List.mem_append, List.mem_singleton] at hxp
          exact hxp.elim (fun h1 => hnone x hx h1) hxb
        exact Finset.mem_erase.mpr ⟨hxw,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hx_np⟩⟩
      have hc := Finset.card_le_card hsub_W
      have hw_memW : w ∈ W := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, List.mem_toFinset.not.mpr hw_nmem⟩
      have he : (W.erase w).card + 1 = W.card := Finset.card_erase_add_one hw_memW
      rw [G.card_neighborFinset_eq_degree] at hc
      have := hmin2 w
      omega
    obtain ⟨x₀, hx₀_nbr, hx₀_Pre⟩ := hne_pair
    have hwx₀ : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp hx₀_nbr
    have hax₀ : G.Adj a x₀ := hw_nbr_adj_a w hw_nmem x₀ hx₀_Pre hwx₀
    have hd2 := dist_eq_two_of_common_nbr_not_adj h hwa.symm hnaw hax₀.symm hwx₀.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hd2 ▸ ⟨1, rfl⟩⟩
  have hw₁_Ea : w₁ ∈ E_a := hw_in_Ea w₁ hw₁_nmem
  have hw₂_Ea : w₂ ∈ E_a := hw_in_Ea w₂ hw₂_nmem
  let N_cl_a : Finset α := insert a (G.neighborFinset a)
  let R : Finset α := Finset.univ \ N_cl_a
  have ha_nmem : a ∉ G.neighborFinset a := by simp [G.mem_neighborFinset]
  have hNcl_card : N_cl_a.card = secondSmallestDegree G + 1 := by
    dsimp only [N_cl_a]
    rw [Finset.card_insert_of_notMem ha_nmem, G.card_neighborFinset_eq_degree, hdeg_a_eq]
  have hR_card : R.card = secondSmallestDegree G + 2 := by
    have hdisj : Disjoint N_cl_a R := disjoint_sdiff_self_right
    have hun : N_cl_a ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hNcl_card] at hc
    omega
  have hR_diff_ge2 : 2 ≤ (R \ E_a).card := by
    have hsub : R ⊆ (R \ E_a) ∪ E_a := fun x hx => by
      by_cases hxe : x ∈ E_a
      · exact Finset.mem_union_right _ hxe
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxe⟩)
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le (R \ E_a) E_a
    omega
  obtain ⟨z₁, hz₁_m, z₂, hz₂_m, hz₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (R \ E_a).card)
  have hzb_pick : ∃ z ∈ R \ E_a, z ≠ b := by
    by_cases h1 : z₁ ≠ b
    · exact ⟨z₁, hz₁_m, h1⟩
    · exact ⟨z₂, hz₂_m, fun h2 => hz₁₂ (by rw [not_not.mp h1, h2])⟩
  obtain ⟨z, hz_diff, hzb⟩ := hzb_pick
  have hz_sig : secondSmallestDegree G ≤ G.degree z := hlt_le1 z hzb
  have hz_R : z ∈ R := (Finset.mem_sdiff.mp hz_diff).1
  have hz_nEa : z ∉ E_a := (Finset.mem_sdiff.mp hz_diff).2
  have hz_nNcl : z ∉ N_cl_a := (Finset.mem_sdiff.mp hz_R).2
  have hza : z ≠ a := fun heq => hz_nNcl (by simp [N_cl_a, heq])
  have hnaz : ¬ G.Adj a z := fun hadj => hz_nNcl (by
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    exact Or.inr hadj)
  have hz_odd : ¬ Even (G.dist a z) := fun hev => hz_nEa
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hev⟩)
  have hz_d3 : 3 ≤ G.dist a z := by
    have hpos : 0 < G.dist a z := h.pos_dist_of_ne hza.symm
    have hne1 : G.dist a z ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnaz
    have hne2 : G.dist a z ≠ 2 := fun h2 => hz_odd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hz_Pre : z ∈ P_pre.support := by
    have hz_p : z ∈ p.support := by
      by_contra hzn
      exact hz_nEa (hw_in_Ea z hzn)
    rw [hsupp_split, hp₂_supp, List.mem_append, List.mem_singleton] at hz_p
    exact hz_p.elim id (fun h => (hzb h).elim)
  have hz_nbr_sub : G.neighborFinset z ⊆ R.erase z := by
    intro u hu
    have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu
    have huz_ne : u ≠ z := (G.ne_of_adj hzu).symm
    have htri : G.dist a z ≤ G.dist a u + G.dist u z := h.dist_triangle
    have huz_le1 : G.dist u z ≤ 1 := SimpleGraph.dist_le (Walk.cons hzu.symm .nil)
    have hau_ge2 : 2 ≤ G.dist a u := by omega
    have hua : u ≠ a := fun heq => by rw [heq, SimpleGraph.dist_self] at hau_ge2; omega
    have hnau : ¬ G.Adj a u := fun hadj => by
      have hle1 : G.dist a u ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    refine Finset.mem_erase.mpr ⟨huz_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hua rfl
    · exact hnau hadj
  have hw_R : ∀ w : α, w ∉ p.support → w ∈ R := by
    intro w hw_nmem
    have hwa : w ≠ a := fun heq => hw_nmem (heq ▸ p.start_mem_support)
    have hnaw : ¬ G.Adj a w := by
      intro hadj
      have hq_path : (Walk.cons hadj.symm p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hadj.symm p) hq_path
      simp [hp_len] at hle
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hwa rfl
    · exact hnaw hadj
  have hw₁_R : w₁ ∈ R := hw_R w₁ hw₁_nmem
  have hw₂_R : w₂ ∈ R := hw_R w₂ hw₂_nmem
  have hz_p : z ∈ p.support := by
    rw [hsupp_split]; exact List.mem_append_left _ hz_Pre
  have hw₁z : w₁ ≠ z := fun heq => hw₁_nmem (heq ▸ hz_p)
  have hw₂z : w₂ ≠ z := fun heq => hw₂_nmem (heq ▸ hz_p)
  have hhit_w : w₁ ∈ G.neighborFinset z ∨ w₂ ∈ G.neighborFinset z := by
    by_contra hnone
    rw [not_or] at hnone
    have hsub : G.neighborFinset z ⊆ ((R.erase z).erase w₁).erase w₂ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun heq => hnone.2 (heq ▸ hu),
        Finset.mem_erase.mpr ⟨fun heq => hnone.1 (heq ▸ hu), hz_nbr_sub hu⟩⟩
    have hc := Finset.card_le_card hsub
    have he1 := Finset.card_erase_add_one hz_R
    have he2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw₁z, hw₁_R⟩ : w₁ ∈ R.erase z)
    have he3 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hw₁₂.symm, Finset.mem_erase.mpr ⟨hw₂z, hw₂_R⟩⟩ : w₂ ∈ (R.erase z).erase w₁)
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  rcases hhit_w with hw₁z | hw₂z
  · have hzw₁ : G.Adj w₁ z := ((G.mem_neighborFinset z w₁).mp hw₁z).symm
    exact hnaz (hw_nbr_adj_a w₁ hw₁_nmem z hz_Pre hzw₁)
  · have hzw₂ : G.Adj w₂ z := ((G.mem_neighborFinset z w₂).mp hw₂z).symm
    exact hnaz (hw_nbr_adj_a w₂ hw₂_nmem z hz_Pre hzw₂)

private lemma case_L_two_sigma_add_one_subA [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 3)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    {L : ℕ} (hL_eq : L = 2 * secondSmallestDegree G + 1)
    (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    {w : α} (hw_nmem : w ∉ p.support)
    (huniv_eq : insert w p.support.toFinset = Finset.univ)
    (hlt_le1 : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v)
    (hB_full : (Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))).card =
      secondSmallestDegree G + 1) : False := by
  classical
  let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
  let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
  obtain ⟨hA_eq_deg, hB_eq_deg, hAB_disj⟩ :=
    cycle_cross_partition G h hmax_L p hp_path hp_len hw_nmem
  change A.card = G.degree b at hA_eq_deg
  change B.card = G.degree a at hB_eq_deg
  change Disjoint A B at hAB_disj
  have hbw : b ≠ w := fun heq => hw_nmem (heq ▸ p.end_mem_support)
  have hb_sig : secondSmallestDegree G ≤ G.degree b := hlt_le1 b hbw
  have hdeg_a_eq : G.degree a = secondSmallestDegree G + 1 := by
    change B.card = secondSmallestDegree G + 1 at hB_full
    omega
  have hAB_univ : A ∪ B = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin]
      change B.card = secondSmallestDegree G + 1 at hB_full
      omega)
  have hw_nbr_adj_a : ∀ x : α, G.Adj w x → G.Adj a x := by
    intro x hwx
    have hxw : x ≠ w := (G.ne_of_adj hwx).symm
    have hx_supp : x ∈ p.support := by
      have hx_u : x ∈ insert w p.support.toFinset := by
        rw [huniv_eq]; exact Finset.mem_univ x
      rw [Finset.mem_insert, List.mem_toFinset] at hx_u
      exact hx_u.elim (fun h => (hxw h).elim) id
    obtain ⟨m, hm_len, hm_get⟩ := List.mem_iff_getElem.mp hx_supp
    have hm_le : m ≤ L := by have := p.length_support; omega
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have hxa : x = a := by rw [← hm_get, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
      have hwa : G.Adj w a := hxa ▸ hwx
      have hq_path : (Walk.cons hwa p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hwa p) hq_path
      simp [hp_len] at hle
    have hm_neL : m ≠ L := by
      rintro rfl
      have hxb : x = b := by
        rw [← hm_get, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
      have hwb : G.Adj w b := hxb ▸ hwx
      have hle := hmax_L a w (p.concat hwb.symm) (hp_path.concat hw_nmem hwb.symm)
      simp [hp_len] at hle
    let k : Fin L := ⟨m - 1, by omega⟩
    have hk_mem : k ∈ A ∪ B := by rw [hAB_univ]; exact Finset.mem_univ k
    rcases Finset.mem_union.mp hk_mem with hkA | hkB
    · exfalso
      have h1 : G.Adj b (p.getVert (m - 1)) := (Finset.mem_filter.mp hkA).2
      obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
        walk_split_at p (m - 1) (by rw [hp_len]; omega)
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : p.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert p hm_len, hm_get]
      have h2 : G.Adj (p.getVert ((m - 1) + 1)) w := by rw [hget_x]; exact hwx.symm
      let r : G.Walk a (p.getVert ((m - 1) + 1)) := p₁.append (Walk.cons h1.symm p₂.reverse)
      let q : G.Walk a w := r.concat h2
      have hq_supp : q.support = p₁.support ++ p₂.support.reverse ++ [w] := by
        simp only [q, r, Walk.support_concat, Walk.support_append, Walk.support_cons,
          List.tail_cons, Walk.support_reverse, List.append_assoc]
      have hperm : q.support.Perm (w :: p.support) := by
        rw [hq_supp, hsupp_split]
        refine (List.perm_append_singleton w _).trans (List.Perm.cons w ?_)
        exact List.Perm.append_left p₁.support p₂.support.reverse_perm
      have hq_path : q.IsPath := Walk.IsPath.mk'
        (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_nmem, hp_path.support_nodup⟩))
      have hq_len : q.length = L + 1 := by
        simp only [q, r, Walk.length_concat, Walk.length_append, Walk.length_cons,
          Walk.length_reverse, hp₁_len, hp₂_len, hp_len]
        omega
      have hle := hmax_L a w q hq_path
      omega
    · have h2 : G.Adj a (p.getVert ((m - 1) + 1)) := (Finset.mem_filter.mp hkB).2
      have hmp1 : (m - 1) + 1 = m := by omega
      have hget_x : p.getVert ((m - 1) + 1) = x := by
        rw [hmp1, ← Walk.support_getElem_eq_getVert p hm_len, hm_get]
      rwa [hget_x] at h2
  have hw_nbr_ne : (G.neighborFinset w).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
    have := hmin2 w; omega
  obtain ⟨x₀, hx₀_nbr⟩ := hw_nbr_ne
  have hwx₀ : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp hx₀_nbr
  have hax₀ : G.Adj a x₀ := hw_nbr_adj_a x₀ hwx₀
  have haw : w ≠ a := fun heq => hw_nmem (heq ▸ p.start_mem_support)
  have hnaw : ¬ G.Adj a w := by
    intro haw_adj
    have hq_path : (Walk.cons haw_adj.symm p).IsPath :=
      Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
    have hle := hmax_L w b (Walk.cons haw_adj.symm p) hq_path
    simp [hp_len] at hle
  have hdist_aw : G.dist a w = 2 :=
    dist_eq_two_of_common_nbr_not_adj h haw.symm hnaw hax₀.symm hwx₀.symm
  let E_a : Finset α := Finset.univ.filter fun v : α => v ≠ a ∧ Even (G.dist a v)
  have hEa_le : E_a.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ a
  let N_cl_a : Finset α := insert a (G.neighborFinset a)
  let R : Finset α := Finset.univ \ N_cl_a
  have ha_nmem : a ∉ G.neighborFinset a := by simp [G.mem_neighborFinset]
  have hNcl_card : N_cl_a.card = secondSmallestDegree G + 2 := by
    dsimp only [N_cl_a]
    rw [Finset.card_insert_of_notMem ha_nmem, G.card_neighborFinset_eq_degree, hdeg_a_eq]
  have hR_card : R.card = secondSmallestDegree G + 1 := by
    have hdisj : Disjoint N_cl_a R := disjoint_sdiff_self_right
    have hun : N_cl_a ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hNcl_card] at hc
    omega
  have hw_R : w ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact haw rfl
    · exact hnaw hadj
  have hex_z : ∃ z ∈ R, z ∉ E_a := by
    by_contra hnone
    push Not at hnone
    have hsub : R ⊆ E_a := fun z hz => hnone z hz
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨z, hz_R, hz_nEa⟩ := hex_z
  have hz_nNcl : z ∉ N_cl_a := (Finset.mem_sdiff.mp hz_R).2
  have hza : z ≠ a := fun heq => hz_nNcl (by simp [N_cl_a, heq])
  have hnaz : ¬ G.Adj a z := fun hadj => hz_nNcl (by
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    exact Or.inr hadj)
  have hz_odd : ¬ Even (G.dist a z) := fun hev => hz_nEa
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hev⟩)
  have hz_d3 : 3 ≤ G.dist a z := by
    have hpos : 0 < G.dist a z := h.pos_dist_of_ne hza.symm
    have hne1 : G.dist a z ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnaz
    have hne2 : G.dist a z ≠ 2 := fun h2 => hz_odd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hzw : z ≠ w := fun heq => by rw [heq] at hz_d3; omega
  have hz_sig : secondSmallestDegree G ≤ G.degree z := hlt_le1 z hzw
  have hz_nbr_sub : G.neighborFinset z ⊆ R.erase z := by
    intro y hy
    have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
    have hyz_ne : y ≠ z := (G.ne_of_adj hzy).symm
    have htri : G.dist a z ≤ G.dist a y + G.dist y z := h.dist_triangle
    have hyz_le1 : G.dist y z ≤ 1 := SimpleGraph.dist_le (Walk.cons hzy.symm .nil)
    have hay_ge2 : 2 ≤ G.dist a y := by omega
    have hya : y ≠ a := fun heq => by rw [heq, SimpleGraph.dist_self] at hay_ge2; omega
    have hnay : ¬ G.Adj a y := fun hadj => by
      have hle1 : G.dist a y ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    refine Finset.mem_erase.mpr ⟨hyz_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hya rfl
    · exact hnay hadj
  have hz_nbr_eq : G.neighborFinset z = R.erase z := by
    refine Finset.eq_of_subset_of_card_le hz_nbr_sub ?_
    have he := Finset.card_erase_add_one hz_R
    rw [G.card_neighborFinset_eq_degree]
    omega
  have hw_er : w ∈ R.erase z := Finset.mem_erase.mpr ⟨hzw.symm, hw_R⟩
  rw [← hz_nbr_eq, G.mem_neighborFinset] at hw_er
  exact hnaz (hw_nbr_adj_a z hw_er.symm)

private lemma case_L_two_sigma_add_one_subB [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 3)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    (h2_le_σ : 2 ≤ secondSmallestDegree G)
    {L : ℕ} (hL_eq : L = 2 * secondSmallestDegree G + 1)
    (hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} (p : G.Walk a b) (hp_path : p.IsPath) (hp_len : p.length = L)
    {w : α} (hw_nmem : w ∉ p.support)
    (huniv_eq : insert w p.support.toFinset = Finset.univ)
    (hlt_le1 : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v) :
    let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
    let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
    (Finset.univ \ (A ∪ B)).card = 1 → False := by
  classical
  intro A B hM_card
  obtain ⟨hA_eq_deg, hB_eq_deg, hAB_disj⟩ :=
    cycle_cross_partition G h hmax_L p hp_path hp_len hw_nmem
  change A.card = G.degree b at hA_eq_deg
  change B.card = G.degree a at hB_eq_deg
  change Disjoint A B at hAB_disj
  have haw : a ≠ w := fun heq => hw_nmem (heq ▸ p.start_mem_support)
  have hbw : b ≠ w := fun heq => hw_nmem (heq ▸ p.end_mem_support)
  have ha_sig : secondSmallestDegree G ≤ G.degree a := hlt_le1 a haw
  have hb_sig : secondSmallestDegree G ≤ G.degree b := hlt_le1 b hbw
  let M : Finset (Fin L) := Finset.univ \ (A ∪ B)
  change M.card = 1 at hM_card
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hM_card
  have hAB_card : A.card + B.card = 2 * secondSmallestDegree G := by
    have hdisj : Disjoint (A ∪ B) M := disjoint_sdiff_self_right
    have hun : (A ∪ B) ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hfin : (Finset.univ : Finset (Fin L)).card = 2 * secondSmallestDegree G + 1 := by
      rw [Finset.card_univ, Fintype.card_fin, hL_eq]
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, hfin, Finset.card_union_of_disjoint hAB_disj, hM_card] at hc
    omega
  have hA_card : A.card = secondSmallestDegree G := by omega
  have hB_card : B.card = secondSmallestDegree G := by omega
  have hdeg_a_eq : G.degree a = secondSmallestDegree G := by omega
  have hdeg_b_eq : G.degree b = secondSmallestDegree G := by omega
  have hABs_univ : ∀ k : Fin L, k ∈ A ∨ k ∈ B ∨ k = s := by
    intro k
    by_cases hk : k ∈ A ∪ B
    · rcases Finset.mem_union.mp hk with hkA | hkB
      · exact Or.inl hkA
      · exact Or.inr (Or.inl hkB)
    · have hkM : k ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hs_eq, Finset.mem_singleton] at hkM
      exact Or.inr (Or.inr hkM)
  have hno_ab : ¬ G.Adj a b :=
    no_adj_endpoints_of_longestPath G h hmax_L p hp_path hp_len hw_nmem
  have hw_consec : ∀ i : ℕ, i < L → ¬ (G.Adj w (p.getVert i) ∧ G.Adj w (p.getVert (i + 1))) := by
    intro i hi ⟨hwi, hwip1⟩
    obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
      walk_split_at p i (by rw [hp_len]; exact hi)
    let q : G.Walk a b := p₁.append (Walk.cons hwi.symm (Walk.cons hwip1 p₂))
    have hq_supp : q.support = p₁.support ++ w :: p₂.support := by
      simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
    have hperm : q.support.Perm (w :: p.support) := by
      rw [hq_supp, hsupp_split]
      exact List.perm_middle
    have hq_path : q.IsPath := Walk.IsPath.mk'
      (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_nmem, hp_path.support_nodup⟩))
    have hq_len : q.length = L + 1 := by
      simp only [q, Walk.length_append, Walk.length_cons, hp₁_len, hp₂_len, hp_len]
      omega
    have hle := hmax_L a b q hq_path
    omega
  have hw_vert_bounds : ∀ {m : ℕ}, m ≤ L → G.Adj w (p.getVert m) →
      1 ≤ m ∧ m < L ∧
      (∀ (hm : m - 1 < L), (⟨m - 1, hm⟩ : Fin L) ∈ B ∨ m - 1 = s.1) ∧
      (∀ (hm : m < L), (⟨m, hm⟩ : Fin L) ∈ A ∨ m = s.1) := by
    intro m hm_le hwm
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      have hwa : G.Adj w a := by simpa using hwm
      have hq_path : (Walk.cons hwa p).IsPath :=
        Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
      have hle := hmax_L w b (Walk.cons hwa p) hq_path
      simp [hp_len] at hle
    have hm_neL : m ≠ L := by
      rintro rfl
      have hwb : G.Adj w b := by rw [← hp_len, Walk.getVert_length] at hwm; exact hwm
      have hle := hmax_L a w (p.concat hwb.symm) (hp_path.concat hw_nmem hwb.symm)
      simp [hp_len] at hle
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hm1_lt
      rcases hABs_univ ⟨m - 1, hm1_lt⟩ with hmA | hmB | hms
      · exfalso
        have h1 : G.Adj b (p.getVert (m - 1)) := (Finset.mem_filter.mp hmA).2
        obtain ⟨r, hr_path, hr_len, hr_perm, _, _⟩ :=
          posa_rot_end p hp_path (by rw [hp_len]; exact hm1_lt) h1
        have hw_nr : w ∉ r.support := fun hm => hw_nmem (hr_perm.subset hm)
        have hmp1 : (m - 1) + 1 = m := by omega
        have h2 : G.Adj (p.getVert ((m - 1) + 1)) w := by rw [hmp1]; exact hwm.symm
        have hle := hmax_L a w (r.concat h2) (hr_path.concat hw_nr h2)
        simp [hr_len, hp_len] at hle
      · exact Or.inl hmB
      · exact Or.inr (congrArg Fin.val hms)
    · intro hm_lt
      rcases hABs_univ ⟨m, hm_lt⟩ with hmA | hmB | hms
      · exact Or.inl hmA
      · exfalso
        have h2 : G.Adj a (p.getVert (m + 1)) := (Finset.mem_filter.mp hmB).2
        obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
          walk_split_at p m (by rw [hp_len]; exact hm_lt)
        let r₁ : G.Walk (p.getVert m) a := p₁.reverse
        let r₂ : G.Walk a b := Walk.cons h2 p₂
        let q : G.Walk w b := Walk.cons hwm (r₁.append r₂)
        have hq_supp : q.support = w :: (p₁.support.reverse ++ p₂.support) := by
          change w :: (r₁.append r₂).support = w :: (p₁.support.reverse ++ p₂.support)
          rw [Walk.support_append]
          have hr1 : r₁.support = p₁.support.reverse := by simp [r₁]
          have hr2 : r₂.support.tail = p₂.support := by simp [r₂, Walk.support_cons]
          rw [hr1, hr2]
        have hperm : (p₁.support.reverse ++ p₂.support).Perm p.support := by
          rw [hsupp_split]
          exact List.Perm.append_right p₂.support p₁.support.reverse_perm
        have hnod_tail : (p₁.support.reverse ++ p₂.support).Nodup :=
          hperm.nodup_iff.mpr hp_path.support_nodup
        have hw_ntail : w ∉ p₁.support.reverse ++ p₂.support := fun hm =>
          hw_nmem (hperm.subset hm)
        have hq_path : q.IsPath :=
          Walk.IsPath.mk' (by rw [hq_supp, List.nodup_cons]; exact ⟨hw_ntail, hnod_tail⟩)
        have hq_len : q.length = L + 1 := by
          simp only [q, Walk.length_cons, Walk.length_append]
          have hr1_len : r₁.length = m := by simp [r₁, hp₁_len]
          have hr2_len : r₂.length = 1 + p₂.length := by simp [r₂, Walk.length_cons, Nat.add_comm]
          rw [hr1_len, hr2_len, hp₂_len, hp_len]
          omega
        have hle := hmax_L w b q hq_path
        omega
      · exact Or.inr (congrArg Fin.val hms)
  have hdeg_w2 : 2 ≤ (G.neighborFinset w).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hmin2 w
  obtain ⟨x₁, hx₁_n, x₂, hx₂_n, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w).card)
  have hwx₁ : G.Adj w x₁ := (G.mem_neighborFinset w x₁).mp hx₁_n
  have hwx₂ : G.Adj w x₂ := (G.mem_neighborFinset w x₂).mp hx₂_n
  have hx_to_idx : ∀ x : α, G.Adj w x →
      ∃ m : ℕ, m ≤ L ∧ p.getVert m = x ∧ G.Adj w (p.getVert m) := by
    intro x hwx
    have hxw : x ≠ w := (G.ne_of_adj hwx).symm
    have hx_supp : x ∈ p.support := by
      have hx_u : x ∈ insert w p.support.toFinset := by
        rw [huniv_eq]; exact Finset.mem_univ x
      rw [Finset.mem_insert, List.mem_toFinset] at hx_u
      exact hx_u.elim (fun h => (hxw h).elim) id
    obtain ⟨m, hm_len, hm_get⟩ := List.mem_iff_getElem.mp hx_supp
    have hm_le : m ≤ L := by have := p.length_support; omega
    have hget : p.getVert m = x := by rw [← Walk.support_getElem_eq_getVert p hm_len, hm_get]
    exact ⟨m, hm_le, hget, hget ▸ hwx⟩
  obtain ⟨m₁, hm₁_le, hm₁_eq, hwm₁⟩ := hx_to_idx x₁ hwx₁
  obtain ⟨m₂, hm₂_le, hm₂_eq, hwm₂⟩ := hx_to_idx x₂ hwx₂
  obtain ⟨hm₁_ge1, hm₁_lt, hm₁_B, hm₁_A⟩ := hw_vert_bounds hm₁_le hwm₁
  obtain ⟨hm₂_ge1, hm₂_lt, hm₂_B, hm₂_A⟩ := hw_vert_bounds hm₂_le hwm₂
  have hm₁₂_ne : m₁ ≠ m₂ := fun heq => hx₁₂ (by rw [← hm₁_eq, ← hm₂_eq, heq])
  have hnaw : ¬ G.Adj a w := by
    intro hadj
    have hq_path : (Walk.cons hadj.symm p).IsPath :=
      Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
    have hle := hmax_L w b (Walk.cons hadj.symm p) hq_path
    simp [hp_len] at hle
  have hnwb : ¬ G.Adj b w := by
    intro hadj
    have hle := hmax_L a w (p.concat hadj) (hp_path.concat hw_nmem hadj)
    simp [hp_len] at hle
  have hab_ne : a ≠ b := by
    intro heq
    have h0 := getVert_injOn_of_isPath hp_path (Nat.zero_le _) (by rw [hp_len]) (by
      rw [Walk.getVert_zero, ← hp_len, Walk.getVert_length, heq])
    omega
  let E_a : Finset α := Finset.univ.filter fun v : α => v ≠ a ∧ Even (G.dist a v)
  let E_b : Finset α := Finset.univ.filter fun v : α => v ≠ b ∧ Even (G.dist b v)
  have hEa_le : E_a.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ a
  have hEb_le : E_b.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ b
  have hw_Ea : w ∈ E_a := by
    have hca : G.Adj a (p.getVert m₁) ∨ G.Adj a (p.getVert m₂) := by
      rcases hm₁_B (by omega : m₁ - 1 < L) with h1 | h1s
      · exact Or.inl (by
          have h := (Finset.mem_filter.mp h1).2
          have hmp : (m₁ - 1) + 1 = m₁ := by omega
          rwa [hmp] at h)
      · rcases hm₂_B (by omega : m₂ - 1 < L) with h2 | h2s
        · exact Or.inr (by
            have h := (Finset.mem_filter.mp h2).2
            have hmp : (m₂ - 1) + 1 = m₂ := by omega
            rwa [hmp] at h)
        · exfalso; exact hm₁₂_ne (by omega)
    have hd2 : G.dist a w = 2 := by
      rcases hca with h1 | h2
      · exact dist_eq_two_of_common_nbr_not_adj h haw hnaw h1.symm hwm₁.symm
      · exact dist_eq_two_of_common_nbr_not_adj h haw hnaw h2.symm hwm₂.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw.symm, hd2 ▸ ⟨1, rfl⟩⟩
  have h_common_ab : ∃ z₀ : α, G.Adj a z₀ ∧ G.Adj b z₀ := by
    by_cases h1 : m₁ - 1 ≠ s.1 ∧ m₁ ≠ s.1
    · have hB : (⟨m₁ - 1, by omega⟩ : Fin L) ∈ B := (hm₁_B (by omega)).resolve_right h1.1
      have hA : (⟨m₁, hm₁_lt⟩ : Fin L) ∈ A := (hm₁_A hm₁_lt).resolve_right h1.2
      have ha1 : G.Adj a (p.getVert ((m₁ - 1) + 1)) := (Finset.mem_filter.mp hB).2
      have hmp : (m₁ - 1) + 1 = m₁ := by omega
      rw [hmp] at ha1
      exact ⟨p.getVert m₁, ha1, (Finset.mem_filter.mp hA).2⟩
    · have h2 : m₂ - 1 ≠ s.1 ∧ m₂ ≠ s.1 := by
        by_contra hnot
        have hm1_eq : m₁ = s.1 ∨ m₁ = s.1 + 1 := by omega
        have hm2_eq : m₂ = s.1 ∨ m₂ = s.1 + 1 := by omega
        rcases hm1_eq with h1a | h1b <;> rcases hm2_eq with h2a | h2b
        · exact hm₁₂_ne (by omega)
        · have hwm1' : G.Adj w (p.getVert s.1) := by rwa [← h1a]
          have hwm2' : G.Adj w (p.getVert (s.1 + 1)) := by rwa [← h2b]
          exact hw_consec s.1 s.2 ⟨hwm1', hwm2'⟩
        · have hwm2' : G.Adj w (p.getVert s.1) := by rwa [← h2a]
          have hwm1' : G.Adj w (p.getVert (s.1 + 1)) := by rwa [← h1b]
          exact hw_consec s.1 s.2 ⟨hwm2', hwm1'⟩
        · exact hm₁₂_ne (by omega)
      have hB : (⟨m₂ - 1, by omega⟩ : Fin L) ∈ B := (hm₂_B (by omega)).resolve_right h2.1
      have hA : (⟨m₂, hm₂_lt⟩ : Fin L) ∈ A := (hm₂_A hm₂_lt).resolve_right h2.2
      have ha2 : G.Adj a (p.getVert ((m₂ - 1) + 1)) := (Finset.mem_filter.mp hB).2
      have hmp : (m₂ - 1) + 1 = m₂ := by omega
      rw [hmp] at ha2
      exact ⟨p.getVert m₂, ha2, (Finset.mem_filter.mp hA).2⟩
  obtain ⟨z₀, haz₀, hbz₀⟩ := h_common_ab
  have hdist_ab : G.dist a b = 2 :=
    dist_eq_two_of_common_nbr_not_adj h hab_ne hno_ab haz₀.symm hbz₀.symm
  have hb_Ea : b ∈ E_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_ne.symm, hdist_ab ▸ ⟨1, rfl⟩⟩
  have ha_Eb : a ∈ E_b := by
    have hsym : G.dist b a = 2 := by rw [SimpleGraph.dist_comm]; exact hdist_ab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_ne, hsym ▸ ⟨1, rfl⟩⟩
  let N_cl_a : Finset α := insert a (G.neighborFinset a)
  let R : Finset α := Finset.univ \ N_cl_a
  have ha_nmem : a ∉ G.neighborFinset a := by simp [G.mem_neighborFinset]
  have hNcl_card : N_cl_a.card = secondSmallestDegree G + 1 := by
    dsimp only [N_cl_a]
    rw [Finset.card_insert_of_notMem ha_nmem, G.card_neighborFinset_eq_degree, hdeg_a_eq]
  have hR_card : R.card = secondSmallestDegree G + 2 := by
    have hdisj : Disjoint N_cl_a R := disjoint_sdiff_self_right
    have hun : N_cl_a ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hNcl_card] at hc
    omega
  have hR_diff_ge2 : 2 ≤ (R \ E_a).card := by
    have hsub : R ⊆ (R \ E_a) ∪ E_a := fun x hx => by
      by_cases hxe : x ∈ E_a
      · exact Finset.mem_union_right _ hxe
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxe⟩)
    have hc := Finset.card_le_card hsub
    have hu := Finset.card_union_le (R \ E_a) E_a
    omega
  obtain ⟨z₁, hz₁_m, z₂, hz₂_m, hz₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (R \ E_a).card)
  have hz_pick : ∃ z ∈ R \ E_a, z ≠ p.getVert (s.1 + 1) := by
    by_cases h1 : z₁ ≠ p.getVert (s.1 + 1)
    · exact ⟨z₁, hz₁_m, h1⟩
    · exact ⟨z₂, hz₂_m, fun h2 => hz₁₂ (by rw [not_not.mp h1, h2])⟩
  obtain ⟨z, hz_diff, hz_nes1⟩ := hz_pick
  have hz_R : z ∈ R := (Finset.mem_sdiff.mp hz_diff).1
  have hz_nEa : z ∉ E_a := (Finset.mem_sdiff.mp hz_diff).2
  have hzw : z ≠ w := fun heq => hz_nEa (heq ▸ hw_Ea)
  have hzb : z ≠ b := fun heq => hz_nEa (heq ▸ hb_Ea)
  have hz_nNcl : z ∉ N_cl_a := (Finset.mem_sdiff.mp hz_R).2
  have hza : z ≠ a := fun heq => hz_nNcl (by simp [N_cl_a, heq])
  have hnaz : ¬ G.Adj a z := fun hadj => hz_nNcl (by
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    exact Or.inr hadj)
  have hz_odd : ¬ Even (G.dist a z) := fun hev => hz_nEa
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hev⟩)
  have hz_d3 : 3 ≤ G.dist a z := by
    have hpos : 0 < G.dist a z := h.pos_dist_of_ne hza.symm
    have hne1 : G.dist a z ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnaz
    have hne2 : G.dist a z ≠ 2 := fun h2 => hz_odd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hz_supp : z ∈ p.support := by
    have hz_u : z ∈ insert w p.support.toFinset := by
      rw [huniv_eq]; exact Finset.mem_univ z
    rw [Finset.mem_insert, List.mem_toFinset] at hz_u
    exact hz_u.elim (fun h => (hzw h).elim) id
  obtain ⟨k, hk_len, hk_get⟩ := List.mem_iff_getElem.mp hz_supp
  have hk_le : k ≤ L := by have := p.length_support; omega
  have hk_eq : p.getVert k = z := by rw [← Walk.support_getElem_eq_getVert p hk_len, hk_get]
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    exact hza (by simpa using hk_eq.symm)
  have hk_ltL : k < L := by
    by_contra hkL
    have heq : k = L := by omega
    have hzb' : p.getVert L = b := by rw [← hp_len, Walk.getVert_length]
    rw [heq] at hk_eq
    exact hzb (hk_eq.symm.trans hzb')
  have hkm1_nes : k - 1 ≠ s.1 := fun heq => hz_nes1 (by
    rw [← hk_eq, show k = s.1 + 1 by omega])
  have hkm1_nB : (⟨k - 1, by omega⟩ : Fin L) ∉ B := fun hB => by
    have hadj := (Finset.mem_filter.mp hB).2
    have hmp : (k - 1) + 1 = k := by omega
    rw [hmp, hk_eq] at hadj
    exact hnaz hadj
  have hkm1_A : (⟨k - 1, by omega⟩ : Fin L) ∈ A := by
    rcases hABs_univ ⟨k - 1, by omega⟩ with hA | hB | hs
    · exact hA
    · exact (hkm1_nB hB).elim
    · exact (hkm1_nes (congrArg Fin.val hs)).elim
  have hbk1 : G.Adj b (p.getVert (k - 1)) := (Finset.mem_filter.mp hkm1_A).2
  have hnzw : ¬ G.Adj w z := fun hwz => by
    have hwm := hk_eq.symm ▸ hwz
    rcases (hw_vert_bounds hk_le hwm).2.2.1 (by omega) with hB | hs
    · exact hkm1_nB hB
    · exact hkm1_nes hs
  have hw_R : w ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact haw rfl
    · exact hnaw hadj
  have hz_nbr_sub : G.neighborFinset z ⊆ (R.erase z).erase w := by
    intro y hy
    have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
    have hyw_ne : y ≠ w := fun heq => hnzw (heq ▸ hzy.symm)
    have hyz_ne : y ≠ z := (G.ne_of_adj hzy).symm
    have htri : G.dist a z ≤ G.dist a y + G.dist y z := h.dist_triangle
    have hyz_le1 : G.dist y z ≤ 1 := SimpleGraph.dist_le (Walk.cons hzy.symm .nil)
    have hay_ge2 : 2 ≤ G.dist a y := by omega
    have hya : y ≠ a := fun heq => by rw [heq, SimpleGraph.dist_self] at hay_ge2; omega
    have hnay : ¬ G.Adj a y := fun hadj => by
      have hle1 : G.dist a y ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    refine Finset.mem_erase.mpr ⟨hyw_ne, Finset.mem_erase.mpr ⟨hyz_ne,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hya rfl
    · exact hnay hadj
  have hz_sig : secondSmallestDegree G ≤ G.degree z := hlt_le1 z hzw
  have hz_nbr_eq : G.neighborFinset z = (R.erase z).erase w := by
    refine Finset.eq_of_subset_of_card_le hz_nbr_sub ?_
    have he1 := Finset.card_erase_add_one hz_R
    have he2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hzw.symm, hw_R⟩ : w ∈ R.erase z)
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨Q_raw, hQ_path, hQ_len, hQ_perm, hQ_left, hQ_right⟩ :=
    posa_rot_end p hp_path (by rw [hp_len]; omega : k - 1 < p.length) hbk1
  have hQ_end : p.getVert ((k - 1) + 1) = z := by
    rw [show (k - 1) + 1 = k by omega, hk_eq]
  have hw_nQ : w ∉ Q_raw.support := fun hm => hw_nmem (hQ_perm.subset hm)
  have hx₁_Q : x₁ ∈ Q_raw.support := by
    rw [← hm₁_eq]
    exact hQ_perm.symm.subset (p.getVert_mem_support m₁)
  have hB_right_ban : ∀ j : Fin L, j ∈ B → j.1 < k - 1 := by
    intro j hjB
    by_contra hge
    let S_r : Finset (Fin L) := B.filter fun j' : Fin L => k - 1 ≤ j'.1
    have hSr_ne : S_r.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjB, by omega⟩⟩
    let j_max := S_r.max' hSr_ne
    have hj_mem : j_max ∈ S_r := Finset.max'_mem S_r hSr_ne
    have hj_B : j_max ∈ B := (Finset.mem_filter.mp hj_mem).1
    have hj_ge : k - 1 ≤ j_max.1 := (Finset.mem_filter.mp hj_mem).2
    have hj_ne_km1 : j_max.1 ≠ k - 1 := by
      intro heq
      have hjb_eq : j_max = ⟨k - 1, by omega⟩ := Fin.ext heq
      exact Finset.disjoint_left.mp hAB_disj hkm1_A (hjb_eq ▸ hj_B)
    have hj_ne_Lm1 : j_max.1 ≠ L - 1 := by
      intro heq
      have hadj : G.Adj a (p.getVert (j_max.1 + 1)) := (Finset.mem_filter.mp hj_B).2
      have hL_eq_b : p.getVert (j_max.1 + 1) = b := by
        rw [show j_max.1 + 1 = L by omega, ← hp_len, Walk.getVert_length]
      rw [hL_eq_b] at hadj
      exact hno_ab hadj
    have hj1_lt : j_max.1 + 1 < L := by omega
    have hj1_nB : (⟨j_max.1 + 1, hj1_lt⟩ : Fin L) ∉ B := by
      intro hmem
      have hmem_Sr : (⟨j_max.1 + 1, hj1_lt⟩ : Fin L) ∈ S_r :=
        Finset.mem_filter.mpr ⟨hmem, le_trans hj_ge (Nat.le_succ _)⟩
      have hle := Finset.le_max' S_r ⟨j_max.1 + 1, hj1_lt⟩ hmem_Sr
      change j_max.1 + 1 ≤ j_max.1 at hle
      omega
    let u_r := p.getVert (j_max.1 + 2)
    have hu_na : u_r ≠ a := by
      intro heq
      dsimp only [u_r] at heq
      have h0 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; omega) (Nat.zero_le _)
        (heq.trans (Walk.getVert_zero p).symm)
      omega
    have hnau_r : ¬ G.Adj a u_r := fun hadj =>
      hj1_nB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [u_r] using hadj⟩)
    have hu_nz : u_r ≠ z := by
      intro heq
      dsimp only [u_r] at heq
      have h0 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; omega) (by rw [hp_len]; omega)
        (heq.trans hk_eq.symm)
      omega
    have hu_nw : u_r ≠ w := fun heq => hw_nmem (heq ▸ p.getVert_mem_support (j_max.1 + 2))
    have hu_R : u_r ∈ (R.erase z).erase w := by
      refine Finset.mem_erase.mpr ⟨hu_nw, Finset.mem_erase.mpr ⟨hu_nz,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
      simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
      rintro (heq | hadj)
      · exact hu_na heq
      · exact hnau_r hadj
    rw [← hz_nbr_eq, G.mem_neighborFinset] at hu_R
    let m_r := (k - 1) + 1 + (p.length - (j_max.1 + 2))
    have hm_r_lt : m_r < Q_raw.length := by rw [hQ_len, hp_len]; omega
    have hQr1 : Q_raw.getVert m_r = u_r := by
      simpa [m_r, u_r] using hQ_right (j_max.1 + 2) (by omega) (by rw [hp_len]; omega)
    have hQr2 : Q_raw.getVert (m_r + 1) = p.getVert (j_max.1 + 1) := by
      have hm_eq : m_r + 1 = (k - 1) + 1 + (p.length - (j_max.1 + 1)) := by rw [hp_len]; omega
      rw [hm_eq]
      exact hQ_right (j_max.1 + 1) (by omega) (by rw [hp_len]; omega)
    have h1_rot : G.Adj (p.getVert ((k - 1) + 1)) (Q_raw.getVert m_r) := by
      rw [hQr1, hQ_end]; exact hu_R
    have h2_rot : G.Adj a (Q_raw.getVert (m_r + 1)) := by
      rw [hQr2]; exact (Finset.mem_filter.mp hj_B).2
    obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
      exists_longer_path_of_cycle_cross Q_raw hQ_path hw_nQ hx₁_Q hwx₁ hm_r_lt h1_rot h2_rot
    have hle := hmax_L a' b' q' hq'_path
    omega
  have hB_left_closed : ∀ j : Fin L, j ∈ B → 0 < j.1 →
      (⟨j.1 - 1, by omega⟩ : Fin L) ∈ B := by
    intro j hjB hj_pos
    by_contra hnot
    have hj_lt_km1 : j.1 < k - 1 := hB_right_ban j hjB
    let u_l := p.getVert j.1
    have hu_na : u_l ≠ a := by
      intro heq
      dsimp only [u_l] at heq
      have h0 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; exact Nat.le_of_lt j.2)
        (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
    have hnau_l : ¬ G.Adj a u_l := fun hadj =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [u_l, Nat.sub_add_cancel hj_pos] using hadj⟩)
    have hu_nz : u_l ≠ z := by
      intro heq
      dsimp only [u_l] at heq
      have h0 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; exact Nat.le_of_lt j.2)
        (by rw [hp_len]; omega) (heq.trans hk_eq.symm)
      omega
    have hu_nw : u_l ≠ w := fun heq => hw_nmem (heq ▸ p.getVert_mem_support j.1)
    have hu_R : u_l ∈ (R.erase z).erase w := by
      refine Finset.mem_erase.mpr ⟨hu_nw, Finset.mem_erase.mpr ⟨hu_nz,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
      simp only [N_cl_a, Finset.mem_insert, G.mem_neighborFinset]
      rintro (heq | hadj)
      · exact hu_na heq
      · exact hnau_l hadj
    rw [← hz_nbr_eq, G.mem_neighborFinset] at hu_R
    have hQl1 : Q_raw.getVert j.1 = u_l := hQ_left j.1 (by omega)
    have hQl2 : Q_raw.getVert (j.1 + 1) = p.getVert (j.1 + 1) := hQ_left (j.1 + 1) (by omega)
    have h1_rot : G.Adj (p.getVert ((k - 1) + 1)) (Q_raw.getVert j.1) := by
      rw [hQl1, hQ_end]; exact hu_R
    have h2_rot : G.Adj a (Q_raw.getVert (j.1 + 1)) := by
      rw [hQl2]; exact (Finset.mem_filter.mp hjB).2
    obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
      exists_longer_path_of_cycle_cross Q_raw hQ_path hw_nQ hx₁_Q hwx₁
        (by rw [hQ_len, hp_len]; exact j.2) h1_rot h2_rot
    have hle := hmax_L a' b' q' hq'_path
    omega
  have hB_down : ∀ j : Fin L, j ∈ B → ∀ d : ℕ, d ≤ j.1 →
      (⟨j.1 - d, by omega⟩ : Fin L) ∈ B := by
    intro j hjB d
    induction d with
    | zero => intro _; simpa using hjB
    | succ d ih =>
        intro hle
        have h1 := ih (by omega)
        have hpos : 0 < j.1 - d := by omega
        have h2 := hB_left_closed ⟨j.1 - d, by omega⟩ h1 hpos
        simpa [Nat.sub_sub] using h2
  have hB_lt_σ : ∀ j ∈ B, j.1 < secondSmallestDegree G := by
    intro j hjB
    by_contra hge
    have hσ_le_j : secondSmallestDegree G ≤ j.1 := by omega
    let B_sig : Finset (Fin (secondSmallestDegree G + 1)) := Finset.univ
    have hsub_inj : B_sig.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn
        (fun t : Fin (secondSmallestDegree G + 1) => (⟨t.1, by omega⟩ : Fin L)) ?_ ?_
      · intro t _
        have ht_le : t.1 ≤ j.1 := by have := t.2; omega
        have hmem := hB_down j hjB (j.1 - t.1) (by omega)
        rwa [show (⟨j.1 - (j.1 - t.1), by omega⟩ : Fin L) = ⟨t.1, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at hmem
      · intro t₁ _ t₂ _ heq
        have hv : t₁.1 = t₂.1 := congrArg (Fin.val : Fin L → ℕ) heq
        exact Fin.ext hv
    rw [Finset.card_univ, Fintype.card_fin] at hsub_inj
    omega
  let B_target : Finset (Fin L) := Finset.univ.filter fun j : Fin L => j.1 < secondSmallestDegree G
  have hBt_le : B_target.card ≤ secondSmallestDegree G := by
    calc
      B_target.card ≤ (Finset.univ : Finset (Fin (secondSmallestDegree G))).card := by
        refine Finset.card_le_card_of_injOn
          (fun j : Fin L => if hlt : j.1 < secondSmallestDegree G then ⟨j.1, hlt⟩ else ⟨0, by omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro j₁ hj₁ j₂ hj₂ heq
        have hlt1 : j₁.1 < secondSmallestDegree G := (Finset.mem_filter.mp hj₁).2
        have hlt2 : j₂.1 < secondSmallestDegree G := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.1 = j₂.1 := by
          have hval := congrArg Fin.val heq
          simpa [hlt1, hlt2] using hval
        exact Fin.ext hv
      _ = secondSmallestDegree G := by simp
  have hB_eq_target : B = B_target :=
    Finset.eq_of_subset_of_card_le (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_lt_σ j hj⟩)
      (by omega)
  have hm_pin : ∀ {m : ℕ}, m ≤ L → G.Adj w (p.getVert m) →
      m = secondSmallestDegree G ∨ m = s.1 + 1 := by
    intro m hm_le hwm
    obtain ⟨hm_ge1, hm_lt, hm_B, hm_A⟩ := hw_vert_bounds hm_le hwm
    have hm_upper : m ≤ secondSmallestDegree G ∨ m = s.1 + 1 := by
      rcases hm_B (by omega : m - 1 < L) with hB | hs
      · left
        rw [hB_eq_target, Finset.mem_filter] at hB
        have hlt : (⟨m - 1, by omega⟩ : Fin L).1 < secondSmallestDegree G := hB.2
        dsimp only at hlt
        omega
      · right; omega
    have hm_lower : secondSmallestDegree G ≤ m := by
      by_contra hlt_σ
      have hm_ltσ : m < secondSmallestDegree G := by omega
      have hm_in_B : (⟨m, hm_lt⟩ : Fin L) ∈ B := by
        rw [hB_eq_target]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ltσ⟩
      rcases hm_A hm_lt with hmA | hms
      · exact Finset.disjoint_left.mp hAB_disj hmA hm_in_B
      · have hs_in_B : s ∈ B := (Fin.ext hms.symm : s = ⟨m, hm_lt⟩) ▸ hm_in_B
        have hs_nmem : s ∉ A ∪ B := by
          have : s ∈ M := by rw [hs_eq]; exact Finset.mem_singleton_self s
          exact (Finset.mem_sdiff.mp this).2
        exact hs_nmem (Finset.mem_union_right _ hs_in_B)
    omega
  have hm₁_pin := hm_pin hm₁_le hwm₁
  have hm₂_pin := hm_pin hm₂_le hwm₂
  have hw_both : G.Adj w (p.getVert (secondSmallestDegree G)) ∧ G.Adj w (p.getVert (s.1 + 1)) := by
    rcases hm₁_pin with rfl | h1s <;> rcases hm₂_pin with h2e | h2s
    · exact (hm₁₂_ne h2e.symm).elim
    · exact ⟨hwm₁, h2s ▸ hwm₂⟩
    · exact ⟨h2e ▸ hwm₂, h1s ▸ hwm₁⟩
    · exact (hm₁₂_ne (by omega)).elim
  have hσ_lt_s1 : secondSmallestDegree G + 1 ≤ s.1 := by
    have hne1 : secondSmallestDegree G ≠ s.1 + 1 := by
      intro heq
      rcases hm₁_pin with h1 | h1 <;> rcases hm₂_pin with h2 | h2 <;>
        exact hm₁₂_ne (by omega)
    have hne2 : secondSmallestDegree G + 1 ≠ s.1 + 1 := by
      intro heq
      have hwm_s1 : G.Adj w (p.getVert (secondSmallestDegree G + 1)) := by
        rw [heq]; exact hw_both.2
      exact hw_consec (secondSmallestDegree G) (by omega) ⟨hw_both.1, hwm_s1⟩
    by_contra hlt_s
    have hs_lt_σ : s.1 < secondSmallestDegree G := by omega
    have hs_in_B : s ∈ B := by
      rw [hB_eq_target]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt_σ⟩
    have hs_nmem : s ∉ A ∪ B := by
      have : s ∈ M := by rw [hs_eq]; exact Finset.mem_singleton_self s
      exact (Finset.mem_sdiff.mp this).2
    exact hs_nmem (Finset.mem_union_right _ hs_in_B)
  have hs1_lt_L : s.1 + 1 < L :=
    (hw_vert_bounds (by omega : s.1 + 1 ≤ L) hw_both.2).2.1
  have hs_m1_A : (⟨s.1 - 1, by omega⟩ : Fin L) ∈ A := by
    rcases hABs_univ ⟨s.1 - 1, by omega⟩ with hA | hB | hs
    · exact hA
    · rw [hB_eq_target, Finset.mem_filter] at hB
      have hlt : (⟨s.1 - 1, by omega⟩ : Fin L).1 < secondSmallestDegree G := hB.2
      dsimp only at hlt; omega
    · have hsv : s.1 - 1 = s.1 := congrArg Fin.val hs
      omega
  have hs_p1_A : (⟨s.1 + 1, hs1_lt_L⟩ : Fin L) ∈ A := by
    rcases hABs_univ ⟨s.1 + 1, hs1_lt_L⟩ with hA | hB | hs
    · exact hA
    · rw [hB_eq_target, Finset.mem_filter] at hB
      have hlt : (⟨s.1 + 1, hs1_lt_L⟩ : Fin L).1 < secondSmallestDegree G := hB.2
      dsimp only at hlt; omega
    · have hsv : s.1 + 1 = s.1 := congrArg Fin.val hs
      omega
  have hps_nb : p.getVert s.1 ≠ b := by
    intro heq
    have heq' : p.getVert s.1 = p.getVert p.length := heq.trans (Walk.getVert_length p).symm
    have h0 := getVert_injOn_of_isPath hp_path (by rw [hp_len]; exact Nat.le_of_lt s.2)
      (le_refl p.length) heq'
    rw [hp_len] at h0
    have := s.2
    omega
  have hnbs : ¬ G.Adj b (p.getVert s.1) := fun hadj => by
    have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hs_nmem : s ∉ A ∪ B := by
      have : s ∈ M := by rw [hs_eq]; exact Finset.mem_singleton_self s
      exact (Finset.mem_sdiff.mp this).2
    exact hs_nmem (Finset.mem_union_left _ hsA)
  have hps_A : G.Adj (p.getVert s.1) (p.getVert (s.1 + 1)) := by
    have := p.adj_getVert_succ (i := s.1) (by rw [hp_len]; exact s.2)
    simpa using this
  have hbps1 : G.Adj b (p.getVert (s.1 + 1)) := (Finset.mem_filter.mp hs_p1_A).2
  have hbpsm1 : G.Adj b (p.getVert (s.1 - 1)) := (Finset.mem_filter.mp hs_m1_A).2
  have hdist_bps : G.dist b (p.getVert s.1) = 2 :=
    dist_eq_two_of_common_nbr_not_adj h hps_nb.symm hnbs hbps1.symm hps_A.symm
  have hps_Eb : p.getVert s.1 ∈ E_b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps_nb, hdist_bps ▸ ⟨1, rfl⟩⟩
  have hw_Eb : w ∈ E_b := by
    have hcb : G.Adj b (p.getVert m₁) ∨ G.Adj b (p.getVert m₂) := by
      rcases hm₁_A hm₁_lt with h1 | h1s
      · exact Or.inl (Finset.mem_filter.mp h1).2
      · rcases hm₂_A hm₂_lt with h2 | h2s
        · exact Or.inr (Finset.mem_filter.mp h2).2
        · exfalso; exact hm₁₂_ne (by omega)
    have hd2 : G.dist b w = 2 := by
      rcases hcb with h1 | h2
      · exact dist_eq_two_of_common_nbr_not_adj h hbw hnwb h1.symm hwm₁.symm
      · exact dist_eq_two_of_common_nbr_not_adj h hbw hnwb h2.symm hwm₂.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw.symm, hd2 ▸ ⟨1, rfl⟩⟩
  let N_cl_b : Finset α := insert b (G.neighborFinset b)
  let R_b : Finset α := Finset.univ \ N_cl_b
  have hb_nmem : b ∉ G.neighborFinset b := by simp [G.mem_neighborFinset]
  have hNclb_card : N_cl_b.card = secondSmallestDegree G + 1 := by
    dsimp only [N_cl_b]
    rw [Finset.card_insert_of_notMem hb_nmem, G.card_neighborFinset_eq_degree, hdeg_b_eq]
  have hRb_card : R_b.card = secondSmallestDegree G + 2 := by
    have hdisj : Disjoint N_cl_b R_b := disjoint_sdiff_self_right
    have hun : N_cl_b ∪ R_b = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hcard_eq, hNclb_card] at hc
    omega
  have hex_y : ∃ y ∈ R_b, y ∉ E_b := by
    by_contra hnone
    push Not at hnone
    have hsub : R_b ⊆ E_b := fun y hy => hnone y hy
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy_Rb, hy_nEb⟩ := hex_y
  have hy_nNclb : y ∉ N_cl_b := (Finset.mem_sdiff.mp hy_Rb).2
  have hyb : y ≠ b := fun heq => hy_nNclb (by simp [N_cl_b, heq])
  have hnby : ¬ G.Adj b y := fun hadj => hy_nNclb (by
    simp only [N_cl_b, Finset.mem_insert, G.mem_neighborFinset]
    exact Or.inr hadj)
  have hy_odd : ¬ Even (G.dist b y) := fun hev => hy_nEb
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb, hev⟩)
  have hy_d3 : 3 ≤ G.dist b y := by
    have hpos : 0 < G.dist b y := h.pos_dist_of_ne hyb.symm
    have hne1 : G.dist b y ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnby
    have hne2 : G.dist b y ≠ 2 := fun h2 => hy_odd (h2 ▸ ⟨1, rfl⟩)
    omega
  have hyw : y ≠ w := fun heq => hy_nEb (heq ▸ hw_Eb)
  have hya : y ≠ a := fun heq => hy_nEb (heq ▸ ha_Eb)
  have hy_nps : y ≠ p.getVert s.1 := fun heq => hy_nEb (heq ▸ hps_Eb)
  have hy_supp : y ∈ p.support := by
    have hy_u : y ∈ insert w p.support.toFinset := by
      rw [huniv_eq]; exact Finset.mem_univ y
    rw [Finset.mem_insert, List.mem_toFinset] at hy_u
    exact hy_u.elim (fun h => (hyw h).elim) id
  obtain ⟨j, hj_len, hj_get⟩ := List.mem_iff_getElem.mp hy_supp
  have hj_le : j ≤ L := by have := p.length_support; omega
  have hj_eq : p.getVert j = y := by rw [← Walk.support_getElem_eq_getVert p hj_len, hj_get]
  have hj_ge1 : 1 ≤ j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    subst h0
    exact hya (by simpa using hj_eq.symm)
  have hj_ltL : j < L := by
    by_contra hjL
    have heq : j = L := by omega
    have hzb' : p.getVert L = b := by rw [← hp_len, Walk.getVert_length]
    rw [heq] at hj_eq
    exact hyb (hj_eq.symm.trans hzb')
  have hj_nes : j ≠ s.1 := fun heq => hy_nps (by rw [← hj_eq, heq])
  have hj_nA : (⟨j, hj_ltL⟩ : Fin L) ∉ A := fun hA => by
    have hadj := (Finset.mem_filter.mp hA).2
    rw [hj_eq] at hadj
    exact hnby hadj
  have hj_B : (⟨j, hj_ltL⟩ : Fin L) ∈ B := by
    rcases hABs_univ ⟨j, hj_ltL⟩ with hA | hB | hs
    · exact (hj_nA hA).elim
    · exact hB
    · exact (hj_nes (congrArg Fin.val hs)).elim
  have hj_lt_σ : j < secondSmallestDegree G := by
    have := hB_lt_σ ⟨j, hj_ltL⟩ hj_B
    exact this
  have hnwy : ¬ G.Adj w y := fun hwy => by
    have hwm := hj_eq.symm ▸ hwy
    rcases hm_pin hj_le hwm with heq | heq
    · omega
    · omega
  have hw_Rb : w ∈ R_b := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_b, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hbw.symm rfl
    · exact hnwb hadj
  have hy_nbr_sub : G.neighborFinset y ⊆ (R_b.erase y).erase w := by
    intro u hu
    have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp hu
    have huw_ne : u ≠ w := fun heq => hnwy (heq ▸ hyu.symm)
    have huy_ne : u ≠ y := (G.ne_of_adj hyu).symm
    have htri : G.dist b y ≤ G.dist b u + G.dist u y := h.dist_triangle
    have huy_le1 : G.dist u y ≤ 1 := SimpleGraph.dist_le (Walk.cons hyu.symm .nil)
    have hbu_ge2 : 2 ≤ G.dist b u := by omega
    have hub : u ≠ b := fun heq => by rw [heq, SimpleGraph.dist_self] at hbu_ge2; omega
    have hnbu : ¬ G.Adj b u := fun hadj => by
      have hle1 : G.dist b u ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    refine Finset.mem_erase.mpr ⟨huw_ne, Finset.mem_erase.mpr ⟨huy_ne,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    simp only [N_cl_b, Finset.mem_insert, G.mem_neighborFinset]
    rintro (rfl | hadj)
    · exact hub rfl
    · exact hnbu hadj
  have hy_sig : secondSmallestDegree G ≤ G.degree y := hlt_le1 y hyw
  have hy_nbr_eq : G.neighborFinset y = (R_b.erase y).erase w := by
    refine Finset.eq_of_subset_of_card_le hy_nbr_sub ?_
    have he1 := Finset.card_erase_add_one hy_Rb
    have he2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyw.symm, hw_Rb⟩ : w ∈ R_b.erase y)
    rw [G.card_neighborFinset_eq_degree]
    omega
  have hps_Rb : p.getVert s.1 ∈ R_b := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [N_cl_b, Finset.mem_insert, G.mem_neighborFinset]
    rintro (heq | hadj)
    · exact hps_nb heq
    · exact hnbs hadj
  have hps_nw : p.getVert s.1 ≠ w := fun heq => hw_nmem (heq ▸ p.getVert_mem_support s.1)
  have hps_er : p.getVert s.1 ∈ (R_b.erase y).erase w :=
    Finset.mem_erase.mpr ⟨hps_nw, Finset.mem_erase.mpr ⟨hy_nps.symm, hps_Rb⟩⟩
  rw [← hy_nbr_eq, G.mem_neighborFinset] at hps_er
  have hy_ps_adj : G.Adj (p.getVert s.1) y := hps_er.symm
  obtain ⟨Q', hQ'_path, hQ'_len, hQ'_perm, hQ'_left, _⟩ :=
    posa_rot_end p hp_path (by rw [hp_len]; omega : s.1 - 1 < p.length) hbpsm1
  have hQ'_end : p.getVert ((s.1 - 1) + 1) = p.getVert s.1 := by
    rw [show (s.1 - 1) + 1 = s.1 by omega]
  have hw_nQ' : w ∉ Q'.support := fun hm => hw_nmem (hQ'_perm.subset hm)
  have hx₁_Q' : x₁ ∈ Q'.support := by
    rw [← hm₁_eq]
    exact hQ'_perm.symm.subset (p.getVert_mem_support m₁)
  have h1_rot' : G.Adj (p.getVert ((s.1 - 1) + 1)) (Q'.getVert j) := by
    rw [hQ'_left j (by omega), hQ'_end, hj_eq]; exact hy_ps_adj
  have h2_rot' : G.Adj a (Q'.getVert (j + 1)) := by
    rw [hQ'_left (j + 1) (by omega)]; exact (Finset.mem_filter.mp hj_B).2
  obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
    exists_longer_path_of_cycle_cross Q' hQ'_path hw_nQ' hx₁_Q' hwx₁
      (by rw [hQ'_len, hp_len]; exact hj_ltL) h1_rot' h2_rot'
  have hle := hmax_L a' b' q' hq'_path
  omega

theorem conjecture189_of_card_le_two_sigma_add_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard : Fintype.card α ≤ 2 * secondSmallestDegree G + 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hle2 : Fintype.card α ≤ 2 * secondSmallestDegree G + 2
  · exact conjecture189_of_card_le_two_sigma_add_two G h hσ hle2
  · have hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 3 := by omega
    by_cases hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected
    · exact conjecture189_of_cutVertex G h hσ hcut
    · push Not at hcut
      have hσ_pos : 0 < secondSmallestDegree G := secondSmallestDegree_pos_of_connected G h
      have hcard3 : 3 ≤ Fintype.card α := by omega
      have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
        fun v => two_le_degree_of_two_connected G h hcard3 hcut v
      have h2_le_σ : 2 ≤ secondSmallestDegree G :=
        two_le_sigma_of_min_degree_ge_two G hmin2
      by_contra hnoham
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
      have hL_ge : 2 * secondSmallestDegree G ≤ L :=
        longestPath_length_ge_two_sigma G h hcard3 hcut hnoham L hLgood hmax_L
      obtain ⟨a₀, b₀, p₀, hp₀_path, hp₀_len⟩ := hLgood
      have hex_miss₀ : ∃ w : α, w ∉ p₀.support := by
        by_contra hnone
        push Not at hnone
        exact hnoham ⟨a₀, b₀, p₀, Walk.IsPath.isHamiltonian_of_mem hp₀_path hnone⟩
      obtain ⟨w₀, hw₀_nmem⟩ := hex_miss₀
      have hp₀_card : p₀.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp₀_path.support_nodup, Walk.length_support, hp₀_len]
      have hw₀_ns : w₀ ∉ p₀.support.toFinset := by simpa using hw₀_nmem
      have hcard_ins := Finset.card_le_card (Finset.subset_univ (insert w₀ p₀.support.toFinset))
      rw [Finset.card_insert_of_notMem hw₀_ns, hp₀_card, Finset.card_univ] at hcard_ins
      by_cases hL_2sig : L = 2 * secondSmallestDegree G
      · by_cases hex_good : ∃ a b : α, ∃ p : G.Walk a b,
            p.IsPath ∧ p.length = L ∧
            secondSmallestDegree G ≤ G.degree a ∧ secondSmallestDegree G ≤ G.degree b
        · obtain ⟨a, b, p, hp_path, hp_len, ha_sig, hb_sig⟩ := hex_good
          exact case_L_two_sigma_good G h hσ hcard_eq hmin2 h2_le_σ hL_2sig hmax_L
            p hp_path hp_len ha_sig hb_sig
        · by_cases hb₀_lt : G.degree b₀ < secondSmallestDegree G
          · exact case_L_two_sigma_bad G h hσ hcard_eq hcut hmin2 h2_le_σ hL_2sig hmax_L
              hex_good p₀ hp₀_path hp₀_len hb₀_lt
          · have ha₀_lt : G.degree a₀ < secondSmallestDegree G := by
              by_contra ha₀_ge
              exact hex_good ⟨a₀, b₀, p₀, hp₀_path, hp₀_len, by omega, by omega⟩
            exact case_L_two_sigma_bad G h hσ hcard_eq hcut hmin2 h2_le_σ hL_2sig hmax_L
              hex_good p₀.reverse hp₀_path.reverse (by simp [hp₀_len]) ha₀_lt
      · have hL_2sig1 : L = 2 * secondSmallestDegree G + 1 := by omega
        have huniv_eq : insert w₀ p₀.support.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_insert_of_notMem hw₀_ns, hp₀_card, Finset.card_univ, hL_2sig1, hcard_eq])
        have hw₀_deg_lt : G.degree w₀ < secondSmallestDegree G := by
          by_contra hw_ge
          push Not at hw_ge
          have hmax_p : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ p₀.length := by
            intro a' b' q hq_path
            rw [hp₀_len]
            exact hmax_L a' b' q hq_path
          obtain ⟨z, hz_nmem, hwz⟩ :=
            exists_adj_outside_of_longestPath_of_degree_ge G h hσ p₀ hp₀_path hmax_p hw₀_nmem hw_ge
          have hz_univ : z ∈ insert w₀ p₀.support.toFinset := by
            rw [huniv_eq]; exact Finset.mem_univ z
          rw [Finset.mem_insert, List.mem_toFinset] at hz_univ
          rcases hz_univ with rfl | hmem
          · exact (G.ne_of_adj hwz) rfl
          · exact hz_nmem hmem
        have hlt_le1 : ∀ v : α, v ≠ w₀ → secondSmallestDegree G ≤ G.degree v := by
          intro v hvw
          by_contra hv_lt
          have hlt1 : (Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G).card ≤ 1 :=
            card_degree_lt_sigma_le_one G
          have hv_mem : v ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hw_mem : w₀ ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_deg_lt⟩
          have hsub2 : ({v, w₀} : Finset α) ⊆
              Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub2
          rw [Finset.card_pair hvw] at hc
          omega
        let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b₀ (p₀.getVert k.1)
        let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a₀ (p₀.getVert (k.1 + 1))
        obtain ⟨hA_eq_deg, hB_eq_deg, hAB_disj⟩ :=
          cycle_cross_partition G h hmax_L p₀ hp₀_path hp₀_len hw₀_nmem
        change A.card = G.degree b₀ at hA_eq_deg
        change B.card = G.degree a₀ at hB_eq_deg
        change Disjoint A B at hAB_disj
        have ha₀w : a₀ ≠ w₀ := fun heq => hw₀_nmem (heq ▸ p₀.start_mem_support)
        have hb₀w : b₀ ≠ w₀ := fun heq => hw₀_nmem (heq ▸ p₀.end_mem_support)
        have ha₀_sig : secondSmallestDegree G ≤ G.degree a₀ := hlt_le1 a₀ ha₀w
        have hb₀_sig : secondSmallestDegree G ≤ G.degree b₀ := hlt_le1 b₀ hb₀w
        have hAB_le : A.card + B.card ≤ L := by
          calc
            A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
            _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
            _ = L := by simp
        by_cases hB_full : B.card = secondSmallestDegree G + 1
        · exact case_L_two_sigma_add_one_subA G h hσ hcard_eq hmin2 hL_2sig1 hmax_L
            p₀ hp₀_path hp₀_len hw₀_nmem huniv_eq hlt_le1 hB_full
        · by_cases hA_full : A.card = secondSmallestDegree G + 1
          · have hp_rev_len : p₀.reverse.length = L := by simp [hp₀_len]
            have hw₀_nrev : w₀ ∉ p₀.reverse.support := by simpa using hw₀_nmem
            have huniv_rev : insert w₀ p₀.reverse.support.toFinset = Finset.univ := by
              simpa using huniv_eq
            obtain ⟨_, hBrev_eq, _⟩ :=
              cycle_cross_partition G h hmax_L p₀.reverse hp₀_path.reverse hp_rev_len hw₀_nrev
            have hBrev_full : (Finset.univ.filter fun k : Fin L =>
                G.Adj b₀ (p₀.reverse.getVert (k.1 + 1))).card = secondSmallestDegree G + 1 := by
              omega
            exact case_L_two_sigma_add_one_subA G h hσ hcard_eq hmin2 hL_2sig1 hmax_L
              p₀.reverse hp₀_path.reverse hp_rev_len hw₀_nrev huniv_rev hlt_le1 hBrev_full
          · have hM_card : (Finset.univ \ (A ∪ B)).card = 1 := by
              let M : Finset (Fin L) := Finset.univ \ (A ∪ B)
              have hdisj : Disjoint (A ∪ B) M := disjoint_sdiff_self_right
              have hun : (A ∪ B) ∪ M = Finset.univ :=
                Finset.union_sdiff_of_subset (Finset.subset_univ _)
              have hfin : (Finset.univ : Finset (Fin L)).card = 2 * secondSmallestDegree G + 1 := by
                rw [Finset.card_univ, Fintype.card_fin, hL_2sig1]
              have hc := Finset.card_union_of_disjoint hdisj
              rw [hun, hfin, Finset.card_union_of_disjoint hAB_disj] at hc
              dsimp only [M] at hc
              omega
            exact case_L_two_sigma_add_one_subB G h hσ hcard_eq hmin2 h2_le_σ hL_2sig1 hmax_L
              p₀ hp₀_path hp₀_len hw₀_nmem huniv_eq hlt_le1 hM_card

end OrderTwoSigmaAddThree

end Wowii189
