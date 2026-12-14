module

public import Wowii189.CutVertexFull
public import Wowii189.DiamTwo
public import Wowii189.LongestPath
public import Wowii189.SmallOrder

/-!
# Order $2\sigma(G) + 2$ Resolution and Longest-Path Lower Bound for WOWII Conjecture 189

Proves two main results unconditionally on branch `feat/full-resolution`:
1. `longestPath_length_ge_two_sigma`: every $2$-connected non-traceable graph of order $\ge 3$
   satisfies $L \ge 2\sigma(G)$, where $L$ is the length of a longest path in $G$.
2. `conjecture189_of_card_le_two_sigma_add_two`: every nontrivial connected finite simple graph $G$
   satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and
   $|V(G)| \le 2\sigma(G) + 2$ admits a Hamiltonian path.

## Proof of $|V(G)| = 2\sigma(G) + 2$
1. Reduce to $2$-connected graphs with $|V(G)| = 2\sigma(G) + 2$ and $\sigma(G) \ge 2$.
2. Assuming $G$ has no Hamiltonian path, `longestPath_length_ge_two_sigma` gives $L \ge 2\sigma(G)$
   while non-traceability gives $L + 1 < 2\sigma(G) + 2$, forcing $L = 2\sigma(G)$ and a unique
   vertex $w \notin V(P)$.
3. Theorem B forces $\deg(w) < \sigma(G)$, so $\deg(a) = \deg(b) = \sigma(G)$ and the disjoint
   cycle-cross sets $A, B \subseteq \operatorname{Fin}(2\sigma(G))$ partition $\operatorname{Fin}(2\sigma(G))$.
4. Any neighbor $x = P(m)$ of $w$ satisfies $m - 1 \notin A$ (else rotating $P$ around $b \sim P(m - 1)$
   gives a path $a \leadsto w$ of length $L + 1$), so $m - 1 \in B$ and hence $N(w) \subseteq N(a)$.
5. Since $\deg(w) \ge 2$, $\operatorname{dist}(a, w) = 2$, so $w \in E_a$. Since
   $|V(G) \setminus N[a]| = \sigma(G) + 1 > |E_a|$, some $z \in V(G) \setminus N[a]$ has
   $\operatorname{dist}(a, z) \ge 3$ and hence $\deg(z) \ge \sigma(G)$ and
   $N(z) \subseteq (V(G) \setminus N[a]) \setminus \{z\}$, forcing $z \sim w$ and therefore
   $a \sim z$, contradicting $z \notin N[a]$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section OrderTwoSigmaAddTwo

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

theorem longestPath_length_ge_two_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hcard3 : 3 ≤ Fintype.card α)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hnoham : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∀ L : ℕ, (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L) →
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) →
      2 * secondSmallestDegree G ≤ L := by
  classical
  intro L hLgood hmax_L
  have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
    fun v => two_le_degree_of_two_connected G h hcard3 h2conn v
  have h2_le_σ : 2 ≤ secondSmallestDegree G :=
    two_le_sigma_of_min_degree_ge_two G hmin2
  have h1leL : 1 ≤ L := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    obtain ⟨v₁, hv₀₁⟩ := h.preconnected.exists_adj_of_nontrivial v₀
    exact hmax_L v₀ v₁ (Walk.cons hv₀₁ .nil)
      (Walk.IsPath.mk' (by simp [G.ne_of_adj hv₀₁]))
  have hmissing : ∀ {a b : α} (p : G.Walk a b), p.IsPath → p.length = L →
      ∃ w : α, w ∉ p.support := by
    intro a b p hp_path _
    by_contra hnone
    push Not at hnone
    exact hnoham ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hnone⟩
  by_cases hex_good : ∃ a b : α, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = L ∧
      secondSmallestDegree G ≤ G.degree a ∧ secondSmallestDegree G ≤ G.degree b
  · obtain ⟨a, b, p, hp_path, hp_len, ha_sig, hb_sig⟩ := hex_good
    obtain ⟨w, hw_nmem⟩ := hmissing p hp_path hp_len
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
    have hdeg_A : secondSmallestDegree G ≤ A.card := by
      calc
        secondSmallestDegree G ≤ G.degree b := hb_sig
        _ = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
        _ ≤ A.card := Finset.card_image_le
    have hdeg_B : secondSmallestDegree G ≤ B.card := by
      calc
        secondSmallestDegree G ≤ G.degree a := ha_sig
        _ = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
        _ ≤ B.card := Finset.card_image_le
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
    calc
      2 * secondSmallestDegree G ≤ A.card + B.card := by omega
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  · have hcontra : ∀ {a b : α} (p : G.Walk a b),
        p.IsPath → p.length = L → G.degree b < secondSmallestDegree G →
        2 * secondSmallestDegree G ≤ L := by
      intro a b p hp_path hp_len hb_lt
      obtain ⟨w₁, hw₁_nmem⟩ := hmissing p hp_path hp_len
      have hw₁_neb : w₁ ≠ b := fun heq => hw₁_nmem (heq ▸ p.end_mem_support)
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
      have hp_card : p.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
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
      have ha_le_L : secondSmallestDegree G ≤ L := by
        have hsub : G.neighborFinset a ⊆ p.support.toFinset.erase a := by
          intro z hz
          have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, List.mem_toFinset.mpr (ha_nbr_supp z hz)⟩
        have hc := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support), hp_card] at hc
        omega
      have h2_le_L : 2 ≤ L := by omega
      have hno_ab : ¬ G.Adj a b := by
        intro hab
        obtain ⟨q_wa⟩ := h.preconnected w₁ a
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
          exact hwalk q_wa hw₁_nmem p.start_mem_support
        obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
        obtain ⟨j, hj_len, hj_get⟩ := List.mem_iff_getElem.mp hx_mem
        have hj_le : j ≤ L := by have := p.length_support; omega
        have hux' : G.Adj u (p.getVert j) := by
          rwa [← hj_get, Walk.support_getElem_eq_getVert] at hux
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
      obtain ⟨P_pre, hadj_yb, p₂, hPre_len, hp₂_len, hsupp_split⟩ :=
        walk_split_at p (L - 1) (by rw [hp_len]; omega)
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
        exact hex_good ⟨a, z, q_az, hPre_path.concat hz_nPre hyz, hq_az_len, ha_sig, hz_sig⟩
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
      have hy_sub : (G.neighborFinset y).erase b ⊆
          A'.image fun k : Fin (L - 1) => P_pre.getVert k.1 := by
        intro z hz
        have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_erase.mp hz).2
        obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hy_nbr_Pre z hz)
        have hm_le : m ≤ L - 1 := by have := P_pre.length_support; omega
        have hm_ne : m ≠ L - 1 := by
          rintro rfl
          have hzy : z = y := by
            have hget_end : P_pre.getVert (L - 1) = y := by
              have hgl := P_pre.getVert_length
              rwa [hPre_len] at hgl
            rw [← hget, Walk.support_getElem_eq_getVert, hget_end]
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
      have hdeg_B' : secondSmallestDegree G ≤ B'.card := by
        calc
          secondSmallestDegree G ≤ G.degree a := ha_sig
          _ = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
          _ ≤ (B'.image fun k : Fin (L - 1) => P_pre.getVert (k.1 + 1)).card :=
            Finset.card_le_card ha_sub'
          _ ≤ B'.card := Finset.card_image_le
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
        exact hex_good ⟨a', b', q', hq'_path, hq'_lenL, ha'_sig, hb'_sig⟩
      have hAB'_le : A'.card + B'.card ≤ L - 1 := by
        calc
          A'.card + B'.card = (A' ∪ B').card := (Finset.card_union_of_disjoint hAB'_disj).symm
          _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
          _ = L - 1 := by simp
      omega
    obtain ⟨a₀, b₀, p₀, hp₀_path, hp₀_len⟩ := hLgood
    by_cases hb₀_lt : G.degree b₀ < secondSmallestDegree G
    · exact hcontra p₀ hp₀_path hp₀_len hb₀_lt
    · have ha₀_lt : G.degree a₀ < secondSmallestDegree G := by
        by_contra ha₀_ge
        exact hex_good ⟨a₀, b₀, p₀, hp₀_path, hp₀_len, by omega, by omega⟩
      exact hcontra p₀.reverse hp₀_path.reverse (by simp [hp₀_len]) ha₀_lt

theorem conjecture189_of_card_le_two_sigma_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcard : Fintype.card α ≤ 2 * secondSmallestDegree G + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hle1 : Fintype.card α ≤ 2 * secondSmallestDegree G + 1
  · exact conjecture189_of_card_le_two_sigma_add_one G h hσ hle1
  · have hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 2 := by omega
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
      obtain ⟨a, b, p, hp_path, hp_len⟩ := hLgood
      have hex_miss : ∃ w : α, w ∉ p.support := by
        by_contra hnone
        push Not at hnone
        exact hnoham ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hnone⟩
      obtain ⟨w, hw_nmem⟩ := hex_miss
      have hp_card : p.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
      have hw_ns : w ∉ p.support.toFinset := by simpa using hw_nmem
      have hcard_ins := Finset.card_le_card (Finset.subset_univ (insert w p.support.toFinset))
      rw [Finset.card_insert_of_notMem hw_ns, hp_card, Finset.card_univ] at hcard_ins
      have hL_eq : L = 2 * secondSmallestDegree G := by omega
      have huniv_eq : insert w p.support.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_insert_of_notMem hw_ns, hp_card, Finset.card_univ, hL_eq, hcard_eq])
      have hw_deg_lt : G.degree w < secondSmallestDegree G := by
        by_contra hw_ge
        push Not at hw_ge
        have hmax_p : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ p.length := by
          intro a' b' q hq_path
          rw [hp_len]
          exact hmax_L a' b' q hq_path
        obtain ⟨z, hz_nmem, hwz⟩ :=
          exists_adj_outside_of_longestPath_of_degree_ge G h hσ p hp_path hmax_p hw_nmem hw_ge
        have hz_univ : z ∈ insert w p.support.toFinset := by
          rw [huniv_eq]; exact Finset.mem_univ z
        rw [Finset.mem_insert, List.mem_toFinset] at hz_univ
        rcases hz_univ with rfl | hmem
        · exact (G.ne_of_adj hwz) rfl
        · exact hz_nmem hmem
      have hlt_le1 : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v := by
        intro v hvw
        by_contra hv_lt
        have hlt1 : (Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G).card ≤ 1 :=
          card_degree_lt_sigma_le_one G
        have hv_mem : v ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hw_mem : w ∈ Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg_lt⟩
        have hsub2 : ({v, w} : Finset α) ⊆
            Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hvw] at hc
        omega
      have haw : a ≠ w := fun heq => hw_nmem (heq ▸ p.start_mem_support)
      have hbw : b ≠ w := fun heq => hw_nmem (heq ▸ p.end_mem_support)
      have ha_sig : secondSmallestDegree G ≤ G.degree a := hlt_le1 a haw
      have hb_sig : secondSmallestDegree G ≤ G.degree b := hlt_le1 b hbw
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
          G.degree b = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
          _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
          _ ≤ A.card := Finset.card_image_le
      have hdeg_B : G.degree a ≤ B.card := by
        calc
          G.degree a = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
          _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
          _ ≤ B.card := Finset.card_image_le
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
      have hAB_le : A.card + B.card ≤ L := by
        calc
          A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
          _ = L := by simp
      have hA_eq : A.card = secondSmallestDegree G := by omega
      have hB_eq : B.card = secondSmallestDegree G := by omega
      have hdeg_a_eq : G.degree a = secondSmallestDegree G := by omega
      have hAB_univ : A ∪ B = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin]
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
      have hw_nbr_ne : (G.neighborFinset w).Nonempty := by
        rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
        have := hmin2 w
        omega
      obtain ⟨x₀, hx₀_nbr⟩ := hw_nbr_ne
      have hwx₀ : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp hx₀_nbr
      have hax₀ : G.Adj a x₀ := hw_nbr_adj_a x₀ hwx₀
      have hnaw : ¬ G.Adj a w := by
        intro haw_adj
        have hq_path : (Walk.cons haw_adj.symm p).IsPath :=
          Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
        have hle := hmax_L w b (Walk.cons haw_adj.symm p) hq_path
        simp [hp_len] at hle
      have hdist_aw : G.dist a w = 2 := by
        have hle2 : G.dist a w ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hax₀ (Walk.cons hwx₀.symm .nil))
        have hpos : 0 < G.dist a w := h.pos_dist_of_ne haw
        have hne1 : G.dist a w ≠ 1 := by
          simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hnaw
        omega
      let E_a : Finset α := Finset.univ.filter fun v : α => v ≠ a ∧ Even (G.dist a v)
      have hEa_le : E_a.card ≤ secondSmallestDegree G := card_pos_even_dist_le_sigma G hσ a
      let N_cl_a : Finset α := insert a (G.neighborFinset a)
      let R : Finset α := Finset.univ \ N_cl_a
      have ha_nmem : a ∉ G.neighborFinset a := by
        simp [G.mem_neighborFinset]
      have hNcl_card : N_cl_a.card = secondSmallestDegree G + 1 := by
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
      have hz_odd : ¬ Even (G.dist a z) := fun hev => hz_nEa (by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hev⟩)
      have hz_d3 : 3 ≤ G.dist a z := by
        have hpos : 0 < G.dist a z := h.pos_dist_of_ne hza.symm
        have hne1 : G.dist a z ≠ 1 := by
          simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
          exact hnaz
        have hne2 : G.dist a z ≠ 2 := fun h2 => hz_odd (h2 ▸ ⟨1, rfl⟩)
        omega
      have hzw : z ≠ w := by
        intro heq
        rw [heq] at hz_d3
        omega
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

end OrderTwoSigmaAddTwo

end Wowii189
