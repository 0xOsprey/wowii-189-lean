module

public import Wowii189.CutVertex

/-!
# Traceability of Cut-Vertex Graphs with Minimum Degree $\ge \sigma(G)$

Proves Theorem 3 (`conjecture189_of_cutVertex_of_minDegree_ge`):
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$, admitting a cut-vertex $c$,
and having $\delta(G) \ge \sigma(G)$ admits a Hamiltonian path.

Combined with Theorem 1 (`cut_vertex_at_most_two_components`), deleting $c$ produces
exactly two connected components $S_1, S_2$, each of size $\le 2\sigma(G)$. Each side
admits a Hamiltonian path starting at $c$ (via Pósa-style path extension when
$|S_i| < 2\sigma(G)$ and explicit bipartite alternation $K_{\sigma,\sigma}$ when
$|S_i| = 2\sigma(G)$), which glue at $c$ into a global Hamiltonian path.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section CutVertexTraceable

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma card_filter_add_card_filter_not' (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  simpa using Finset.card_filter_add_card_filter_not (s := s) (p := p)

private lemma two_components_structure [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hmin : ∀ v : α, secondSmallestDegree G ≤ G.degree v)
    {c : α} (hc : ¬ (G.induce {v : α | v ≠ c}).Connected) :
    ∃ (C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent),
      C₁ ≠ C₂ ∧
      (∀ w : α, w = c ∨ w ∈ compVerts G c C₁ ∨ w ∈ compVerts G c C₂) ∧
      (compVerts G c C₁).card ≤ 2 * secondSmallestDegree G ∧
      (compVerts G c C₂).card ≤ 2 * secondSmallestDegree G ∧
      ((compVerts G c C₁).card = 2 * secondSmallestDegree G →
        ((compVerts G c C₁).filter fun w => Even (G.dist c w)).card = secondSmallestDegree G ∧
        ((compVerts G c C₁).filter fun w => ¬ Even (G.dist c w)).card = secondSmallestDegree G ∧
        ((compVerts G c C₂).filter fun w => Even (G.dist c w)).card = 0 ∧
        (compVerts G c C₂).card = secondSmallestDegree G) := by
  classical
  let H := G.induce {v : α | v ≠ c}
  have hne_sub : Nonempty {v : α // v ≠ c} := by
    obtain ⟨y, hy⟩ := exists_ne c
    exact ⟨⟨y, hy⟩⟩
  have hnot_pre : ¬ H.Preconnected := fun hpre => hc ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨x₁, x₂, hnr⟩ := hnot_pre
  let C₁ := H.connectedComponentMk x₁
  let C₂ := H.connectedComponentMk x₂
  have h₁₂ : C₁ ≠ C₂ := fun heq => hnr (ConnectedComponent.eq.mp heq)
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let S₂ := compVerts G c C₂
  let E₁ := S₁.filter fun w => Even (G.dist c w)
  let E₂ := S₂.filter fun w => Even (G.dist c w)
  let O₁ := S₁.filter fun w => ¬ Even (G.dist c w)
  let O₂ := S₂.filter fun w => ¬ Even (G.dist c w)
  have hcover : ∀ w : α, w = c ∨ w ∈ S₁ ∨ w ∈ S₂ := by
    intro w
    by_cases hwc : w = c
    · exact Or.inl hwc
    · right
      rcases cut_vertex_at_most_two_components G h hσ c x₁ x₂ ⟨w, hwc⟩ with h12 | h1w | h2w
      · exact False.elim (h₁₂ h12)
      · left; exact mem_compVerts_iff.mpr ⟨hwc, h1w.symm⟩
      · right; exact mem_compVerts_iff.mpr ⟨hwc, h2w.symm⟩
  have hS_disj : Disjoint S₁ S₂ := compVerts_disjoint h₁₂
  have hE_disj : Disjoint E₁ E₂ := Finset.disjoint_filter_filter hS_disj
  have hE_sub : E₁ ∪ E₂ ⊆ Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₁).1).1
      · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₂).1).1
    · rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact (Finset.mem_filter.mp hw₁).2
      · exact (Finset.mem_filter.mp hw₂).2
  have hE_card : E₁.card + E₂.card ≤ σ := by
    calc
      E₁.card + E₂.card = (E₁ ∪ E₂).card := (Finset.card_union_of_disjoint hE_disj).symm
      _ ≤ (Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w)).card := Finset.card_le_card hE_sub
      _ ≤ σ := card_pos_even_dist_le_sigma G hσ c
  obtain ⟨y₁, hy₁C, hadj₁⟩ := exists_adj_cut_of_component h c C₁
  obtain ⟨y₂, hy₂C, hadj₂⟩ := exists_adj_cut_of_component h c C₂
  have hdist_y₁c : G.dist y₁.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj₁.symm
  have hdist_y₂c : G.dist y₂.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj₂.symm
  have hO₁_sub : O₁ ⊆ Finset.univ.filter fun w => w ≠ y₂.1 ∧ Even (G.dist y₂.1 w) := by
    intro w hw
    have hw_m := Finset.mem_filter.mp hw
    have hy₂S : y₂.1 ∈ S₂ := mem_compVerts_iff.mpr ⟨y₂.2, hy₂C⟩
    obtain ⟨_, hw', hnr'⟩ := not_reachable_of_ne_compVerts h₁₂.symm hy₂S hw_m.1
    have hwy : w ≠ y₂.1 := by rintro rfl; exact hnr' (.refl _)
    have hdist : G.dist y₂.1 w = 1 + G.dist c w := by
      rw [dist_eq_add_of_not_reachable_induce_compl h y₂.2 hw' hnr', hdist_y₂c]
    have hev : Even (G.dist y₂.1 w) := by
      rw [hdist, add_comm]
      exact (Nat.not_even_iff_odd.mp hw_m.2).add_one
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hev⟩
  have hO₂_sub : O₂ ⊆ Finset.univ.filter fun w => w ≠ y₁.1 ∧ Even (G.dist y₁.1 w) := by
    intro w hw
    have hw_m := Finset.mem_filter.mp hw
    have hy₁S : y₁.1 ∈ S₁ := mem_compVerts_iff.mpr ⟨y₁.2, hy₁C⟩
    obtain ⟨_, hw', hnr'⟩ := not_reachable_of_ne_compVerts h₁₂ hy₁S hw_m.1
    have hwy : w ≠ y₁.1 := by rintro rfl; exact hnr' (.refl _)
    have hdist : G.dist y₁.1 w = 1 + G.dist c w := by
      rw [dist_eq_add_of_not_reachable_induce_compl h y₁.2 hw' hnr', hdist_y₁c]
    have hev : Even (G.dist y₁.1 w) := by
      rw [hdist, add_comm]
      exact (Nat.not_even_iff_odd.mp hw_m.2).add_one
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hev⟩
  have hO₁_card : O₁.card ≤ σ := le_trans (Finset.card_le_card hO₁_sub) (card_pos_even_dist_le_sigma G hσ y₂.1)
  have hO₂_card : O₂.card ≤ σ := le_trans (Finset.card_le_card hO₂_sub) (card_pos_even_dist_le_sigma G hσ y₁.1)
  have hS₁_split : E₁.card + O₁.card = S₁.card := card_filter_add_card_filter_not' S₁ _
  have hS₂_split : E₂.card + O₂.card = S₂.card := card_filter_add_card_filter_not' S₂ _
  have hS₂_ge : σ ≤ S₂.card := card_compVerts_ge_sigma G fun v _ => hmin v
  refine ⟨C₁, C₂, h₁₂, hcover, ?_, ?_, fun hS₁_eq => ?_⟩
  · change S₁.card ≤ 2 * σ; omega
  · change S₂.card ≤ 2 * σ; omega
  · change E₁.card = σ ∧ O₁.card = σ ∧ E₂.card = 0 ∧ S₂.card = σ
    have hE₂_zero : E₂.card = 0 := by
      change S₁.card = 2 * σ at hS₁_eq
      omega
    have hE₁_eq : E₁.card = σ := by
      change S₁.card = 2 * σ at hS₁_eq
      omega
    have hO₁_eq : O₁.card = σ := by
      change S₁.card = 2 * σ at hS₁_eq
      omega
    have hS₂_eq : S₂.card = σ := by omega
    exact ⟨hE₁_eq, hO₁_eq, hE₂_zero, hS₂_eq⟩

private lemma compVerts_closed {G : SimpleGraph α} {c : α}
    (C : (G.induce {v : α | v ≠ c}).ConnectedComponent)
    {v w : α} (hv : v ∈ compVerts G c C) (hadj : G.Adj v w) :
    w = c ∨ w ∈ compVerts G c C := by
  by_cases hwc : w = c
  · exact Or.inl hwc
  · right
    obtain ⟨hvc, hCv⟩ := mem_compVerts_iff.mp hv
    refine mem_compVerts_iff.mpr ⟨hwc, ?_⟩
    rw [← hCv]
    exact ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (G.induce {x : α | x ≠ c}).Adj ⟨v, hvc⟩ ⟨w, hwc⟩ from hadj)).symm

omit [Fintype α] [DecidableEq α] in
private lemma getVert_injOn_of_isPath {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

omit [Fintype α] [DecidableEq α] in
private lemma walk_rotate_contradiction {G : SimpleGraph α} {c v_end u : α}
    (p : G.Walk c v_end) (hp_path : p.IsPath) (hu_nmem : u ∉ p.support)
    {L : ℕ} (hp_len : p.length = L)
    {x : α} (p₁ : G.Walk c x) (p₂ : G.Walk x v_end)
    (hp_split : p₁.append p₂ = p) (hp₁_len : p₁.length < L)
    (h1 : G.Adj v_end x) (h2 : G.Adj u (p.getVert (p₁.length + 1))) :
    ∃ q' : G.Walk c u, q'.IsPath ∧ q'.length = L + 1 ∧ q'.support.Perm (u :: p.support) := by
  cases p₂ with
  | nil =>
      have hlen_app := congr_arg Walk.length hp_split
      rw [Walk.length_append, Walk.length_nil, hp_len] at hlen_app
      omega
  | @cons _ y _ hxy q =>
      have hy_eq : y = p.getVert (p₁.length + 1) := by
        have h1step : p.getVert (p₁.length + 1) = (p₁.append (Walk.cons hxy q)).getVert (p₁.length + 1) := by
          rw [hp_split]
        rw [h1step, Walk.getVert_append]
        have hnot_lt : ¬ p₁.length + 1 < p₁.length := by omega
        simp [hnot_lt]
      rw [← hy_eq] at h2
      let rot : G.Walk x u := Walk.cons h1.symm (q.reverse.concat h2.symm)
      let q' : G.Walk c u := p₁.append rot
      have hq'_len : q'.length = L + 1 := by
        have hlen_app := congr_arg Walk.length hp_split
        rw [Walk.length_append, Walk.length_cons, hp_len] at hlen_app
        simp only [q', rot, Walk.length_append, Walk.length_cons, Walk.length_concat,
          Walk.length_reverse]
        omega
      have hsupp_p : p.support = p₁.support ++ q.support := by
        conv_lhs => rw [← hp_split]
        rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      have hsupp_q' : q'.support = p₁.support ++ (q.support.reverse ++ [u]) := by
        simp only [q', rot, Walk.support_append, Walk.support_cons, List.tail_cons,
          Walk.support_concat, Walk.support_reverse]
      have hperm : q'.support.Perm (u :: p.support) := by
        rw [hsupp_q', hsupp_p]
        have hperm1 : List.Perm (q.support.reverse ++ [u]) (u :: q.support) :=
          (List.perm_append_singleton u _).trans (List.Perm.cons u q.support.reverse_perm)
        exact (List.Perm.append_left p₁.support hperm1).trans List.perm_middle
      have hq'_nodup : q'.support.Nodup :=
        hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nmem, hp_path.support_nodup⟩)
      exact ⟨q', Walk.IsPath.mk' hq'_nodup, hq'_len, hperm⟩

private lemma exists_ham_path_from_root_of_card_lt_two_sigma
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α) (S : Finset α) (hcS : c ∉ S)
    (hS_adj : ∃ v ∈ S, G.Adj c v)
    (hS_closed : ∀ v ∈ S, ∀ w : α, G.Adj v w → w = c ∨ w ∈ S)
    (σ : ℕ) (hdeg : ∀ v ∈ S, σ ≤ G.degree v)
    (hcard : S.card < 2 * σ) :
    ∃ b ∈ S, ∃ p : G.Walk c b,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S) ∧ (∀ w ∈ S, w ∈ p.support) := by
  classical
  let Good : ℕ → Prop := fun k =>
    ∃ v : α, ∃ p : G.Walk c v, p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S) ∧ p.length = k
  let L := Nat.findGreatest Good (Fintype.card α)
  have hgood0 : Good 0 :=
    ⟨c, .nil, Walk.IsPath.nil, fun x hx => by simp at hx; simp [hx], rfl⟩
  have hgood1 : Good 1 := by
    obtain ⟨v, hvS, hcv⟩ := hS_adj
    refine ⟨v, Walk.cons hcv .nil, Walk.IsPath.mk' ?_, ?_, rfl⟩
    · simp [G.ne_of_adj hcv]
    · intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hvS]
  have h1le_card : 1 ≤ Fintype.card α := by
    obtain ⟨v, _, hcv⟩ := hS_adj
    have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨c, v, G.ne_of_adj hcv⟩
    omega
  have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
  have hLgood : Good L := Nat.findGreatest_spec (P := Good) (Nat.zero_le _) hgood0
  obtain ⟨v_end, p, hp_path, hp_supp, hp_len⟩ := hLgood
  have hv_end_nec : v_end ≠ c := by
    rintro rfl
    have h0 : p.getVert 0 = p.getVert p.length := by simp
    have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) le_rfl h0
    omega
  have hv_end_S : v_end ∈ S := by
    rcases hp_supp v_end p.end_mem_support with rfl | hvS
    · exact (hv_end_nec rfl).elim
    · exact hvS
  by_cases hall : ∀ w ∈ S, w ∈ p.support
  · exact ⟨v_end, hv_end_S, p, hp_path, hp_supp, hall⟩
  · push Not at hall
    obtain ⟨u, huS, hu_nmem⟩ := hall
    have no_ext : ∀ {b : α} (q : G.Walk c b),
        q.IsPath → (∀ x ∈ q.support, x = c ∨ x ∈ S) → q.length = L + 1 → False := by
      intro b q hq_path hq_supp hq_len
      have hlen_le : q.support.length ≤ Fintype.card α :=
        hq_path.support_nodup.length_le_card
      have hq_supp_len : q.support.length = q.length + 1 := Walk.length_support q
      have hL1_le : L + 1 ≤ Fintype.card α := by omega
      have hlt : L < L + 1 := Nat.lt_succ_self L
      exact Nat.findGreatest_is_greatest hlt hL1_le ⟨b, q, hq_path, hq_supp, hq_len⟩
    have hv_end_nbr_supp : ∀ w ∈ G.neighborFinset v_end, w ∈ p.support := by
      intro w hw
      by_contra hwn
      have hadj : G.Adj v_end w := (G.mem_neighborFinset v_end w).mp hw
      have hq_path : (p.concat hadj).IsPath := hp_path.concat hwn hadj
      have hq_supp : ∀ x ∈ (p.concat hadj).support, x = c ∨ x ∈ S := by
        intro x hx
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact hp_supp x hx
        · rw [hx]
          exact hS_closed v_end hv_end_S w hadj
      exact no_ext (p.concat hadj) hq_path hq_supp (by simp [hp_len])
    let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj v_end (p.getVert j.1)
    let B : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj u (p.getVert (j.1 + 1))
    have hv_end_sub : G.neighborFinset v_end ⊆ A.image fun j : Fin L => p.getVert j.1 := by
      intro w hw
      have hadj : G.Adj v_end w := (G.mem_neighborFinset v_end w).mp hw
      have hmem : w ∈ p.support := hv_end_nbr_supp w hw
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have hk_le : k ≤ p.length := by
        have := p.length_support
        omega
      have hk_ne : k ≠ p.length := by
        rintro rfl
        have hweq : w = v_end := by
          rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_length]
        exact (G.ne_of_adj hadj).symm hweq
      have hk_lt : k < L := by omega
      refine Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
      · exact (Walk.support_getElem_eq_getVert p hk).symm.trans hget
    have hσ_le_A : σ ≤ A.card := by
      calc
        σ ≤ G.degree v_end := hdeg v_end hv_end_S
        _ = (G.neighborFinset v_end).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ (A.image fun j : Fin L => p.getVert j.1).card := Finset.card_le_card hv_end_sub
        _ ≤ A.card := Finset.card_image_le
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      have h1 : G.Adj v_end (p.getVert j.1) := (Finset.mem_filter.mp hjA).2
      have h2 : G.Adj u (p.getVert (j.1 + 1)) := (Finset.mem_filter.mp hjB).2
      let x := p.getVert j.1
      have hx_mem : x ∈ p.support := p.getVert_mem_support j.1
      let p₁ := p.takeUntil x hx_mem
      let p₂ := p.dropUntil x hx_mem
      have hp₁_len : p₁.length = j.1 := by
        have hget1 : p.getVert p₁.length = p.getVert j.1 := p.getVert_length_takeUntil hx_mem
        exact getVert_injOn_of_isPath hp_path (p.length_takeUntil_le_length hx_mem)
          (by omega) hget1
      have hp_split : p₁.append p₂ = p := Walk.take_spec p hx_mem
      obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
        walk_rotate_contradiction p hp_path hu_nmem hp_len p₁ p₂ hp_split
          (by omega) h1 (by rw [hp₁_len]; exact h2)
      have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S := by
        intro z hz
        have hz' := hperm.subset hz
        rcases List.mem_cons.mp hz' with rfl | hzp
        · exact Or.inr huS
        · exact hp_supp z hzp
      exact no_ext q' hq'_path hq'_supp hq'_len
    -- Bound G.degree u using c, B.image, and (S \ p.support.toFinset).erase u
    let S_out := (S \ p.support.toFinset).erase u
    have hu_sub : G.neighborFinset u ⊆
        insert c ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out) := by
      intro w hw
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      rcases hS_closed u huS w hadj with rfl | hwS
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hwp : w ∈ p.support
        · apply Finset.mem_union.mpr; left
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hwp
          have hk_le : k ≤ p.length := by
            have := p.length_support
            omega
          have hk_ne0 : k ≠ 0 := by
            rintro rfl
            have hwc : w = c := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
            exact hcS (hwc ▸ hwS)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
          have hj_lt : j < L := by omega
          refine Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
          · exact (Walk.support_getElem_eq_getVert p hk).symm.trans hget
        · apply Finset.mem_union.mpr; right
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
            Finset.mem_sdiff.mpr ⟨hwS, by simpa using hwp⟩⟩
    have hp_supp_S_card : (p.support.toFinset ∩ S).card = L := by
      have hc_mem_p : c ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
      have hp_toFinset_card : p.support.toFinset.card = L + 1 := by
        rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
      have hinter_eq : p.support.toFinset ∩ S = p.support.toFinset.erase c := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hxp, hxS⟩
          exact ⟨fun hxc => hcS (hxc ▸ hxS), hxp⟩
        · rintro ⟨hxc, hxp⟩
          refine ⟨hxp, ?_⟩
          rcases hp_supp x hxp with rfl | hxS
          · exact (hxc rfl).elim
          · exact hxS
      rw [hinter_eq, Finset.card_erase_of_mem hc_mem_p, hp_toFinset_card]
      omega
    have hSout_card : S_out.card + L + 1 = S.card := by
      have hu_mem_diff : u ∈ S \ p.support.toFinset :=
        Finset.mem_sdiff.mpr ⟨huS, by simpa using hu_nmem⟩
      have h1 : S_out.card + 1 = (S \ p.support.toFinset).card :=
        Finset.card_erase_add_one hu_mem_diff
      have h2 : (S \ p.support.toFinset).card + (S ∩ p.support.toFinset).card = S.card :=
        Finset.card_sdiff_add_card_inter S p.support.toFinset
      rw [Finset.inter_comm] at h2
      omega
    have hσ_le_u : σ ≤ B.card + S_out.card + 1 := by
      calc
        σ ≤ G.degree u := hdeg u huS
        _ = (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ (insert c ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out)).card :=
          Finset.card_le_card hu_sub
        _ ≤ ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out).card + 1 := by
          have := Finset.card_insert_le c ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out)
          omega
        _ ≤ (B.image fun j : Fin L => p.getVert (j.1 + 1)).card + S_out.card + 1 := by
          have := Finset.card_union_le (B.image fun j : Fin L => p.getVert (j.1 + 1)) S_out
          omega
        _ ≤ B.card + S_out.card + 1 := by
          have := Finset.card_image_le (s := B) (f := fun j : Fin L => p.getVert (j.1 + 1))
          omega
    have hAB_card : A.card + B.card ≤ L := by
      calc
        A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
        _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := by simp
    omega

omit [Fintype α] [DecidableEq α] in
private lemma alternating_walk_aux {G : SimpleGraph α} :
    ∀ (lO lE : List α) (r : α),
      lO.length = lE.length →
      lO.Nodup → lE.Nodup →
      (∀ o ∈ lO, o ∉ lE) →
      r ∉ lO → r ∉ lE →
      (∀ o ∈ lO, G.Adj r o) →
      (∀ o ∈ lO, ∀ e ∈ lE, G.Adj o e) →
      lO ≠ [] →
        ∃ b ∈ lE, ∃ p : G.Walk r b,
          p.IsPath ∧ (∀ x ∈ p.support, x = r ∨ x ∈ lO ∨ x ∈ lE) ∧
          (∀ o ∈ lO, o ∈ p.support) ∧ (∀ e ∈ lE, e ∈ p.support)
  | [], [], _, _, _, _, _, _, _, _, _, hne => (hne rfl).elim
  | [], _ :: _, _, hlen, _, _, _, _, _, _, _, hne => (hne rfl).elim
  | _ :: _, [], _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | [o], [e], r, _, _, _, hdisj, hrO, hrE, hro, hoe, _ => by
      have hoO : o ∈ [o] := by simp
      have heE : e ∈ [e] := by simp
      have hadj1 : G.Adj r o := hro o hoO
      have hadj2 : G.Adj o e := hoe o hoO e heE
      refine ⟨e, heE, Walk.cons hadj1 (Walk.cons hadj2 .nil), Walk.IsPath.mk' ?_, ?_, ?_, ?_⟩
      · have hr_ne_o : r ≠ o := fun h => hrO (h ▸ hoO)
        have hr_ne_e : r ≠ e := fun h => hrE (h ▸ heE)
        have ho_ne_e : o ≠ e := fun h => hdisj o hoO (h ▸ heE)
        simp [hr_ne_o, hr_ne_e, ho_ne_e]
      · intro x hx
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        simp
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        simp
  | o :: o' :: os, e :: e' :: es, r, hlen, hnodO, hnodE, hdisj, hrO, hrE, hro, hoe, _ => by
      have ho_in : o ∈ o :: o' :: os := by simp
      have he_in : e ∈ e :: e' :: es := by simp
      have hadj1 : G.Adj r o := hro o ho_in
      have hadj2 : G.Adj o e := hoe o ho_in e he_in
      have hnodO' : (o' :: os).Nodup := (List.nodup_cons.mp hnodO).2
      have hnodE' : (e' :: es).Nodup := (List.nodup_cons.mp hnodE).2
      have hlen' : (o' :: os).length = (e' :: es).length := by simpa using hlen
      have hdisj' : ∀ x ∈ o' :: os, x ∉ e' :: es := fun x hx hxe =>
        hdisj x (List.mem_cons_of_mem o hx) (List.mem_cons_of_mem e hxe)
      have he_nO' : e ∉ o' :: os := fun heO => hdisj e (List.mem_cons_of_mem o heO) he_in
      have he_nE' : e ∉ e' :: es := (List.nodup_cons.mp hnodE).1
      have heo' : ∀ x ∈ o' :: os, G.Adj e x := fun x hx =>
        (hoe x (List.mem_cons_of_mem o hx) e he_in).symm
      have hoe' : ∀ x ∈ o' :: os, ∀ y ∈ e' :: es, G.Adj x y := fun x hx y hy =>
        hoe x (List.mem_cons_of_mem o hx) y (List.mem_cons_of_mem e hy)
      obtain ⟨b, hbE', p', hp'_path, hp'_supp, hp'_O, hp'_E⟩ :=
        alternating_walk_aux (o' :: os) (e' :: es) e hlen' hnodO' hnodE' hdisj'
          he_nO' he_nE' heo' hoe' (by simp)
      have hr_nmem_p' : r ∉ p'.support := by
        intro hrp
        rcases hp'_supp r hrp with hre | hrO' | hrE'
        · exact hrE (hre ▸ he_in)
        · exact hrO (List.mem_cons_of_mem o hrO')
        · exact hrE (List.mem_cons_of_mem e hrE')
      have ho_nmem_p' : o ∉ p'.support := by
        intro hop
        rcases hp'_supp o hop with hoe_eq | hoO' | hoE'
        · exact hdisj o ho_in (hoe_eq ▸ he_in)
        · exact (List.nodup_cons.mp hnodO).1 hoO'
        · exact hdisj o ho_in (List.mem_cons_of_mem e hoE')
      let p : G.Walk r b := Walk.cons hadj1 (Walk.cons hadj2 p')
      have hp_path : p.IsPath := by
        refine Walk.IsPath.mk' ?_
        simp only [p, Walk.support_cons, List.nodup_cons]
        have hr_ne_o : r ≠ o := fun h => hrO (h ▸ ho_in)
        exact ⟨fun h => by rcases List.mem_cons.mp h with rfl | h2; exact hr_ne_o rfl; exact hr_nmem_p' h2,
          ho_nmem_p', hp'_path.support_nodup⟩
      refine ⟨b, List.mem_cons_of_mem e hbE', p, hp_path, ?_, ?_, ?_⟩
      · intro x hx
        simp only [p, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hxp
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ho_in)
        · rcases hp'_supp x hxp with rfl | hxO' | hxE'
          · exact Or.inr (Or.inr he_in)
          · exact Or.inr (Or.inl (List.mem_cons_of_mem o hxO'))
          · exact Or.inr (Or.inr (List.mem_cons_of_mem e hxE'))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [p]
        · simp [p, hp'_O x hx']
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [p, p'.start_mem_support]
        · simp [p, hp'_E x hx']

omit [Fintype α] [DecidableEq α] in
private lemma dist_two_adj_mid {G : SimpleGraph α} (h : G.Connected)
    {c z : α} (hcz : G.dist c z = 2) :
    ∃ x : α, G.Adj c x ∧ G.Adj x z := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist c z
  have hp2 : p.length = 2 := hp.trans hcz
  cases p with
  | nil => simp at hp2
  | @cons _ x _ hcx q =>
      cases q with
      | nil => simp at hp2
      | @cons _ w _ hxw r =>
          cases r with
          | nil => exact ⟨x, hcx, hxw⟩
          | cons _ _ => simp at hp2

private lemma exists_ham_path_from_root_of_card_eq_two_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (_hmin : ∀ v : α, secondSmallestDegree G ≤ G.degree v)
    {c : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂)
    (hE₁ : ((compVerts G c C₁).filter fun w => Even (G.dist c w)).card = secondSmallestDegree G)
    (hO₁ : ((compVerts G c C₁).filter fun w => ¬ Even (G.dist c w)).card = secondSmallestDegree G)
    (hE₂ : ((compVerts G c C₂).filter fun w => Even (G.dist c w)).card = 0)
    (hS₂_card : (compVerts G c C₂).card = secondSmallestDegree G) :
    ∃ b ∈ compVerts G c C₁, ∃ p : G.Walk c b,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₁) ∧
      (∀ w ∈ compVerts G c C₁, w ∈ p.support) := by
  classical
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let S₂ := compVerts G c C₂
  let E₁ := S₁.filter fun w => Even (G.dist c w)
  let O₁ := S₁.filter fun w => ¬ Even (G.dist c w)
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  -- Every vertex in S₂ has G.dist c w = 1 (hence G.Adj c w)
  have hS₂_adj : ∀ w ∈ S₂, G.Adj c w := by
    intro w hw
    have hw_ne : w ≠ c := (mem_compVerts_iff.mp hw).1
    have hne_even : ¬ Even (G.dist c w) := by
      intro hev
      have hwE : w ∈ (compVerts G c C₂).filter fun u => Even (G.dist c u) :=
        Finset.mem_filter.mpr ⟨hw, hev⟩
      rw [Finset.card_eq_zero.mp hE₂] at hwE
      exact (Finset.notMem_empty w) hwE
    -- If G.dist c w ≥ 3, pick vertex at distance 2 on shortest path c → w, which stays in S₂ ∪ {c}
    by_contra hnadj
    have hd_pos : 0 < G.dist c w := h.pos_dist_of_ne hw_ne.symm
    have hd_ne1 : G.dist c w ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnadj
    have hd_ne2 : G.dist c w ≠ 2 := fun h2 => hne_even (h2 ▸ ⟨1, rfl⟩)
    have hd_ge3 : 3 ≤ G.dist c w := by omega
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist c w
    have hp_ge3 : 3 ≤ p.length := by omega
    cases p with
    | nil => simp at hp_ge3
    | @cons _ y₁ _ hcy₁ q₁ =>
        cases q₁ with
        | nil => simp at hp_ge3
        | @cons _ y₂ _ hy₁y₂ q₂ =>
            have hy₂_le2 : G.dist c y₂ ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hcy₁ (Walk.cons hy₁y₂ .nil))
            have hy₂_ge2 : 2 ≤ G.dist c y₂ := by
              have htri : G.dist c w ≤ G.dist c y₂ + G.dist y₂ w := h.dist_triangle
              have hle_q₂ : G.dist y₂ w ≤ q₂.length := SimpleGraph.dist_le q₂
              simp only [Walk.length_cons] at hp
              omega
            have hy₂_eq2 : G.dist c y₂ = 2 := by omega
            have hy₂_nec : y₂ ≠ c := by
              rintro rfl
              simp [SimpleGraph.dist_self] at hy₂_eq2
            have hc_nmem_q₂ : c ∉ q₂.support := by
              intro hcq₂
              let r := q₂.dropUntil c hcq₂
              have hr_le : G.dist c w ≤ r.length := SimpleGraph.dist_le r
              have hr_len : r.length ≤ q₂.length := Walk.length_dropUntil_le_length q₂ hcq₂
              simp only [Walk.length_cons] at hp
              omega
            have hy₂_reach_w : (G.induce {v : α | v ≠ c}).Reachable ⟨y₂, hy₂_nec⟩ ⟨w, hw_ne⟩ :=
              ⟨q₂.induce {v : α | v ≠ c} fun x hx hxc => hc_nmem_q₂ (hxc ▸ hx)⟩
            have hy₂_S₂ : y₂ ∈ S₂ := by
              obtain ⟨_, hCw⟩ := mem_compVerts_iff.mp hw
              exact mem_compVerts_iff.mpr ⟨hy₂_nec, (ConnectedComponent.eq.mpr hy₂_reach_w).trans hCw⟩
            have hy₂E : y₂ ∈ (compVerts G c C₂).filter fun u => Even (G.dist c u) :=
              Finset.mem_filter.mpr ⟨hy₂_S₂, hy₂_eq2 ▸ ⟨1, rfl⟩⟩
            rw [Finset.card_eq_zero.mp hE₂] at hy₂E
            exact (Finset.notMem_empty y₂) hy₂E
  -- Now for every o ∈ S₁ with G.Adj c o, NO vertex y ∈ S₁ \ {o} has Even (G.dist o y)
  have hS₁_no_even : ∀ o ∈ S₁, G.Adj c o → ∀ y ∈ S₁, y ≠ o → ¬ Even (G.dist o y) := by
    intro o hoS hco y hyS hyo hev_oy
    have ho_ne : o ≠ c := (mem_compVerts_iff.mp hoS).1
    have hS₂_sub : S₂ ⊆ Finset.univ.filter fun w => w ≠ o ∧ Even (G.dist o w) := by
      intro w hwS₂
      obtain ⟨_, hw_ne, hnr⟩ := not_reachable_of_ne_compVerts h₁₂ hoS hwS₂
      have hwo : w ≠ o := by rintro rfl; exact hnr (.refl _)
      have hdist_ow : G.dist o w = 2 := by
        rw [dist_eq_add_of_not_reachable_induce_compl h ho_ne hw_ne hnr,
          SimpleGraph.dist_eq_one_iff_adj.mpr hco.symm,
          SimpleGraph.dist_eq_one_iff_adj.mpr (hS₂_adj w hwS₂)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwo, hdist_ow ▸ ⟨1, rfl⟩⟩
    have hy_nmem : y ∉ S₂ := fun hy2 => Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hyS hy2
    have hsub : insert y S₂ ⊆ Finset.univ.filter fun w => w ≠ o ∧ Even (G.dist o w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyo, hev_oy⟩
      · exact hS₂_sub hw2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_nmem, hS₂_card] at hcard
    have hle := card_pos_even_dist_le_sigma G hσ o
    omega
  -- Every o ∈ S₁ with G.Adj c o is adjacent to all e ∈ E₁, and all other o' ∈ O₁
  have hO₁_is_adj : ∀ o ∈ O₁, G.Adj c o := by
    intro o hoO₁
    have hoS₁ := (Finset.mem_filter.mp hoO₁).1
    have hne_ev := (Finset.mem_filter.mp hoO₁).2
    by_contra hnadj
    have ho_ne : o ≠ c := (mem_compVerts_iff.mp hoS₁).1
    have hd_pos : 0 < G.dist c o := h.pos_dist_of_ne ho_ne.symm
    have hd_ne1 : G.dist c o ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnadj
    have hd_ne2 : G.dist c o ≠ 2 := fun h2 => hne_ev (h2 ▸ ⟨1, rfl⟩)
    have hd_ge3 : 3 ≤ G.dist c o := by omega
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist c o
    have hp_ge3 : 3 ≤ p.length := by omega
    cases p with
    | nil => simp at hp_ge3
    | @cons _ y₁ _ hcy₁ q₁ =>
        cases q₁ with
        | nil => simp at hp_ge3
        | @cons _ y₂ _ hy₁y₂ q₂ =>
            have hc_nmem_q₁ : c ∉ (Walk.cons hy₁y₂ q₂).support := by
              intro hcq₁
              let r := (Walk.cons hy₁y₂ q₂).dropUntil c hcq₁
              have hr_le : G.dist c o ≤ r.length := SimpleGraph.dist_le r
              have hr_len : r.length ≤ (Walk.cons hy₁y₂ q₂).length :=
                Walk.length_dropUntil_le_length _ hcq₁
              simp only [Walk.length_cons] at hp hr_len
              omega
            have hy₁_ne : y₁ ≠ c := (G.ne_of_adj hcy₁).symm
            have hy₁_reach : (G.induce {v : α | v ≠ c}).Reachable ⟨y₁, hy₁_ne⟩ ⟨o, ho_ne⟩ :=
              ⟨(Walk.cons hy₁y₂ q₂).induce {v : α | v ≠ c} fun x hx hxc => hc_nmem_q₁ (hxc ▸ hx)⟩
            have hy₁S₁ : y₁ ∈ S₁ := by
              obtain ⟨_, hCo⟩ := mem_compVerts_iff.mp hoS₁
              exact mem_compVerts_iff.mpr ⟨hy₁_ne, (ConnectedComponent.eq.mpr hy₁_reach).trans hCo⟩
            -- Now get vertex y₃ = q₂.getVert 1 at distance 3 from c and distance 2 from y₁?
            cases q₂ with
            | nil =>
                simp only [Walk.length_cons, Walk.length_nil] at hp_ge3
                omega
            | @cons _ y₃ _ hy₂y₃ q₃ =>
                have hc_nmem_q₂ : c ∉ q₃.support := fun hcq =>
                  hc_nmem_q₁ (List.mem_cons_of_mem y₁ (List.mem_cons_of_mem y₂ hcq))
                have hy₃_le3 : G.dist c y₃ ≤ 3 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hcy₁ (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ .nil)))
                have hy₃_ge3 : 3 ≤ G.dist c y₃ := by
                  have htri : G.dist c o ≤ G.dist c y₃ + G.dist y₃ o := h.dist_triangle
                  have hle_q₃ : G.dist y₃ o ≤ q₃.length := SimpleGraph.dist_le q₃
                  simp only [Walk.length_cons] at hp
                  omega
                have hy₃_eq3 : G.dist c y₃ = 3 := by omega
                have hy₃_ne : y₃ ≠ c := by rintro rfl; simp [SimpleGraph.dist_self] at hy₃_eq3
                have hy₃_reach : (G.induce {v : α | v ≠ c}).Reachable ⟨y₃, hy₃_ne⟩ ⟨o, ho_ne⟩ :=
                  ⟨q₃.induce {v : α | v ≠ c} fun x hx hxc => hc_nmem_q₂ (hxc ▸ hx)⟩
                have hy₃S₁ : y₃ ∈ S₁ := by
                  obtain ⟨_, hCo⟩ := mem_compVerts_iff.mp hoS₁
                  exact mem_compVerts_iff.mpr ⟨hy₃_ne, (ConnectedComponent.eq.mpr hy₃_reach).trans hCo⟩
                have hdy₁y₃_le2 : G.dist y₁ y₃ ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ .nil))
                have hdy₁y₃_ge2 : 2 ≤ G.dist y₁ y₃ := by
                  have htri : G.dist c y₃ ≤ G.dist c y₁ + G.dist y₁ y₃ := h.dist_triangle
                  have hdc1 : G.dist c y₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcy₁
                  omega
                have hdy₁y₃_eq2 : G.dist y₁ y₃ = 2 := by omega
                have hy₃_ne_y₁ : y₃ ≠ y₁ := by rintro rfl; simp [SimpleGraph.dist_self] at hdy₁y₃_eq2
                exact hS₁_no_even y₁ hy₁S₁ hcy₁ y₃ hy₃S₁ hy₃_ne_y₁ (hdy₁y₃_eq2 ▸ ⟨1, rfl⟩)
  -- Next: every e ∈ E₁ has G.dist c e = 2, and every o ∈ O₁ is adjacent to every e ∈ E₁
  have hE₁_dist2 : ∀ e ∈ E₁, G.dist c e = 2 := by
    intro e heE₁
    have heS₁ := (Finset.mem_filter.mp heE₁).1
    have hev := (Finset.mem_filter.mp heE₁).2
    have he_ne : e ≠ c := (mem_compVerts_iff.mp heS₁).1
    have hd_pos : 0 < G.dist c e := h.pos_dist_of_ne he_ne.symm
    have hd_ne1 : G.dist c e ≠ 1 := by
      intro hd1; rw [hd1] at hev; exact Nat.not_even_one hev
    by_contra hd_ne2
    have hd_ge4 : 4 ≤ G.dist c e := by
      rcases hev with ⟨k, hk⟩
      omega
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist c e
    have hp_ge4 : 4 ≤ p.length := by omega
    cases p with
    | nil => simp at hp_ge4
    | @cons _ y₁ _ hcy₁ q₁ =>
        cases q₁ with
        | nil => simp at hp_ge4
        | @cons _ y₂ _ hy₁y₂ q₂ =>
            cases q₂ with
            | nil => simp at hp_ge4
            | @cons _ y₃ _ hy₂y₃ q₃ =>
                have hc_nmem : c ∉ (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ q₃)).support := by
                  intro hc1
                  let r := (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ q₃)).dropUntil c hc1
                  have hr_le : G.dist c e ≤ r.length := SimpleGraph.dist_le r
                  have hr_len : r.length ≤ (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ q₃)).length :=
                    Walk.length_dropUntil_le_length _ hc1
                  simp only [Walk.length_cons] at hp hr_len
                  omega
                have hy₁_ne : y₁ ≠ c := (G.ne_of_adj hcy₁).symm
                have hy₁S₁ : y₁ ∈ S₁ := by
                  obtain ⟨_, hCe⟩ := mem_compVerts_iff.mp heS₁
                  have hreach : (G.induce {v : α | v ≠ c}).Reachable ⟨y₁, hy₁_ne⟩ ⟨e, he_ne⟩ :=
                    ⟨(Walk.cons hy₁y₂ (Walk.cons hy₂y₃ q₃)).induce {v : α | v ≠ c} fun x hx hxc => hc_nmem (hxc ▸ hx)⟩
                  exact mem_compVerts_iff.mpr ⟨hy₁_ne, (ConnectedComponent.eq.mpr hreach).trans hCe⟩
                have hy₃_le3 : G.dist c y₃ ≤ 3 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hcy₁ (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ .nil)))
                have hy₃_ge3 : 3 ≤ G.dist c y₃ := by
                  have htri : G.dist c e ≤ G.dist c y₃ + G.dist y₃ e := h.dist_triangle
                  have hle_q₃ : G.dist y₃ e ≤ q₃.length := SimpleGraph.dist_le q₃
                  simp only [Walk.length_cons] at hp
                  omega
                have hy₃_eq3 : G.dist c y₃ = 3 := by omega
                have hy₃_ne : y₃ ≠ c := by rintro rfl; simp [SimpleGraph.dist_self] at hy₃_eq3
                have hy₃S₁ : y₃ ∈ S₁ := by
                  obtain ⟨_, hCe⟩ := mem_compVerts_iff.mp heS₁
                  have hc_nmem3 : c ∉ q₃.support := fun hc3 =>
                    hc_nmem (List.mem_cons_of_mem y₁ (List.mem_cons_of_mem y₂ hc3))
                  have hreach : (G.induce {v : α | v ≠ c}).Reachable ⟨y₃, hy₃_ne⟩ ⟨e, he_ne⟩ :=
                    ⟨q₃.induce {v : α | v ≠ c} fun x hx hxc => hc_nmem3 (hxc ▸ hx)⟩
                  exact mem_compVerts_iff.mpr ⟨hy₃_ne, (ConnectedComponent.eq.mpr hreach).trans hCe⟩
                have hdy₁y₃_le2 : G.dist y₁ y₃ ≤ 2 := by
                  simpa using SimpleGraph.dist_le (Walk.cons hy₁y₂ (Walk.cons hy₂y₃ .nil))
                have hdy₁y₃_ge2 : 2 ≤ G.dist y₁ y₃ := by
                  have htri : G.dist c y₃ ≤ G.dist c y₁ + G.dist y₁ y₃ := h.dist_triangle
                  have hdc1 : G.dist c y₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcy₁
                  omega
                have hdy₁y₃_eq2 : G.dist y₁ y₃ = 2 := by omega
                have hy₃_ne_y₁ : y₃ ≠ y₁ := by rintro rfl; simp [SimpleGraph.dist_self] at hdy₁y₃_eq2
                exact hS₁_no_even y₁ hy₁S₁ hcy₁ y₃ hy₃S₁ hy₃_ne_y₁ (hdy₁y₃_eq2 ▸ ⟨1, rfl⟩)
  -- Wait: how to prove ∀ o ∈ O₁, ∀ e ∈ E₁, G.Adj o e?
  -- Notice: ∀ e ∈ E₁, G.neighborFinset e ⊆ O₁ ∪ E₁! Wait: e has deg ≥ σ = O₁.card, and if ¬ G.Adj o e for some o ∈ O₁,
  -- Wait: even simpler! Every o ∈ O₁ has G.Adj c o, and can TWO o, o' ∈ O₁ be non-adjacent?
  -- If ¬ G.Adj o o' for distinct o, o' ∈ O₁, then G.dist o o' = 2 (via c), contradicting hS₁_no_even!!
  -- So O₁ is a CLIQUE! AND for any e ∈ E₁, e has G.dist c e = 2, so ∃ o' with G.Adj c o' ∧ G.Adj o' e (and o' ∈ O₁!).
  -- For any o ∈ O₁: if o = o', G.Adj o e! If o ≠ o', then G.Adj o o' (since O₁ is a clique!) and G.Adj o' e,
  -- so G.dist o e ≤ 2! Since o ≠ e and ¬ Even (G.dist o e) by hS₁_no_even, G.dist o e = 1, i.e., G.Adj o e!!
  -- OH!! WHAT A CLEAN 5-LINE PROOF THAT ∀ o ∈ O₁, ∀ e ∈ E₁, G.Adj o e!!
  have hO₁_clique : ∀ o₁ ∈ O₁, ∀ o₂ ∈ O₁, o₁ ≠ o₂ → G.Adj o₁ o₂ := by
    intro o₁ ho₁ o₂ ho₂ hne
    by_contra hnadj
    have ho₁S := (Finset.mem_filter.mp ho₁).1
    have ho₂S := (Finset.mem_filter.mp ho₂).1
    have hc₁ := hO₁_is_adj o₁ ho₁
    have hc₂ := hO₁_is_adj o₂ ho₂
    have hle2 : G.dist o₁ o₂ ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hc₁.symm (Walk.cons hc₂ .nil))
    have hpos : 0 < G.dist o₁ o₂ := h.pos_dist_of_ne hne
    have hne1 : G.dist o₁ o₂ ≠ 1 := by
      simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
      exact hnadj
    have hd2 : G.dist o₁ o₂ = 2 := by omega
    exact hS₁_no_even o₁ ho₁S hc₁ o₂ ho₂S hne.symm (hd2 ▸ ⟨1, rfl⟩)
  have hOE_adj : ∀ o ∈ O₁, ∀ e ∈ E₁, G.Adj o e := by
    intro o hoO₁ e heE₁
    have hoS₁ := (Finset.mem_filter.mp hoO₁).1
    have heS₁ := (Finset.mem_filter.mp heE₁).1
    have hco := hO₁_is_adj o hoO₁
    have hoe_ne : o ≠ e := by
      rintro rfl
      exact (Finset.mem_filter.mp hoO₁).2 (Finset.mem_filter.mp heE₁).2
    obtain ⟨o', hco', ho'e⟩ := dist_two_adj_mid h (hE₁_dist2 e heE₁)
    have ho'S₁ : o' ∈ S₁ := by
      rcases compVerts_closed C₁ heS₁ ho'e.symm with hrc | ho'S
      · exact False.elim (G.ne_of_adj hco' hrc.symm)
      · exact ho'S
    have ho'O₁ : o' ∈ O₁ := Finset.mem_filter.mpr ⟨ho'S₁, by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hco']
      exact Nat.not_even_one⟩
    by_cases hoo' : o = o'
    · subst hoo'; exact ho'e
    · have hoo'_adj := hO₁_clique o hoO₁ o' ho'O₁ hoo'
      have hle2 : G.dist o e ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hoo'_adj (Walk.cons ho'e .nil))
      have hpos : 0 < G.dist o e := h.pos_dist_of_ne hoe_ne
      have hne2 : G.dist o e ≠ 2 := fun h2 =>
        hS₁_no_even o hoS₁ hco e heS₁ hoe_ne.symm (h2 ▸ ⟨1, rfl⟩)
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  let lO := O₁.toList
  let lE := E₁.toList
  have hlen : lO.length = lE.length := by
    simp only [lO, lE, Finset.length_toList]
    rw [show O₁ = (compVerts G c C₁).filter fun w => ¬ Even (G.dist c w) from rfl, hO₁,
      show E₁ = (compVerts G c C₁).filter fun w => Even (G.dist c w) from rfl, hE₁]
  have hnodO : lO.Nodup := Finset.nodup_toList O₁
  have hnodE : lE.Nodup := Finset.nodup_toList E₁
  have hdisjOE : ∀ o ∈ lO, o ∉ lE := by
    intro o ho he
    rw [Finset.mem_toList] at ho he
    exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp he).2
  have hc_nO : c ∉ lO := by
    intro hc
    rw [Finset.mem_toList] at hc
    exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hc).1).1 rfl
  have hc_nE : c ∉ lE := by
    intro hc
    rw [Finset.mem_toList] at hc
    exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hc).1).1 rfl
  have hlO_ne : lO ≠ [] := by
    intro hem
    have hcard0 : ((compVerts G c C₁).filter fun w => ¬ Even (G.dist c w)).card = 0 := by
      rw [← Finset.length_toList, show O₁.toList = [] from hem, List.length_nil]
    omega
  obtain ⟨b, hbE, p, hp_path, hp_supp, hp_O, hp_E⟩ :=
    alternating_walk_aux lO lE c hlen hnodO hnodE hdisjOE hc_nO hc_nE
      (fun o ho => hO₁_is_adj o (Finset.mem_toList.mp ho))
      (fun o ho e he => hOE_adj o (Finset.mem_toList.mp ho) e (Finset.mem_toList.mp he))
      hlO_ne
  refine ⟨b, (Finset.mem_filter.mp (Finset.mem_toList.mp hbE)).1, p, hp_path, ?_, ?_⟩
  · intro x hx
    rcases hp_supp x hx with rfl | hxO | hxE
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_filter.mp (Finset.mem_toList.mp hxO)).1
    · exact Or.inr (Finset.mem_filter.mp (Finset.mem_toList.mp hxE)).1
  · intro w hwS₁
    by_cases hev : Even (G.dist c w)
    · exact hp_E w (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hwS₁, hev⟩))
    · exact hp_O w (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hwS₁, hev⟩))

private lemma glue_paths_at_cutVertex {G : SimpleGraph α}
    {c a b : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂)
    (hcover : ∀ w : α, w = c ∨ w ∈ compVerts G c C₁ ∨ w ∈ compVerts G c C₂)
    {p₁ : G.Walk c a} (hp₁_path : p₁.IsPath)
    (hp₁_supp : ∀ x ∈ p₁.support, x = c ∨ x ∈ compVerts G c C₁)
    (hp₁_cov : ∀ w ∈ compVerts G c C₁, w ∈ p₁.support)
    {p₂ : G.Walk c b} (hp₂_path : p₂.IsPath)
    (hp₂_supp : ∀ x ∈ p₂.support, x = c ∨ x ∈ compVerts G c C₂)
    (hp₂_cov : ∀ w ∈ compVerts G c C₂, w ∈ p₂.support) :
    (p₁.reverse.append p₂).IsHamiltonian := by
  classical
  refine Walk.IsPath.isHamiltonian_of_mem ?_ ?_
  · refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, List.nodup_append']
    refine ⟨hp₁_path.reverse.support_nodup, hp₂_path.support_nodup.tail, ?_⟩
    intro x hx₁ hx₂
    rw [Walk.support_reverse] at hx₁
    have hx₁' : x ∈ p₁.support := List.mem_reverse.mp hx₁
    have hx₂_tail : x ∈ p₂.support.tail := hx₂
    have hx₂' : x ∈ p₂.support := List.mem_of_mem_tail hx₂_tail
    have hx_ne_c : x ≠ c := by
      rintro rfl
      have hnod := hp₂_path.support_nodup
      cases hp₂_eq : p₂ with
      | nil =>
          rw [hp₂_eq, Walk.support_nil, List.tail_cons] at hx₂_tail
          simp at hx₂_tail
      | cons hadj q =>
          rw [hp₂_eq, Walk.support_cons, List.nodup_cons] at hnod
          rw [hp₂_eq, Walk.support_cons, List.tail_cons] at hx₂_tail
          exact hnod.1 hx₂_tail
    have hxS₁ : x ∈ compVerts G c C₁ := by
      rcases hp₁_supp x hx₁' with rfl | hxS₁
      · exact (hx_ne_c rfl).elim
      · exact hxS₁
    have hxS₂ : x ∈ compVerts G c C₂ := by
      rcases hp₂_supp x hx₂' with rfl | hxS₂
      · exact (hx_ne_c rfl).elim
      · exact hxS₂
    exact Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hxS₁ hxS₂
  · intro w
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    rcases hcover w with rfl | hw₁ | hw₂
    · exact Or.inl p₁.start_mem_support
    · exact Or.inl (hp₁_cov w hw₁)
    · exact Or.inr (hp₂_cov w hw₂)

theorem conjecture189_of_cutVertex_of_minDegree_ge [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected)
    (hmin : ∀ v : α, secondSmallestDegree G ≤ G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨c, hc⟩ := hcut
  obtain ⟨C₁, C₂, h₁₂, hcover, hS₁_le, hS₂_le, hsplit₁⟩ :=
    two_components_structure G h hσ hmin hc
  let σ := secondSmallestDegree G
  have hcover_symm : ∀ w : α, w = c ∨ w ∈ compVerts G c C₂ ∨ w ∈ compVerts G c C₁ := by
    intro w
    rcases hcover w with hwc | hw₁ | hw₂
    · exact Or.inl hwc
    · exact Or.inr (Or.inr hw₁)
    · exact Or.inr (Or.inl hw₂)
  -- Side C₁ Hamiltonian path from c
  have hp₁ : ∃ a ∈ compVerts G c C₁, ∃ p : G.Walk c a,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₁) ∧
      (∀ w ∈ compVerts G c C₁, w ∈ p.support) := by
    rcases lt_or_eq_of_le hS₁_le with hlt₁ | heq₁
    · obtain ⟨y₁, hy₁C, hadj₁⟩ := exists_adj_cut_of_component h c C₁
      exact exists_ham_path_from_root_of_card_lt_two_sigma G c (compVerts G c C₁)
        (fun hc1 => (mem_compVerts_iff.mp hc1).1 rfl)
        ⟨y₁.1, mem_compVerts_iff.mpr ⟨y₁.2, hy₁C⟩, hadj₁⟩
        (fun _ hv _ hadj => compVerts_closed C₁ hv hadj)
        σ (fun v _ => hmin v) hlt₁
    · obtain ⟨hE₁, hO₁, hE₂, hS₂_eq⟩ := hsplit₁ heq₁
      exact exists_ham_path_from_root_of_card_eq_two_sigma G h hσ hmin h₁₂ hE₁ hO₁ hE₂ hS₂_eq
  -- Side C₂ Hamiltonian path from c (either < 2σ or by symmetry of two_components_structure / size check)
  have hp₂ : ∃ b ∈ compVerts G c C₂, ∃ p : G.Walk c b,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₂) ∧
      (∀ w ∈ compVerts G c C₂, w ∈ p.support) := by
    rcases lt_or_eq_of_le hS₂_le with hlt₂ | heq₂
    · obtain ⟨y₂, hy₂C, hadj₂⟩ := exists_adj_cut_of_component h c C₂
      exact exists_ham_path_from_root_of_card_lt_two_sigma G c (compVerts G c C₂)
        (fun hc2 => (mem_compVerts_iff.mp hc2).1 rfl)
        ⟨y₂.1, mem_compVerts_iff.mpr ⟨y₂.2, hy₂C⟩, hadj₂⟩
        (fun _ hv _ hadj => compVerts_closed C₂ hv hadj)
        σ (fun v _ => hmin v) hlt₂
    · -- Wait: if S₂.card = 2σ, we can apply the exact same lemma to (C₂, C₁) using a direct parity check!
      -- Notice: if S₂.card = 2σ and S₁.card ≤ 2σ, let's get hE₂, hO₂, hE₁, hS₁_eq cleanly:
      have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
      let S₁ := compVerts G c C₁
      let S₂ := compVerts G c C₂
      let E₁ := S₁.filter fun w => Even (G.dist c w)
      let E₂ := S₂.filter fun w => Even (G.dist c w)
      let O₁ := S₁.filter fun w => ¬ Even (G.dist c w)
      let O₂ := S₂.filter fun w => ¬ Even (G.dist c w)
      have hE_disj : Disjoint E₁ E₂ := Finset.disjoint_filter_filter (compVerts_disjoint h₁₂)
      have hE_sub : E₁ ∪ E₂ ⊆ Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w) := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rcases Finset.mem_union.mp hw with hw₁ | hw₂
          · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₁).1).1
          · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₂).1).1
        · rcases Finset.mem_union.mp hw with hw₁ | hw₂
          · exact (Finset.mem_filter.mp hw₁).2
          · exact (Finset.mem_filter.mp hw₂).2
      have hE_card : E₁.card + E₂.card ≤ σ := by
        calc
          E₁.card + E₂.card = (E₁ ∪ E₂).card := (Finset.card_union_of_disjoint hE_disj).symm
          _ ≤ (Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w)).card := Finset.card_le_card hE_sub
          _ ≤ σ := card_pos_even_dist_le_sigma G hσ c
      obtain ⟨y₁, hy₁C, hadj₁⟩ := exists_adj_cut_of_component h c C₁
      have hdist_y₁c : G.dist y₁.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj₁.symm
      have hO₂_sub : O₂ ⊆ Finset.univ.filter fun w => w ≠ y₁.1 ∧ Even (G.dist y₁.1 w) := by
        intro w hw
        have hw_m := Finset.mem_filter.mp hw
        have hy₁S : y₁.1 ∈ S₁ := mem_compVerts_iff.mpr ⟨y₁.2, hy₁C⟩
        obtain ⟨_, hw', hnr'⟩ := not_reachable_of_ne_compVerts h₁₂ hy₁S hw_m.1
        have hwy : w ≠ y₁.1 := by rintro rfl; exact hnr' (.refl _)
        have hdist : G.dist y₁.1 w = 1 + G.dist c w := by
          rw [dist_eq_add_of_not_reachable_induce_compl h y₁.2 hw' hnr', hdist_y₁c]
        have hev : Even (G.dist y₁.1 w) := by
          rw [hdist, add_comm]
          exact (Nat.not_even_iff_odd.mp hw_m.2).add_one
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hev⟩
      have hO₂_card : O₂.card ≤ σ := le_trans (Finset.card_le_card hO₂_sub) (card_pos_even_dist_le_sigma G hσ y₁.1)
      have hS₂_split : E₂.card + O₂.card = S₂.card := card_filter_add_card_filter_not' S₂ _
      have hS₁_ge : σ ≤ S₁.card := card_compVerts_ge_sigma G fun v _ => hmin v
      have hE₁_zero : E₁.card = 0 := by
        change S₂.card = 2 * σ at heq₂
        omega
      have hE₂_eq : E₂.card = σ := by
        change S₂.card = 2 * σ at heq₂
        omega
      have hO₂_eq : O₂.card = σ := by
        change S₂.card = 2 * σ at heq₂
        omega
      have hS₁_eq : S₁.card = σ := by
        have hO₁_le : O₁.card ≤ σ := by
          obtain ⟨y₂, hy₂C, hadj₂⟩ := exists_adj_cut_of_component h c C₂
          have hdist_y₂c : G.dist y₂.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj₂.symm
          have hO₁_sub : O₁ ⊆ Finset.univ.filter fun w => w ≠ y₂.1 ∧ Even (G.dist y₂.1 w) := by
            intro w hw
            have hw_m := Finset.mem_filter.mp hw
            have hy₂S : y₂.1 ∈ S₂ := mem_compVerts_iff.mpr ⟨y₂.2, hy₂C⟩
            obtain ⟨_, hw', hnr'⟩ := not_reachable_of_ne_compVerts h₁₂.symm hy₂S hw_m.1
            have hwy : w ≠ y₂.1 := by rintro rfl; exact hnr' (.refl _)
            have hdist : G.dist y₂.1 w = 1 + G.dist c w := by
              rw [dist_eq_add_of_not_reachable_induce_compl h y₂.2 hw' hnr', hdist_y₂c]
            have hev : Even (G.dist y₂.1 w) := by
              rw [hdist, add_comm]
              exact (Nat.not_even_iff_odd.mp hw_m.2).add_one
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hev⟩
          exact le_trans (Finset.card_le_card hO₁_sub) (card_pos_even_dist_le_sigma G hσ y₂.1)
        have hS₁_split : E₁.card + O₁.card = S₁.card := card_filter_add_card_filter_not' S₁ _
        omega
      change ((compVerts G c C₂).filter fun w => Even (G.dist c w)).card = secondSmallestDegree G at hE₂_eq
      change ((compVerts G c C₂).filter fun w => ¬ Even (G.dist c w)).card = secondSmallestDegree G at hO₂_eq
      change ((compVerts G c C₁).filter fun w => Even (G.dist c w)).card = 0 at hE₁_zero
      change (compVerts G c C₁).card = secondSmallestDegree G at hS₁_eq
      exact exists_ham_path_from_root_of_card_eq_two_sigma G h hσ hmin h₁₂.symm hE₂_eq hO₂_eq hE₁_zero hS₁_eq
  obtain ⟨a, _, p₁, hp₁_path, hp₁_supp, hp₁_cov⟩ := hp₁
  obtain ⟨b, _, p₂, hp₂_path, hp₂_supp, hp₂_cov⟩ := hp₂
  exact ⟨a, b, p₁.reverse.append p₂,
    glue_paths_at_cutVertex h₁₂ hcover hp₁_path hp₁_supp hp₁_cov hp₂_path hp₂_supp hp₂_cov⟩

end CutVertexTraceable

end Wowii189
