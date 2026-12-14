module

public import Wowii189.CutVertexTraceable
public import Wowii189.LongestPath

/-!
# Complete Cut-Vertex Resolution of WOWII Conjecture 189

Closes 100% of cut-vertex graphs on branch `feat/full-resolution`:
every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and admitting a cut-vertex $c$
admits a Hamiltonian path, with **no minimum-degree assumption** $\delta(G) \ge \sigma(G)$.

Since at most one vertex $u_0 \in V(G)$ can satisfy $\deg_G(u_0) < \sigma(G)$
(`card_degree_lt_sigma_le_one`):
- Deleting $c$ yields two connected components $S_1, S_2$ (`cut_vertex_at_most_two_components`).
- Any component $S_i$ where every vertex has $\deg_G(v) \ge \sigma(G)$ satisfies $|S_i| \le 2\sigma(G)$
  and admits a Hamiltonian path starting at $c$ (`ham_path_from_root_of_good_component`).
- If the unique low-degree vertex $u_0$ lies in $S_2$, then strictly $|S_2| < 2\sigma(G)$
  (`card_bad_component_lt_two_sigma`) and $S_2 \cup \{c\}$ admits a Hamiltonian path starting at $c$
  (`ham_path_from_root_of_bad_component`).
- Gluing both sides at $c$ (`glue_paths_at_cutVertex`) gives a global Hamiltonian path.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section WalkHelpers

variable {α : Type*}

private lemma walk_split_at {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k < p.length →
      ∃ p₁ : G.Walk u (p.getVert k), ∃ hxy : G.Adj (p.getVert k) (p.getVert (k + 1)),
        ∃ p₂ : G.Walk (p.getVert (k + 1)) v,
          p = p₁.append (Walk.cons hxy p₂) ∧
          p₁.length = k ∧ p₂.length = p.length - k - 1 ∧
          p.support = p₁.support ++ p₂.support
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h .nil, 0, _ => ⟨.nil, h, .nil, rfl, rfl, by simp, rfl⟩
  | _, _, .cons h (.cons h' q'), 0, _ =>
      ⟨.nil, h, .cons h' q', rfl, rfl, by rw [Walk.length_cons, Nat.sub_zero, Nat.add_sub_cancel]; rfl, rfl⟩
  | _, _, .cons h q, k + 1, hk => by
      have hk' : k < q.length := by simpa using hk
      obtain ⟨q₁, hxy, q₂, hq_eq, hq₁, hq₂, hsupp⟩ := walk_split_at q k hk'
      refine ⟨Walk.cons h q₁, hxy, q₂, congrArg (Walk.cons h) hq_eq,
        by simp [hq₁], ?_, ?_⟩
      · calc q₂.length = q.length - k - 1 := hq₂
          _ = (Walk.cons h q).length - (k + 1) - 1 := by rw [Walk.length_cons]; omega
      · exact congrArg (_ :: ·) hsupp

private lemma walk_rotate_endpoint {G : SimpleGraph α} {c v_end : α}
    (p : G.Walk c v_end) (hp_path : p.IsPath)
    {k : ℕ} (hk : k < p.length) (h1 : G.Adj v_end (p.getVert k)) :
    ∃ q : G.Walk c (p.getVert (k + 1)),
      q.IsPath ∧ q.length = p.length ∧ q.support.Perm p.support := by
  obtain ⟨p₁, _, p₂, _, _, hp₂_len, hsupp⟩ := walk_split_at p k hk
  let q : G.Walk c (p.getVert (k + 1)) := p₁.append (Walk.cons h1.symm p₂.reverse)
  have hq_len : q.length = p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_reverse]
    omega
  have hsupp_q : q.support = p₁.support ++ p₂.support.reverse := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  have hperm : q.support.Perm p.support := by
    rw [hsupp_q, hsupp]
    exact List.Perm.append_left p₁.support p₂.support.reverse_perm
  exact ⟨q, Walk.IsPath.mk' (hperm.nodup_iff.mpr hp_path.support_nodup), hq_len, hperm⟩

private lemma splice_between_walk {G : SimpleGraph α} {a b u : α}
    (p : G.Walk a b) (hp_path : p.IsPath) (hu : u ∉ p.support)
    {k : ℕ} (hk : k < p.length)
    (huk : G.Adj u (p.getVert k)) (huk1 : G.Adj u (p.getVert (k + 1))) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.length = p.length + 1 ∧ q.support.Perm (u :: p.support) := by
  obtain ⟨p₁, _, p₂, _, _, _, hsupp⟩ := walk_split_at p k hk
  let q : G.Walk a b := p₁.append (Walk.cons huk.symm (Walk.cons huk1 p₂))
  have hq_len : q.length = p.length + 1 := by
    simp only [q, Walk.length_append, Walk.length_cons]
    omega
  have hsupp_q : q.support = p₁.support ++ u :: p₂.support := by
    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hperm : q.support.Perm (u :: p.support) := by
    rw [hsupp_q, hsupp]
    exact List.perm_middle
  exact ⟨q, Walk.IsPath.mk' (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu, hp_path.support_nodup⟩)),
    hq_len, hperm⟩

private lemma walk_getVert_append_right {G : SimpleGraph α} :
    ∀ {u v w : α} (p₁ : G.Walk u v) (p₂ : G.Walk v w) (t : ℕ),
      (p₁.append p₂).getVert (p₁.length + t) = p₂.getVert t
  | _, _, _, .nil, p₂, t => by simp
  | _, _, _, .cons h q, p₂, t => by
      rw [Walk.length_cons, Nat.add_right_comm, Walk.cons_append, Walk.getVert_cons_succ]
      exact walk_getVert_append_right q p₂ t

private lemma walk_retype {G : SimpleGraph α} {u u' v v' : α}
    (hu : u = u') (hv : v = v') (p : G.Walk u v) :
    ∃ q : G.Walk u' v', q.length = p.length ∧ q.support = p.support := by
  subst hu; subst hv; exact ⟨p, rfl, rfl⟩

private lemma three_split_walk {G : SimpleGraph α} {c v_L : α}
    (p : G.Walk c v_L) {a b : ℕ} (hab : a < b) (hb : b < p.length) :
    ∃ S₁ : G.Walk c (p.getVert a),
    ∃ _ : G.Adj (p.getVert a) (p.getVert (a + 1)),
    ∃ S₂ : G.Walk (p.getVert (a + 1)) (p.getVert b),
    ∃ _ : G.Adj (p.getVert b) (p.getVert (b + 1)),
    ∃ S₃ : G.Walk (p.getVert (b + 1)) v_L,
      S₁.length = a ∧ S₂.length = b - a - 1 ∧ S₃.length = p.length - b - 1 ∧
      p.support = S₁.support ++ S₂.support ++ S₃.support := by
  obtain ⟨S₁, h1, R, hp_eq, hS₁_len, hR_len, hsupp1⟩ := walk_split_at p a (by omega)
  have hidx_lt : b - a - 1 < R.length := by omega
  obtain ⟨S₂_raw, h2_raw, S₃_raw, _, hS₂_len, hS₃_len, hsupp2⟩ := walk_split_at R (b - a - 1) hidx_lt
  have hget_b : R.getVert (b - a - 1) = p.getVert b := by
    have h1' : (S₁.append (Walk.cons h1 R)).getVert (S₁.length + (b - a)) =
        (Walk.cons h1 R).getVert (b - a) := walk_getVert_append_right S₁ (Walk.cons h1 R) (b - a)
    have hidx : S₁.length + (b - a) = b := by omega
    rw [← hp_eq, hidx] at h1'
    have hba : b - a = (b - a - 1) + 1 := by omega
    rw [hba, Walk.getVert_cons_succ] at h1'
    exact h1'.symm
  have hget_b1 : R.getVert (b - a - 1 + 1) = p.getVert (b + 1) := by
    have h1' : (S₁.append (Walk.cons h1 R)).getVert (S₁.length + (b - a + 1)) =
        (Walk.cons h1 R).getVert (b - a + 1) :=
      walk_getVert_append_right S₁ (Walk.cons h1 R) (b - a + 1)
    have hidx : S₁.length + (b - a + 1) = b + 1 := by omega
    rw [← hp_eq, hidx] at h1'
    rw [Walk.getVert_cons_succ] at h1'
    have hbm1 : b - a - 1 + 1 = b - a := by omega
    rw [hbm1, ← h1']
  obtain ⟨S₂, hS₂_len', hS₂_supp'⟩ := walk_retype rfl hget_b S₂_raw
  obtain ⟨S₃, hS₃_len', hS₃_supp'⟩ := walk_retype hget_b1 rfl S₃_raw
  have h2 : G.Adj (p.getVert b) (p.getVert (b + 1)) := by
    rw [← hget_b, ← hget_b1]; exact h2_raw
  refine ⟨S₁, h1, S₂, h2, S₃, hS₁_len, by omega, by omega, ?_⟩
  rw [hsupp1, hsupp2, ← hS₂_supp', ← hS₃_supp', List.append_assoc]

private lemma walk_tail_of_pos {G : SimpleGraph α} :
    ∀ {c v_end : α} (p : G.Walk c v_end), 0 < p.length →
      ∃ y : α, ∃ _ : G.Adj c y, ∃ P_tail : G.Walk y v_end,
        y = p.getVert 1 ∧
        p.length = P_tail.length + 1 ∧
        p.support = c :: P_tail.support ∧
        (∀ t : ℕ, P_tail.getVert t = p.getVert (t + 1))
  | _, _, .nil, h => by simp at h
  | _, _, .cons (v := y) h .nil, _ => ⟨y, h, .nil, rfl, by simp, rfl, fun _ => rfl⟩
  | _, _, .cons (v := y) h (.cons h' q), _ => ⟨y, h, .cons h' q, rfl, by simp, rfl, fun _ => rfl⟩

end WalkHelpers

section CutVertexFull

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma dist_two_adj_mid {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (hd : G.dist u v = 2) : ∃ x : α, G.Adj u x ∧ G.Adj x v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp2 : p.length = 2 := by omega
  cases p with
  | nil => simp at hp2
  | @cons _ x _ hux q =>
      cases q with
      | nil => simp at hp2
      | @cons _ w _ hxw r =>
          cases r with
          | nil => exact ⟨x, hux, hxw⟩
          | cons _ _ => simp at hp2

private lemma compVerts_even_odd_bounds [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {c : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent} (h₁₂ : C₁ ≠ C₂) :
    ((compVerts G c C₁).filter fun w => Even (G.dist c w)).card ≤ secondSmallestDegree G ∧
    ((compVerts G c C₁).filter fun w => ¬ Even (G.dist c w)).card ≤ secondSmallestDegree G ∧
    (compVerts G c C₁).card ≤ 2 * secondSmallestDegree G := by
  classical
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let E₁ := S₁.filter fun w => Even (G.dist c w)
  let O₁ := S₁.filter fun w => ¬ Even (G.dist c w)
  have hE₁_le : E₁.card ≤ σ := by
    have hsub : E₁ ⊆ Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w) := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_compVerts_iff.mp hw'.1).1, hw'.2⟩
    exact le_trans (Finset.card_le_card hsub) (card_pos_even_dist_le_sigma G hσ c)
  obtain ⟨x₂, hx₂C, hcx₂⟩ := exists_adj_cut_of_component h c C₂
  have hx₂_S₂ : x₂.1 ∈ compVerts G c C₂ := mem_compVerts_iff.mpr ⟨x₂.2, hx₂C⟩
  have hO₁_le : O₁.card ≤ σ := by
    have hsub : O₁ ⊆ Finset.univ.filter fun w => w ≠ x₂.1 ∧ Even (G.dist x₂.1 w) := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hwx₂ : w ≠ x₂.1 := fun heq =>
        Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hw'.1 (heq ▸ hx₂_S₂)
      have hw_ne : w ≠ c := (mem_compVerts_iff.mp hw'.1).1
      have hnr : ¬ (G.induce {v : α | v ≠ c}).Reachable ⟨x₂.1, x₂.2⟩ ⟨w, hw_ne⟩ := by
        intro hr
        exact h₁₂.symm (hx₂C.symm.trans ((ConnectedComponent.eq.mpr hr).trans
          (mem_compVerts_iff.mp hw'.1).2))
      have hdcx₂ : G.dist x₂.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcx₂.symm
      have hodd : Odd (G.dist c w) := Nat.not_even_iff_odd.mp hw'.2
      have hev : Even (G.dist x₂.1 w) := by
        rw [dist_eq_add_of_not_reachable_induce_compl h x₂.2 hw_ne hnr, hdcx₂, add_comm]
        exact hodd.add_one
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx₂, hev⟩
    exact le_trans (Finset.card_le_card hsub) (card_pos_even_dist_le_sigma G hσ x₂.1)
  have hsplit : E₁.card + O₁.card = S₁.card := by
    simpa [E₁, O₁] using Finset.card_filter_add_card_filter_not (s := S₁) (p := fun w => Even (G.dist c w))
  exact ⟨hE₁_le, hO₁_le, by dsimp only [σ, S₁] at *; omega⟩

private lemma posa_two_sigma_at_path
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {c : α} (S : Finset α) (hcS : c ∉ S)
    (hS_closed : ∀ v ∈ S, ∀ w : α, G.Adj v w → w = c ∨ w ∈ S)
    (σ L : ℕ) (hdeg : ∀ v ∈ S, σ ≤ G.degree v)
    (hS_le : S.card ≤ 2 * σ)
    (hmax_L : ∀ {b : α} (q : G.Walk c b),
      q.IsPath → (∀ x ∈ q.support, x = c ∨ x ∈ S) → q.length ≤ L)
    {w : α} (hwS : w ∈ S)
    {b : α} (q : G.Walk c b) (hq_path : q.IsPath)
    (hq_supp : ∀ x ∈ q.support, x = c ∨ x ∈ S)
    (hq_len : q.length = L) (hL_pos : 1 ≤ L) (hw_nq : w ∉ q.support) :
    S.card = 2 * σ ∧ G.Adj c w ∧ G.Adj b c ∧
    σ ≤ (Finset.univ.filter fun k : Fin L => G.Adj b (q.getVert k.1)).card := by
  classical
  have hb_nec : b ≠ c := by
    rintro rfl
    have h0 : q.getVert 0 = q.getVert q.length := by simp
    have heq := getVert_injOn_of_isPath hq_path (Nat.zero_le _) le_rfl h0
    omega
  have hb_S : b ∈ S := by
    rcases hq_supp b q.end_mem_support with rfl | hbS
    · exact (hb_nec rfl).elim
    · exact hbS
  have hb_nbr_supp : ∀ z ∈ G.neighborFinset b, z ∈ q.support := by
    intro z hz
    by_contra hzn
    have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
    have hq'_path : (q.concat hadj).IsPath := hq_path.concat hzn hadj
    have hq'_supp : ∀ x ∈ (q.concat hadj).support, x = c ∨ x ∈ S := by
      intro x hx
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx_eq
      · exact hq_supp x hx
      · rw [hx_eq]; exact hS_closed b hb_S z hadj
    have hle := hmax_L (q.concat hadj) hq'_path hq'_supp
    simp [hq_len] at hle
  let Aq : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (q.getVert k.1)
  let Bq : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj w (q.getVert (k.1 + 1))
  have hb_sub : G.neighborFinset b ⊆ Aq.image fun k : Fin L => q.getVert k.1 := by
    intro z hz
    have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
    have hmem := hb_nbr_supp z hz
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk_le : k ≤ L := by
      have := q.length_support
      omega
    have hk_ne : k ≠ L := by
      rintro rfl
      have hzeq : z = b := by
        rw [← hget, Walk.support_getElem_eq_getVert, ← hq_len, Walk.getVert_length]
      exact (G.ne_of_adj hadj).symm hzeq
    refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
    · exact (Walk.support_getElem_eq_getVert q hk).symm.trans hget
  have hσ_Aq : σ ≤ Aq.card := by
    calc
      σ ≤ G.degree b := hdeg b hb_S
      _ = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ (Aq.image fun k : Fin L => q.getVert k.1).card := Finset.card_le_card hb_sub
      _ ≤ Aq.card := Finset.card_image_le
  have hAB_disj : Disjoint Aq Bq := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 : G.Adj b (q.getVert k.1) := (Finset.mem_filter.mp hkA).2
    have h2 : G.Adj w (q.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
    let x := q.getVert k.1
    have hx : x ∈ q.support := q.getVert_mem_support k.1
    let q₁ := q.takeUntil x hx
    let q₂ := q.dropUntil x hx
    have hq₁_len : q₁.length = k.1 := by
      have hget1 : q.getVert q₁.length = q.getVert k.1 := q.getVert_length_takeUntil hx
      exact getVert_injOn_of_isPath hq_path (q.length_takeUntil_le_length hx) (by omega) hget1
    have hq_split : q₁.append q₂ = q := Walk.take_spec q hx
    obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
      walk_rotate_contradiction q hq_path hw_nq hq_len q₁ q₂ hq_split (by omega) h1
        (by rw [hq₁_len]; exact h2)
    have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S := by
      intro z hz
      rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzq
      · exact Or.inr hwS
      · exact hq_supp z hzq
    have hle := hmax_L q' hq'_path hq'_supp
    omega
  let S_out := (S \ q.support.toFinset).erase w
  have hw_sub : G.neighborFinset w ⊆
      insert c ((Bq.image fun k : Fin L => q.getVert (k.1 + 1)) ∪ S_out) := by
    intro z hz
    have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
    rcases hS_closed w hwS z hadj with rfl | hzS
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      by_cases hzq : z ∈ q.support
      · apply Finset.mem_union.mpr; left
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzq
        have hk_le : k ≤ q.length := by
          have := q.length_support
          omega
        have hk_ne0 : k ≠ 0 := by
          rintro rfl
          have hzc : z = c := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
          exact hcS (hzc ▸ hzS)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
        refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
        · exact (Walk.support_getElem_eq_getVert q hk).symm.trans hget
      · apply Finset.mem_union.mpr; right
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
          Finset.mem_sdiff.mpr ⟨hzS, by simpa using hzq⟩⟩
  have hq_supp_S_card : (q.support.toFinset ∩ S).card = L := by
    have hc_mem_q : c ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
    have hq_toFinset_card : q.support.toFinset.card = L + 1 := by
      rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support, hq_len]
    have hinter : q.support.toFinset ∩ S = q.support.toFinset.erase c := by
      ext x
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hxq, hxS⟩; exact ⟨fun hxc => hcS (hxc ▸ hxS), hxq⟩
      · rintro ⟨hxc, hxq⟩
        refine ⟨hxq, ?_⟩
        rcases hq_supp x hxq with rfl | hxS
        · exact (hxc rfl).elim
        · exact hxS
    rw [hinter, Finset.card_erase_of_mem hc_mem_q, hq_toFinset_card]
    omega
  have hSout_card : S_out.card + L + 1 = S.card := by
    have hw_diff : w ∈ S \ q.support.toFinset := Finset.mem_sdiff.mpr ⟨hwS, by simpa using hw_nq⟩
    have h1 := Finset.card_erase_add_one hw_diff
    have h2 := Finset.card_sdiff_add_card_inter S q.support.toFinset
    rw [Finset.inter_comm] at h2
    change S_out.card + 1 = (S \ q.support.toFinset).card at h1
    omega
  have hAB_card : Aq.card + Bq.card ≤ L := by
    calc
      Aq.card + Bq.card = (Aq ∪ Bq).card := (Finset.card_union_of_disjoint hAB_disj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  have hw_sub_count : σ ≤ Bq.card + S_out.card + (if G.Adj c w then 1 else 0) := by
    by_cases hcw : G.Adj c w
    · simp only [hcw, ↓reduceIte]
      calc
        σ ≤ G.degree w := hdeg w hwS
        _ = (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ (insert c ((Bq.image fun k : Fin L => q.getVert (k.1 + 1)) ∪ S_out)).card :=
          Finset.card_le_card hw_sub
        _ ≤ ((Bq.image fun k : Fin L => q.getVert (k.1 + 1)) ∪ S_out).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (Bq.image fun k : Fin L => q.getVert (k.1 + 1)).card + S_out.card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ Bq.card + S_out.card + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) 1
    · simp only [hcw, ↓reduceIte]
      have hw_sub' : G.neighborFinset w ⊆
          (Bq.image fun k : Fin L => q.getVert (k.1 + 1)) ∪ S_out := by
        intro z hz
        rcases Finset.mem_insert.mp (hw_sub hz) with hzc | hz'
        · rw [hzc] at hz; exact False.elim (hcw ((G.mem_neighborFinset w c).mp hz).symm)
        · exact hz'
      calc
        σ ≤ G.degree w := hdeg w hwS
        _ = (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ ((Bq.image fun k : Fin L => q.getVert (k.1 + 1)) ∪ S_out).card :=
          Finset.card_le_card hw_sub'
        _ ≤ (Bq.image fun k : Fin L => q.getVert (k.1 + 1)).card + S_out.card :=
          Finset.card_union_le _ _
        _ ≤ Bq.card + S_out.card := Nat.add_le_add_right Finset.card_image_le _
  have hS_eq : S.card = 2 * σ := by
    by_cases hcw : G.Adj c w
    · simp only [hcw, ↓reduceIte] at hw_sub_count; omega
    · simp only [hcw, ↓reduceIte] at hw_sub_count; omega
  have hcw : G.Adj c w := by
    by_contra hncw
    simp only [hncw, ↓reduceIte] at hw_sub_count
    omega
  simp only [hcw, ↓reduceIte] at hw_sub_count
  have h0_nBq : (⟨0, hL_pos⟩ : Fin L) ∉ Bq := by
    intro h0B
    have hwq1 : G.Adj w (q.getVert 1) := (Finset.mem_filter.mp h0B).2
    have hcw' : G.Adj w (q.getVert 0) := by simpa using hcw.symm
    obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
      splice_between_walk q hq_path hw_nq (k := 0) (by omega) hcw' hwq1
    have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S := by
      intro z hz
      rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzq
      · exact Or.inr hwS
      · exact hq_supp z hzq
    have hle := hmax_L q' hq'_path hq'_supp
    omega
  have hAq_sub : Aq = (Finset.univ : Finset (Fin L)) \ Bq := by
    have hdisj := hAB_disj
    have hcard_sum : Aq.card + Bq.card = L := by omega
    have hAq_sub' : Aq ⊆ Finset.univ \ Bq := by
      intro k hk
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hk⟩
    refine Finset.eq_of_subset_of_card_le hAq_sub' ?_
    have hcard_sdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) Bq
    rw [Finset.univ_inter, Finset.card_fin] at hcard_sdiff
    omega
  have h0_in_Aq : (⟨0, hL_pos⟩ : Fin L) ∈ Aq := by
    rw [hAq_sub]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_nBq⟩
  have hbc : G.Adj b c := by simpa using (Finset.mem_filter.mp h0_in_Aq).2
  exact ⟨hS_eq, hcw, hbc, hσ_Aq⟩

theorem ham_path_from_root_of_good_component [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {c : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂)
    (hdeg₁ : ∀ v ∈ compVerts G c C₁, secondSmallestDegree G ≤ G.degree v) :
    ∃ a ∈ compVerts G c C₁, ∃ p : G.Walk c a,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₁) ∧
      (∀ w ∈ compVerts G c C₁, w ∈ p.support) := by
  classical
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  obtain ⟨_, hO₁_le, hS₁_le⟩ := compVerts_even_odd_bounds G h hσ h₁₂
  rcases lt_or_eq_of_le hS₁_le with hlt₁ | heq₁
  · obtain ⟨y₁, hy₁C, hadj₁⟩ := exists_adj_cut_of_component h c C₁
    exact exists_ham_path_from_root_of_card_lt_two_sigma G c S₁
      (fun hc1 => (mem_compVerts_iff.mp hc1).1 rfl)
      ⟨y₁.1, mem_compVerts_iff.mpr ⟨y₁.2, hy₁C⟩, hadj₁⟩
      (fun _ hv _ hadj => compVerts_closed C₁ hv hadj)
      σ hdeg₁ hlt₁
  · let Good : ℕ → Prop := fun k =>
      ∃ v : α, ∃ p : G.Walk c v, p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S₁) ∧ p.length = k
    let L := Nat.findGreatest Good (Fintype.card α)
    have hgood0 : Good 0 := ⟨c, .nil, Walk.IsPath.nil, fun x hx => by simp at hx; simp [hx], rfl⟩
    obtain ⟨y₁, hy₁C, hadj₁⟩ := exists_adj_cut_of_component h c C₁
    have hy₁S₁ : y₁.1 ∈ S₁ := mem_compVerts_iff.mpr ⟨y₁.2, hy₁C⟩
    have hgood1 : Good 1 := by
      refine ⟨y₁.1, Walk.cons hadj₁ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hadj₁]), ?_, rfl⟩
      intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hy₁S₁]
    have h1le_card : 1 ≤ Fintype.card α := by
      have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨c, y₁.1, G.ne_of_adj hadj₁⟩
      omega
    have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
    have hL_good : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
    obtain ⟨v_end, p, hp_path, hp_supp, hp_len⟩ := hL_good
    have hmax_L : ∀ {b : α} (q : G.Walk c b),
        q.IsPath → (∀ x ∈ q.support, x = c ∨ x ∈ S₁) → q.length ≤ L := by
      intro b q hq_path hq_supp
      have hq_le : q.length + 1 ≤ Fintype.card α := by
        simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
      exact Nat.le_findGreatest (by omega) ⟨b, q, hq_path, hq_supp, rfl⟩
    by_cases hall : ∀ w ∈ S₁, w ∈ p.support
    · have hv_end_nec : v_end ≠ c := by
        rintro rfl
        have h0 : p.getVert 0 = p.getVert p.length := by simp
        have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) le_rfl h0
        have hp0 : p.length = 0 := heq.symm
        rw [hp_len] at hp0
        rw [hp0] at h1leL
        simp at h1leL
      have hv_end_S₁ : v_end ∈ S₁ := by
        rcases hp_supp v_end p.end_mem_support with rfl | hmem
        · exact (hv_end_nec rfl).elim
        · exact hmem
      exact ⟨v_end, hv_end_S₁, p, hp_path, hp_supp, hall⟩
    · exfalso
      push Not at hall
      obtain ⟨w, hwS₁, hw_nmem⟩ := hall
      have hmax_p : ∀ {b : α} (q : G.Walk c b),
          q.IsPath → (∀ x ∈ q.support, x = c ∨ x ∈ S₁) → q.length ≤ p.length := by
        intro b q hq_path hq_supp
        rw [hp_len]
        exact hmax_L q hq_path hq_supp
      obtain ⟨_, hcw, _, hσ_A⟩ :=
        posa_two_sigma_at_path G S₁ (fun hc1 => (mem_compVerts_iff.mp hc1).1 rfl)
          (fun _ hv _ hadj => compVerts_closed C₁ hv hadj)
          σ p.length hdeg₁ hS₁_le hmax_p hwS₁ p hp_path hp_supp rfl (by omega) hw_nmem
      let A : Finset (Fin p.length) := Finset.univ.filter fun k : Fin p.length => G.Adj v_end (p.getVert k.1)
      have h_next_adj_c : ∀ k ∈ A, G.Adj c (p.getVert (k.1 + 1)) := by
        intro k hkA
        have h1 : G.Adj v_end (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
        by_cases hk0 : k.1 = 0
        · have hpc : p.getVert 0 = c := by simp
          rw [hk0]
          cases hp_eq : p with
          | nil => simp [hp_eq] at hp_len; omega
          | cons hadj _ => simpa [hp_eq] using hadj
        · obtain ⟨q_rot, hq_path, hq_len, hperm⟩ :=
            walk_rotate_endpoint p hp_path k.isLt h1
          have hq_supp : ∀ x ∈ q_rot.support, x = c ∨ x ∈ S₁ := fun x hx =>
            hp_supp x (hperm.subset hx)
          have hw_nq : w ∉ q_rot.support := fun hm => hw_nmem (hperm.subset hm)
          obtain ⟨_, _, h_end_c, _⟩ :=
            posa_two_sigma_at_path G S₁ (fun hc1 => (mem_compVerts_iff.mp hc1).1 rfl)
              (fun _ hv _ hadj => compVerts_closed C₁ hv hadj)
              σ p.length hdeg₁ hS₁_le hmax_p hwS₁ q_rot hq_path hq_supp hq_len (by omega) hw_nq
          exact h_end_c.symm
      let O₁ := S₁.filter fun v => ¬ Even (G.dist c v)
      have hsub_O₁ : insert w (A.image fun k : Fin p.length => p.getVert (k.1 + 1)) ⊆ O₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz_img
        · exact Finset.mem_filter.mpr ⟨hwS₁, by
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcw]; exact Nat.not_even_one⟩
        · obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hz_img
          have hck := h_next_adj_c k hkA
          have hz_ne : p.getVert (k.1 + 1) ≠ c := (G.ne_of_adj hck).symm
          have hzS₁ : p.getVert (k.1 + 1) ∈ S₁ := by
            rcases hp_supp _ (p.getVert_mem_support (k.1 + 1)) with heq | hmem
            · exact (hz_ne heq).elim
            · exact hmem
          exact Finset.mem_filter.mpr ⟨hzS₁, by
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hck]; exact Nat.not_even_one⟩
      have hw_not_img : w ∉ A.image fun k : Fin p.length => p.getVert (k.1 + 1) := by
        intro hm
        obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hm
        exact hw_nmem (heq ▸ p.getVert_mem_support (k.1 + 1))
      have hinj : Set.InjOn (fun k : Fin p.length => p.getVert (k.1 + 1)) A := by
        intro k₁ _ k₂ _ heq
        have h12 := getVert_injOn_of_isPath hp_path k₁.isLt k₂.isLt heq
        exact Fin.ext (by omega)
      have hcard_O₁ : σ + 1 ≤ O₁.card := by
        calc
          σ + 1 ≤ A.card + 1 := Nat.add_le_add_right hσ_A 1
          _ = (A.image fun k : Fin p.length => p.getVert (k.1 + 1)).card + 1 := by
            rw [Finset.card_image_of_injOn hinj]
          _ = (insert w (A.image fun k : Fin p.length => p.getVert (k.1 + 1))).card :=
            (Finset.card_insert_of_notMem hw_not_img).symm
          _ ≤ O₁.card := Finset.card_le_card hsub_O₁
      change O₁.card ≤ σ at hO₁_le
      omega

private lemma exists_adj_of_mem_compVerts_of_card_ge_two
    (G : SimpleGraph α) {c : α} {C : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (hcard : 2 ≤ (compVerts G c C).card) {u : α} (hu : u ∈ compVerts G c C) :
    ∃ z ∈ compVerts G c C, z ≠ u ∧ G.Adj u z := by
  classical
  have h1_lt : 1 < (compVerts G c C).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1_lt
  have hw_ex : ∃ w ∈ compVerts G c C, w ≠ u := by
    by_cases hau : a = u
    · exact ⟨b, hb, fun hbu => hab (hau.trans hbu.symm)⟩
    · exact ⟨a, ha, hau⟩
  obtain ⟨w, hw, hwu⟩ := hw_ex
  obtain ⟨hu_ne, hCu⟩ := mem_compVerts_iff.mp hu
  obtain ⟨hw_ne, hCw⟩ := mem_compVerts_iff.mp hw
  have hreach : (G.induce {v : α | v ≠ c}).Reachable ⟨u, hu_ne⟩ ⟨w, hw_ne⟩ :=
    ConnectedComponent.eq.mp (hCu.trans hCw.symm)
  obtain ⟨q⟩ := hreach
  cases q with
  | nil => exact (hwu rfl).elim
  | @cons _ z _ huz _ =>
      have hzu : z.1 ≠ u := (G.ne_of_adj huz).symm
      have hzC : (G.induce {v : α | v ≠ c}).connectedComponentMk z = C := by
        rw [← hCu]
        exact (ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable huz)).symm
      exact ⟨z.1, mem_compVerts_iff.mpr ⟨z.2, hzC⟩, hzu, huz⟩

private lemma exists_ham_path_from_root_of_bad_component_lt [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {c : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂)
    (hcover : ∀ w : α, w = c ∨ w ∈ compVerts G c C₁ ∨ w ∈ compVerts G c C₂)
    {u₀ : α} (hu₀ : u₀ ∈ compVerts G c C₂)
    (hdeg₂ : ∀ v ∈ compVerts G c C₂, v ≠ u₀ → secondSmallestDegree G ≤ G.degree v)
    (hS₂_lt : (compVerts G c C₂).card < 2 * secondSmallestDegree G) :
    ∃ b ∈ compVerts G c C₂, ∃ p : G.Walk c b,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₂) ∧
      (∀ w ∈ compVerts G c C₂, w ∈ p.support) := by
  classical
  let σ := secondSmallestDegree G
  let S₂ := compVerts G c C₂
  have hcS₂ : c ∉ S₂ := fun hc => (mem_compVerts_iff.mp hc).1 rfl
  have hS₂_closed : ∀ v ∈ S₂, ∀ w : α, G.Adj v w → w = c ∨ w ∈ S₂ :=
    fun _ hv _ hadj => compVerts_closed C₂ hv hadj
  obtain ⟨y₂, hy₂C, hadj₂⟩ := exists_adj_cut_of_component h c C₂
  have hy₂S₂ : y₂.1 ∈ S₂ := mem_compVerts_iff.mpr ⟨y₂.2, hy₂C⟩
  by_cases hcard1 : S₂.card = 1
  · have hy₂_eq : y₂.1 = u₀ := by
      have hle : ({y₂.1, u₀} : Finset α).card ≤ S₂.card := by
        refine Finset.card_le_card fun z hz => ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hy₂S₂
        · rw [Finset.mem_singleton.mp hz']; exact hu₀
      by_contra hne
      rw [Finset.card_pair hne] at hle
      omega
    subst hy₂_eq
    refine ⟨y₂.1, hu₀, Walk.cons hadj₂ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hadj₂]), ?_, ?_⟩
    · intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hu₀]
    · intro w hw
      have hw_eq : w = y₂.1 := by
        have hle : ({w, y₂.1} : Finset α).card ≤ S₂.card := by
          refine Finset.card_le_card fun z hz => ?_
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hw
          · rw [Finset.mem_singleton.mp hz']; exact hu₀
        by_contra hne
        rw [Finset.card_pair hne] at hle
        omega
      simp [hw_eq]
  · have hS₂_ge2 : 2 ≤ S₂.card := by
      have hpos : 0 < S₂.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
      omega
    let Good : ℕ → Prop := fun k =>
      ∃ v : α, ∃ p : G.Walk c v, p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S₂) ∧ p.length = k
    let L := Nat.findGreatest Good (Fintype.card α)
    have hgood0 : Good 0 := ⟨c, .nil, Walk.IsPath.nil, fun x hx => by simp at hx; simp [hx], rfl⟩
    have hgood1 : Good 1 := by
      refine ⟨y₂.1, Walk.cons hadj₂ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hadj₂]), ?_, rfl⟩
      intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hy₂S₂]
    have h1le_card : 1 ≤ Fintype.card α := by
      have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨c, y₂.1, G.ne_of_adj hadj₂⟩
      omega
    have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
    have hmax_L : ∀ {b : α} (q : G.Walk c b),
        q.IsPath → (∀ x ∈ q.support, x = c ∨ x ∈ S₂) → q.length ≤ L := by
      intro b q hq_path hq_supp
      have hq_le : q.length + 1 ≤ Fintype.card α := by
        simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
      exact Nat.le_findGreatest (by omega) ⟨b, q, hq_path, hq_supp, rfl⟩
    by_cases hex_non_u0 : ∃ v_end : α, v_end ≠ u₀ ∧
        ∃ p : G.Walk c v_end, p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S₂) ∧ p.length = L
    · obtain ⟨v_end, hv_end_nu0, p, hp_path, hp_supp, hp_len⟩ := hex_non_u0
      have hv_end_nec : v_end ≠ c := by
        rintro rfl
        have h0 : p.getVert 0 = p.getVert p.length := by simp
        have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) le_rfl h0
        have hp0 : p.length = 0 := heq.symm
        rw [hp_len] at hp0
        rw [hp0] at h1leL
        simp at h1leL
      have hv_end_S₂ : v_end ∈ S₂ := by
        rcases hp_supp v_end p.end_mem_support with rfl | hm
        · exact (hv_end_nec rfl).elim
        · exact hm
      by_cases hall : ∀ w ∈ S₂, w ∈ p.support
      · exact ⟨v_end, hv_end_S₂, p, hp_path, hp_supp, hall⟩
      · exfalso
        push Not at hall
        by_cases hother : ∃ w ∈ S₂, w ≠ u₀ ∧ w ∉ p.support
        · obtain ⟨w, hwS₂, hwu₀, hw_nmem⟩ := hother
          -- Pósa against w (deg ≥ σ) and v_end (deg ≥ σ), forcing 2σ ≤ |S₂|
          have hv_end_nbr_supp : ∀ z ∈ G.neighborFinset v_end, z ∈ p.support := by
            intro z hz
            by_contra hzn
            have hadj : G.Adj v_end z := (G.mem_neighborFinset v_end z).mp hz
            have hq_path : (p.concat hadj).IsPath := hp_path.concat hzn hadj
            have hq_supp : ∀ x ∈ (p.concat hadj).support, x = c ∨ x ∈ S₂ := by
              intro x hx
              rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx_eq
              · exact hp_supp x hx
              · rw [hx_eq]; exact hS₂_closed v_end hv_end_S₂ z hadj
            have hle := hmax_L (p.concat hadj) hq_path hq_supp
            simp [hp_len] at hle
          let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj v_end (p.getVert j.1)
          let B : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj w (p.getVert (j.1 + 1))
          have hv_sub : G.neighborFinset v_end ⊆ A.image fun j : Fin L => p.getVert j.1 := by
            intro z hz
            have hadj : G.Adj v_end z := (G.mem_neighborFinset v_end z).mp hz
            have hmem := hv_end_nbr_supp z hz
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
            have hk_le : k ≤ p.length := by have := p.length_support; omega
            have hk_ne : k ≠ p.length := by
              rintro rfl
              have hzeq : z = v_end := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_length]
              exact (G.ne_of_adj hadj).symm hzeq
            refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
            · exact (Walk.support_getElem_eq_getVert p hk).symm.trans hget
          have hσ_A : σ ≤ A.card := by
            calc
              σ ≤ G.degree v_end := hdeg₂ v_end hv_end_S₂ hv_end_nu0
              _ = (G.neighborFinset v_end).card := by rw [G.card_neighborFinset_eq_degree]
              _ ≤ (A.image fun j : Fin L => p.getVert j.1).card := Finset.card_le_card hv_sub
              _ ≤ A.card := Finset.card_image_le
          have hAB_disj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro j hjA hjB
            have h1 : G.Adj v_end (p.getVert j.1) := (Finset.mem_filter.mp hjA).2
            have h2 : G.Adj w (p.getVert (j.1 + 1)) := (Finset.mem_filter.mp hjB).2
            let x := p.getVert j.1
            have hx : x ∈ p.support := p.getVert_mem_support j.1
            let p₁ := p.takeUntil x hx
            let p₂ := p.dropUntil x hx
            have hp₁_len : p₁.length = j.1 := by
              have hget1 : p.getVert p₁.length = p.getVert j.1 := p.getVert_length_takeUntil hx
              exact getVert_injOn_of_isPath hp_path (p.length_takeUntil_le_length hx) (by omega) hget1
            have hp_split : p₁.append p₂ = p := Walk.take_spec p hx
            obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
              walk_rotate_contradiction p hp_path hw_nmem hp_len p₁ p₂ hp_split
                (by omega) h1 (by rw [hp₁_len]; exact h2)
            have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S₂ := by
              intro z hz
              rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
              · exact Or.inr hwS₂
              · exact hp_supp z hzp
            have hle := hmax_L q' hq'_path hq'_supp
            omega
          let S_out := (S₂ \ p.support.toFinset).erase w
          have hw_sub : G.neighborFinset w ⊆
              insert c ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out) := by
            intro z hz
            have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
            rcases hS₂_closed w hwS₂ z hadj with rfl | hzS₂
            · exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              by_cases hzp : z ∈ p.support
              · apply Finset.mem_union.mpr; left
                obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzp
                have hk_le : k ≤ p.length := by have := p.length_support; omega
                have hk_ne0 : k ≠ 0 := by
                  rintro rfl
                  have hzc : z = c := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
                  exact hcS₂ (hzc ▸ hzS₂)
                obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
                refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
                · exact (Walk.support_getElem_eq_getVert p hk).symm.trans hget
              · apply Finset.mem_union.mpr; right
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
                  Finset.mem_sdiff.mpr ⟨hzS₂, by simpa using hzp⟩⟩
          have hp_supp_S_card : (p.support.toFinset ∩ S₂).card = L := by
            have hc_mem_p : c ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
            have hp_toFinset_card : p.support.toFinset.card = L + 1 := by
              rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
            have hinter : p.support.toFinset ∩ S₂ = p.support.toFinset.erase c := by
              ext x
              simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase]
              constructor
              · rintro ⟨hxp, hxS⟩; exact ⟨fun hxc => hcS₂ (hxc ▸ hxS), hxp⟩
              · rintro ⟨hxc, hxp⟩
                refine ⟨hxp, ?_⟩
                rcases hp_supp x hxp with rfl | hxS
                · exact (hxc rfl).elim
                · exact hxS
            rw [hinter, Finset.card_erase_of_mem hc_mem_p, hp_toFinset_card]
            omega
          have hSout_card : S_out.card + L + 1 = S₂.card := by
            have hw_diff : w ∈ S₂ \ p.support.toFinset := Finset.mem_sdiff.mpr ⟨hwS₂, by simpa using hw_nmem⟩
            have h1 := Finset.card_erase_add_one hw_diff
            have h2 := Finset.card_sdiff_add_card_inter S₂ p.support.toFinset
            rw [Finset.inter_comm] at h2
            change S_out.card + 1 = (S₂ \ p.support.toFinset).card at h1
            omega
          have hσ_B : σ ≤ B.card + S_out.card + 1 := by
            calc
              σ ≤ G.degree w := hdeg₂ w hwS₂ hwu₀
              _ = (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]
              _ ≤ (insert c ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out)).card :=
                Finset.card_le_card hw_sub
              _ ≤ ((B.image fun j : Fin L => p.getVert (j.1 + 1)) ∪ S_out).card + 1 :=
                Finset.card_insert_le _ _
              _ ≤ (B.image fun j : Fin L => p.getVert (j.1 + 1)).card + S_out.card + 1 :=
                Nat.add_le_add_right (Finset.card_union_le _ _) 1
              _ ≤ B.card + S_out.card + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) 1
          have hAB_card : A.card + B.card ≤ L := by
            calc
              A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
              _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
              _ = L := by simp
          change S₂.card < 2 * σ at hS₂_lt
          omega
        · -- Subcase Ib: ONLY u₀ is missing from p.support!
          push Not at hother
          obtain ⟨w0, hw0S, hw0_nmem⟩ := hall
          have hw0_eq : w0 = u₀ := by
            by_contra hne
            exact False.elim (hw0_nmem (hother w0 hw0S hne))
          have hu₀_nmem : u₀ ∉ p.support := hw0_eq ▸ hw0_nmem
          have hS₂_supp_eq : S₂ \ p.support.toFinset = {u₀} := by
            ext z
            simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hzS, hzp⟩
              by_contra hne
              exact False.elim (hzp (hother z hzS hne))
            · rintro rfl
              exact ⟨hu₀, hu₀_nmem⟩
          have hp_supp_S_card : (p.support.toFinset ∩ S₂).card = L := by
            have hc_mem_p : c ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
            have hp_toFinset_card : p.support.toFinset.card = L + 1 := by
              rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
            have hinter : p.support.toFinset ∩ S₂ = p.support.toFinset.erase c := by
              ext x
              simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase]
              constructor
              · rintro ⟨hxp, hxS⟩; exact ⟨fun hxc => hcS₂ (hxc ▸ hxS), hxp⟩
              · rintro ⟨hxc, hxp⟩
                refine ⟨hxp, ?_⟩
                rcases hp_supp x hxp with rfl | hxS
                · exact (hxc rfl).elim
                · exact hxS
            rw [hinter, Finset.card_erase_of_mem hc_mem_p, hp_toFinset_card]
            omega
          have hL_eq : L + 1 = S₂.card := by
            have h2 := Finset.card_sdiff_add_card_inter S₂ p.support.toFinset
            rw [hS₂_supp_eq, Finset.card_singleton, Finset.inter_comm, hp_supp_S_card] at h2
            omega
          change S₂.card < 2 * σ at hS₂_lt
          have hL_lt : L ≤ 2 * σ - 2 := by omega
          have h_all_mem_p : ∀ z ∈ S₂, z ≠ u₀ → z ∈ p.support := by
            intro z hzS hzu
            exact hother z hzS hzu
          have hv_end_nbr_supp : ∀ z ∈ G.neighborFinset v_end, z ∈ p.support := by
            intro z hz
            by_contra hzn
            have hadj : G.Adj v_end z := (G.mem_neighborFinset v_end z).mp hz
            have hq_path : (p.concat hadj).IsPath := hp_path.concat hzn hadj
            have hq_supp : ∀ x ∈ (p.concat hadj).support, x = c ∨ x ∈ S₂ := by
              intro x hx
              rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx_eq
              · exact hp_supp x hx
              · rw [hx_eq]; exact hS₂_closed v_end hv_end_S₂ z hadj
            have hle := hmax_L (p.concat hadj) hq_path hq_supp
            simp [hp_len] at hle
          have h_nadj_u0_v_end : ¬ G.Adj u₀ v_end := fun hadj =>
            hu₀_nmem (hv_end_nbr_supp u₀ ((G.mem_neighborFinset v_end u₀).mpr hadj.symm))
          -- u₀ has a neighbor z ∈ S₂ \ {u₀}; hence ∃ k < L with G.Adj u₀ (p.getVert k)
          obtain ⟨z₀, hz₀S, hz₀_ne, hu₀_z₀⟩ := exists_adj_of_mem_compVerts_of_card_ge_two G hS₂_ge2 hu₀
          have hz₀_mem : z₀ ∈ p.support := h_all_mem_p z₀ hz₀S hz₀_ne
          have hno_k_ge2 : ¬ ∃ k : ℕ, 2 ≤ k ∧ k < L ∧ G.Adj u₀ (p.getVert k) := by
            intro ⟨k, hk2, hkL, hu₀k⟩
            let y := p.getVert (k - 1)
            have hy_mem : y ∈ p.support := p.getVert_mem_support (k - 1)
            have hy_nec : y ≠ c := by
              intro hyc
              have h0 : p.getVert 0 = p.getVert (k - 1) := by simpa [y] using hyc.symm
              have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) (by omega) h0
              omega
            have hyS₂ : y ∈ S₂ := by
              rcases hp_supp y hy_mem with hyc | hyS
              · exact (hy_nec hyc).elim
              · exact hyS
            have hy_nu0 : y ≠ u₀ := fun hyu => hu₀_nmem (hyu ▸ hy_mem)
            have hny_u0 : ¬ G.Adj y u₀ := by
              intro hyu
              have h1 : G.Adj u₀ (p.getVert (k - 1)) := hyu.symm
              have h2 : G.Adj u₀ (p.getVert (k - 1 + 1)) := by
                have hk' : k - 1 + 1 = k := by omega
                rw [hk']; exact hu₀k
              obtain ⟨q, hq_path, hq_len, hperm⟩ :=
                splice_between_walk p hp_path hu₀_nmem (k := k - 1) (by omega) h1 h2
              have hq_supp : ∀ x ∈ q.support, x = c ∨ x ∈ S₂ := by
                intro x hx
                rcases List.mem_cons.mp (hperm.subset hx) with rfl | hxp
                · exact Or.inr hu₀
                · exact hp_supp x hxp
              have hle := hmax_L q hq_path hq_supp
              omega
            have hy_nbr_supp : ∀ z ∈ G.neighborFinset y, z ∈ p.support := by
              intro z hz
              have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp hz
              rcases hS₂_closed y hyS₂ z hadj with rfl | hzS₂
              · exact p.start_mem_support
              · by_cases hzu : z = u₀
                · exact False.elim (hny_u0 (hzu ▸ hadj))
                · exact h_all_mem_p z hzS₂ hzu
            let A : Finset ℕ := (Finset.range L).filter fun j => G.Adj v_end (p.getVert j)
            let B : Finset ℕ := (Finset.range L).filter fun j =>
              (j < k ∧ 1 ≤ j ∧ G.Adj y (p.getVert (j - 1))) ∨
              (k ≤ j ∧ j + 1 < L ∧ G.Adj y (p.getVert (j + 1)))
            have hv_sub : G.neighborFinset v_end ⊆ A.image p.getVert := by
              intro z hz
              have hadj : G.Adj v_end z := (G.mem_neighborFinset v_end z).mp hz
              obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hv_end_nbr_supp z hz)
              have hm_le : m ≤ p.length := by have := p.length_support; omega
              have hm_ne : m ≠ p.length := by
                rintro rfl
                have hzeq : z = v_end := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_length]
                exact (G.ne_of_adj hadj).symm hzeq
              refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
              · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
              · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
            have hσ_A : σ ≤ A.card := by
              calc
                σ ≤ G.degree v_end := hdeg₂ v_end hv_end_S₂ hv_end_nu0
                _ = (G.neighborFinset v_end).card := by rw [G.card_neighborFinset_eq_degree]
                _ ≤ (A.image p.getVert).card := Finset.card_le_card hv_sub
                _ ≤ A.card := Finset.card_image_le
            have hy_nadj_v_end : ¬ G.Adj y v_end := by
              intro hyv
              have h1 : G.Adj v_end (p.getVert (k - 1)) := hyv.symm
              have h2 : G.Adj u₀ (p.getVert (k - 1 + 1)) := by
                have hk' : k - 1 + 1 = k := by omega
                rw [hk']; exact hu₀k
              let x := p.getVert (k - 1)
              have hx : x ∈ p.support := p.getVert_mem_support (k - 1)
              let p₁ := p.takeUntil x hx
              let p₂ := p.dropUntil x hx
              have hp₁_len : p₁.length = k - 1 := by
                have hget1 : p.getVert p₁.length = p.getVert (k - 1) := p.getVert_length_takeUntil hx
                exact getVert_injOn_of_isPath hp_path (p.length_takeUntil_le_length hx) (by omega) hget1
              have hp_split : p₁.append p₂ = p := Walk.take_spec p hx
              obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
                walk_rotate_contradiction p hp_path hu₀_nmem hp_len p₁ p₂ hp_split
                  (by omega) h1 (by rw [hp₁_len]; exact h2)
              have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S₂ := by
                intro z hz
                rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                · exact Or.inr hu₀
                · exact hp_supp z hzp
              have hle := hmax_L q' hq'_path hq'_supp
              omega
            -- Map every z ∈ N(y) \ {p.getVert k} injectively into B!
            let shiftB : ℕ → ℕ := fun m => if m < k then m + 1 else m - 1
            have hshiftB_inj : ∀ m₁ m₂ : ℕ, m₁ ≠ k → m₁ ≠ k - 1 → m₁ ≤ L - 1 →
                m₂ ≠ k → m₂ ≠ k - 1 → m₂ ≤ L - 1 →
                shiftB m₁ = shiftB m₂ → m₁ = m₂ := by
              intro m₁ m₂ h1k h1km h1L h2k h2km h2L heq
              simp only [shiftB] at heq
              split_ifs at heq with h1 h2 <;> omega
            have hB_ge : σ - 1 ≤ B.card := by
              let M_y : Finset ℕ := (Finset.range L).filter fun m =>
                m ≠ k ∧ m ≠ k - 1 ∧ G.Adj y (p.getVert m)
              have hy_sub_M : (G.neighborFinset y).erase (p.getVert k) ⊆ M_y.image p.getVert := by
                intro z hz
                rw [Finset.mem_erase, G.mem_neighborFinset] at hz
                obtain ⟨hzk, hadj⟩ := hz
                obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hy_nbr_supp z ((G.mem_neighborFinset y z).mpr hadj))
                have hm_le : m ≤ L := by have := p.length_support; omega
                have hget' : p.getVert m = z := (Walk.support_getElem_eq_getVert p hm).symm.trans hget
                have hm_ne_L : m ≠ L := by
                  rintro rfl
                  have hzv : z = v_end := by rw [← hget', ← hp_len, Walk.getVert_length]
                  exact hy_nadj_v_end (hzv ▸ hadj)
                have hm_ne_k : m ≠ k := fun heq => hzk (by rw [← hget', heq])
                have hm_ne_km : m ≠ k - 1 := fun heq =>
                  (G.ne_of_adj hadj) (by rw [← hget', heq])
                refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  hm_ne_k, hm_ne_km, by rwa [hget']⟩, hget'⟩
              have hM_card : σ - 1 ≤ M_y.card := by
                have h1 := Finset.card_le_card hy_sub_M
                have h2 : (G.neighborFinset y).card - 1 ≤ ((G.neighborFinset y).erase (p.getVert k)).card :=
                  Finset.pred_card_le_card_erase
                rw [G.card_neighborFinset_eq_degree] at h2
                have h3 := hdeg₂ y hyS₂ hy_nu0
                have h4 : (M_y.image p.getVert).card ≤ M_y.card := Finset.card_image_le
                omega
              have hM_img_sub : M_y.image shiftB ⊆ B := by
                intro j hj
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
                have hm' := Finset.mem_filter.mp hm
                have hm_lt := Finset.mem_range.mp hm'.1
                obtain ⟨hmk, hmkm, hadj⟩ := hm'.2
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
                · simp only [shiftB]; split_ifs <;> omega
                · simp only [shiftB]
                  split_ifs with hmk'
                  · left
                    refine ⟨by omega, by omega, ?_⟩
                    have heq1 : m + 1 - 1 = m := by omega
                    simpa [heq1] using hadj
                  · right
                    refine ⟨by omega, by omega, ?_⟩
                    have heq2 : m - 1 + 1 = m := by omega
                    simpa [heq2] using hadj
              have hM_inj : Set.InjOn shiftB M_y := by
                intro m₁ hm₁ m₂ hm₂ heq
                have hm₁' := Finset.mem_filter.mp hm₁
                have hm₂' := Finset.mem_filter.mp hm₂
                have hr₁ := Finset.mem_range.mp hm₁'.1
                have hr₂ := Finset.mem_range.mp hm₂'.1
                exact hshiftB_inj m₁ m₂ hm₁'.2.1 hm₁'.2.2.1 (by omega)
                  hm₂'.2.1 hm₂'.2.2.1 (by omega) heq
              have hcB := Finset.card_le_card hM_img_sub
              rw [Finset.card_image_of_injOn hM_inj] at hcB
              omega
            have hAB_disj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro j hjA hjB
              have hjA' : G.Adj v_end (p.getVert j) := (Finset.mem_filter.mp hjA).2
              have hj_ltL : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
              rcases (Finset.mem_filter.mp hjB).2 with ⟨hjk, hj1, hyj1⟩ | ⟨hkj, hj1L, hyj1⟩
              · -- 1 ≤ j < k: path c .. p(j-1) ~ y .. p(j) ~ v_end .. p(k) ~ u₀
                by_cases hjk1 : j = k - 1
                · obtain ⟨W₁, _, W₂, hp_eq, hW₁_len, hW₂_len, hsupp⟩ := walk_split_at p (k - 1) (by omega)
                  have hvL_k1 : G.Adj (p.getVert (k - 1)) v_end := by
                    rw [← hjk1]; exact hjA'.symm
                  have hk_eq : k - 1 + 1 = k := by omega
                  let mid : G.Walk (p.getVert (k - 1)) u₀ :=
                    Walk.cons hvL_k1 (W₂.reverse.concat (by rw [hk_eq]; exact hu₀k.symm))
                  let q : G.Walk c u₀ := W₁.append mid
                  have hq_len : q.length = L + 1 := by
                    simp only [q, mid, Walk.length_append, Walk.length_cons, Walk.length_concat,
                      Walk.length_reverse]
                    omega
                  have hperm : q.support.Perm (u₀ :: p.support) := by
                    have hq_supp : q.support = W₁.support ++ (W₂.support.reverse ++ [u₀]) := by
                      simp only [q, mid, Walk.support_append, Walk.support_cons, List.tail_cons,
                        Walk.support_concat, Walk.support_reverse]
                    rw [hq_supp, hsupp]
                    have hp1 : (W₂.support.reverse ++ [u₀]).Perm (u₀ :: W₂.support) :=
                      (List.perm_append_singleton u₀ _).trans (List.Perm.cons u₀ W₂.support.reverse_perm)
                    exact (List.Perm.append_left W₁.support hp1).trans List.perm_middle
                  have hq_path : q.IsPath := Walk.IsPath.mk'
                    (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                  have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                    intro z hz
                    rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                    · exact Or.inr hu₀
                    · exact hp_supp z hzp
                  have hle := hmax_L q hq_path hq_supp'
                  omega
                · obtain ⟨W₁, _, W₂, _, W₃, hW₁_len, hW₂_len, hW₃_len, hsupp⟩ :=
                    three_split_walk p (a := j - 1) (b := k - 1) (by omega) (by omega)
                  have hja : j - 1 + 1 = j := by omega
                  have hkb : k - 1 + 1 = k := by omega
                  have h_e1 : G.Adj (p.getVert (j - 1)) (p.getVert (k - 1)) := hyj1.symm
                  have h_e2 : G.Adj (p.getVert (j - 1 + 1)) v_end := by rw [hja]; exact hjA'.symm
                  have h_e3 : G.Adj (p.getVert (k - 1 + 1)) u₀ := by rw [hkb]; exact hu₀k.symm
                  let q : G.Walk c u₀ :=
                    W₁.append (Walk.cons h_e1 (W₂.reverse.append (Walk.cons h_e2 (W₃.reverse.concat h_e3))))
                  have hq_len : q.length = L + 1 := by
                    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_concat,
                      Walk.length_reverse]
                    omega
                  have hq_supp : q.support =
                      W₁.support ++ W₂.support.reverse ++ (W₃.support.reverse ++ [u₀]) := by
                    simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons,
                      Walk.support_concat, Walk.support_reverse, List.append_assoc]
                  have hperm : q.support.Perm (u₀ :: p.support) := by
                    rw [hq_supp, hsupp]
                    have hp_mid : (W₁.support ++ W₂.support.reverse ++ (W₃.support.reverse ++ [u₀])).Perm
                        (W₁.support ++ W₂.support ++ (W₃.support ++ [u₀])) := by
                      refine List.Perm.append (List.Perm.append_left W₁.support W₂.support.reverse_perm) ?_
                      exact List.Perm.append W₃.support.reverse_perm (List.Perm.refl _)
                    have hp_end : (W₁.support ++ W₂.support ++ (W₃.support ++ [u₀])).Perm
                        (u₀ :: (W₁.support ++ W₂.support ++ W₃.support)) := by
                      rw [← List.append_assoc]
                      exact List.perm_append_singleton u₀ _
                    exact hp_mid.trans hp_end
                  have hq_path : q.IsPath := Walk.IsPath.mk'
                    (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                  have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                    intro z hz
                    rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                    · exact Or.inr hu₀
                    · exact hp_supp z hzp
                  have hle := hmax_L q hq_path hq_supp'
                  omega
              · -- k ≤ j ∧ j + 1 < L: path c .. p(k-1) ~ p(j+1) .. v_end ~ p(j) .. p(k) ~ u₀
                obtain ⟨W₁, _, W₂, _, W₃, hW₁_len, hW₂_len, hW₃_len, hsupp⟩ :=
                  three_split_walk p (a := k - 1) (b := j) (by omega) (by omega)
                have hkb : k - 1 + 1 = k := by omega
                have h_e1 : G.Adj (p.getVert (k - 1)) (p.getVert (j + 1)) := hyj1
                have h_e2 : G.Adj v_end (p.getVert j) := hjA'
                have h_e3 : G.Adj (p.getVert (k - 1 + 1)) u₀ := by rw [hkb]; exact hu₀k.symm
                let q : G.Walk c u₀ :=
                  W₁.append (Walk.cons h_e1 (W₃.append (Walk.cons h_e2 (W₂.reverse.concat h_e3))))
                have hq_len : q.length = L + 1 := by
                  simp only [q, Walk.length_append, Walk.length_cons, Walk.length_concat,
                    Walk.length_reverse]
                  omega
                have hq_supp : q.support =
                    W₁.support ++ W₃.support ++ (W₂.support.reverse ++ [u₀]) := by
                  simp only [q, Walk.support_append, Walk.support_cons, List.tail_cons,
                    Walk.support_concat, Walk.support_reverse, List.append_assoc]
                have hperm : q.support.Perm (u₀ :: p.support) := by
                  rw [hq_supp, hsupp]
                  have h1 : (W₁.support ++ W₃.support ++ (W₂.support.reverse ++ [u₀])).Perm
                      (W₁.support ++ W₃.support ++ (W₂.support ++ [u₀])) :=
                    List.Perm.append_left _ (List.Perm.append W₂.support.reverse_perm (List.Perm.refl _))
                  have h2 : (W₁.support ++ W₃.support ++ (W₂.support ++ [u₀])).Perm
                      ((W₁.support ++ W₂.support ++ W₃.support) ++ [u₀]) := by
                    have hswap : (W₃.support ++ W₂.support).Perm (W₂.support ++ W₃.support) :=
                      List.perm_append_comm
                    have h3 := List.Perm.append_left W₁.support hswap
                    simpa [List.append_assoc] using List.Perm.append h3 (List.Perm.refl [u₀])
                  exact (h1.trans h2).trans (List.perm_append_singleton u₀ _)
                have hq_path : q.IsPath := Walk.IsPath.mk'
                  (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                  intro z hz
                  rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                  · exact Or.inr hu₀
                  · exact hp_supp z hzp
                have hle := hmax_L q hq_path hq_supp'
                omega
            have hAB_card : A.card + B.card ≤ L := by
              calc
                A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
                _ ≤ (Finset.range L).card := Finset.card_le_card (Finset.union_subset
                  (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                _ = L := Finset.card_range L
            omega
          -- Now ¬ ∃ k ≥ 2, k < L, G.Adj u₀ (p.getVert k)
          -- Extract index k₀ for z₀ ∈ p.support
          obtain ⟨k₀, hk₀, hget₀⟩ := List.mem_iff_getElem.mp hz₀_mem
          have hk₀_le : k₀ ≤ L := by have := p.length_support; omega
          have hz₀_get : p.getVert k₀ = z₀ := (Walk.support_getElem_eq_getVert p hk₀).symm.trans hget₀
          have hk₀_ne0 : k₀ ≠ 0 := by
            rintro rfl
            have hz₀c : z₀ = c := by rw [← hz₀_get, Walk.getVert_zero]
            exact hcS₂ (hz₀c ▸ hz₀S)
          have hk₀_neL : k₀ ≠ L := by
            rintro rfl
            have hz₀v : z₀ = v_end := by rw [← hz₀_get, ← hp_len, Walk.getVert_length]
            exact h_nadj_u0_v_end (hz₀v ▸ hu₀_z₀)
          have hk₀_eq1 : k₀ = 1 := by
            by_contra hne1
            exact hno_k_ge2 ⟨k₀, by omega, by omega, by rw [hz₀_get]; exact hu₀_z₀⟩
          have hu₀_v1 : G.Adj u₀ (p.getVert 1) := by
            rw [← hk₀_eq1, hz₀_get]; exact hu₀_z₀
          have hncu0 : ¬ G.Adj c u₀ := by
            intro hcu0
            have h1 : G.Adj u₀ (p.getVert 0) := by simpa using hcu0.symm
            obtain ⟨q, hq_path, hq_len, hperm⟩ :=
              splice_between_walk p hp_path hu₀_nmem (k := 0) (by omega) h1 hu₀_v1
            have hq_supp : ∀ x ∈ q.support, x = c ∨ x ∈ S₂ := by
              intro x hx
              rcases List.mem_cons.mp (hperm.subset hx) with rfl | hxp
              · exact Or.inr hu₀
              · exact hp_supp x hxp
            have hle := hmax_L q hq_path hq_supp
            omega
          have hu₀_only_v1 : ∀ z : α, G.Adj u₀ z → z = p.getVert 1 := by
            intro z huz
            rcases hS₂_closed u₀ hu₀ z huz with rfl | hzS₂
            · exact (hncu0 huz.symm).elim
            · have hzu0 : z ≠ u₀ := (G.ne_of_adj huz).symm
              obtain ⟨m, hm, hgetm⟩ := List.mem_iff_getElem.mp (h_all_mem_p z hzS₂ hzu0)
              have hm_le : m ≤ L := by have := p.length_support; omega
              have hzm : p.getVert m = z := (Walk.support_getElem_eq_getVert p hm).symm.trans hgetm
              have hm_ne0 : m ≠ 0 := by
                rintro rfl
                exact hcS₂ ((by simpa using hzm.symm) ▸ hzS₂)
              have hm_neL : m ≠ L := by
                rintro rfl
                have hzv : z = v_end := by rw [← hzm, ← hp_len, Walk.getVert_length]
                exact h_nadj_u0_v_end (hzv ▸ huz)
              have hm_eq1 : m = 1 := by
                by_contra hm1
                exact hno_k_ge2 ⟨m, by omega, by omega, by rw [hzm]; exact huz⟩
              rw [← hzm, hm_eq1]
          have h2leL : 2 ≤ L := by
            by_contra hlt2
            have hL1 : L = 1 := by omega
            have hv_eq1 : v_end = p.getVert 1 := by rw [← hL1, ← hp_len, Walk.getVert_length]
            exact h_nadj_u0_v_end (hv_eq1 ▸ hu₀_v1)
          by_cases hL2 : L = 2
          · -- S₂.card = 3, L = 2, v_end = p.getVert 2, σ ≤ deg(v_end) and N(v_end) ⊆ {c, v₁} => σ ≤ 2 and c ~ v_end!
            have hv_sub2 : G.neighborFinset v_end ⊆ {c, p.getVert 1} := by
              intro z hz
              have hzp := hv_end_nbr_supp z hz
              obtain ⟨m, hm, hgetm⟩ := List.mem_iff_getElem.mp hzp
              have hm_le : m ≤ 2 := by have := p.length_support; omega
              have hzm : p.getVert m = z := (Walk.support_getElem_eq_getVert p hm).symm.trans hgetm
              have hm_ne2 : m ≠ 2 := by
                rintro rfl
                have hzv : z = v_end := by rw [← hzm, show (2 : ℕ) = p.length by omega, Walk.getVert_length]
                exact (G.ne_of_adj ((G.mem_neighborFinset v_end z).mp hz)).symm hzv
              rw [Finset.mem_insert, Finset.mem_singleton]
              rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
              · left; simpa using hzm.symm
              · right; exact hzm.symm
            have hcv2 : G.Adj c v_end := by
              by_contra hncv
              have hv_sub1 : G.neighborFinset v_end ⊆ {p.getVert 1} := by
                intro z hz
                rcases Finset.mem_insert.mp (hv_sub2 hz) with hzc | hmem
                · rw [hzc] at hz; exact False.elim (hncv ((G.mem_neighborFinset v_end c).mp hz).symm)
                · exact hmem
              have hcard_le : G.degree v_end ≤ 1 := by
                rw [← G.card_neighborFinset_eq_degree]
                exact le_trans (Finset.card_le_card hv_sub1) (Finset.card_singleton _).le
              have hpos_σ : 0 < σ := secondSmallestDegree_pos_of_connected G h
              have hdeg_v : σ ≤ G.degree v_end := hdeg₂ v_end hv_end_S₂ hv_end_nu0
              have h_s2_le : S₂.card ≤ 3 := by omega
              -- Wait: if σ = 1, Card ≤ 2σ - 1 = 1, contradicting 2 ≤ S₂.card! So σ ≥ 2, impossible!
              omega
            obtain ⟨_, _, P_tail, _, hPtail_len, _, _⟩ := walk_tail_of_pos p (by omega)
            have hv1v2 : G.Adj (p.getVert 1) v_end := by
              have h12 : G.Adj (p.getVert 1) (p.getVert 2) := by
                cases p with
                | nil => simp [hL2] at hp_len
                | cons _ q =>
                    cases q with
                    | nil => simp [hL2] at hp_len
                    | cons h12 _ => simpa using h12
              rwa [show p.getVert 2 = v_end from by rw [← hL2, ← hp_len, Walk.getVert_length]] at h12
            let q : G.Walk c u₀ := Walk.cons hcv2 (Walk.cons hv1v2.symm (Walk.cons hu₀_v1.symm .nil))
            have hq_len : q.length = 3 := rfl
            have hv1_ne_c : p.getVert 1 ≠ c := by
              intro h1c
              have h1_le : 1 ≤ p.length := by rw [hp_len]; omega
              have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) h1_le (by simpa using h1c.symm)
              omega
            have hq_path : q.IsPath := by
              refine Walk.IsPath.mk' ?_
              have hne_cv : c ≠ v_end := G.ne_of_adj hcv2
              have hne_cu' : c ≠ u₀ := fun h => hcS₂ (h ▸ hu₀)
              have hne_v1v : v_end ≠ p.getVert 1 := (G.ne_of_adj hv1v2).symm
              have hne_vu : v_end ≠ u₀ := hv_end_nu0
              have hne_v1u : p.getVert 1 ≠ u₀ := (G.ne_of_adj hu₀_v1).symm
              simp [q, hne_cv, hv1_ne_c.symm, hne_cu', hne_v1v, hne_vu, hne_v1u]
            have hq_supp : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
              intro z hz
              simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr hv_end_S₂
              · rcases hp_supp _ (p.getVert_mem_support 1) with heq | hm
                · exact (hv1_ne_c heq).elim
                · exact Or.inr hm
              · exact Or.inr hu₀
            have hle := hmax_L q hq_path hq_supp
            omega
          · -- 3 ≤ L: apply Theorem 1 (`cut_vertex_at_most_two_components`) at v₁ := p.getVert 1!
            have h3leL : 3 ≤ L := by omega
            let v₁ := p.getVert 1
            have h1_le : 1 ≤ p.length := by rw [hp_len]; omega
            have hv1_ne_c : v₁ ≠ c := by
              intro h1c
              have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) h1_le (by simpa [v₁] using h1c.symm)
              omega
            have hv1_ne_u0 : v₁ ≠ u₀ := (G.ne_of_adj hu₀_v1).symm
            have hv1_ne_vend : v₁ ≠ v_end := by
              intro h1v
              have h0 : p.getVert 1 = p.getVert p.length := by simpa [v₁] using h1v
              have heq := getVert_injOn_of_isPath hp_path (by omega) le_rfl h0
              omega
            let H1 := G.induce {v : α | v ≠ v₁}
            have h_cut_v1 := cut_vertex_at_most_two_components G h hσ v₁
              ⟨c, hv1_ne_c.symm⟩ ⟨u₀, hv1_ne_u0.symm⟩ ⟨v_end, hv1_ne_vend.symm⟩
            dsimp only at h_cut_v1
            have hcu_ne : H1.connectedComponentMk ⟨c, hv1_ne_c.symm⟩ ≠
                H1.connectedComponentMk ⟨u₀, hv1_ne_u0.symm⟩ := by
              intro heq
              obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
              have hstep : ∀ {x y : {v : α // v ≠ v₁}}, H1.Walk x y → x.1 = u₀ → y.1 = u₀ := by
                intro x y q' hxu
                induction q' with
                | nil => exact hxu
                | @cons a b _ hab _ ih =>
                    have hadj : G.Adj a.1 b.1 := hab
                    have ha_u0 : a.1 = u₀ := hxu
                    have hb_v1 : b.1 = v₁ := hu₀_only_v1 b.1 (ha_u0 ▸ hadj)
                    exact False.elim (b.2 hb_v1)
              exact hv1_ne_c (by have hcu : c = u₀ := hstep q.reverse rfl; exact False.elim (hcS₂ (hcu ▸ hu₀)))
            have huv_ne : H1.connectedComponentMk ⟨u₀, hv1_ne_u0.symm⟩ ≠
                H1.connectedComponentMk ⟨v_end, hv1_ne_vend.symm⟩ := by
              intro heq
              obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
              have hstep : ∀ {x y : {v : α // v ≠ v₁}}, H1.Walk x y → x.1 = u₀ → y.1 = u₀ := by
                intro x y q' hxu
                induction q' with
                | nil => exact hxu
                | @cons a b _ hab _ ih =>
                    have hadj : G.Adj a.1 b.1 := hab
                    have hb_v1 : b.1 = v₁ := hu₀_only_v1 b.1 (hxu ▸ hadj)
                    exact False.elim (b.2 hb_v1)
              exact hv_end_nu0 (hstep q rfl)
            have h_cv_reach : H1.Reachable ⟨c, hv1_ne_c.symm⟩ ⟨v_end, hv1_ne_vend.symm⟩ := by
              rcases h_cut_v1 with hcu | hcv | huv
              · exact False.elim (hcu_ne hcu)
              · exact ConnectedComponent.eq.mp hcv
              · exact False.elim (huv_ne huv)
            -- Any walk from c to v_end in H1 must contain a first step c ~ z with z ∈ S₂ \ {v₁, u₀}
            obtain ⟨q_cv⟩ := h_cv_reach
            have hc_adj_S2 : ∃ z ∈ S₂, z ≠ v₁ ∧ z ≠ u₀ ∧ G.Adj c z := by
              let S₁ := compVerts G c C₁
              have hwalk : ∀ {x y : {v : α // v ≠ v₁}} (q : H1.Walk x y),
                  (x.1 = c ∨ x.1 ∈ S₁) → y.1 ∈ S₂ → ∃ z ∈ S₂, z ≠ v₁ ∧ z ≠ u₀ ∧ G.Adj c z := by
                intro x y q hx hy
                induction q with
                | nil =>
                    rcases hx with hxc | hxS₁
                    · exact False.elim (hcS₂ (hxc ▸ hy))
                    · exact False.elim (Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hxS₁ hy)
                | @cons a b d hab q' ih =>
                    have hadj : G.Adj a.1 b.1 := hab
                    by_cases hbS2 : b.1 ∈ S₂
                    · by_cases ha_c : a.1 = c
                      · have hbu : b.1 ≠ u₀ := fun hbu => hncu0 (ha_c ▸ hbu ▸ hadj)
                        exact ⟨b.1, hbS2, b.2, hbu, ha_c ▸ hadj⟩
                      · rcases hx with hxa | haS₁
                        · exact (ha_c hxa).elim
                        · rcases compVerts_closed C₁ haS₁ hadj with hbc | hbS₁
                          · rw [hbc] at hbS2; exact (hcS₂ hbS2).elim
                          · exact False.elim (Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hbS₁ hbS2)
                    · refine ih ?_ hy
                      rcases hx with hac | haS₁
                      · have hb_ne : b.1 ≠ c := by rw [← hac]; exact (G.ne_of_adj hadj).symm
                        rcases hcover b.1 with hbc | hbS₁ | hbS2'
                        · exact (hb_ne hbc).elim
                        · exact Or.inr hbS₁
                        · exact (hbS2 hbS2').elim
                      · rcases compVerts_closed C₁ haS₁ hadj with hbc | hbS₁
                        · exact Or.inl hbc
                        · exact Or.inr hbS₁
              exact hwalk q_cv (Or.inl rfl) hv_end_S₂
            obtain ⟨z_r, hz_rS₂, hz_rv1, hz_ru0, hcz_r⟩ := hc_adj_S2
            obtain ⟨r, hr, hgetr⟩ := List.mem_iff_getElem.mp (h_all_mem_p z_r hz_rS₂ hz_ru0)
            have hr_le : r ≤ L := by have := p.length_support; omega
            have hzr_get : p.getVert r = z_r := (Walk.support_getElem_eq_getVert p hr).symm.trans hgetr
            have hr_ne0 : r ≠ 0 := by
              rintro rfl; exact (G.ne_of_adj hcz_r).symm (by simpa using hzr_get.symm)
            have hr_ne1 : r ≠ 1 := fun h1 => hz_rv1 (by rw [← hzr_get, h1])
            have hcr : G.Adj c (p.getVert r) := by rw [hzr_get]; exact hcz_r
            by_cases hrL : r = L
            · have hcv_end : G.Adj c v_end := by
                have heq : p.getVert r = v_end := by rw [hrL, ← hp_len, Walk.getVert_length]
                rwa [← heq]
              obtain ⟨v1_v, _, P_tail, hv1_eq, hPtail_len, hsupp_p, _⟩ := walk_tail_of_pos p (by omega)
              let q : G.Walk c u₀ := Walk.cons hcv_end (P_tail.reverse.concat (by rw [hv1_eq]; exact hu₀_v1.symm))
              have hq_len : q.length = L + 1 := by
                simp only [q, Walk.length_cons, Walk.length_concat, Walk.length_reverse]
                omega
              have hperm : q.support.Perm (u₀ :: p.support) := by
                have hq_supp : q.support = c :: (P_tail.support.reverse ++ [u₀]) := by
                  simp only [q, Walk.support_cons, Walk.support_concat, Walk.support_reverse]
                rw [hq_supp, hsupp_p]
                have h1 : (P_tail.support.reverse ++ [u₀]).Perm (u₀ :: P_tail.support) :=
                  (List.perm_append_singleton u₀ _).trans (List.Perm.cons u₀ P_tail.support.reverse_perm)
                exact (List.Perm.cons c h1).trans (List.Perm.swap u₀ c P_tail.support)
              have hq_path : q.IsPath := Walk.IsPath.mk'
                (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
              have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                intro z hz
                rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                · exact Or.inr hu₀
                · exact hp_supp z hzp
              have hle := hmax_L q hq_path hq_supp'
              omega
            · -- 2 ≤ r < L: disjoint A, B ⊆ ((Finset.range L).erase 0).erase (r - 1) gives 2σ - 3 ≤ L - 2 ≤ 2σ - 4!
              have hr_ge2 : 2 ≤ r := by omega
              have hr_ltL : r < L := by omega
              let U : Finset ℕ := ((Finset.range L).erase 0).erase (r - 1)
              have hU_card : U.card = L - 2 := by
                dsimp only [U]
                have h0_mem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
                have hr1_mem : r - 1 ∈ (Finset.range L).erase 0 :=
                  Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
                rw [Finset.card_erase_of_mem hr1_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range]
                omega
              let A : Finset ℕ := U.filter fun j => G.Adj v_end (p.getVert j)
              let B : Finset ℕ := U.filter fun j =>
                (2 ≤ j ∧ j ≤ r - 2 ∧ G.Adj (p.getVert (r - 1)) (p.getVert (j - 1))) ∨
                (r ≤ j ∧ j + 1 < L ∧ G.Adj (p.getVert (r - 1)) (p.getVert (j + 1)))
              have hncv_end : ¬ G.Adj c v_end := by
                intro hcv_end
                obtain ⟨v1_v, _, P_tail, hv1_eq, hPtail_len, hsupp_p, _⟩ := walk_tail_of_pos p (by omega)
                let q : G.Walk c u₀ := Walk.cons hcv_end (P_tail.reverse.concat (by rw [hv1_eq]; exact hu₀_v1.symm))
                have hq_len : q.length = L + 1 := by
                  simp only [q, Walk.length_cons, Walk.length_concat, Walk.length_reverse]
                  omega
                have hperm : q.support.Perm (u₀ :: p.support) := by
                  have hq_supp : q.support = c :: (P_tail.support.reverse ++ [u₀]) := by
                    simp only [q, Walk.support_cons, Walk.support_concat, Walk.support_reverse]
                  rw [hq_supp, hsupp_p]
                  have h1 : (P_tail.support.reverse ++ [u₀]).Perm (u₀ :: P_tail.support) :=
                    (List.perm_append_singleton u₀ _).trans (List.Perm.cons u₀ P_tail.support.reverse_perm)
                  exact (List.Perm.cons c h1).trans (List.Perm.swap u₀ c P_tail.support)
                have hq_path : q.IsPath := Walk.IsPath.mk'
                  (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                  intro z hz
                  rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                  · exact Or.inr hu₀
                  · exact hp_supp z hzp
                have hle := hmax_L q hq_path hq_supp'
                omega
              have hnv_end_r1 : ¬ G.Adj v_end (p.getVert (r - 1)) := by
                intro hv_r1
                obtain ⟨v1_v, _, P_tail, hv1_eq, hP_len_eq, hsupp_p, hP_get⟩ := walk_tail_of_pos p (by omega)
                obtain ⟨T₁, _, T₂, _, hT₁_len, hT₂_len, hT_supp⟩ :=
                  walk_split_at P_tail (r - 2) (by omega)
                have hr1_eq : P_tail.getVert (r - 2) = p.getVert (r - 1) := by
                  rw [hP_get]; congr 1; omega
                have hr_eq : P_tail.getVert (r - 2 + 1) = p.getVert r := by
                  rw [hP_get]; congr 1; omega
                have hcr' : G.Adj c (P_tail.getVert (r - 2 + 1)) := by rwa [hr_eq]
                have h_vr1_vend : G.Adj v_end (P_tail.getVert (r - 2)) := by rwa [hr1_eq]
                let q : G.Walk c u₀ :=
                  Walk.cons hcr' (T₂.append (Walk.cons h_vr1_vend (T₁.reverse.concat (by rw [hv1_eq]; exact hu₀_v1.symm))))
                have hq_len : q.length = L + 1 := by
                  simp only [q, Walk.length_cons, Walk.length_append, Walk.length_concat,
                    Walk.length_reverse]
                  omega
                have hperm : q.support.Perm (u₀ :: p.support) := by
                  have hq_supp : q.support = c :: (T₂.support ++ (T₁.support.reverse ++ [u₀])) := by
                    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_concat,
                      Walk.support_reverse, List.tail_cons]
                  rw [hq_supp, hsupp_p, hT_supp]
                  have h1 : (T₂.support ++ (T₁.support.reverse ++ [u₀])).Perm
                      (u₀ :: (T₁.support ++ T₂.support)) := by
                    have ha : (T₂.support ++ (T₁.support.reverse ++ [u₀])).Perm
                        (T₂.support ++ (T₁.support ++ [u₀])) :=
                      List.Perm.append_left _ (List.Perm.append T₁.support.reverse_perm (List.Perm.refl _))
                    have hb : (T₂.support ++ (T₁.support ++ [u₀])).Perm
                        ((T₁.support ++ T₂.support) ++ [u₀]) := by
                      have := List.Perm.append (List.perm_append_comm : (T₂.support ++ T₁.support).Perm _) (List.Perm.refl [u₀])
                      simpa [List.append_assoc] using this
                    exact (ha.trans hb).trans (List.perm_append_singleton u₀ _)
                  exact (List.Perm.cons c h1).trans (List.Perm.swap u₀ c _)
                have hq_path : q.IsPath := Walk.IsPath.mk'
                  (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                  intro z hz
                  rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                  · exact Or.inr hu₀
                  · exact hp_supp z hzp
                have hle := hmax_L q hq_path hq_supp'
                omega
              have hv_end_sub_A : G.neighborFinset v_end ⊆ A.image p.getVert := by
                intro z hz
                have hadj : G.Adj v_end z := (G.mem_neighborFinset v_end z).mp hz
                obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hv_end_nbr_supp z hz)
                have hm_le : m ≤ L := by have := p.length_support; omega
                have hm_get : p.getVert m = z := (Walk.support_getElem_eq_getVert p hm).symm.trans hget
                have hm_ne0 : m ≠ 0 := by
                  rintro rfl
                  have hzc : z = c := by simpa using hm_get.symm
                  exact hncv_end (hzc ▸ hadj.symm)
                have hm_neL : m ≠ L := by
                  rintro rfl
                  have hzv : z = v_end := by rw [← hm_get, ← hp_len, Walk.getVert_length]
                  exact (G.ne_of_adj hadj).symm hzv
                have hm_ner1 : m ≠ r - 1 := fun heq => hnv_end_r1 (by rw [← heq, hm_get]; exact hadj)
                exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm_ner1,
                  Finset.mem_erase.mpr ⟨hm_ne0, Finset.mem_range.mpr (by omega)⟩⟩,
                  by rwa [hm_get]⟩, hm_get⟩
              have hσ_A : σ ≤ A.card := by
                calc
                  σ ≤ G.degree v_end := hdeg₂ v_end hv_end_S₂ hv_end_nu0
                  _ = (G.neighborFinset v_end).card := by rw [G.card_neighborFinset_eq_degree]
                  _ ≤ (A.image p.getVert).card := Finset.card_le_card hv_end_sub_A
                  _ ≤ A.card := Finset.card_image_le
              -- Map N(p.getVert (r - 1)) \ {c, u₀, p.getVert (r - 2), p.getVert r} into B
              let yr1 := p.getVert (r - 1)
              have hyr1_mem : yr1 ∈ p.support := p.getVert_mem_support (r - 1)
              have hyr1_nec : yr1 ≠ c := by
                intro h0c
                have hr1_le : r - 1 ≤ p.length := by rw [hp_len]; omega
                have heq := getVert_injOn_of_isPath hp_path (Nat.zero_le _) hr1_le (by simpa [yr1] using h0c.symm)
                omega
              have hyr1_S₂ : yr1 ∈ S₂ := by
                rcases hp_supp yr1 hyr1_mem with hyc | hm
                · exact (hyr1_nec hyc).elim
                · exact hm
              have hyr1_nu0 : yr1 ≠ u₀ := fun hu => hu₀_nmem (hu ▸ hyr1_mem)
              -- Excluded neighbor set of yr1: if r = 2, {c, u₀, p.getVert 2}; if r ≥ 3, {c, p.getVert (r - 2), p.getVert r}
              let excl : Finset α :=
                if r = 2 then {c, u₀, p.getVert r}
                else {c, p.getVert (r - 2), p.getVert r}
              have hexcl_card : excl.card ≤ 3 := by
                dsimp only [excl]
                split_ifs
                · refine le_trans (Finset.card_insert_le _ _) ?_
                  exact Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans (by simp)
                · refine le_trans (Finset.card_insert_le _ _) ?_
                  exact Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans (by simp)
              let shiftR : ℕ → ℕ := fun m => if m < r then m + 1 else m - 1
              have hB_ge : σ - 3 ≤ B.card := by
                let M_r : Finset ℕ := (Finset.range L).filter fun m =>
                  m ≠ 0 ∧ m ≠ r - 1 ∧ m ≠ r ∧
                  (r = 2 → m ≠ r - 2) ∧ (3 ≤ r → m ≠ r - 2) ∧ G.Adj yr1 (p.getVert m)
                have hyr1_sub_M : (G.neighborFinset yr1 \ excl) ⊆ M_r.image p.getVert := by
                  intro z hz
                  rw [Finset.mem_sdiff, G.mem_neighborFinset] at hz
                  obtain ⟨hadj, hnex⟩ := hz
                  have hz_nc : z ≠ c := fun hzc => hnex (by
                    dsimp only [excl]; split_ifs <;> simp [hzc])
                  have hz_nu0 : z ≠ u₀ := by
                    intro hzu
                    rw [hzu] at hadj
                    have h1 := hu₀_only_v1 yr1 hadj.symm
                    have hreq2 : r = 2 := by
                      have := getVert_injOn_of_isPath hp_path (by omega) (by omega) h1
                      omega
                    exact hnex (by dsimp only [excl]; simp only [hreq2, ↓reduceIte]; simp [hzu])
                  have hz_S₂ : z ∈ S₂ := by
                    rcases hS₂_closed yr1 hyr1_S₂ z hadj with rfl | hzS
                    · exact (hz_nc rfl).elim
                    · exact hzS
                  obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (h_all_mem_p z hz_S₂ hz_nu0)
                  have hm_le : m ≤ L := by have := p.length_support; omega
                  have hm_get : p.getVert m = z := (Walk.support_getElem_eq_getVert p hm).symm.trans hget
                  have hm_neL : m ≠ L := by
                    rintro rfl
                    have hzv : z = v_end := by rw [← hm_get, ← hp_len, Walk.getVert_length]
                    exact hnv_end_r1 (show G.Adj v_end yr1 from hzv ▸ hadj.symm)
                  have hm_ne0 : m ≠ 0 := by
                    rintro rfl
                    have hzc : z = c := by simpa using hm_get.symm
                    exact hz_nc hzc
                  have hm_ner1 : m ≠ r - 1 := fun heq => (G.ne_of_adj hadj) (by rw [← hm_get, heq])
                  have hm_ner : m ≠ r := fun heq => hnex (by
                    dsimp only [excl]; split_ifs <;> simp [← hm_get, heq])
                  have hm_ner2 : m ≠ r - 2 := by
                    intro heq
                    by_cases hr2 : r = 2
                    · exact hm_ne0 (by omega)
                    · exact hnex (by dsimp only [excl]; simp only [hr2, ↓reduceIte]; simp [← hm_get, heq])
                  exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                    hm_ne0, hm_ner1, hm_ner, fun _ => hm_ner2, fun _ => hm_ner2, by rwa [hm_get]⟩, hm_get⟩
                have hM_card : σ - 3 ≤ M_r.card := by
                  have h1 := Finset.card_le_card hyr1_sub_M
                  have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset yr1) excl
                  have hinter : (G.neighborFinset yr1 ∩ excl).card ≤ 3 :=
                    le_trans (Finset.card_le_card Finset.inter_subset_right) hexcl_card
                  rw [G.card_neighborFinset_eq_degree] at h2
                  have h3 := hdeg₂ yr1 hyr1_S₂ hyr1_nu0
                  have h4 : (M_r.image p.getVert).card ≤ M_r.card := Finset.card_image_le
                  omega
                have hM_img_sub : M_r.image shiftR ⊆ B := by
                  intro j hj
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
                  have hm' := Finset.mem_filter.mp hm
                  have hr_lt := Finset.mem_range.mp hm'.1
                  obtain ⟨hm0, hmr1, hmr, hmr2a, hmr2b, hadj⟩ := hm'.2
                  have hm_ne_r2 : m ≠ r - 2 := if hr2 : r = 2 then hmr2a hr2 else hmr2b (by omega)
                  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                    Finset.mem_range.mpr ?_⟩⟩, ?_⟩
                  · simp only [shiftR]; split_ifs <;> omega
                  · simp only [shiftR]; split_ifs <;> omega
                  · simp only [shiftR]; split_ifs <;> omega
                  · simp only [shiftR]
                    split_ifs with hmr_lt
                    · left
                      refine ⟨by omega, by omega, ?_⟩
                      have heq1 : m + 1 - 1 = m := by omega
                      simpa [heq1] using hadj
                    · right
                      refine ⟨by omega, by omega, ?_⟩
                      have heq2 : m - 1 + 1 = m := by omega
                      simpa [heq2] using hadj
                have hM_inj : Set.InjOn shiftR M_r := by
                  intro m₁ hm₁ m₂ hm₂ heq
                  have hm₁' := (Finset.mem_filter.mp hm₁).2
                  have hm₂' := (Finset.mem_filter.mp hm₂).2
                  simp only [shiftR] at heq
                  split_ifs at heq with h1 h2 <;> omega
                have hcB := Finset.card_le_card hM_img_sub
                rw [Finset.card_image_of_injOn hM_inj] at hcB
                omega
              have hAB_disj : Disjoint A B := by
                rw [Finset.disjoint_left]
                intro j hjA hjB
                have hjU := (Finset.mem_filter.mp hjA).1
                have hj_ner1 : j ≠ r - 1 := (Finset.mem_erase.mp hjU).1
                have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hjU).2).1
                have hj_ltL : j < L := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hjU).2).2
                have hjA' : G.Adj v_end (p.getVert j) := (Finset.mem_filter.mp hjA).2
                obtain ⟨v1_v, _, P_tail, hv1_eq, hP_len_eq, hsupp_p, hP_get⟩ := walk_tail_of_pos p (by omega)
                rcases (Finset.mem_filter.mp hjB).2 with ⟨hj2, hjr2, hyj1⟩ | ⟨hrj, hj1L, hyj1⟩
                · -- 2 ≤ j ≤ r - 2: P_tail split at (j - 2) and (r - 2)
                  obtain ⟨S_st, _, S_mid, _, S_end, _, _, _, hT_supp⟩ :=
                    three_split_walk P_tail (a := j - 2) (b := r - 2) (by omega) (by omega)
                  have ha1 : P_tail.getVert (j - 2) = p.getVert (j - 1) := by rw [hP_get]; congr 1; omega
                  have ha2 : P_tail.getVert (j - 2 + 1) = p.getVert j := by rw [hP_get]; congr 1; omega
                  have hb1 : P_tail.getVert (r - 2) = p.getVert (r - 1) := by rw [hP_get]; congr 1; omega
                  have hb2 : P_tail.getVert (r - 2 + 1) = p.getVert r := by rw [hP_get]; congr 1; omega
                  have h_cr : G.Adj c (P_tail.getVert (r - 2 + 1)) := by rw [hb2]; exact hcr
                  have h_vj : G.Adj v_end (P_tail.getVert (j - 2 + 1)) := by rw [ha2]; exact hjA'
                  have h_vr1 : G.Adj (P_tail.getVert (r - 2)) (P_tail.getVert (j - 2)) := by
                    rw [hb1, ha1]; exact hyj1
                  let q : G.Walk c u₀ :=
                    Walk.cons h_cr (S_end.append (Walk.cons h_vj (S_mid.append (Walk.cons h_vr1
                      (S_st.reverse.concat (by rw [hv1_eq]; exact hu₀_v1.symm))))))
                  have hq_len : q.length = L + 1 := by
                    simp only [q, Walk.length_cons, Walk.length_append, Walk.length_concat,
                      Walk.length_reverse]
                    omega
                  have hq_supp : q.support =
                      c :: (S_end.support ++ S_mid.support ++ (S_st.support.reverse ++ [u₀])) := by
                    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_concat,
                      Walk.support_reverse, List.tail_cons, List.append_assoc]
                  have hperm : q.support.Perm (u₀ :: p.support) := by
                    rw [hq_supp, hsupp_p, hT_supp]
                    have h1 : (S_end.support ++ S_mid.support ++ (S_st.support.reverse ++ [u₀])).Perm
                        (S_end.support ++ S_mid.support ++ (S_st.support ++ [u₀])) :=
                      List.Perm.append_left _ (List.Perm.append S_st.support.reverse_perm (List.Perm.refl _))
                    have h2 : (S_end.support ++ S_mid.support ++ (S_st.support ++ [u₀])).Perm
                        ((S_st.support ++ S_mid.support ++ S_end.support) ++ [u₀]) := by
                      have hswap : (S_end.support ++ S_mid.support ++ S_st.support).Perm
                          (S_st.support ++ S_mid.support ++ S_end.support) := by
                        have ha : (S_end.support ++ S_mid.support ++ S_st.support).Perm
                            (S_st.support ++ (S_end.support ++ S_mid.support)) := List.perm_append_comm
                        have hb : (S_st.support ++ (S_end.support ++ S_mid.support)).Perm
                            (S_st.support ++ (S_mid.support ++ S_end.support)) :=
                          List.Perm.append_left _ List.perm_append_comm
                        simpa [List.append_assoc] using ha.trans hb
                      simpa [List.append_assoc] using List.Perm.append hswap (List.Perm.refl [u₀])
                    exact (List.Perm.cons c (h1.trans (h2.trans (List.perm_append_singleton u₀ _)))).trans
                      (List.Perm.swap u₀ c _)
                  have hq_path : q.IsPath := Walk.IsPath.mk'
                    (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                  have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                    intro z hz
                    rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                    · exact Or.inr hu₀
                    · exact hp_supp z hzp
                  have hle := hmax_L q hq_path hq_supp'
                  omega
                · -- r ≤ j ∧ j + 1 < L: P_tail split at (r - 2) and (j - 1)
                  obtain ⟨S_st, _, S_mid, _, S_end, _, _, _, hT_supp⟩ :=
                    three_split_walk P_tail (a := r - 2) (b := j - 1) (by omega) (by omega)
                  have ha1 : P_tail.getVert (r - 2) = p.getVert (r - 1) := by rw [hP_get]; congr 1; omega
                  have ha2 : P_tail.getVert (r - 2 + 1) = p.getVert r := by rw [hP_get]; congr 1; omega
                  have hb1 : P_tail.getVert (j - 1) = p.getVert j := by rw [hP_get]; congr 1; omega
                  have hb2 : P_tail.getVert (j - 1 + 1) = p.getVert (j + 1) := by rw [hP_get]; congr 1; omega
                  have h_cr : G.Adj c (P_tail.getVert (r - 2 + 1)) := by rw [ha2]; exact hcr
                  have h_vj : G.Adj (P_tail.getVert (j - 1)) v_end := by rw [hb1]; exact hjA'.symm
                  have h_vr1 : G.Adj (P_tail.getVert (j - 1 + 1)) (P_tail.getVert (r - 2)) := by
                    rw [hb2, ha1]; exact hyj1.symm
                  let q : G.Walk c u₀ :=
                    Walk.cons h_cr (S_mid.append (Walk.cons h_vj (S_end.reverse.append (Walk.cons h_vr1
                      (S_st.reverse.concat (by rw [hv1_eq]; exact hu₀_v1.symm))))))
                  have hq_len : q.length = L + 1 := by
                    simp only [q, Walk.length_cons, Walk.length_append, Walk.length_concat,
                      Walk.length_reverse]
                    omega
                  have hq_supp : q.support =
                      c :: (S_mid.support ++ S_end.support.reverse ++ (S_st.support.reverse ++ [u₀])) := by
                    simp only [q, Walk.support_cons, Walk.support_append, Walk.support_concat,
                      Walk.support_reverse, List.tail_cons, List.append_assoc]
                  have hperm : q.support.Perm (u₀ :: p.support) := by
                    rw [hq_supp, hsupp_p, hT_supp]
                    have h1 : (S_mid.support ++ S_end.support.reverse ++ (S_st.support.reverse ++ [u₀])).Perm
                        (S_mid.support ++ S_end.support ++ (S_st.support ++ [u₀])) := by
                      refine List.Perm.append (List.Perm.append_left _ S_end.support.reverse_perm) ?_
                      exact List.Perm.append S_st.support.reverse_perm (List.Perm.refl _)
                    have h2 : (S_mid.support ++ S_end.support ++ (S_st.support ++ [u₀])).Perm
                        ((S_st.support ++ S_mid.support ++ S_end.support) ++ [u₀]) := by
                      have hswap : (S_mid.support ++ S_end.support ++ S_st.support).Perm
                          (S_st.support ++ S_mid.support ++ S_end.support) := by
                        simpa [List.append_assoc] using
                          (List.perm_append_comm : (S_mid.support ++ S_end.support ++ S_st.support).Perm _)
                      simpa [List.append_assoc] using List.Perm.append hswap (List.Perm.refl [u₀])
                    exact (List.Perm.cons c (h1.trans (h2.trans (List.perm_append_singleton u₀ _)))).trans
                      (List.Perm.swap u₀ c _)
                  have hq_path : q.IsPath := Walk.IsPath.mk'
                    (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu₀_nmem, hp_path.support_nodup⟩))
                  have hq_supp' : ∀ z ∈ q.support, z = c ∨ z ∈ S₂ := by
                    intro z hz
                    rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
                    · exact Or.inr hu₀
                    · exact hp_supp z hzp
                  have hle := hmax_L q hq_path hq_supp'
                  omega
              have hAB_card : A.card + B.card ≤ U.card := by
                calc
                  A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
                  _ ≤ U.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              omega
    · -- Case II: every length-L path from c in S₂ ∪ {c} ends at u₀
      obtain ⟨v_end, p_raw, hp_raw_path, hp_raw_supp, hp_raw_len⟩ :=
        Nat.findGreatest_spec (P := Good) (Nat.zero_le _) hgood0
      have hv_end_eq : v_end = u₀ := by
        by_contra hne
        exact hex_non_u0 ⟨v_end, hne, p_raw, hp_raw_path, hp_raw_supp, hp_raw_len⟩
      have hWalk_u0 : ∃ p : G.Walk c u₀,
          p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S₂) ∧ p.length = L := by
        rw [← hv_end_eq]
        exact ⟨p_raw, hp_raw_path, hp_raw_supp, hp_raw_len⟩
      obtain ⟨p, hp_path, hp_supp, hp_len⟩ := hWalk_u0
      by_cases hall : ∀ w ∈ S₂, w ∈ p.support
      · exact ⟨u₀, hu₀, p, hp_path, hp_supp, hall⟩
      · exfalso
        push Not at hall
        obtain ⟨w, hwS₂, hw_nmem⟩ := hall
        have hwu₀ : w ≠ u₀ := fun heq => hw_nmem (heq ▸ p.end_mem_support)
        have h2leL : 2 ≤ L := by
          by_contra hlt2
          have hL1 : L = 1 := by omega
          obtain ⟨z₀, hz₀S, hz₀_ne, hu₀z₀⟩ := exists_adj_of_mem_compVerts_of_card_ge_two G hS₂_ge2 hu₀
          have hz₀_nmem : z₀ ∉ p.support := by
            intro hm
            obtain ⟨m, hm', hgetm⟩ := List.mem_iff_getElem.mp hm
            have hm_le : m ≤ 1 := by have := p.length_support; omega
            have hzm : p.getVert m = z₀ := (Walk.support_getElem_eq_getVert p hm').symm.trans hgetm
            rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
            · exact hcS₂ ((by simpa using hzm.symm) ▸ hz₀S)
            · exact hz₀_ne (by rw [← hzm, show (1 : ℕ) = p.length by omega, Walk.getVert_length])
          have hq_path : (p.concat hu₀z₀).IsPath := hp_path.concat hz₀_nmem hu₀z₀
          have hq_supp : ∀ x ∈ (p.concat hu₀z₀).support, x = c ∨ x ∈ S₂ := by
            intro x hx
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hp_supp x hx
            · exact Or.inr hz₀S
          have hle := hmax_L (p.concat hu₀z₀) hq_path hq_supp
          simp [hp_len] at hle
        let Lm1 := L - 1
        obtain ⟨P_pre, hyu0, P_end, hp_split, hPre_len, hPend_len, hsupp_split⟩ :=
          walk_split_at p Lm1 (by omega)
        have hPend_nil : P_end.length = 0 := by omega
        have hPend_supp : P_end.support = [u₀] := by
          have hlen1 : P_end.support.length = 1 := by rw [Walk.length_support, hPend_nil]
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
          have hu_mem : u₀ ∈ P_end.support := P_end.end_mem_support
          rw [ha, List.mem_singleton] at hu_mem
          rw [ha, ← hu_mem]
        have hsupp_p : p.support = P_pre.support ++ [u₀] := by rw [hsupp_split, hPend_supp]
        have hPre_path : P_pre.IsPath := by
          refine Walk.IsPath.mk' ?_
          have hnod := hp_path.support_nodup
          rw [hsupp_p, List.nodup_append] at hnod
          exact hnod.1
        have hPre_supp : ∀ x ∈ P_pre.support, x = c ∨ x ∈ S₂ := fun x hx =>
          hp_supp x (by rw [hsupp_p]; exact List.mem_append_left _ hx)
        have hw_npre : w ∉ P_pre.support := fun hm =>
          hw_nmem (by rw [hsupp_p]; exact List.mem_append_left _ hm)
        let y := p.getVert Lm1
        have hy_mem_pre : y ∈ P_pre.support := P_pre.end_mem_support
        have hy_nec : y ≠ c := by
          intro hyc
          have hLm1_le : Lm1 ≤ P_pre.length := by rw [hPre_len]
          have h0 : P_pre.getVert 0 = P_pre.getVert Lm1 := by
            rw [P_pre.getVert_zero, congrArg P_pre.getVert hPre_len.symm, P_pre.getVert_length]
            exact hyc.symm
          have heq := getVert_injOn_of_isPath hPre_path (Nat.zero_le _) hLm1_le h0
          omega
        have hyS₂ : y ∈ S₂ := by
          rcases hPre_supp y hy_mem_pre with hyc | hm
          · exact (hy_nec hyc).elim
          · exact hm
        have hy_nu0 : y ≠ u₀ := by
          have hu0_eq : p.getVert (Lm1 + 1) = u₀ := by
            rw [show Lm1 + 1 = p.length by omega, p.getVert_length]
          rw [← hu0_eq]
          exact G.ne_of_adj hyu0
        have hy_nadj_w : ¬ G.Adj y w := by
          intro hyw
          have hq_path : (P_pre.concat hyw).IsPath := hPre_path.concat hw_npre hyw
          have hq_supp : ∀ x ∈ (P_pre.concat hyw).support, x = c ∨ x ∈ S₂ := by
            intro x hx
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hPre_supp x hx
            · exact Or.inr hwS₂
          exact hex_non_u0 ⟨w, hwu₀, P_pre.concat hyw, hq_path, hq_supp, by simp [hPre_len, Lm1]; omega⟩
        have hu0_nadj_w : ¬ G.Adj u₀ w := by
          intro huw
          have hq_path : (p.concat huw).IsPath := hp_path.concat hw_nmem huw
          have hq_supp : ∀ x ∈ (p.concat huw).support, x = c ∨ x ∈ S₂ := by
            intro x hx
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hp_supp x hx
            · exact Or.inr hwS₂
          have hle := hmax_L (p.concat huw) hq_path hq_supp
          simp [hp_len] at hle
        have h_non_u0_pre : ∀ {b : α} (q : G.Walk c b), q.IsPath →
            (∀ x ∈ q.support, x = c ∨ x ∈ S₂) → b ≠ u₀ → q.length ≤ L - 1 := by
          intro b q hq_path hq_supp hbu0
          have hle := hmax_L q hq_path hq_supp
          by_contra hgt
          have hqL : q.length = L := by omega
          exact hex_non_u0 ⟨b, hbu0, q, hq_path, hq_supp, hqL⟩
        have hy_nbr_pre : ∀ z ∈ G.neighborFinset y, z = u₀ ∨ z ∈ P_pre.support := by
          intro z hz
          have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp hz
          by_cases hzu : z = u₀
          · exact Or.inl hzu
          · right
            by_contra hzn
            have hq_path : (P_pre.concat hadj).IsPath := hPre_path.concat hzn hadj
            have hq_supp : ∀ x ∈ (P_pre.concat hadj).support, x = c ∨ x ∈ S₂ := by
              intro x hx
              rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx_eq
              · exact hPre_supp x hx
              · rw [hx_eq]; exact hS₂_closed y hyS₂ z hadj
            exact hex_non_u0 ⟨z, hzu, P_pre.concat hadj, hq_path, hq_supp, by simp [hPre_len, Lm1]; omega⟩
        let A' : Finset (Fin Lm1) := Finset.univ.filter fun j : Fin Lm1 => G.Adj y (P_pre.getVert j.1)
        let B' : Finset (Fin Lm1) := Finset.univ.filter fun j : Fin Lm1 => G.Adj w (P_pre.getVert (j.1 + 1))
        have hy_sub : (G.neighborFinset y).erase u₀ ⊆ A'.image fun j : Fin Lm1 => P_pre.getVert j.1 := by
          intro z hz
          rw [Finset.mem_erase, G.mem_neighborFinset] at hz
          obtain ⟨hzu, hadj⟩ := hz
          have hmem : z ∈ P_pre.support := by
            rcases hy_nbr_pre z ((G.mem_neighborFinset y z).mpr hadj) with rfl | hm
            · exact (hzu rfl).elim
            · exact hm
          obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
          have hm_le : m ≤ Lm1 := by have := P_pre.length_support; omega
          have hm_ne : m ≠ Lm1 := by
            have hzm_pre : P_pre.getVert m = z := (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
            rintro rfl
            have hzy : z = y := by
              rw [← hzm_pre, congrArg P_pre.getVert hPre_len.symm, P_pre.getVert_length]
            exact (G.ne_of_adj hadj).symm hzy
          refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
          · exact (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
        have hσ_A' : σ - 1 ≤ A'.card := by
          have h1 := Finset.card_le_card hy_sub
          have h2 : (G.neighborFinset y).card - 1 ≤ ((G.neighborFinset y).erase u₀).card :=
            Finset.pred_card_le_card_erase
          rw [G.card_neighborFinset_eq_degree] at h2
          have h3 := hdeg₂ y hyS₂ hy_nu0
          have h4 : (A'.image fun j : Fin Lm1 => P_pre.getVert j.1).card ≤ A'.card := Finset.card_image_le
          omega
        have hAB'_disj : Disjoint A' B' := by
          rw [Finset.disjoint_left]
          intro j hjA hjB
          have h1 : G.Adj y (P_pre.getVert j.1) := (Finset.mem_filter.mp hjA).2
          have h2 : G.Adj w (P_pre.getVert (j.1 + 1)) := (Finset.mem_filter.mp hjB).2
          let x := P_pre.getVert j.1
          have hx : x ∈ P_pre.support := P_pre.getVert_mem_support j.1
          let p₁ := P_pre.takeUntil x hx
          let p₂ := P_pre.dropUntil x hx
          have hp₁_len : p₁.length = j.1 := by
            have hget1 : P_pre.getVert p₁.length = P_pre.getVert j.1 := P_pre.getVert_length_takeUntil hx
            exact getVert_injOn_of_isPath hPre_path (P_pre.length_takeUntil_le_length hx) (by omega) hget1
          have hp_split' : p₁.append p₂ = P_pre := Walk.take_spec P_pre hx
          obtain ⟨q', hq'_path, hq'_len, hperm⟩ :=
            walk_rotate_contradiction P_pre hPre_path hw_npre hPre_len p₁ p₂ hp_split'
              (by omega) h1 (by rw [hp₁_len]; exact h2)
          have hq'_supp : ∀ z ∈ q'.support, z = c ∨ z ∈ S₂ := by
            intro z hz
            rcases List.mem_cons.mp (hperm.subset hz) with rfl | hzp
            · exact Or.inr hwS₂
            · exact hPre_supp z hzp
          exact hex_non_u0 ⟨w, hwu₀, q', hq'_path, hq'_supp, by omega⟩
        let S_out := (S₂ \ p.support.toFinset).erase w
        have hw_sub : G.neighborFinset w ⊆
            insert c ((B'.image fun j : Fin Lm1 => P_pre.getVert (j.1 + 1)) ∪ S_out) := by
          intro z hz
          have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
          rcases hS₂_closed w hwS₂ z hadj with rfl | hzS₂
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hzp : z ∈ P_pre.support
            · apply Finset.mem_union.mpr; left
              obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hzp
              have hm_le : m ≤ Lm1 := by have := P_pre.length_support; omega
              have hm_ne0 : m ≠ 0 := by
                have hzm_pre : P_pre.getVert m = z := (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
                rintro rfl
                have hzc : z = c := by rw [← hzm_pre, P_pre.getVert_zero]
                exact hcS₂ (hzc ▸ hzS₂)
              obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
              refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
              · exact (Walk.support_getElem_eq_getVert P_pre hm).symm.trans hget
            · apply Finset.mem_union.mpr; right
              have hzp' : z ∉ p.support := by
                rw [hsupp_p, List.mem_append, List.mem_singleton]
                rintro (hm | rfl)
                · exact hzp hm
                · exact hu0_nadj_w hadj.symm
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm,
                Finset.mem_sdiff.mpr ⟨hzS₂, by simpa using hzp'⟩⟩
        have hp_supp_S_card : (p.support.toFinset ∩ S₂).card = L := by
          have hc_mem_p : c ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
          have hp_toFinset_card : p.support.toFinset.card = L + 1 := by
            rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
          have hinter : p.support.toFinset ∩ S₂ = p.support.toFinset.erase c := by
            ext x
            simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase]
            constructor
            · rintro ⟨hxp, hxS⟩; exact ⟨fun hxc => hcS₂ (hxc ▸ hxS), hxp⟩
            · rintro ⟨hxc, hxp⟩
              refine ⟨hxp, ?_⟩
              rcases hp_supp x hxp with rfl | hxS
              · exact (hxc rfl).elim
              · exact hxS
          rw [hinter, Finset.card_erase_of_mem hc_mem_p, hp_toFinset_card]
          omega
        have hSout_card : S_out.card + L + 1 = S₂.card := by
          have hw_diff : w ∈ S₂ \ p.support.toFinset := Finset.mem_sdiff.mpr ⟨hwS₂, by simpa using hw_nmem⟩
          have h1 := Finset.card_erase_add_one hw_diff
          have h2 := Finset.card_sdiff_add_card_inter S₂ p.support.toFinset
          rw [Finset.inter_comm] at h2
          change S_out.card + 1 = (S₂ \ p.support.toFinset).card at h1
          omega
        have hσ_B' : σ ≤ B'.card + S_out.card + 1 := by
          calc
            σ ≤ G.degree w := hdeg₂ w hwS₂ hwu₀
            _ = (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]
            _ ≤ (insert c ((B'.image fun j : Fin Lm1 => P_pre.getVert (j.1 + 1)) ∪ S_out)).card :=
              Finset.card_le_card hw_sub
            _ ≤ ((B'.image fun j : Fin Lm1 => P_pre.getVert (j.1 + 1)) ∪ S_out).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ (B'.image fun j : Fin Lm1 => P_pre.getVert (j.1 + 1)).card + S_out.card + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
            _ ≤ B'.card + S_out.card + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) 1
        have hAB'_card : A'.card + B'.card ≤ Lm1 := by
          calc
            A'.card + B'.card = (A' ∪ B').card := (Finset.card_union_of_disjoint hAB'_disj).symm
            _ ≤ (Finset.univ : Finset (Fin Lm1)).card := Finset.card_le_univ _
            _ = Lm1 := by simp
        dsimp only [Lm1] at *
        change S₂.card < 2 * σ at hS₂_lt
        omega

theorem ham_path_from_root_of_bad_component [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {c : α} {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂)
    (hcover : ∀ w : α, w = c ∨ w ∈ compVerts G c C₁ ∨ w ∈ compVerts G c C₂)
    (hdeg₁ : ∀ v ∈ compVerts G c C₁, secondSmallestDegree G ≤ G.degree v)
    {u₀ : α} (hu₀ : u₀ ∈ compVerts G c C₂)
    (hdeg₂ : ∀ v ∈ compVerts G c C₂, v ≠ u₀ → secondSmallestDegree G ≤ G.degree v) :
    ∃ b ∈ compVerts G c C₂, ∃ p : G.Walk c b,
      p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ compVerts G c C₂) ∧
      (∀ w ∈ compVerts G c C₂, w ∈ p.support) := by
  classical
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let S₂ := compVerts G c C₂
  have ⟨hE₂_le, hO₂_le, hS₂_le⟩ := compVerts_even_odd_bounds G h hσ h₁₂.symm
  rcases lt_or_eq_of_le hS₂_le with hlt₂ | heq₂
  · exact exists_ham_path_from_root_of_bad_component_lt G h hσ h₁₂ hcover hu₀ hdeg₂ hlt₂
  · have ⟨hE₁_le, hO₁_le, _⟩ := compVerts_even_odd_bounds G h hσ h₁₂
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
    have hS₁_split : E₁.card + O₁.card = S₁.card :=
      by simpa [E₁, O₁] using Finset.card_filter_add_card_filter_not (s := S₁) (p := fun w => Even (G.dist c w))
    have hS₂_split : E₂.card + O₂.card = S₂.card :=
      by simpa [E₂, O₂] using Finset.card_filter_add_card_filter_not (s := S₂) (p := fun w => Even (G.dist c w))
    have hS₁_ge : σ ≤ S₁.card := card_compVerts_ge_sigma G hdeg₁
    have hE₂_eq : E₂.card = σ := by
      change E₂.card ≤ σ at hE₂_le; change O₂.card ≤ σ at hO₂_le; change S₂.card = 2 * σ at heq₂; omega
    have hO₂_eq : O₂.card = σ := by
      change E₂.card ≤ σ at hE₂_le; change O₂.card ≤ σ at hO₂_le; change S₂.card = 2 * σ at heq₂; omega
    have hE₁_zero : E₁.card = 0 := by
      change E₁.card ≤ σ at hE₁_le; change O₁.card ≤ σ at hO₁_le; dsimp only [σ] at *; omega
    have hS₁_eq : S₁.card = σ := by
      change E₁.card ≤ σ at hE₁_le; change O₁.card ≤ σ at hO₁_le; dsimp only [σ] at *; omega
    exact exists_ham_path_from_root_of_card_eq_two_sigma G h hσ h₁₂.symm hE₂_eq hO₂_eq hE₁_zero hS₁_eq

theorem conjecture189_of_cutVertex [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨c, hc⟩ := hcut
  let H := G.induce {v : α | v ≠ c}
  have hnc_ne : ∃ x₁ x₂ : {v : α // v ≠ c}, H.connectedComponentMk x₁ ≠ H.connectedComponentMk x₂ := by
    by_contra hnone
    push Not at hnone
    have : H.Connected := by
      obtain ⟨v₀, hv₀⟩ := exists_ne c
      have : Nonempty {v : α // v ≠ c} := ⟨⟨v₀, hv₀⟩⟩
      exact ⟨fun x y => ConnectedComponent.eq.mp (hnone x y)⟩
    exact hc this
  obtain ⟨x₁, x₂, hnr⟩ := hnc_ne
  let C₁ := H.connectedComponentMk x₁
  let C₂ := H.connectedComponentMk x₂
  have h₁₂ : C₁ ≠ C₂ := hnr
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let S₂ := compVerts G c C₂
  have hcover : ∀ w : α, w = c ∨ w ∈ S₁ ∨ w ∈ S₂ := by
    intro w
    by_cases hwc : w = c
    · exact Or.inl hwc
    · right
      rcases cut_vertex_at_most_two_components G h hσ c x₁ x₂ ⟨w, hwc⟩ with h12 | h1w | h2w
      · exact False.elim (h₁₂ h12)
      · exact Or.inl (mem_compVerts_iff.mpr ⟨hwc, h1w.symm⟩)
      · exact Or.inr (mem_compVerts_iff.mpr ⟨hwc, h2w.symm⟩)
  have hcover_symm : ∀ w : α, w = c ∨ w ∈ S₂ ∨ w ∈ S₁ := fun w => by
    rcases hcover w with hwc | hw₁ | hw₂
    · exact Or.inl hwc
    · exact Or.inr (Or.inr hw₁)
    · exact Or.inr (Or.inl hw₂)
  have hlt_le1 := card_degree_lt_sigma_le_one G
  by_cases hdeg₁ : ∀ v ∈ S₁, σ ≤ G.degree v
  · have hp₁ := ham_path_from_root_of_good_component G h hσ h₁₂ hdeg₁
    have hp₂ : ∃ b ∈ S₂, ∃ p : G.Walk c b,
        p.IsPath ∧ (∀ x ∈ p.support, x = c ∨ x ∈ S₂) ∧ (∀ w ∈ S₂, w ∈ p.support) := by
      by_cases hdeg₂ : ∀ v ∈ S₂, σ ≤ G.degree v
      · exact ham_path_from_root_of_good_component G h hσ h₁₂.symm hdeg₂
      · push Not at hdeg₂
        obtain ⟨u₀, hu₀, hu₀_lt⟩ := hdeg₂
        have hdeg₂_other : ∀ v ∈ S₂, v ≠ u₀ → σ ≤ G.degree v := by
          intro v hvS hvu
          by_contra hv_lt
          push Not at hv_lt
          have hsub : ({u₀, v} : Finset α) ⊆ Finset.univ.filter fun x => G.degree x < σ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_lt⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair hvu.symm] at hc2
          dsimp only [σ] at hc2
          omega
        exact ham_path_from_root_of_bad_component G h hσ h₁₂ hcover hdeg₁ hu₀ hdeg₂_other
    obtain ⟨a, _, p₁, hp₁_path, hp₁_supp, hp₁_cov⟩ := hp₁
    obtain ⟨b, _, p₂, hp₂_path, hp₂_supp, hp₂_cov⟩ := hp₂
    exact ⟨a, b, p₁.reverse.append p₂,
      glue_paths_at_cutVertex h₁₂ hcover hp₁_path hp₁_supp hp₁_cov hp₂_path hp₂_supp hp₂_cov⟩
  · push Not at hdeg₁
    obtain ⟨u₀, hu₀, hu₀_lt⟩ := hdeg₁
    have hdeg₂ : ∀ v ∈ S₂, σ ≤ G.degree v := by
      intro v hvS
      by_contra hv_lt
      push Not at hv_lt
      have hvu : v ≠ u₀ := fun h => Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hu₀ (h ▸ hvS)
      have hsub : ({u₀, v} : Finset α) ⊆ Finset.univ.filter fun x => G.degree x < σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_lt⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩
      have hc2 := Finset.card_le_card hsub
      rw [Finset.card_pair hvu.symm] at hc2
      dsimp only [σ] at hc2
      omega
    have hdeg₁_other : ∀ v ∈ S₁, v ≠ u₀ → σ ≤ G.degree v := by
      intro v hvS hvu
      by_contra hv_lt
      push Not at hv_lt
      have hsub : ({u₀, v} : Finset α) ⊆ Finset.univ.filter fun x => G.degree x < σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_lt⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩
      have hc2 := Finset.card_le_card hsub
      rw [Finset.card_pair hvu.symm] at hc2
      dsimp only [σ] at hc2
      omega
    have hp₂ := ham_path_from_root_of_good_component G h hσ h₁₂.symm hdeg₂
    have hp₁ := ham_path_from_root_of_bad_component G h hσ h₁₂.symm hcover_symm hdeg₂ hu₀ hdeg₁_other
    obtain ⟨a, _, p₁, hp₁_path, hp₁_supp, hp₁_cov⟩ := hp₁
    obtain ⟨b, _, p₂, hp₂_path, hp₂_supp, hp₂_cov⟩ := hp₂
    exact ⟨a, b, p₁.reverse.append p₂,
      glue_paths_at_cutVertex h₁₂ hcover hp₁_path hp₁_supp hp₁_cov hp₂_path hp₂_supp hp₂_cov⟩

end CutVertexFull

end Wowii189

