module

public import Wowii189.Defs

/-!
# Independence Number Bound and Longest-Path Extension Lemmas for WOWII Conjecture 189

Proves two general structural theorems on branch `feat/full-resolution`:
- Theorem A (`card_indep_le_card_compl_add_one`): Every nontrivial connected graph $G$
  satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ and every
  independent set $I \subseteq V(G)$ satisfy $|I| \le |I^c| + 1$, with strict inequality
  $|I| \le |I^c|$ unless $|I| = \sigma(G) + 1$ and $|I^c| = \sigma(G)$.
- Theorem B (`exists_adj_outside_of_longestPath_of_degree_ge`): Given a longest path $P$ in
  $G$ and a vertex $w \notin V(P)$ of degree $\ge \sigma(G)$, $w$ must have at least one
  neighbor outside $V(P)$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section IndependenceBound

variable {α : Type*} [Fintype α] [DecidableEq α]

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

theorem card_indep_le_card_compl_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (I : Finset α) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ Iᶜ.card + 1 ∧
      (I.card = Iᶜ.card + 1 → I.card = secondSmallestDegree G + 1 ∧ Iᶜ.card = secondSmallestDegree G) := by
  classical
  let σ := secondSmallestDegree G
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  by_cases hI_ne : I.Nonempty
  · by_cases hex : ∃ x ∈ Iᶜ, σ + 1 ≤ (I.filter fun u => G.Adj x u).card
    · obtain ⟨x, _, hAx⟩ := hex
      let A : Finset α := I.filter fun u => G.Adj x u
      have hA_card_ge : σ + 1 ≤ A.card := hAx
      have hA_ind : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.dist a b = 2 := by
        intro a ha b hb hne
        have ha_mem := Finset.mem_filter.mp ha
        have hb_mem := Finset.mem_filter.mp hb
        exact dist_eq_two_of_common_nbr_not_adj h hne (hI a ha_mem.1 b hb_mem.1) ha_mem.2 hb_mem.2
      have hA_card_le : A.card ≤ σ + 1 := by
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a₀, ha₀⟩ := hA_ne
        have hsub : A.erase a₀ ⊆ Finset.univ.filter fun w => w ≠ a₀ ∧ Even (G.dist a₀ w) := by
          intro b hb
          obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, (hA_ind a₀ ha₀ b hbA hba.symm) ▸ ⟨1, rfl⟩⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := card_pos_even_dist_le_sigma G hσ a₀
        rw [Finset.card_erase_of_mem ha₀] at hc1
        omega
      have hA_card : A.card = σ + 1 := le_antisymm hA_card_le hA_card_ge
      have hA_all_even : ∀ a ∈ A, ∀ w : α, w ≠ a → Even (G.dist a w) → w ∈ A := by
        intro a ha w hwa hev
        have hsub : A.erase a ⊆ Finset.univ.filter fun z => z ≠ a ∧ Even (G.dist a z) := by
          intro b hb
          obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, (hA_ind a ha b hbA hba.symm) ▸ ⟨1, rfl⟩⟩
        have hcard_le : (Finset.univ.filter fun z => z ≠ a ∧ Even (G.dist a z)).card ≤ (A.erase a).card := by
          rw [Finset.card_erase_of_mem ha, hA_card]
          have := card_pos_even_dist_le_sigma G hσ a
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
        have hw_mem : w ∈ A.erase a := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hev⟩
        exact Finset.erase_subset _ _ hw_mem
      let B : Finset α := Finset.univ.filter fun b => ∃ a ∈ A, G.Adj a b
      have hB_sub_Ic : B ⊆ Iᶜ := by
        intro b hb
        rw [Finset.mem_compl]
        obtain ⟨a, haA, hab⟩ := (Finset.mem_filter.mp hb).2
        intro hbI
        exact hI a (Finset.mem_filter.mp haA).1 b hbI hab
      have hA_sub_I : A ⊆ I := Finset.filter_subset _ _
      have hAB_closed : ∀ y ∈ A ∪ B, ∀ z : α, G.Adj y z → z ∈ A ∪ B := by
        intro y hy z hyz
        rcases Finset.mem_union.mp hy with hyA | hyB
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyA, hyz⟩)
        · obtain ⟨a, haA, hay⟩ := (Finset.mem_filter.mp hyB).2
          by_cases haz : G.Adj a z
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, haz⟩)
          · by_cases hza : z = a
            · exact Finset.mem_union_left _ (hza ▸ haA)
            · have hdist : G.dist a z = 2 :=
                dist_eq_two_of_common_nbr_not_adj h (Ne.symm hza) haz hay.symm hyz
              exact Finset.mem_union_left _ (hA_all_even a haA z hza (hdist ▸ ⟨1, rfl⟩))
      have hAB_univ : A ∪ B = Finset.univ := by
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a₀, ha₀⟩ := hA_ne
        have hp_closed : ∀ {u v : α} (q : G.Walk u v), u ∈ A ∪ B → v ∈ A ∪ B := by
          intro u v q
          induction q with
          | nil => exact id
          | cons hadj _ ih => intro hu; exact ih (hAB_closed _ hu _ hadj)
        ext z
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨p⟩ := h a₀ z
        exact hp_closed p (Finset.mem_union_left _ ha₀)
      have hI_eq_A : I = A := by
        refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card hA_sub_I)
        intro u hu
        have hu_mem : u ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ u
        rcases Finset.mem_union.mp hu_mem with huA | huB
        · exact huA
        · exact False.elim ((Finset.mem_compl.mp (hB_sub_Ic huB)) hu)
      have hIc_eq_B : Iᶜ = B := by
        refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card hB_sub_Ic)
        intro b hb
        have hb_mem : b ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ b
        rcases Finset.mem_union.mp hb_mem with hbA | hbB
        · exact False.elim ((Finset.mem_compl.mp hb) (hA_sub_I hbA))
        · exact hbB
      have hB_ge_σ : σ ≤ B.card := by
        have h2 : 2 ≤ A.card := by omega
        by_contra hlt_B
        push Not at hlt_B
        have hsub_lt : A ⊆ Finset.univ.filter fun v => G.degree v < σ := by
          intro a ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hnbr_sub : G.neighborFinset a ⊆ B := by
            intro w hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, (G.mem_neighborFinset a w).mp hw⟩
          have hle := Finset.card_le_card hnbr_sub
          rw [G.card_neighborFinset_eq_degree] at hle
          omega
        have hc := Finset.card_le_card hsub_lt
        have h1 : (Finset.univ.filter fun v : α => G.degree v < σ).card ≤ 1 :=
          card_degree_lt_sigma_le_one G
        omega
      rw [hI_eq_A] at hIc_eq_B
      rw [hI_eq_A, hIc_eq_B, hA_card]
      refine ⟨by omega, fun heq => ⟨rfl, by omega⟩⟩
    · push Not at hex
      -- Double count edges between I and Iᶜ
      have hsum_I : ∑ u ∈ I, G.degree u = ∑ u ∈ I, ∑ x ∈ Iᶜ, if G.Adj u x then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_compl]
        exact ⟨fun hux => ⟨fun hxI => hI u hu x hxI hux, hux⟩, fun h => h.2⟩
      have hsum_Ic : ∑ x ∈ Iᶜ, (I.filter fun u => G.Adj x u).card =
          ∑ u ∈ I, ∑ x ∈ Iᶜ, if G.Adj u x then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext u
        simp [SimpleGraph.adj_comm]
      have hupper : ∑ u ∈ I, G.degree u ≤ Iᶜ.card * σ := by
        rw [hsum_I, ← hsum_Ic]
        calc
          ∑ x ∈ Iᶜ, (I.filter fun u => G.Adj x u).card ≤ ∑ _x ∈ Iᶜ, σ :=
            Finset.sum_le_sum fun x hx => Nat.lt_succ_iff.mp (hex x hx)
          _ = Iᶜ.card * σ := by simp
      let I_lt := I.filter fun u => G.degree u < σ
      let I_ge := I.filter fun u => ¬ (G.degree u < σ)
      have hsplit : I_lt.card + I_ge.card = I.card := Finset.card_filter_add_card_filter_not _
      have hsum_split : ∑ u ∈ I_lt, G.degree u + ∑ u ∈ I_ge, G.degree u = ∑ u ∈ I, G.degree u := by
        simpa [I_lt, I_ge] using Finset.sum_filter_add_sum_filter_not I (fun u => G.degree u < σ) (fun u => G.degree u)
      have hlt_le_one : I_lt.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I)))
          (card_degree_lt_sigma_le_one G)
      have hlt_sum : I_lt.card ≤ ∑ u ∈ I_lt, G.degree u := by
        calc
          I_lt.card = ∑ _u ∈ I_lt, 1 := by simp
          _ ≤ ∑ u ∈ I_lt, G.degree u := Finset.sum_le_sum fun u _ =>
            h.preconnected.degree_pos_of_nontrivial u
      have hge_sum : I_ge.card * σ ≤ ∑ u ∈ I_ge, G.degree u := by
        calc
          I_ge.card * σ = ∑ _u ∈ I_ge, σ := by simp
          _ ≤ ∑ u ∈ I_ge, G.degree u := Finset.sum_le_sum fun u hu => by
            have := (Finset.mem_filter.mp hu).2
            omega
      have hI_le_Ic : I.card ≤ Iᶜ.card := by
        by_cases hlt0 : I_lt.card = 0
        · have hge_eq : I_ge.card = I.card := by omega
          have hmul : I.card * σ ≤ Iᶜ.card * σ := by
            rw [← hge_eq]
            omega
          exact Nat.le_of_mul_le_mul_right hmul hσ_pos
        · have hlt1 : I_lt.card = 1 := by omega
          have hge_eq : I_ge.card + 1 = I.card := by omega
          have hmul : I_ge.card * σ + 1 ≤ Iᶜ.card * σ := by omega
          have hlt_mul : I_ge.card * σ < Iᶜ.card * σ := by omega
          have hlt_card : I_ge.card < Iᶜ.card := Nat.lt_of_mul_lt_mul_right hlt_mul
          omega
      exact ⟨by omega, fun heq => False.elim (by omega)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hI_ne
    subst hI_ne
    simp

end IndependenceBound

section LongestPathExtension

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma getVert_injOn_of_isPath {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

omit [Fintype α] [DecidableEq α] in
private lemma adj_getVert_succ_of_lt {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) {i : ℕ}, i < p.length →
      G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ q, i + 1, hi => adj_getVert_succ_of_lt q (by simpa using hi)

omit [Fintype α] [DecidableEq α] in
private lemma splice_between_aux {G : SimpleGraph α} {a b x w : α}
    (p : G.Walk a b) (hp_path : p.IsPath) (hw : w ∉ p.support)
    {i : ℕ} (hi : i < p.length)
    (p₁ : G.Walk a x) (p₂ : G.Walk x b)
    (hp_split : p₁.append p₂ = p) (hp₁_len : p₁.length = i)
    (hwi : G.Adj w x) (hwj : G.Adj w (p.getVert (i + 1))) :
    ∃ Q : G.Walk a b, Q.IsPath ∧ Q.length = p.length + 1 := by
  cases p₂ with
  | nil =>
      have hlen_app := congr_arg Walk.length hp_split
      rw [Walk.length_append, Walk.length_nil] at hlen_app
      omega
  | @cons _ y _ hxy q =>
      have hy_eq : y = p.getVert (i + 1) := by
        have h1step : p.getVert (i + 1) = (p₁.append (Walk.cons hxy q)).getVert (p₁.length + 1) := by
          rw [hp_split, hp₁_len]
        rw [h1step, Walk.getVert_append]
        have hnot_lt : ¬ p₁.length + 1 < p₁.length := by omega
        simp [hnot_lt]
      rw [← hy_eq] at hwj
      let mid : G.Walk x b := Walk.cons hwi.symm (Walk.cons hwj q)
      let Q : G.Walk a b := p₁.append mid
      have hQ_len : Q.length = p.length + 1 := by
        have hlen_app := congr_arg Walk.length hp_split
        rw [Walk.length_append, Walk.length_cons] at hlen_app
        simp only [Q, mid, Walk.length_append, Walk.length_cons]
        omega
      have hsupp_p : p.support = p₁.support ++ q.support := by
        conv_lhs => rw [← hp_split]
        rw [Walk.support_append, Walk.support_cons, List.tail_cons]
      have hsupp_Q : Q.support = p₁.support ++ w :: q.support := by
        simp only [Q, mid, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hperm : Q.support.Perm (w :: p.support) := by
        rw [hsupp_Q, hsupp_p]
        exact List.perm_middle
      have hQ_nodup : Q.support.Nodup :=
        hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hp_path.support_nodup⟩)
      exact ⟨Q, Walk.IsPath.mk' hQ_nodup, hQ_len⟩

omit [Fintype α] [DecidableEq α] in
private lemma splice_between_contradiction {G : SimpleGraph α} {a b w : α}
    (p : G.Walk a b) (hp_path : p.IsPath) (hw : w ∉ p.support)
    {i : ℕ} (hi : i < p.length)
    (hwi : G.Adj w (p.getVert i)) (hwj : G.Adj w (p.getVert (i + 1))) :
    ∃ Q : G.Walk a b, Q.IsPath ∧ Q.length = p.length + 1 := by
  classical
  let x := p.getVert i
  have hx : x ∈ p.support := p.getVert_mem_support i
  let p₁ := p.takeUntil x hx
  let p₂ := p.dropUntil x hx
  have hp_split : p₁.append p₂ = p := Walk.take_spec p hx
  have hp₁_len : p₁.length = i := by
    have hget1 : p.getVert p₁.length = p.getVert i := p.getVert_length_takeUntil hx
    exact getVert_injOn_of_isPath hp_path (p.length_takeUntil_le_length hx) (by omega) hget1
  exact splice_between_aux p hp_path hw hi p₁ p₂ hp_split hp₁_len hwi hwj

theorem exists_adj_outside_of_longestPath_of_degree_ge [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {a b : α} (P : G.Walk a b) (hP : P.IsPath)
    (hmax : ∀ a' b' : α, ∀ Q : G.Walk a' b', Q.IsPath → Q.length ≤ P.length)
    {w : α} (hw : w ∉ P.support) (hwdeg : secondSmallestDegree G ≤ G.degree w) :
    ∃ z : α, z ∉ P.support ∧ G.Adj w z := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub_supp : ∀ z : α, G.Adj w z → z ∈ P.support := by
    intro z hzw
    by_contra hzn
    exact hnone z hzn hzw
  let σ := secondSmallestDegree G
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  let A : Finset ℕ := (Finset.range (P.length + 1)).filter fun i => G.Adj w (P.getVert i)
  have hnbr_sub : G.neighborFinset w ⊆ A.image P.getVert := by
    intro z hz
    have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
    have hmem := hsub_supp z hadj
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ P.length := by
      have := P.length_support
      omega
    have hget' : P.getVert i = z := (Walk.support_getElem_eq_getVert P hi).symm.trans hget
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hget'⟩
    rwa [hget']
  have hA_ge_σ : σ ≤ A.card := by
    calc
      σ ≤ G.degree w := hwdeg
      _ = (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ (A.image P.getVert).card := Finset.card_le_card hnbr_sub
      _ ≤ A.card := Finset.card_image_le
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have h0_nA : 0 ∉ A := by
    intro h0
    have hadj : G.Adj w a := by simpa using (Finset.mem_filter.mp h0).2
    have hQ_path : (Walk.cons hadj P).IsPath :=
      Walk.IsPath.mk' (by simpa [Walk.support_cons] using List.nodup_cons.mpr ⟨hw, hP.support_nodup⟩)
    have hle := hmax w b (Walk.cons hadj P) hQ_path
    simp at hle
  have hL_nA : P.length ∉ A := by
    intro hL
    have hadj : G.Adj w b := by simpa using (Finset.mem_filter.mp hL).2
    have hQ_path : (P.concat hadj.symm).IsPath := hP.concat hw hadj.symm
    have hle := hmax a w (P.concat hadj.symm) hQ_path
    simp at hle
  have hsucc_nA : ∀ i ∈ A, i + 1 ∉ A := by
    intro i hiA hi1A
    have hi_lt_range := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have hi_ne_L : i ≠ P.length := fun heq => hL_nA (heq ▸ hiA)
    have hi_lt : i < P.length := by omega
    have hwi := (Finset.mem_filter.mp hiA).2
    have hwj := (Finset.mem_filter.mp hi1A).2
    obtain ⟨Q, hQ_path, hQ_len⟩ := splice_between_contradiction P hP hw hi_lt hwi hwj
    have hle := hmax a b Q hQ_path
    omega
  let i_min := A.min' hA_ne
  have hi_min_A : i_min ∈ A := Finset.min'_mem A hA_ne
  have hi_min_pos : 0 < i_min := Nat.pos_of_ne_zero fun h0 => h0_nA (h0 ▸ hi_min_A)
  have him1_nA : i_min - 1 ∉ A := by
    intro hm
    have hle := Finset.min'_le A (i_min - 1) hm
    change i_min ≤ i_min - 1 at hle
    omega
  have h_dist2_of : ∀ i k : ℕ, i < P.length + 1 → k < P.length + 1 →
      G.Adj w (P.getVert i) → ¬ G.Adj w (P.getVert k) → G.Adj (P.getVert i) (P.getVert k) →
      G.dist w (P.getVert k) = 2 := by
    intro i k _ _ hwi hwk hik
    have hne : w ≠ P.getVert k := fun heq => hw (heq ▸ P.getVert_mem_support k)
    exact dist_eq_two_of_common_nbr_not_adj h hne hwk hwi.symm hik
  let Idx : Finset ℕ := insert (i_min - 1) (A.image (· + 1))
  have him1_not_img : i_min - 1 ∉ A.image (· + 1) := by
    intro hmem
    obtain ⟨j, hjA, hj_eq⟩ := Finset.mem_image.mp hmem
    have hj_ge : i_min ≤ j := Finset.min'_le A j hjA
    have hj_eq' : j + 1 = i_min - 1 := hj_eq
    omega
  have hIdx_card : σ + 1 ≤ Idx.card := by
    have hinj : Function.Injective (fun i : ℕ => i + 1) := fun _ _ h => Nat.succ.inj h
    rw [Finset.card_insert_of_notMem him1_not_img, Finset.card_image_of_injective A hinj]
    omega
  have hIdx_le : ∀ j ∈ Idx, j ≤ P.length := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj_img
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hi_min_A).1
      omega
    · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hj_img
      have hi_lt_range := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
      have hi_ne_L : i ≠ P.length := fun heq => hL_nA (heq ▸ hiA)
      omega
  have hIdx_dist : ∀ j ∈ Idx, P.getVert j ≠ w ∧ Even (G.dist w (P.getVert j)) := by
    intro j hj
    have hj_ne : P.getVert j ≠ w := fun heq => hw (heq ▸ P.getVert_mem_support j)
    refine ⟨hj_ne, ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj_img
    · have hi_lt_range := Finset.mem_range.mp (Finset.mem_filter.mp hi_min_A).1
      have hwi := (Finset.mem_filter.mp hi_min_A).2
      have hwk : ¬ G.Adj w (P.getVert (i_min - 1)) := fun hc =>
        him1_nA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)
      have hadj : G.Adj (P.getVert (i_min - 1)) (P.getVert i_min) := by
        have := adj_getVert_succ_of_lt P (i := i_min - 1) (by
          have hi_ne_L : i_min ≠ P.length := fun heq => hL_nA (heq ▸ hi_min_A)
          omega)
        rwa [Nat.sub_add_cancel hi_min_pos] at this
      have hd2 := h_dist2_of i_min (i_min - 1) hi_lt_range (by omega) hwi hwk hadj.symm
      exact hd2 ▸ ⟨1, rfl⟩
    · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hj_img
      have hi_lt_range := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
      have hi_ne_L : i ≠ P.length := fun heq => hL_nA (heq ▸ hiA)
      have hwi := (Finset.mem_filter.mp hiA).2
      have hwk : ¬ G.Adj w (P.getVert (i + 1)) := fun hc =>
        hsucc_nA i hiA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)
      have hadj : G.Adj (P.getVert i) (P.getVert (i + 1)) :=
        adj_getVert_succ_of_lt P (by omega)
      have hd2 := h_dist2_of i (i + 1) hi_lt_range (by omega) hwi hwk hadj
      exact hd2 ▸ ⟨1, rfl⟩
  have hInjOn : Set.InjOn P.getVert Idx := fun i hi j hj heq =>
    getVert_injOn_of_isPath hP (hIdx_le i hi) (hIdx_le j hj) heq
  have hsub_even : Idx.image P.getVert ⊆ Finset.univ.filter fun z => z ≠ w ∧ Even (G.dist w z) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIdx_dist j hj⟩
  have hcard1 := Finset.card_le_card hsub_even
  rw [Finset.card_image_of_injOn hInjOn] at hcard1
  have hcard2 := card_pos_even_dist_le_sigma G hσ w
  omega

end LongestPathExtension

end Wowii189
