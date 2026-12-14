module

public import Wowii189.ComponentBounds

/-!
# Menger-Free Chvátal–Erdős Traceability Theorem via Longest-Path Components

Proves a Menger-free traceability theorem (`traceable_of_indep_le_cut_add_one`): if every
non-trivial vertex separator `S` separating a nonempty closed-neighborhood-saturated component `C₁`
from a nonempty `C₂` satisfies `|S| ≥ k`, and every independent set `I` has `|I| ≤ k + 1`,
then `G` is traceable (admits a Hamiltonian path).

Rather than invoking Menger's theorem, the proof works directly from a longest path `P`:
if `P` is not Hamiltonian, any outside component `H` of `G - V(P)` is separated from
`V(P) \ A` by its path attachment set `A = attachSet G p H` (`attachSet_separates_complComp`),
while `u ∈ H` together with `a` (or `b`) and the immediate successors (or predecessors) of `A`
along `P` form an independent set of size `|A| + 2` (`attachSet_succ_indep`, `attachSet_pred_indep`).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ChvatalErdos

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma attachSet_separates_complComp
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) :
    Disjoint (complComp G p w₀) (attachSet G p (complComp G p w₀)) ∧
      (a ∉ attachSet G p (complComp G p w₀) ∧ b ∉ attachSet G p (complComp G p w₀)) ∧
      (∀ u ∈ complComp G p w₀, ∀ z : α, G.Adj u z →
        z ∈ complComp G p w₀ ∨ z ∈ attachSet G p (complComp G p w₀)) ∧
      ((complComp G p w₀).Nonempty ∧
        (p.support.toFinset \ attachSet G p (complComp G p w₀)).Nonempty) ∧
      (Disjoint (complComp G p w₀) (p.support.toFinset \ attachSet G p (complComp G p w₀)) ∧
        Disjoint (attachSet G p (complComp G p w₀))
          (p.support.toFinset \ attachSet G p (complComp G p w₀))) ∧
      (∀ u ∈ complComp G p w₀,
        ∀ z ∈ p.support.toFinset \ attachSet G p (complComp G p w₀), ¬ G.Adj u z) := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  have hdisj_HA : Disjoint H A := by
    rw [Finset.disjoint_left]
    intro x hxH hxA
    exact complComp_disjoint_support hxH (mem_attachSet.mp hxA).1
  have ha_nmem : a ∉ A := by
    intro haA
    obtain ⟨_, u, huH, hua⟩ := mem_attachSet.mp haA
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen (complComp_disjoint_support huH) hua
  have hb_nmem : b ∉ A := by
    intro hbA
    obtain ⟨_, u, huH, hub⟩ := mem_attachSet.mp hbA
    exact longestPath_not_adj_end_of_not_mem hmax hp hlen (complComp_disjoint_support huH) hub
  have hnbrs : ∀ u ∈ H, ∀ z : α, G.Adj u z → z ∈ H ∨ z ∈ A := by
    intro u hu z huz
    by_cases hz_supp : z ∈ p.support
    · exact Or.inr (mem_attachSet.mpr ⟨hz_supp, u, hu, huz⟩)
    · exact Or.inl (complComp_adj_mem hu hz_supp huz)
  have hH_ne : H.Nonempty := ⟨w₀, mem_complComp_self G hw₀⟩
  have hC2_ne : (p.support.toFinset \ A).Nonempty :=
    ⟨a, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, ha_nmem⟩⟩
  have hdisj_HC2 : Disjoint H (p.support.toFinset \ A) := by
    rw [Finset.disjoint_left]
    intro x hxH hxC2
    exact complComp_disjoint_support hxH (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxC2).1)
  have hdisj_AC2 : Disjoint A (p.support.toFinset \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxC2
    exact (Finset.mem_sdiff.mp hxC2).2 hxA
  have hno_edge : ∀ u ∈ H, ∀ z ∈ p.support.toFinset \ A, ¬ G.Adj u z := by
    intro u hu z hzC2 huz
    rcases hnbrs u hu z huz with hzH | hzA
    · exact Finset.disjoint_left.mp hdisj_HC2 hzH hzC2
    · exact Finset.disjoint_left.mp hdisj_AC2 hzA hzC2
  exact ⟨hdisj_HA, ⟨ha_nmem, hb_nmem⟩, hnbrs, ⟨hH_ne, hC2_ne⟩, ⟨hdisj_HC2, hdisj_AC2⟩, hno_edge⟩

theorem attachSet_succ_indep
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) (hu : u ∈ complComp G p w₀) :
    ∃ I : Finset α,
      I.card = (attachSet G p (complComp G p w₀)).card + 2 ∧
      ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  have hsep := attachSet_separates_complComp hmax hp hlen hw₀
  have ha_nmem : a ∉ A := hsep.2.1.1
  have hb_nmem : b ∉ A := hsep.2.1.2
  let I_A := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ A
  have hIA_bounds : ∀ i ∈ I_A, 0 < i ∧ i < p.length := by
    intro i hi
    have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hi_A : p.getVert i ∈ A := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      rw [Walk.getVert_zero] at hi_A
      exact ha_nmem hi_A
    have hiL : i ≠ p.length := by
      intro hL
      rw [hL, Walk.getVert_length] at hi_A
      exact hb_nmem hi_A
    omega
  have hIA_card : I_A.card = A.card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      exact getVert_inj_of_isPath hp hi_le hj_le heq
    · intro x hxA
      have hx_supp : x ∈ p.support := (mem_attachSet.mp hxA).1
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hxA⟩, hi_eq⟩
  let A_succ := I_A.image fun i => p.getVert (i + 1)
  have hA_succ_card : A_succ.card = I_A.card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj heq
    have hbi := hIA_bounds i hi
    have hbj := hIA_bounds j hj
    have hinj := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (by omega : j + 1 ≤ p.length) heq
    omega
  have ha_nmem_succ : a ∉ A_succ := by
    intro ha_mem
    obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp ha_mem
    have hbi := hIA_bounds i hi
    have h0 : p.getVert (i + 1) = p.getVert 0 := by simpa [Walk.getVert_zero] using hi_eq
    have hinj := getVert_inj_of_isPath hp (by omega : i + 1 ≤ p.length) (Nat.zero_le _) h0
    omega
  have hu_nsupp : u ∉ p.support := complComp_disjoint_support hu
  have hu_nmem : u ∉ insert a A_succ := by
    intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hu_nsupp p.start_mem_support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm'
      exact hu_nsupp (Walk.getVert_mem_support p (i + 1))
  let I := insert u (insert a A_succ)
  have hI_card : I.card = A.card + 2 := by
    rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_insert_of_notMem ha_nmem_succ,
      hA_succ_card, hIA_card]
  have hu_nadj_a : ¬ G.Adj u a := longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nsupp
  have hu_nadj_succ : ∀ i ∈ I_A, ¬ G.Adj u (p.getVert (i + 1)) := by
    intro i hi
    have hbi := hIA_bounds i hi
    obtain ⟨_, v, hvH, hvi⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    obtain ⟨q, hq, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hvH hu
    exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq hq_disj hbi.2 hvi
  have ha_nadj_succ : ∀ i ∈ I_A, ¬ G.Adj a (p.getVert (i + 1)) := by
    intro i hi
    have hbi := hIA_bounds i hi
    obtain ⟨_, v, hvH, hvi⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
    exact longestPath_not_adj_start_succ_of_not_mem hmax hp hlen
      (complComp_disjoint_support hvH) hbi.2 hvi
  have hsucc_nadj_succ : ∀ i ∈ I_A, ∀ j ∈ I_A,
      ¬ G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) := by
    intro i hi j hj hadj
    by_cases hij : i = j
    · subst hij
      exact hadj.ne rfl
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hbi := hIA_bounds i hi
        have hbj := hIA_bounds j hj
        obtain ⟨_, v₁, hv₁H, hv₁i⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
        obtain ⟨_, v₂, hv₂H, hv₂j⟩ := mem_attachSet.mp (Finset.mem_filter.mp hj).2
        obtain ⟨q, hq, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hv₁H hv₂H
        exact longestPath_not_adj_succ_of_disjoint_path hmax hp hlen hq hq_disj hlt hbj.2
          hv₁i hv₂j hadj
      · have hbi := hIA_bounds i hi
        have hbj := hIA_bounds j hj
        obtain ⟨_, v₂, hv₂H, hv₂j⟩ := mem_attachSet.mp (Finset.mem_filter.mp hj).2
        obtain ⟨_, v₁, hv₁H, hv₁i⟩ := mem_attachSet.mp (Finset.mem_filter.mp hi).2
        obtain ⟨q, hq, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hv₂H hv₁H
        exact longestPath_not_adj_succ_of_disjoint_path hmax hp hlen hq hq_disj hgt hbi.2
          hv₂j hv₁i hadj.symm
  refine ⟨I, hI_card, fun x hx y hy hadj => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hadj.ne rfl
    · rcases Finset.mem_insert.mp hy' with rfl | hy''
      · exact hu_nadj_a hadj
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy''
        exact hu_nadj_succ j hj hadj
  · rcases Finset.mem_insert.mp hx' with rfl | hx''
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hu_nadj_a hadj.symm
      · rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact hadj.ne rfl
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy''
          exact ha_nadj_succ j hj hadj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx''
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hu_nadj_succ i hi hadj.symm
      · rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact ha_nadj_succ i hi hadj.symm
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy''
          exact hsucc_nadj_succ i hi j hj hadj

theorem attachSet_pred_indep
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) (hu : u ∈ complComp G p w₀) :
    ∃ I : Finset α,
      I.card = (attachSet G p (complComp G p w₀)).card + 2 ∧
      ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  have hcompl_eq : complComp G p.reverse w₀ = complComp G p w₀ := by
    ext z
    simp only [complComp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, fun x hx => by simpa using hq x hx⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, fun x hx => by simpa using hq x hx⟩
  have hattach_eq : attachSet G p.reverse (complComp G p.reverse w₀) =
      attachSet G p (complComp G p w₀) := by
    ext x
    simp only [mem_attachSet, Walk.support_reverse, List.mem_reverse, hcompl_eq]
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw₀_rev : w₀ ∉ p.reverse.support := by simpa using hw₀
  have hu_rev : u ∈ complComp G p.reverse w₀ := hcompl_eq ▸ hu
  obtain ⟨I, hI_card, hI_indep⟩ :=
    attachSet_succ_indep hmax hp_rev hlen_rev hw₀_rev hu_rev
  exact ⟨I, hattach_eq ▸ hI_card, hI_indep⟩

/-- **Menger-Free Chvátal–Erdős Traceability Theorem**: If every vertex separator `S` isolating a
nonempty closed-neighborhood-saturated component `C₁` from a nonempty `C₂` satisfies `k ≤ |S|`,
and every independent set `I` has `|I| ≤ k + 1`, then `G` admits a Hamiltonian path. -/
theorem traceable_of_indep_le_cut_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) {k : ℕ}
    (hconn : ∀ (S C₁ C₂ : Finset α),
      C₁.Nonempty → C₂.Nonempty → Disjoint C₁ S → Disjoint C₂ S → Disjoint C₁ C₂ →
      (∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) →
      (∀ u ∈ C₁, ∀ w : α, G.Adj u w → w ∈ C₁ ∨ w ∈ S) →
      k ≤ S.card)
    (hind : ∀ I : Finset α, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have _ := h
  let Good : ℕ → Prop := fun m => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = m
  let L := Nat.findGreatest Good (Fintype.card α)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
  have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨a, b, p, hp_path, hp_len⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
  have hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
    intro a' b' q hq_path
    have hq_le : q.length + 1 ≤ Fintype.card α := by
      simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
    exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
  by_cases hall : ∀ w : α, w ∈ p.support
  · exact ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hall⟩
  · exfalso
    push Not at hall
    obtain ⟨w₀, hw₀⟩ := hall
    let H := complComp G p w₀
    let A := attachSet G p H
    let C₂ := p.support.toFinset \ A
    let hsep := attachSet_separates_complComp hmax hp_path hp_len hw₀
    have hk_le_A : k ≤ A.card :=
      hconn A H C₂ hsep.2.2.2.1.1 hsep.2.2.2.1.2 hsep.1 hsep.2.2.2.2.1.2.symm hsep.2.2.2.2.1.1
        hsep.2.2.2.2.2 hsep.2.2.1
    obtain ⟨I, hI_card, hI_indep⟩ :=
      attachSet_succ_indep hmax hp_path hp_len hw₀ (mem_complComp_self G hw₀)
    have hI_le := hind I hI_indep
    dsimp only [A, H] at hk_le_A
    omega

end ChvatalErdos

end Wowii189
