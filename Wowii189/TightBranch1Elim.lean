module

public import Wowii189.Branch1Gaps
public import Wowii189.LayerBounds
public import Wowii189.SingletonComp

/-!
# Elimination of Tight and Near-Tight Branch 1 Components

Eliminates all non-singleton longest-path complement components `H = complComp G p w₀`
with `2 * |H| = σ(G) + 2` (for all `σ(G) ≥ 6`, complementing `σ(G) = 4` in `LayerBounds`)
and `2 * |H| = σ(G) + 3` (for all `σ(G) ≥ 5`), upgrading the universal longest-path
dichotomy to `2 * |H| ≥ σ(G) + 4` across all `σ(G) ≥ 5`:

1. **Clique Paths & Quadratic Longest-Path / `L_3` Bounds (Section 1)**:
   - `exists_path_in_clique_from` & `exists_path_in_clique_between`: spanning paths of
     length `|H| - 1` inside a clique `H`.
   - `longestPath_length_ge_of_clique_attach` & `longestPath_length_ge_or_all_prefix_adj`:
     `m * |H| + m + σ ≤ L + c` when an `m`-element attachment subset satisfies
     `h`-bounded endpoints and `(h + 1)`-separated indices.
   - `card_L3_upper_of_attach_cover`: unified quadratic upper bound on `|S|` covered by
     `M_u ∪ C₀` (`S.card + (c - 1) * C₀.card + m * m + ∑ x ∈ A_u, (s_x + ex_x) ≤ m * (σ + 1)`).
2. **Elimination of `2 * |H| = σ(G) + 2` (Section 2)**:
   - `not_complComp_two_mul_card_eq_sigma_add_two` for all `σ(G) ≥ 6`.
3. **Elimination of `2 * |H| = σ(G) + 3` (Section 3)**:
   - `not_complComp_two_mul_card_eq_sigma_add_three` for all `σ(G) ≥ 5`.
4. **Upgraded All-`σ` Dichotomy (Section 4)**:
   - `longestPath_dichotomy_ge_sigma_add_four` for all `σ(G) ≥ 5`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section TightBranch1Elim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Clique Paths and Quadratic Longest-Path / `L_3` Bounds -/

omit [Fintype α] in
private lemma exists_path_in_clique_from_aux (G : SimpleGraph α) :
    ∀ (k : ℕ) (H : Finset α), H.card = k →
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) →
      ∀ u ∈ H, ∃ v ∈ H, ∃ q : G.Walk u v,
        q.IsPath ∧ q.length + 1 = k ∧ ∀ z ∈ q.support, z ∈ H
  | 0, H, hk, _, u, hu => by
      have hpos : 0 < H.card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
  | 1, H, hk, _, u, hu => by
      exact ⟨u, hu, .nil, Walk.IsPath.nil, rfl, fun z hz => by
        rw [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hu⟩
  | k + 2, H, hk, hcl, u, hu => by
      let H' := H.erase u
      have hH'_card : H'.card = k + 1 := by
        have h1 := Finset.card_erase_add_one hu
        dsimp only [H'] at *; omega
      have hH'_ne : H'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw'⟩ := hH'_ne
      have hwH : w ∈ H := Finset.mem_of_mem_erase hw'
      have huw_ne : u ≠ w := (Finset.mem_erase.mp hw').1.symm
      have huw : G.Adj u w := hcl u hu w hwH huw_ne
      have hcl' : ∀ x ∈ H', ∀ y ∈ H', x ≠ y → G.Adj x y := fun x hx y hy hne =>
        hcl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
      obtain ⟨v, hv', q, hq_path, hq_len, hq_supp⟩ :=
        exists_path_in_clique_from_aux G (k + 1) H' hH'_card hcl' w hw'
      have hu_nmem : u ∉ q.support := fun hm =>
        (Finset.mem_erase.mp (hq_supp u hm)).1 rfl
      refine ⟨v, Finset.mem_of_mem_erase hv', Walk.cons huw q, Walk.IsPath.cons hq_path hu_nmem,
        by simp [hq_len], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hu
      · exact Finset.mem_of_mem_erase (hq_supp z hz')

omit [Fintype α] in
/-- Every vertex `u` in a clique `H` starts a simple path inside `H` of length `|H| - 1`. -/
theorem exists_path_in_clique_from (G : SimpleGraph α) {H : Finset α}
    (hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) {u : α} (hu : u ∈ H) :
    ∃ v ∈ H, ∃ q : G.Walk u v, q.IsPath ∧ q.length + 1 = H.card ∧ ∀ z ∈ q.support, z ∈ H :=
  exists_path_in_clique_from_aux G H.card H rfl hcl u hu

omit [Fintype α] in
private lemma exists_path_in_clique_between_aux (G : SimpleGraph α) :
    ∀ (k : ℕ) (H : Finset α), H.card = k → 2 ≤ k →
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) →
      ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∃ q : G.Walk u v,
        q.IsPath ∧ q.length + 1 = k ∧ ∀ z ∈ q.support, z ∈ H
  | 0, _, _, hk2, _, _, _, _, _, _ => by omega
  | 1, _, _, hk2, _, _, _, _, _, _ => by omega
  | 2, H, hk, _, hcl, u, hu, v, hv, huv => by
      refine ⟨Walk.cons (hcl u hu v hv huv) .nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [huv]), rfl, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hu
      · exact hv
  | k + 3, H, hk, _, hcl, u, hu, v, hv, huv => by
      let H' := H.erase u
      have hH'_card : H'.card = k + 2 := by
        have h1 := Finset.card_erase_add_one hu
        dsimp only [H'] at *; omega
      have hv' : v ∈ H' := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hH'_er_ne : (H'.erase v).Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 := Finset.card_erase_add_one hv'
        omega
      obtain ⟨w, hw''⟩ := hH'_er_ne
      have hw' : w ∈ H' := Finset.mem_of_mem_erase hw''
      have hwu : u ≠ w := (Finset.mem_erase.mp hw').1.symm
      have hwv : w ≠ v := (Finset.mem_erase.mp hw'').1
      have hwH : w ∈ H := Finset.mem_of_mem_erase hw'
      have huw : G.Adj u w := hcl u hu w hwH hwu
      have hcl' : ∀ x ∈ H', ∀ y ∈ H', x ≠ y → G.Adj x y := fun x hx y hy hne =>
        hcl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
      obtain ⟨q, hq_path, hq_len, hq_supp⟩ :=
        exists_path_in_clique_between_aux G (k + 2) H' hH'_card (by omega) hcl' w hw' v hv' hwv
      have hu_nmem : u ∉ q.support := fun hm =>
        (Finset.mem_erase.mp (hq_supp u hm)).1 rfl
      refine ⟨Walk.cons huw q, Walk.IsPath.cons hq_path hu_nmem, by simp [hq_len], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hu
      · exact Finset.mem_of_mem_erase (hq_supp z hz')

omit [Fintype α] in
/-- Any two distinct vertices `u ≠ v` in a clique `H` are joined by a spanning path in `H`
of length `|H| - 1`. -/
theorem exists_path_in_clique_between (G : SimpleGraph α) {H : Finset α}
    (hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) {u v : α}
    (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length + 1 = H.card ∧ ∀ z ∈ q.support, z ∈ H := by
  have h2 : 2 ≤ H.card := by
    have hsub : ({u, v} : Finset α) ⊆ H := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu
      · rw [Finset.mem_singleton.mp hz']; exact hv
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair huv] at hc
  exact exists_path_in_clique_between_aux G H.card H rfl h2 hcl u hu v hv huv

omit [Fintype α] in
private lemma orderEmb_sum_sub_eq (m : ℕ) (hm : 1 ≤ m) (e : Fin m ↪o ℕ) :
    ∀ (r : ℕ) (hr : r < m),
      ∑ k : Fin r, (e ⟨k.1 + 1, by omega⟩ - e ⟨k.1, by omega⟩) =
        e ⟨r, hr⟩ - e ⟨0, hm⟩ := by
  intro r
  induction r with
  | zero =>
      intro hr
      simp
  | succ r ih =>
      intro hr
      have hr0 : r < m := by omega
      rw [Fin.sum_univ_castSucc]
      have hih := ih hr0
      have hle1 : e ⟨0, hm⟩ ≤ e ⟨r, hr0⟩ := e.monotone (by simp [Fin.le_def])
      have hle2 : e ⟨r, hr0⟩ ≤ e ⟨r + 1, hr⟩ := e.monotone (by simp [Fin.le_def])
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      omega

private lemma longestPath_length_ge_of_clique_attach_core {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected)
    {L σ h : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hh_pos : 1 ≤ h)
    {I : Finset ℕ} (hI_sub : I ⊆ Finset.range (L + 1)) (hm2 : 2 ≤ I.card)
    (hI_bounds : ∀ i ∈ I, h ≤ i ∧ i + h ≤ L)
    (hI_gap : ∀ i ∈ I, ∀ j ∈ I, i < j → h + 1 ≤ j - i)
    (hI_no_block : ∀ i ∈ I, ∀ t : ℕ, 1 ≤ t → t ≤ h → i + t ≤ L → ¬ G.Adj a (p.getVert (i + t)))
    (ha_deg : σ ≤ G.degree a) :
    let c := (I.filter fun i => G.Adj a (p.getVert i)).card
    let e := I.orderEmbOfFin rfl
    (I.card * h + I.card + σ ≤ L + c) ∧
      ((∀ t : ℕ, 1 ≤ t → t < e ⟨0, by omega⟩ → G.Adj a (p.getVert t)) ∨
        I.card * h + I.card + σ + 1 ≤ L + c) := by
  classical
  let m := I.card
  let e : Fin m ↪o ℕ := I.orderEmbOfFin rfl
  let c := (I.filter fun i => G.Adj a (p.getVert i)).card
  have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross hG hmax hp hlen hw₀
  let N_idx : Finset ℕ := (Finset.range L).filter fun t => G.Adj a (p.getVert t)
  have hN_card : N_idx.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun t _ => p.getVert t) ?_ ?_ ?_
    · intro t ht
      exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp ht).2
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
      have hx_supp : x ∈ p.support := by
        by_contra hnx
        exact longestPath_not_adj_start_of_not_mem hmax hp hlen hnx hax.symm
      obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have ht_lt_L : t < L := by
        have hne_L : t ≠ L := by
          intro heq; subst heq
          rw [← hlen, Walk.getVert_length] at ht_eq
          exact hnc.1 (ht_eq ▸ hax)
        omega
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt_L, ht_eq ▸ hax⟩, ht_eq⟩
  have h0_nmem : 0 ∉ N_idx := by
    intro hm
    have ha0 := (Finset.mem_filter.mp hm).2
    rw [Walk.getVert_zero] at ha0
    exact G.loopless.irrefl a ha0
  have he_mem : ∀ r : Fin m, e r ∈ I := fun r => Finset.orderEmbOfFin_mem I rfl r
  have he_bounds : ∀ r : Fin m, h ≤ e r ∧ e r + h ≤ L := fun r => hI_bounds (e r) (he_mem r)
  have he_gap : ∀ r₁ r₂ : Fin m, r₁ < r₂ → e r₁ + h + 1 ≤ e r₂ := fun r₁ r₂ hr => by
    have hlt : e r₁ < e r₂ := e.strictMono hr
    have := hI_gap (e r₁) (he_mem r₁) (e r₂) (he_mem r₂) hlt
    omega
  have hN_inter_eq : N_idx ∩ I = I.filter fun i => G.Adj a (p.getVert i) := by
    ext i
    simp only [N_idx, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hai⟩, hiI⟩; exact ⟨hiI, hai⟩
    · rintro ⟨hiI, hai⟩
      have hb := hI_bounds i hiI
      exact ⟨⟨by omega, hai⟩, hiI⟩
  let N_out := N_idx \ I
  have hN_split : N_out.card + c = G.degree a := by
    dsimp only [N_out, c]
    rw [← hN_inter_eq, ← hN_card]
    exact Finset.card_sdiff_add_card_inter N_idx I
  let J₀ : Finset ℕ := Finset.Ico 1 (e ⟨0, by omega⟩)
  let J_mid : Fin (m - 1) → Finset ℕ := fun r =>
    Finset.Ico (e ⟨r.1, by omega⟩ + h + 1) (e ⟨r.1 + 1, by omega⟩)
  let J_last : Finset ℕ := Finset.Ico (e ⟨m - 1, by omega⟩ + h + 1) L
  have hN_out_sub : N_out ⊆ J₀ ∪ (Finset.univ.biUnion J_mid ∪ J_last) := by
    intro t ht
    have ht_N := (Finset.mem_sdiff.mp ht).1
    have ht_nI := (Finset.mem_sdiff.mp ht).2
    have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht_N).1
    have hat : G.Adj a (p.getVert t) := (Finset.mem_filter.mp ht_N).2
    have ht_ge1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      exact h0_nmem ht_N
    have ht_not_block : ∀ r : Fin m, ¬ (e r ≤ t ∧ t ≤ e r + h) := by
      intro r ⟨hle1, hle2⟩
      by_cases heq : t = e r
      · exact ht_nI (heq ▸ he_mem r)
      · have h1 : 1 ≤ t - e r := by omega
        have h2 : t - e r ≤ h := by omega
        have h3 : e r + (t - e r) ≤ L := by omega
        have hbad := hI_no_block (e r) (he_mem r) (t - e r) h1 h2 h3
        rw [show e r + (t - e r) = t by omega] at hbad
        exact hbad hat
    by_cases hlt0 : t < e ⟨0, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨ht_ge1, hlt0⟩)
    · apply Finset.mem_union_right
      let S_below : Finset (Fin m) := Finset.univ.filter fun r : Fin m => e r ≤ t
      have hS_ne : S_below.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      let r₀ := S_below.max' hS_ne
      have hr₀_le : e r₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_below hS_ne)).2
      have hr₀_ge_h : e r₀ + h + 1 ≤ t := by
        have := ht_not_block r₀
        omega
      by_cases hlast : r₀.1 = m - 1
      · apply Finset.mem_union_right
        have hr₀_eq : r₀ = ⟨m - 1, by omega⟩ := Fin.ext hlast
        rw [hr₀_eq] at hr₀_ge_h
        exact Finset.mem_Ico.mpr ⟨hr₀_ge_h, ht_lt⟩
      · apply Finset.mem_union_left
        have hr₀_lt : r₀.1 + 1 < m := by omega
        let r₁ : Fin m := ⟨r₀.1 + 1, hr₀_lt⟩
        have hr₁_nmem : r₁ ∉ S_below := fun hm => by
          have hle := Finset.le_max' S_below r₁ hm
          have hlt : r₀ < r₁ := by simp [Fin.lt_def, r₁]
          exact absurd hle (not_le_of_gt hlt)
        have ht_lt_r₁ : t < e r₁ := by
          by_contra hge
          exact hr₁_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        refine Finset.mem_biUnion.mpr ⟨⟨r₀.1, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Finset.mem_Ico.mpr ⟨hr₀_ge_h, ht_lt_r₁⟩
  have hN_out_le_sum : N_out.card ≤ J₀.card + (∑ r : Fin (m - 1), (J_mid r).card) + J_last.card := by
    have hc1 := Finset.card_le_card hN_out_sub
    have hc2 := Finset.card_union_le J₀ (Finset.univ.biUnion J_mid ∪ J_last)
    have hc3 := Finset.card_union_le (Finset.univ.biUnion J_mid) J_last
    have hc4 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (m - 1)))) (t := J_mid)
    omega
  have hJ0_card : J₀.card = e ⟨0, by omega⟩ - 1 := by
    have h01 := he_bounds ⟨0, by omega⟩
    dsimp only [J₀]; rw [Nat.card_Ico]
  have hJmid_sum : (∑ r : Fin (m - 1), (J_mid r).card) + (m - 1) * (h + 1) =
      e ⟨m - 1, by omega⟩ - e ⟨0, by omega⟩ := by
    have hterm : ∀ r : Fin (m - 1), (J_mid r).card + (h + 1) =
        e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩ := fun r => by
      have hg := he_gap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (by simp [Fin.lt_def])
      dsimp only [J_mid]; rw [Nat.card_Ico]; omega
    have hsum_add : (∑ r : Fin (m - 1), ((J_mid r).card + (h + 1))) =
        ∑ r : Fin (m - 1), (e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) :=
      Finset.sum_congr rfl fun r _ => hterm r
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      orderEmb_sum_sub_eq m (by omega) e (m - 1) (by omega)] at hsum_add
    exact hsum_add
  have hJlast_card : J_last.card + e ⟨m - 1, by omega⟩ + h ≤ L := by
    dsimp only [J_last]; rw [Nat.card_Ico]
    have hlb := he_bounds ⟨m - 1, by omega⟩
    omega
  have hJ_total : J₀.card + (∑ r : Fin (m - 1), (J_mid r).card) + J_last.card + (m * h + m) ≤ L := by
    have h0b := he_bounds ⟨0, by omega⟩
    have hlb := he_bounds ⟨m - 1, by omega⟩
    have he0_le : e ⟨0, by omega⟩ ≤ e ⟨m - 1, by omega⟩ :=
      e.monotone (by simp [Fin.le_def])
    have hm_eq : (m - 1) * (h + 1) + h + 1 = m * h + m := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    dsimp only [m] at *
    omega
  have hmain : m * h + m + σ ≤ L + c := by
    dsimp only [m] at *
    omega
  refine ⟨hmain, ?_⟩
  by_cases hall : ∀ t : ℕ, 1 ≤ t → t < e ⟨0, by omega⟩ → G.Adj a (p.getVert t)
  · exact Or.inl hall
  · apply Or.inr
    push Not at hall
    obtain ⟨t₀, ht₀1, ht₀_lt, hnt₀⟩ := hall
    have ht₀_J0 : t₀ ∈ J₀ := Finset.mem_Ico.mpr ⟨ht₀1, ht₀_lt⟩
    have ht₀_nNout : t₀ ∉ N_out := fun hm =>
      hnt₀ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
    have hN_out_sub' : N_out ⊆ (J₀.erase t₀) ∪ (Finset.univ.biUnion J_mid ∪ J_last) := by
      intro t ht
      have hm := hN_out_sub ht
      rcases Finset.mem_union.mp hm with hJ | hR
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hJ⟩)
        intro heq; subst heq; exact ht₀_nNout ht
      · exact Finset.mem_union_right _ hR
    have hJ0_er_card : (J₀.erase t₀).card + 1 = J₀.card :=
      Finset.card_erase_add_one ht₀_J0
    have hc1 := Finset.card_le_card hN_out_sub'
    have hc2 := Finset.card_union_le (J₀.erase t₀) (Finset.univ.biUnion J_mid ∪ J_last)
    have hc3 := Finset.card_union_le (Finset.univ.biUnion J_mid) J_last
    have hc4 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (m - 1)))) (t := J_mid)
    dsimp only [m] at *
    omega

/-- In a longest path `p` missing a clique component `H` of size `h ≥ 4`, if an `m`-element
index subset `I` (`m ≥ 2`) of attachments satisfies `h ≤ i`, `i + h ≤ L`, and separation
`h + 1 ≤ j - i`, then `m * h + m + σ ≤ L + c` where `c` is the number of `a`-neighbors in `I`. -/
theorem longestPath_length_ge_of_clique_attach {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected)
    {L σ : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    {I : Finset ℕ} (hI_sub : I ⊆ Finset.range (L + 1)) (hm2 : 2 ≤ I.card)
    (hI_att : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (hI_gap : ∀ i ∈ I, ∀ j ∈ I, i < j → (complComp G p w₀).card + 1 ≤ j - i)
    (ha_deg : σ ≤ G.degree a) :
    let c := (I.filter fun i => G.Adj a (p.getVert i)).card
    I.card * (complComp G p w₀).card + I.card + σ ≤ L + c := by
  classical
  let H := complComp G p w₀
  have hh_pos : 1 ≤ H.card := Finset.card_pos.mpr ⟨w₀, mem_complComp_self G hw₀⟩
  have hI_bounds : ∀ i ∈ I, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI_sub hi); omega
    obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp (hI_att i hi)
    obtain ⟨v, hvH, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hui
    dsimp only [H] at *; omega
  have hI_no_block : ∀ i ∈ I, ∀ t : ℕ, 1 ≤ t → t ≤ H.card → i + t ≤ L →
      ¬ G.Adj a (p.getVert (i + t)) := fun i hi t ht1 htH hit => by
    obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp (hI_att i hi)
    obtain ⟨v, hvH, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    dsimp only [H] at htH
    exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_path hdisj ht1 (by omega) hit hui
  exact (longestPath_length_ge_of_clique_attach_core hG hmax hp hlen hw₀ hh_pos hI_sub hm2
    hI_bounds hI_gap hI_no_block ha_deg).1

/-- Sharpening of `longestPath_length_ge_of_clique_attach`: either `m * |H| + m + σ + 1 ≤ L + c`
or `a` is adjacent to every prefix vertex `p.getVert t` with `1 ≤ t < min I`. -/
theorem longestPath_length_ge_or_all_prefix_adj {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected)
    {L σ : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    {I : Finset ℕ} (hI_sub : I ⊆ Finset.range (L + 1)) (hm2 : 2 ≤ I.card)
    (hI_att : ∀ i ∈ I, p.getVert i ∈ attachSet G p (complComp G p w₀))
    (hI_gap : ∀ i ∈ I, ∀ j ∈ I, i < j → (complComp G p w₀).card + 1 ≤ j - i)
    (ha_deg : σ ≤ G.degree a) :
    let c := (I.filter fun i => G.Adj a (p.getVert i)).card
    let e := I.orderEmbOfFin rfl
    (∀ t : ℕ, 1 ≤ t → t < e ⟨0, by omega⟩ → G.Adj a (p.getVert t)) ∨
      I.card * (complComp G p w₀).card + I.card + σ + 1 ≤ L + c := by
  classical
  let H := complComp G p w₀
  have hh_pos : 1 ≤ H.card := Finset.card_pos.mpr ⟨w₀, mem_complComp_self G hw₀⟩
  have hI_bounds : ∀ i ∈ I, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI_sub hi); omega
    obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp (hI_att i hi)
    obtain ⟨v, hvH, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hui
    dsimp only [H] at *; omega
  have hI_no_block : ∀ i ∈ I, ∀ t : ℕ, 1 ≤ t → t ≤ H.card → i + t ≤ L →
      ¬ G.Adj a (p.getVert (i + t)) := fun i hi t ht1 htH hit => by
    obtain ⟨_, u, huH, hui⟩ := mem_attachSet.mp (hI_att i hi)
    obtain ⟨v, hvH, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    dsimp only [H] at htH
    exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_path hdisj ht1 (by omega) hit hui
  exact (longestPath_length_ge_of_clique_attach_core hG hmax hp hlen hw₀ hh_pos hI_sub hm2
    hI_bounds hI_gap hI_no_block ha_deg).2

/-- Unified quadratic upper bound on a subset `S` (typically `distLayer G u 3` or its
`M_u`-covered part) around an attachment neighborhood `A_u = p.getVert '' I_u` of `u`:
when `S` contains `S_seeds = p_{i±2}` and is covered by `M_u = p_{i±1}` together with an
extra hub `z₀` (whose private coverage in `S \ S_seeds` is `C₀`), we have
`S.card + (c - 1) * C₀.card + m² + ∑ x ∈ A_u, (s x + ex x) ≤ m * (σ + 1)`. -/
private lemma card_L3_upper_of_attach_cover_extra [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {I_u : Finset ℕ} (_hI_sub : I_u ⊆ Finset.range (L + 1))
    (hI_bounds : ∀ i ∈ I_u, 2 ≤ i ∧ i + 2 ≤ L)
    (hI_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j)
    (hu_adj : ∀ i ∈ I_u, G.Adj u (p.getVert i))
    {S C₀ : Finset α} {z₀ : α}
    (hS_seeds_sub : ∀ z ∈ (I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2)), z ≠ z₀ → z ∈ S)
    (hS_disj_A : Disjoint S (I_u.image fun i => p.getVert i))
    (hS_disj_M : Disjoint S ((I_u.image fun i => p.getVert (i - 1)) ∪
        (I_u.image fun i => p.getVert (i + 1))))
    (hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ S, ¬ G.Adj (p.getVert i) z)
    (hC₀_sub : C₀ ⊆ S \ ((I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2))))
    (hC₀_adj : ∀ z ∈ C₀, G.Adj z₀ z)
    (hcov : ∀ z ∈ S \ (((I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2))) ∪ C₀),
        ∃ y ∈ (I_u.image fun i => p.getVert (i - 1)) ∪
          (I_u.image fun i => p.getVert (i + 1)), G.Adj y z)
    (hc_or_empty : C₀ = ∅ ∨
        1 ≤ ((I_u.image fun i => p.getVert i).filter fun x => G.Adj x z₀).card)
    {E : α → Finset α}
    (hE_sub : ∀ x ∈ I_u.image (fun i => p.getVert i), E x ⊆ secondNeighbors G x)
    (hE_disj_A : ∀ x ∈ I_u.image (fun i => p.getVert i),
        Disjoint (E x) (I_u.image fun i => p.getVert i))
    (hE_disj_M : ∀ x ∈ I_u.image (fun i => p.getVert i),
        Disjoint (E x) ((I_u.image fun i => p.getVert (i - 1)) ∪
          (I_u.image fun i => p.getVert (i + 1))))
    (hE_disj_S : ∀ x ∈ I_u.image (fun i => p.getVert i), Disjoint (E x) S) :
    let A_u := I_u.image fun i => p.getVert i
    let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪
        (I_u.image fun i => p.getVert (i + 1))
    let c := (A_u.filter fun x => G.Adj x z₀).card
    let s : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ A_u)).card
    let k : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ M_u)).card
    let ex : α → ℕ := fun x => k x - 2 * (s x + 1)
    S.card + (c - 1) * C₀.card + I_u.card * I_u.card +
        (if (I_u.image fun i => p.getVert (i - 2)) ∪
            (I_u.image fun i => p.getVert (i + 2)) ⊆ S
         then ∑ x ∈ A_u, (s x + ex x) else 0) +
        ∑ x ∈ A_u, (E x).card ≤
      I_u.card * (secondSmallestDegree G + 1) := by
  classical
  let σ := secondSmallestDegree G
  let A_u := I_u.image fun i => p.getVert i
  let M_left := I_u.image fun i => p.getVert (i - 1)
  let M_right := I_u.image fun i => p.getVert (i + 1)
  let M_u := M_left ∪ M_right
  let S_left := I_u.image fun i => p.getVert (i - 2)
  let S_right := I_u.image fun i => p.getVert (i + 2)
  let S_seeds := S_left ∪ S_right
  let c := (A_u.filter fun x => G.Adj x z₀).card
  let s : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ A_u)).card
  let k : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ M_u)).card
  let ex : α → ℕ := fun x => k x - 2 * (s x + 1)
  have hget_inj : ∀ {i j : ℕ}, i ≤ L → j ≤ L → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    exact getVert_inj_of_isPath hp (by omega) (by omega) heq
  have hsep_abs : ∀ i ∈ I_u, ∀ j ∈ I_u, i ≠ j → i + 5 ≤ j ∨ j + 5 ≤ i := fun i hi j hj hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (hI_sep i hi j hj hlt)
    · exact Or.inr (hI_sep j hj i hi hgt)
  have hAu_card : ∀ J ⊆ I_u, (J.image fun i => p.getVert i).card = J.card := fun J hJ => by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hbi := hI_bounds i (hJ hi); have hbj := hI_bounds j (hJ hj)
    exact hget_inj (by omega) (by omega) heq
  have hM_left_card : ∀ J ⊆ I_u, (J.image fun i => p.getVert (i - 1)).card = J.card :=
      fun J hJ => by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hbi := hI_bounds i (hJ hi); have hbj := hI_bounds j (hJ hj)
    have := hget_inj (by omega) (by omega) heq
    omega
  have hM_right_card : ∀ J ⊆ I_u, (J.image fun i => p.getVert (i + 1)).card = J.card :=
      fun J hJ => by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hbi := hI_bounds i (hJ hi); have hbj := hI_bounds j (hJ hj)
    have := hget_inj (by omega) (by omega) heq
    omega
  have hM_disj : ∀ J ⊆ I_u,
      Disjoint (J.image fun i => p.getVert (i - 1)) (J.image fun i => p.getVert (i + 1)) :=
      fun J hJ => by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy2
    have hbi := hI_bounds i (hJ hi); have hbj := hI_bounds j (hJ hj)
    have hinj := hget_inj (by omega) (by omega) heq
    by_cases hne : i = j
    · omega
    · rcases hsep_abs i (hJ hi) j (hJ hj) hne with h1 | h2 <;> omega
  have hM_sub_card : ∀ J ⊆ I_u,
      ((J.image fun i => p.getVert (i - 1)) ∪ (J.image fun i => p.getVert (i + 1))).card =
        2 * J.card := fun J hJ => by
    rw [Finset.card_union_of_disjoint (hM_disj J hJ), hM_left_card J hJ, hM_right_card J hJ]
    omega
  have hMu_card : M_u.card = 2 * I_u.card := hM_sub_card I_u (Finset.Subset.refl _)
  have hAM_disj : Disjoint A_u M_u := by
    rw [Finset.disjoint_left]
    intro x hxA hxM
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    have hbi := hI_bounds i hi
    rcases Finset.mem_union.mp hxM with hx1 | hx2
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx1
      have hbj := hI_bounds j hj
      have hinj := hget_inj (by omega) (by omega) heq
      by_cases hne : i = j
      · omega
      · rcases hsep_abs i hi j hj hne with h1 | h2 <;> omega
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx2
      have hbj := hI_bounds j hj
      have hinj := hget_inj (by omega) (by omega) heq
      by_cases hne : i = j
      · omega
      · rcases hsep_abs i hi j hj hne with h1 | h2 <;> omega
  have hS_left_card : S_left.card = I_u.card := by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
    have := hget_inj (by omega) (by omega) heq; omega
  have hS_right_card : S_right.card = I_u.card := by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
    have := hget_inj (by omega) (by omega) heq; omega
  have hS_lr_disj : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hz2
    have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
    have hinj := hget_inj (by omega) (by omega) heq
    by_cases hne : i = j
    · omega
    · rcases hsep_abs i hi j hj hne with h1 | h2 <;> omega
  have hS_seeds_card : S_seeds.card = 2 * I_u.card := by
    dsimp only [S_seeds]
    rw [Finset.card_union_of_disjoint hS_lr_disj, hS_left_card, hS_right_card]
    omega
  -- Map each y ∈ M_u to its seed in S_seeds
  let seed : α → α := fun y =>
    if hL : ∃ i ∈ I_u, y = p.getVert (i - 1) then p.getVert (hL.choose - 2)
    else if hR : ∃ i ∈ I_u, y = p.getVert (i + 1) then p.getVert (hR.choose + 2)
    else y
  have hseed_left : ∀ i ∈ I_u, seed (p.getVert (i - 1)) = p.getVert (i - 2) := fun i hi => by
    have hL : ∃ j ∈ I_u, p.getVert (i - 1) = p.getVert (j - 1) := ⟨i, hi, rfl⟩
    dsimp only [seed]
    simp only [hL, ↓reduceDIte]
    obtain ⟨hj_mem, hj_eq⟩ := hL.choose_spec
    have hbi := hI_bounds i hi; have hbj := hI_bounds hL.choose hj_mem
    have hinj := hget_inj (by omega) (by omega) hj_eq
    rw [show hL.choose = i by omega]
  have hseed_right : ∀ i ∈ I_u, seed (p.getVert (i + 1)) = p.getVert (i + 2) := fun i hi => by
    have hnL : ¬ ∃ j ∈ I_u, p.getVert (i + 1) = p.getVert (j - 1) := fun ⟨j, hj, heq⟩ => by
      have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
      have hinj := hget_inj (by omega) (by omega) heq
      by_cases hne : i = j
      · omega
      · rcases hsep_abs i hi j hj hne with h1 | h2 <;> omega
    have hR : ∃ j ∈ I_u, p.getVert (i + 1) = p.getVert (j + 1) := ⟨i, hi, rfl⟩
    dsimp only [seed]
    simp only [hnL, ↓reduceDIte, hR]
    obtain ⟨hj_mem, hj_eq⟩ := hR.choose_spec
    have hbi := hI_bounds i hi; have hbj := hI_bounds hR.choose hj_mem
    have hinj := hget_inj (by omega) (by omega) hj_eq
    rw [show hR.choose = i by omega]
  have hseed_prop : ∀ y ∈ M_u, seed y ∈ S_seeds ∧ G.Adj y (seed y) := fun y hy => by
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
      have hbi := hI_bounds i hi
      rw [hseed_left i hi]
      refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩), ?_⟩
      have hadj := p.adj_getVert_succ (i := i - 2) (by omega)
      rw [show i - 2 + 1 = i - 1 by omega] at hadj
      exact hadj.symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
      have hbi := hI_bounds i hi
      rw [hseed_right i hi]
      refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩), ?_⟩
      have hadj := p.adj_getVert_succ (i := i + 1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at hadj
      exact hadj
  have hseed_inj : Set.InjOn seed M_u := fun y₁ hy₁ y₂ hy₂ heq => by
    rcases Finset.mem_union.mp hy₁ with h1L | h1R
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1L
      rw [hseed_left i hi] at heq
      rcases Finset.mem_union.mp hy₂ with h2L | h2R
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2L
        rw [hseed_left j hj] at heq
        have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
        have hinj := hget_inj (by omega) (by omega) heq
        rw [show i - 1 = j - 1 by omega]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2R
        rw [hseed_right j hj] at heq
        have hz1 : p.getVert (i - 2) ∈ S_left := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hz2 : p.getVert (i - 2) ∈ S_right := heq ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
        exact absurd hz2 (Finset.disjoint_left.mp hS_lr_disj hz1)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1R
      rw [hseed_right i hi] at heq
      rcases Finset.mem_union.mp hy₂ with h2L | h2R
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2L
        rw [hseed_left j hj] at heq
        have hz1 : p.getVert (i + 2) ∈ S_right := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hz2 : p.getVert (i + 2) ∈ S_left := heq ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
        exact absurd hz1 (Finset.disjoint_left.mp hS_lr_disj hz2)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2R
        rw [hseed_right j hj] at heq
        have hbi := hI_bounds i hi; have hbj := hI_bounds j hj
        have hinj := hget_inj (by omega) (by omega) heq
        rw [show i + 1 = j + 1 by omega]
  have hseed_bij : ∀ z ∈ S_seeds, ∃! y, y ∈ M_u ∧ seed y = z := by
    have himg : M_u.image seed = S_seeds := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact (hseed_prop y hy).1
      · rw [Finset.card_image_of_injOn hseed_inj, hMu_card, hS_seeds_card]
    intro z hz
    rw [← himg] at hz
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hz
    exact ⟨y, ⟨hy, hy_eq⟩, fun y' ⟨hy', hy'_eq⟩ => hseed_inj hy' hy (hy'_eq.trans hy_eq.symm)⟩
  let S_rem := S \ (S_seeds ∪ C₀)
  let owner : α → α := fun z =>
    if hz : z ∈ S_rem then (hcov z hz).choose else z
  let C_of : α → Finset α := fun y =>
    if seed y ∈ S then insert (seed y) (S_rem.filter fun z => owner z = y)
    else S_rem.filter fun z => owner z = y
  have hCy_pos_of : ∀ y ∈ M_u, seed y ∈ S → 1 ≤ (C_of y).card := fun y _ hs => by
    dsimp only [C_of]
    simp only [hs, ↓reduceIte]
    exact Finset.card_pos.mpr ⟨seed y, Finset.mem_insert_self _ _⟩
  have hCy_adj : ∀ y ∈ M_u, ∀ z ∈ C_of y, G.Adj y z := fun y hy z hz => by
    dsimp only [C_of] at hz
    by_cases hs : seed y ∈ S
    · simp only [hs, ↓reduceIte] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (hseed_prop y hy).2
      · have hm := Finset.mem_filter.mp hz'
        have hm_rem := hm.1
        have hm_eq := hm.2
        dsimp only [owner] at hm_eq
        simp only [hm_rem, ↓reduceDIte] at hm_eq
        rw [← hm_eq]
        exact (hcov z hm_rem).choose_spec.2
    · simp only [hs, ↓reduceIte] at hz
      have hm := Finset.mem_filter.mp hz
      have hm_rem := hm.1
      have hm_eq := hm.2
      dsimp only [owner] at hm_eq
      simp only [hm_rem, ↓reduceDIte] at hm_eq
      rw [← hm_eq]
      exact (hcov z hm_rem).choose_spec.2
  have hCy_sub_S_sdiff_C0 : ∀ y ∈ M_u, C_of y ⊆ S \ C₀ := fun y hy z hz => by
    dsimp only [C_of] at hz
    by_cases hs : seed y ∈ S
    · simp only [hs, ↓reduceIte] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Finset.mem_sdiff.mpr ⟨hs, ?_⟩
        intro hc
        exact (Finset.mem_sdiff.mp (hC₀_sub hc)).2 (hseed_prop y hy).1
      · have hz_rem := (Finset.mem_filter.mp hz').1
        have hz_S := (Finset.mem_sdiff.mp hz_rem).1
        have hz_nU := (Finset.mem_sdiff.mp hz_rem).2
        exact Finset.mem_sdiff.mpr ⟨hz_S, fun hc => hz_nU (Finset.mem_union_right _ hc)⟩
    · simp only [hs, ↓reduceIte] at hz
      have hz_rem := (Finset.mem_filter.mp hz).1
      have hz_S := (Finset.mem_sdiff.mp hz_rem).1
      have hz_nU := (Finset.mem_sdiff.mp hz_rem).2
      exact Finset.mem_sdiff.mpr ⟨hz_S, fun hc => hz_nU (Finset.mem_union_right _ hc)⟩
  have hCy_disj : ∀ y₁ ∈ M_u, ∀ y₂ ∈ M_u, y₁ ≠ y₂ → Disjoint (C_of y₁) (C_of y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    dsimp only [C_of] at hz1 hz2
    have hz1' : z = seed y₁ ∨ z ∈ S_rem.filter (fun z => owner z = y₁) := by
      by_cases hs1 : seed y₁ ∈ S <;> simp only [hs1, ↓reduceIte] at hz1
      · exact Finset.mem_insert.mp hz1
      · exact Or.inr hz1
    have hz2' : z = seed y₂ ∨ z ∈ S_rem.filter (fun z => owner z = y₂) := by
      by_cases hs2 : seed y₂ ∈ S <;> simp only [hs2, ↓reduceIte] at hz2
      · exact Finset.mem_insert.mp hz2
      · exact Or.inr hz2
    rcases hz1' with rfl | h1f
    · rcases hz2' with hseq | h2f
      · exact hne (hseed_inj hy₁ hy₂ hseq)
      · have hz_rem := (Finset.mem_filter.mp h2f).1
        exact (Finset.mem_sdiff.mp hz_rem).2 (Finset.mem_union_left _ (hseed_prop y₁ hy₁).1)
    · rcases hz2' with hseq | h2f
      · have hz_rem := (Finset.mem_filter.mp h1f).1
        exact (Finset.mem_sdiff.mp hz_rem).2 (Finset.mem_union_left _ (hseq ▸ (hseed_prop y₂ hy₂).1))
      · have h1 := (Finset.mem_filter.mp h1f).2
        have h2 := (Finset.mem_filter.mp h2f).2
        exact hne (h1.symm.trans h2)
  have hS_sdiff_C0_eq : M_u.biUnion C_of = S \ C₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨y, hy, hzC⟩ := Finset.mem_biUnion.mp hz
      exact hCy_sub_S_sdiff_C0 y hy hzC
    · refine Finset.card_le_card fun z hz => ?_
      have hzS := (Finset.mem_sdiff.mp hz).1
      have hz_nC0 := (Finset.mem_sdiff.mp hz).2
      by_cases hz_seed : z ∈ S_seeds
      · obtain ⟨y, ⟨hy, hy_eq⟩, _⟩ := hseed_bij z hz_seed
        refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
        dsimp only [C_of]
        simp only [hy_eq, hzS, ↓reduceIte]
        exact Finset.mem_insert_self _ _
      · have hz_rem : z ∈ S_rem :=
          Finset.mem_sdiff.mpr ⟨hzS, fun hm => by
            rcases Finset.mem_union.mp hm with hs | hc
            · exact hz_seed hs
            · exact hz_nC0 hc⟩
        let y := owner z
        have hy : y ∈ M_u := by
          dsimp only [y, owner]; simp only [hz_rem, ↓reduceDIte]; exact (hcov z hz_rem).choose_spec.1
        refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
        dsimp only [C_of]
        by_cases hs : seed y ∈ S
        · simp only [hs, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz_rem, rfl⟩)
        · simp only [hs, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨hz_rem, rfl⟩
  have hSum_Cy : ∑ y ∈ M_u, (C_of y).card = (S \ C₀).card := by
    rw [← hS_sdiff_C0_eq]
    exact (Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne => hCy_disj y₁ hy₁ y₂ hy₂ hne).symm
  -- Per-vertex N₂(x) inequality for each x ∈ A_u (in ℤ)
  have hx_bound : ∀ x ∈ A_u,
      ((I_u.card + 1 + s x + ex x + (E x).card : ℕ) : ℤ) +
        (∑ y ∈ M_u.filter (G.Adj x), (((C_of y).card : ℤ) - 1)) +
        (if G.Adj x z₀ then (C₀.card : ℤ) else 0) ≤ (σ : ℤ) := by
    intro x hx
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp hx
    have hux : G.Adj u x := hi₀_eq ▸ hu_adj i₀ hi₀
    have hxn_S : ∀ z ∈ S, ¬ G.Adj x z := fun z hz => hi₀_eq ▸ hS_nadj_A i₀ hi₀ z hz
    let A_rem := A_u \ insert x (G.neighborFinset x)
    let I_x := I_u.filter fun i => p.getVert i = x ∨ G.Adj x (p.getVert i)
    have hIx_sub : I_x ⊆ I_u := Finset.filter_subset _ _
    let M_xp := (I_x.image fun i => p.getVert (i - 1)) ∪
        (I_x.image fun i => p.getVert (i + 1))
    let M_x_miss := M_xp \ G.neighborFinset x
    let S_x := (M_u.filter (G.Adj x)).biUnion C_of
    have hAR_sub_N2 : A_rem ⊆ secondNeighbors G x := fun x' hx' => by
      have hx'_A := (Finset.mem_sdiff.mp hx').1
      have hx'_nN := (Finset.mem_sdiff.mp hx').2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'_A
      have hne : p.getVert j ≠ x := fun h => hx'_nN (Finset.mem_insert.mpr (Or.inl h))
      have hnadj : ¬ G.Adj x (p.getVert j) := fun hadj =>
        hx'_nN (Finset.mem_insert_of_mem ((G.mem_neighborFinset x _).mpr hadj))
      exact mem_secondNeighbors.mpr ⟨hne, hnadj, u, hux.symm, hu_adj j hj⟩
    have hMxp_sub_Mu : M_xp ⊆ M_u :=
      Finset.union_subset ((Finset.image_subset_image hIx_sub).trans Finset.subset_union_left)
        ((Finset.image_subset_image hIx_sub).trans Finset.subset_union_right)
    have hMx_sub_N2 : M_x_miss ⊆ secondNeighbors G x := fun y hy => by
      have hy_xp := (Finset.mem_sdiff.mp hy).1
      have hy_nN := (Finset.mem_sdiff.mp hy).2
      have hne : y ≠ x := fun heq => by
        subst heq
        exact Finset.disjoint_left.mp hAM_disj hx (hMxp_sub_Mu hy_xp)
      have hnadj : ¬ G.Adj x y := fun hadj => hy_nN ((G.mem_neighborFinset x y).mpr hadj)
      have hex_adj : ∃ x' ∈ A_u, (x' = x ∨ G.Adj x x') ∧ G.Adj x' y := by
        rcases Finset.mem_union.mp hy_xp with hy1 | hy2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy1
          have hbj := hI_bounds j (hIx_sub hj)
          have hj_p := (Finset.mem_filter.mp hj).2
          have hadj := p.adj_getVert_succ (i := j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at hadj
          exact ⟨p.getVert j, Finset.mem_image.mpr ⟨j, hIx_sub hj, rfl⟩, hj_p, hadj.symm⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy2
          have hbj := hI_bounds j (hIx_sub hj)
          have hj_p := (Finset.mem_filter.mp hj).2
          exact ⟨p.getVert j, Finset.mem_image.mpr ⟨j, hIx_sub hj, rfl⟩, hj_p, p.adj_getVert_succ (by omega)⟩
      obtain ⟨x', _, hx'_eq_adj, hx'y⟩ := hex_adj
      rcases hx'_eq_adj with rfl | hxx'
      · exact absurd hx'y hnadj
      · exact mem_secondNeighbors.mpr ⟨hne, hnadj, x', hxx', hx'y⟩
    have hSx_sub_N2 : S_x ⊆ secondNeighbors G x := fun z hz => by
      obtain ⟨y, hyF, hzC⟩ := Finset.mem_biUnion.mp hz
      have hyM := (Finset.mem_filter.mp hyF).1
      have hxy := (Finset.mem_filter.mp hyF).2
      have hzS : z ∈ S := (Finset.mem_sdiff.mp (hCy_sub_S_sdiff_C0 y hyM hzC)).1
      have hne : z ≠ x := fun heq => Finset.disjoint_left.mp hS_disj_A hzS (heq ▸ hx)
      exact mem_secondNeighbors.mpr ⟨hne, hxn_S z hzS, y, hxy, hCy_adj y hyM z hzC⟩
    have hC0_sub_N2 : G.Adj x z₀ → C₀ ⊆ secondNeighbors G x := fun hxz₀ z hzC0 => by
      have hzS : z ∈ S := (Finset.mem_sdiff.mp (hC₀_sub hzC0)).1
      have hne : z ≠ x := fun heq => Finset.disjoint_left.mp hS_disj_A hzS (heq ▸ hx)
      exact mem_secondNeighbors.mpr ⟨hne, hxn_S z hzS, z₀, hxz₀, hC₀_adj z hzC0⟩
    have hAR_disj_Mx : Disjoint A_rem M_x_miss :=
      hAM_disj.mono (Finset.sdiff_subset) ((Finset.sdiff_subset).trans hMxp_sub_Mu)
    have hAR_disj_Sx : Disjoint A_rem S_x := by
      rw [Finset.disjoint_left]
      intro z hzA hzS
      obtain ⟨y, hyF, hzC⟩ := Finset.mem_biUnion.mp hzS
      have hzS' : z ∈ S := (Finset.mem_sdiff.mp (hCy_sub_S_sdiff_C0 y (Finset.mem_filter.mp hyF).1 hzC)).1
      exact Finset.disjoint_left.mp hS_disj_A hzS' (Finset.sdiff_subset hzA)
    have hMx_disj_Sx : Disjoint M_x_miss S_x := by
      rw [Finset.disjoint_left]
      intro z hzM hzS
      obtain ⟨y, hyF, hzC⟩ := Finset.mem_biUnion.mp hzS
      have hzS' : z ∈ S := (Finset.mem_sdiff.mp (hCy_sub_S_sdiff_C0 y (Finset.mem_filter.mp hyF).1 hzC)).1
      exact Finset.disjoint_left.mp hS_disj_M hzS' (hMxp_sub_Mu (Finset.sdiff_subset hzM))
    have hAR_disj_C0 : Disjoint A_rem C₀ := by
      rw [Finset.disjoint_left]
      intro z hzA hzC
      have hzS : z ∈ S := (Finset.mem_sdiff.mp (hC₀_sub hzC)).1
      exact Finset.disjoint_left.mp hS_disj_A hzS (Finset.sdiff_subset hzA)
    have hMx_disj_C0 : Disjoint M_x_miss C₀ := by
      rw [Finset.disjoint_left]
      intro z hzM hzC
      have hzS : z ∈ S := (Finset.mem_sdiff.mp (hC₀_sub hzC)).1
      exact Finset.disjoint_left.mp hS_disj_M hzS (hMxp_sub_Mu (Finset.sdiff_subset hzM))
    have hSx_disj_C0 : Disjoint S_x C₀ := by
      rw [Finset.disjoint_left]
      intro z hzS hzC
      obtain ⟨y, hyF, hzC'⟩ := Finset.mem_biUnion.mp hzS
      exact (Finset.mem_sdiff.mp (hCy_sub_S_sdiff_C0 y (Finset.mem_filter.mp hyF).1 hzC')).2 hzC
    have hN2_card_le :
        A_rem.card + M_x_miss.card + S_x.card + (E x).card +
          (if G.Adj x z₀ then C₀.card else 0) ≤ σ := by
      have hN2_le := card_secondNeighbors_le_sigma G hG hσ x
      have hAR_disj_E : Disjoint A_rem (E x) :=
        ((hE_disj_A x hx).mono_right Finset.sdiff_subset).symm
      have hMx_disj_E : Disjoint M_x_miss (E x) :=
        ((hE_disj_M x hx).mono_right (Finset.sdiff_subset.trans hMxp_sub_Mu)).symm
      have hSx_disj_E : Disjoint S_x (E x) := by
        refine ((hE_disj_S x hx).mono_right fun z hz => ?_).symm
        obtain ⟨y, hyF, hzC⟩ := Finset.mem_biUnion.mp hz
        exact (Finset.mem_sdiff.mp (hCy_sub_S_sdiff_C0 y (Finset.mem_filter.mp hyF).1 hzC)).1
      have hC0_disj_E : Disjoint C₀ (E x) :=
        ((hE_disj_S x hx).mono_right fun z hz => (Finset.mem_sdiff.mp (hC₀_sub hz)).1).symm
      by_cases hxz₀ : G.Adj x z₀
      · simp only [hxz₀, ↓reduceIte]
        have hsub : A_rem ∪ (M_x_miss ∪ (S_x ∪ (E x ∪ C₀))) ⊆ secondNeighbors G x :=
          Finset.union_subset hAR_sub_N2
            (Finset.union_subset hMx_sub_N2 (Finset.union_subset hSx_sub_N2
              (Finset.union_subset (hE_sub x hx) (hC0_sub_N2 hxz₀))))
        have hc := (Finset.card_le_card hsub).trans hN2_le
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
              ⟨hAR_disj_Mx, Finset.disjoint_union_right.mpr
                ⟨hAR_disj_Sx, Finset.disjoint_union_right.mpr ⟨hAR_disj_E, hAR_disj_C0⟩⟩⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
              ⟨hMx_disj_Sx, Finset.disjoint_union_right.mpr ⟨hMx_disj_E, hMx_disj_C0⟩⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
              ⟨hSx_disj_E, hSx_disj_C0⟩),
            Finset.card_union_of_disjoint hC0_disj_E.symm] at hc
        dsimp only [σ]; omega
      · simp only [hxz₀, ↓reduceIte, add_zero]
        have hsub : A_rem ∪ (M_x_miss ∪ (S_x ∪ E x)) ⊆ secondNeighbors G x :=
          Finset.union_subset hAR_sub_N2
            (Finset.union_subset hMx_sub_N2 (Finset.union_subset hSx_sub_N2 (hE_sub x hx)))
        have hc := (Finset.card_le_card hsub).trans hN2_le
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
              ⟨hAR_disj_Mx, Finset.disjoint_union_right.mpr ⟨hAR_disj_Sx, hAR_disj_E⟩⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
              ⟨hMx_disj_Sx, hMx_disj_E⟩),
            Finset.card_union_of_disjoint hSx_disj_E] at hc
        dsimp only [σ]; omega
    -- Compute A_rem.card, M_x_miss.card, S_x.card
    have hAR_card : I_u.card ≤ A_rem.card + 1 + s x := by
      have h1 : A_u.card = I_u.card := hAu_card I_u (Finset.Subset.refl _)
      have hsub_inter : A_u ∩ insert x (G.neighborFinset x) ⊆
          insert x ((G.neighborFinset x).filter (· ∈ A_u)) := fun z hz => by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hzN
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzN, (Finset.mem_inter.mp hz).1⟩)
      have hc := Finset.card_le_card hsub_inter
      have hx_nmem : x ∉ (G.neighborFinset x).filter (· ∈ A_u) := fun hm =>
        G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_filter.mp hm).1)
      rw [Finset.card_insert_of_notMem hx_nmem] at hc
      have hsp := Finset.card_sdiff_add_card_inter A_u (insert x (G.neighborFinset x))
      dsimp only [A_rem, s] at *; omega
    have hIx_card : I_x.card = s x + 1 := by
      have himg : I_x.image (fun i => p.getVert i) =
          insert x ((G.neighborFinset x).filter (· ∈ A_u)) := by
        ext z
        simp only [I_x, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨i, ⟨hi, hcond⟩, rfl⟩
          rcases hcond with rfl | hax
          · exact Or.inl rfl
          · exact Or.inr ⟨(G.mem_neighborFinset x _).mpr hax, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
        · rintro (rfl | ⟨hzN, hzA⟩)
          · exact ⟨i₀, ⟨hi₀, Or.inl hi₀_eq⟩, hi₀_eq⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA
            exact ⟨i, ⟨hi, Or.inr ((G.mem_neighborFinset x _).mp hzN)⟩, rfl⟩
      have hc := congrArg Finset.card himg
      rw [hAu_card I_x hIx_sub] at hc
      have hx_nmem : x ∉ (G.neighborFinset x).filter (· ∈ A_u) := fun hm =>
        G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_filter.mp hm).1)
      rw [Finset.card_insert_of_notMem hx_nmem] at hc
      dsimp only [s]; omega
    have hMxp_card : M_xp.card = 2 * (s x + 1) := by
      dsimp only [M_xp]
      rw [hM_sub_card I_x hIx_sub, hIx_card]
    have hMx_inter_le : (M_xp ∩ G.neighborFinset x).card ≤ k x := by
      refine Finset.card_le_card fun y hy => ?_
      have hm := Finset.mem_inter.mp hy
      exact Finset.mem_filter.mpr ⟨hm.2, hMxp_sub_Mu hm.1⟩
    have hMx_sdiff_eq : M_x_miss.card + (M_xp ∩ G.neighborFinset x).card = 2 * (s x + 1) := by
      rw [← hMxp_card]
      exact Finset.card_sdiff_add_card_inter M_xp (G.neighborFinset x)
    have hMx_plus_k : 2 * (s x + 1) + ex x ≤ M_x_miss.card + k x := by
      dsimp only [ex]
      omega
    have hSx_card : S_x.card = ∑ y ∈ M_u.filter (G.Adj x), (C_of y).card := by
      refine Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne => ?_
      exact hCy_disj y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hne
    have hk_eq : (M_u.filter (G.Adj x)).card = k x := by
      dsimp only [k]
      congr 1
      ext y
      simp only [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨hm, hxy⟩ => ⟨hxy, hm⟩, fun ⟨hxy, hm⟩ => ⟨hm, hxy⟩⟩
    have hSx_split_int : (k x : ℤ) +
        ∑ y ∈ M_u.filter (G.Adj x), (((C_of y).card : ℤ) - 1) = (S_x.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hk_eq,
        ← Nat.cast_sum, ← hSx_card]
      omega
    have hAR_z : (I_u.card : ℤ) ≤ (A_rem.card : ℤ) + 1 + (s x : ℤ) := by exact_mod_cast hAR_card
    have hMx_z : 2 * ((s x : ℤ) + 1) + (ex x : ℤ) ≤ (M_x_miss.card : ℤ) + (k x : ℤ) := by
      exact_mod_cast hMx_plus_k
    have hN2_z : (A_rem.card : ℤ) + (M_x_miss.card : ℤ) + (S_x.card : ℤ) + ((E x).card : ℤ) +
        (if G.Adj x z₀ then (C₀.card : ℤ) else 0) ≤ (σ : ℤ) := by
      exact_mod_cast hN2_card_le
    omega
  -- Sum hx_bound over x ∈ A_u in ℤ
  have hSum_x := Finset.sum_le_sum hx_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hSum_x
  have hswap : (∑ x ∈ A_u, ∑ y ∈ M_u.filter (G.Adj x), (((C_of y).card : ℤ) - 1)) =
      ∑ y ∈ M_u, ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) := by
    have h1 : ∀ x ∈ A_u, (∑ y ∈ M_u.filter (G.Adj x), (((C_of y).card : ℤ) - 1)) =
        ∑ y ∈ M_u, (if G.Adj x y then (((C_of y).card : ℤ) - 1) else 0) := fun x _ => by
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdeg_pos : ∀ y ∈ M_u, 1 ≤ (A_u.filter fun x => G.Adj x y).card := fun y hy => by
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
      have hbi := hI_bounds i hi
      have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hadj
      exact Finset.card_pos.mpr ⟨p.getVert i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hadj.symm⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
      have hbi := hI_bounds i hi
      exact Finset.card_pos.mpr ⟨p.getVert i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, p.adj_getVert_succ (by omega)⟩⟩
  have hSum_Cy_sub_int : ((S \ C₀).card : ℤ) - (M_u.card : ℤ) =
      ∑ y ∈ M_u, (((C_of y).card : ℤ) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, hSum_Cy]
  have hC0_le_S : C₀.card ≤ S.card :=
    Finset.card_le_card fun z hz => (Finset.mem_sdiff.mp (hC₀_sub hz)).1
  have hS_sdiff_card : (S \ C₀).card + C₀.card = S.card := by
    refine Finset.card_sdiff_add_card_eq_card fun z hz => (Finset.mem_sdiff.mp (hC₀_sub hz)).1
  have hSum_C0_int : (∑ x ∈ A_u, (if G.Adj x z₀ then (C₀.card : ℤ) else 0)) =
      (c : ℤ) * (C₀.card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hSum_const_int : (∑ x ∈ A_u, ((I_u.card + 1 + s x + ex x + (E x).card : ℕ) : ℤ)) =
      ((I_u.card * (I_u.card + 1) : ℕ) : ℤ) + (∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ)) +
        (∑ x ∈ A_u, ((E x).card : ℤ)) := by
    have h1 : ∀ x ∈ A_u, ((I_u.card + 1 + s x + ex x + (E x).card : ℕ) : ℤ) =
        (((I_u.card + 1 : ℕ) : ℤ) + ((s x + ex x : ℕ) : ℤ)) + ((E x).card : ℤ) :=
      fun _ _ => by push_cast; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, hAu_card I_u (Finset.Subset.refl _), nsmul_eq_mul]
    push_cast; ring
  have hRHS_card_int : (∑ _x ∈ A_u, (σ : ℤ)) = ((I_u.card : ℤ)) * (σ : ℤ) := by
    rw [Finset.sum_const, hAu_card I_u (Finset.Subset.refl _), nsmul_eq_mul]
  rw [hSum_C0_int, hSum_const_int, hRHS_card_int, hswap] at hSum_x
  have h_main_int : (S.card : ℤ) + ((c : ℤ) - 1) * (C₀.card : ℤ) +
      ((I_u.card * I_u.card : ℕ) : ℤ) +
      (if S_seeds ⊆ S then ∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ) else 0) +
      ∑ x ∈ A_u, ((E x).card : ℤ) ≤ ((I_u.card * (σ + 1) : ℕ) : ℤ) := by
    have hmul_rhs : ((I_u.card * (σ + 1) : ℕ) : ℤ) = (I_u.card : ℤ) * (σ : ℤ) + (I_u.card : ℤ) := by
      push_cast; ring
    have hmul_lhs : ((I_u.card * (I_u.card + 1) : ℕ) : ℤ) =
        ((I_u.card * I_u.card : ℕ) : ℤ) + (I_u.card : ℤ) := by
      push_cast; ring
    have h_diff_c :
        ((S \ C₀).card : ℤ) - (M_u.card : ℤ) +
          (if S_seeds ⊆ S then (∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ)) else 0) ≤
          (∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ)) +
            ∑ y ∈ M_u, ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) →
        (S.card : ℤ) + ((c : ℤ) - 1) * (C₀.card : ℤ) +
          ((I_u.card * I_u.card : ℕ) : ℤ) +
          (if S_seeds ⊆ S then ∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ) else 0) +
          ∑ x ∈ A_u, ((E x).card : ℤ) ≤ ((I_u.card * (σ + 1) : ℕ) : ℤ) := by
      intro h_bound
      rcases hc_or_empty with hC0_empty | hc1
      · rw [hC0_empty] at hSum_x hS_sdiff_card h_bound ⊢
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, Finset.sdiff_empty] at *
        omega
      · have hc_pos_int : (1 : ℤ) ≤ (c : ℤ) := by
          have hc1' : 1 ≤ c := hc1
          omega
        have hc_split : (C₀.card : ℤ) + ((c : ℤ) - 1) * (C₀.card : ℤ) = (c : ℤ) * (C₀.card : ℤ) := by
          ring
        omega
    apply h_diff_c
    by_cases hS_all : S_seeds ⊆ S
    · simp only [hS_all, ↓reduceIte]
      rw [hSum_Cy_sub_int]
      have hle : ∑ y ∈ M_u, (((C_of y).card : ℤ) - 1) ≤
          ∑ y ∈ M_u, ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hpos1 := hCy_pos_of y hy (hS_all (hseed_prop y hy).1)
        have hdeg1 := hdeg_pos y hy
        have hd_int : (1 : ℤ) ≤ ((A_u.filter fun x => G.Adj x y).card : ℤ) := by omega
        have hc_nn : (0 : ℤ) ≤ (((C_of y).card : ℤ) - 1) := by omega
        calc (((C_of y).card : ℤ) - 1)
            = 1 * (((C_of y).card : ℤ) - 1) := (one_mul _).symm
          _ ≤ ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) :=
              mul_le_mul_of_nonneg_right hd_int hc_nn
      linarith
    · simp only [hS_all, ↓reduceIte, add_zero]
      have hz0_seed : z₀ ∈ S_seeds := by
        by_contra hnz
        exact hS_all fun z hz => hS_seeds_sub z hz fun heq => hnz (heq ▸ hz)
      obtain ⟨y₀, ⟨hy₀, hy₀_seed⟩, _⟩ := hseed_bij z₀ hz0_seed
      rw [hSum_Cy_sub_int, ← Finset.add_sum_erase M_u (fun y => (((C_of y).card : ℤ) - 1)) hy₀]
      have hRHS_split :
          (∑ y ∈ M_u, ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1)) =
            ((A_u.filter fun x => G.Adj x y₀).card : ℤ) * (((C_of y₀).card : ℤ) - 1) +
            ∑ y ∈ M_u.erase y₀,
              ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) := by
        rw [← Finset.add_sum_erase M_u
          (fun y => ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1)) hy₀]
      rw [hRHS_split]
      have h_rest : ∑ y ∈ M_u.erase y₀, (((C_of y).card : ℤ) - 1) ≤
          ∑ y ∈ M_u.erase y₀,
            ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyM := Finset.mem_of_mem_erase hy
        have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
        have hseed_ne : seed y ≠ z₀ := fun heq =>
          hne (hseed_inj hyM hy₀ (heq.trans hy₀_seed.symm))
        have hpos1 := hCy_pos_of y hyM (hS_seeds_sub (seed y) (hseed_prop y hyM).1 hseed_ne)
        have hdeg1 := hdeg_pos y hyM
        have hd_int : (1 : ℤ) ≤ ((A_u.filter fun x => G.Adj x y).card : ℤ) := by omega
        have hc_nn : (0 : ℤ) ≤ (((C_of y).card : ℤ) - 1) := by omega
        calc (((C_of y).card : ℤ) - 1)
            = 1 * (((C_of y).card : ℤ) - 1) := (one_mul _).symm
          _ ≤ ((A_u.filter fun x => G.Adj x y).card : ℤ) * (((C_of y).card : ℤ) - 1) :=
              mul_le_mul_of_nonneg_right hd_int hc_nn
      have h_y0 : (((C_of y₀).card : ℤ) - 1) ≤
          (∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ)) +
            ((A_u.filter fun x => G.Adj x y₀).card : ℤ) * (((C_of y₀).card : ℤ) - 1) := by
        by_cases hc_y0 : 1 ≤ (C_of y₀).card
        · have hdeg1 := hdeg_pos y₀ hy₀
          have hd_int : (1 : ℤ) ≤ ((A_u.filter fun x => G.Adj x y₀).card : ℤ) := by omega
          have hc_nn : (0 : ℤ) ≤ (((C_of y₀).card : ℤ) - 1) := by omega
          have hsum_nn : (0 : ℤ) ≤ ∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ) :=
            Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
          calc (((C_of y₀).card : ℤ) - 1)
              = 1 * (((C_of y₀).card : ℤ) - 1) := (one_mul _).symm
            _ ≤ ((A_u.filter fun x => G.Adj x y₀).card : ℤ) * (((C_of y₀).card : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right hd_int hc_nn
            _ ≤ (∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ)) +
                  ((A_u.filter fun x => G.Adj x y₀).card : ℤ) * (((C_of y₀).card : ℤ) - 1) := by
                linarith
        · have hC0_y0 : (C_of y₀).card = 0 := by omega
          rw [hC0_y0]
          obtain ⟨i₀, hi₀, hy₀_idx, hx₀_adj⟩ :
              ∃ i₀ ∈ I_u, (y₀ = p.getVert (i₀ - 1) ∨ y₀ = p.getVert (i₀ + 1)) ∧
                G.Adj (p.getVert i₀) y₀ := by
            rcases Finset.mem_union.mp hy₀ with hyL | hyR
            · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hyL
              have hbi := hI_bounds i₀ hi₀
              have hadj := p.adj_getVert_succ (i := i₀ - 1) (by omega)
              rw [show i₀ - 1 + 1 = i₀ by omega] at hadj
              exact ⟨i₀, hi₀, Or.inl rfl, hadj.symm⟩
            · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hyR
              have hbi := hI_bounds i₀ hi₀
              exact ⟨i₀, hi₀, Or.inr rfl, p.adj_getVert_succ (by omega)⟩
          let x₀ := p.getVert i₀
          have hx₀_filt : x₀ ∈ A_u.filter fun x => G.Adj x y₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩, hx₀_adj⟩
          have h_each : ∀ x ∈ (A_u.filter fun x => G.Adj x y₀).erase x₀,
              (1 : ℤ) ≤ ((s x + ex x : ℕ) : ℤ) := fun x hx => by
            have hne_x0 : x ≠ x₀ := (Finset.mem_erase.mp hx).1
            have hx_f := Finset.mem_filter.mp (Finset.mem_erase.mp hx).2
            obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hx_f.1
            have hbj := hI_bounds j hj
            have hbi₀ := hI_bounds i₀ hi₀
            have hj_ne : j ≠ i₀ := fun heq => hne_x0 (hj_eq.symm.trans (heq ▸ rfl))
            have hsep_j : j + 5 ≤ i₀ ∨ i₀ + 5 ≤ j := hsep_abs j hj i₀ hi₀ hj_ne
            have hy₀_ne_L : p.getVert (j - 1) ≠ y₀ := fun heq => by
              rcases hy₀_idx with hy0_L | hy0_R
              · have hinj := hget_inj (by omega) (by omega) (heq.trans hy0_L)
                omega
              · have hinj := hget_inj (by omega) (by omega) (heq.trans hy0_R)
                omega
            have hy₀_ne_R : p.getVert (j + 1) ≠ y₀ := fun heq => by
              rcases hy₀_idx with hy0_L | hy0_R
              · have hinj := hget_inj (by omega) (by omega) (heq.trans hy0_L)
                omega
              · have hinj := hget_inj (by omega) (by omega) (heq.trans hy0_R)
                omega
            have hLR_ne : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun heq => by
              have hinj := hget_inj (by omega) (by omega) heq
              omega
            have hL_adj : G.Adj x (p.getVert (j - 1)) := by
              have hadj := p.adj_getVert_succ (i := j - 1) (by omega)
              rw [show j - 1 + 1 = j by omega] at hadj
              exact hj_eq ▸ hadj.symm
            have hR_adj : G.Adj x (p.getVert (j + 1)) :=
              hj_eq ▸ p.adj_getVert_succ (by omega)
            have hsub3 : ({p.getVert (j - 1), p.getVert (j + 1), y₀} : Finset α) ⊆
                (G.neighborFinset x).filter (· ∈ M_u) := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr
                  ⟨(G.mem_neighborFinset x _).mpr hL_adj,
                    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
              · exact Finset.mem_filter.mpr
                  ⟨(G.mem_neighborFinset x _).mpr hR_adj,
                    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
              · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x _).mpr hx_f.2, hy₀⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hLR_ne, hy₀_ne_L]),
              Finset.card_pair hy₀_ne_R] at hc3
            have hk3 : 3 ≤ k x := hc3
            have hs_ex : 1 ≤ s x + ex x := by dsimp only [ex]; omega
            exact_mod_cast hs_ex
          have hsum_erase : (((A_u.filter fun x => G.Adj x y₀).erase x₀).card : ℤ) ≤
              ∑ x ∈ A_u, ((s x + ex x : ℕ) : ℤ) := by
            have h1 : (((A_u.filter fun x => G.Adj x y₀).erase x₀).card : ℤ) =
                ∑ _x ∈ (A_u.filter fun x => G.Adj x y₀).erase x₀, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [h1]
            exact (Finset.sum_le_sum h_each).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
                fun _ _ _ => Int.natCast_nonneg _)
          have herase_card : ((A_u.filter fun x => G.Adj x y₀).erase x₀).card + 1 =
              (A_u.filter fun x => G.Adj x y₀).card :=
            Finset.card_erase_add_one hx₀_filt
          omega
      linarith
  have h_sum_goal_eq : (∑ x ∈ A_u, (s x + ex x)) =
      ∑ x ∈ I_u.image fun i => p.getVert i,
        (((G.neighborFinset x).filter (· ∈ I_u.image fun i => p.getVert i)).card +
          (((G.neighborFinset x).filter (· ∈ (I_u.image fun i => p.getVert (i - 1)) ∪
              (I_u.image fun i => p.getVert (i + 1)))).card -
            2 * (((G.neighborFinset x).filter (· ∈ I_u.image fun i => p.getVert i)).card + 1))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [s, k, ex, A_u, M_u, M_left, M_right]
  have h_c_goal_eq : c =
      ((I_u.image fun i => p.getVert i).filter fun x => G.Adj x z₀).card := by
    dsimp only [c, A_u]
  have h_main_nat : S.card + (c - 1) * C₀.card + I_u.card * I_u.card +
      (if S_seeds ⊆ S then ∑ x ∈ A_u, (s x + ex x) else 0) + ∑ x ∈ A_u, (E x).card ≤
      I_u.card * (secondSmallestDegree G + 1) := by
    zify
    by_cases hc0 : c = 0
    · rcases hc_or_empty with hC0_empty | hc1
      · subst hC0_empty
        simp only [Finset.card_empty, mul_zero, add_zero, Nat.cast_zero] at h_main_int ⊢
        by_cases hS_all : S_seeds ⊆ S <;> simp only [hS_all, ↓reduceIte] at h_main_int ⊢ <;>
          dsimp only [σ] at h_main_int <;> exact_mod_cast h_main_int
      · exfalso; omega
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
      rw [Nat.cast_sub hc1, Nat.cast_one]
      by_cases hS_all : S_seeds ⊆ S <;> simp only [hS_all, ↓reduceIte] at h_main_int ⊢ <;>
        dsimp only [σ] at h_main_int <;> exact_mod_cast h_main_int
  dsimp only [S_seeds, A_u, S_left, S_right] at h_main_nat
  dsimp only
  exact h_main_nat

/-- Unified quadratic upper bound on a subset `S` (typically `distLayer G u 3` or its
`M_u`-covered part) around an attachment neighborhood `A_u = p.getVert '' I_u` of `u`:
when `S` contains `S_seeds = p_{i±2}` and is covered by `M_u = p_{i±1}` together with an
extra hub `z₀` (whose private coverage in `S \ S_seeds` is `C₀`), we have
`S.card + (c - 1) * C₀.card + m² + ∑ x ∈ A_u, (s x + ex x) ≤ m * (σ + 1)`. -/
theorem card_L3_upper_of_attach_cover [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {I_u : Finset ℕ} (hI_sub : I_u ⊆ Finset.range (L + 1))
    (hI_bounds : ∀ i ∈ I_u, 2 ≤ i ∧ i + 2 ≤ L)
    (hI_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j)
    (hu_adj : ∀ i ∈ I_u, G.Adj u (p.getVert i))
    {S C₀ : Finset α} {z₀ : α}
    (hS_seeds_sub : (I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2)) ⊆ S)
    (hS_disj_A : Disjoint S (I_u.image fun i => p.getVert i))
    (hS_disj_M : Disjoint S ((I_u.image fun i => p.getVert (i - 1)) ∪
        (I_u.image fun i => p.getVert (i + 1))))
    (hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ S, ¬ G.Adj (p.getVert i) z)
    (hC₀_sub : C₀ ⊆ S \ ((I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2))))
    (hC₀_adj : ∀ z ∈ C₀, G.Adj z₀ z)
    (hcov : ∀ z ∈ S \ (((I_u.image fun i => p.getVert (i - 2)) ∪
        (I_u.image fun i => p.getVert (i + 2))) ∪ C₀),
        ∃ y ∈ (I_u.image fun i => p.getVert (i - 1)) ∪
          (I_u.image fun i => p.getVert (i + 1)), G.Adj y z)
    (hc_or_empty : C₀ = ∅ ∨
        1 ≤ ((I_u.image fun i => p.getVert i).filter fun x => G.Adj x z₀).card) :
    let A_u := I_u.image fun i => p.getVert i
    let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪
        (I_u.image fun i => p.getVert (i + 1))
    let c := (A_u.filter fun x => G.Adj x z₀).card
    let s : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ A_u)).card
    let k : α → ℕ := fun x => ((G.neighborFinset x).filter (· ∈ M_u)).card
    let ex : α → ℕ := fun x => k x - 2 * (s x + 1)
    S.card + (c - 1) * C₀.card + I_u.card * I_u.card + ∑ x ∈ A_u, (s x + ex x) ≤
      I_u.card * (secondSmallestDegree G + 1) := by
  have h := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hI_sub hI_bounds hI_sep hu_adj
    (fun z hz _ => hS_seeds_sub hz) hS_disj_A hS_disj_M hS_nadj_A hC₀_sub hC₀_adj hcov hc_or_empty
    (E := fun _ => ∅) (fun _ _ => Finset.empty_subset _)
    (fun _ _ => Finset.disjoint_empty_left _) (fun _ _ => Finset.disjoint_empty_left _)
    (fun _ _ => Finset.disjoint_empty_left _)
  dsimp only at h
  simp only [hS_seeds_sub, ↓reduceIte] at h
  simpa using h

/-! ## Section 2: Elimination of Tight Branch 1 (`2 * |H| = σ(G) + 2`) -/

omit [DecidableEq α] in
private lemma complComp_reverse_eq (G : SimpleGraph α) {a b : α} (p : G.Walk a b) (w₀ : α) :
    complComp G p.reverse w₀ = complComp G p w₀ := by
  classical
  ext w
  simp only [complComp, Finset.mem_filter, Finset.mem_univ, true_and, Walk.support_reverse,
    List.mem_reverse]

private lemma mem_secondNeighbors_of_dist_eq_two' (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {u z : α} (hd2 : G.dist u z = 2) : z ∈ secondNeighbors G u := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
  have hlen2 : q.length = 2 := hq.trans hd2
  rcases q with _ | ⟨hux, q₁⟩
  · simp at hlen2
  rcases q₁ with _ | ⟨hxz, q₂⟩
  · simp at hlen2
  have hq₂ : q₂.length = 0 := by simpa using hlen2
  rcases q₂ with _ | _
  · have hne : z ≠ u := fun heq => by rw [heq, SimpleGraph.dist_self] at hd2; omega
    have hnadj : ¬ G.Adj u z := fun hadj => by
      have h1 : G.dist u z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hadj .nil)
      omega
    exact mem_secondNeighbors.mpr ⟨hne, hnadj, _, hux, hxz⟩
  · simp at hq₂

private lemma attachSet_reverse_eq (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w₀ : α) :
    attachSet G p.reverse (complComp G p.reverse w₀) = attachSet G p (complComp G p w₀) := by
  classical
  ext x
  simp only [mem_attachSet, Walk.support_reverse, List.mem_reverse, complComp_reverse_eq]

private lemma univ_eq_ball3_union_distLayer3 [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {u : α} (hecc : ∀ z : α, G.dist u z ≤ 3) :
    Fintype.card α =
      1 + G.degree u + (secondNeighbors G u).card + (distLayer G u 3).card := by
  classical
  let L0 : Finset α := {u}
  let L1 : Finset α := G.neighborFinset u
  let L2 : Finset α := secondNeighbors G u
  let L3 : Finset α := distLayer G u 3
  have h_univ : L0 ∪ (L1 ∪ (L2 ∪ L3)) = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hdz := hecc z
    rcases Nat.lt_or_eq_of_le hdz with hlt | heq3
    · rcases Nat.lt_or_eq_of_le (by omega : G.dist u z ≤ 2) with hlt2 | heq2
      · rcases Nat.lt_or_eq_of_le (by omega : G.dist u z ≤ 1) with hlt1 | heq1
        · left
          have hd0 : G.dist u z = 0 := by omega
          exact Finset.mem_singleton.mpr ((hG.dist_eq_zero_iff.mp hd0).symm)
        · right; left
          obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
          have hq1 : q.length = 1 := hq.trans heq1
          rcases q with _ | ⟨huz, q'⟩
          · simp at hq1
          · have hq'0 : q'.length = 0 := by simpa using hq1
            rcases q' with _ | _
            · exact (G.mem_neighborFinset u z).mpr huz
            · simp at hq'0
      · right; right; left
        exact mem_secondNeighbors_of_dist_eq_two' G hG heq2
    · right; right; right
      exact mem_distLayer.mpr heq3
  have hd01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    rw [Finset.mem_singleton.mp hz0] at hz1
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hz1)
  have hd02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    rw [Finset.mem_singleton.mp hz0] at hz2
    exact (mem_secondNeighbors.mp hz2).1 rfl
  have hd03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_left]; intro z hz0 hz3
    rw [Finset.mem_singleton.mp hz0] at hz3
    have := mem_distLayer.mp hz3
    simp at this
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (mem_secondNeighbors.mp hz2).2.1 ((G.mem_neighborFinset u z).mp hz1)
  have hd13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    have h1 : G.dist u z ≤ 1 := by
      simpa using SimpleGraph.dist_le (Walk.cons ((G.mem_neighborFinset u z).mp hz1) .nil)
    have h3 := mem_distLayer.mp hz3
    omega
  have hd23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    have h2 : G.dist u z = 2 := dist_eq_two_of_mem_secondNeighbors hG hz2
    have h3 := mem_distLayer.mp hz3
    omega
  have hc := congrArg Finset.card h_univ
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hd01, Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23, Finset.card_univ] at hc
  dsimp only [L0, L1, L2, L3] at hc
  rw [Finset.card_singleton, G.card_neighborFinset_eq_degree] at hc
  omega

private lemma dist_three_pred_in_secondNeighbors (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {u z : α} (hz : G.dist u z = 3) :
    ∃ y ∈ secondNeighbors G u, G.Adj y z := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
  have hlen3 : q.length = 3 := hq.trans hz
  rcases q with _ | ⟨hux, q₁⟩
  · simp at hlen3
  rcases q₁ with _ | ⟨hxy, q₂⟩
  · simp at hlen3
  rcases q₂ with _ | ⟨hyz, q₃⟩
  · simp at hlen3
  have hq₃ : q₃.length = 0 := by simpa using hlen3
  rcases q₃ with _ | _
  · rename_i x y
    have hy_ne : y ≠ u := fun heq => by
      have h1 : G.dist u y ≤ 1 := by
        have := heq ▸ (by simpa using SimpleGraph.dist_le (Walk.cons hyz .nil) : G.dist y z ≤ 1)
        omega
      have htri : G.dist u z ≤ G.dist u y + G.dist y z := hG.dist_triangle
      have h2 : G.dist y z ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hyz .nil)
      rw [heq] at h2; omega
    have hnuy : ¬ G.Adj u y := fun hadj => by
      have h2 : G.dist u z ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyz .nil))
      omega
    exact ⟨y, mem_secondNeighbors.mpr ⟨hy_ne, hnuy, x, hux, hxy⟩, hyz⟩
  · simp at hq₃

private lemma not_complComp_two_mul_card_eq_sigma_add_two_of_deg_a [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ6 : 6 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 2) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let d := σ / 2
  have hd3 : 3 ≤ d := by dsimp only [d, σ] at *; omega
  have hσ_eq : σ = 2 * d := by dsimp only [d, σ] at *; omega
  let H := complComp G p w₀
  have hH_card : H.card = d + 1 := by dsimp only [H, d, σ] at *; omega
  have hH2 : 2 ≤ H.card := by omega
  have hNH_le : ∀ w ∈ H, ((G.neighborFinset w).filter (· ∈ H)).card ≤ d := fun w hw => by
    have hsub : (G.neighborFinset w).filter (· ∈ H) ⊆ H.erase w := fun z hz => by
      have hm := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp hm.1).ne.symm, hm.2⟩
    have hc := Finset.card_le_card hsub
    have he := Finset.card_erase_add_one hw
    omega
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_sub : H_high ⊆ H := Finset.filter_subset _ _
  have hHh_split : (H \ H_high).card + H_high.card = H.card := Finset.card_sdiff_add_card_eq_card hHh_sub
  have hHh_ge3 : 3 ≤ H_high.card := by omega
  -- Every vertex in H_high has |N_P(w)| = d, deg_H(w) = d, deg(w) = σ, and is adjacent to all of H \ {w}
  have hHh_prop : ∀ w ∈ H_high, (pathNbrs G p w).card = d ∧
      ((G.neighborFinset w).filter (· ∈ H)).card = d ∧
      G.degree w = σ ∧
      ∀ z ∈ H, z ≠ w → G.Adj w z := by
    intro w hw
    have hwH : w ∈ H := hHh_sub hw
    have hw_deg : σ ≤ G.degree w := (Finset.mem_filter.mp hw).2
    have hw_split := complComp_deg_eq_add_pathNbrs hwH
    have hw_NH := hNH_le w hwH
    have hw_P_ge : d ≤ (pathNbrs G p w).card := by dsimp only [H] at *; omega
    have hw_P_ub := degP_le_sigma_sub_two_of_complComp G hG hσ (by omega) h2c hmax hp hlen hw₀ hH2 hwH
    have hw_NH_ge2 : 2 ≤ ((G.neighborFinset w).filter (· ∈ H)).card := by
      dsimp only [H, σ] at *; omega
    have hex_v : ∃ v ∈ H_high, G.Adj w v := by
      have hsub_ex : ((G.neighborFinset w).filter (· ∈ H)) \ (H \ H_high) ⊆
          H_high.filter (G.Adj w) := fun z hz => by
        have hm := Finset.mem_sdiff.mp hz
        have hzf := Finset.mem_filter.mp hm.1
        refine Finset.mem_filter.mpr ⟨?_, (G.mem_neighborFinset w z).mp hzf.1⟩
        by_contra hnh
        exact hm.2 (Finset.mem_sdiff.mpr ⟨hzf.2, hnh⟩)
      have hc_diff : ((G.neighborFinset w).filter (· ∈ H)).card ≤
          (((G.neighborFinset w).filter (· ∈ H)) \ (H \ H_high)).card + (H \ H_high).card :=
        Finset.card_le_card_sdiff_add_card
      have hpos : 0 < (H_high.filter (G.Adj w)).card :=
        lt_of_lt_of_le (by omega) (Finset.card_le_card hsub_ex)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
    obtain ⟨v, hv_Hh, hwv⟩ := hex_v
    have hvH := hHh_sub hv_Hh
    have hv_deg : σ ≤ G.degree v := (Finset.mem_filter.mp hv_Hh).2
    have hv_split := complComp_deg_eq_add_pathNbrs hvH
    have hv_NH := hNH_le v hvH
    have hv_P_ge : d ≤ (pathNbrs G p v).card := by dsimp only [H] at *; omega
    have hsum := degP_add_degP_le_sigma_of_adj_in_complComp G hG hσ hmax hp hlen hwH hvH hwv
    have hwP_eq : (pathNbrs G p w).card = d := by dsimp only [σ] at *; omega
    have hwNH_eq : ((G.neighborFinset w).filter (· ∈ H)).card = d := by dsimp only [H, σ] at *; omega
    have hwdeg_eq : G.degree w = σ := by dsimp only [H] at *; omega
    have hNH_sub : (G.neighborFinset w).filter (· ∈ H) ⊆ H.erase w := fun z hz => by
      have hm := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp hm.1).ne.symm, hm.2⟩
    have hNH_eq_er : (G.neighborFinset w).filter (· ∈ H) = H.erase w :=
      Finset.eq_of_subset_of_card_le hNH_sub (by
        have := Finset.card_erase_add_one hwH
        omega)
    have huniv : ∀ z ∈ H, z ≠ w → G.Adj w z := fun z hz hzw => by
      have hm : z ∈ (G.neighborFinset w).filter (· ∈ H) := by
        rw [hNH_eq_er]; exact Finset.mem_erase.mpr ⟨hzw, hz⟩
      exact (G.mem_neighborFinset w z).mp (Finset.mem_filter.mp hm).1
    exact ⟨hwP_eq, hwNH_eq, hwdeg_eq, huniv⟩
  have hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    by_cases hx_h : x ∈ H_high
    · exact (hHh_prop x hx_h).2.2.2 y hy hxy.symm
    · have hy_h : y ∈ H_high := by
        by_contra hy_nh
        have hsub : ({x, y} : Finset α) ⊆ H \ H_high := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_sdiff.mpr ⟨hx, hx_h⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_sdiff.mpr ⟨hy, hy_nh⟩
        have hc := (Finset.card_le_card hsub).trans hlow_le1
        rw [Finset.card_pair hxy] at hc; omega
      exact ((hHh_prop y hy_h).2.2.2 x hx hxy).symm
  -- Pick two adjacent high-degree vertices u, v ∈ H_high
  obtain ⟨u, hu_Hh⟩ := Finset.card_pos.mp (by omega : 0 < H_high.card)
  obtain ⟨v, hv_Hh⟩ := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hu_Hh; omega : 0 < (H_high.erase u).card)
  have huv_ne : v ≠ u := (Finset.mem_erase.mp hv_Hh).1
  have hv_Hh' : v ∈ H_high := Finset.mem_of_mem_erase hv_Hh
  have huH := hHh_sub hu_Hh
  have hvH := hHh_sub hv_Hh'
  have huv : G.Adj u v := (hHh_prop u hu_Hh).2.2.2 v hvH huv_ne
  obtain ⟨huP_eq, _, hudeg_eq, hu_univ⟩ := hHh_prop u hu_Hh
  obtain ⟨hvP_eq, _, _, _⟩ := hHh_prop v hv_Hh'
  have hcl_eq : closedNbhdAttach G p H u = attachSet G p H :=
    closedNbhdAttach_eq_attachSet_of_univ huH hu_univ
  have hsh_bound := card_closedNbhdAttach_add_allShared_add_compN2_add_private_le_sigma
    G hG hσ hmax hp hlen huH
  rw [hcl_eq] at hsh_bound
  have hunion_sub : pathNbrs G p u ∪ pathNbrs G p v ⊆ attachSet G p H := fun x hx => by
    rcases Finset.mem_union.mp hx with hxu | hxv
    · obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hxu
      exact mem_attachSet.mpr ⟨hx_supp, u, huH, hux⟩
    · obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp hxv
      exact mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩
  have hinter_sub : pathNbrs G p u ∩ pathNbrs G p v ⊆ allSharedAttach G p H u := fun x hx => by
    obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hxu, v, hvH, huv_ne, (mem_pathNbrs.mp hxv).1⟩
  have hcard_ui := Finset.card_union_add_card_inter (pathNbrs G p u) (pathNbrs G p v)
  have hc_un := Finset.card_le_card hunion_sub
  have hc_in := Finset.card_le_card hinter_sub
  have hpriv_empty : privateAttach G p H u = ∅ := by
    by_contra hne
    have hne' := Finset.nonempty_iff_ne_empty.mpr hne
    dsimp only [σ, H] at *
    simp only [hne', ↓reduceIte] at hsh_bound
    omega
  have hA_eq_Pu : attachSet G p H = pathNbrs G p u := by
    have hPu_sub_A : pathNbrs G p u ⊆ attachSet G p H :=
      Finset.subset_union_left.trans hunion_sub
    have hPu_eq_all : pathNbrs G p u = allSharedAttach G p H u := by
      ext x
      constructor
      · intro hx
        by_contra hnx
        have hx_priv : x ∈ privateAttach G p H u := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
        rw [hpriv_empty] at hx_priv
        exact Finset.notMem_empty _ hx_priv
      · intro hx
        exact (Finset.mem_filter.mp hx).1
    have hc_all : (allSharedAttach G p H u).card = d := by rw [← hPu_eq_all, huP_eq]
    have hA_card : (attachSet G p H).card = d := by
      dsimp only [σ, H] at *; omega
    exact (Finset.eq_of_subset_of_card_le hPu_sub_A (by omega)).symm
  have hPu_eq_Pv : pathNbrs G p u = pathNbrs G p v := by
    have hA_card : (attachSet G p H).card = d := by rw [hA_eq_Pu, huP_eq]
    dsimp only [σ, H] at *
    have h1 : (pathNbrs G p u ∩ pathNbrs G p v).card = d := by omega
    have h2 : pathNbrs G p u ∩ pathNbrs G p v = pathNbrs G p u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h3 : pathNbrs G p u ∩ pathNbrs G p v = pathNbrs G p v :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h2.symm.trans h3
  -- Build index set I_u for pathNbrs G p u
  let I_u := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p u
  have hIu_sub : I_u ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hIu_card : I_u.card = d := by
    rw [← huP_eq]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hIu_sub hi); omega
      have hj_le : j ≤ p.length := by have := Finset.mem_range.mp (hIu_sub hj); omega
      exact getVert_inj_of_isPath hp hi_le hj_le heq
    · intro x hx
      obtain ⟨_, hx_supp⟩ := mem_pathNbrs.mp hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
  have hIu_att : ∀ i ∈ I_u, p.getVert i ∈ attachSet G p H := fun i hi => by
    rw [hA_eq_Pu]; exact (Finset.mem_filter.mp hi).2
  have hIu_gap : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → H.card + 1 ≤ j - i := fun i hi j hj hij => by
    have hui : G.Adj u (p.getVert i) := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have hvj : G.Adj v (p.getVert j) := by
      have hmem := (Finset.mem_filter.mp hj).2
      rw [hPu_eq_Pv] at hmem
      exact (mem_pathNbrs.mp hmem).1
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl huH hvH huv_ne.symm
    have hj_le : j ≤ p.length := by have := Finset.mem_range.mp (hIu_sub hj); omega
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj hij hj_le hui hvj
    dsimp only [H] at *; omega
  have hIu_bounds : ∀ i ∈ I_u, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hIu_sub hi); omega
    have hui : G.Adj u (p.getVert i) := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    obtain ⟨v', _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hui
    dsimp only [H] at *; omega
  have hIu_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j := fun i hi j hj hij => by
    have := hIu_gap i hi j hj hij
    omega
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪ (I_u.image fun i => p.getVert (i + 1))
  have hMu_sub_N2 : M_u ⊆ secondNeighbors G u := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
      have hbi := hIu_bounds i hi
      have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      have hy_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
      have hy_ne : p.getVert (i - 1) ≠ u := fun heq => hu_nmem (heq ▸ hy_supp)
      have hnadj : ¬ G.Adj u (p.getVert (i - 1)) := fun hadj => by
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem
          (by omega : i - 1 < p.length) hadj
        rw [show i - 1 + 1 = i by omega] at hbad
        exact hbad hui
      have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        exact h1.symm
      exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hui, hedge⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
      have hbi := hIu_bounds i hi
      have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      have hy_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hy_ne : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ hy_supp)
      have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega : i < p.length) hui
      exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hui, p.adj_getVert_succ (by omega)⟩
  have hMu_card : M_u.card = 2 * d := by
    have hinjL : (I_u.image fun i => p.getVert (i - 1)).card = I_u.card := by
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hinjR : (I_u.image fun i => p.getVert (i + 1)).card = I_u.card := by
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hdisj : Disjoint (I_u.image fun i => p.getVert (i - 1))
        (I_u.image fun i => p.getVert (i + 1)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy2
      have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      by_cases hne : i = j
      · omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hIu_sep i hi j hj hlt; omega
        · have := hIu_sep j hj i hi hgt; omega
    rw [Finset.card_union_of_disjoint hdisj, hinjL, hinjR, hIu_card]
    omega
  have hN2_le := card_secondNeighbors_le_sigma G hG hσ u
  have hN2_eq : M_u = secondNeighbors G u :=
    Finset.eq_of_subset_of_card_le hMu_sub_N2 (by dsimp only [σ] at *; omega)
  have hN2_card : (secondNeighbors G u).card = σ := by
    rw [← hN2_eq, hMu_card, hσ_eq]
  have hecc_u : ∀ z : α, G.dist u z ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G hG hσ hN2_card
  -- Show c = 0: a is not adjacent to any vertex in I_u
  have ha_nadj_Iu : ∀ i ∈ I_u, ¬ G.Adj a (p.getVert i) := fun i hi hai => by
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have hau : a ≠ u := fun heq => hu_nmem (heq ▸ p.start_mem_support)
    have hnua : ¬ G.Adj u a := longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nmem
    have ha_N2 : a ∈ secondNeighbors G u :=
      mem_secondNeighbors.mpr ⟨hau, hnua, p.getVert i, hui, hai.symm⟩
    rw [← hN2_eq] at ha_N2
    rcases Finset.mem_union.mp ha_N2 with ha1 | ha2
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha1
      have hbj := hIu_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha2
      have hbj := hIu_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
      omega
  have hc_zero : (I_u.filter fun i => G.Adj a (p.getVert i)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ha_nadj_Iu
  -- Path-length lower bound via longestPath_length_ge_of_clique_attach
  have hL_ge := longestPath_length_ge_of_clique_attach hG hmax hp hlen hw₀ hcl hIu_sub
    (by omega) hIu_att hIu_gap ha_deg
  dsimp only at hL_ge
  rw [hc_zero, add_zero, hIu_card] at hL_ge
  have hdisj_Hp : Disjoint H p.support.toFinset := by
    rw [Finset.disjoint_left]; intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hcard_tot := Finset.card_le_univ (H ∪ p.support.toFinset)
  rw [Finset.card_union_of_disjoint hdisj_Hp, List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support, hlen] at hcard_tot
  have huniv_ball := univ_eq_ball3_union_distLayer3 G hG hecc_u
  have hL3_lb : d * d + d + 1 ≤ (distLayer G u 3).card := by
    have hσ_eq' : secondSmallestDegree G = 2 * d := hσ_eq
    have hudeg' : G.degree u = 2 * d := hudeg_eq.trans hσ_eq
    have hN2' : (secondNeighbors G u).card = 2 * d := hN2_card.trans hσ_eq
    dsimp only [H] at hL_ge hcard_tot
    rw [hH_card, hσ_eq'] at hL_ge
    rw [hH_card] at hcard_tot
    rw [hudeg', hN2'] at huniv_ball
    have h_dd1 : d * (d + 1) = d * d + d := by ring
    omega
  -- Upper bound on |distLayer G u 3| via card_L3_upper_of_attach_cover
  let S := distLayer G u 3
  let S_seeds := (I_u.image fun i => p.getVert (i - 2)) ∪ (I_u.image fun i => p.getVert (i + 2))
  have hS_seeds_sub : S_seeds ⊆ S := fun z hz => by
    have hdist_le3 : G.dist u z ≤ 3 := hecc_u z
    have hne_u : z ≠ u := by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
    have hnadj_u : ¬ G.Adj u z := fun huz => by
      have hz_supp : z ∈ p.support := by
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1; exact Walk.getVert_mem_support p _
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2; exact Walk.getVert_mem_support p _
      have hz_P : z ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨huz, hz_supp⟩
      obtain ⟨j, hj, hj_eq⟩ : ∃ j ∈ I_u, p.getVert j = z := by
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_eq ▸ hz_P⟩, hj_eq⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hIu_sep i hi j hj hlt; omega
          · have := hIu_sep j hj i hi hgt; omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hIu_sep i hi j hj hlt; omega
          · have := hIu_sep j hj i hi hgt; omega
    have hnot_N2 : z ∉ secondNeighbors G u := fun hzN2 => by
      rw [← hN2_eq] at hzN2
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIu_bounds i hi
        rcases Finset.mem_union.mp hzN2 with hm1 | hm2
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIu_bounds i hi
        rcases Finset.mem_union.mp hzN2 with hm1 | hm2
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
    have hnot_d2 : G.dist u z ≠ 2 := fun hd2 =>
      hnot_N2 (mem_secondNeighbors_of_dist_eq_two' G hG hd2)
    have hnot_d1 : G.dist u z ≠ 1 := fun hd1 => by
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
      have hq1 : q.length = 1 := hq.trans hd1
      rcases q with _ | ⟨huz, q'⟩
      · simp at hq1
      · have hq0 : q'.length = 0 := by simpa using hq1
        rcases q' with _ | _
        · exact hnadj_u huz
        · simp at hq0
    have hnot_d0 : G.dist u z ≠ 0 := fun hd0 => hne_u (hG.dist_eq_zero_iff.mp hd0).symm
    exact mem_distLayer.mpr (by omega)
  have hS_disj_A : Disjoint S (I_u.image fun i => p.getVert i) := by
    rw [Finset.disjoint_left]; intro z hzS hzA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h1 : G.dist u (p.getVert i) ≤ 1 := by
      simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_disj_M : Disjoint S M_u := by
    rw [Finset.disjoint_left]; intro z hzS hzM
    rw [hN2_eq] at hzM
    have h2 := dist_eq_two_of_mem_secondNeighbors hG hzM
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ S, ¬ G.Adj (p.getVert i) z := fun i hi z hzS hadj => by
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h2 : G.dist u z ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
    have h3 := mem_distLayer.mp hzS
    omega
  have hcov : ∀ z ∈ S \ (S_seeds ∪ ∅), ∃ y ∈ M_u, G.Adj y z := fun z hz => by
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    obtain ⟨y, hyN2, hyz⟩ := dist_three_pred_in_secondNeighbors G hG (mem_distLayer.mp hzS)
    exact ⟨y, hN2_eq ▸ hyN2, hyz⟩
  have hL3_ub := card_L3_upper_of_attach_cover hG hσ hp hlen hIu_sub
    (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
    (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
    (C₀ := ∅) (z₀ := u)
    hS_seeds_sub hS_disj_A hS_disj_M hS_nadj_A
    (Finset.empty_subset _) (fun z hz => False.elim (Finset.notMem_empty z hz)) hcov
    (Or.inl rfl)
  dsimp only [S] at hL3_ub
  simp only [Finset.card_empty, mul_zero, add_zero] at hL3_ub
  rw [hIu_card] at hL3_ub
  have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + d := by
    dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
  omega

omit [Fintype α] [DecidableEq α] in
private lemma exists_outside_adj_path_aux {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ {w y : α} (_q : G.Walk w y), w ∉ p.support → y ∈ p.support →
      ∃ v : α, v ∉ p.support ∧ ∃ x ∈ p.support, G.Adj v x
  | _, _, .nil, hw, hy => absurd hy hw
  | w, _, .cons (v := m) hwm q', hw, hy => by
      by_cases hm : m ∈ p.support
      · exact ⟨w, hw, m, hm, hwm⟩
      · exact exists_outside_adj_path_aux p q' hm hy

/-- No `2`-connected WOWII 189 graph with `σ(G) ≥ 6` admits a longest path `p` missing
a component `H` of size `2 * |H| = σ(G) + 2`. -/
theorem not_complComp_two_mul_card_eq_sigma_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ6 : 6 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support) :
    2 * (complComp G p w₀).card ≠ secondSmallestDegree G + 2 := by
  intro hH_eq
  by_cases ha_deg : secondSmallestDegree G ≤ G.degree a
  · exact not_complComp_two_mul_card_eq_sigma_add_two_of_deg_a G hG h2c hσ hσ6 hmax hp hlen hw₀
      ha_deg hH_eq
  · have hlt1 := card_degree_lt_sigma_le_one G
    have hab : a ≠ b := by
      intro heq; subst heq
      obtain ⟨q⟩ := hG.preconnected w₀ a
      obtain ⟨v, hv, x, hx_supp, hvx⟩ := exists_outside_adj_path_aux p q hw₀ p.start_mem_support
      have hp0 : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons _ q' =>
            exfalso
            have := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at this
            exact this.1 q'.end_mem_support
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hi0 : i = 0 := by omega
      subst hi0
      rw [Walk.getVert_zero] at hi_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv (hi_eq ▸ hvx)
    have hb_deg : secondSmallestDegree G ≤ G.degree b := by
      by_contra hnb
      have hsub : ({a, b} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hc := (Finset.card_le_card hsub).trans hlt1
      rw [Finset.card_pair hab] at hc
      omega
    have hw₀_rev : w₀ ∉ p.reverse.support := by simpa using hw₀
    have hH_rev : 2 * (complComp G p.reverse w₀).card = secondSmallestDegree G + 2 := by
      rw [complComp_reverse_eq]; exact hH_eq
    exact not_complComp_two_mul_card_eq_sigma_add_two_of_deg_a G hG h2c hσ hσ6 hmax hp.reverse
      (by simp [hlen]) hw₀_rev hb_deg hH_rev

/-! ## Section 3: Elimination of Near-Tight Branch 1 (`2 * |H| = σ(G) + 3`) -/

private lemma nearTight_highDeg_degP_eq_d [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3) :
    let σ := secondSmallestDegree G
    let d := (σ - 1) / 2
    let H := complComp G p w₀
    (∀ w ∈ H, σ ≤ G.degree w → (pathNbrs G p w).card = d ∧
        ((G.neighborFinset w).filter (· ∈ H)).card = d + 1 ∧
        G.degree w = σ ∧ ∀ z ∈ H, z ≠ w → G.Adj w z) ∧
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) := by
  classical
  let σ := secondSmallestDegree G
  let d := (σ - 1) / 2
  have hd2 : 2 ≤ d := by dsimp only [d, σ] at *; omega
  have hσ_eq : σ = 2 * d + 1 := by dsimp only [d, σ] at *; omega
  let H := complComp G p w₀
  have hH_card : H.card = d + 2 := by dsimp only [H, d, σ] at *; omega
  have hH2 : 2 ≤ H.card := by omega
  have hNH_le : ∀ w ∈ H, ((G.neighborFinset w).filter (· ∈ H)).card ≤ d + 1 := fun w hw => by
    have hsub : (G.neighborFinset w).filter (· ∈ H) ⊆ H.erase w := fun z hz => by
      have hm := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp hm.1).ne.symm, hm.2⟩
    have hc := Finset.card_le_card hsub
    have he := Finset.card_erase_add_one hw
    omega
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_sub : H_high ⊆ H := Finset.filter_subset _ _
  have hHh_split : (H \ H_high).card + H_high.card = H.card := Finset.card_sdiff_add_card_eq_card hHh_sub
  have hHh_ge3 : 3 ≤ H_high.card := by omega
  have hex_high_adj : ∀ w ∈ H_high, ∃ v ∈ H_high, G.Adj w v := fun w hw => by
    have hwH := hHh_sub hw
    have hw_deg : σ ≤ G.degree w := (Finset.mem_filter.mp hw).2
    have hw_split := complComp_deg_eq_add_pathNbrs hwH
    have hw_P_ub := degP_le_sigma_sub_two_of_complComp G hG hσ (by omega) h2c hmax hp hlen hw₀ hH2 hwH
    have hw_NH_ge2 : 2 ≤ ((G.neighborFinset w).filter (· ∈ H)).card := by
      dsimp only [H, σ] at *; omega
    have hsub_ex : ((G.neighborFinset w).filter (· ∈ H)) \ (H \ H_high) ⊆
        H_high.filter (G.Adj w) := fun z hz => by
      have hm := Finset.mem_sdiff.mp hz
      have hzf := Finset.mem_filter.mp hm.1
      refine Finset.mem_filter.mpr ⟨?_, (G.mem_neighborFinset w z).mp hzf.1⟩
      by_contra hnh
      exact hm.2 (Finset.mem_sdiff.mpr ⟨hzf.2, hnh⟩)
    have hc_diff : ((G.neighborFinset w).filter (· ∈ H)).card ≤
        (((G.neighborFinset w).filter (· ∈ H)) \ (H \ H_high)).card + (H \ H_high).card :=
      Finset.card_le_card_sdiff_add_card
    have hpos : 0 < (H_high.filter (G.Adj w)).card :=
      lt_of_lt_of_le (by omega) (Finset.card_le_card hsub_ex)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  -- Rule out any u ∈ H_high having |pathNbrs G p u| ≥ d + 1
  have hPu_eq_d : ∀ u ∈ H, σ ≤ G.degree u → (pathNbrs G p u).card = d := by
    intro u huH hu_deg
    have hu_Hh : u ∈ H_high := Finset.mem_filter.mpr ⟨huH, hu_deg⟩
    have hu_split := complComp_deg_eq_add_pathNbrs huH
    have hu_NH := hNH_le u huH
    have hu_P_ge : d ≤ (pathNbrs G p u).card := by dsimp only [H] at *; omega
    by_contra hne_d
    have hu_P_ge1 : d + 1 ≤ (pathNbrs G p u).card := by omega
    obtain ⟨v, hv_Hh, huv⟩ := hex_high_adj u hu_Hh
    have hvH := hHh_sub hv_Hh
    have hv_deg : σ ≤ G.degree v := (Finset.mem_filter.mp hv_Hh).2
    have hv_split := complComp_deg_eq_add_pathNbrs hvH
    have hv_NH := hNH_le v hvH
    have hv_P_ge : d ≤ (pathNbrs G p v).card := by dsimp only [H] at *; omega
    have hsum := degP_add_degP_le_sigma_of_adj_in_complComp G hG hσ hmax hp hlen huH hvH huv
    have huP_eq : (pathNbrs G p u).card = d + 1 := by dsimp only [σ] at *; omega
    have hvP_eq : (pathNbrs G p v).card = d := by dsimp only [σ] at *; omega
    -- Reconstruct secondNeighbors G u = B_left ∪ B_right ∪ A_only of size σ
    have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
    have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
    have huv_ne : u ≠ v := huv.ne
    let I := (Finset.range (L + 1)).filter fun i => G.Adj u (p.getVert i)
    let I_both := I.filter fun i => G.Adj v (p.getVert i)
    have hI_card : I.card = (pathNbrs G p u).card := by
      refine Finset.card_bij (fun i _ => p.getVert i)
        (fun _ hi => mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hi).2, Walk.getVert_mem_support p _⟩)
        (fun i hi j hj heq => getVert_inj_of_isPath hp
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) heq)
        (fun x hx => by
          obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hx
          obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hux⟩, hi_eq⟩)
    have hI_bounds : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L := fun i hi => by
      have hle : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have := longestPath_index_ge_two_of_adj_in_compl hmax hp hlen hu_nmem hv_nmem huv hle
        (Finset.mem_filter.mp hi).2
      omega
    have hIb_card : I_both.card = (pathNbrs G p u ∩ pathNbrs G p v).card := by
      refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
      · intro i hi
        have hm := Finset.mem_filter.mp hi
        have hi_supp : p.getVert i ∈ p.support := Walk.getVert_mem_support p _
        exact Finset.mem_inter.mpr
          ⟨mem_pathNbrs.mpr ⟨(Finset.mem_filter.mp hm.1).2, hi_supp⟩,
           mem_pathNbrs.mpr ⟨hm.2, hi_supp⟩⟩
      · intro i hi j hj heq
        have hi_le : i ≤ p.length := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; omega
        have hj_le : j ≤ p.length := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1; omega
        exact getVert_inj_of_isPath hp hi_le hj_le heq
      · intro x hx
        obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
        obtain ⟨hadju, hx_supp⟩ := mem_pathNbrs.mp hxu
        have hadjv := (mem_pathNbrs.mp hxv).1
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hadju⟩,
           hi_eq ▸ hadjv⟩, hi_eq⟩
    let B_left := I.image fun i => p.getVert (i - 1)
    let B_right := I_both.image fun i => p.getVert (i + 1)
    let A_only := pathNbrs G p v \ pathNbrs G p u
    have hB_left_card : B_left.card = I.card := by
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have := hI_bounds i hi; have := hI_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hB_right_card : B_right.card = I_both.card := by
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have := hI_bounds i (Finset.mem_filter.mp hi).1
      have := hI_bounds j (Finset.mem_filter.mp hj).1
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hB_left_sub : B_left ⊆
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hi_b := hI_bounds i hiI
      have hui := (Finset.mem_filter.mp hiI).2
      have hx_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
      have hxu : p.getVert (i - 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u (p.getVert (i - 1)) := fun hadj => by
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem
          (by omega : i - 1 < p.length) hadj
        rw [show i - 1 + 1 = i by omega] at hbad; exact hbad hui
      have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
      have hnatt : p.getVert (i - 1) ∉ attachSet G p H := fun hatt => by
        obtain ⟨_, w', hw'H, hw'_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hw'H
        have hbad := longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path.reverse
          (fun z hz => hq_disj z (by simpa using hz)) (by omega : i - 1 < p.length) hw'_adj
        rw [show i - 1 + 1 = i by omega] at hbad; exact hbad hui
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, hedge⟩, hx_supp, hnatt⟩
    have hB_right_sub : B_right ⊆
        (secondNeighbors G u).filter fun x => x ∈ p.support ∧ x ∉ attachSet G p H := by
      intro x hx
      obtain ⟨i, hiIb, rfl⟩ := Finset.mem_image.mp hx
      have hiI := (Finset.mem_filter.mp hiIb).1
      have hi_b := hI_bounds i hiI
      have hui := (Finset.mem_filter.mp hiI).2
      have hx_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hxu : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega) hui
      have hnatt : p.getVert (i + 1) ∉ attachSet G p H := fun hatt => by
        obtain ⟨_, w', hw'H, hw'_adj⟩ := mem_attachSet.mp hatt
        obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hw'H
        exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
          (by omega : i < p.length) hui hw'_adj
      exact Finset.mem_filter.mpr
        ⟨mem_secondNeighbors.mpr ⟨hxu, hnadj, p.getVert i, hui, p.adj_getVert_succ (by omega)⟩,
         hx_supp, hnatt⟩
    have hBLR_disj : Disjoint B_left B_right := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hxL
      obtain ⟨i, hiIb, hi_eq⟩ := Finset.mem_image.mp hxR
      have hiI := (Finset.mem_filter.mp hiIb).1
      have hj_b := hI_bounds j hjI; have hi_b := hI_bounds i hiI
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (hj_eq.trans hi_eq.symm)
      have hj_eq_i2 : j = i + 2 := by omega
      have hvi := (Finset.mem_filter.mp hiIb).2
      have huj := (Finset.mem_filter.mp hjI).2
      exact longestPath_not_adj_stride_two_of_adj_in_compl hmax hp hlen hv_nmem hu_nmem huv.symm
        (by omega) hvi (hj_eq_i2 ▸ huj)
    have hA_sub : A_only ⊆ secondNeighbors G u := fun x hx => by
      obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hx).1
      have hnxu := (Finset.mem_sdiff.mp hx).2
      have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
      have hnadj : ¬ G.Adj u x := fun hadj => hnxu (mem_pathNbrs.mpr ⟨hadj, hx_supp⟩)
      exact mem_secondNeighbors.mpr ⟨hxu, hnadj, v, huv, hvx⟩
    have hBLA_disj : Disjoint B_left A_only := by
      rw [Finset.disjoint_left]; intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_left_sub hxB)).2.2
      obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
      exact hnatt (mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩)
    have hBRA_disj : Disjoint B_right A_only := by
      rw [Finset.disjoint_left]; intro x hxB hxA
      have hnatt := (Finset.mem_filter.mp (hB_right_sub hxB)).2.2
      obtain ⟨hvx, hx_supp⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
      exact hnatt (mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩)
    let S := B_left ∪ (B_right ∪ A_only)
    have hS_sub : S ⊆ secondNeighbors G u :=
      Finset.union_subset (hB_left_sub.trans (Finset.filter_subset _ _))
        (Finset.union_subset (hB_right_sub.trans (Finset.filter_subset _ _)) hA_sub)
    have hS_card : S.card = σ := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hBLR_disj, hBLA_disj⟩),
        Finset.card_union_of_disjoint hBRA_disj, hB_left_card, hB_right_card, hI_card, hIb_card]
      have hsplit : A_only.card + (pathNbrs G p u ∩ pathNbrs G p v).card = (pathNbrs G p v).card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter (pathNbrs G p v) (pathNbrs G p u)
      dsimp only [σ] at hσ_eq ⊢; omega
    have hN2_le := card_secondNeighbors_le_sigma G hG hσ u
    have hS_eq : S = secondNeighbors G u :=
      Finset.eq_of_subset_of_card_le hS_sub (by dsimp only [σ] at *; omega)
    let I_rem := I \ I_both
    have hIb_le : I_both.card ≤ (pathNbrs G p v).card := by
      rw [hIb_card]; exact Finset.card_le_card Finset.inter_subset_right
    have hIrem_ne : I_rem.Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsp := Finset.card_sdiff_add_card_inter I I_both
      have hinter : I ∩ I_both = I_both := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hinter] at hsp
      dsimp only [I_rem]; omega
    let i_m := I_rem.max' hIrem_ne
    have him_mem : i_m ∈ I_rem := Finset.max'_mem I_rem hIrem_ne
    have him_I : i_m ∈ I := (Finset.mem_sdiff.mp him_mem).1
    have him_nIb : i_m ∉ I_both := (Finset.mem_sdiff.mp him_mem).2
    have him_b := hI_bounds i_m him_I
    have him_adj := (Finset.mem_filter.mp him_I).2
    let x := p.getVert (i_m + 1)
    have hx_supp : x ∈ p.support := Walk.getVert_mem_support p _
    have hxu : x ≠ u := fun heq => hu_nmem (heq ▸ hx_supp)
    have hnux : ¬ G.Adj u x :=
      longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega : i_m < p.length) him_adj
    have hx_N2 : x ∈ secondNeighbors G u :=
      mem_secondNeighbors.mpr ⟨hxu, hnux, p.getVert i_m, him_adj, p.adj_getVert_succ (by omega)⟩
    rw [← hS_eq] at hx_N2
    have hxn_att : x ∉ attachSet G p H := fun hatt => by
      obtain ⟨_, w', hw'H, hw'_adj⟩ := mem_attachSet.mp hatt
      obtain ⟨q, hq_path, hq_disj⟩ := exists_disjoint_path_of_mem_complComp huH hw'H
      exact longestPath_not_adj_consec_of_disjoint_path hmax hp hlen hq_path hq_disj
        (by omega : i_m < p.length) him_adj hw'_adj
    have hxn_A : x ∉ A_only := fun hxA => by
      obtain ⟨hvx, _⟩ := mem_pathNbrs.mp (Finset.mem_sdiff.mp hxA).1
      exact hxn_att (mem_attachSet.mpr ⟨hx_supp, v, hvH, hvx⟩)
    have hxn_R : x ∉ B_right := fun hxR => by
      obtain ⟨j, hjIb, hj_eq⟩ := Finset.mem_image.mp hxR
      have hjI := (Finset.mem_filter.mp hjIb).1
      have hj_b := hI_bounds j hjI
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
      have hjeq : j = i_m := by omega
      exact him_nIb (hjeq ▸ hjIb)
    have hx_L : x ∈ B_left := by
      rcases Finset.mem_union.mp hx_N2 with hxL | hxRA
      · exact hxL
      · rcases Finset.mem_union.mp hxRA with hxR | hxA
        · exact absurd hxR hxn_R
        · exact absurd hxA hxn_A
    obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_image.mp hx_L
    have hj_b := hI_bounds j hjI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
    have hjeq : j = i_m + 2 := by omega
    have hj_nIb : j ∉ I_both := fun hjIb => by
      have hvj : G.Adj v (p.getVert (i_m + 2)) := hjeq ▸ (Finset.mem_filter.mp hjIb).2
      exact (not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen huH hvH huv_ne
        (by omega : i_m ≤ p.length) him_adj).2.1 (by omega : i_m + 2 ≤ p.length) hvj
    have hj_rem : j ∈ I_rem := Finset.mem_sdiff.mpr ⟨hjI, hj_nIb⟩
    have hle := Finset.le_max' I_rem j hj_rem
    omega
  have hmain_Hh : ∀ w ∈ H, σ ≤ G.degree w → (pathNbrs G p w).card = d ∧
      ((G.neighborFinset w).filter (· ∈ H)).card = d + 1 ∧
      G.degree w = σ ∧ ∀ z ∈ H, z ≠ w → G.Adj w z := fun w hwH hw_deg => by
    have hwP := hPu_eq_d w hwH hw_deg
    have hw_split := complComp_deg_eq_add_pathNbrs hwH
    have hw_NH := hNH_le w hwH
    have hwNH_eq : ((G.neighborFinset w).filter (· ∈ H)).card = d + 1 := by
      dsimp only [H, σ] at *; omega
    have hwdeg_eq : G.degree w = σ := by dsimp only [H] at *; omega
    have hNH_sub : (G.neighborFinset w).filter (· ∈ H) ⊆ H.erase w := fun z hz => by
      have hm := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w z).mp hm.1).ne.symm, hm.2⟩
    have hNH_eq_er : (G.neighborFinset w).filter (· ∈ H) = H.erase w :=
      Finset.eq_of_subset_of_card_le hNH_sub (by
        have := Finset.card_erase_add_one hwH; omega)
    have huniv : ∀ z ∈ H, z ≠ w → G.Adj w z := fun z hz hzw => by
      have hm : z ∈ (G.neighborFinset w).filter (· ∈ H) := by
        rw [hNH_eq_er]; exact Finset.mem_erase.mpr ⟨hzw, hz⟩
      exact (G.mem_neighborFinset w z).mp (Finset.mem_filter.mp hm).1
    exact ⟨hwP, hwNH_eq, hwdeg_eq, huniv⟩
  have hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    by_cases hx_h : σ ≤ G.degree x
    · exact (hmain_Hh x hx hx_h).2.2.2 y hy hxy.symm
    · have hy_h : σ ≤ G.degree y := by
        by_contra hy_nh
        have hsub : ({x, y} : Finset α) ⊆ H \ H_high := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_sdiff.mpr ⟨hx, fun hm => hx_h (Finset.mem_filter.mp hm).2⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_sdiff.mpr ⟨hy, fun hm => hy_nh (Finset.mem_filter.mp hm).2⟩
        have hc := (Finset.card_le_card hsub).trans hlow_le1
        rw [Finset.card_pair hxy] at hc; omega
      exact ((hmain_Hh y hy hy_h).2.2.2 x hx hxy).symm
  exact ⟨hmain_Hh, hcl⟩

private lemma nearTight_attach_and_priv_bounds [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3) :
    let σ := secondSmallestDegree G
    let d := (σ - 1) / 2
    let H := complComp G p w₀
    (attachSet G p H).card ≤ d + 1 ∧
      ∀ u ∈ H, σ ≤ G.degree u →
        (privateAttach G p H u).card ≤ 1 ∧
        let I_u := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p u
        (∀ i ∈ I_u, ∀ j ∈ I_u, i < j → H.card + 1 ≤ j - i) := by
  classical
  let σ := secondSmallestDegree G
  let d := (σ - 1) / 2
  have hd2 : 2 ≤ d := by dsimp only [d, σ] at *; omega
  have hσ_eq : σ = 2 * d + 1 := by dsimp only [d, σ] at *; omega
  let H := complComp G p w₀
  have hH_card : H.card = d + 2 := by dsimp only [H, d, σ] at *; omega
  obtain ⟨hHh_prop, hcl⟩ := nearTight_highDeg_degP_eq_d G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_sub : H_high ⊆ H := Finset.filter_subset _ _
  have hHh_split : (H \ H_high).card + H_high.card = H.card := Finset.card_sdiff_add_card_eq_card hHh_sub
  have hHh_ge3 : 3 ≤ H_high.card := by omega
  -- Helper: for any w ∈ H_high, prove the two conditional properties cleanly:
  -- (a) if 2 ≤ |privateAttach w| then |attachSet \ privateAttach w| ≤ d;
  -- (b) if |privateAttach w| ≤ 1 then |attachSet| ≤ d + 1 and I_w has (H.card + 1)-separation.
  have h_w_cond : ∀ w ∈ H, σ ≤ G.degree w →
      (2 ≤ (privateAttach G p H w).card → (attachSet G p H \ privateAttach G p H w).card ≤ d) ∧
      ((privateAttach G p H w).card ≤ 1 →
        (attachSet G p H).card ≤ d + 1 ∧
        let I_w := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p w
        ∀ i ∈ I_w, ∀ j ∈ I_w, i < j → H.card + 1 ≤ j - i) := fun w hwH hw_deg => by
    have hw_nmem : w ∉ p.support := complComp_disjoint_support hwH
    obtain ⟨hwP, _, _, hw_univ⟩ := hHh_prop w hwH hw_deg
    let I_w := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p w
    have hIw_sub : I_w ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
    have hIw_card : I_w.card = d := by
      dsimp only [d, σ]; rw [← hwP]
      refine Finset.card_bij (fun i _ => p.getVert i) (fun _ hi => (Finset.mem_filter.mp hi).2)
        (fun i hi j hj heq => getVert_inj_of_isPath hp
          (by have := Finset.mem_range.mp (hIw_sub hi); omega)
          (by have := Finset.mem_range.mp (hIw_sub hj); omega) heq)
        (fun x hx => by
          obtain ⟨_, hx_supp⟩ := mem_pathNbrs.mp hx
          obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩)
    have hIw_bounds : ∀ i ∈ I_w, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
      have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hIw_sub hi); omega
      have hwi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      obtain ⟨v', _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl hwH
      have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
        complComp_disjoint_support (hq_supp z hz)
      have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hwi
      dsimp only [H] at *; omega
    let M_L := I_w.image fun i => p.getVert (i - 1)
    let M_R := I_w.image fun i => p.getVert (i + 1)
    let M_w := M_L ∪ M_R
    have hML_card : M_L.card = d := by
      rw [← hIw_card]
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have := hIw_bounds i hi; have := hIw_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hMR_card : M_R.card = d := by
      rw [← hIw_card]
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have := hIw_bounds i hi; have := hIw_bounds j hj
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
    have hMw_sub_N2 : M_w ⊆ secondNeighbors G w := fun y hy => by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
        have hbi := hIw_bounds i hi
        have hwi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hy_supp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
        have hy_ne : p.getVert (i - 1) ≠ w := fun heq => hw_nmem (heq ▸ hy_supp)
        have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := fun hadj => by
          have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem
            (by omega : i - 1 < p.length) hadj
          rw [show i - 1 + 1 = i by omega] at hbad; exact hbad hwi
        have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
        exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hwi, hedge⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
        have hbi := hIw_bounds i hi
        have hwi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hy_supp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
        have hy_ne : p.getVert (i + 1) ≠ w := fun heq => hw_nmem (heq ▸ hy_supp)
        have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
          longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem (by omega) hwi
        exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hwi, p.adj_getVert_succ (by omega)⟩
    let A_other := attachSet G p H \ pathNbrs G p w
    have hAo_sub_N2 : A_other ⊆ secondNeighbors G w := fun x hx => by
      have hxA := (Finset.mem_sdiff.mp hx).1
      have hx_nP := (Finset.mem_sdiff.mp hx).2
      obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hxA
      have hxw : x ≠ w := fun heq => hw_nmem (heq ▸ hx_supp)
      have hnwx : ¬ G.Adj w x := fun hwx => hx_nP (mem_pathNbrs.mpr ⟨hwx, hx_supp⟩)
      have hvw : v ≠ w := fun heq => hnwx (heq ▸ hvx)
      exact mem_secondNeighbors.mpr ⟨hxw, hnwx, v, hw_univ v hvH hvw, hvx⟩
    have hMw_disj_Ao : Disjoint M_w A_other := by
      rw [Finset.disjoint_left]; intro y hyM hyA
      have hy_att := (Finset.mem_sdiff.mp hyA).1
      obtain ⟨_, v, hvH, hvy⟩ := mem_attachSet.mp hy_att
      rcases Finset.mem_union.mp hyM with hy1 | hy2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
        have hbi := hIw_bounds i hi
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w, hwH,
            (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega) hiA).2
          (by omega) v hvH hvy
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
        have hbi := hIw_bounds i hi
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w, hwH,
            (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega) hiA).1
          (by omega) v hvH hvy
    have hN2_le := card_secondNeighbors_le_sigma G hG hσ w
    have hMw_Ao_le : M_w.card + A_other.card ≤ σ := by
      have hc := (Finset.card_le_card (Finset.union_subset hMw_sub_N2 hAo_sub_N2)).trans hN2_le
      rw [Finset.card_union_of_disjoint hMw_disj_Ao] at hc
      exact hc
    have hPw_sub_A : pathNbrs G p w ⊆ attachSet G p H := fun x hx =>
      mem_attachSet.mpr ⟨(mem_pathNbrs.mp hx).2, w, hwH, (mem_pathNbrs.mp hx).1⟩
    have hpriv_sub_Pw : privateAttach G p H w ⊆ pathNbrs G p w := Finset.sdiff_subset
    have hA_split : A_other.card + (pathNbrs G p w).card = (attachSet G p H).card :=
      Finset.card_sdiff_add_card_eq_card hPw_sub_A
    have hpriv_sub_A : privateAttach G p H w ⊆ attachSet G p H := hpriv_sub_Pw.trans hPw_sub_A
    have hApriv_split : (attachSet G p H \ privateAttach G p H w).card +
        (privateAttach G p H w).card = (attachSet G p H).card :=
      Finset.card_sdiff_add_card_eq_card hpriv_sub_A
    let priv := privateAttach G p H w
    let I_str := I_w.filter fun i => i + 2 ∈ I_w
    have hMLR_sub_str : M_L ∩ M_R ⊆ I_str.image fun i => p.getVert (i + 1) := by
      intro y hy
      obtain ⟨hyL, hyR⟩ := Finset.mem_inter.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyL
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hyR
      have hbj := hIw_bounds j hj; have hbi := hIw_bounds i hi
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
      have hj_eq : j = i + 2 := by omega
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hj_eq ▸ hj⟩, heq⟩
    have hstr_priv : ∀ i ∈ I_str, p.getVert i ∈ priv ∧ p.getVert (i + 2) ∈ priv := fun i hi => by
      have hiI := (Finset.mem_filter.mp hi).1
      have hi2I := (Finset.mem_filter.mp hi).2
      have hbi := hIw_bounds i hiI; have hbi2 := hIw_bounds (i + 2) hi2I
      have hwi := (mem_pathNbrs.mp (Finset.mem_filter.mp hiI).2).1
      have hwi2 := (mem_pathNbrs.mp (Finset.mem_filter.mp hi2I).2).1
      have huniq := attach_stride_two_unique_neighbor hmax hp hlen (by omega)
        (mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w, hwH, hwi⟩)
        (mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w, hwH, hwi2⟩)
      obtain ⟨u₀, hu₀H, hu₀_i, hu₀_i2, hu₀_uniq⟩ := huniq
      have h_u0_eq_w : w = u₀ := hu₀_uniq w hwH (Or.inl hwi)
      subst h_u0_eq_w
      refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hiI).2, ?_⟩,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi2I).2, ?_⟩⟩
      · intro hall
        obtain ⟨_, v', hv'H, hv'w, hv'i⟩ := Finset.mem_filter.mp hall
        exact hv'w (hu₀_uniq v' hv'H (Or.inl hv'i))
      · intro hall
        obtain ⟨_, v', hv'H, hv'w, hv'i2⟩ := Finset.mem_filter.mp hall
        exact not_adj_stride_one_or_two_of_ne_in_complComp hmax hp hlen hwH hv'H hv'w.symm
          (by omega) hwi |>.2.1 (by omega) hv'i2
    have hMLR_priv_bound : (M_L ∩ M_R).Nonempty →
        (M_L ∩ M_R).card + 1 ≤ priv.card := fun hne => by
      obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨i₀, hi₀_str, _⟩ := Finset.mem_image.mp (hMLR_sub_str hy₀)
      let i_min := I_str.min' ⟨i₀, hi₀_str⟩
      have him_str : i_min ∈ I_str := Finset.min'_mem I_str ⟨i₀, hi₀_str⟩
      let x_min := p.getVert i_min
      have hxmin_priv : x_min ∈ priv := (hstr_priv i_min him_str).1
      have hstr_img_sub : (I_str.image fun i => p.getVert (i + 2)) ⊆ priv.erase x_min := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        have hbi := hIw_bounds i (Finset.mem_filter.mp hi).1
        have hbm := hIw_bounds i_min (Finset.mem_filter.mp him_str).1
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, (hstr_priv i hi).2⟩
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
        have hle := Finset.min'_le I_str i hi
        omega
      have hstr_img_card : (I_str.image fun i => p.getVert (i + 2)).card = I_str.card := by
        refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
        have := hIw_bounds i (Finset.mem_filter.mp hi).1
        have := hIw_bounds j (Finset.mem_filter.mp hj).1
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hMLR_le_str : (M_L ∩ M_R).card ≤ I_str.card :=
        (Finset.card_le_card hMLR_sub_str).trans Finset.card_image_le
      have hpriv_er := Finset.card_erase_add_one hxmin_priv
      have hc_er := Finset.card_le_card hstr_img_sub
      omega
    have hMw_split := Finset.card_union_add_card_inter M_L M_R
    refine ⟨?_, ?_⟩
    · intro hpriv2
      by_cases hMLR : (M_L ∩ M_R).Nonempty
      · have h1 := hMLR_priv_bound hMLR
        dsimp only [M_w, priv, σ] at *; omega
      · have hMLR_empty : M_L ∩ M_R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMLR
        rw [hMLR_empty, Finset.card_empty, add_zero, hML_card, hMR_card] at hMw_split
        dsimp only [M_w, priv, σ] at *; omega
    · intro hpriv1
      have hMLR_empty : M_L ∩ M_R = ∅ := by
        by_contra hne
        have hne' := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨y₀, hy₀⟩ := hne'
        obtain ⟨i₀, hi₀_str, _⟩ := Finset.mem_image.mp (hMLR_sub_str hy₀)
        have hbi₀ := hIw_bounds i₀ (Finset.mem_filter.mp hi₀_str).1
        have hbi₀2 := hIw_bounds (i₀ + 2) (Finset.mem_filter.mp hi₀_str).2
        have hne_pair : p.getVert i₀ ≠ p.getVert (i₀ + 2) := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
        have hsub_pair : ({p.getVert i₀, p.getVert (i₀ + 2)} : Finset α) ⊆ priv := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (hstr_priv i₀ hi₀_str).1
          · rw [Finset.mem_singleton.mp hz']; exact (hstr_priv i₀ hi₀_str).2
        have hc := Finset.card_le_card hsub_pair
        rw [Finset.card_pair hne_pair] at hc
        dsimp only [priv] at hc; omega
      rw [hMLR_empty, Finset.card_empty, add_zero, hML_card, hMR_card] at hMw_split
      have hA_le : (attachSet G p H).card ≤ d + 1 := by
        dsimp only [M_w, σ] at *; omega
      refine ⟨hA_le, fun i hi j hj hij => ?_⟩
      have hbi := hIw_bounds i hi; have hbj := hIw_bounds j hj
      have hwi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      have hwj := (mem_pathNbrs.mp (Finset.mem_filter.mp hj).2).1
      have hne_ij : p.getVert i ≠ p.getVert j := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hex_shared : (p.getVert i ∈ allSharedAttach G p H w) ∨
          (p.getVert j ∈ allSharedAttach G p H w) := by
        by_contra hboth
        push Not at hboth
        have hsub : ({p.getVert i, p.getVert j} : Finset α) ⊆ priv := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).2, hboth.1⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, hboth.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne_ij] at hc; dsimp only [priv] at hc; omega
      rcases hex_shared with hi_sh | hj_sh
      · obtain ⟨_, v, hvH, hvw, hvi⟩ := Finset.mem_filter.mp hi_sh
        obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl hvH hwH hvw
        have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
          complComp_disjoint_support (hq_supp z hz)
        have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj hij
          (by omega) hvi hwj
        dsimp only [H] at *; omega
      · obtain ⟨_, v, hvH, hvw, hvj⟩ := Finset.mem_filter.mp hj_sh
        obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl hwH hvH hvw.symm
        have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
          complComp_disjoint_support (hq_supp z hz)
        have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj hij
          (by omega) hwi hvj
        dsimp only [H] at *; omega
  -- Now prove privateAttach ≤ 1 for ALL high-deg u ∈ H
  have hpriv_le_one : ∀ u ∈ H, σ ≤ G.degree u → (privateAttach G p H u).card ≤ 1 := by
    intro u huH hu_deg
    by_contra hlt2
    have hpriv2 : 2 ≤ (privateAttach G p H u).card := by omega
    have hdiff_le := (h_w_cond u huH hu_deg).1 hpriv2
    have hu_Hh : u ∈ H_high := Finset.mem_filter.mpr ⟨huH, hu_deg⟩
    have her_ge2 : 2 ≤ (H_high.erase u).card := by
      have := Finset.card_erase_add_one hu_Hh; omega
    obtain ⟨v₁, hv₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (H_high.erase u).card)
    obtain ⟨v₂, hv₂_er⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one hv₁_er; omega : 0 < ((H_high.erase u).erase v₁).card)
    have hv₁_ne : v₁ ≠ u := (Finset.mem_erase.mp hv₁_er).1
    have hv₁_Hh : v₁ ∈ H_high := Finset.mem_of_mem_erase hv₁_er
    have hv₂_ne1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂_er).1
    have hv₂_er1 : v₂ ∈ H_high.erase u := Finset.mem_of_mem_erase hv₂_er
    have hv₂_ne : v₂ ≠ u := (Finset.mem_erase.mp hv₂_er1).1
    have hv₂_Hh : v₂ ∈ H_high := Finset.mem_of_mem_erase hv₂_er1
    have hv₁H := hHh_sub hv₁_Hh
    have hv₂H := hHh_sub hv₂_Hh
    have hv₁_deg : σ ≤ G.degree v₁ := (Finset.mem_filter.mp hv₁_Hh).2
    have hv₂_deg : σ ≤ G.degree v₂ := (Finset.mem_filter.mp hv₂_Hh).2
    obtain ⟨hv₁P, _, _, _⟩ := hHh_prop v₁ hv₁H hv₁_deg
    obtain ⟨hv₂P, _, _, _⟩ := hHh_prop v₂ hv₂H hv₂_deg
    have hPv₁_sub : pathNbrs G p v₁ ⊆ attachSet G p H \ privateAttach G p H u := fun x hx => by
      obtain ⟨hv₁x, hx_supp⟩ := mem_pathNbrs.mp hx
      refine Finset.mem_sdiff.mpr ⟨mem_attachSet.mpr ⟨hx_supp, v₁, hv₁H, hv₁x⟩, fun hpriv => ?_⟩
      have hxPu := (Finset.mem_sdiff.mp hpriv).1
      have hxn_sh := (Finset.mem_sdiff.mp hpriv).2
      exact hxn_sh (Finset.mem_filter.mpr ⟨hxPu, v₁, hv₁H, hv₁_ne, hv₁x⟩)
    have hPv₂_sub : pathNbrs G p v₂ ⊆ attachSet G p H \ privateAttach G p H u := fun x hx => by
      obtain ⟨hv₂x, hx_supp⟩ := mem_pathNbrs.mp hx
      refine Finset.mem_sdiff.mpr ⟨mem_attachSet.mpr ⟨hx_supp, v₂, hv₂H, hv₂x⟩, fun hpriv => ?_⟩
      have hxPu := (Finset.mem_sdiff.mp hpriv).1
      have hxn_sh := (Finset.mem_sdiff.mp hpriv).2
      exact hxn_sh (Finset.mem_filter.mpr ⟨hxPu, v₂, hv₂H, hv₂_ne, hv₂x⟩)
    have hPv₁_eq : pathNbrs G p v₁ = attachSet G p H \ privateAttach G p H u :=
      Finset.eq_of_subset_of_card_le hPv₁_sub (by omega)
    have hPv₂_eq : pathNbrs G p v₂ = attachSet G p H \ privateAttach G p H u :=
      Finset.eq_of_subset_of_card_le hPv₂_sub (by omega)
    have hPv₁₂_eq : pathNbrs G p v₁ = pathNbrs G p v₂ := hPv₁_eq.trans hPv₂_eq.symm
    have hpriv_v1_empty : privateAttach G p H v₁ = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false, privateAttach, Finset.mem_sdiff, not_and]
      intro hx
      have hx2 : x ∈ pathNbrs G p v₂ := hPv₁₂_eq ▸ hx
      exact fun hnot => hnot (Finset.mem_filter.mpr ⟨hx, v₂, hv₂H, hv₂_ne1, (mem_pathNbrs.mp hx2).1⟩)
    have hv₁_nmem : v₁ ∉ p.support := complComp_disjoint_support hv₁H
    let I₁ := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p v₁
    have hI₁_sub : I₁ ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
    have hI₁_card : I₁.card = d := by
      dsimp only [d, σ]; rw [← hv₁P]
      refine Finset.card_bij (fun i _ => p.getVert i) (fun _ hi => (Finset.mem_filter.mp hi).2)
        (fun i hi j hj heq => getVert_inj_of_isPath hp
          (by have := Finset.mem_range.mp (hI₁_sub hi); omega)
          (by have := Finset.mem_range.mp (hI₁_sub hj); omega) heq)
        (fun x hx => by
          obtain ⟨_, hx_supp⟩ := mem_pathNbrs.mp hx
          obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩)
    have hI₁_bounds : ∀ i ∈ I₁, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
      have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI₁_sub hi); omega
      have hvi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      obtain ⟨_, _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl hv₁H
      have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
        complComp_disjoint_support (hq_supp z hz)
      have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hvi
      dsimp only [H] at *; omega
    have hI₁_sep : ∀ i ∈ I₁, ∀ j ∈ I₁, i < j → i + 5 ≤ j := fun i hi j hj hij => by
      have hsep := ((h_w_cond v₁ hv₁H hv₁_deg).2 (by rw [hpriv_v1_empty]; simp)).2 i hi j hj hij
      omega
    let M₁ := (I₁.image fun i => p.getVert (i - 1)) ∪ (I₁.image fun i => p.getVert (i + 1))
    have hM₁_card : M₁.card = 2 * d := by
      have h1 : (I₁.image fun i => p.getVert (i - 1)).card = I₁.card := by
        refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
        have := hI₁_bounds i hi; have := hI₁_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have h2 : (I₁.image fun i => p.getVert (i + 1)).card = I₁.card := by
        refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
        have := hI₁_bounds i hi; have := hI₁_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hdisj : Disjoint (I₁.image fun i => p.getVert (i - 1))
          (I₁.image fun i => p.getVert (i + 1)) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy2
        have := hI₁_bounds i hi; have := hI₁_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hI₁_sep i hi j hj hlt; have := hI₁_sep j hj i hi hgt] <;> omega
      rw [Finset.card_union_of_disjoint hdisj, h1, h2, hI₁_card]; omega
    have hM₁_sub_N2 : M₁ ⊆ secondNeighbors G v₁ := fun y hy => by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
        have hbi := hI₁_bounds i hi
        have hvi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hy_ne : p.getVert (i - 1) ≠ v₁ := fun heq => hv₁_nmem (heq ▸ Walk.getVert_mem_support p _)
        have hnadj : ¬ G.Adj v₁ (p.getVert (i - 1)) := fun hadj => by
          have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hv₁_nmem
            (by omega : i - 1 < p.length) hadj
          rw [show i - 1 + 1 = i by omega] at hbad; exact hbad hvi
        have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
        exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hvi, hedge⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
        have hbi := hI₁_bounds i hi
        have hvi := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hy_ne : p.getVert (i + 1) ≠ v₁ := fun heq => hv₁_nmem (heq ▸ Walk.getVert_mem_support p _)
        have hnadj : ¬ G.Adj v₁ (p.getVert (i + 1)) :=
          longestPath_not_adj_consec_of_not_mem hmax hp hlen hv₁_nmem (by omega) hvi
        exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hvi, p.adj_getVert_succ (by omega)⟩
    have hpriv_u_sub_N2 : privateAttach G p H u ⊆ secondNeighbors G v₁ := fun x hx => by
      have hxPu := (Finset.mem_sdiff.mp hx).1
      have hxn_sh := (Finset.mem_sdiff.mp hx).2
      obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hxPu
      have hxv₁ : x ≠ v₁ := fun heq => hv₁_nmem (heq ▸ hx_supp)
      have hnv₁x : ¬ G.Adj v₁ x := fun hv₁x =>
        hxn_sh (Finset.mem_filter.mpr ⟨hxPu, v₁, hv₁H, hv₁_ne, hv₁x⟩)
      exact mem_secondNeighbors.mpr ⟨hxv₁, hnv₁x, u, hcl v₁ hv₁H u huH hv₁_ne, hux⟩
    have hM₁_disj_priv : Disjoint M₁ (privateAttach G p H u) := by
      rw [Finset.disjoint_left]; intro y hyM hxpriv
      have hxPu := (Finset.mem_sdiff.mp hxpriv).1
      obtain ⟨hux, _⟩ := mem_pathNbrs.mp hxPu
      rcases Finset.mem_union.mp hyM with hy1 | hy2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
        have hbi := hI₁_bounds i hi
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v₁, hv₁H,
            (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega) hiA).2
          (by omega) u huH hux
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
        have hbi := hI₁_bounds i hi
        have hiA : p.getVert i ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v₁, hv₁H,
            (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega) hiA).1
          (by omega) u huH hux
    have hN2_v1 := card_secondNeighbors_le_sigma G hG hσ v₁
    have hc := (Finset.card_le_card (Finset.union_subset hM₁_sub_N2 hpriv_u_sub_N2)).trans hN2_v1
    rw [Finset.card_union_of_disjoint hM₁_disj_priv, hM₁_card] at hc
    dsimp only [σ] at *; omega
  obtain ⟨u₀, hu₀_Hh⟩ := Finset.card_pos.mp (by omega : 0 < H_high.card)
  have hu₀H := hHh_sub hu₀_Hh
  have hu₀_deg : σ ≤ G.degree u₀ := (Finset.mem_filter.mp hu₀_Hh).2
  have hA_le : (attachSet G p H).card ≤ d + 1 :=
    ((h_w_cond u₀ hu₀H hu₀_deg).2 (hpriv_le_one u₀ hu₀H hu₀_deg)).1
  exact ⟨hA_le, fun u huH hu_deg =>
    ⟨hpriv_le_one u huH hu_deg, ((h_w_cond u huH hu_deg).2 (hpriv_le_one u huH hu_deg)).2⟩⟩

private lemma branch1_predSucc_sub_N2_and_card {G : SimpleGraph α}
    [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu_nmem : u ∉ p.support)
    {I_u : Finset ℕ}
    (hIu_bounds : ∀ i ∈ I_u, 2 ≤ i ∧ i + 2 ≤ L)
    (hIu_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j)
    (hIu_adj : ∀ i ∈ I_u, G.Adj u (p.getVert i)) :
    let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪ (I_u.image fun i => p.getVert (i + 1))
    M_u ⊆ secondNeighbors G u ∧ M_u.card = 2 * I_u.card := by
  classical
  let M_L := I_u.image fun i => p.getVert (i - 1)
  let M_R := I_u.image fun i => p.getVert (i + 1)
  have hML : M_L.card = I_u.card := by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have := hIu_bounds i hi; have := hIu_bounds j hj
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
  have hMR : M_R.card = I_u.card := by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have := hIu_bounds i hi; have := hIu_bounds j hj
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
  have hdisj : Disjoint M_L M_R := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy2
    have := hIu_bounds i hi; have := hIu_bounds j hj
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq
    by_cases hne : i = j
    · omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
  have hsub : M_L ∪ M_R ⊆ secondNeighbors G u := fun y hy => by
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1
      have hbi := hIu_bounds i hi
      have hui := hIu_adj i hi
      have hy_ne : p.getVert (i - 1) ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      have hnadj : ¬ G.Adj u (p.getVert (i - 1)) := fun hadj => by
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem
          (by omega : i - 1 < p.length) hadj
        rw [show i - 1 + 1 = i by omega] at hbad; exact hbad hui
      have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
      exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hui, hedge⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy2
      have hbi := hIu_bounds i hi
      have hui := hIu_adj i hi
      have hy_ne : p.getVert (i + 1) ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      have hnadj : ¬ G.Adj u (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hu_nmem (by omega) hui
      exact mem_secondNeighbors.mpr ⟨hy_ne, hnadj, p.getVert i, hui, p.adj_getVert_succ (by omega)⟩
  refine ⟨hsub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hML, hMR]; omega

private lemma univ_eq_ball4_union_distLayer3 [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {u : α} (hecc : ∀ z : α, G.dist u z ≤ 4) :
    Fintype.card α =
      1 + G.degree u + (secondNeighbors G u).card + (distLayer G u 3).card +
        (distLayer G u 4).card := by
  classical
  let L0 : Finset α := {u}
  let L1 : Finset α := G.neighborFinset u
  let L2 : Finset α := secondNeighbors G u
  let L3 : Finset α := distLayer G u 3
  let L4 : Finset α := distLayer G u 4
  have h_univ : L0 ∪ (L1 ∪ (L2 ∪ (L3 ∪ L4))) = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hdz := hecc z
    rcases Nat.lt_or_eq_of_le hdz with hlt4 | heq4
    · rcases Nat.lt_or_eq_of_le (by omega : G.dist u z ≤ 3) with hlt3 | heq3
      · rcases Nat.lt_or_eq_of_le (by omega : G.dist u z ≤ 2) with hlt2 | heq2
        · rcases Nat.lt_or_eq_of_le (by omega : G.dist u z ≤ 1) with _ | heq1
          · left
            have hd0 : G.dist u z = 0 := by omega
            exact Finset.mem_singleton.mpr ((hG.dist_eq_zero_iff.mp hd0).symm)
          · right; left
            obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
            have hq1 : q.length = 1 := hq.trans heq1
            rcases q with _ | ⟨huz, q'⟩
            · simp at hq1
            · have hq'0 : q'.length = 0 := by simpa using hq1
              rcases q' with _ | _
              · exact (G.mem_neighborFinset u z).mpr huz
              · simp at hq'0
        · right; right; left
          exact mem_secondNeighbors_of_dist_eq_two' G hG heq2
      · right; right; right; left
        exact mem_distLayer.mpr heq3
    · right; right; right; right
      exact mem_distLayer.mpr heq4
  have hd01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    rw [Finset.mem_singleton.mp hz0] at hz1
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hz1)
  have hd02 : Disjoint L0 L2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    rw [Finset.mem_singleton.mp hz0] at hz2
    exact (mem_secondNeighbors.mp hz2).1 rfl
  have hd03 : Disjoint L0 L3 := by
    rw [Finset.disjoint_left]; intro z hz0 hz3
    rw [Finset.mem_singleton.mp hz0] at hz3
    have := mem_distLayer.mp hz3
    simp at this
  have hd04 : Disjoint L0 L4 := by
    rw [Finset.disjoint_left]; intro z hz0 hz4
    rw [Finset.mem_singleton.mp hz0] at hz4
    have := mem_distLayer.mp hz4
    simp at this
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (mem_secondNeighbors.mp hz2).2.1 ((G.mem_neighborFinset u z).mp hz1)
  have hd13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    have h1 : G.dist u z ≤ 1 := by
      simpa using SimpleGraph.dist_le (Walk.cons ((G.mem_neighborFinset u z).mp hz1) .nil)
    have h3 := mem_distLayer.mp hz3
    omega
  have hd14 : Disjoint L1 L4 := by
    rw [Finset.disjoint_left]; intro z hz1 hz4
    have h1 : G.dist u z ≤ 1 := by
      simpa using SimpleGraph.dist_le (Walk.cons ((G.mem_neighborFinset u z).mp hz1) .nil)
    have h4 := mem_distLayer.mp hz4
    omega
  have hd23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    have h2 : G.dist u z = 2 := dist_eq_two_of_mem_secondNeighbors hG hz2
    have h3 := mem_distLayer.mp hz3
    omega
  have hd24 : Disjoint L2 L4 := by
    rw [Finset.disjoint_left]; intro z hz2 hz4
    have h2 : G.dist u z = 2 := dist_eq_two_of_mem_secondNeighbors hG hz2
    have h4 := mem_distLayer.mp hz4
    omega
  have hd34 : Disjoint L3 L4 := by
    rw [Finset.disjoint_left]; intro z hz3 hz4
    have h3 := mem_distLayer.mp hz3
    have h4 := mem_distLayer.mp hz4
    omega
  have hc := congrArg Finset.card h_univ
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hd01, Finset.disjoint_union_right.mpr
          ⟨hd02, Finset.disjoint_union_right.mpr ⟨hd03, hd04⟩⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hd12, Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩),
      Finset.card_union_of_disjoint hd34, Finset.card_univ] at hc
  dsimp only [L0, L1, L2, L3, L4] at hc
  rw [Finset.card_singleton, G.card_neighborFinset_eq_degree] at hc
  omega

private lemma nearTight_C0_card_le_d [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {d : ℕ} (hσ_eq : secondSmallestDegree G = 2 * d + 1)
    {I_u : Finset ℕ} (hIu_card : I_u.card = d)
    (hIu_bounds : ∀ i ∈ I_u, d + 2 ≤ i ∧ i + (d + 2) ≤ L)
    (hIu_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j)
    (hIu_adj : ∀ i ∈ I_u, G.Adj u (p.getVert i))
    (hS_seeds_sub : Finset.image (fun i => p.getVert (i - 2)) I_u ∪
        Finset.image (fun i => p.getVert (i + 2)) I_u ⊆ distLayer G u 3)
    (hS_disj_A : Disjoint (distLayer G u 3) (Finset.image (fun i => p.getVert i) I_u))
    (hS_disj_M : Disjoint (distLayer G u 3)
      (Finset.image (fun i => p.getVert (i - 1)) I_u ∪ Finset.image (fun i => p.getVert (i + 1)) I_u))
    (hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ distLayer G u 3, ¬ G.Adj (p.getVert i) z)
    {C₀ : Finset α}
    (hC0_sub : C₀ ⊆ distLayer G u 3 \
      (Finset.image (fun i => p.getVert (i - 2)) I_u ∪ Finset.image (fun i => p.getVert (i + 2)) I_u))
    (hC0_adj : ∀ z ∈ C₀, G.Adj a z)
    (hc_pos : 0 < (I_u.filter fun i => G.Adj a (p.getVert i)).card) :
    C₀.card ≤ d := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hc_pos
  have hi₀_I : i₀ ∈ I_u := (Finset.mem_filter.mp hi₀).1
  have hbi₀ := hIu_bounds i₀ hi₀_I
  have hai₀ : G.Adj a (p.getVert i₀) := (Finset.mem_filter.mp hi₀).2
  let x₀ := p.getVert i₀
  have hC0_N2x : C₀ ⊆ secondNeighbors G x₀ := fun z hz => by
    have hzd := hC0_sub hz
    have hzS := (Finset.mem_sdiff.mp hzd).1
    have hne : z ≠ x₀ := fun heq => Finset.disjoint_left.mp hS_disj_A hzS
      (heq ▸ Finset.mem_image.mpr ⟨i₀, hi₀_I, rfl⟩)
    exact mem_secondNeighbors.mpr ⟨hne, hS_nadj_A i₀ hi₀_I z hzS, a, hai₀.symm, hC0_adj z hz⟩
  let P_x0 : Finset α := {p.getVert (i₀ - 2), p.getVert (i₀ + 2)}
  have hPx0_card : P_x0.card = 2 := by
    refine Finset.card_pair fun heq => ?_
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hPx0_N2x : P_x0 ⊆ secondNeighbors G x₀ := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · have hne : p.getVert (i₀ - 2) ≠ x₀ := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hzS : p.getVert (i₀ - 2) ∈ distLayer G u 3 := hS_seeds_sub
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₀, hi₀_I, rfl⟩))
      have hadj1 : G.Adj x₀ (p.getVert (i₀ - 1)) := by
        have h1 := p.adj_getVert_succ (i := i₀ - 1) (by omega)
        rw [show i₀ - 1 + 1 = i₀ by omega] at h1; exact h1.symm
      have hadj2 : G.Adj (p.getVert (i₀ - 1)) (p.getVert (i₀ - 2)) := by
        have h1 := p.adj_getVert_succ (i := i₀ - 2) (by omega)
        rw [show i₀ - 2 + 1 = i₀ - 1 by omega] at h1; exact h1.symm
      exact mem_secondNeighbors.mpr ⟨hne, hS_nadj_A i₀ hi₀_I _ hzS, p.getVert (i₀ - 1), hadj1, hadj2⟩
    · rw [Finset.mem_singleton.mp hz']
      have hne : p.getVert (i₀ + 2) ≠ x₀ := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
      have hzS : p.getVert (i₀ + 2) ∈ distLayer G u 3 := hS_seeds_sub
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₀, hi₀_I, rfl⟩))
      have hadj1 : G.Adj x₀ (p.getVert (i₀ + 1)) := p.adj_getVert_succ (by omega)
      have hadj2 : G.Adj (p.getVert (i₀ + 1)) (p.getVert (i₀ + 2)) := by
        have h1 := p.adj_getVert_succ (i := i₀ + 1) (by omega)
        rw [show i₀ + 1 + 1 = i₀ + 2 by omega] at h1; exact h1
      exact mem_secondNeighbors.mpr ⟨hne, hS_nadj_A i₀ hi₀_I _ hzS, p.getVert (i₀ + 1), hadj1, hadj2⟩
  let g₀ : ℕ → ℕ := fun j =>
    if G.Adj x₀ (p.getVert j) then
      if G.Adj x₀ (p.getVert (j - 1)) then j - 2 else j - 1
    else j
  let Q_x0 := (I_u.erase i₀).image (fun j => p.getVert (g₀ j))
  have hg₀_mem : ∀ j ∈ I_u.erase i₀, g₀ j ≤ L ∧ (g₀ j = j ∨ g₀ j = j - 1 ∨ g₀ j = j - 2) := by
    intro j hj
    have hbj := hIu_bounds j (Finset.mem_of_mem_erase hj)
    dsimp only [g₀]
    by_cases h1 : G.Adj x₀ (p.getVert j)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : G.Adj x₀ (p.getVert (j - 1))
      · simp only [h2, ↓reduceIte]; exact ⟨by omega, by simp⟩
      · simp only [h2, ↓reduceIte]; exact ⟨by omega, by simp⟩
    · simp only [h1, ↓reduceIte]; exact ⟨by omega, by simp⟩
  have hQx0_card : Q_x0.card = d - 1 := by
    rw [← hIu_card, ← Finset.card_erase_add_one hi₀_I]
    have hinj : Set.InjOn (fun j => p.getVert (g₀ j)) (I_u.erase i₀) := fun j₁ hj₁ j₂ hj₂ heq => by
      obtain ⟨hk1_le, hk1_c⟩ := hg₀_mem j₁ hj₁
      obtain ⟨hk2_le, hk2_c⟩ := hg₀_mem j₂ hj₂
      have h_eq := getVert_inj_of_isPath hp (hk1_le.trans_eq hlen.symm) (hk2_le.trans_eq hlen.symm) heq
      have hne_or : j₁ = j₂ ∨ j₁ + 5 ≤ j₂ ∨ j₂ + 5 ≤ j₁ := by
        by_cases hne : j₁ = j₂
        · exact Or.inl hne
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inl (hIu_sep j₁ (Finset.mem_of_mem_erase hj₁) j₂ (Finset.mem_of_mem_erase hj₂) hlt))
          · exact Or.inr (Or.inr (hIu_sep j₂ (Finset.mem_of_mem_erase hj₂) j₁ (Finset.mem_of_mem_erase hj₁) hgt))
      rcases hne_or with rfl | hsep | hsep
      · rfl
      · exfalso; rcases hk1_c with h1 | h1 | h1 <;> rcases hk2_c with h2 | h2 | h2 <;> omega
      · exfalso; rcases hk1_c with h1 | h1 | h1 <;> rcases hk2_c with h2 | h2 | h2 <;> omega
    rw [Finset.card_image_of_injOn hinj]; omega
  have hQx0_N2x : Q_x0 ⊆ secondNeighbors G x₀ := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hjI := Finset.mem_of_mem_erase hj
    have hbj := hIu_bounds j hjI
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hui₀ := hIu_adj i₀ hi₀_I
    have huj := hIu_adj j hjI
    dsimp only [g₀]
    by_cases h1 : G.Adj x₀ (p.getVert j)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : G.Adj x₀ (p.getVert (j - 1))
      · simp only [h2, ↓reduceIte]
        have hzS : p.getVert (j - 2) ∈ distLayer G u 3 := hS_seeds_sub
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjI, rfl⟩))
        have hne : p.getVert (j - 2) ≠ x₀ := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          rcases lt_or_gt_of_ne hne_j with hlt | hgt <;> [have := hIu_sep j hjI i₀ hi₀_I hlt; have := hIu_sep i₀ hi₀_I j hjI hgt] <;> omega
        have hjm2_jm1 : G.Adj (p.getVert (j - 1)) (p.getVert (j - 2)) := by
          have ha := p.adj_getVert_succ (i := j - 2) (by omega)
          rw [show j - 2 + 1 = j - 1 by omega] at ha; exact ha.symm
        exact mem_secondNeighbors.mpr ⟨hne, hS_nadj_A i₀ hi₀_I _ hzS, p.getVert (j - 1), h2, hjm2_jm1⟩
      · simp only [h2, ↓reduceIte]
        have hjm1_j : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
          have ha := p.adj_getVert_succ (i := j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at ha; exact ha.symm
        have hne : p.getVert (j - 1) ≠ x₀ := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          rcases lt_or_gt_of_ne hne_j with hlt | hgt <;> [have := hIu_sep j hjI i₀ hi₀_I hlt; have := hIu_sep i₀ hi₀_I j hjI hgt] <;> omega
        exact mem_secondNeighbors.mpr ⟨hne, h2, p.getVert j, h1, hjm1_j⟩
    · simp only [h1, ↓reduceIte]
      have hne : p.getVert j ≠ x₀ := fun heq =>
        hne_j (getVert_inj_of_isPath hp (by omega) (by omega) heq)
      exact mem_secondNeighbors.mpr ⟨hne, h1, u, hui₀.symm, huj⟩
  have hd_C0_P : Disjoint C₀ P_x0 := by
    rw [Finset.disjoint_left]; intro z hzC hzP
    have hnS := (Finset.mem_sdiff.mp (hC0_sub hzC)).2
    rcases Finset.mem_insert.mp hzP with rfl | hz'
    · exact hnS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₀, hi₀_I, rfl⟩))
    · rw [Finset.mem_singleton.mp hz'] at hnS
      exact hnS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₀, hi₀_I, rfl⟩))
  have hd_C0_Q : Disjoint C₀ Q_x0 := by
    rw [Finset.disjoint_left]; intro z hzC hzQ
    have hzS := (Finset.mem_sdiff.mp (hC0_sub hzC)).1
    have hnSeeds := (Finset.mem_sdiff.mp (hC0_sub hzC)).2
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hzQ
    have hjI := Finset.mem_of_mem_erase hj
    obtain ⟨_, hk_c⟩ := hg₀_mem j hj
    rw [← hj_eq] at hzS hnSeeds
    rcases hk_c with hk | hk | hk <;> rw [hk] at hzS hnSeeds
    · exact Finset.disjoint_left.mp hS_disj_A hzS (Finset.mem_image.mpr ⟨j, hjI, rfl⟩)
    · exact Finset.disjoint_left.mp hS_disj_M hzS
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjI, rfl⟩))
    · exact hnSeeds (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjI, rfl⟩))
  have hd_P_Q : Disjoint P_x0 Q_x0 := by
    rw [Finset.disjoint_left]; intro z hzP hzQ
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hzQ
    have hjI := Finset.mem_of_mem_erase hj
    have hbj := hIu_bounds j hjI
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hsep_j : j + 5 ≤ i₀ ∨ i₀ + 5 ≤ j := by
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact Or.inl (hIu_sep j hjI i₀ hi₀_I hlt)
      · exact Or.inr (hIu_sep i₀ hi₀_I j hjI hgt)
    obtain ⟨hk_le, hk_c⟩ := hg₀_mem j hj
    rw [← hj_eq] at hzP
    rcases Finset.mem_insert.mp hzP with hzL | hzR
    · have := getVert_inj_of_isPath hp (hk_le.trans_eq hlen.symm) (by omega) hzL
      rcases hsep_j with h | h <;> rcases hk_c with hk | hk | hk <;> omega
    · have := getVert_inj_of_isPath hp (hk_le.trans_eq hlen.symm) (by omega) (Finset.mem_singleton.mp hzR)
      rcases hsep_j with h | h <;> rcases hk_c with hk | hk | hk <;> omega
  have hN2x_le := card_secondNeighbors_le_sigma G hG hσ x₀
  have hsub_x0 : C₀ ∪ (P_x0 ∪ Q_x0) ⊆ secondNeighbors G x₀ :=
    Finset.union_subset hC0_N2x (Finset.union_subset hPx0_N2x hQx0_N2x)
  have hc := (Finset.card_le_card hsub_x0).trans hN2x_le
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_C0_P, hd_C0_Q⟩),
    Finset.card_union_of_disjoint hd_P_Q, hPx0_card, hQx0_card] at hc
  omega

omit [Fintype α] in
private lemma nearTight_subcase_NM_le1
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {L : ℕ} {a b : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {d : ℕ} (hd3 : 3 ≤ d)
    {I_u : Finset ℕ}
    (hIu_bounds : ∀ i ∈ I_u, d + 2 ≤ i ∧ i + (d + 2) ≤ L)
    (e : Fin d ↪o ℕ)
    (h_e_surj : Finset.univ.image e = I_u)
    (he_mem : ∀ r : Fin d, e r ∈ I_u)
    (he_bounds : ∀ r : Fin d, d + 2 ≤ e r ∧ e r + (d + 2) ≤ L)
    (he_gap : ∀ r₁ r₂ : Fin d, r₁ < r₂ → e r₁ + (d + 2) + 1 ≤ e r₂)
    (N_out : Finset ℕ)
    (hN_out_lt : ∀ t ∈ N_out, t < L)
    (hN_out_adj : ∀ t ∈ N_out, G.Adj a (p.getVert t))
    (h0_nOut : 0 ∉ N_out)
    (hN_no_block : ∀ (r : Fin d) (t : ℕ), 1 ≤ t → t ≤ d + 2 → e r + t ≤ L → ¬ G.Adj a (p.getVert (e r + t)))
    (hN_out_2d : 2 * d ≤ N_out.card) :
    let J₀ : Finset ℕ := Finset.Ico 1 (e ⟨0, by omega⟩)
    let J_mid : Fin (d - 1) → Finset ℕ := fun r =>
      Finset.Ico (e ⟨r.1, by omega⟩ + (d + 2) + 1) (e ⟨r.1 + 1, by omega⟩)
    let J_last : Finset ℕ := Finset.Ico (e ⟨d - 1, by omega⟩ + (d + 2)) L
    let Gaps : Finset ℕ := J₀ ∪ (Finset.univ.biUnion J_mid ∪ J_last)
    let M_u : Finset α := Finset.image (fun i => p.getVert (i - 1)) I_u ∪ Finset.image (fun i => p.getVert (i + 1)) I_u
    let S_seeds : Finset α := Finset.image (fun i => p.getVert (i - 2)) I_u ∪ Finset.image (fun i => p.getVert (i + 2)) I_u
    let N_M : Finset ℕ := N_out.filter fun t => p.getVert t ∈ M_u
    let N_S : Finset ℕ := N_out.filter fun t => p.getVert t ∈ S_seeds
    N_out ⊆ Gaps →
    N_M.card ≤ 1 →
    d - 1 ≤ N_S.card →
    (N_M ∩ J₀).card ≤ 1 →
    (N_S ∩ J₀).card ≤ 1 →
    2 * d + 1 ≤ Gaps.card := by
  classical
  intro J₀ J_mid J_last Gaps M_u S_seeds N_M N_S hN_out_sub hNM_le1 hNS_ge hNM_J0 hNS_J0
  have : NeZero d := ⟨by omega⟩
  let Extra := ((N_S \ J₀).image (· + 1)) \ N_M
  have hNS_sdiff_J0_prop : ∀ t ∈ N_S \ J₀,
      ∃ r : Fin (d - 1), t = e ⟨r.1 + 1, by omega⟩ - 2 ∧
        e ⟨r.1, by omega⟩ + (d + 2) + 1 ≤ t ∧ t + 1 ∈ J_mid r := fun t ht => by
    have htS := (Finset.mem_sdiff.mp ht).1
    have htnJ := (Finset.mem_sdiff.mp ht).2
    have ht_out := (Finset.mem_filter.mp htS).1
    have ht_lt := hN_out_lt t ht_out
    have ht_ge1 : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      subst ht0; exact h0_nOut ht_out
    have ht_ge_e0 : e ⟨0, by omega⟩ ≤ t := by
      by_contra hlt
      exact htnJ (Finset.mem_Ico.mpr ⟨ht_ge1, by omega⟩)
    have h_in_Gaps := hN_out_sub ht_out
    dsimp only [Gaps] at h_in_Gaps
    rcases Finset.mem_union.mp h_in_Gaps with hJ0 | hML
    · exact absurd hJ0 htnJ
    · rcases Finset.mem_union.mp hML with hM | hL
      · obtain ⟨r, _, htr⟩ := Finset.mem_biUnion.mp hM
        have htr_ico := Finset.mem_Ico.mp htr
        have ht_seed := (Finset.mem_filter.mp htS).2
        rcases Finset.mem_union.mp ht_seed with hSL | hSR
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hSL
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          obtain ⟨r_j, _, hrj⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
          have hj_lt_or : r_j.1 < r.1 + 1 ∨ r_j.1 = r.1 + 1 ∨ r.1 + 1 < r_j.1 := by omega
          rcases hj_lt_or with hlt | heqr | hgt
          · have hmono : e r_j ≤ e ⟨r.1, by omega⟩ :=
              e.monotone (show r_j ≤ ⟨r.1, by omega⟩ from Nat.le_of_lt_succ hlt)
            omega
          · have hrj_eq : e ⟨r.1 + 1, by omega⟩ = j := by
              rw [← hrj]; congr 1; exact Fin.ext heqr.symm
            refine ⟨r, by omega, htr_ico.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
          · have hmono : e ⟨r.1 + 2, by omega⟩ ≤ e r_j :=
              e.monotone (show ⟨r.1 + 2, by omega⟩ ≤ r_j from hgt)
            have hgap1 := he_gap ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩ (by change r.1 + 1 < r.1 + 2; omega)
            omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hSR
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          obtain ⟨r_j, _, hrj⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
          exfalso
          have hbad := hN_no_block r_j 2 (by omega) (by omega) (by omega)
          rw [hrj, show j + 2 = t by omega] at hbad
          exact hbad (hN_out_adj t ht_out)
      · have hL_ico := Finset.mem_Ico.mp hL
        have ht_seed := (Finset.mem_filter.mp htS).2
        exfalso
        rcases Finset.mem_union.mp ht_seed with hSL | hSR
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hSL
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          obtain ⟨r_j, _, hrj⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
          have hmono : e r_j ≤ e ⟨d - 1, by omega⟩ :=
            e.monotone (show r_j ≤ ⟨d - 1, by omega⟩ from Nat.le_pred_of_lt r_j.2)
          omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hSR
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          obtain ⟨r_j, _, hrj⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
          have hbad := hN_no_block r_j 2 (by omega) (by omega) (by omega)
          rw [hrj, show j + 2 = t by omega] at hbad
          exact hbad (hN_out_adj t ht_out)
  have hExtra_sub_Gaps : Extra ⊆ Gaps := fun s hs => by
    have hs_img := (Finset.mem_sdiff.mp hs).1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs_img
    obtain ⟨r, _, _, ht1_mid⟩ := hNS_sdiff_J0_prop t ht
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ht1_mid⟩))
  have hExtra_disj_Nout : Disjoint Extra N_out := by
    rw [Finset.disjoint_left]; intro s hs hs_out
    have hs1 := (Finset.mem_sdiff.mp hs).1
    have hs2 := (Finset.mem_sdiff.mp hs).2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨r, hteq, _, _⟩ := hNS_sdiff_J0_prop t ht
    have hp_in_M : p.getVert (t + 1) ∈ M_u := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e ⟨r.1 + 1, by omega⟩, he_mem _,
        congrArg p.getVert (by have := he_bounds ⟨r.1 + 1, by omega⟩; omega)⟩)
    exact hs2 (Finset.mem_filter.mpr ⟨hs_out, hp_in_M⟩)
  have hExtra_disj_J0 : Disjoint Extra (J₀ \ N_out) := by
    rw [Finset.disjoint_left]; intro s hs hs_J0
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1
    have hJ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hs_J0).1
    have hr_ge : e ⟨0, by omega⟩ ≤ e ⟨(hNS_sdiff_J0_prop t ht).choose.1, by omega⟩ :=
      e.monotone (Fin.zero_le _)
    have hpos_r := (hNS_sdiff_J0_prop t ht).choose_spec.2.1
    omega
  have hNout_disj_J0 : Disjoint N_out (J₀ \ N_out) := disjoint_sdiff_self_right
  have hExtra_card : (N_S \ J₀).card ≤ Extra.card + (N_M \ J₀).card := by
    have hsub : (N_S \ J₀).image (· + 1) ⊆ Extra ∪ (N_M \ J₀) := fun s hs => by
      by_cases hsM : s ∈ N_M
      · apply Finset.mem_union_right
        refine Finset.mem_sdiff.mpr ⟨hsM, fun hsJ => ?_⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨r, _, htr, _⟩ := hNS_sdiff_J0_prop t ht
        have hr_ge : e ⟨0, by omega⟩ ≤ e ⟨r.1, by omega⟩ := e.monotone (Fin.zero_le _)
        have hJ := Finset.mem_Ico.mp hsJ
        omega
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hsM⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by omega)] at hc
    exact hc.trans (Finset.card_union_le Extra (N_M \ J₀))
  have hJ0_slack : 2 ≤ (J₀ \ N_out).card + (N_S ∩ J₀).card + (N_M ∩ J₀).card := by
    have hb0 := he_bounds ⟨0, by omega⟩
    let p0_2 := e ⟨0, by omega⟩ - 2
    let p0_1 := e ⟨0, by omega⟩ - 1
    have hp2_J0 : p0_2 ∈ J₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hp1_J0 : p0_1 ∈ J₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hne21 : p0_2 ≠ p0_1 := by dsimp only [p0_2, p0_1]; omega
    have hsub2 : ({p0_2, p0_1} : Finset ℕ) ⊆ (J₀ \ N_out) ∪ ((N_S ∩ J₀) ∪ (N_M ∩ J₀)) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · by_cases ht_out : p0_2 ∈ N_out
        · apply Finset.mem_union_right; apply Finset.mem_union_left
          refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ht_out, ?_⟩, hp2_J0⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e ⟨0, by omega⟩, he_mem _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp2_J0, ht_out⟩)
      · rw [Finset.mem_singleton.mp ht']
        by_cases ht_out : p0_1 ∈ N_out
        · apply Finset.mem_union_right; apply Finset.mem_union_right
          refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ht_out, ?_⟩, hp1_J0⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e ⟨0, by omega⟩, he_mem _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1_J0, ht_out⟩)
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne21] at hc
    exact hc.trans ((Finset.card_union_le _ _).trans (by
      have := Finset.card_union_le (N_S ∩ J₀) (N_M ∩ J₀); omega))
  have hNS_split : (N_S \ J₀).card + (N_S ∩ J₀).card = N_S.card :=
    Finset.card_sdiff_add_card_inter N_S J₀
  have hNM_split : (N_M \ J₀).card + (N_M ∩ J₀).card = N_M.card :=
    Finset.card_sdiff_add_card_inter N_M J₀
  have hGaps_sub3 : N_out ∪ (Extra ∪ (J₀ \ N_out)) ⊆ Gaps :=
    Finset.union_subset hN_out_sub (Finset.union_subset hExtra_sub_Gaps
      (Finset.sdiff_subset.trans Finset.subset_union_left))
  have hc3 := Finset.card_le_card hGaps_sub3
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hExtra_disj_Nout.symm, hNout_disj_J0⟩),
      Finset.card_union_of_disjoint hExtra_disj_J0] at hc3
  omega

private lemma nearTight_case_attach_eq_d_of_deg_a [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hA3 : 3 ≤ (attachSet G p (complComp G p w₀)).card)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3)
    (hA_eq : (attachSet G p (complComp G p w₀)).card = (secondSmallestDegree G - 1) / 2) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let d := (σ - 1) / 2
  have hσ_eq : σ = 2 * d + 1 := by dsimp only [d, σ] at *; omega
  have hd3 : 3 ≤ d := by dsimp only [d, σ] at *; omega
  let H := complComp G p w₀
  have hH_card : H.card = d + 2 := by dsimp only [H, d, σ] at *; omega
  obtain ⟨hHh_prop, hcl⟩ := nearTight_highDeg_degP_eq_d G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  obtain ⟨_, hpriv_sep⟩ := nearTight_attach_and_priv_bounds G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_sub : H_high ⊆ H := Finset.filter_subset _ _
  have hHh_split : (H \ H_high).card + H_high.card = H.card := Finset.card_sdiff_add_card_eq_card hHh_sub
  obtain ⟨u, hu_Hh⟩ := Finset.card_pos.mp (by omega : 0 < H_high.card)
  have huH := hHh_sub hu_Hh
  have hu_deg : σ ≤ G.degree u := (Finset.mem_filter.mp hu_Hh).2
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  obtain ⟨huP, huNH, hudeg_eq, hu_univ⟩ := hHh_prop u huH hu_deg
  obtain ⟨_, hIu_sep_full⟩ := hpriv_sep u huH hu_deg
  have hPu_eq_A : pathNbrs G p u = attachSet G p H := by
    refine Finset.eq_of_subset_of_card_le (fun x hx =>
      mem_attachSet.mpr ⟨(mem_pathNbrs.mp hx).2, u, huH, (mem_pathNbrs.mp hx).1⟩) ?_
    dsimp only [H, d, σ] at *; omega
  let I_u := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p u
  have hIu_sub : I_u ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hIu_bounds : ∀ i ∈ I_u, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hIu_sub hi); omega
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    obtain ⟨_, _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hui
    dsimp only [H] at *; omega
  have hIu_sep : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j := fun i hi j hj hij => by
    have := hIu_sep_full i hi j hj hij; omega
  have hIu_card : I_u.card = d := by
    dsimp only [d, σ]; rw [← huP]
    refine Finset.card_bij (fun i _ => p.getVert i) (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun i hi j hj heq => getVert_inj_of_isPath hp
        (by have := Finset.mem_range.mp (hIu_sub hi); omega)
        (by have := Finset.mem_range.mp (hIu_sub hj); omega) heq)
      (fun x hx => by
        obtain ⟨_, hx_supp⟩ := mem_pathNbrs.mp hx
        obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩)
  let A_u := I_u.image fun i => p.getVert i
  have hAu_eq_P : A_u = pathNbrs G p u := by
    ext x
    simp only [A_u, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    · intro hxP
      obtain ⟨_, hx_supp⟩ := mem_pathNbrs.mp hxP
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hxP⟩, hi_eq⟩
  obtain ⟨hMu_sub, hMu_card⟩ := branch1_predSucc_sub_N2_and_card hmax hp hlen hu_nmem
    (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
    (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
  let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪ (I_u.image fun i => p.getVert (i + 1))
  -- Every z₀ ∈ secondNeighbors G u has a neighbor in A_u (since pathNbrs G p u = attachSet G p H)
  have hz0_adj_Au : ∀ z₀ ∈ secondNeighbors G u, ∃ x ∈ A_u, G.Adj x z₀ := fun z₀ hz₀ => by
    obtain ⟨hz₀_ne, hz₀_nadj, w, huw, hwz₀⟩ := mem_secondNeighbors.mp hz₀
    by_cases hw_supp : w ∈ p.support
    · exact ⟨w, hAu_eq_P ▸ mem_pathNbrs.mpr ⟨huw, hw_supp⟩, hwz₀⟩
    · have hwH : w ∈ H := complComp_adj_mem huH hw_supp huw
      by_cases hz₀_supp : z₀ ∈ p.support
      · have hz₀_A : z₀ ∈ attachSet G p H := mem_attachSet.mpr ⟨hz₀_supp, w, hwH, hwz₀⟩
        have hz₀_P : z₀ ∈ pathNbrs G p u := hPu_eq_A ▸ hz₀_A
        exact absurd (mem_pathNbrs.mp hz₀_P).1 hz₀_nadj
      · have hz₀H : z₀ ∈ H := complComp_adj_mem hwH hz₀_supp hwz₀
        exact absurd (hcl u huH z₀ hz₀H hz₀_ne.symm) hz₀_nadj
  -- Lower bound on |(distLayer G u 3).card| via ball of radius 4
  have hN2_ge_sig_sub : secondSmallestDegree G - 1 ≤ (secondNeighbors G u).card := by
    have hc := Finset.card_le_card hMu_sub
    dsimp only [σ] at hσ_eq
    omega
  have hecc_u : ∀ z : α, G.dist u z ≤ 4 :=
    ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one G hG hσ h2c hN2_ge_sig_sub
  have huniv_ball := univ_eq_ball4_union_distLayer3 G hG hecc_u
  have hN2_N4_le := card_secondNeighbors_add_fourthNeighbors_le_sigma G hG hσ u
  have hL4_eq : distLayer G u 4 = fourthNeighbors G u := by
    ext z; simp [mem_distLayer, mem_fourthNeighbors]
  have hdisj_Hp : Disjoint H p.support.toFinset := by
    rw [Finset.disjoint_left]; intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hcard_tot := Finset.card_le_univ (H ∪ p.support.toFinset)
  rw [Finset.card_union_of_disjoint hdisj_Hp, List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support, hlen] at hcard_tot
  have hL_le_L3 : L ≤ 3 * d + (distLayer G u 3).card := by
    rw [hL4_eq] at huniv_ball
    dsimp only [σ] at hσ_eq hN2_N4_le
    rw [hudeg_eq, hσ_eq] at huniv_ball
    dsimp only [H] at hcard_tot
    rw [hH_card] at hcard_tot
    rw [hσ_eq] at hN2_N4_le
    omega
  -- Verify setup for card_L3_upper_of_attach_cover_extra on S = distLayer G u 3
  let S := distLayer G u 3
  let S_seeds := (I_u.image fun i => p.getVert (i - 2)) ∪ (I_u.image fun i => p.getVert (i + 2))
  have hS_seeds_prop : ∀ z ∈ S_seeds, G.dist u z ≤ 3 ∧ z ≠ u ∧ ¬ G.Adj u z ∧ z ∉ M_u := by
    intro z hz
    have hdist_le3 : G.dist u z ≤ 3 := by
      have h_via : ∀ i ∈ I_u, ∀ t : ℕ, t ≤ L → (t = i - 2 ∨ t = i + 2) →
          G.dist u (p.getVert t) ≤ 3 := by
        intro i hi t ht hcase
        have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hbi := hIu_bounds i hi
        rcases hcase with rfl | rfl
        · have h1 := p.adj_getVert_succ (i := i - 2) (by omega)
          have h2 := p.adj_getVert_succ (i := i - 1) (by omega)
          rw [show i - 2 + 1 = i - 1 by omega] at h1
          rw [show i - 1 + 1 = i by omega] at h2
          simpa using SimpleGraph.dist_le
            (Walk.cons hui (Walk.cons h2.symm (Walk.cons h1.symm .nil)))
        · have h1 := p.adj_getVert_succ (i := i) (by omega)
          have h2 := p.adj_getVert_succ (i := i + 1) (by omega)
          rw [show i + 1 + 1 = i + 2 by omega] at h2
          simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons h1 (Walk.cons h2 .nil)))
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIu_bounds i hi
        exact h_via i hi (i - 2) (by omega) (Or.inl rfl)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIu_bounds i hi
        exact h_via i hi (i + 2) (by omega) (Or.inr rfl)
    have hne_u : z ≠ u := by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
    have hnadj_u : ¬ G.Adj u z := fun huz => by
      have hz_supp : z ∈ p.support := by
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1; exact Walk.getVert_mem_support p _
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2; exact Walk.getVert_mem_support p _
      have hz_P : z ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨huz, hz_supp⟩
      obtain ⟨j, hj, hj_eq⟩ : ∃ j ∈ I_u, p.getVert j = z := by
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_eq ▸ hz_P⟩, hj_eq⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIu_bounds i hi; have hbj := hIu_bounds j hj
        have hinj := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
    have hnMu : z ∉ M_u := fun hzM => by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIu_bounds i hi
        rcases Finset.mem_union.mp hzM with hm1 | hm2
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIu_bounds i hi
        rcases Finset.mem_union.mp hzM with hm1 | hm2
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep i hi j hj hlt; have := hIu_sep j hj i hi hgt] <;> omega
    exact ⟨hdist_le3, hne_u, hnadj_u, hnMu⟩
  have hS_seeds_sub_of : ∀ z₀ : α, secondNeighbors G u ⊆ insert z₀ M_u →
      ∀ z ∈ S_seeds, z ≠ z₀ → z ∈ S := fun z₀ hcovN2 z hz hz_ne => by
    obtain ⟨hd3, hne_u, hnadj_u, hnMu⟩ := hS_seeds_prop z hz
    have hnd2 : G.dist u z ≠ 2 := fun hd2 => by
      have hzN2 := mem_secondNeighbors_of_dist_eq_two' G hG hd2
      rcases Finset.mem_insert.mp (hcovN2 hzN2) with h | h
      · exact hz_ne h
      · exact hnMu h
    have hnd1 : G.dist u z ≠ 1 := fun hd1 => by
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
      have hq1 : q.length = 1 := hq.trans hd1
      rcases q with _ | ⟨huz, q'⟩
      · simp at hq1
      · have hq0 : q'.length = 0 := by simpa using hq1
        rcases q' with _ | _
        · exact hnadj_u huz
        · simp at hq0
    have hnd0 : G.dist u z ≠ 0 := fun hd0 => hne_u (hG.dist_eq_zero_iff.mp hd0).symm
    exact mem_distLayer.mpr (by omega)
  have hS_disj_A : Disjoint S A_u := by
    rw [Finset.disjoint_left]; intro z hzS hzA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h1 : G.dist u (p.getVert i) ≤ 1 := by
      simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_disj_M : Disjoint S M_u := by
    rw [Finset.disjoint_left]; intro z hzS hzM
    have h2 := dist_eq_two_of_mem_secondNeighbors hG (hMu_sub hzM)
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ S, ¬ G.Adj (p.getVert i) z := fun i hi z hzS hadj => by
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h2 : G.dist u z ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hadj .nil))
    have h3 := mem_distLayer.mp hzS
    omega
  have hdiff_le1 : ((secondNeighbors G u) \ M_u).card ≤ 1 := by
    have hsp := Finset.card_sdiff_add_card_eq_card hMu_sub
    dsimp only [σ] at hσ_eq hN2_N4_le
    dsimp only [M_u]
    omega
  by_cases ha_N2 : a ∈ secondNeighbors G u
  · -- Branch: a ∈ secondNeighbors G u
    have ha_nMu : a ∉ M_u := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2 <;>
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (by assumption)
        have hbj := hIu_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
        omega
    have hN2_ins : secondNeighbors G u ⊆ insert a M_u := fun z hz => by
      by_cases hza : z = a
      · exact Finset.mem_insert.mpr (Or.inl hza)
      · by_cases hzM : z ∈ M_u
        · exact Finset.mem_insert_of_mem hzM
        · exfalso
          have hsub : ({a, z} : Finset α) ⊆ secondNeighbors G u \ M_u := fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_sdiff.mpr ⟨ha_N2, ha_nMu⟩
            · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_sdiff.mpr ⟨hz, hzM⟩
          have hc := (Finset.card_le_card hsub).trans hdiff_le1
          rw [Finset.card_pair (Ne.symm hza)] at hc; omega
    have ha_nSeeds : a ∉ S_seeds := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2 <;>
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (by assumption)
        have hbj := hIu_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
        omega
    have hS_seeds_sub : S_seeds ⊆ S := fun z hz =>
      hS_seeds_sub_of a hN2_ins z hz fun heq => ha_nSeeds (heq ▸ hz)
    let C₀ : Finset α := (S \ S_seeds).filter fun z => G.Adj a z
    have hC0_sub : C₀ ⊆ S \ S_seeds := Finset.filter_subset _ _
    have hC0_adj : ∀ z ∈ C₀, G.Adj a z := fun z hz => (Finset.mem_filter.mp hz).2
    have hcov : ∀ z ∈ S \ (S_seeds ∪ C₀), ∃ y ∈ M_u, G.Adj y z := fun z hz => by
      have hzS := (Finset.mem_sdiff.mp hz).1
      have hz_nU := (Finset.mem_sdiff.mp hz).2
      obtain ⟨y, hyN2, hyz⟩ := dist_three_pred_in_secondNeighbors G hG (mem_distLayer.mp hzS)
      rcases Finset.mem_insert.mp (hN2_ins hyN2) with rfl | hyM
      · exact absurd (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzS, fun hs => hz_nU (Finset.mem_union_left _ hs)⟩, hyz⟩)) hz_nU
      · exact ⟨y, hyM, hyz⟩
    obtain ⟨x_any, hx_any, ha_xany⟩ := hz0_adj_Au a ha_N2
    have hc_pos : 1 ≤ (A_u.filter fun x => G.Adj x a).card :=
      Finset.card_pos.mpr ⟨x_any, Finset.mem_filter.mpr ⟨hx_any, ha_xany⟩⟩
    -- Prove p.getVert 1 ∈ C₀ so 1 ≤ C₀.card
    have h1_le_L : 1 ≤ L := by
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I_u.card)
      have hbi := hIu_bounds i₀ hi₀; omega
    have h1_in_C0 : p.getVert 1 ∈ C₀ := by
      have ha_p1 : G.Adj a (p.getVert 1) := by
        simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
      have hp1_nSeeds : p.getVert 1 ∉ S_seeds := fun hm => by
        rcases Finset.mem_union.mp hm with h1 | h2 <;>
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (by assumption)
          have hbj := hIu_bounds j hj
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
      have hp1_ne_u : p.getVert 1 ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      have hp1_nadj_u : ¬ G.Adj u (p.getVert 1) := fun hu1 => by
        have h1_in_Iu : 1 ∈ I_u := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), mem_pathNbrs.mpr ⟨hu1, Walk.getVert_mem_support p _⟩⟩
        have hb1 := hIu_bounds 1 h1_in_Iu; omega
      have hp1_nMu : p.getVert 1 ∉ M_u := fun hm => by
        rcases Finset.mem_union.mp hm with h1 | h2 <;>
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (by assumption)
          have hbj := hIu_bounds j hj
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          omega
      have hp1_ne_a : p.getVert 1 ≠ a := fun heq => by
        have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
        omega
      have hp1_d2 : G.dist u (p.getVert 1) ≠ 2 := fun hd2 => by
        have hN2 := mem_secondNeighbors_of_dist_eq_two' G hG hd2
        rcases Finset.mem_insert.mp (hN2_ins hN2) with h | h
        · exact hp1_ne_a h
        · exact hp1_nMu h
      have hp1_d1 : G.dist u (p.getVert 1) ≠ 1 := fun hd1 => by
        obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u (p.getVert 1)
        have hq1 : q.length = 1 := hq.trans hd1
        rcases q with _ | ⟨hu1, q'⟩
        · simp at hq1
        · have hq0 : q'.length = 0 := by simpa using hq1
          rcases q' with _ | _
          · exact hp1_nadj_u hu1
          · simp at hq0
      have hp1_d0 : G.dist u (p.getVert 1) ≠ 0 := fun hd0 =>
        hp1_ne_u (hG.dist_eq_zero_iff.mp hd0).symm
      have hp1_le3 : G.dist u (p.getVert 1) ≤ 3 := by
        have ha_d2 := dist_eq_two_of_mem_secondNeighbors hG ha_N2
        have ha_1 : G.dist a (p.getVert 1) ≤ 1 := by
          simpa using SimpleGraph.dist_le (Walk.cons ha_p1 .nil)
        have htri : G.dist u (p.getVert 1) ≤ G.dist u a + G.dist a (p.getVert 1) := hG.dist_triangle
        omega
      have hp1_S : p.getVert 1 ∈ S := mem_distLayer.mpr (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp1_S, hp1_nSeeds⟩, ha_p1⟩
    have hC0_pos : 1 ≤ C₀.card := Finset.card_pos.mpr ⟨p.getVert 1, h1_in_C0⟩
    let c_a := (I_u.filter fun i => G.Adj a (p.getVert i)).card
    have hca_eq : c_a = (A_u.filter fun x => G.Adj x a).card := by
      refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
      · intro i hi
        have hf := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hf.1, rfl⟩, hf.2.symm⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have hb1 := hIu_bounds i₁ (Finset.mem_filter.mp hi₁).1
        have hb2 := hIu_bounds i₂ (Finset.mem_filter.mp hi₂).1
        exact getVert_inj_of_isPath hp (by omega) (by omega) heq
      · intro x hx
        have hf := Finset.mem_filter.mp hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf.1
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hf.2.symm⟩, rfl⟩
    have hca_pos : 1 ≤ c_a := hca_eq.symm ▸ hc_pos
    have hca_le_d : c_a ≤ d := by
      rw [← hIu_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    -- Apply card_L3_upper_of_attach_cover_extra with E = fun _ => ∅
    have hL3_ub_0 := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hIu_sub
      (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
      (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
      (S := S) (C₀ := C₀) (z₀ := a)
      (fun z hz _ => hS_seeds_sub hz) hS_disj_A hS_disj_M hS_nadj_A hC0_sub hC0_adj hcov
      (Or.inr hc_pos) (E := fun _ => ∅)
      (fun _ _ => Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
      (fun _ _ => Finset.disjoint_empty_left _) (fun _ _ => Finset.disjoint_empty_left _)
    dsimp only at hL3_ub_0
    simp only [Finset.card_empty, Finset.sum_const_zero, add_zero] at hL3_ub_0
    have hS_ub_ca : S.card + (c_a - 1) * C₀.card ≤ d * d + 2 * d := by
      have hc_eq' : ((Finset.image (fun i => p.getVert i) I_u).filter fun x => G.Adj x a).card = c_a :=
        hca_eq.symm
      dsimp only [S] at hL3_ub_0 ⊢
      rw [hc_eq', hIu_card] at hL3_ub_0
      have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + 2 * d := by
        dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
      omega
    -- Gap analysis of N_out
    have : NeZero d := ⟨by omega⟩
    let e : Fin d ↪o ℕ := I_u.orderEmbOfFin hIu_card
    have he_mem : ∀ r : Fin d, e r ∈ I_u := fun r => Finset.orderEmbOfFin_mem I_u hIu_card r
    have he_bounds : ∀ r : Fin d, d + 2 ≤ e r ∧ e r + (d + 2) ≤ L := fun r => by
      have := hIu_bounds (e r) (he_mem r); dsimp only [H] at *; omega
    have he_gap : ∀ r₁ r₂ : Fin d, r₁ < r₂ → e r₁ + (d + 2) + 1 ≤ e r₂ := fun r₁ r₂ hr => by
      have := hIu_sep_full (e r₁) (he_mem r₁) (e r₂) (he_mem r₂) (e.strictMono hr)
      dsimp only [H] at *; omega
    have hnc := longestPath_not_adj_endpoints_and_no_cycle_cross hG hmax hp hlen hw₀
    let N_idx : Finset ℕ := (Finset.range L).filter fun t => G.Adj a (p.getVert t)
    have hN_card : N_idx.card = G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun t _ => p.getVert t) ?_ ?_ ?_
      · intro t ht; exact (G.mem_neighborFinset a _).mpr (Finset.mem_filter.mp ht).2
      · intro t₁ ht₁ t₂ ht₂ heq
        exact getVert_inj_of_isPath hp
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1; omega)
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1; omega) heq
      · intro x hx
        have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
        have hx_supp : x ∈ p.support := by
          by_contra hnx
          exact longestPath_not_adj_start_of_not_mem hmax hp hlen hnx hax.symm
        obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
        have ht_lt_L : t < L := by
          have hne_L : t ≠ L := fun heq => by
            subst heq; rw [← hlen, Walk.getVert_length] at ht_eq
            exact hnc.1 (ht_eq ▸ hax)
          omega
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt_L, ht_eq ▸ hax⟩, ht_eq⟩
    have h0_nN : 0 ∉ N_idx := fun hm => by
      have ha0 := (Finset.mem_filter.mp hm).2
      rw [Walk.getVert_zero] at ha0
      exact G.loopless.irrefl a ha0
    have hN_inter_eq : N_idx ∩ I_u = I_u.filter fun i => G.Adj a (p.getVert i) := by
      ext i
      simp only [N_idx, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hai⟩, hiI⟩; exact ⟨hiI, hai⟩
      · rintro ⟨hiI, hai⟩; have hb := hIu_bounds i hiI; exact ⟨⟨by omega, hai⟩, hiI⟩
    let N_out := N_idx \ I_u
    have hN_out_eq_deg : N_out.card + c_a = G.degree a := by
      dsimp only [N_out, c_a]
      rw [← hN_inter_eq, ← hN_card]
      exact Finset.card_sdiff_add_card_inter N_idx I_u
    have hN_out_ge : 2 * d + 1 - c_a ≤ N_out.card := by
      dsimp only [σ] at hσ_eq ha_deg; omega
    have hN_no_block : ∀ r : Fin d, ∀ t : ℕ, 1 ≤ t → t ≤ d + 2 → e r + t ≤ L →
        ¬ G.Adj a (p.getVert (e r + t)) := fun r t ht1 htH het => by
      have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp (he_mem r)).2).1
      obtain ⟨_, _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
      have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
        complComp_disjoint_support (hq_supp z hz)
      exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_path hdisj ht1 (by omega) het hui
    let J₀ : Finset ℕ := Finset.Ico 1 (e ⟨0, by omega⟩)
    let J_mid : Fin (d - 1) → Finset ℕ := fun r =>
      Finset.Ico (e ⟨r.1, by omega⟩ + (d + 2) + 1) (e ⟨r.1 + 1, by omega⟩)
    let J_last : Finset ℕ := Finset.Ico (e ⟨d - 1, by omega⟩ + (d + 2)) L
    let Gaps : Finset ℕ := J₀ ∪ (Finset.univ.biUnion J_mid ∪ J_last)
    have hN_out_sub : N_out ⊆ Gaps := fun t ht => by
      have ht_N := (Finset.mem_sdiff.mp ht).1
      have ht_nI := (Finset.mem_sdiff.mp ht).2
      have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht_N).1
      have hat : G.Adj a (p.getVert t) := (Finset.mem_filter.mp ht_N).2
      have ht_ge1 : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        subst ht0; exact h0_nN ht_N
      have ht_nb : ∀ r : Fin d, ¬ (e r ≤ t ∧ t ≤ e r + (d + 2)) := by
        intro r ⟨h1, h2⟩
        by_cases heq : t = e r
        · exact ht_nI (heq ▸ he_mem r)
        · have hb := he_bounds r
          have hbad := hN_no_block r (t - e r) (by omega) (by omega) (by omega)
          rw [show e r + (t - e r) = t by omega] at hbad
          exact hbad hat
      by_cases hlt0 : t < e ⟨0, by omega⟩
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨ht_ge1, hlt0⟩)
      · apply Finset.mem_union_right
        let S_bl : Finset (Fin d) := Finset.univ.filter fun r : Fin d => e r ≤ t
        have hS_ne : S_bl.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        let r₀ := S_bl.max' hS_ne
        have hr₀_mem : r₀ ∈ S_bl := Finset.max'_mem S_bl hS_ne
        have hr₀_le : e r₀ ≤ t := (Finset.mem_filter.mp hr₀_mem).2
        have h_gt : e r₀ + (d + 2) < t := by
          by_contra hle; exact ht_nb r₀ ⟨hr₀_le, by omega⟩
        by_cases hlast : r₀.1 = d - 1
        · apply Finset.mem_union_right
          refine Finset.mem_Ico.mpr ⟨?_, ht_lt⟩
          have hr₀_eq : r₀ = ⟨d - 1, by omega⟩ := Fin.ext hlast
          rw [← hr₀_eq]; omega
        · apply Finset.mem_union_left
          have hr₀_lt : r₀.1 + 1 < d := by omega
          let r₁ : Fin d := ⟨r₀.1 + 1, hr₀_lt⟩
          have ht_lt_r1 : t < e r₁ := by
            by_contra hge
            have hle_max := Finset.le_max' S_bl r₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            have : r₁ ≤ r₀ := hle_max
            have : r₀.1 + 1 ≤ r₀.1 := this
            omega
          have hr₀_eq' : (⟨r₀.1, by omega⟩ : Fin d) = r₀ := Fin.ext rfl
          exact Finset.mem_biUnion.mpr
            ⟨⟨r₀.1, by omega⟩, Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by rw [hr₀_eq']; omega, ht_lt_r1⟩⟩
    have hGaps_card : Gaps.card + d * d + 3 * d = L := by
      have hd_mid_disj : ∀ r₁ ∈ (Finset.univ : Finset (Fin (d - 1))),
          ∀ r₂ ∈ (Finset.univ : Finset (Fin (d - 1))), r₁ ≠ r₂ → Disjoint (J_mid r₁) (J_mid r₂) := by
        intro r₁ _ r₂ _ hne
        rw [Finset.disjoint_left]; intro t ht1 ht2
        have h1 := Finset.mem_Ico.mp ht1; have h2 := Finset.mem_Ico.mp ht2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmono : e ⟨r₁.1 + 1, by omega⟩ ≤ e ⟨r₂.1, by omega⟩ :=
            e.monotone (show (⟨r₁.1 + 1, by omega⟩ : Fin d) ≤ ⟨r₂.1, by omega⟩ from hlt)
          omega
        · have hmono : e ⟨r₂.1 + 1, by omega⟩ ≤ e ⟨r₁.1, by omega⟩ :=
            e.monotone (show (⟨r₂.1 + 1, by omega⟩ : Fin d) ≤ ⟨r₁.1, by omega⟩ from hgt)
          omega
      have hd_0_mid : Disjoint J₀ (Finset.univ.biUnion J_mid) := by
        rw [Finset.disjoint_left]; intro t ht0 htM
        obtain ⟨r, _, htr⟩ := Finset.mem_biUnion.mp htM
        have h0 := Finset.mem_Ico.mp ht0; have hr := Finset.mem_Ico.mp htr
        have hmono : e ⟨0, by omega⟩ ≤ e ⟨r.1, by omega⟩ :=
          e.monotone (Fin.zero_le _)
        omega
      have hd_0_last : Disjoint J₀ J_last := by
        rw [Finset.disjoint_left]; intro t ht0 htL
        have h0 := Finset.mem_Ico.mp ht0; have hL := Finset.mem_Ico.mp htL
        have hmono : e ⟨0, by omega⟩ ≤ e ⟨d - 1, by omega⟩ := e.monotone (Fin.zero_le _)
        omega
      have hd_mid_last : Disjoint (Finset.univ.biUnion J_mid) J_last := by
        rw [Finset.disjoint_left]; intro t htM htL
        obtain ⟨r, _, htr⟩ := Finset.mem_biUnion.mp htM
        have hr := Finset.mem_Ico.mp htr; have hL := Finset.mem_Ico.mp htL
        have hmono : e ⟨r.1 + 1, by omega⟩ ≤ e ⟨d - 1, by omega⟩ :=
          e.monotone (show (⟨r.1 + 1, by omega⟩ : Fin d) ≤ ⟨d - 1, by omega⟩ by
            change r.1 + 1 ≤ d - 1; omega)
        omega
      have hcard_un : Gaps.card = J₀.card + (∑ r : Fin (d - 1), (J_mid r).card) + J_last.card := by
        dsimp only [Gaps]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_0_mid, hd_0_last⟩),
          Finset.card_union_of_disjoint hd_mid_last, Finset.card_biUnion hd_mid_disj]
        omega
      have hJ0_c : (J₀.card : ℤ) = (e ⟨0, by omega⟩ : ℤ) - 1 := by
        have hb0 := he_bounds ⟨0, by omega⟩
        dsimp only [J₀]; rw [Nat.card_Ico]; omega
      have hJlast_c : (J_last.card : ℤ) = (L : ℤ) - (e ⟨d - 1, by omega⟩ : ℤ) - ((d : ℤ) + 2) := by
        have hbd := he_bounds ⟨d - 1, by omega⟩
        dsimp only [J_last]; rw [Nat.card_Ico]; omega
      have hJmid_sum : (∑ r : Fin (d - 1), ((J_mid r).card : ℤ)) =
          (e ⟨d - 1, by omega⟩ : ℤ) - (e ⟨0, by omega⟩ : ℤ) -
            ((d : ℤ) - 1) * ((d : ℤ) + 3) := by
        have hterm : ∀ r : Fin (d - 1), ((J_mid r).card : ℤ) =
            (e ⟨r.1 + 1, by omega⟩ : ℤ) - (e ⟨r.1, by omega⟩ : ℤ) - ((d : ℤ) + 3) := by
          intro r
          have hg := he_gap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (by change r.1 < r.1 + 1; omega)
          dsimp only [J_mid]; rw [Nat.card_Ico]; omega
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have htele : (∑ r : Fin (d - 1), ((e ⟨r.1 + 1, by omega⟩ : ℤ) - (e ⟨r.1, by omega⟩ : ℤ))) =
            (e ⟨d - 1, by omega⟩ : ℤ) - (e ⟨0, by omega⟩ : ℤ) := by
          let g : ℕ → ℤ := fun k => if hk : k < d then (e ⟨k, hk⟩ : ℤ) else 0
          have hg_eq : ∀ r : Fin (d - 1),
              ((e ⟨r.1 + 1, by omega⟩ : ℤ) - (e ⟨r.1, by omega⟩ : ℤ)) = g (r.1 + 1) - g r.1 := by
            intro r; dsimp only [g]
            simp only [show r.1 + 1 < d by omega, show r.1 < d by omega, ↓reduceDIte]
          simp_rw [hg_eq]
          rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) (d - 1),
            Finset.sum_range_sub g (d - 1)]
          dsimp only [g]
          simp only [show d - 1 < d by omega, show 0 < d by omega, ↓reduceDIte]
        rw [htele]; push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
      have h_int : (Gaps.card : ℤ) + (d : ℤ) * (d : ℤ) + 3 * (d : ℤ) = (L : ℤ) := by
        have hc_z : (Gaps.card : ℤ) =
            (J₀.card : ℤ) + (∑ r : Fin (d - 1), ((J_mid r).card : ℤ)) + (J_last.card : ℤ) := by
          exact_mod_cast hcard_un
        rw [hc_z, hJ0_c, hJlast_c, hJmid_sum]
        ring
      exact_mod_cast h_int
    let N_M := N_out.filter fun t => p.getVert t ∈ M_u
    let N_S := N_out.filter fun t => p.getVert t ∈ S_seeds
    let N_C0 := (N_out \ N_M) \ N_S
    have hMS_disj : Disjoint N_M N_S := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (hS_seeds_prop (p.getVert t) (Finset.mem_filter.mp h2).2).2.2.2
        (Finset.mem_filter.mp h1).2
    have hN_split : N_M.card + N_S.card + N_C0.card = N_out.card := by
      have hsub1 : N_M ⊆ N_out := Finset.filter_subset _ _
      have hsub2 : N_S ⊆ N_out \ N_M := fun t ht => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp ht).1, fun hm => Finset.disjoint_left.mp hMS_disj hm ht⟩
      have h1 := Finset.card_sdiff_add_card_eq_card hsub1
      have h2 := Finset.card_sdiff_add_card_eq_card hsub2
      dsimp only [N_C0]; omega
    have hNC0_le : N_C0.card ≤ C₀.card := by
      refine Finset.card_le_card_of_injOn p.getVert ?_ ?_
      · intro t ht
        have ht1 := Finset.mem_sdiff.mp ht
        have ht2 := Finset.mem_sdiff.mp ht1.1
        have ht_out := ht2.1
        have ht_N := (Finset.mem_sdiff.mp ht_out).1
        have ht_nI := (Finset.mem_sdiff.mp ht_out).2
        have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht_N).1
        have hat : G.Adj a (p.getVert t) := (Finset.mem_filter.mp ht_N).2
        have ht_ge1 : 1 ≤ t := by
          by_contra h0; have ht0 : t = 0 := by omega
          subst ht0; exact h0_nN ht_N
        have h_nM : p.getVert t ∉ M_u := fun hm => ht2.2 (Finset.mem_filter.mpr ⟨ht_out, hm⟩)
        have h_nS : p.getVert t ∉ S_seeds := fun hs => ht1.2 (Finset.mem_filter.mpr ⟨ht_out, hs⟩)
        have h_ne_u : p.getVert t ≠ u := fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
        have h_nadj_u : ¬ G.Adj u (p.getVert t) := fun hu =>
          ht_nI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            mem_pathNbrs.mpr ⟨hu, Walk.getVert_mem_support p _⟩⟩)
        have h_ne_a : p.getVert t ≠ a := fun heq => by
          have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
          omega
        have h_nd2 : G.dist u (p.getVert t) ≠ 2 := fun hd2 => by
          rcases Finset.mem_insert.mp (hN2_ins (mem_secondNeighbors_of_dist_eq_two' G hG hd2)) with h | h
          · exact h_ne_a h
          · exact h_nM h
        have h_nd1 : G.dist u (p.getVert t) ≠ 1 := fun hd1 => by
          obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u (p.getVert t)
          have hq1 : q.length = 1 := hq.trans hd1
          rcases q with _ | ⟨hut, q'⟩
          · simp at hq1
          · have hq0 : q'.length = 0 := by simpa using hq1
            rcases q' with _ | _
            · exact h_nadj_u hut
            · simp at hq0
        have h_nd0 : G.dist u (p.getVert t) ≠ 0 := fun hd0 =>
          h_ne_u (hG.dist_eq_zero_iff.mp hd0).symm
        have h_le3 : G.dist u (p.getVert t) ≤ 3 := by
          have ha_d2 := dist_eq_two_of_mem_secondNeighbors hG ha_N2
          have ha_1 : G.dist a (p.getVert t) ≤ 1 := by
            simpa using SimpleGraph.dist_le (Walk.cons hat .nil)
          have htri : G.dist u (p.getVert t) ≤ G.dist u a + G.dist a (p.getVert t) := hG.dist_triangle
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_distLayer.mpr (by omega), h_nS⟩, hat⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht1_lt : t₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht₁).1).1).1).1
        have ht2_lt : t₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht₂).1).1).1).1
        exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    have h_e_surj : Finset.univ.image e = I_u := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
        exact he_mem r
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin, hIu_card]
    have h_min0 : ∀ j ∈ I_u, e ⟨0, by omega⟩ ≤ j := fun j hj => by
      have hm : j ∈ Finset.univ.image e := h_e_surj ▸ hj
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
      exact e.monotone (Fin.zero_le r)
    have hNM_J0 : (N_M ∩ J₀).card ≤ 1 := by
      have hsub : N_M ∩ J₀ ⊆ {e ⟨0, by omega⟩ - 1} := fun t ht => by
        have ht_out := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1
        have htM := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).2
        have htJ := Finset.mem_Ico.mp (Finset.mem_inter.mp ht).2
        have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht_out).1).1
        have hb0 := he_bounds ⟨0, by omega⟩
        rcases Finset.mem_union.mp htM with hL | hR
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hL
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          have hj_ge := h_min0 j hj
          have hj_eq0 : j = e ⟨0, by omega⟩ := by
            by_contra hne
            have hj_gt : e ⟨0, by omega⟩ < j := by omega
            obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
            have hr_pos : (⟨0, by omega⟩ : Fin d) < r := by
              change 0 < r.1
              by_contra h0; have : r = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
              rw [this] at hr_eq; omega
            have hg := he_gap ⟨0, by omega⟩ r hr_pos
            omega
          exact Finset.mem_singleton.mpr (by omega)
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hR
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          have hj_ge := h_min0 j hj
          omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hNS_J0 : (N_S ∩ J₀).card ≤ 1 := by
      have hsub : N_S ∩ J₀ ⊆ {e ⟨0, by omega⟩ - 2} := fun t ht => by
        have ht_out := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1
        have htS := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).2
        have htJ := Finset.mem_Ico.mp (Finset.mem_inter.mp ht).2
        have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht_out).1).1
        have hb0 := he_bounds ⟨0, by omega⟩
        rcases Finset.mem_union.mp htS with hL | hR
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hL
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          have hj_ge := h_min0 j hj
          have hj_eq0 : j = e ⟨0, by omega⟩ := by
            by_contra hne
            have hj_gt : e ⟨0, by omega⟩ < j := by omega
            obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
            have hr_pos : (⟨0, by omega⟩ : Fin d) < r := by
              change 0 < r.1
              by_contra h0; have : r = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
              rw [this] at hr_eq; omega
            have hg := he_gap ⟨0, by omega⟩ r hr_pos
            omega
          exact Finset.mem_singleton.mpr (by omega)
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hR
          have hbj := hIu_bounds j hj
          have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
          have hj_ge := h_min0 j hj
          omega
      exact (Finset.card_le_card hsub).trans (by simp)
    by_cases hca2 : 2 ≤ c_a
    · -- Case 2 ≤ c_a
      have hJ0_ge : d + 1 ≤ J₀.card := by
        have hb0 := he_bounds ⟨0, by omega⟩
        dsimp only [J₀]; rw [Nat.card_Ico]; omega
      have hN_inter_J0 : (N_out ∩ J₀).card ≤ 2 + C₀.card := by
        have hsub : N_out ∩ J₀ ⊆ (N_M ∩ J₀) ∪ ((N_S ∩ J₀) ∪ (N_C0 ∩ J₀)) := fun t ht => by
          have ht_out := (Finset.mem_inter.mp ht).1
          have htJ := (Finset.mem_inter.mp ht).2
          by_cases htM : t ∈ N_M
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨htM, htJ⟩)
          · by_cases htS : t ∈ N_S
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨htS, htJ⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ht_out, htM⟩, htS⟩, htJ⟩))
        have hc := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (N_M ∩ J₀) ((N_S ∩ J₀) ∪ (N_C0 ∩ J₀))
        have hu2 := Finset.card_union_le (N_S ∩ J₀) (N_C0 ∩ J₀)
        have hC0_inter : (N_C0 ∩ J₀).card ≤ C₀.card :=
          (Finset.card_le_card Finset.inter_subset_left).trans hNC0_le
        omega
      have hGaps_ge : J₀.card + (N_out \ J₀).card ≤ Gaps.card := by
        have hdisj : Disjoint J₀ (N_out \ J₀) := disjoint_sdiff_self_right
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card (Finset.union_subset ?_ (Finset.sdiff_subset.trans hN_out_sub))
        exact Finset.subset_union_left
      have hN_out_J0_split : (N_out \ J₀).card + (N_out ∩ J₀).card = N_out.card :=
        Finset.card_sdiff_add_card_inter N_out J₀
      have hL_lb : d * d + 6 * d ≤ L + c_a + C₀.card := by omega
      have h_mul_c : c_a - 2 ≤ (c_a - 2) * C₀.card := Nat.le_mul_of_pos_right (c_a - 2) hC0_pos
      have h_ca_split : C₀.card + (c_a - 2) * C₀.card = (c_a - 1) * C₀.card := by
        conv_rhs => rw [show c_a - 1 = (c_a - 2) + 1 by omega]
        ring
      dsimp only [S] at hS_ub_ca
      omega
    · -- Case c_a = 1
      have hca1 : c_a = 1 := by omega
      have hGaps_ge_Nout : N_out.card ≤ Gaps.card := Finset.card_le_card hN_out_sub
      have hS_lb_1 : d * d + 2 * d ≤ S.card := by
        dsimp only [S]; omega
      -- Bound N_M.card
      have hNM_eq_M_filter : N_M.card ≤ (I_u.filter fun j => G.Adj a (p.getVert (j - 1))).card := by
        refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
        · intro t ht
          have ht_out := (Finset.mem_filter.mp ht).1
          have htM := (Finset.mem_filter.mp ht).2
          have ht_N := (Finset.mem_sdiff.mp ht_out).1
          have hat : G.Adj a (p.getVert t) := (Finset.mem_filter.mp ht_N).2
          have ht_lt : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht_N).1
          rcases Finset.mem_union.mp htM with hL | hR
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hL
            have hbj := hIu_bounds j hj
            have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
            have ht1_eq : t + 1 = j := by omega
            have ht1_I : t + 1 ∈ I_u := ht1_eq.symm ▸ hj
            refine Finset.mem_filter.mpr ⟨ht1_I, ?_⟩
            simpa using hat
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hR
            have hbj := hIu_bounds j hj
            have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
            obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp (h_e_surj ▸ hj)
            exfalso
            have hbad := hN_no_block r 1 (by omega) (by omega) (by omega)
            rw [hr_eq, show j + 1 = t by omega] at hbad
            exact hbad hat
        · intro t₁ _ t₂ _ heq; dsimp only at heq; omega
      by_cases hNM2 : 2 ≤ N_M.card
      · -- Subcase 2 ≤ N_M.card: use E x := {a} for x = p.getVert j with ¬ G.Adj x a ∧ G.Adj a (p.getVert (j - 1))
        let E : α → Finset α := fun x =>
          if ¬ G.Adj x a ∧ ∃ j ∈ I_u, p.getVert j = x ∧ G.Adj a (p.getVert (j - 1))
          then {a} else ∅
        have hE_sub : ∀ x ∈ A_u, E x ⊆ secondNeighbors G x := fun x hx => by
          dsimp only [E]
          split_ifs with hc
          · intro z hz
            rw [Finset.mem_singleton.mp hz]
            obtain ⟨j, hj, hj_eq, haj⟩ := hc.2
            have hbj := hIu_bounds j hj
            have hne : a ≠ x := fun heq => by
              have hinj := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)
                ((Walk.getVert_zero p).trans (heq.trans hj_eq.symm))
              omega
            have hadj : G.Adj x (p.getVert (j - 1)) := by
              have h1 := p.adj_getVert_succ (i := j - 1) (by omega)
              rw [show j - 1 + 1 = j by omega] at h1
              exact hj_eq ▸ h1.symm
            exact mem_secondNeighbors.mpr ⟨hne, hc.1, p.getVert (j - 1), hadj, haj.symm⟩
          · exact Finset.empty_subset _
        have hE_disj_A : ∀ x ∈ A_u, Disjoint (E x) A_u := fun x _ => by
          rw [Finset.disjoint_left]; intro z hz hzA
          dsimp only [E] at hz
          split_ifs at hz with hc
          · rw [Finset.mem_singleton.mp hz] at hzA
            obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hzA
            have hbj := hIu_bounds j hj
            have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
            omega
          · exact Finset.notMem_empty z hz
        have hE_disj_M : ∀ x ∈ A_u, Disjoint (E x) M_u := fun x _ => by
          rw [Finset.disjoint_left]; intro z hz hzM
          dsimp only [E] at hz
          split_ifs at hz with hc
          · exact ha_nMu (Finset.mem_singleton.mp hz ▸ hzM)
          · exact Finset.notMem_empty z hz
        have hE_disj_S : ∀ x ∈ A_u, Disjoint (E x) S := fun x _ => by
          rw [Finset.disjoint_left]; intro z hz hzS
          dsimp only [E] at hz
          split_ifs at hz with hc
          · rw [Finset.mem_singleton.mp hz] at hzS
            have h2 := dist_eq_two_of_mem_secondNeighbors hG ha_N2
            have h3 := mem_distLayer.mp hzS
            omega
          · exact Finset.notMem_empty z hz
        have hL3_ub_E := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hIu_sub
          (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
          (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
          (S := S) (C₀ := C₀) (z₀ := a)
          (fun z hz _ => hS_seeds_sub hz) hS_disj_A hS_disj_M hS_nadj_A hC0_sub hC0_adj hcov
          (Or.inr hc_pos) hE_sub hE_disj_A hE_disj_M hE_disj_S
        dsimp only at hL3_ub_E
        have hE_sum_ge1 : 1 ≤ ∑ x ∈ A_u, (E x).card := by
          let J_M := I_u.filter fun j => G.Adj a (p.getVert (j - 1))
          have hJM_ge2 : 2 ≤ J_M.card := by dsimp only [J_M]; omega
          let J_M_good := J_M.filter fun j => ¬ G.Adj (p.getVert j) a
          have hJM_bad_le1 : (J_M \ J_M_good).card ≤ 1 := by
            have hsub : J_M \ J_M_good ⊆ I_u.filter fun j => G.Adj a (p.getVert j) := by
              intro j hj
              have hf := Finset.mem_sdiff.mp hj
              have hj_M := (Finset.mem_filter.mp hf.1).1
              have hnot := hf.2
              refine Finset.mem_filter.mpr ⟨hj_M, ?_⟩
              by_contra hna
              exact hnot (Finset.mem_filter.mpr ⟨hf.1, fun ha => hna ha.symm⟩)
            exact (Finset.card_le_card hsub).trans (by omega)
          have hJM_sp := Finset.card_sdiff_add_card_eq_card
            (Finset.filter_subset (fun j => ¬ G.Adj (p.getVert j) a) J_M)
          change (J_M \ J_M_good).card + J_M_good.card = J_M.card at hJM_sp
          obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < J_M_good.card)
          have hf1 := Finset.mem_filter.mp hj₁
          have hf1_M := Finset.mem_filter.mp hf1.1
          have hx1_A : p.getVert j₁ ∈ A_u := Finset.mem_image.mpr ⟨j₁, hf1_M.1, rfl⟩
          have hE_x1 : (E (p.getVert j₁)).card = 1 := by
            dsimp only [E]
            have hcnd : ¬ G.Adj (p.getVert j₁) a ∧
                ∃ j ∈ I_u, p.getVert j = p.getVert j₁ ∧ G.Adj a (p.getVert (j - 1)) :=
              ⟨hf1.2, j₁, hf1_M.1, rfl, hf1_M.2⟩
            simp [hcnd]
          calc 1 = (E (p.getVert j₁)).card := hE_x1.symm
            _ ≤ ∑ x ∈ A_u, (E x).card :=
              Finset.single_le_sum (f := fun x => (E x).card) (fun _ _ => Nat.zero_le _) hx1_A
        dsimp only [A_u] at hE_sum_ge1
        have hc_eq' : ((Finset.image (fun i => p.getVert i) I_u).filter fun x => G.Adj x a).card = c_a :=
          hca_eq.symm
        rw [hc_eq', hIu_card, hca1] at hL3_ub_E
        have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + 2 * d := by
          dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
        omega
      · -- Subcase N_M.card ≤ 1
        have hNM_le1 : N_M.card ≤ 1 := by omega
        -- Prove C₀.card ≤ d using secondNeighbors G x₀ ≤ 2*d + 1
        have hC0_le_d : C₀.card ≤ d :=
          nearTight_C0_card_le_d G hG hσ hp hlen hσ_eq hIu_card
            (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
            (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
            (fun z hz => hS_seeds_sub hz) hS_disj_A hS_disj_M hS_nadj_A
            hC0_sub hC0_adj (by omega)
        -- Hence d - 1 ≤ N_S.card
        have hNS_ge : d - 1 ≤ N_S.card := by omega
        have hGaps_2d1 : 2 * d + 1 ≤ Gaps.card :=
          nearTight_subcase_NM_le1 G hp hlen hd3 (fun i hi => by have := hIu_bounds i hi; omega) e
            h_e_surj he_mem he_bounds he_gap N_out
            (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1)
            (fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2)
            (fun h0 => h0_nN (Finset.mem_sdiff.mp h0).1)
            hN_no_block (by omega) hN_out_sub hNM_le1 hNS_ge hNM_J0 hNS_J0
        have hS_ge_2d1 : d * d + 2 * d + 1 ≤ S.card := by
          dsimp only [S]; omega
        omega
  · -- Branch: a ∉ secondNeighbors G u
    have hca_zero : (I_u.filter fun i => G.Adj a (p.getVert i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hai
      have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
      have hne : a ≠ u := fun heq => hu_nmem (heq ▸ p.start_mem_support)
      have hnadj : ¬ G.Adj u a := fun hua => by
        have haP : a ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨hua, p.start_mem_support⟩
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (hAu_eq_P ▸ haP)
        have hbj := hIu_bounds j hj
        have := getVert_inj_of_isPath hp (by omega) (Nat.zero_le _) (heq.trans (Walk.getVert_zero p).symm)
        omega
      exact ha_N2 (mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert i, hui, hai.symm⟩)
    have hL_ge := longestPath_length_ge_of_clique_attach hG hmax hp hlen hw₀ hcl hIu_sub
      (by omega) (fun i hi => by
        have hP := (Finset.mem_filter.mp hi).2
        exact hPu_eq_A ▸ hP)
      (fun i hi j hj hij => hIu_sep_full i hi j hj hij) ha_deg
    dsimp only at hL_ge
    rw [hca_zero, add_zero, hIu_card] at hL_ge
    have hS_lb : d * d + 2 * d + 1 ≤ S.card := by
      dsimp only [S, H, σ] at hL_ge hH_card hσ_eq ⊢
      rw [hH_card, hσ_eq] at hL_ge
      have h_mul : d * (d + 2) = d * d + 2 * d := by ring
      omega
    rcases (secondNeighbors G u \ M_u).eq_empty_or_nonempty with h_empty | ⟨z₀, hz₀⟩
    · have hN2_sub : secondNeighbors G u ⊆ insert u M_u := fun z hz => by
        by_contra hnm
        have hzM : z ∉ M_u := fun hm => hnm (Finset.mem_insert_of_mem hm)
        exact Finset.notMem_empty z (h_empty ▸ Finset.mem_sdiff.mpr ⟨hz, hzM⟩)
      have hL3_ub := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hIu_sub
        (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
        (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
        (S := S) (C₀ := ∅) (z₀ := u)
        (hS_seeds_sub_of u hN2_sub) hS_disj_A hS_disj_M hS_nadj_A
        (Finset.empty_subset _) (fun z hz => False.elim (Finset.notMem_empty z hz))
        (fun z hz => by
          have hzS := (Finset.mem_sdiff.mp hz).1
          obtain ⟨y, hyN2, hyz⟩ := dist_three_pred_in_secondNeighbors G hG (mem_distLayer.mp hzS)
          rcases Finset.mem_insert.mp (hN2_sub hyN2) with rfl | hyM
          · exact False.elim ((mem_secondNeighbors.mp hyN2).1 rfl)
          · exact ⟨y, hyM, hyz⟩)
        (Or.inl rfl) (E := fun _ => ∅)
        (fun _ _ => Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
        (fun _ _ => Finset.disjoint_empty_left _) (fun _ _ => Finset.disjoint_empty_left _)
      dsimp only at hL3_ub
      simp only [Finset.card_empty, mul_zero, add_zero, Finset.sum_const_zero] at hL3_ub
      rw [hIu_card] at hL3_ub
      have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + 2 * d := by
        dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
      omega
    · have hz₀_N2 := (Finset.mem_sdiff.mp hz₀).1
      have hz₀_nMu := (Finset.mem_sdiff.mp hz₀).2
      have hN2_sub : secondNeighbors G u ⊆ insert z₀ M_u := fun z hz => by
        by_cases hzz : z = z₀
        · exact Finset.mem_insert.mpr (Or.inl hzz)
        · by_cases hzM : z ∈ M_u
          · exact Finset.mem_insert_of_mem hzM
          · exfalso
            have hsub : ({z₀, z} : Finset α) ⊆ secondNeighbors G u \ M_u := fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hz₀
              · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_sdiff.mpr ⟨hz, hzM⟩
            have hc := (Finset.card_le_card hsub).trans hdiff_le1
            rw [Finset.card_pair (Ne.symm hzz)] at hc; omega
      let C₀ : Finset α := (S \ S_seeds).filter fun z => G.Adj z₀ z
      have hC0_sub : C₀ ⊆ S \ S_seeds := Finset.filter_subset _ _
      have hC0_adj : ∀ z ∈ C₀, G.Adj z₀ z := fun z hz => (Finset.mem_filter.mp hz).2
      have hcov : ∀ z ∈ S \ (S_seeds ∪ C₀), ∃ y ∈ M_u, G.Adj y z := fun z hz => by
        have hzS := (Finset.mem_sdiff.mp hz).1
        have hz_nU := (Finset.mem_sdiff.mp hz).2
        obtain ⟨y, hyN2, hyz⟩ := dist_three_pred_in_secondNeighbors G hG (mem_distLayer.mp hzS)
        rcases Finset.mem_insert.mp (hN2_sub hyN2) with rfl | hyM
        · exact absurd (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzS, fun hs => hz_nU (Finset.mem_union_left _ hs)⟩, hyz⟩)) hz_nU
        · exact ⟨y, hyM, hyz⟩
      obtain ⟨x_any, hx_any, hz₀_xany⟩ := hz0_adj_Au z₀ hz₀_N2
      have hc_pos : 1 ≤ (A_u.filter fun x => G.Adj x z₀).card :=
        Finset.card_pos.mpr ⟨x_any, Finset.mem_filter.mpr ⟨hx_any, hz₀_xany⟩⟩
      have hL3_ub := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hIu_sub
        (fun i hi => by have := hIu_bounds i hi; omega) hIu_sep
        (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
        (S := S) (C₀ := C₀) (z₀ := z₀)
        (hS_seeds_sub_of z₀ hN2_sub) hS_disj_A hS_disj_M hS_nadj_A hC0_sub hC0_adj hcov
        (Or.inr hc_pos) (E := fun _ => ∅)
        (fun _ _ => Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
        (fun _ _ => Finset.disjoint_empty_left _) (fun _ _ => Finset.disjoint_empty_left _)
      dsimp only at hL3_ub
      simp only [Finset.card_empty, Finset.sum_const_zero, add_zero] at hL3_ub
      rw [hIu_card] at hL3_ub
      have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + 2 * d := by
        dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
      omega

private lemma nearTight_case_attach_eq_d [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hA3 : 3 ≤ (attachSet G p (complComp G p w₀)).card)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3)
    (hA_eq : (attachSet G p (complComp G p w₀)).card = (secondSmallestDegree G - 1) / 2) :
    False := by
  by_cases ha_deg : secondSmallestDegree G ≤ G.degree a
  · exact nearTight_case_attach_eq_d_of_deg_a G hG h2c hσ hσ5 hmax hp hlen hw₀ ha_deg hA3 hH_eq hA_eq
  · have hlt1 := card_degree_lt_sigma_le_one G
    have hab : a ≠ b := by
      intro heq; subst heq
      obtain ⟨q⟩ := hG.preconnected w₀ a
      obtain ⟨v, hv, x, hx_supp, hvx⟩ := exists_outside_adj_path_aux p q hw₀ p.start_mem_support
      have hp0 : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons _ q' =>
            exfalso
            have := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at this
            exact this.1 q'.end_mem_support
      obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hi0 : i = 0 := by omega
      subst hi0; rw [Walk.getVert_zero] at hi_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv (hi_eq ▸ hvx)
    have hb_deg : secondSmallestDegree G ≤ G.degree b := by
      by_contra hnb
      have hsub : ({a, b} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hc := (Finset.card_le_card hsub).trans hlt1
      rw [Finset.card_pair hab] at hc; omega
    have hw₀_rev : w₀ ∉ p.reverse.support := by simpa using hw₀
    have hA3_rev : 3 ≤ (attachSet G p.reverse (complComp G p.reverse w₀)).card := by
      rw [attachSet_reverse_eq]; exact hA3
    have hH_rev : 2 * (complComp G p.reverse w₀).card = secondSmallestDegree G + 3 := by
      rw [complComp_reverse_eq]; exact hH_eq
    have hA_rev : (attachSet G p.reverse (complComp G p.reverse w₀)).card =
        (secondSmallestDegree G - 1) / 2 := by
      rw [attachSet_reverse_eq]; exact hA_eq
    exact nearTight_case_attach_eq_d_of_deg_a G hG h2c hσ hσ5 hmax hp.reverse (by simp [hlen])
      hw₀_rev hb_deg hA3_rev hH_rev hA_rev

private lemma nearTight_case_attach_eq_d_add_one_of_deg_a [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3)
    (hA_eq : (attachSet G p (complComp G p w₀)).card = (secondSmallestDegree G - 1) / 2 + 1) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let d := (σ - 1) / 2
  have hσ_eq : σ = 2 * d + 1 := by dsimp only [d, σ] at *; omega
  have hd2 : 2 ≤ d := by dsimp only [d, σ] at *; omega
  let H := complComp G p w₀
  have hH_card : H.card = d + 2 := by dsimp only [H, d, σ] at *; omega
  obtain ⟨hHh_prop, hcl⟩ := nearTight_highDeg_degP_eq_d G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  obtain ⟨_, hpriv_sep⟩ := nearTight_attach_and_priv_bounds G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_sub : H_high ⊆ H := Finset.filter_subset _ _
  have hHh_split : (H \ H_high).card + H_high.card = H.card :=
    Finset.card_sdiff_add_card_eq_card hHh_sub
  obtain ⟨u, hu_Hh⟩ := Finset.card_pos.mp (by omega : 0 < H_high.card)
  have huH : u ∈ H := (Finset.mem_filter.mp hu_Hh).1
  have hu_deg : σ ≤ G.degree u := (Finset.mem_filter.mp hu_Hh).2
  have hu_nmem : u ∉ p.support := complComp_disjoint_support huH
  obtain ⟨huP, _, hudeg_eq, hu_univ⟩ := hHh_prop u huH hu_deg
  have hIu_sep_full := (hpriv_sep u huH hu_deg).2
  let I_u := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ pathNbrs G p u
  have hIu_sub : I_u ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hIu_card : I_u.card = d := by
    rw [← show (pathNbrs G p u).card = d from huP]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_pathNbrs.mp hx).2
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
  have hPu_sub_A : pathNbrs G p u ⊆ attachSet G p H := fun x hx =>
    mem_attachSet.mpr ⟨(mem_pathNbrs.mp hx).2, u, huH, (mem_pathNbrs.mp hx).1⟩
  have hdiff_card1 : (attachSet G p H \ pathNbrs G p u).card = 1 := by
    have hsp := Finset.card_sdiff_add_card_eq_card hPu_sub_A
    dsimp only [H, d] at *; omega
  obtain ⟨x_u, hx_u⟩ := Finset.card_pos.mp (by omega : 0 < (attachSet G p H \ pathNbrs G p u).card)
  have hx_u_att : x_u ∈ attachSet G p H := (Finset.mem_sdiff.mp hx_u).1
  have hx_u_nP : x_u ∉ pathNbrs G p u := (Finset.mem_sdiff.mp hx_u).2
  obtain ⟨hx_u_supp, w, hwH, hwx⟩ := mem_attachSet.mp hx_u_att
  have hnadj_ux : ¬ G.Adj u x_u := fun hux =>
    hx_u_nP (mem_pathNbrs.mpr ⟨hux, hx_u_supp⟩)
  have hx_ne_u : x_u ≠ u := fun heq => hu_nmem (heq ▸ hx_u_supp)
  have hwu : w ≠ u := fun heq => hnadj_ux (heq ▸ hwx)
  have huw : G.Adj u w := hu_univ w hwH hwu
  have hA_sub_ins : attachSet G p H ⊆ insert x_u (pathNbrs G p u) := fun z hz => by
    by_contra hnm
    have hznx : z ≠ x_u := fun heq => hnm (Finset.mem_insert.mpr (Or.inl heq))
    have hznP : z ∉ pathNbrs G p u := fun hpz => hnm (Finset.mem_insert_of_mem hpz)
    have hsub : ({x_u, z} : Finset α) ⊆ attachSet G p H \ pathNbrs G p u := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx_u
      · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_sdiff.mpr ⟨hz, hznP⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hznx.symm] at hc; omega
  obtain ⟨i_x, hix_eq, hix_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_u_supp
  have hix_nIu : i_x ∉ I_u := fun hi => hx_u_nP (hix_eq ▸ (Finset.mem_filter.mp hi).2)
  let I_A := insert i_x I_u
  have hIA_sub : I_A ⊆ Finset.range (L + 1) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (by omega), hIu_sub⟩
  have hIA_card : I_A.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hix_nIu, hIu_card]
  have hIA_att : ∀ i ∈ I_A, p.getVert i ∈ attachSet G p H := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hix_eq ▸ hx_u_att
    · exact hPu_sub_A (Finset.mem_filter.mp hi').2
  have hIA_bounds : ∀ i ∈ I_A, H.card ≤ i ∧ i + H.card ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hIA_sub hi); omega
    obtain ⟨_, v, hvH, hvi⟩ := mem_attachSet.mp (hIA_att i hi)
    obtain ⟨v', _, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl hvH
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hvi
    dsimp only [H] at *; omega
  have hIA_sep : ∀ i ∈ I_A, ∀ j ∈ I_A, i < j → H.card + 1 ≤ j - i := fun i hi j hj hij => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · omega
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl hwH huH hwu
        have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
          complComp_disjoint_support (hq_supp z hz)
        have hbj := Finset.mem_range.mp (hIu_sub hj')
        have huj := (mem_pathNbrs.mp (Finset.mem_filter.mp hj').2).1
        have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj
          hij (by omega) (hix_eq.symm ▸ hwx) huj
        omega
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl huH hwH hwu.symm
        have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
          complComp_disjoint_support (hq_supp z hz)
        have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi').2).1
        have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj
          hij (by omega) hui (hix_eq.symm ▸ hwx)
        omega
      · exact hIu_sep_full i hi' j hj' hij
  have hIA_sep5 : ∀ i ∈ I_A, ∀ j ∈ I_A, i < j → i + 5 ≤ j := fun i hi j hj hij => by
    have := hIA_sep i hi j hj hij; omega
  have hIu_sep5 : ∀ i ∈ I_u, ∀ j ∈ I_u, i < j → i + 5 ≤ j := fun i hi j hj hij =>
    hIA_sep5 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
  let A_u := I_u.image fun i => p.getVert i
  have hAu_eq_P : A_u = pathNbrs G p u := by
    ext x; simp only [A_u, Finset.mem_image, I_u, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_pathNbrs.mp hx).2
      exact ⟨i, ⟨by omega, hi_eq ▸ hx⟩, hi_eq⟩
  obtain ⟨hMu_sub, hMu_card⟩ := branch1_predSucc_sub_N2_and_card hmax hp hlen hu_nmem
    (fun i hi => by have := hIA_bounds i (Finset.mem_insert_of_mem hi); omega) hIu_sep5
    (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
  let M_u := (I_u.image fun i => p.getVert (i - 1)) ∪ (I_u.image fun i => p.getVert (i + 1))
  have hx_N2 : x_u ∈ secondNeighbors G u :=
    mem_secondNeighbors.mpr ⟨hx_ne_u, hnadj_ux, w, huw, hwx⟩
  have hx_nMu : x_u ∉ M_u := fun hm => by
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
      have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans hix_eq.symm)
      rcases lt_or_gt_of_ne (fun h : i_x = j => hix_nIu (h ▸ hj)) with hlt | hgt
      · have := hIA_sep5 i_x (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hlt; omega
      · have := hIA_sep5 j (Finset.mem_insert_of_mem hj) i_x (Finset.mem_insert_self _ _) hgt; omega
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
      have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
      have hinj := getVert_inj_of_isPath hp (by omega) (by omega) (heq.trans hix_eq.symm)
      rcases lt_or_gt_of_ne (fun h : i_x = j => hix_nIu (h ▸ hj)) with hlt | hgt
      · have := hIA_sep5 i_x (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hlt; omega
      · have := hIA_sep5 j (Finset.mem_insert_of_mem hj) i_x (Finset.mem_insert_self _ _) hgt; omega
  have hN2_le_sig := card_secondNeighbors_le_sigma G hG hσ u
  have hN2_eq : secondNeighbors G u = insert x_u M_u := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx_N2, hMu_sub⟩) ?_).symm
    rw [Finset.card_insert_of_notMem hx_nMu, hMu_card, hIu_card]
    dsimp only [σ] at hσ_eq hN2_le_sig; omega
  have hN2_ge_sig_sub : secondSmallestDegree G - 1 ≤ (secondNeighbors G u).card := by
    have hc := Finset.card_le_card hMu_sub
    dsimp only [σ] at hσ_eq; omega
  have hecc_u : ∀ z : α, G.dist u z ≤ 4 :=
    ecc_le_four_of_card_secondNeighbors_ge_sigma_sub_one G hG hσ h2c hN2_ge_sig_sub
  have huniv_ball := univ_eq_ball4_union_distLayer3 G hG hecc_u
  have hN2_N4_le := card_secondNeighbors_add_fourthNeighbors_le_sigma G hG hσ u
  have hL4_eq : distLayer G u 4 = fourthNeighbors G u := by
    ext z; simp [mem_distLayer, mem_fourthNeighbors]
  have hdisj_Hp : Disjoint H p.support.toFinset := by
    rw [Finset.disjoint_left]; intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hcard_tot := Finset.card_le_univ (H ∪ p.support.toFinset)
  rw [Finset.card_union_of_disjoint hdisj_Hp, List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support, hlen] at hcard_tot
  let S := distLayer G u 3
  have hL_le_L3 : L ≤ 3 * d + S.card := by
    rw [hL4_eq] at huniv_ball
    have hcN2 : (secondNeighbors G u).card = 2 * d + 1 := by
      rw [hN2_eq, Finset.card_insert_of_notMem hx_nMu, hMu_card, hIu_card]
    dsimp only [S, σ] at hσ_eq hN2_N4_le ⊢
    rw [hudeg_eq, hσ_eq, hcN2] at huniv_ball
    rw [hσ_eq, hcN2] at hN2_N4_le
    dsimp only [H] at hcard_tot
    rw [hH_card] at hcard_tot
    omega
  -- Longest path lower bound on I_A
  have ha_nN2 : a ∉ secondNeighbors G u := by
    rw [hN2_eq]
    intro ha_ins
    rcases Finset.mem_insert.mp ha_ins with hax | haM
    · have hbx := hIA_bounds i_x (Finset.mem_insert_self _ _)
      have := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)
        ((Walk.getVert_zero p).trans (hax.trans hix_eq.symm))
      omega
    · rcases Finset.mem_union.mp haM with ha1 | ha2
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha1
        have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
        have := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)
          ((Walk.getVert_zero p).trans heq.symm)
        omega
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp ha2
        have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
        have := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)
          ((Walk.getVert_zero p).trans heq.symm)
        omega
  have ha_nadj_Iu : ∀ i ∈ I_u, ¬ G.Adj a (p.getVert i) := fun i hi hai => by
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
    have hne : a ≠ u := fun heq => hu_nmem (heq ▸ p.start_mem_support)
    have hnadj : ¬ G.Adj u a := fun hua => by
      have haP : a ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨hua, p.start_mem_support⟩
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (hAu_eq_P ▸ haP)
      have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
      have := getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)
        ((Walk.getVert_zero p).trans heq.symm)
      omega
    exact ha_nN2 (mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert i, hui, hai.symm⟩)
  have hcA_le1 : (I_A.filter fun i => G.Adj a (p.getVert i)).card ≤ 1 := by
    have hsub : I_A.filter (fun i => G.Adj a (p.getVert i)) ⊆ {i_x} := fun i hi => by
      have hf := Finset.mem_filter.mp hi
      rcases Finset.mem_insert.mp hf.1 with rfl | hi'
      · exact Finset.mem_singleton.mpr rfl
      · exact absurd hf.2 (ha_nadj_Iu i hi')
    exact (Finset.card_le_card hsub).trans (by simp)
  have hL_ge := longestPath_length_ge_of_clique_attach hG hmax hp hlen hw₀ hcl hIA_sub
    (by omega) hIA_att hIA_sep ha_deg
  dsimp only at hL_ge
  rw [hIA_card] at hL_ge
  have hS_lb : d * d + 3 * d + 3 ≤ S.card := by
    dsimp only [H, σ] at hL_ge hH_card hσ_eq
    rw [hH_card, hσ_eq] at hL_ge
    have h_mul : (d + 1) * (d + 2) = d * d + 3 * d + 2 := by ring
    omega
  -- Verify S_seeds ⊆ S, Disjoint S A_u, Disjoint S M_u, and no A_u-S edges
  let S_seeds := (I_u.image fun i => p.getVert (i - 2)) ∪ (I_u.image fun i => p.getVert (i + 2))
  have hS_disj_A : Disjoint S A_u := by
    rw [Finset.disjoint_left]; intro z hzS hzA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h1 : G.dist u (p.getVert i) ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hui .nil)
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_disj_M : Disjoint S M_u := by
    rw [Finset.disjoint_left]; intro z hzS hzM
    have h2 := dist_eq_two_of_mem_secondNeighbors hG (hMu_sub hzM)
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_nadj_A : ∀ i ∈ I_u, ∀ z ∈ S, ¬ G.Adj (p.getVert i) z := fun i hi z hzS hxz => by
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have h2 : G.dist u z ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons hxz .nil))
    have h3 := mem_distLayer.mp hzS
    omega
  have hS_seeds_sub : S_seeds ⊆ S := fun z hz => by
    have hdist_le3 : G.dist u z ≤ 3 := by
      have h_via : ∀ i ∈ I_u, ∀ t : ℕ, t ≤ L → (t = i - 2 ∨ t = i + 2) →
          G.dist u (p.getVert t) ≤ 3 := fun i hi t ht hcase => by
        have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
        have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
        rcases hcase with rfl | rfl
        · have h1 := p.adj_getVert_succ (i := i - 2) (by omega)
          have h2 := p.adj_getVert_succ (i := i - 1) (by omega)
          rw [show i - 2 + 1 = i - 1 by omega] at h1
          rw [show i - 1 + 1 = i by omega] at h2
          simpa using SimpleGraph.dist_le
            (Walk.cons hui (Walk.cons h2.symm (Walk.cons h1.symm .nil)))
        · have h1 := p.adj_getVert_succ (i := i) (by omega)
          have h2 := p.adj_getVert_succ (i := i + 1) (by omega)
          rw [show i + 1 + 1 = i + 2 by omega] at h2
          simpa using SimpleGraph.dist_le (Walk.cons hui (Walk.cons h1 (Walk.cons h2 .nil)))
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
        exact h_via i hi (i - 2) (by omega) (Or.inl rfl)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
        exact h_via i hi (i + 2) (by omega) (Or.inr rfl)
    have hne_u : z ≠ u := by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
        exact fun heq => hu_nmem (heq ▸ Walk.getVert_mem_support p _)
    have hsupp_z : z ∈ p.support := by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1; exact Walk.getVert_mem_support p _
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2; exact Walk.getVert_mem_support p _
    have hnadj_u : ¬ G.Adj u z := fun huz => by
      have hz_P : z ∈ pathNbrs G p u := mem_pathNbrs.mpr ⟨huz, hsupp_z⟩
      obtain ⟨j, hj, hj_eq⟩ : ∃ j ∈ I_u, p.getVert j = z := by
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hsupp_z
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_eq ▸ hz_P⟩, hj_eq⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
        have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
        have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
        have := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
        have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
        have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
        have := getVert_inj_of_isPath hp (by omega) (by omega) hj_eq
        by_cases hne : i = j
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
    have hnot_N2 : z ∉ secondNeighbors G u := fun hzN2 => by
      rw [hN2_eq] at hzN2
      rcases Finset.mem_insert.mp hzN2 with hzx | hzM
      · have hbx := hIA_bounds i_x (Finset.mem_insert_self _ _)
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
          have := getVert_inj_of_isPath hp (by omega) (by omega) (hzx.trans hix_eq.symm)
          rcases lt_or_gt_of_ne (fun h : i_x = i => hix_nIu (h ▸ hi)) with hlt | hgt
          · have := hIA_sep5 i_x (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hlt; omega
          · have := hIA_sep5 i (Finset.mem_insert_of_mem hi) i_x (Finset.mem_insert_self _ _) hgt; omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
          have := getVert_inj_of_isPath hp (by omega) (by omega) (hzx.trans hix_eq.symm)
          rcases lt_or_gt_of_ne (fun h : i_x = i => hix_nIu (h ▸ hi)) with hlt | hgt
          · have := hIA_sep5 i_x (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hlt; omega
          · have := hIA_sep5 i (Finset.mem_insert_of_mem hi) i_x (Finset.mem_insert_self _ _) hgt; omega
      · rcases Finset.mem_union.mp hz with hz1 | hz2 <;> rcases Finset.mem_union.mp hzM with hm1 | hm2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi); have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi); have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm1
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi); have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm2
          have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi); have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq
          by_cases hne : i = j
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
    have hnot_d2 : G.dist u z ≠ 2 := fun hd2 =>
      hnot_N2 (mem_secondNeighbors_of_dist_eq_two' G hG hd2)
    have hnot_d1 : G.dist u z ≠ 1 := fun hd1 => by
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
      have hq1 : q.length = 1 := hq.trans hd1
      rcases q with _ | ⟨huz, q'⟩
      · simp at hq1
      · have hq0 : q'.length = 0 := by simpa using hq1
        rcases q' with _ | _
        · exact hnadj_u huz
        · simp at hq0
    have hnot_d0 : G.dist u z ≠ 0 := fun hd0 => hne_u (hG.dist_eq_zero_iff.mp hd0).symm
    exact mem_distLayer.mpr (by omega)
  -- Partition S = S_M ⊔ S_x
  let S_M : Finset α := S_seeds ∪ ((S \ S_seeds).filter fun z => ∃ y ∈ M_u, G.Adj y z)
  let S_x : Finset α := S \ S_M
  have hSM_sub : S_M ⊆ S :=
    Finset.union_subset hS_seeds_sub (Finset.filter_subset _ _ |>.trans Finset.sdiff_subset)
  have hS_split : S_x.card + S_M.card = S.card := Finset.card_sdiff_add_card_eq_card hSM_sub
  -- Upper bound S_M.card ≤ d * d + 2 * d
  have hSM_ub : S_M.card ≤ d * d + 2 * d := by
    have hL3_ub := card_L3_upper_of_attach_cover_extra hG hσ hp hlen hIu_sub
      (fun i hi => by have := hIA_bounds i (Finset.mem_insert_of_mem hi); omega) hIu_sep5
      (fun i hi => (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1)
      (S := S_M) (C₀ := ∅) (z₀ := u)
      (fun z hz _ => Finset.mem_union_left _ hz)
      (Finset.disjoint_of_subset_left hSM_sub hS_disj_A)
      (Finset.disjoint_of_subset_left hSM_sub hS_disj_M)
      (fun i hi z hz => hS_nadj_A i hi z (hSM_sub hz))
      (Finset.empty_subset _) (fun z hz => False.elim (Finset.notMem_empty z hz))
      (fun z hz => by
        have hzSM := (Finset.mem_sdiff.mp hz).1
        have hz_nU := (Finset.mem_sdiff.mp hz).2
        rcases Finset.mem_union.mp hzSM with hzS | hzF
        · exact False.elim (hz_nU (Finset.mem_union_left _ hzS))
        · exact (Finset.mem_filter.mp hzF).2)
      (Or.inl rfl) (E := fun _ => ∅)
      (fun _ _ => Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
      (fun _ _ => Finset.disjoint_empty_left _) (fun _ _ => Finset.disjoint_empty_left _)
    dsimp only at hL3_ub
    simp only [Finset.card_empty, mul_zero, add_zero, Finset.sum_const_zero] at hL3_ub
    rw [hIu_card] at hL3_ub
    have h_mul : d * (secondSmallestDegree G + 1) = d * d + d * d + 2 * d := by
      dsimp only [σ] at hσ_eq; rw [hσ_eq]; ring
    omega
  -- Upper bound S_x.card ≤ d + 1 via secondNeighbors G w
  have hSx_N2w : S_x ⊆ secondNeighbors G w := fun z hz => by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hznM := (Finset.mem_sdiff.mp hz).2
    have hz_nSeeds : z ∉ S_seeds := fun hs => hznM (Finset.mem_union_left _ hs)
    have hz_nMu_adj : ¬ ∃ y ∈ M_u, G.Adj y z := fun hy =>
      hznM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzS, hz_nSeeds⟩, hy⟩))
    obtain ⟨y, hyN2, hyz⟩ := dist_three_pred_in_secondNeighbors G hG (mem_distLayer.mp hzS)
    have hyx : y = x_u := by
      rw [hN2_eq] at hyN2
      rcases Finset.mem_insert.mp hyN2 with rfl | hyM
      · rfl
      · exact False.elim (hz_nMu_adj ⟨y, hyM, hyz⟩)
    rw [hyx] at hyz
    have hdist3 := mem_distLayer.mp hzS
    have hzw : z ≠ w := fun heq => by
      have h1 : G.dist u w ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons huw .nil)
      rw [← heq] at h1; omega
    have hnwz : ¬ G.Adj w z := fun hwz => by
      have h2 : G.dist u z ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons huw (Walk.cons hwz .nil))
      omega
    exact mem_secondNeighbors.mpr ⟨hzw, hnwz, x_u, hwx, hyz⟩
  let g_w : ℕ → ℕ := fun i => if G.Adj w (p.getVert i) then i - 1 else i
  let Q_w := I_u.image fun i => p.getVert (g_w i)
  have hgw_mem : ∀ i ∈ I_u, g_w i ≤ L ∧ (g_w i = i - 1 ∨ g_w i = i) := fun i hi => by
    have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
    dsimp only [g_w]
    by_cases h1 : G.Adj w (p.getVert i)
    · simp only [h1, ↓reduceIte]; exact ⟨by omega, by simp⟩
    · simp only [h1, ↓reduceIte]; exact ⟨by omega, by simp⟩
  have hQw_card : Q_w.card = d := by
    rw [← hIu_card]
    refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq => ?_
    obtain ⟨h1_le, h1_c⟩ := hgw_mem i₁ hi₁
    obtain ⟨h2_le, h2_c⟩ := hgw_mem i₂ hi₂
    have h_eq := getVert_inj_of_isPath hp (h1_le.trans_eq hlen.symm) (h2_le.trans_eq hlen.symm) heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hIu_sep5 i₁ hi₁ i₂ hi₂ hlt
      rcases h1_c with h1 | h1 <;> rcases h2_c with h2 | h2 <;> omega
    · have := hIu_sep5 i₂ hi₂ i₁ hi₁ hgt
      rcases h1_c with h1 | h1 <;> rcases h2_c with h2 | h2 <;> omega
  have hQw_N2w : Q_w ⊆ secondNeighbors G w := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hbi := hIA_bounds i (Finset.mem_insert_of_mem hi)
    have hui := (mem_pathNbrs.mp (Finset.mem_filter.mp hi).2).1
    have hw_nmem : w ∉ p.support := complComp_disjoint_support hwH
    dsimp only [g_w]
    by_cases h1 : G.Adj w (p.getVert i)
    · simp only [h1, ↓reduceIte]
      have hne : p.getVert (i - 1) ≠ w := fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p _)
      have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := fun hw1 => by
        have h_att : p.getVert (i - 1) ∈ attachSet G p H :=
          mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w, hwH, hw1⟩
        rcases Finset.mem_insert.mp (hA_sub_ins h_att) with hxeq | hP
        · have hbx := hIA_bounds i_x (Finset.mem_insert_self _ _)
          have := getVert_inj_of_isPath hp (by omega) (by omega) (hxeq.trans hix_eq.symm)
          rcases lt_or_gt_of_ne (fun h : i_x = i => hix_nIu (h ▸ hi)) with hlt | hgt
          · have := hIA_sep5 i_x (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hlt; omega
          · have := hIA_sep5 i (Finset.mem_insert_of_mem hi) i_x (Finset.mem_insert_self _ _) hgt; omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (hAu_eq_P ▸ hP)
          have hbj := hIA_bounds j (Finset.mem_insert_of_mem hj)
          have := getVert_inj_of_isPath hp (by omega) (by omega) heq.symm
          by_cases hne_ij : i = j
          · omega
          · rcases lt_or_gt_of_ne hne_ij with hlt | hgt <;> [have := hIu_sep5 i hi j hj hlt; have := hIu_sep5 j hj i hi hgt] <;> omega
      have hadj_rev : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have ha := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at ha; exact ha.symm
      exact mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert i, h1, hadj_rev⟩
    · simp only [h1, ↓reduceIte]
      have hne : p.getVert i ≠ w := fun heq => hw_nmem (heq ▸ Walk.getVert_mem_support p _)
      exact mem_secondNeighbors.mpr ⟨hne, h1, u, huw.symm, hui⟩
  have hSx_disj_Qw : Disjoint S_x Q_w := by
    rw [Finset.disjoint_left]; intro z hzSx hzQ
    have hzS := (Finset.mem_sdiff.mp hzSx).1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzQ
    obtain ⟨_, hic⟩ := hgw_mem i hi
    rcases hic with h_eq | h_eq <;> rw [h_eq] at hzS
    · exact Finset.disjoint_left.mp hS_disj_M hzS
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    · exact Finset.disjoint_left.mp hS_disj_A hzS (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hN2w_le := card_secondNeighbors_le_sigma G hG hσ w
  have hc_w := (Finset.card_le_card (Finset.union_subset hSx_N2w hQw_N2w)).trans hN2w_le
  rw [Finset.card_union_of_disjoint hSx_disj_Qw, hQw_card] at hc_w
  dsimp only [σ] at hσ_eq
  omega

private lemma nearTight_case_attach_eq_d_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3)
    (hA_eq : (attachSet G p (complComp G p w₀)).card = (secondSmallestDegree G - 1) / 2 + 1) :
    False := by
  by_cases ha_deg : secondSmallestDegree G ≤ G.degree a
  · exact nearTight_case_attach_eq_d_add_one_of_deg_a G hG h2c hσ hσ5 hmax hp hlen hw₀ ha_deg hH_eq hA_eq
  · have hlt1 := card_degree_lt_sigma_le_one G
    have hab : a ≠ b := by
      intro heq; subst heq
      obtain ⟨q⟩ := hG.preconnected w₀ a
      obtain ⟨v, hv, x, hx_supp, hvx⟩ := exists_outside_adj_path_aux p q hw₀ p.start_mem_support
      have hp0 : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons _ q' =>
            exfalso
            have := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at this
            exact this.1 q'.end_mem_support
      obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hi0 : i = 0 := by omega
      subst hi0; rw [Walk.getVert_zero] at hi_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv (hi_eq ▸ hvx)
    have hb_deg : secondSmallestDegree G ≤ G.degree b := by
      by_contra hnb
      have hsub : ({a, b} : Finset α) ⊆
          Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hc := (Finset.card_le_card hsub).trans hlt1
      rw [Finset.card_pair hab] at hc; omega
    have hw₀_rev : w₀ ∉ p.reverse.support := by simpa using hw₀
    have hH_rev : 2 * (complComp G p.reverse w₀).card = secondSmallestDegree G + 3 := by
      rw [complComp_reverse_eq]; exact hH_eq
    have hA_rev : (attachSet G p.reverse (complComp G p.reverse w₀)).card =
        (secondSmallestDegree G - 1) / 2 + 1 := by
      rw [attachSet_reverse_eq]; exact hA_eq
    exact nearTight_case_attach_eq_d_add_one_of_deg_a G hG h2c hσ hσ5 hmax hp.reverse (by simp [hlen])
      hw₀_rev hb_deg hH_rev hA_rev

/-- **No Near-Tight Branch 1 Components (`σ ≥ 5`)**:
For any longest path `p` in a `2`-connected WOWII 189 graph with `5 ≤ σ(G)`, no complement
component `H` with `|N_p(H)| ≥ 3` can have `2 * |H| = σ(G) + 3`. -/
theorem not_complComp_two_mul_card_eq_sigma_add_three [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hA3 : 3 ≤ (attachSet G p (complComp G p w₀)).card)
    (hH_eq : 2 * (complComp G p w₀).card = secondSmallestDegree G + 3) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let d := (σ - 1) / 2
  let H := complComp G p w₀
  have hH_card : H.card = d + 2 := by dsimp only [H, d, σ] at *; omega
  obtain ⟨hHh_prop, _⟩ := nearTight_highDeg_degP_eq_d G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  obtain ⟨hA_le, _⟩ := nearTight_attach_and_priv_bounds G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq
  let H_high := H.filter fun z => σ ≤ G.degree z
  have hlow_le1 : (H \ H_high).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans (card_degree_lt_sigma_le_one G)
    intro z hz
    have hm := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, by omega⟩)
  have hHh_split : (H \ H_high).card + H_high.card = H.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  obtain ⟨u, hu_Hh⟩ := Finset.card_pos.mp (by dsimp only [d, σ] at *; omega : 0 < H_high.card)
  have huH : u ∈ H := (Finset.mem_filter.mp hu_Hh).1
  have hu_deg : σ ≤ G.degree u := (Finset.mem_filter.mp hu_Hh).2
  obtain ⟨huP, _, _, _⟩ := hHh_prop u huH hu_deg
  have hPu_sub_A : pathNbrs G p u ⊆ attachSet G p H := fun x hx =>
    mem_attachSet.mpr ⟨(mem_pathNbrs.mp hx).2, u, huH, (mem_pathNbrs.mp hx).1⟩
  have hA_ge : d ≤ (attachSet G p H).card := le_of_eq_of_le huP.symm (Finset.card_le_card hPu_sub_A)
  have hA_cases : (attachSet G p H).card = d ∨ (attachSet G p H).card = d + 1 := by
    dsimp only [H, d, σ] at hA_le hA_ge ⊢; omega
  rcases hA_cases with hAd | hAd1
  · exact nearTight_case_attach_eq_d G hG h2c hσ hσ5 hmax hp hlen hw₀ hA3 hH_eq hAd
  · exact nearTight_case_attach_eq_d_add_one G hG h2c hσ hσ5 hmax hp hlen hw₀ hH_eq hAd1

/-! ## Section 4: Longest-Path Dichotomy with `2 * |H| ≥ σ(G) + 4` -/

/-- **Longest-Path Structural Dichotomy (`σ ≥ 5`, `2 * |H| ≥ σ(G) + 4`)**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 5` and maximum path
length `L`:
1. Either some longest path `p` has only complement components `H` satisfying `3 ≤ |H|`,
   `σ(G) + 4 ≤ 2 * |H|`, and `3 ≤ |N_p(H)|`; or
2. There is a unique low-degree vertex `w` (`G.degree w < σ(G)`, `2 * G.degree w ≤ σ(G)`, all
   other vertices of degree `≥ σ(G)`) such that in **every** path `p` of length `L`, `w` forms
   a singleton component `{w}` of `G - V(p)` (with all neighbors on `p`) and every other
   component `H` satisfies `3 ≤ |H|`, `σ(G) + 4 ≤ 2 * |H|`, and `3 ≤ |N_p(H)|`. -/
theorem longestPath_dichotomy_ge_sigma_add_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = Fintype.card α) :
    ∃ L : ℕ,
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) ∧
      (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L) ∧
      (
        (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L ∧
          (∃ u : α, u ∉ p.support) ∧
          ∀ u : α, u ∉ p.support →
            3 ≤ (complComp G p u).card ∧
            secondSmallestDegree G + 4 ≤ 2 * (complComp G p u).card ∧
            3 ≤ (attachSet G p (complComp G p u)).card)
        ∨
        (∃ w : α,
          G.degree w < secondSmallestDegree G ∧
          2 * G.degree w ≤ secondSmallestDegree G ∧
          (∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v) ∧
          ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L →
            w ∉ p.support ∧
            (∀ z : α, G.Adj w z → z ∈ p.support) ∧
            ∀ u : α, u ∉ p.support → u ≠ w →
              3 ≤ (complComp G p u).card ∧
              secondSmallestDegree G + 4 ≤ 2 * (complComp G p u).card ∧
              3 ≤ (attachSet G p (complComp G p u)).card)
      ) := by
  obtain ⟨L, hmax, hexL, hbranch⟩ :=
    longestPath_dichotomy_of_not_traceable G h h2c hσ (by omega) hnt
  have hupgrade : ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L →
      ∀ u : α, u ∉ p.support →
        secondSmallestDegree G + 2 ≤ 2 * (complComp G p u).card →
        3 ≤ (attachSet G p (complComp G p u)).card →
        secondSmallestDegree G + 4 ≤ 2 * (complComp G p u).card := by
    intro a b p hp hlen u hu hge hA3
    by_contra hlt
    have hcases : 2 * (complComp G p u).card = secondSmallestDegree G + 2 ∨
        2 * (complComp G p u).card = secondSmallestDegree G + 3 := by omega
    rcases hcases with h2 | h3
    · by_cases hσ6 : 6 ≤ secondSmallestDegree G
      · exact not_complComp_two_mul_card_eq_sigma_add_two G h h2c hσ hσ6 hmax hp hlen hu h2
      · omega
    · exact not_complComp_two_mul_card_eq_sigma_add_three G h h2c hσ hσ5 hmax hp hlen hu hA3 h3
  refine ⟨L, hmax, hexL, ?_⟩
  rcases hbranch with ⟨a, b, p, hp, hlen, hexu, hu_prop⟩ | ⟨w, hw_lt, hw_half, hrest, hfor⟩
  · left
    refine ⟨a, b, p, hp, hlen, hexu, fun u hu => ?_⟩
    obtain ⟨h3, h2, hA3⟩ := hu_prop u hu
    exact ⟨h3, hupgrade a b p hp hlen u hu h2 hA3, hA3⟩
  · right
    refine ⟨w, hw_lt, hw_half, hrest, fun a b p hp hlen => ?_⟩
    obtain ⟨hw_nmem, hw_nbr, hu_prop⟩ := hfor a b p hp hlen
    refine ⟨hw_nmem, hw_nbr, fun u hu hne => ?_⟩
    obtain ⟨h3, h2, hA3⟩ := hu_prop u hu hne
    exact ⟨h3, hupgrade a b p hp hlen u hu h2 hA3, hA3⟩

end TightBranch1Elim

end Wowii189



