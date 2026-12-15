module

public import Wowii189.ComplCompDegBound
public import Wowii189.DegTwoElim

/-!
# Universal Complement-Component Edge `N₂` Bounds, Dirac's `(u, v)`-Path Theorem, and Complete `|H| = 5` Elimination at `σ = 5`

Proves three structural components toward full resolution of WOWII Conjecture 189:

1. **Universal `M₁(v) ∪ M₂(v)` & Edge `N₂` Bounds (Section 1)**:
   - `card_M1_union_M2_ge_degP_add_one`: for any `v ∈ H` with `deg_P(v) ≥ 1`,
     `|(N₂(v) ∩ P) \ A| ≥ deg_P(v) + 1`.
   - `card_M1_union_M2_ge_two_degP_sub_priv`: sharpened stride-2 overlap lower bound,
     `2 * deg_P(v) ≤ |(N₂(v) ∩ P) \ A| + (p_priv(v) - 1)`.
   - `card_N2H_add_pathN2_add_N2A_le_sigma`: three-way partition of `N₂(v)` into `H`,
     `(P \ A)`, and `A` bounded by `σ(G)`.
   - `card_N2H_add_degP_add_degP_le_sigma_of_adj`: for any edge `v ~ w` in `H`,
     `|N₂(v) ∩ H| + deg_P(v) + deg_P(w) ≤ σ(G)`.
   - `card_N2H_add_M12_add_sum_priv_le_sigma`: neighbor private-attachment sum bound.
   - `degP_eq_zero_of_tight_N2_and_degP_ge_two`: Stride-2 Collapse Lemma.
2. **Dirac's `(u, v)`-Path Theorem & `2`-Connected `deg_H ≥ σ` Elimination (Section 2)**:
   - `exists_path_between_ge_deg_of_two_conn_plus_edge`: pure graph-theoretic `(u, v)`-path
     lower bound of length `≥ d` when `H + uv` is `2`-connected and `deg_H(z) ≥ d` for `z ≠ u, v`.
   - `not_complComp_of_two_conn_and_degH_ge_sigma`: eliminates any `2`-connected complement
     component `H` with `deg_H(v) ≥ σ(G)` for all `v ∈ H` (all `σ(G) ≥ 3`).
3. **All-`σ` `|H| = σ + 1` Ore Upgrade & Complete `|H| = 5` Elimination at `σ = 5` (Section 3)**:
   - `two_mul_degH_ge_sigma_add_one_of_card_eq_sigma_add_one`: upgrades `2 * deg_H(v) ≥ σ + 1`
     when `|H| = σ + 1` and `deg ≥ σ` on `H` (giving Ore automatically for even `σ ≥ 6`).
   - `not_complComp_of_card_eq_five_of_sigma_eq_five`: eliminates **every** `|H| = 5` component
     when `σ(G) = 5` (including when `H` contains the unique low-degree vertex `w*`).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ComplCompEdgeBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Universal `M₁(v) ∪ M₂(v)` & Edge `N₂` Bounds -/

private noncomputable def attachIndexSet (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (v : α) : Finset ℕ :=
  (Finset.range (p.length + 1)).filter fun i => G.Adj v (p.getVert i)

omit [Fintype α] [DecidableEq α] in
private lemma mem_attachIndexSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} {v : α} {i : ℕ} :
    i ∈ attachIndexSet G p v ↔ i ≤ p.length ∧ G.Adj v (p.getVert i) := by
  simp [attachIndexSet]

private lemma card_attachIndexSet_eq (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (v : α) :
    (attachIndexSet G p v).card = (pathNbrs G p v).card := by
  simpa [attachIndexSet] using card_pathNbrs_eq_filter_index hp v

omit [Fintype α] [DecidableEq α] in
private lemma attachIndexSet_bounds {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {v : α} (hv_nmem : v ∉ p.support) {i : ℕ} (hi : i ∈ attachIndexSet G p v) :
    1 ≤ i ∧ i + 1 ≤ p.length := by
  obtain ⟨hi_le, hvi⟩ := mem_attachIndexSet.mp hi
  have h0 : i ≠ 0 := fun h0 =>
    longestPath_not_adj_start_of_not_mem hmax hp hlen hv_nmem ((h0 ▸ Walk.getVert_zero p) ▸ hvi)
  have hL : i ≠ p.length := fun hL =>
    longestPath_not_adj_end_of_not_mem hmax hp hlen hv_nmem ((hL ▸ Walk.getVert_length p) ▸ hvi)
  omega

private lemma attachIndexSet_M1_M2_subset {G : SimpleGraph α} [DecidableRel G.Adj]
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {v : α} (hv : v ∈ complComp G p w₀) :
    let H := complComp G p w₀
    let A := attachSet G p H
    let P := p.support.toFinset
    let I := attachIndexSet G p v
    let M₁ := I.image fun i => p.getVert (i - 1)
    let M₂ := I.image fun i => p.getVert (i + 1)
    M₁.card = (pathNbrs G p v).card ∧
      M₂.card = (pathNbrs G p v).card ∧
      M₁ ∪ M₂ ⊆ (secondNeighbors G v ∩ P) \ A := by
  classical
  intro H A P I M₁ M₂
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  have hI_bd : ∀ i ∈ I, 1 ≤ i ∧ i + 1 ≤ p.length := fun i hi =>
    attachIndexSet_bounds hmax hp hlen hv_nmem hi
  have hM1_card : M₁.card = (pathNbrs G p v).card := by
    rw [← card_attachIndexSet_eq G hp v]
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hi_b := hI_bd i hi; have hj_b := hI_bd j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hM2_card : M₂.card = (pathNbrs G p v).card := by
    rw [← card_attachIndexSet_eq G hp v]
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hi_b := hI_bd i hi; have hj_b := hI_bd j hj
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hsub : M₁ ∪ M₂ ⊆ (secondNeighbors G v ∩ P) \ A := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
      have hi_b := hI_bd i hi
      have hvi := (mem_attachIndexSet.mp hi).2
      have hsupp : p.getVert (i - 1) ∈ p.support := Walk.getVert_mem_support p _
      have hne : p.getVert (i - 1) ≠ v := fun heq => hv_nmem (heq ▸ hsupp)
      have hnadj : ¬ G.Adj v (p.getVert (i - 1)) := by
        intro hadj
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hv_nmem (by omega : i - 1 < p.length) hadj
        rw [show i - 1 + 1 = i by omega] at hbad
        exact hbad hvi
      have hedge : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h
        exact h.symm
      have hnA : p.getVert (i - 1) ∉ A := by
        intro hatt
        obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
        have hiA : p.getVert i ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v, hv, hvi⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega : i ≤ p.length) hiA).2
          hi_b.1 w hwH hwx
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert i, hvi, hedge⟩,
          List.mem_toFinset.mpr hsupp⟩, hnA⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2
      have hi_b := hI_bd i hi
      have hvi := (mem_attachIndexSet.mp hi).2
      have hsupp : p.getVert (i + 1) ∈ p.support := Walk.getVert_mem_support p _
      have hne : p.getVert (i + 1) ≠ v := fun heq => hv_nmem (heq ▸ hsupp)
      have hnadj : ¬ G.Adj v (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hv_nmem (by omega : i < p.length) hvi
      have hedge : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
      have hnA : p.getVert (i + 1) ∉ A := by
        intro hatt
        obtain ⟨_, w, hwH, hwx⟩ := mem_attachSet.mp hatt
        have hiA : p.getVert i ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v, hv, hvi⟩
        exact (not_adj_complComp_of_pred_or_succ_attach hmax hp hlen (by omega : i ≤ p.length) hiA).1
          hi_b.2 w hwH hwx
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert i, hvi, hedge⟩,
          List.mem_toFinset.mpr hsupp⟩, hnA⟩
  exact ⟨hM1_card, hM2_card, hsub⟩

/-- For any `v ∈ H` with `1 ≤ (pathNbrs G p v).card`,
`(pathNbrs G p v).card + 1 ≤ ((secondNeighbors G v ∩ p.support.toFinset) \ attachSet G p H).card`. -/
theorem card_M1_union_M2_ge_degP_add_one
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {v : α} (hv : v ∈ complComp G p w₀) (hdP : 1 ≤ (pathNbrs G p v).card) :
    (pathNbrs G p v).card + 1 ≤
      ((secondNeighbors G v ∩ p.support.toFinset) \ attachSet G p (complComp G p w₀)).card := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  let I := attachIndexSet G p v
  let M₁ := I.image fun i => p.getVert (i - 1)
  let M₂ := I.image fun i => p.getVert (i + 1)
  obtain ⟨_, hM2_card, hsub⟩ := attachIndexSet_M1_M2_subset hmax hp hlen hv
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  have hI_bd : ∀ i ∈ I, 1 ≤ i ∧ i + 1 ≤ p.length := fun i hi =>
    attachIndexSet_bounds hmax hp hlen hv_nmem hi
  have hI_ne : I.Nonempty := by
    rw [← Finset.card_pos, card_attachIndexSet_eq G hp v]
    omega
  let i₀ := I.min' hI_ne
  have hi₀_mem : i₀ ∈ I := Finset.min'_mem I hI_ne
  have hi₀_b := hI_bd i₀ hi₀_mem
  have hmin_nmem : p.getVert (i₀ - 1) ∉ M₂ := by
    intro hm
    obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hm
    have hj_b := hI_bd j hjI
    have hj_ge : i₀ ≤ j := Finset.min'_le I j hjI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hmin_mem : p.getVert (i₀ - 1) ∈ M₁ := Finset.mem_image.mpr ⟨i₀, hi₀_mem, rfl⟩
  have hss : M₂ ⊂ M₁ ∪ M₂ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun heq => by
      have hm : p.getVert (i₀ - 1) ∈ M₁ ∪ M₂ := Finset.mem_union_left _ hmin_mem
      rw [← heq] at hm
      exact hmin_nmem hm⟩
  have hlt := Finset.card_lt_card hss
  have hle := Finset.card_le_card hsub
  dsimp only [M₁, M₂, I, P, A, H] at *
  omega

/-- **Refined Stride-2 Overlap Lower Bound**:
`2 * (pathNbrs G p v).card ≤ ((secondNeighbors G v ∩ P) \ A).card + ((privAttach G p H v).card - 1)`. -/
theorem card_M1_union_M2_ge_two_degP_sub_priv
    {G : SimpleGraph α} [DecidableRel G.Adj] {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {v : α} (hv : v ∈ complComp G p w₀) :
    2 * (pathNbrs G p v).card ≤
      ((secondNeighbors G v ∩ p.support.toFinset) \ attachSet G p (complComp G p w₀)).card +
        ((privAttach G p (complComp G p w₀) v).card - 1) := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  let I := attachIndexSet G p v
  let M₁ := I.image fun i => p.getVert (i - 1)
  let M₂ := I.image fun i => p.getVert (i + 1)
  obtain ⟨hM1_card, hM2_card, hsub⟩ := attachIndexSet_M1_M2_subset hmax hp hlen hv
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  have hI_bd : ∀ i ∈ I, 1 ≤ i ∧ i + 1 ≤ p.length := fun i hi =>
    attachIndexSet_bounds hmax hp hlen hv_nmem hi
  let I_pair := I.filter fun i => i + 2 ∈ I
  have hinter_sub : M₁ ∩ M₂ ⊆ I_pair.image fun i => p.getVert (i + 1) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨i, hiI, heq⟩ := Finset.mem_image.mp hz2
    have hj_b := hI_bd j hjI
    have hi_b := hI_bd i hiI
    have hinj := getVert_inj_of_isPath hp (by omega) (by omega) heq
    have hij : j = i + 2 := by omega
    rw [← heq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, hij ▸ hjI⟩, rfl⟩
  have hinter_le : (M₁ ∩ M₂).card ≤ I_pair.card :=
    (Finset.card_le_card hinter_sub).trans Finset.card_image_le
  let I_priv := I.filter fun i => p.getVert i ∈ privAttach G p H v
  have hI_priv_card : I_priv.card = (privAttach G p H v).card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi_b := hI_bd i (Finset.mem_filter.mp hi).1
      have hj_b := hI_bd j (Finset.mem_filter.mp hj).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨hxA, hvx, _⟩ := mem_privAttach.mp hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hxA).1
      exact ⟨i, Finset.mem_filter.mpr ⟨mem_attachIndexSet.mpr ⟨hi_le, hi_eq ▸ hvx⟩, hi_eq ▸ hx⟩,
        hi_eq⟩
  have hpair_sub_priv : ∀ i ∈ I_pair, i ∈ I_priv ∧ i + 2 ∈ I_priv := by
    intro i hi
    have hiI := (Finset.mem_filter.mp hi).1
    have hi2I : i + 2 ∈ I := (Finset.mem_filter.mp hi).2
    have hi_b := hI_bd i hiI
    have hi2_b := hI_bd (i + 2) hi2I
    have hvi := (mem_attachIndexSet.mp hiI).2
    have hvi2 := (mem_attachIndexSet.mp hi2I).2
    have hiA : p.getVert i ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v, hv, hvi⟩
    have hi2A : p.getVert (i + 2) ∈ A :=
      mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, v, hv, hvi2⟩
    obtain ⟨u, huH, hui, hui2, huniq⟩ :=
      attach_stride_two_unique_neighbor hmax hp hlen (by omega : i + 2 ≤ p.length) hiA hi2A
    have huv : v = u := huniq v hv (Or.inl hvi)
    subst huv
    exact ⟨Finset.mem_filter.mpr ⟨hiI, mem_privAttach.mpr
        ⟨hiA, hvi, fun z hzH hzi => huniq z hzH (Or.inl hzi)⟩⟩,
      Finset.mem_filter.mpr ⟨hi2I, mem_privAttach.mpr
        ⟨hi2A, hvi2, fun z hzH hzi2 => huniq z hzH (Or.inr hzi2)⟩⟩⟩
  have hpair_le : I_pair.card ≤ (privAttach G p H v).card - 1 := by
    by_cases hne : I_priv.Nonempty
    · let imax := I_priv.max' hne
      have hsub_er : I_pair ⊆ I_priv.erase imax := fun i hi => by
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, (hpair_sub_priv i hi).1⟩
        have hle : i + 2 ≤ imax := Finset.le_max' I_priv (i + 2) (hpair_sub_priv i hi).2
        omega
      have hc := Finset.card_le_card hsub_er
      rw [Finset.card_erase_of_mem (Finset.max'_mem I_priv hne), hI_priv_card] at hc
      exact hc
    · have h0 : I_pair = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        hne ⟨i, (hpair_sub_priv i hi).1⟩
      rw [h0, Finset.card_empty]
      exact Nat.zero_le _
  have hU := Finset.card_union_add_card_inter M₁ M₂
  have hle_U := Finset.card_le_card hsub
  dsimp only [M₁, M₂, I, P, A, H] at *
  omega

/-- Three-way disjoint partition of `secondNeighbors G v` into `H`, `(P \ A)`, and `A`,
bounded by `secondSmallestDegree G`. -/
theorem card_N2H_add_pathN2_add_N2A_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {a b w₀ : α} {p : G.Walk a b} (v : α) :
    (secondNeighbors G v ∩ complComp G p w₀).card +
      ((secondNeighbors G v ∩ p.support.toFinset) \ attachSet G p (complComp G p w₀)).card +
      (secondNeighbors G v ∩ attachSet G p (complComp G p w₀)).card ≤
        secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  let S₁ := secondNeighbors G v ∩ H
  let S₂ := (secondNeighbors G v ∩ P) \ A
  let S₃ := secondNeighbors G v ∩ A
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact complComp_disjoint_support (Finset.mem_inter.mp hx1).2
      (List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx2).1).2)
  have hd13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    exact complComp_disjoint_support (Finset.mem_inter.mp hx1).2
      (mem_attachSet.mp (Finset.mem_inter.mp hx3).2).1
  have hd23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx3).2
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ secondNeighbors G v := by
    refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left ?_)
      Finset.inter_subset_left
    exact Finset.sdiff_subset.trans Finset.inter_subset_left
  have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G hG hσ v)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12] at hc
  exact hc

/-- **Universal Component-Edge `N₂` Budget**:
Along any edge `v ~ w` inside `H = complComp G p w₀`,
`|N₂(v) ∩ H| + deg_P(v) + deg_P(w) ≤ σ(G)`. -/
theorem card_N2H_add_degP_add_degP_le_sigma_of_adj [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ v w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hv : v ∈ complComp G p w₀) (hw : w ∈ complComp G p w₀) (hvw : G.Adj v w) :
    (secondNeighbors G v ∩ complComp G p w₀).card +
      (pathNbrs G p v).card + (pathNbrs G p w).card ≤ secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let P := p.support.toFinset
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  have hsub_N2A : pathNbrs G p w \ pathNbrs G p v ⊆ secondNeighbors G v ∩ A := by
    intro x hx
    obtain ⟨hxw, hnxv⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hxw
    have hxv : x ≠ v := fun heq => hv_nmem (heq ▸ hx_supp)
    have hnvx : ¬ G.Adj v x := fun hvx => hnxv (mem_pathNbrs.mpr ⟨hvx, hx_supp⟩)
    exact Finset.mem_inter.mpr
      ⟨mem_secondNeighbors.mpr ⟨hxv, hnvx, w, hvw, hwx⟩,
        mem_attachSet.mpr ⟨hx_supp, w, hw, hwx⟩⟩
  have hsub_shared : pathNbrs G p w ∩ pathNbrs G p v ⊆ pathNbrs G p v \ privAttach G p H v := by
    intro x hx
    obtain ⟨hxw, hxv⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxv, fun hpriv => ?_⟩
    have hweq : w = v := (mem_privAttach.mp hpriv).2.2 w hw (mem_pathNbrs.mp hxw).1
    exact hvw.ne hweq.symm
  have hpriv_sub : privAttach G p H v ⊆ pathNbrs G p v := fun x hx => by
    obtain ⟨hxA, hvx, _⟩ := mem_privAttach.mp hx
    exact mem_pathNbrs.mpr ⟨hvx, (mem_attachSet.mp hxA).1⟩
  have hc_w_split : (pathNbrs G p w).card =
      (pathNbrs G p w \ pathNbrs G p v).card + (pathNbrs G p w ∩ pathNbrs G p v).card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hc_n2a := Finset.card_le_card hsub_N2A
  have hc_sh := Finset.card_le_card hsub_shared
  have hc_priv := Finset.card_le_card hpriv_sub
  rw [Finset.card_sdiff_of_subset hpriv_sub] at hc_sh
  have hm12 := card_M1_union_M2_ge_two_degP_sub_priv hmax hp hlen hv
  have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) v
  dsimp only [H, A, P] at *
  omega

/-- **Neighbor Private-Attachment Sum Budget**:
For every `v ∈ H = complComp G p w₀`,
`|N₂(v) ∩ H| + |(N₂(v) ∩ P) \ A| + ∑ w ∈ N_H(v), p_priv(w) ≤ σ(G)`. -/
theorem card_N2H_add_M12_add_sum_priv_le_sigma [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {a b w₀ : α} {p : G.Walk a b} {v : α} (hv : v ∈ complComp G p w₀) :
    (secondNeighbors G v ∩ complComp G p w₀).card +
      ((secondNeighbors G v ∩ p.support.toFinset) \ attachSet G p (complComp G p w₀)).card +
      ∑ w ∈ G.neighborFinset v ∩ complComp G p w₀, (privAttach G p (complComp G p w₀) w).card ≤
        secondSmallestDegree G := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  let Nu := G.neighborFinset v ∩ H
  have hdisj : Set.PairwiseDisjoint (Nu : Set α) (privAttach G p H) := fun w₁ _ w₂ _ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := mem_privAttach.mp hx1
    have h2 := mem_privAttach.mp hx2
    obtain ⟨_, z, hzH, hzx⟩ := mem_attachSet.mp h1.1
    exact hne ((h1.2.2 z hzH hzx).symm.trans (h2.2.2 z hzH hzx))
  have hsub : Nu.biUnion (privAttach G p H) ⊆ secondNeighbors G v ∩ A := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hw_nbr, _hwH⟩ := Finset.mem_inter.mp hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw_nbr
    obtain ⟨hxA, hwx, huniq⟩ := mem_privAttach.mp hxw
    have hxv : x ≠ v := fun heq => complComp_disjoint_support hv (heq ▸ (mem_attachSet.mp hxA).1)
    have hnvx : ¬ G.Adj v x := fun hvx => hvw.ne (huniq v hv hvx)
    exact Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hxv, hnvx, w, hvw, hwx⟩, hxA⟩
  have hc_sum : ∑ w ∈ Nu, (privAttach G p H w).card ≤ (secondNeighbors G v ∩ A).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) v
  dsimp only [H, A, Nu] at *
  omega

/-- **Stride-2 Collapse Lemma**:
If `v ∈ H`, `2 ≤ (pathNbrs G p v).card`, and
`(secondNeighbors G v ∩ H).card + (pathNbrs G p v).card + 1 = secondSmallestDegree G`,
then every neighbor `w ∈ H` of `v` has `(pathNbrs G p w).card = 0`. -/
theorem degP_eq_zero_of_tight_N2_and_degP_ge_two [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ v : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hv : v ∈ complComp G p w₀)
    (hdP2 : 2 ≤ (pathNbrs G p v).card)
    (htight : (secondNeighbors G v ∩ complComp G p w₀).card + (pathNbrs G p v).card + 1 =
      secondSmallestDegree G)
    {w : α} (hw : w ∈ complComp G p w₀) (hvw : G.Adj v w) :
    (pathNbrs G p w).card = 0 := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) v
  have hm12 := card_M1_union_M2_ge_two_degP_sub_priv hmax hp hlen hv
  have hpriv_sub : privAttach G p H v ⊆ pathNbrs G p v := fun x hx => by
    obtain ⟨hxA, hvx, _⟩ := mem_privAttach.mp hx
    exact mem_pathNbrs.mpr ⟨hvx, (mem_attachSet.mp hxA).1⟩
  have hc_priv := Finset.card_le_card hpriv_sub
  have hn2a_zero : (secondNeighbors G v ∩ A).card = 0 := by
    dsimp only [H, A] at *; omega
  have hpriv_card_eq : (privAttach G p H v).card = (pathNbrs G p v).card := by
    dsimp only [H, A] at *; omega
  have hpriv_eq : privAttach G p H v = pathNbrs G p v :=
    Finset.eq_of_subset_of_card_le hpriv_sub (by omega)
  by_contra hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (pathNbrs G p w).card)
  obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hx
  have hv_nmem : v ∉ p.support := complComp_disjoint_support hv
  have hxv : x ≠ v := fun heq => hv_nmem (heq ▸ hx_supp)
  have hnvx : ¬ G.Adj v x := by
    intro hvx
    have hx_priv : x ∈ privAttach G p H v := by
      rw [hpriv_eq]
      exact mem_pathNbrs.mpr ⟨hvx, hx_supp⟩
    exact hvw.ne ((mem_privAttach.mp hx_priv).2.2 w hw hwx).symm
  have hx_mem : x ∈ secondNeighbors G v ∩ A :=
    Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hxv, hnvx, w, hvw, hwx⟩,
      mem_attachSet.mpr ⟨hx_supp, w, hw, hwx⟩⟩
  have hpos_a : 0 < (secondNeighbors G v ∩ A).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
  omega

/-! ## Section 2: Dirac's `(u, v)`-Path Theorem & All-`σ` Elimination of `2`-Connected `deg_H ≥ σ` Components -/

omit [Fintype α] in
private lemma induce_walk_to_graph_sub {G : SimpleGraph α} {S : Set α} :
    ∀ {x y : {z : α // z ∈ S}}, (G.induce S).Walk x y →
      ∃ q : G.Walk x.1 y.1, q.IsPath ∧ ∀ z ∈ q.support, z ∈ S
  | x, _, .nil => ⟨.nil, Walk.IsPath.nil, fun z hz => by
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ x.2⟩
  | x, _, .cons hxy q₀ => by
      obtain ⟨q₀', _, hS⟩ := induce_walk_to_graph_sub q₀
      let w : G.Walk x.1 _ := Walk.cons hxy q₀'
      exact ⟨w.toPath.1, w.toPath.2, fun z hz => by
        have hmem := Walk.support_toPath_subset_support w hz
        rcases List.mem_cons.mp hmem with rfl | hz'
        · exact x.2
        · exact hS z hz'⟩

omit [Fintype α] [DecidableEq α] in
private lemma connected_mono_adj {G₁ G₂ : SimpleGraph α}
    (hsub : ∀ x y, G₁.Adj x y → G₂.Adj x y) (hc : G₁.Connected) : G₂.Connected := by
  have := hc.nonempty
  exact ⟨fun x y => by
    obtain ⟨w⟩ := hc.preconnected x y
    exact ⟨w.map ⟨id, hsub _ _⟩⟩⟩

omit [Fintype α] [DecidableEq α] in
private def addEdge_induce_walk_to_G {G : SimpleGraph α} {u v : α} (huv : u ≠ v)
    {S : Set α} (h_not : u ∉ S ∨ v ∉ S) :
    ∀ {x y : {z : α // z ∈ S}}, ((addEdge G u v huv).induce S).Walk x y → (G.induce S).Walk x y
  | _, _, .nil => .nil
  | x, _, .cons (v := m) hxm q₀ =>
      let hG : (G.induce S).Adj x m := by
        rcases hxm with h | ⟨hxu, hmv⟩ | ⟨hxv, hmu⟩
        · exact h
        · rcases h_not with hnu | hnv
          · exact False.elim (hnu (hxu ▸ x.2))
          · exact False.elim (hnv (hmv ▸ m.2))
        · rcases h_not with hnu | hnv
          · exact False.elim (hnu (hmu ▸ m.2))
          · exact False.elim (hnv (hxv ▸ x.2))
      .cons hG (addEdge_induce_walk_to_G huv h_not q₀)

omit [Fintype α] in
private lemma connected_of_two_conn_induce {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : Finset α} {u v : α} (hH3 : 3 ≤ H.card) (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v)
    (h2c : ∀ c ∈ H, ((addEdge G u v huv).induce {x : α | x ∈ H ∧ x ≠ c}).Connected) :
    (G.induce {x : α | x ∈ H}).Connected := by
  classical
  have hex_w : ∃ w ∈ H, w ≠ u ∧ w ≠ v := by
    have hc : 0 < ((H.erase u).erase v).card := by
      have hvu : v ∈ H.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem hu]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
    have hw1 := Finset.mem_erase.mp hw
    have hw2 := Finset.mem_erase.mp hw1.2
    exact ⟨w, hw2.2, hw2.1, hw1.1⟩
  obtain ⟨w₀, hw₀H, hw₀u, hw₀v⟩ := hex_w
  have hreach_v : ∀ x (hx : x ∈ H), x ≠ u → (G.induce {z : α | z ∈ H}).Reachable ⟨x, hx⟩ ⟨v, hv⟩ := by
    intro x hx hxu
    obtain ⟨q⟩ := (h2c u hu).preconnected ⟨x, hx, hxu⟩ ⟨v, hv, huv.symm⟩
    have qG := addEdge_induce_walk_to_G huv (Or.inl fun (h : u ∈ {x : α | x ∈ H ∧ x ≠ u}) => h.2 rfl) q
    exact ⟨qG.map ({ toFun := fun z => ⟨z.1, z.2.1⟩, map_rel' := fun hadj => hadj } :
      G.induce {x : α | x ∈ H ∧ x ≠ u} →g G.induce {z : α | z ∈ H})⟩
  obtain ⟨q₁⟩ := (h2c v hv).preconnected ⟨u, hu, huv⟩ ⟨w₀, hw₀H, hw₀v⟩
  have q₁G := addEdge_induce_walk_to_G huv (Or.inr fun (h : v ∈ {x : α | x ∈ H ∧ x ≠ v}) => h.2 rfl) q₁
  have hreach_u_w₀ : (G.induce {z : α | z ∈ H}).Reachable ⟨u, hu⟩ ⟨w₀, hw₀H⟩ :=
    ⟨q₁G.map ({ toFun := fun z => ⟨z.1, z.2.1⟩, map_rel' := fun hadj => hadj } :
      G.induce {x : α | x ∈ H ∧ x ≠ v} →g G.induce {z : α | z ∈ H})⟩
  have hreach_u_v : (G.induce {z : α | z ∈ H}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    Reachable.trans hreach_u_w₀ (hreach_v w₀ hw₀H hw₀u)
  have : Nonempty {z : α // z ∈ H} := ⟨⟨u, hu⟩⟩
  refine ⟨fun x y => ?_⟩
  have hxv : (G.induce {z : α | z ∈ H}).Reachable x ⟨v, hv⟩ := by
    by_cases hxu : x.1 = u
    · have : x = ⟨u, hu⟩ := Subtype.ext hxu; rw [this]; exact hreach_u_v
    · exact hreach_v x.1 x.2 hxu
  have hyv : (G.induce {z : α | z ∈ H}).Reachable y ⟨v, hv⟩ := by
    by_cases hyu : y.1 = u
    · have : y = ⟨u, hu⟩ := Subtype.ext hyu; rw [this]; exact hreach_u_v
    · exact hreach_v y.1 y.2 hyu
  exact Reachable.trans hxv hyv.symm

/-- **Dirac's `(u, v)`-Path Lower Bound** (via `exists_xy_path_ge_of_twoConn_one_low`):
If `H : Finset α` has `3 ≤ |H|`, `u ≠ v ∈ H`, `(addEdge G u v huv)[H]` is `2`-connected, and
every `z ∈ H \ {u, v}` has `deg_H(z) ≥ d`, then `G[H]` contains a simple `(u, v)`-path
of length at least `d`. -/
theorem exists_path_between_ge_deg_of_two_conn_plus_edge
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {H : Finset α} {u v : α} {d : ℕ}
    (hH3 : 3 ≤ H.card) (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v)
    (h2c : ∀ c ∈ H, ((addEdge G u v huv).induce {x : α | x ∈ H ∧ x ≠ c}).Connected)
    (hdeg : ∀ z ∈ H, z ≠ u → z ≠ v → d ≤ (G.neighborFinset z ∩ H).card) :
    ∃ q : G.Walk u v, q.IsPath ∧ d ≤ q.length ∧ ∀ z ∈ q.support, z ∈ H := by
  classical
  by_cases hd2 : 2 ≤ d
  · have hsubConn : ∀ c ∈ H, SubConn (addEdge G u v huv) (H.erase c) := by
      intro c hc x hx y hy
      have hx' := Finset.mem_erase.mp hx
      have hy' := Finset.mem_erase.mp hy
      obtain ⟨w⟩ := (h2c c hc).preconnected ⟨x, hx'.2, hx'.1⟩ ⟨y, hy'.2, hy'.1⟩
      obtain ⟨q, _, hq_sub⟩ := induce_walk_to_graph_sub w
      exact ⟨q, fun z hz => Finset.mem_erase.mpr ⟨(hq_sub z hz).2, (hq_sub z hz).1⟩⟩
    have hdeg' : ∀ z ∈ H, z ≠ u → z ≠ v → z ≠ u → d ≤ (H.filter (G.Adj z)).card := by
      intro z hz hzu hzv _
      have heq : H.filter (G.Adj z) = G.neighborFinset z ∩ H := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
        exact and_comm
      rw [heq]
      exact hdeg z hz hzu hzv
    have hnondeg : (d = 2 ∧ 3 ≤ H.card) ∨ ∃ z ∈ H, z ≠ u ∧ z ≠ v ∧ z ≠ u := by
      have hc : 0 < ((H.erase u).erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu]
        omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hc
      have hw1 := Finset.mem_erase.mp hw₀
      have hw2 := Finset.mem_erase.mp hw1.2
      exact Or.inr ⟨w₀, hw2.2, hw2.1, hw1.1, hw2.1⟩
    exact exists_xy_path_ge_of_twoConn_one_low G hu hv huv hsubConn hd2 hdeg' hnondeg
  · have hG_conn := connected_of_two_conn_induce hH3 hu hv huv h2c
    obtain ⟨w⟩ := hG_conn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨q, hqp, hqH⟩ := induce_walk_to_graph_sub w
    have hq1 : 1 ≤ q.length := by
      cases q with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    exact ⟨q, hqp, by omega, hqH⟩

private lemma walk_first_exit_to_support {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b w₀ : α} {p : G.Walk a b} :
    ∀ {s t : α} (q : G.Walk s t), s ∈ complComp G p w₀ → t ∈ p.support →
      ∃ w' z : α, w' ∈ q.support ∧ w' ∈ complComp G p w₀ ∧ z ∈ p.support ∧ G.Adj w' z
  | _, _, .nil, hs, ht => absurd ht (complComp_disjoint_support hs)
  | s, _, .cons (v := m) hsm q₀, hs, ht => by
      by_cases hm : m ∈ p.support
      · exact ⟨s, m, Walk.start_mem_support _, hs, hm, hsm⟩
      · obtain ⟨w', z, hw'q, hw'H, hz_p, hadj⟩ :=
          walk_first_exit_to_support q₀ (complComp_adj_mem hs hm hsm) ht
        exact ⟨w', z, List.mem_cons_of_mem _ hw'q, hw'H, hz_p, hadj⟩

/-- **All-`σ ≥ 3` Elimination of `2`-Connected `deg_H ≥ σ` Components**:
No longest path in a nontrivial `2`-connected WOWII 189 graph with `σ(G) ≥ 3` can admit a
`2`-connected complement component `H` whose vertices all satisfy `deg_H(v) ≥ σ(G)`. -/
theorem not_complComp_of_two_conn_and_degH_ge_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_2c : ∀ c ∈ complComp G p w₀,
      (G.induce {x : α | x ∈ complComp G p w₀ ∧ x ≠ c}).Connected)
    (hdegH : ∀ v ∈ complComp G p w₀,
      secondSmallestDegree G ≤ (G.neighborFinset v ∩ complComp G p w₀).card) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  let A := attachSet G p H
  have hw₀H : w₀ ∈ H := mem_complComp_self G hw₀
  have hH_ge : σ + 1 ≤ H.card := by
    have hsub : G.neighborFinset w₀ ∩ H ⊆ H.erase w₀ := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w₀ z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw₀H] at hc
    have hdw₀ := hdegH w₀ hw₀H
    dsimp only [H, σ] at *
    omega
  have hpath_xy : ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ σ ≤ q.length ∧ ∀ z ∈ q.support, z ∈ H := by
    intro x hx y hy hxy
    have h2ce : ∀ c ∈ H, ((addEdge G x y hxy).induce {z : α | z ∈ H ∧ z ≠ c}).Connected :=
      fun c hc => connected_mono_adj (fun _ _ h => Or.inl h) (hH_2c c hc)
    exact exists_path_between_ge_deg_of_two_conn_plus_edge G (by omega) hx hy hxy h2ce
      (fun z hz _ _ => hdegH z hz)
  have hpath_from_v : ∀ v ∈ H, ∃ v' ∈ H, ∃ q : G.Walk v v',
      q.IsPath ∧ σ ≤ q.length ∧ ∀ z ∈ q.support, z ∈ H := fun v hv => by
    have hpos : 0 < (H.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hv'v, hv'H⟩ := Finset.mem_erase.mp hv'
    obtain ⟨q, hqp, hql, hqs⟩ := hpath_xy v hv v' hv'H hv'v.symm
    exact ⟨v', hv'H, q, hqp, hql, hqs⟩
  have hA2 : 2 ≤ A.card := attach_card_ge_two_of_two_connected hG h2c hmax hp hlen hw₀
  have hdegH_A2 : ∀ x ∈ A, 2 ≤ (G.neighborFinset x ∩ H).card := by
    intro x hxA
    by_contra hlt2
    obtain ⟨hx_supp, v, hvH, hvx⟩ := mem_attachSet.mp hxA
    have hv_mem : v ∈ G.neighborFinset x ∩ H :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hvx.symm, hvH⟩
    have hinter_eq : G.neighborFinset x ∩ H = {v} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_mem, fun z hz => ?_⟩
      by_contra hzv
      have hsub : ({v, z} : Finset α) ⊆ G.neighborFinset x ∩ H := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hv_mem
        · rw [Finset.mem_singleton.mp hy']; exact hz
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hzv)] at hc
      omega
    have hNv_sub_N2 : G.neighborFinset v ∩ H ⊆ secondNeighbors G x := by
      intro z hz
      obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz_nbr
      have hzx : z ≠ x := fun heq => complComp_disjoint_support hzH (heq ▸ hx_supp)
      have hzv : z ≠ v := hvz.ne.symm
      have hnxz : ¬ G.Adj x z := fun hxz => by
        have hzm : z ∈ G.neighborFinset x ∩ H :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzH⟩
        rw [hinter_eq, Finset.mem_singleton] at hzm
        exact hzv hzm
      exact mem_secondNeighbors.mpr ⟨hzx, hnxz, v, hvx.symm, hvz⟩
    have hNv_card : σ ≤ (G.neighborFinset v ∩ H).card := hdegH v hvH
    have hN2x_le := card_secondNeighbors_le_sigma G hG hσ x
    have hN2x_eq : secondNeighbors G x = G.neighborFinset v ∩ H :=
      (Finset.eq_of_subset_of_card_le hNv_sub_N2 (by omega)).symm
    have hN2x_disj_p : Disjoint (secondNeighbors G x) p.support.toFinset := by
      rw [hN2x_eq, Finset.disjoint_left]
      intro z hz1 hz2
      exact complComp_disjoint_support (Finset.mem_inter.mp hz1).2 (List.mem_toFinset.mp hz2)
    obtain ⟨i_x, hix_eq, hix_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
    have h_right : ∀ k : ℕ, 1 ≤ k → i_x + k ≤ L → G.Adj x (p.getVert (i_x + k)) := by
      intro k
      induction k with
      | zero => intro h0 _; omega
      | succ k ihk =>
          intro hk1 hik
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have ha1 := p.adj_getVert_succ (i := i_x) (by omega)
            simpa [hix_eq] using ha1
          · have hprev := ihk hk_pos (by omega)
            have hstep := p.adj_getVert_succ (i := i_x + k) (by omega)
            rw [show i_x + k + 1 = i_x + (k + 1) by omega] at hstep
            by_contra hnadj
            have hne : p.getVert (i_x + (k + 1)) ≠ x := fun heq => by
              have := getVert_inj_of_isPath hp (by omega : i_x + (k + 1) ≤ p.length) hix_le
                (heq.trans hix_eq.symm)
              omega
            have hmem : p.getVert (i_x + (k + 1)) ∈ secondNeighbors G x :=
              mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert (i_x + k), hprev, hstep⟩
            exact Finset.disjoint_left.mp hN2x_disj_p hmem
              (List.mem_toFinset.mpr (Walk.getVert_mem_support p _))
    have h_left : ∀ k : ℕ, 1 ≤ k → k ≤ i_x → G.Adj x (p.getVert (i_x - k)) := by
      intro k
      induction k with
      | zero => intro h0 _; omega
      | succ k ihk =>
          intro hk1 hki
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have ha1 := p.adj_getVert_succ (i := i_x - 1) (by omega)
            rw [show i_x - 1 + 1 = i_x by omega, hix_eq] at ha1
            exact ha1.symm
          · have hprev := ihk hk_pos (by omega)
            have hstep := p.adj_getVert_succ (i := i_x - (k + 1)) (by omega)
            rw [show i_x - (k + 1) + 1 = i_x - k by omega] at hstep
            by_contra hnadj
            have hne : p.getVert (i_x - (k + 1)) ≠ x := fun heq => by
              have := getVert_inj_of_isPath hp (by omega : i_x - (k + 1) ≤ p.length) hix_le
                (heq.trans hix_eq.symm)
              omega
            have hmem : p.getVert (i_x - (k + 1)) ∈ secondNeighbors G x :=
              mem_secondNeighbors.mpr ⟨hne, hnadj, p.getVert (i_x - k), hprev, hstep.symm⟩
            exact Finset.disjoint_left.mp hN2x_disj_p hmem
              (List.mem_toFinset.mpr (Walk.getVert_mem_support p _))
    have h_all_p : ∀ j ≤ L, j ≠ i_x → G.Adj x (p.getVert j) := fun j hjL hne => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := h_left (i_x - j) (by omega) (by omega)
        rwa [show i_x - (i_x - j) = j by omega] at h1
      · have h1 := h_right (j - i_x) (by omega) (by omega)
        rwa [show i_x + (j - i_x) = j by omega] at h1
    have hdeg_ge : L + 1 ≤ G.degree x := by
      let S_idx := (Finset.range (L + 1)).erase i_x
      have h_sub_N : insert v (S_idx.image fun j => p.getVert j) ⊆ G.neighborFinset x := by
        intro y hy
        rcases Finset.mem_insert.mp hy with hyv | hy'
        · rw [hyv]; exact (G.mem_neighborFinset x v).mpr hvx.symm
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'
          have hj_ne := (Finset.mem_erase.mp hj).1
          have hj_le : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
          exact (G.mem_neighborFinset x _).mpr (h_all_p j hj_le hj_ne)
      have hv_nImg : v ∉ S_idx.image (fun j => p.getVert j) := fun hm => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        exact complComp_disjoint_support hvH (Walk.getVert_mem_support p _)
      have hinj : Set.InjOn (fun j => p.getVert j) S_idx := fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := Finset.mem_range.mp (Finset.mem_erase.mp hj₁).2
        have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hj₂).2
        exact getVert_inj_of_isPath hp (by omega) (by omega) heq
      have hc := (Finset.card_le_card h_sub_N).trans (le_of_eq (G.card_neighborFinset_eq_degree (v := x)))
      rw [Finset.card_insert_of_notMem hv_nImg, Finset.card_image_of_injOn hinj,
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
      omega
    have hdeg_le : G.degree x ≤ 3 * σ - 1 := degree_le_three_sigma_sub_one G hG hσ x
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvH]; omega : 0 < (H.erase v).card)
    obtain ⟨hwv, hwH⟩ := Finset.mem_erase.mp hw_er
    have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
    have hva : a ≠ v := fun heq => hv_nmem (heq ▸ p.start_mem_support)
    obtain ⟨qw⟩ := (h2c v).preconnected ⟨w, hwv⟩ ⟨a, hva⟩
    obtain ⟨q, _, hnv_q⟩ := induce_walk_to_graph_sub qw
    obtain ⟨w', z, hw'q, hw'_comp, hz_supp, hw'z⟩ :=
      walk_first_exit_to_support q hwH p.start_mem_support
    have hw'_v : w' ≠ v := fun heq => (hnv_q w' hw'q) heq
    have hzx : z ≠ x := fun heq => by
      have hm : w' ∈ G.neighborFinset x ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w').mpr (heq ▸ hw'z.symm), hw'_comp⟩
      rw [hinter_eq, Finset.mem_singleton] at hm
      exact hw'_v hm
    obtain ⟨i_z, hiz_eq, hiz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
    obtain ⟨_, _, q1, hq1_p, hq1_len, hq1_s⟩ := hpath_from_v v hvH
    obtain ⟨_, _, q2, hq2_p, hq2_len, hq2_s⟩ := hpath_from_v w' hw'_comp
    obtain ⟨q12, hq12_p, hq12_len, hq12_s⟩ := hpath_xy v hvH w' hw'_comp hw'_v.symm
    obtain ⟨q21, hq21_p, hq21_len, hq21_s⟩ := hpath_xy w' hw'_comp v hvH hw'_v
    have hb1 := index_bounds_of_disjoint_path hmax hp hlen hq1_p
      (fun y hy => complComp_disjoint_support (hq1_s y hy)) hix_le (hix_eq ▸ hvx)
    have hb2 := index_bounds_of_disjoint_path hmax hp hlen hq2_p
      (fun y hy => complComp_disjoint_support (hq2_s y hy)) hiz_le (hiz_eq ▸ hw'z)
    have hL_ge : 3 * σ + 4 ≤ L := by
      have hne_idx : i_x ≠ i_z := fun heq => hzx (hiz_eq.symm.trans (heq ▸ hix_eq))
      rcases lt_or_gt_of_ne hne_idx with hlt_idx | hgt_idx
      · have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq12_p
          (fun y hy => complComp_disjoint_support (hq12_s y hy)) hlt_idx hiz_le
          (hix_eq ▸ hvx) (hiz_eq ▸ hw'z)
        omega
      · have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq21_p
          (fun y hy => complComp_disjoint_support (hq21_s y hy)) hgt_idx hix_le
          (hiz_eq ▸ hw'z) (hix_eq ▸ hvx)
        omega
    omega
  refine not_complComp_of_path_len_ge_sigma G hG hσ hmax hp hlen hw₀ hA2 ?_ ?_
  · intro x hx
    obtain ⟨_, u, huH, hux⟩ := mem_attachSet.mp hx
    obtain ⟨v, hvH, q, hqp, hql, hqs⟩ := hpath_from_v u huH
    exact ⟨u, huH, hux, v, hvH, q, hqp, hql, hqs⟩
  · intro x hx y hy hxy
    obtain ⟨_, u, huH, hux⟩ := mem_attachSet.mp hx
    have hdy := hdegH_A2 y hy
    have her_pos : 0 < ((G.neighborFinset y ∩ H).erase u).card := by
      have h1 := Finset.card_erase_le (a := u) (s := G.neighborFinset y ∩ H)
      by_cases hu_mem : u ∈ G.neighborFinset y ∩ H
      · rw [Finset.card_erase_of_mem hu_mem]; omega
      · rw [Finset.erase_eq_of_notMem hu_mem]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
    obtain ⟨hvu, hv_mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨hvy, hvH⟩ := Finset.mem_inter.mp hv_mem
    obtain ⟨q, hqp, hql, hqs⟩ := hpath_xy u huH v hvH hvu.symm
    exact ⟨u, huH, v, hvH, hux, ((G.mem_neighborFinset y v).mp hvy).symm, q, hqp, hql, hqs⟩

/-! ## Section 3: All-`σ` `|H| = σ + 1` Ore Upgrade & Complete `|H| = 5` Elimination at `σ = 5` -/

/-- **All-`σ` `|H| = σ + 1` Internal Degree Upgrade**:
When `5 ≤ σ(G)`, `|H| = σ(G) + 1`, and every `x ∈ H` has `G.degree x ≥ σ(G)`, every vertex
`v ∈ H` satisfies `σ(G) + 1 ≤ 2 * deg_H(v)` (which automatically gives Ore's condition inside `H`
for all even `σ(G) ≥ 6`). -/
theorem two_mul_degH_ge_sigma_add_one_of_card_eq_sigma_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hH_eq : (complComp G p w₀).card = secondSmallestDegree G + 1)
    (hH_deg : ∀ x ∈ complComp G p w₀, secondSmallestDegree G ≤ G.degree x)
    {v : α} (hv : v ∈ complComp G p w₀) :
    secondSmallestDegree G + 1 ≤ 2 * (G.neighborFinset v ∩ complComp G p w₀).card := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  have hdegH_all : ∀ x ∈ H, σ ≤ 2 * (G.neighborFinset x ∩ H).card := fun x hx =>
    two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
      (by omega) hx (hH_deg x hx)
  have hcomp_eq : compN2 G H v = H.erase v \ (G.neighborFinset v ∩ H) := by
    ext z
    simp only [mem_compN2, mem_secondNeighbors, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hzv, hnadj, _⟩, hzH⟩
      exact ⟨⟨hzv, hzH⟩, fun ⟨hvz, _⟩ => hnadj hvz⟩
    · rintro ⟨⟨hzv, hzH⟩, hnvz⟩
      have hnadj : ¬ G.Adj v z := fun hvz => hnvz ⟨hvz, hzH⟩
      have hNv_sub : G.neighborFinset v ∩ H ⊆ (H.erase v).erase z := fun y hy => by
        obtain ⟨hy_nbr, hyH⟩ := Finset.mem_inter.mp hy
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy_nbr
        exact Finset.mem_erase.mpr ⟨fun heq => hnadj (heq ▸ hvy),
          Finset.mem_erase.mpr ⟨hvy.ne.symm, hyH⟩⟩
      have hNz_sub : G.neighborFinset z ∩ H ⊆ (H.erase v).erase z := fun y hy => by
        obtain ⟨hy_nbr, hyH⟩ := Finset.mem_inter.mp hy
        have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy_nbr
        exact Finset.mem_erase.mpr ⟨hzy.ne.symm,
          Finset.mem_erase.mpr ⟨fun heq => hnadj (heq ▸ hzy.symm), hyH⟩⟩
      have hz_er : z ∈ H.erase v := Finset.mem_erase.mpr ⟨hzv, hzH⟩
      have hT1 := Finset.card_erase_add_one hz_er
      have hT2 := Finset.card_erase_add_one hv
      have hdv := hdegH_all v hv
      have hdz := hdegH_all z hzH
      have hinter_pos : 0 < ((G.neighborFinset v ∩ H) ∩ (G.neighborFinset z ∩ H)).card := by
        have h1 := Finset.card_le_card (Finset.union_subset hNv_sub hNz_sub)
        have h2 := Finset.card_union_add_card_inter (G.neighborFinset v ∩ H) (G.neighborFinset z ∩ H)
        dsimp only [H, σ] at *
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw1).1
      have hwz : G.Adj w z := ((G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw2).1).symm
      exact ⟨⟨hzv, hnadj, w, hvw, hwz⟩, hzH⟩
  have hNv_sub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
      (Finset.mem_inter.mp hz).2⟩
  have hn2H_eq : (secondNeighbors G v ∩ H).card = σ - (G.neighborFinset v ∩ H).card := by
    have hcomp_inter : compN2 G H v = secondNeighbors G v ∩ H := rfl
    have h1 := Finset.card_sdiff_of_subset hNv_sub
    rw [← hcomp_eq, hcomp_inter, Finset.card_erase_of_mem hv] at h1
    have hle : (G.neighborFinset v ∩ H).card ≤ (H.erase v).card := Finset.card_le_card hNv_sub
    rw [Finset.card_erase_of_mem hv] at hle
    dsimp only [H, σ] at h1 hle hH_eq ⊢
    omega
  have hdeg_v : G.degree v = (G.neighborFinset v ∩ H).card + (pathNbrs G p v).card := by
    rw [complComp_deg_eq_add_pathNbrs hv, complComp_filter_eq_inter]
  have hdv_ge := hH_deg v hv
  by_cases hdP : (pathNbrs G p v).card = 0
  · dsimp only [H, σ] at *
    omega
  · have hdP1 : 1 ≤ (pathNbrs G p v).card := by omega
    have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hv hdP1
    have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) v
    dsimp only [H, σ] at *
    omega

omit [DecidableEq α] in
private lemma complComp_subset_of_mem' {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {w₀ w₁ : α} (hw₁ : w₁ ∈ complComp G p w₀) :
    complComp G p w₁ ⊆ complComp G p w₀ := by
  classical
  intro z hz
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp hw₁).2
  obtain ⟨q₂, hq₂⟩ := (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.append q₂, fun v hv => ?_⟩
  rw [Walk.support_append, List.mem_append] at hv
  rcases hv with hv1 | hv2
  · exact hq₁ v hv1
  · exact hq₂ v (List.mem_of_mem_tail hv2)

omit [DecidableEq α] in
private lemma complComp_eq_of_mem' {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {w₀ w₁ : α} (hw₁ : w₁ ∈ complComp G p w₀) :
    complComp G p w₁ = complComp G p w₀ := by
  classical
  refine Finset.Subset.antisymm (complComp_subset_of_mem' hw₁) ?_
  obtain ⟨q₁, hq₁⟩ := (Finset.mem_filter.mp hw₁).2
  have hw₀ : w₀ ∈ complComp G p w₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁.reverse, fun v hv => by
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact hq₁ v hv⟩
  exact complComp_subset_of_mem' hw₀

omit [Fintype α] [DecidableEq α] in
private lemma walk5_isPath {G : SimpleGraph α} {x₀ x₁ x₂ x₃ x₄ : α}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (hne01 : x₀ ≠ x₁) (hne02 : x₀ ≠ x₂) (hne03 : x₀ ≠ x₃) (hne04 : x₀ ≠ x₄)
    (hne12 : x₁ ≠ x₂) (hne13 : x₁ ≠ x₃) (hne14 : x₁ ≠ x₄)
    (hne23 : x₂ ≠ x₃) (hne24 : x₂ ≠ x₄) (hne34 : x₃ ≠ x₄)
    {H : Finset α} (hx0 : x₀ ∈ H) (hx1 : x₁ ∈ H) (hx2 : x₂ ∈ H) (hx3 : x₃ ∈ H) (hx4 : x₄ ∈ H) :
    ∃ q : G.Walk x₀ x₄, q.IsPath ∧ q.length = 4 ∧ ∀ z ∈ q.support, z ∈ H := by
  refine ⟨Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil))), ?_, rfl, fun z hz => ?_⟩
  · refine Walk.IsPath.mk' ?_
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_, ?_, hne34⟩ <;> tauto
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj' {G : SimpleGraph α} (h : G.Connected)
    {a b c : α} (hac : a ≠ c) (hnadj : ¬ G.Adj a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.dist a c = 2 := by
  have hle : G.dist a c ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hab (Walk.cons hbc .nil))
  have hpos : 0 < G.dist a c := h.pos_dist_of_ne hac
  have hne1 : G.dist a c ≠ 1 := fun h1 => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

omit [Fintype α] [DecidableEq α] in
private lemma orderEmb_sum_sub_eq_eb (m : ℕ) (hm : 1 ≤ m) (e : Fin m ↪o ℕ) :
    ∀ (r : ℕ) (hr : r < m),
      ∑ k : Fin r, (e ⟨k.1 + 1, by omega⟩ - e ⟨k.1, by omega⟩) =
        e ⟨r, hr⟩ - e ⟨0, hm⟩ := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
      intro hr
      have hr0 : r < m := by omega
      rw [Fin.sum_univ_castSucc]
      have hih := ih hr0
      have hle1 : e ⟨0, hm⟩ ≤ e ⟨r, hr0⟩ := e.monotone (by simp [Fin.le_def])
      have hle2 : e ⟨r, hr0⟩ ≤ e ⟨r + 1, hr⟩ := e.monotone (by simp [Fin.le_def])
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      omega

/-- **Complete Elimination of `|H| = 5` Components at `σ = 5`**:
In any nontrivial `2`-connected WOWII 189 graph with `σ(G) = 5` and `δ(G) ≥ 3`,
no longest path can admit a complement component `H` of size `5` (whether all vertices
of `H` have degree `≥ 5` or `H` contains the unique low-degree vertex `w*`). -/
theorem not_complComp_of_card_eq_five_of_sigma_eq_five [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : secondSmallestDegree G = 5)
    (hδ3 : ∀ v : α, 3 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH_eq : (complComp G p w₀).card = 5) :
    False := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  have hH_card5 : H.card = 5 := hH_eq
  by_cases hH_deg : ∀ v ∈ H, 5 ≤ G.degree v
  · exact not_complComp_of_card_eq_sigma_of_sigma_eq_five G hG h2c hσ hσ5 hmax hp hlen hw₀
      hH_eq hH_deg
  · push Not at hH_deg
    obtain ⟨wstar, hwstarH, hwstar_lt⟩ := hH_deg
    have hlow_uniq := card_degree_lt_sigma_le_one G
    have hother_deg : ∀ x ∈ H, x ≠ wstar → 5 ≤ G.degree x := by
      intro x hx hxw
      by_contra hlt5
      have hsub2 : ({wstar, x} : Finset α) ⊆ Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hxw.symm] at hc
      omega
    have hother_degH : ∀ x ∈ H, x ≠ wstar → 3 ≤ (G.neighborFinset x ∩ H).card := by
      intro x hx hxw
      have h1 := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ (by omega) hmax hp hlen
        (by omega) hx (by rw [hσ5]; exact hother_deg x hx hxw)
      rw [hσ5] at h1
      dsimp only [H] at h1 ⊢
      omega
    have hdw_le4 : (G.neighborFinset wstar ∩ H).card ≤ 4 := by
      have hsub : G.neighborFinset wstar ∩ H ⊆ H.erase wstar := fun z hz =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset wstar z).mp (Finset.mem_inter.mp hz).1).ne.symm,
          (Finset.mem_inter.mp hz).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwstarH] at hc
      omega
    have hdw_pos : 1 ≤ (G.neighborFinset wstar ∩ H).card := by
      have h_er : 0 < (H.erase wstar).card := by rw [Finset.card_erase_of_mem hwstarH]; omega
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp h_er
      obtain ⟨hz₀w, hz₀H⟩ := Finset.mem_erase.mp hz₀
      have hHw : complComp G p wstar = H := complComp_eq_of_mem' hwstarH
      rw [← hHw] at hz₀H
      obtain ⟨q, hq_supp⟩ := (Finset.mem_filter.mp hz₀H).2
      have hw_adj : ∃ m ∈ H, G.Adj wstar m := by
        cases q with
        | nil => exact absurd rfl hz₀w.symm
        | @cons _ m _ hwm _ =>
            have hm_nmem : m ∉ p.support := hq_supp m (List.mem_cons_of_mem _ (Walk.start_mem_support _))
            have hm_comp : m ∈ complComp G p wstar := complComp_adj_mem (mem_complComp_self G (complComp_disjoint_support hwstarH)) hm_nmem hwm
            exact ⟨m, hHw ▸ hm_comp, hwm⟩
      obtain ⟨m, hmH, hwm⟩ := hw_adj
      exact Finset.card_pos.mpr ⟨m, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wstar m).mpr hwm, hmH⟩⟩
    by_cases hdw1 : (G.neighborFinset wstar ∩ H).card = 1
    · -- Subcase A: deg_H(w*) = 1
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hdw1
      have hu₁_mem : u₁ ∈ G.neighborFinset wstar ∩ H := hu₁_eq ▸ Finset.mem_singleton_self u₁
      have hwu₁ : G.Adj wstar u₁ := (G.mem_neighborFinset wstar u₁).mp (Finset.mem_inter.mp hu₁_mem).1
      have hu₁H : u₁ ∈ H := (Finset.mem_inter.mp hu₁_mem).2
      let R := (H.erase wstar).erase u₁
      have hu₁_er : u₁ ∈ H.erase wstar := Finset.mem_erase.mpr ⟨hwu₁.ne.symm, hu₁H⟩
      have hR_card : R.card = 3 := by
        rw [Finset.card_erase_of_mem hu₁_er, Finset.card_erase_of_mem hwstarH]
        omega
      have hR_sub : R ⊆ secondNeighbors G wstar ∩ H := by
        intro z hz
        obtain ⟨hzu₁, hzw_er⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzw, hzH⟩ := Finset.mem_erase.mp hzw_er
        have hnwz : ¬ G.Adj wstar z := fun hwz => by
          have hm : z ∈ G.neighborFinset wstar ∩ H :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wstar z).mpr hwz, hzH⟩
          rw [hu₁_eq, Finset.mem_singleton] at hm
          exact hzu₁ hm
        have hdz3 := hother_degH z hzH hzw
        have hu₁z : G.Adj u₁ z := by
          by_contra hnu₁z
          have hsub : G.neighborFinset z ∩ H ⊆ R.erase z := by
            intro t ht
            obtain ⟨ht_nbr, htH⟩ := Finset.mem_inter.mp ht
            have hzt : G.Adj z t := (G.mem_neighborFinset z t).mp ht_nbr
            have htw : t ≠ wstar := fun heq => hnwz (heq ▸ hzt.symm)
            have htu₁ : t ≠ u₁ := fun heq => hnu₁z (heq ▸ hzt.symm)
            exact Finset.mem_erase.mpr ⟨hzt.ne.symm,
              Finset.mem_erase.mpr ⟨htu₁, Finset.mem_erase.mpr ⟨htw, htH⟩⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz, hR_card] at hc
          omega
        exact Finset.mem_inter.mpr
          ⟨mem_secondNeighbors.mpr ⟨hzw, hnwz, u₁, hwu₁, hu₁z⟩, hzH⟩
      have hdeg_w : G.degree wstar = (G.neighborFinset wstar ∩ H).card + (pathNbrs G p wstar).card := by
        rw [complComp_deg_eq_add_pathNbrs hwstarH, complComp_filter_eq_inter]
      have hw_d3 := hδ3 wstar
      have hdP2 : 2 ≤ (pathNbrs G p wstar).card := by omega
      have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hwstarH (by omega)
      have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) wstar
      have hcR := Finset.card_le_card hR_sub
      rw [hσ5] at hpart
      dsimp only [H, A] at hpart hcR ⊢
      omega
    · by_cases hdw3 : 3 ≤ (G.neighborFinset wstar ∩ H).card
      · -- Subcase B: deg_H(w*) ≥ 3
        have hdegH_all : ∀ v ∈ H, 3 ≤ (G.neighborFinset v ∩ H).card := fun v hv => by
          by_cases hvw : v = wstar
          · exact hvw ▸ hdw3
          · exact hother_degH v hv hvw
        by_cases hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y
        · exact not_clique_complComp_of_card_eq_sigma G hG h2c hσ (by omega) hmax hp hlen hw₀
            hcl (by rw [hσ5]; exact hH_eq)
        · push Not at hcl
          obtain ⟨u, huH, u', hu'H, huu', hnuu'⟩ := hcl
          have hdu_lt : (G.neighborFinset u ∩ H).card < 4 := by
            have hsub : G.neighborFinset u ∩ H ⊆ (H.erase u).erase u' := fun z hz => by
              obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
              have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
              exact Finset.mem_erase.mpr ⟨fun heq => hnuu' (heq ▸ huz),
                Finset.mem_erase.mpr ⟨huz.ne.symm, hzH⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huu'.symm, hu'H⟩),
              Finset.card_erase_of_mem huH, hH_eq] at hc
            omega
          have hore : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ G.Adj x y →
              H.card + 1 ≤ (G.neighborFinset x ∩ H).card + (G.neighborFinset y ∩ H).card := by
            intro x hx y hy _ _
            have := hdegH_all x hx
            have := hdegH_all y hy
            omega
          have hham : ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
              ∃ q : G.Walk x y, q.IsPath ∧ q.length + 1 = H.card ∧ ∀ z ∈ q.support, z ∈ H :=
            fun x hx y hy hxy => exists_hamiltonian_path_between_of_ore G (by dsimp only [H]; omega) hore hx hy hxy
          have hA2 : 2 ≤ A.card := attach_card_ge_two_of_two_connected hG h2c hmax hp hlen hw₀
          have hno_heavy : ∀ v ∈ H,
              ¬ 5 ≤ (privAttach G p H v).card * (4 - (G.neighborFinset v ∩ H).card) := by
            intro v hv hmul
            have hdv3 := hdegH_all v hv
            have hdv_le4 : (G.neighborFinset v ∩ H).card ≤ 4 := by
              have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
                Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
                  (Finset.mem_inter.mp hz).2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hv, hH_eq] at hc
              omega
            by_cases hdv4 : (G.neighborFinset v ∩ H).card = 4
            · rw [hdv4] at hmul; omega
            · have hdv3_eq : (G.neighborFinset v ∩ H).card = 3 := by omega
              rw [hdv3_eq] at hmul
              have hpriv5 : 5 ≤ (privAttach G p H v).card := by omega
              have hdiff_card : (H.erase v \ (G.neighborFinset v ∩ H)).card = 1 := by
                have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := fun z hz =>
                  Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
                    (Finset.mem_inter.mp hz).2⟩
                rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hv, hH_eq, hdv3_eq]
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (H.erase v \ (G.neighborFinset v ∩ H)).card)
              obtain ⟨hz_er, hz_nN⟩ := Finset.mem_sdiff.mp hz
              obtain ⟨hzv, hzH⟩ := Finset.mem_erase.mp hz_er
              have hnvz : ¬ G.Adj v z := fun hvz =>
                hz_nN (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v z).mpr hvz, hzH⟩)
              have hNv_sub : G.neighborFinset v ∩ H ⊆ (H.erase v).erase z := fun t ht => by
                obtain ⟨ht_nbr, htH⟩ := Finset.mem_inter.mp ht
                have hvt : G.Adj v t := (G.mem_neighborFinset v t).mp ht_nbr
                exact Finset.mem_erase.mpr ⟨fun heq => hnvz (heq ▸ hvt),
                  Finset.mem_erase.mpr ⟨hvt.ne.symm, htH⟩⟩
              have hNz_sub : G.neighborFinset z ∩ H ⊆ (H.erase v).erase z := fun t ht => by
                obtain ⟨ht_nbr, htH⟩ := Finset.mem_inter.mp ht
                have hzt : G.Adj z t := (G.mem_neighborFinset z t).mp ht_nbr
                exact Finset.mem_erase.mpr ⟨hzt.ne.symm,
                  Finset.mem_erase.mpr ⟨fun heq => hnvz (heq ▸ hzt.symm), htH⟩⟩
              have hinter_pos : 0 < ((G.neighborFinset v ∩ H) ∩ (G.neighborFinset z ∩ H)).card := by
                have h1 := Finset.card_le_card (Finset.union_subset hNv_sub hNz_sub)
                have h2 := Finset.card_union_add_card_inter (G.neighborFinset v ∩ H) (G.neighborFinset z ∩ H)
                have h3 := Finset.card_erase_add_one hz_er
                have h4 := Finset.card_erase_add_one hv
                have hdz3 := hdegH_all z hzH
                omega
              obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
              obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
              have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw1).1
              have hwz : G.Adj w z := ((G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw2).1).symm
              have hz_N2 : z ∈ secondNeighbors G v ∩ H :=
                Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hzv, hnvz, w, hvw, hwz⟩, hzH⟩
              have hn2H1 : 1 ≤ (secondNeighbors G v ∩ H).card := Finset.card_pos.mpr ⟨z, hz_N2⟩
              have hpriv_sub : privAttach G p H v ⊆ pathNbrs G p v := fun x hx => by
                obtain ⟨hxA, hvx, _⟩ := mem_privAttach.mp hx
                exact mem_pathNbrs.mpr ⟨hvx, (mem_attachSet.mp hxA).1⟩
              have hdP5 : 5 ≤ (pathNbrs G p v).card := hpriv5.trans (Finset.card_le_card hpriv_sub)
              have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hv (by omega)
              have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) v
              rw [hσ5] at hpart
              dsimp only [H, A] at hpart hm12 hn2H1 ⊢
              omega
          refine not_nonclique_complComp_of_card_eq_sigma_of_common_nbr_degH G hG hσ (by omega)
            hmax hp hlen hw₀ (by rw [hσ5]; exact hH_eq)
            (fun v hv => by rw [hσ5]; have := hdegH_all v hv; dsimp only [H] at this ⊢; omega) hham hA2 huH
            (fun v hv hv_heavy => by rw [hσ5] at hv_heavy; exact absurd hv_heavy (hno_heavy v hv))
            (Or.inr (by rw [hσ5]; dsimp only [H] at hdu_lt ⊢; omega))
      · -- Subcase C: deg_H(w*) = 2
        have hdw2 : (G.neighborFinset wstar ∩ H).card = 2 := by omega
        obtain ⟨u₁, u₂, hu₁₂, hN_eq⟩ := Finset.card_eq_two.mp hdw2
        have hu₁_mem : u₁ ∈ G.neighborFinset wstar ∩ H := hN_eq ▸ Finset.mem_insert_self u₁ _
        have hu₂_mem : u₂ ∈ G.neighborFinset wstar ∩ H :=
          hN_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        have hwu₁ : G.Adj wstar u₁ := (G.mem_neighborFinset wstar u₁).mp (Finset.mem_inter.mp hu₁_mem).1
        have hwu₂ : G.Adj wstar u₂ := (G.mem_neighborFinset wstar u₂).mp (Finset.mem_inter.mp hu₂_mem).1
        have hu₁H : u₁ ∈ H := (Finset.mem_inter.mp hu₁_mem).2
        have hu₂H : u₂ ∈ H := (Finset.mem_inter.mp hu₂_mem).2
        have hu₁w : u₁ ≠ wstar := hwu₁.ne.symm
        have hu₂w : u₂ ≠ wstar := hwu₂.ne.symm
        let R := (H.erase wstar) \ {u₁, u₂}
        have hsub_N : {u₁, u₂} ⊆ H.erase wstar := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_erase.mpr ⟨hu₁w, hu₁H⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_erase.mpr ⟨hu₂w, hu₂H⟩
        have hR_card : R.card = 2 := by
          rw [Finset.card_sdiff_of_subset hsub_N, Finset.card_erase_of_mem hwstarH, hH_eq,
            Finset.card_pair hu₁₂]
        obtain ⟨u₃, u₄, hu₃₄, hR_eq⟩ := Finset.card_eq_two.mp hR_card
        have hu₃R : u₃ ∈ R := hR_eq ▸ Finset.mem_insert_self u₃ _
        have hu₄R : u₄ ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₄)
        have hu₃w : u₃ ≠ wstar := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₃R).1).1
        have hu₃H : u₃ ∈ H := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₃R).1).2
        have hu₃₁ : u₃ ≠ u₁ := fun heq => (Finset.mem_sdiff.mp hu₃R).2 (heq ▸ Finset.mem_insert_self _ _)
        have hu₃₂ : u₃ ≠ u₂ := fun heq =>
          (Finset.mem_sdiff.mp hu₃R).2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hu₄w : u₄ ≠ wstar := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₄R).1).1
        have hu₄H : u₄ ∈ H := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu₄R).1).2
        have hu₄₁ : u₄ ≠ u₁ := fun heq => (Finset.mem_sdiff.mp hu₄R).2 (heq ▸ Finset.mem_insert_self _ _)
        have hu₄₂ : u₄ ≠ u₂ := fun heq =>
          (Finset.mem_sdiff.mp hu₄R).2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hnw₃ : ¬ G.Adj wstar u₃ := fun hadj => by
          have hm : u₃ ∈ G.neighborFinset wstar ∩ H :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wstar u₃).mpr hadj, hu₃H⟩
          rw [hN_eq] at hm
          rcases Finset.mem_insert.mp hm with heq | heq'
          · exact hu₃₁ heq
          · exact hu₃₂ (Finset.mem_singleton.mp heq')
        have hnw₄ : ¬ G.Adj wstar u₄ := fun hadj => by
          have hm : u₄ ∈ G.neighborFinset wstar ∩ H :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wstar u₄).mpr hadj, hu₄H⟩
          rw [hN_eq] at hm
          rcases Finset.mem_insert.mp hm with heq | heq'
          · exact hu₄₁ heq
          · exact hu₄₂ (Finset.mem_singleton.mp heq')
        have hH_eq5 : ∀ z ∈ H, z = wstar ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = u₄ := by
          intro z hz
          by_cases hzw : z = wstar
          · exact Or.inl hzw
          · by_cases hz₁₂ : z ∈ ({u₁, u₂} : Finset α)
            · rcases Finset.mem_insert.mp hz₁₂ with rfl | hz'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hz')))
            · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzw, hz⟩, hz₁₂⟩
              rw [hR_eq] at hzR
              rcases Finset.mem_insert.mp hzR with rfl | hz'
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hz'))))
        have hu₃_N_eq : G.neighborFinset u₃ ∩ H = {u₁, u₂, u₄} := by
          have hsub : G.neighborFinset u₃ ∩ H ⊆ {u₁, u₂, u₄} := fun z hz => by
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
            have hu₃z : G.Adj u₃ z := (G.mem_neighborFinset u₃ z).mp hz_nbr
            rcases hH_eq5 z hzH with rfl | rfl | rfl | rfl | rfl
            · exact absurd hu₃z.symm hnw₃
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact absurd rfl hu₃z.ne
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          refine Finset.eq_of_subset_of_card_le hsub ?_
          have hpair : ({u₁, u₂, u₄} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hu₁₂ rfl
              · exact hu₄₁ rfl), Finset.card_pair hu₄₂.symm]
          have h3 := hother_degH u₃ hu₃H hu₃w
          omega
        have hu₄_N_eq : G.neighborFinset u₄ ∩ H = {u₁, u₂, u₃} := by
          have hsub : G.neighborFinset u₄ ∩ H ⊆ {u₁, u₂, u₃} := fun z hz => by
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
            have hu₄z : G.Adj u₄ z := (G.mem_neighborFinset u₄ z).mp hz_nbr
            rcases hH_eq5 z hzH with rfl | rfl | rfl | rfl | rfl
            · exact absurd hu₄z.symm hnw₄
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact absurd rfl hu₄z.ne
          refine Finset.eq_of_subset_of_card_le hsub ?_
          have hpair : ({u₁, u₂, u₃} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hu₁₂ rfl
              · exact hu₃₁ rfl), Finset.card_pair hu₃₂.symm]
          have h4 := hother_degH u₄ hu₄H hu₄w
          omega
        have hu₃₁_adj : G.Adj u₃ u₁ :=
          (G.mem_neighborFinset u₃ u₁).mp (Finset.mem_inter.mp
            (hu₃_N_eq ▸ Finset.mem_insert_self _ _)).1
        have hu₃₂_adj : G.Adj u₃ u₂ :=
          (G.mem_neighborFinset u₃ u₂).mp (Finset.mem_inter.mp
            (hu₃_N_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
        have hu₃₄_adj : G.Adj u₃ u₄ :=
          (G.mem_neighborFinset u₃ u₄).mp (Finset.mem_inter.mp
            (hu₃_N_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
        have hu₄₁_adj : G.Adj u₄ u₁ :=
          (G.mem_neighborFinset u₄ u₁).mp (Finset.mem_inter.mp
            (hu₄_N_eq ▸ Finset.mem_insert_self _ _)).1
        have hu₄₂_adj : G.Adj u₄ u₂ :=
          (G.mem_neighborFinset u₄ u₂).mp (Finset.mem_inter.mp
            (hu₄_N_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
        -- Explicit length-4 paths in H for every distinct pair except {u₁, u₂}
        have hpath4_pair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
            ¬ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) →
            ∃ q : G.Walk x y, q.IsPath ∧ q.length = 4 ∧ ∀ z ∈ q.support, z ∈ H := by
          intro x hx y hy hxy hnot12
          have mk_rev : ∀ {s t : α},
              (∃ q : G.Walk s t, q.IsPath ∧ q.length = 4 ∧ ∀ z ∈ q.support, z ∈ H) →
              ∃ q : G.Walk t s, q.IsPath ∧ q.length = 4 ∧ ∀ z ∈ q.support, z ∈ H := by
            rintro s t ⟨q, hqp, hql, hqs⟩
            exact ⟨q.reverse, hqp.reverse, by simpa using hql, fun z hz => hqs z (by simpa using hz)⟩
          have hw_u1 := walk5_isPath hwu₂ hu₃₂_adj.symm hu₃₄_adj hu₄₁_adj
            hu₂w.symm hu₃w.symm hu₄w.symm hu₁w.symm hu₃₂.symm hu₄₂.symm hu₁₂.symm
            hu₃₄ hu₃₁ hu₄₁ hwstarH hu₂H hu₃H hu₄H hu₁H
          have hw_u2 := walk5_isPath hwu₁ hu₃₁_adj.symm hu₃₄_adj hu₄₂_adj
            hu₁w.symm hu₃w.symm hu₄w.symm hu₂w.symm hu₃₁.symm hu₄₁.symm hu₁₂
            hu₃₄ hu₃₂ hu₄₂ hwstarH hu₁H hu₃H hu₄H hu₂H
          have hw_u3 := walk5_isPath hwu₁ hu₄₁_adj.symm hu₄₂_adj hu₃₂_adj.symm
            hu₁w.symm hu₄w.symm hu₂w.symm hu₃w.symm hu₄₁.symm hu₁₂ hu₃₁.symm
            hu₄₂ hu₃₄.symm hu₃₂.symm hwstarH hu₁H hu₄H hu₂H hu₃H
          have hw_u4 := walk5_isPath hwu₁ hu₃₁_adj.symm hu₃₂_adj hu₄₂_adj.symm
            hu₁w.symm hu₃w.symm hu₂w.symm hu₄w.symm hu₃₁.symm hu₁₂ hu₄₁.symm
            hu₃₂ hu₃₄ hu₄₂.symm hwstarH hu₁H hu₃H hu₂H hu₄H
          have hu1_u3 := walk5_isPath hwu₁.symm hwu₂ hu₄₂_adj.symm hu₃₄_adj.symm
            hu₁w hu₁₂ hu₄₁.symm hu₃₁.symm hu₂w.symm hu₄w.symm hu₃w.symm
            hu₄₂.symm hu₃₂.symm hu₃₄.symm hu₁H hwstarH hu₂H hu₄H hu₃H
          have hu1_u4 := walk5_isPath hwu₁.symm hwu₂ hu₃₂_adj.symm hu₃₄_adj
            hu₁w hu₁₂ hu₃₁.symm hu₄₁.symm hu₂w.symm hu₃w.symm hu₄w.symm
            hu₃₂.symm hu₄₂.symm hu₃₄ hu₁H hwstarH hu₂H hu₃H hu₄H
          have hu2_u3 := walk5_isPath hwu₂.symm hwu₁ hu₄₁_adj.symm hu₃₄_adj.symm
            hu₂w hu₁₂.symm hu₄₂.symm hu₃₂.symm hu₁w.symm hu₄w.symm hu₃w.symm
            hu₄₁.symm hu₃₁.symm hu₃₄.symm hu₂H hwstarH hu₁H hu₄H hu₃H
          have hu2_u4 := walk5_isPath hwu₂.symm hwu₁ hu₃₁_adj.symm hu₃₄_adj
            hu₂w hu₁₂.symm hu₃₂.symm hu₄₂.symm hu₁w.symm hu₃w.symm hu₄w.symm
            hu₃₁.symm hu₄₁.symm hu₃₄ hu₂H hwstarH hu₁H hu₃H hu₄H
          have hu3_u4 := walk5_isPath hu₃₁_adj hwu₁.symm hwu₂ hu₄₂_adj.symm
            hu₃₁ hu₃w hu₃₂ hu₃₄ hu₁w hu₁₂ hu₄₁.symm
            hu₂w.symm hu₄w.symm hu₄₂.symm hu₃H hu₁H hwstarH hu₂H hu₄H
          rcases hH_eq5 x hx with rfl | rfl | rfl | rfl | rfl <;>
          rcases hH_eq5 y hy with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hw_u1
          · exact hw_u2
          · exact hw_u3
          · exact hw_u4
          · exact mk_rev hw_u1
          · exact absurd rfl hxy
          · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot12
          · exact hu1_u3
          · exact hu1_u4
          · exact mk_rev hw_u2
          · exact absurd (Or.inr ⟨rfl, rfl⟩) hnot12
          · exact absurd rfl hxy
          · exact hu2_u3
          · exact hu2_u4
          · exact mk_rev hw_u3
          · exact mk_rev hu1_u3
          · exact mk_rev hu2_u3
          · exact absurd rfl hxy
          · exact hu3_u4
          · exact mk_rev hw_u4
          · exact mk_rev hu1_u4
          · exact mk_rev hu2_u4
          · exact mk_rev hu3_u4
          · exact absurd rfl hxy
        have hpath4_from : ∀ v ∈ H, ∃ v' ∈ H, ∃ q : G.Walk v v',
            q.IsPath ∧ q.length = 4 ∧ ∀ z ∈ q.support, z ∈ H := by
          intro v hv
          rcases hH_eq5 v hv with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq
          · rw [hv_eq]
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair wstar hwstarH u₁ hu₁H hu₁w.symm
              (fun h => h.elim (fun h1 => hu₁w.symm h1.1) (fun h2 => hu₂w.symm h2.1))
            exact ⟨u₁, hu₁H, q, hqp, hql, hqs⟩
          · rw [hv_eq]
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair u₁ hu₁H u₃ hu₃H hu₃₁.symm
              (fun h => h.elim (fun h1 => hu₃₂ h1.2) (fun h2 => hu₁₂ h2.1))
            exact ⟨u₃, hu₃H, q, hqp, hql, hqs⟩
          · rw [hv_eq]
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair u₂ hu₂H u₃ hu₃H hu₃₂.symm
              (fun h => h.elim (fun h1 => hu₁₂ h1.1.symm) (fun h2 => hu₃₁ h2.2))
            exact ⟨u₃, hu₃H, q, hqp, hql, hqs⟩
          · rw [hv_eq]
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair u₃ hu₃H u₄ hu₄H hu₃₄
              (fun h => h.elim (fun h1 => hu₃₁ h1.1) (fun h2 => hu₃₂ h2.1))
            exact ⟨u₄, hu₄H, q, hqp, hql, hqs⟩
          · rw [hv_eq]
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair u₄ hu₄H u₃ hu₃H hu₃₄.symm
              (fun h => h.elim (fun h1 => hu₄₁ h1.1) (fun h2 => hu₄₂ h2.1))
            exact ⟨u₃, hu₃H, q, hqp, hql, hqs⟩
        -- Bounds on U₁₂, privAttach(w*), privAttach(u₃), privAttach(u₄)
        let U12 := A.filter fun x => ∀ z ∈ H, G.Adj z x → z = u₁ ∨ z = u₂
        have hU12_sub : U12 ⊆ secondNeighbors G wstar ∩ A := by
          intro x hx
          obtain ⟨hxA, honly⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx_supp, z, hzH, hzx⟩ := mem_attachSet.mp hxA
          have hxw : x ≠ wstar := fun heq => complComp_disjoint_support hwstarH (heq ▸ hx_supp)
          have hnwx : ¬ G.Adj wstar x := fun hwx => by
            rcases honly wstar hwstarH hwx with rfl | rfl <;> [exact hu₁w rfl; exact hu₂w rfl]
          have hwz : G.Adj wstar z := by
            rcases honly z hzH hzx with rfl | rfl <;> [exact hwu₁; exact hwu₂]
          exact Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hxw, hnwx, z, hwz, hzx⟩, hxA⟩
        have hwstar_N2H : {u₃, u₄} ⊆ secondNeighbors G wstar ∩ H := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hu₃w, hnw₃, u₁, hwu₁, hu₃₁_adj.symm⟩, hu₃H⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_inter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hu₄w, hnw₄, u₁, hwu₁, hu₄₁_adj.symm⟩, hu₄H⟩
        have hwstar_degP : 1 ≤ (pathNbrs G p wstar).card := by
          have hdeg_w : G.degree wstar = (G.neighborFinset wstar ∩ H).card + (pathNbrs G p wstar).card := by
            rw [complComp_deg_eq_add_pathNbrs hwstarH, complComp_filter_eq_inter]
          have hd3 := hδ3 wstar
          omega
        have hU12_card : U12.card ≤ 1 := by
          have hc1 := Finset.card_le_card hU12_sub
          have hc2 := Finset.card_le_card hwstar_N2H
          rw [Finset.card_pair hu₃₄] at hc2
          have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hwstarH hwstar_degP
          have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) wstar
          rw [hσ5] at hpart
          dsimp only [H, A] at hc1 hc2 hm12 hpart ⊢
          omega
        have hwstar_priv_card : (privAttach G p H wstar).card ≤ 2 := by
          have hc2 := Finset.card_le_card hwstar_N2H
          rw [Finset.card_pair hu₃₄] at hc2
          have hpriv_sub : privAttach G p H wstar ⊆ pathNbrs G p wstar := fun x hx => by
            obtain ⟨hxA, hwx, _⟩ := mem_privAttach.mp hx
            exact mem_pathNbrs.mpr ⟨hwx, (mem_attachSet.mp hxA).1⟩
          have hcp := Finset.card_le_card hpriv_sub
          have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hwstarH hwstar_degP
          have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) wstar
          rw [hσ5] at hpart
          dsimp only [H, A] at hc2 hcp hm12 hpart ⊢
          omega
        have hu4_priv_card : (privAttach G p H u₄).card ≤ 1 := by
          have hw_N2 : wstar ∈ secondNeighbors G u₃ ∩ H :=
            Finset.mem_inter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hu₃w.symm, fun h => hnw₃ h.symm, u₁, hu₃₁_adj, hwu₁.symm⟩, hwstarH⟩
          have hn2H1 : 1 ≤ (secondNeighbors G u₃ ∩ H).card := Finset.card_pos.mpr ⟨wstar, hw_N2⟩
          have hu4_sub : privAttach G p H u₄ ⊆ secondNeighbors G u₃ ∩ A := by
            intro x hx
            obtain ⟨hxA, hu₄x, huniq⟩ := mem_privAttach.mp hx
            have hxu3 : x ≠ u₃ := fun heq => complComp_disjoint_support hu₃H (heq ▸ (mem_attachSet.mp hxA).1)
            have hnu3x : ¬ G.Adj u₃ x := fun h => hu₃₄ (huniq u₃ hu₃H h)
            exact Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hxu3, hnu3x, u₄, hu₃₄_adj, hu₄x⟩, hxA⟩
          have hc4 := Finset.card_le_card hu4_sub
          have hdeg_u3 : G.degree u₃ = (G.neighborFinset u₃ ∩ H).card + (pathNbrs G p u₃).card := by
            rw [complComp_deg_eq_add_pathNbrs hu₃H, complComp_filter_eq_inter]
          have hd3_ge5 := hother_deg u₃ hu₃H hu₃w
          have hu3_degH : (G.neighborFinset u₃ ∩ H).card = 3 := by
            rw [hu₃_N_eq, Finset.card_insert_of_notMem (fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hu₁₂ rfl
              · exact hu₄₁ rfl), Finset.card_pair hu₄₂.symm]
          have hdP3 : 2 ≤ (pathNbrs G p u₃).card := by omega
          have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hu₃H (by omega)
          have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) u₃
          rw [hσ5] at hpart
          dsimp only [H, A] at hn2H1 hc4 hm12 hpart ⊢
          omega
        have hu3_priv_card : (privAttach G p H u₃).card ≤ 1 := by
          have hw_N2 : wstar ∈ secondNeighbors G u₄ ∩ H :=
            Finset.mem_inter.mpr
              ⟨mem_secondNeighbors.mpr ⟨hu₄w.symm, fun h => hnw₄ h.symm, u₁, hu₄₁_adj, hwu₁.symm⟩, hwstarH⟩
          have hn2H1 : 1 ≤ (secondNeighbors G u₄ ∩ H).card := Finset.card_pos.mpr ⟨wstar, hw_N2⟩
          have hu3_sub : privAttach G p H u₃ ⊆ secondNeighbors G u₄ ∩ A := by
            intro x hx
            obtain ⟨hxA, hu₃x, huniq⟩ := mem_privAttach.mp hx
            have hxu4 : x ≠ u₄ := fun heq => complComp_disjoint_support hu₄H (heq ▸ (mem_attachSet.mp hxA).1)
            have hnu4x : ¬ G.Adj u₄ x := fun h => hu₃₄.symm (huniq u₄ hu₄H h)
            exact Finset.mem_inter.mpr ⟨mem_secondNeighbors.mpr ⟨hxu4, hnu4x, u₃, hu₃₄_adj.symm, hu₃x⟩, hxA⟩
          have hc3 := Finset.card_le_card hu3_sub
          have hdeg_u4 : G.degree u₄ = (G.neighborFinset u₄ ∩ H).card + (pathNbrs G p u₄).card := by
            rw [complComp_deg_eq_add_pathNbrs hu₄H, complComp_filter_eq_inter]
          have hd4_ge5 := hother_deg u₄ hu₄H hu₄w
          have hu4_degH : (G.neighborFinset u₄ ∩ H).card = 3 := by
            rw [hu₄_N_eq, Finset.card_insert_of_notMem (fun hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hu₁₂ rfl
              · exact hu₃₁ rfl), Finset.card_pair hu₃₂.symm]
          have hdP4 : 2 ≤ (pathNbrs G p u₄).card := by omega
          have hm12 := card_M1_union_M2_ge_degP_add_one hmax hp hlen hu₄H (by omega)
          have hpart := card_N2H_add_pathN2_add_N2A_le_sigma G hG hσ (p := p) (w₀ := w₀) u₄
          rw [hσ5] at hpart
          dsimp only [H, A] at hn2H1 hc3 hm12 hpart ⊢
          omega
        -- Gap lower bound
        have hA2 : 2 ≤ A.card := attach_card_ge_two_of_two_connected hG h2c hmax hp hlen hw₀
        let m := A.card
        let I := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A
        have hI_sub : I ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
        have hI_mem : ∀ i ∈ I, p.getVert i ∈ A := fun i hi => (Finset.mem_filter.mp hi).2
        have hI_card : I.card = m := by
          refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
          · intro i hi; exact hI_mem i hi
          · intro i hi j hj heq
            have hi_le : i ≤ p.length := by
              have := Finset.mem_range.mp (hI_sub hi); omega
            have hj_le : j ≤ p.length := by
              have := Finset.mem_range.mp (hI_sub hj); omega
            exact getVert_inj_of_isPath hp hi_le hj_le heq
          · intro x hx
            obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hx).1
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
        let e : Fin m ↪o ℕ := I.orderEmbOfFin hI_card
        have he_mem : ∀ r : Fin m, e r ∈ I := fun r => I.orderEmbOfFin_mem hI_card r
        have he_bounds : ∀ r : Fin m, e r ≤ L := fun r => by
          have := Finset.mem_range.mp (hI_sub (he_mem r)); omega
        let Bad : Finset (Fin (m - 1)) := Finset.univ.filter fun r =>
          p.getVert (e ⟨r.1, by omega⟩) ∈ privAttach G p H wstar ∧
          p.getVert (e ⟨r.1 + 1, by omega⟩) ∈ privAttach G p H wstar
        have hBad_card : Bad.card ≤ (privAttach G p H wstar).card - 1 := by
          by_cases hne : Bad.Nonempty
          · obtain ⟨r₀, hr₀⟩ := hne
            have hx_priv := (Finset.mem_filter.mp hr₀).2.1
            let S_idx : Finset ℕ := I.filter fun i => p.getVert i ∈ privAttach G p H wstar
            have hS_ne : S_idx.Nonempty := ⟨e ⟨r₀.1, by omega⟩, Finset.mem_filter.mpr ⟨he_mem _, hx_priv⟩⟩
            let imin := S_idx.min' hS_ne
            have himin_priv : p.getVert imin ∈ privAttach G p H wstar :=
              (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
            have hinj : Bad.card ≤ ((privAttach G p H wstar).erase (p.getVert imin)).card := by
              refine Finset.card_le_card_of_injOn (fun r => p.getVert (e ⟨r.1 + 1, by omega⟩)) ?_ ?_
              · intro r hr
                have hr_pr := (Finset.mem_filter.mp hr).2
                have himin_le : imin ≤ e ⟨r.1, by omega⟩ := Finset.min'_le S_idx _
                  (Finset.mem_filter.mpr ⟨he_mem _, hr_pr.1⟩)
                have hlt : imin < e ⟨r.1 + 1, by omega⟩ :=
                  lt_of_le_of_lt himin_le (e.strictMono (by simp [Fin.lt_def]))
                have himin_p : imin ≤ p.length := by
                  have := Finset.mem_range.mp (hI_sub (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).1)
                  omega
                have her_p : e ⟨r.1 + 1, by omega⟩ ≤ p.length := by
                  have := he_bounds ⟨r.1 + 1, by omega⟩; omega
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, hr_pr.2⟩
                have := getVert_inj_of_isPath hp her_p himin_p heq
                omega
              · intro r₁ _ r₂ _ heq
                have h1 : e ⟨r₁.1 + 1, by omega⟩ ≤ p.length := by
                  have := he_bounds ⟨r₁.1 + 1, by omega⟩; omega
                have h2 : e ⟨r₂.1 + 1, by omega⟩ ≤ p.length := by
                  have := he_bounds ⟨r₂.1 + 1, by omega⟩; omega
                have he := e.injective (getVert_inj_of_isPath hp h1 h2 heq)
                have hev : (⟨r₁.1 + 1, by omega⟩ : Fin m).1 = (⟨r₂.1 + 1, by omega⟩ : Fin m).1 :=
                  congrArg Fin.val he
                exact Fin.ext (by dsimp only at hev; omega)
            rw [Finset.card_erase_of_mem himin_priv] at hinj
            exact hinj
          · have h0 : Bad = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            rw [h0, Finset.card_empty]
            exact Nat.zero_le _
        have hstart : 5 ≤ e ⟨0, by omega⟩ := by
          obtain ⟨_, u, huH, hua⟩ := mem_attachSet.mp (hI_mem _ (he_mem ⟨0, by omega⟩))
          obtain ⟨_, _, q, hqp, hql, hqs⟩ := hpath4_from u huH
          have hb := index_bounds_of_disjoint_path hmax hp hlen hqp
            (fun z hz => complComp_disjoint_support (hqs z hz)) (by rw [hlen]; exact he_bounds _) hua
          omega
        have hend : e ⟨m - 1, by omega⟩ + 5 ≤ L := by
          obtain ⟨_, u, huH, hua⟩ := mem_attachSet.mp (hI_mem _ (he_mem ⟨m - 1, by omega⟩))
          obtain ⟨_, _, q, hqp, hql, hqs⟩ := hpath4_from u huH
          have hb := index_bounds_of_disjoint_path hmax hp hlen hqp
            (fun z hz => complComp_disjoint_support (hqs z hz)) (by rw [hlen]; exact he_bounds _) hua
          omega
        have hgap_all : ∀ r : Fin (m - 1),
            6 ≤ (e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) + (if r ∈ Bad then 4 else 0) := by
          intro r
          have hlt : e ⟨r.1, by omega⟩ < e ⟨r.1 + 1, by omega⟩ :=
            e.strictMono (by simp [Fin.lt_def])
          by_cases hr : r ∈ Bad
          · simp only [hr, ↓reduceIte]
            have hr_pr := (Finset.mem_filter.mp hr).2
            have hw1 := (mem_privAttach.mp hr_pr.1).2.1
            have hw2 := (mem_privAttach.mp hr_pr.2).2.1
            have hw_nmem : wstar ∉ p.support := complComp_disjoint_support hwstarH
            have hlt_p : e ⟨r.1, by omega⟩ < p.length := by
              have := he_bounds ⟨r.1 + 1, by omega⟩; omega
            have hne_succ : e ⟨r.1 + 1, by omega⟩ ≠ e ⟨r.1, by omega⟩ + 1 := fun heq =>
              longestPath_not_adj_consec_of_not_mem hmax hp hlen hw_nmem hlt_p hw1 (heq ▸ hw2)
            omega
          · simp only [hr, ↓reduceIte]
            let x₁ := p.getVert (e ⟨r.1, by omega⟩)
            let x₂ := p.getVert (e ⟨r.1 + 1, by omega⟩)
            have hx₁A : x₁ ∈ A := hI_mem _ (he_mem ⟨r.1, by omega⟩)
            have hx₂A : x₂ ∈ A := hI_mem _ (he_mem ⟨r.1 + 1, by omega⟩)
            have hx₁₂ : x₁ ≠ x₂ := fun heq => by
              have h1 : e ⟨r.1, by omega⟩ ≤ p.length := by
                have := he_bounds ⟨r.1, by omega⟩; omega
              have h2 : e ⟨r.1 + 1, by omega⟩ ≤ p.length := by
                have := he_bounds ⟨r.1 + 1, by omega⟩; omega
              have := getVert_inj_of_isPath hp h1 h2 heq
              omega
            have hex_good : ∃ v₁ ∈ H, ∃ v₂ ∈ H, G.Adj v₁ x₁ ∧ G.Adj v₂ x₂ ∧ v₁ ≠ v₂ ∧
                ¬ ((v₁ = u₁ ∧ v₂ = u₂) ∨ (v₁ = u₂ ∧ v₂ = u₁)) := by
              by_contra hno
              push Not at hno
              have hb12 : ¬ (x₁ ∈ U12 ∧ x₂ ∈ U12) := fun ⟨h1, h2⟩ => by
                have hsub : ({x₁, x₂} : Finset α) ⊆ U12 := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact h1
                  · rw [Finset.mem_singleton.mp hz']; exact h2
                have hc := Finset.card_le_card hsub
                rw [Finset.card_pair hx₁₂] at hc
                omega
              have hex_priv_same : ∀ (y₁ y₂ : α), y₁ ∈ A → y₂ ∈ A → y₁ ≠ y₂ →
                  (∀ v₁ ∈ H, ∀ v₂ ∈ H, G.Adj v₁ y₁ → G.Adj v₂ y₂ → v₁ ≠ v₂ →
                    (v₁ = u₁ ∧ v₂ = u₂) ∨ (v₁ = u₂ ∧ v₂ = u₁)) →
                  y₁ ∉ U12 → y₁ ∈ privAttach G p H wstar ∧ y₂ ∈ privAttach G p H wstar := by
                intro y₁ y₂ hy₁A hy₂A hy₁₂ hbad hy₁_nU
                have hy₁_nU' : ¬ (y₁ ∈ A ∧ ∀ z ∈ H, G.Adj z y₁ → z = u₁ ∨ z = u₂) := by
                  simpa [U12] using hy₁_nU
                push Not at hy₁_nU'
                obtain ⟨v₁, hv₁H, hv₁y₁, hv₁_n1, hv₁_n2⟩ := hy₁_nU' hy₁A
                obtain ⟨_, v₂, hv₂H, hv₂y₂⟩ := mem_attachSet.mp hy₂A
                have hv_eq : v₁ = v₂ := by
                  by_contra hne
                  rcases hbad v₁ hv₁H v₂ hv₂H hv₁y₁ hv₂y₂ hne with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hv₁_n1 rfl
                  · exact hv₁_n2 rfl
                subst hv_eq
                have hy₂_priv : y₂ ∈ privAttach G p H v₁ := by
                  refine mem_privAttach.mpr ⟨hy₂A, hv₂y₂, fun z hzH hzy₂ => ?_⟩
                  by_contra hzv
                  rcases hbad v₁ hv₁H z hzH hv₁y₁ hzy₂ (fun h => hzv h.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hv₁_n1 rfl
                  · exact hv₁_n2 rfl
                have hy₁_priv : y₁ ∈ privAttach G p H v₁ := by
                  refine mem_privAttach.mpr ⟨hy₁A, hv₁y₁, fun z hzH hzy₁ => ?_⟩
                  by_contra hzv
                  rcases hbad z hzH v₁ hv₁H hzy₁ hv₂y₂ hzv with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact hv₁_n2 rfl
                  · exact hv₁_n1 rfl
                have hv₁_w : v₁ = wstar := by
                  rcases hH_eq5 v₁ hv₁H with hv_w | hv_1 | hv_2 | hv_3 | hv_4
                  · exact hv_w
                  · exact absurd hv_1 hv₁_n1
                  · exact absurd hv_2 hv₁_n2
                  · have hsub2 : ({y₁, y₂} : Finset α) ⊆ privAttach G p H u₃ := by
                      intro t ht
                      rcases Finset.mem_insert.mp ht with rfl | ht'
                      · exact hv_3 ▸ hy₁_priv
                      · rw [Finset.mem_singleton.mp ht']; exact hv_3 ▸ hy₂_priv
                    have hc := Finset.card_le_card hsub2
                    rw [Finset.card_pair hy₁₂] at hc
                    omega
                  · have hsub2 : ({y₁, y₂} : Finset α) ⊆ privAttach G p H u₄ := by
                      intro t ht
                      rcases Finset.mem_insert.mp ht with rfl | ht'
                      · exact hv_4 ▸ hy₁_priv
                      · rw [Finset.mem_singleton.mp ht']; exact hv_4 ▸ hy₂_priv
                    have hc := Finset.card_le_card hsub2
                    rw [Finset.card_pair hy₁₂] at hc
                    omega
                exact ⟨hv₁_w ▸ hy₁_priv, hv₁_w ▸ hy₂_priv⟩
              by_cases hx₁U : x₁ ∈ U12
              · have hx₂_nU : x₂ ∉ U12 := fun h2 => hb12 ⟨hx₁U, h2⟩
                obtain ⟨h2p, h1p⟩ := hex_priv_same x₂ x₁ hx₂A hx₁A hx₁₂.symm
                  (fun a ha b hb hax₂ hbx₁ hab => by
                    rcases hno b hb a ha hbx₁ hax₂ hab.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                    · exact Or.inl ⟨rfl, rfl⟩)
                  hx₂_nU
                exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1p, h2p⟩)
              · obtain ⟨h1p, h2p⟩ := hex_priv_same x₁ x₂ hx₁A hx₂A hx₁₂ hno hx₁U
                exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1p, h2p⟩)
            obtain ⟨v₁, hv₁H, v₂, hv₂H, hv₁x₁, hv₂x₂, hv₁₂, hnot12⟩ := hex_good
            obtain ⟨q, hqp, hql, hqs⟩ := hpath4_pair v₁ hv₁H v₂ hv₂H hv₁₂ hnot12
            have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hqp
              (fun z hz => complComp_disjoint_support (hqs z hz)) hlt
              (by rw [hlen]; exact he_bounds ⟨r.1 + 1, by omega⟩) hv₁x₁ hv₂x₂
            omega
        have hsum_lb : ∑ r : Fin (m - 1), 6 ≤
            ∑ r : Fin (m - 1), ((e ⟨r.1 + 1, by omega⟩ - e ⟨r.1, by omega⟩) +
              (if r ∈ Bad then 4 else 0)) := Finset.sum_le_sum fun r _ => hgap_all r
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_add_distrib,
          orderEmb_sum_sub_eq_eb m (by omega) e (m - 1) (by omega),
          Finset.sum_ite_mem Finset.univ Bad, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul] at hsum_lb
        have h0_le : e ⟨0, by omega⟩ ≤ e ⟨m - 1, by omega⟩ :=
          e.monotone (by simp [Fin.le_def])
        have hL_lower : 6 * m + 5 ≤ L + 1 + 4 * ((privAttach G p H wstar).card - 1) := by
          have hm_eq : (m - 1) * 6 + 11 = 6 * m + 5 := by omega
          omega
        -- Parity cover upper bound rooted at u₃
        have hHu3 : complComp G p u₃ = H := complComp_eq_of_mem' hu₃H
        obtain ⟨B_even, hB_sub_H3, hB_card, hcov⟩ :=
          card_path_le_of_complComp_parity_cover G hG hσ hp hlen (complComp_disjoint_support hu₃H)
        let A_odd := (attachSet G p H).filter fun x => ¬ Even (G.dist u₃ x)
        let A_even_entry := (attachSet G p H).filter fun x =>
          Even (G.dist u₃ x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u₃ b₀ + 1 = G.dist u₃ x
        have hcov' : L + 1 ≤ A_odd.card + (5 - (posEvenDist G u₃ ∩ H).card) +
            (∑ x ∈ A_odd, (5 - (posEvenDist G x ∩ H).card)) +
            (∑ b₀ ∈ B_even, (5 - (posEvenDist G b₀ ∩ H).card)) := by
          simpa only [hHu3, hσ5, A_odd, A_even_entry] using hcov
        have hB_card' : B_even.card ≤ A_even_entry.card := by simpa only [hHu3, A_even_entry] using hB_card
        have hw_N2_u3 : wstar ∈ posEvenDist G u₃ ∩ H := by
          refine Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hu₃w.symm, ?_⟩, hwstarH⟩
          rw [dist_eq_two_of_adj_adj_not_adj' hG hu₃w (fun h => hnw₃ h.symm) hu₃₁_adj hwu₁.symm]
          exact ⟨1, rfl⟩
        have hu3_cap : 1 ≤ (posEvenDist G u₃ ∩ H).card := Finset.card_pos.mpr ⟨wstar, hw_N2_u3⟩
        have hpriv_disj_entry : Disjoint (privAttach G p H wstar) A_even_entry := by
          rw [Finset.disjoint_left]
          intro x hx_priv hx_ent
          obtain ⟨_, _, huniq⟩ := mem_privAttach.mp hx_priv
          obtain ⟨hev, b₀, hb₀H, hb₀x, hdb₀⟩ := (Finset.mem_filter.mp hx_ent).2
          have hb₀_w : b₀ = wstar := huniq b₀ hb₀H hb₀x
          have hdu3w : G.dist u₃ wstar = 2 :=
            dist_eq_two_of_adj_adj_not_adj' hG hu₃w (fun h => hnw₃ h.symm) hu₃₁_adj hwu₁.symm
          rw [hb₀_w, hdu3w] at hdb₀
          rw [← hdb₀] at hev
          exact absurd hev (by decide)
        have hpriv_u12 : ∀ x ∈ privAttach G p H wstar,
            2 ≤ (posEvenDist G x ∩ H).card := by
          intro x hx
          obtain ⟨hxA, hwx, huniq⟩ := mem_privAttach.mp hx
          have hsub2 : ({u₁, u₂} : Finset α) ⊆ posEvenDist G x ∩ H := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzu₁ | hz'
            · rw [hzu₁]
              have hne : u₁ ≠ x := fun heq => complComp_disjoint_support hu₁H (heq ▸ (mem_attachSet.mp hxA).1)
              have hnadj : ¬ G.Adj x u₁ := fun hadj => hu₁w (huniq u₁ hu₁H hadj.symm)
              exact Finset.mem_inter.mpr
                ⟨secondNeighbors_subset_posEvenDist hG x
                  (mem_secondNeighbors.mpr ⟨hne, hnadj, wstar, hwx.symm, hwu₁⟩), hu₁H⟩
            · rw [Finset.mem_singleton.mp hz']
              have hne : u₂ ≠ x := fun heq => complComp_disjoint_support hu₂H (heq ▸ (mem_attachSet.mp hxA).1)
              have hnadj : ¬ G.Adj x u₂ := fun hadj => hu₂w (huniq u₂ hu₂H hadj.symm)
              exact Finset.mem_inter.mpr
                ⟨secondNeighbors_subset_posEvenDist hG x
                  (mem_secondNeighbors.mpr ⟨hne, hnadj, wstar, hwx.symm, hwu₂⟩), hu₂H⟩
          have hc := Finset.card_le_card hsub2
          rw [Finset.card_pair hu₁₂] at hc
          exact hc
        have hodd_sum : A_odd.card + ∑ x ∈ A_odd, (5 - (posEvenDist G x ∩ H).card) ≤
            6 * (A_odd \ privAttach G p H wstar).card + 4 * (A_odd ∩ privAttach G p H wstar).card := by
          have hsplit :
              ∑ x ∈ A_odd, (5 - (posEvenDist G x ∩ H).card) =
                (∑ x ∈ A_odd \ (A_odd ∩ privAttach G p H wstar),
                    (5 - (posEvenDist G x ∩ H).card)) +
                  ∑ x ∈ A_odd ∩ privAttach G p H wstar, (5 - (posEvenDist G x ∩ H).card) :=
            (Finset.sum_sdiff (Finset.inter_subset_left : A_odd ∩ privAttach G p H wstar ⊆ A_odd)).symm
          have hsdiff_eq : A_odd \ (A_odd ∩ privAttach G p H wstar) = A_odd \ privAttach G p H wstar := by
            ext z; simp [Finset.mem_sdiff]
          rw [hsdiff_eq] at hsplit
          have hb1 : ∑ x ∈ A_odd \ privAttach G p H wstar, (5 - (posEvenDist G x ∩ H).card) ≤
              5 * (A_odd \ privAttach G p H wstar).card := by
            calc ∑ x ∈ A_odd \ privAttach G p H wstar, (5 - (posEvenDist G x ∩ H).card)
                ≤ ∑ _x ∈ A_odd \ privAttach G p H wstar, (5 : ℕ) :=
                  Finset.sum_le_sum fun _ _ => by omega
              _ = 5 * (A_odd \ privAttach G p H wstar).card := by
                  rw [Finset.sum_const, smul_eq_mul]; omega
          have hb2 : ∑ x ∈ A_odd ∩ privAttach G p H wstar, (5 - (posEvenDist G x ∩ H).card) ≤
              3 * (A_odd ∩ privAttach G p H wstar).card := by
            calc ∑ x ∈ A_odd ∩ privAttach G p H wstar, (5 - (posEvenDist G x ∩ H).card)
                ≤ ∑ _ ∈ A_odd ∩ privAttach G p H wstar, 3 := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have := hpriv_u12 x (Finset.mem_inter.mp hx).2
                  omega
              _ = 3 * (A_odd ∩ privAttach G p H wstar).card := by rw [Finset.sum_const, smul_eq_mul]; omega
          have hcard_split : (A_odd \ privAttach G p H wstar).card + (A_odd ∩ privAttach G p H wstar).card =
              A_odd.card := Finset.card_sdiff_add_card_inter _ _
          omega
        have hB_sum_le : ∑ b₀ ∈ B_even, (5 - (posEvenDist G b₀ ∩ H).card) ≤ 5 * A_even_entry.card := by
          calc ∑ b₀ ∈ B_even, (5 - (posEvenDist G b₀ ∩ H).card)
              ≤ ∑ _ ∈ B_even, 5 := Finset.sum_le_sum fun _ _ => by omega
            _ = 5 * B_even.card := by rw [Finset.sum_const, smul_eq_mul]; omega
            _ ≤ 5 * A_even_entry.card := Nat.mul_le_mul_left 5 hB_card'
        have hdisj_all : Disjoint (A_odd \ privAttach G p H wstar) A_even_entry := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2 (Finset.mem_filter.mp hx2).2.1
        have hdisj_all2 : Disjoint ((A_odd \ privAttach G p H wstar) ∪ A_even_entry)
            (privAttach G p H wstar) := by
          refine Finset.disjoint_union_left.mpr ⟨?_, hpriv_disj_entry.symm⟩
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 hx2
        have hun_sub : (A_odd \ privAttach G p H wstar) ∪ A_even_entry ∪ privAttach G p H wstar ⊆ A := by
          refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
          · exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
          · exact Finset.filter_subset _ _
          · exact fun x hx => (mem_privAttach.mp hx).1
        have hc_un := Finset.card_le_card hun_sub
        rw [Finset.card_union_of_disjoint hdisj_all2, Finset.card_union_of_disjoint hdisj_all] at hc_un
        have hA_odd_inter_le : (A_odd ∩ privAttach G p H wstar).card ≤ (privAttach G p H wstar).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega

end ComplCompEdgeBounds

end Wowii189
