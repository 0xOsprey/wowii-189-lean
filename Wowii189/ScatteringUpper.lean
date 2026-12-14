module

public import Wowii189.Scattering

/-!
# Upper Scattering-Cut Eliminations and Component Forcing

Extends `Wowii189.Scattering` with sharp upper-range obstructions across all `s` and `σ(G)`:

1. `two_boundary_verts_of_sep_of_two_connected`: in a `2`-connected graph, every `S`-separated
   component `C` with `|C| ≥ 2` and `S` nonempty has at least `2` distinct boundary vertices
   adjacent to `S`.
2. `min_scattering_cut_degS_le_s_sub_one_of_two_mul_ge_sigma`: in a minimum scattering cut `(S, C)`
   of size `s ≥ 2` in a `2`-connected WOWII 189 graph with `σ(G) ≤ 2 * s`, no component vertex can
   be adjacent to every vertex of `S`.
3. `not_hasScatteringCut_of_three_mul_le_sigma_add_five`: for all `s`, if `3 * s ≤ σ(G) + 5` and
   `σ(G) ≤ 2 * s`, no `2`-connected WOWII 189 graph admits an `s`-scattering cut.
4. `not_hasScatteringCut_three_of_sigma_ge_four`: for **all** `σ(G) ≥ 4`, no `2`-connected
   WOWII 189 graph admits a `3`-scattering cut.
5. `two_mul_comp_edges_le_three_mul_s_sigma`: in any minimum scattering cut `(S, C)` of size
   `s ≥ 2`, the total number of edges between `S` and `⋃ r, C r` satisfies `2 * e(S, C) ≤ 3 * s * σ(G)`.
6. `exists_good_comp_card_ge_sigma_of_min_scattering_cut`: in any minimum scattering cut `(S, C)` of
   size `s ≥ 2` with `σ(G) ≥ 4`, some good component (all vertices of degree `≥ σ(G)`) has
   cardinality at least `σ(G)`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ScatteringUpper

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma exists_walk_exit_src_mem_support {G : SimpleGraph α} {C S : Finset α}
    (hC_nbrs : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y ∈ S) :
    ∀ {z u : α} (p : G.Walk z u), z ∈ C → u ∉ C →
      ∃ x ∈ C, ∃ y ∈ S, G.Adj x y ∧ x ∈ p.support
  | _, _, .nil, hz, hu => False.elim (hu hz)
  | z, _, .cons hzm p', hz, hu => by
      rename_i m
      by_cases hm : m ∈ C
      · obtain ⟨x, hx, y, hy, hxy, hxs⟩ :=
          exists_walk_exit_src_mem_support hC_nbrs p' hm hu
        exact ⟨x, hx, y, hy, hxy, List.mem_cons_of_mem _ hxs⟩
      · rcases hC_nbrs z hz m hzm with hmC | hmS
        · exact False.elim (hm hmC)
        · exact ⟨z, hz, m, hmS, hzm, Walk.start_mem_support _⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_induce_ne_to_G {G : SimpleGraph α} {c : α} :
    ∀ {u v : {x : α // x ≠ c}}, (G.induce {x : α | x ≠ c}).Walk u v →
      ∃ q : G.Walk u.1 v.1, c ∉ q.support
  | u, _, .nil => ⟨.nil, fun h => by
      simp only [Walk.support_nil, List.mem_singleton] at h
      exact u.2 h.symm⟩
  | u, _, .cons h q₀ => by
      obtain ⟨q₀', hnc⟩ := walk_induce_ne_to_G q₀
      exact ⟨.cons h q₀', fun hc => by
        rcases List.mem_cons.mp hc with heq | hc'
        · exact u.2 heq.symm
        · exact hnc hc'⟩

omit [Fintype α] in
/-- In a `2`-connected graph, every `S`-separated component `C` of size at least `2` with `S`
nonempty contains at least `2` distinct vertices adjacent to `S`. -/
theorem two_boundary_verts_of_sep_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {S C : Finset α} (hS_ne : S.Nonempty) (hC2 : 2 ≤ C.card)
    (hC_disj : Disjoint C S)
    (hC_nbrs : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y ∈ S) :
    2 ≤ (C.filter fun v => ∃ x ∈ S, G.Adj v x).card := by
  classical
  let B := C.filter fun v => ∃ x ∈ S, G.Adj v x
  by_contra hlt
  change ¬ 2 ≤ B.card at hlt
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hC_ne
    obtain ⟨y, hy⟩ := hS_ne
    have hyC : y ∉ C := Finset.disjoint_right.mp hC_disj hy
    obtain ⟨p⟩ := h z y
    obtain ⟨x, hxC, m, hmS, hxm, _⟩ := exists_walk_exit_src_mem_support hC_nbrs p hz hyC
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxC, m, hmS, hxm⟩
    have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
    omega
  · have hB1 : B.card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hB1
    have huB : u ∈ B := by rw [hu_eq]; exact Finset.mem_singleton_self u
    have huC : u ∈ C := (Finset.mem_filter.mp huB).1
    have hCe_pos : 0 < (C.erase u).card := by
      rw [Finset.card_erase_of_mem huC]
      omega
    obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hCe_pos
    have hzu : z ≠ u := (Finset.mem_erase.mp hz_er).1
    have hzC : z ∈ C := (Finset.mem_erase.mp hz_er).2
    obtain ⟨y, hyS⟩ := hS_ne
    have hyC : y ∉ C := Finset.disjoint_right.mp hC_disj hyS
    have hyu : y ≠ u := fun heq => hyC (heq ▸ huC)
    obtain ⟨q⟩ := (hno_cut u) ⟨z, hzu⟩ ⟨y, hyu⟩
    obtain ⟨p, hnu⟩ := walk_induce_ne_to_G q
    obtain ⟨x, hxC, m, hmS, hxm, hxp⟩ := exists_walk_exit_src_mem_support hC_nbrs p hzC hyC
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxC, m, hmS, hxm⟩
    have hxu : x = u := by
      rw [hu_eq] at hxB
      exact Finset.mem_singleton.mp hxB
    exact hnu (hxu ▸ hxp)

/-- In a minimum scattering cut `(S, C)` of size `s ≥ 2` in a `2`-connected WOWII 189 graph with
`σ(G) ≤ 2 * s`, every component vertex has strictly fewer than `s` neighbors in `S`. -/
theorem min_scattering_cut_degS_le_s_sub_one_of_two_mul_ge_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {s : ℕ} (hs2 : 2 ≤ s) (h2s : secondSmallestDegree G ≤ 2 * s)
    {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {r : Fin (s + 2)} {v : α} (hv : v ∈ C r) :
    (G.neighborFinset v ∩ S).card ≤ s - 1 := by
  classical
  let σ := secondSmallestDegree G
  by_contra hlt
  have hs_le : s ≤ (G.neighborFinset v ∩ S).card := by omega
  have hUS : G.neighborFinset v ∩ S = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hvS : ∀ x ∈ S, G.Adj v x := fun x hx =>
    (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp (hUS.symm ▸ hx)).1
  let R_other : Finset (Fin (s + 2)) := Finset.univ.erase r
  let B : Fin (s + 2) → Finset α := fun q => (C q).filter fun w => ∃ x ∈ S, G.Adj w x
  have hB_sub_N2 : ∀ q ∈ R_other, B q ⊆ secondNeighbors G v := by
    intro q hq w hw
    have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
    have hwC : w ∈ C q := (Finset.mem_filter.mp hw).1
    obtain ⟨x, hxS, hwx⟩ := (Finset.mem_filter.mp hw).2
    have hwv : w ≠ v := fun heq =>
      Finset.disjoint_left.mp (hC_pair q r hqr) hwC (heq ▸ hv)
    have hnvw : ¬ G.Adj v w := by
      intro hadj
      rcases hC_nbrs r v hv w hadj with hwCr | hwS
      · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwC hwCr
      · exact Finset.disjoint_left.mp (hC_disj_S q) hwC hwS
    exact mem_secondNeighbors.mpr ⟨hwv, hnvw, x, hvS x hxS, hwx.symm⟩
  have hB_disj : Set.PairwiseDisjoint (R_other : Set (Fin (s + 2))) B := by
    intro q₁ _ q₂ _ hq12
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
      Finset.disjoint_left.mp (hC_pair q₁ q₂ hq12)
        (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1
  have hsum_ub : ∑ q ∈ R_other, (B q).card ≤ σ := by
    rw [← Finset.card_biUnion hB_disj]
    have hsub : R_other.biUnion B ⊆ secondNeighbors G v := by
      intro w hw
      obtain ⟨q, hq, hwb⟩ := Finset.mem_biUnion.mp hw
      exact hB_sub_N2 q hq hwb
    exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ v)
  have hB_pos : ∀ q ∈ R_other, 1 ≤ (B q).card := by
    intro q hq
    have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
    obtain ⟨z, hz⟩ := hC_ne q
    have hv_nCq : v ∉ C q := Finset.disjoint_left.mp (hC_pair r q hqr.symm) hv
    obtain ⟨p⟩ := h z v
    obtain ⟨w, hwC, x, hxS, hwx, _⟩ := exists_walk_exit_src_mem_support (hC_nbrs q) p hz hv_nCq
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwC, x, hxS, hwx⟩⟩
  let R_good := R_other.filter fun q => ∀ w ∈ C q, σ ≤ G.degree w
  let R_bad := R_other \ R_good
  have hR_bad_le : R_bad.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ R_bad.card := by omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp h2
    have hnot1 : ¬ ∀ w ∈ C q₁, σ ≤ G.degree w := by
      intro hall
      exact (Finset.mem_sdiff.mp hq₁).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq₁).1, hall⟩)
    have hnot2 : ¬ ∀ w ∈ C q₂, σ ≤ G.degree w := by
      intro hall
      exact (Finset.mem_sdiff.mp hq₂).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq₂).1, hall⟩)
    push Not at hnot1 hnot2
    obtain ⟨w₁, hw₁C, hw₁_deg⟩ := hnot1
    obtain ⟨w₂, hw₂C, hw₂_deg⟩ := hnot2
    have hw12 : w₁ ≠ w₂ := fun heq =>
      Finset.disjoint_left.mp (hC_pair q₁ q₂ hq12) hw₁C (heq ▸ hw₂C)
    have hsub : ({w₁, w₂} : Finset α) ⊆ Finset.univ.filter fun u : α => G.degree u < σ := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_deg⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_deg⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hw12] at hc
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hB_good : ∀ q ∈ R_good, 2 ≤ (B q).card := by
    intro q hq
    have hq_other : q ∈ R_other := (Finset.mem_filter.mp hq).1
    have hq_deg : ∀ w ∈ C q, σ ≤ G.degree w := (Finset.mem_filter.mp hq).2
    obtain ⟨w₀, hw₀B⟩ := Finset.card_pos.mp (hB_pos q hq_other)
    have hw₀C : w₀ ∈ C q := (Finset.mem_filter.mp hw₀B).1
    obtain ⟨x₀, hx₀S, hw₀x₀⟩ := (Finset.mem_filter.mp hw₀B).2
    have hU_ne : (G.neighborFinset w₀ ∩ S).Nonempty :=
      ⟨x₀, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₀ x₀).mpr hw₀x₀, hx₀S⟩⟩
    have hCq2 : 2 ≤ (C q).card :=
      min_scattering_cut_comp_card_ge_two G h hσ hS_card hC_ne hC_disj_S hC_pair hC_nbrs
        hmin hw₀C hU_ne (hq_deg w₀ hw₀C)
    exact two_boundary_verts_of_sep_of_two_connected G h hno_cut hS_ne hCq2 (hC_disj_S q) (hC_nbrs q)
  have hR_other_card : R_other.card = s + 1 := by
    dsimp only [R_other]
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  have hR_split : R_bad.card + R_good.card = R_other.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsum_split :
      ∑ q ∈ R_bad, (B q).card + ∑ q ∈ R_good, (B q).card = ∑ q ∈ R_other, (B q).card :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hsum_bad : R_bad.card ≤ ∑ q ∈ R_bad, (B q).card := by
    calc R_bad.card
        = R_bad.card * 1 := (mul_one _).symm
      _ = ∑ _q ∈ R_bad, 1 := (Finset.sum_const 1).symm
      _ ≤ ∑ q ∈ R_bad, (B q).card := Finset.sum_le_sum fun q hq =>
          hB_pos q (Finset.mem_sdiff.mp hq).1
  have hsum_good : 2 * R_good.card ≤ ∑ q ∈ R_good, (B q).card := by
    calc 2 * R_good.card
        = R_good.card * 2 := mul_comm 2 _
      _ = ∑ _q ∈ R_good, 2 := (Finset.sum_const 2).symm
      _ ≤ ∑ q ∈ R_good, (B q).card := Finset.sum_le_sum hB_good
  dsimp only [σ] at hsum_ub h2s
  omega

private theorem min_scattering_cut_touch_core_of_cap [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {s D_max : ℕ} (_hs : 2 ≤ s) {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s')
    {x : α} (hx : x ∈ S)
    (T_x T' : Finset (Fin (s + 2)))
    (hTx_eq : ∀ r : Fin (s + 2), r ∈ T_x ↔ ∃ v ∈ C r, G.Adj x v)
    (hT'_sub : T' ⊆ T_x)
    (hT'_card : 3 ≤ T'.card)
    (hB_card : (T_x \ T').card ≤ 1)
    (hT'_deg : ∀ r ∈ T', ∃ v ∈ C r, G.Adj x v ∧ secondSmallestDegree G ≤ G.degree v)
    (hdeg_cap : ∀ r ∈ T', ∀ v ∈ C r, (G.neighborFinset v ∩ S).card ≤ D_max) :
    secondSmallestDegree G + 3 ≤ 3 * D_max := by
  classical
  let σ := secondSmallestDegree G
  let B := T_x \ T'
  let t' := T'.card
  let b := B.card
  have hv_wit : ∀ r : Fin (s + 2), ∃ w : α,
      r ∈ T' → w ∈ C r ∧ G.Adj x w ∧ σ ≤ G.degree w := by
    intro r
    by_cases hr : r ∈ T'
    · obtain ⟨w, hwC, hxw, hdw⟩ := hT'_deg r hr
      exact ⟨w, fun _ => ⟨hwC, hxw, hdw⟩⟩
    · exact ⟨x, fun h => False.elim (hr h)⟩
  choose v hv using hv_wit
  let A : Fin (s + 2) → Finset α := fun r => (G.neighborFinset x).filter fun w => w ∈ C r
  let N : Fin (s + 2) → Finset α := fun r => (secondNeighbors G x).filter fun w => w ∈ C r
  let d : Fin (s + 2) → ℕ := fun r => (G.neighborFinset (v r) ∩ S).card
  have hA_pos : ∀ r ∈ T_x, (A r).Nonempty := by
    intro r hr
    obtain ⟨w, hwC, hxw⟩ := (hTx_eq r).mp hr
    exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hwC⟩⟩
  have hd_bounds : ∀ r ∈ T', 1 ≤ d r ∧ d r ≤ D_max := by
    intro r hr
    have hvr := hv r hr
    have hx_mem : x ∈ G.neighborFinset (v r) ∩ S :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (v r) x).mpr hvr.2.1.symm, hx⟩
    exact ⟨Finset.card_pos.mpr ⟨x, hx_mem⟩, hdeg_cap r hr (v r) hvr.1⟩
  have ha : ∀ r ∈ T', σ + 1 ≤ (A r).card + (N r).card + d r := by
    intro r hr
    obtain ⟨hvC, hxv, hvdeg⟩ := hv r hr
    let VCr := (G.neighborFinset (v r)).filter fun w => w ∈ C r
    have hsub1 : insert (v r) VCr ⊆ A r ∪ N r := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x (v r)).mpr hxv, hvC⟩)
      · have hvw : G.Adj (v r) w := (G.mem_neighborFinset (v r) w).mp (Finset.mem_filter.mp hw').1
        have hwC : w ∈ C r := (Finset.mem_filter.mp hw').2
        have hwx : w ≠ x := fun heq => Finset.disjoint_left.mp (hC_disj_S r) hwC (heq ▸ hx)
        by_cases hxw : G.Adj x w
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hwC⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨mem_secondNeighbors.mpr ⟨hwx, hxw, v r, hxv, hvw⟩, hwC⟩)
    have hv_nmem : v r ∉ VCr := fun hm =>
      ((G.mem_neighborFinset (v r) (v r)).mp (Finset.mem_filter.mp hm).1).ne rfl
    have hc1 := Finset.card_le_card hsub1
    rw [Finset.card_insert_of_notMem hv_nmem] at hc1
    have hc2 := Finset.card_union_le (A r) (N r)
    have hsub2 : G.neighborFinset (v r) ⊆ VCr ∪ (G.neighborFinset (v r) ∩ S) := by
      intro w hw
      have hvw : G.Adj (v r) w := (G.mem_neighborFinset (v r) w).mp hw
      rcases hC_nbrs r (v r) hvC w hvw with hwC | hwS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwC⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
    have hc3 := Finset.card_le_card hsub2
    rw [G.card_neighborFinset_eq_degree] at hc3
    have hc4 := Finset.card_union_le VCr (G.neighborFinset (v r) ∩ S)
    dsimp only [d]
    omega
  have hN_disj : Set.PairwiseDisjoint (T' : Set (Fin (s + 2))) N := by
    intro r₁ _ r₂ _ hr12
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
      Finset.disjoint_left.mp (hC_pair r₁ r₂ hr12)
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hb : ∑ r ∈ T', (N r).card ≤ σ := by
    rw [← Finset.card_biUnion hN_disj]
    have hsub : T'.biUnion N ⊆ secondNeighbors G x := by
      intro w hw
      obtain ⟨r, _, hwr⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hwr).1
    exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x)
  have hc : t' * (σ + 1) ≤ (∑ r ∈ T', (A r).card) + σ + ∑ r ∈ T', d r := by
    have hsum := Finset.sum_le_sum fun r hr => ha r hr
    rw [Finset.sum_const, smul_eq_mul] at hsum
    change t' * (σ + 1) ≤ ∑ r ∈ T', ((A r).card + (N r).card + d r) at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    omega
  have hTx_card : T_x.card = t' + b := by
    have := Finset.card_sdiff_add_card_eq_card hT'_sub
    dsimp only [B, t', b]
    omega
  have hd_ineq : ∀ r ∈ T',
      (∑ q ∈ T'.erase r, (A q).card) + b + (d r + 2 - (t' + b)) ≤ σ := by
    intro r hr
    obtain ⟨hvC, hxv, _⟩ := hv r hr
    let U := G.neighborFinset (v r) ∩ S
    let M := Finset.univ.filter fun q : Fin (s + 2) => ∃ y ∈ U, ∃ w ∈ C q, G.Adj y w
    have hxU : x ∈ U := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (v r) x).mpr hxv.symm, hx⟩
    have hM_ge : U.card + 2 ≤ M.card := by
      by_cases hUS : U = S
      · have hM_eq : M = Finset.univ := by
          ext q
          refine ⟨fun _ => Finset.mem_univ q, fun hq => Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
          by_cases hqr : q = r
          · exact ⟨x, hxU, v r, hqr ▸ hvC, hxv⟩
          · obtain ⟨z, hz⟩ := hC_ne q
            have hv_nCq : v r ∉ C q := Finset.disjoint_left.mp (hC_pair r q (Ne.symm hqr)) hvC
            obtain ⟨p⟩ := h z (v r)
            obtain ⟨w, hw, y, hyS, hwy, _⟩ := exists_walk_exit_src_mem_support (hC_nbrs q) p hz hv_nCq
            exact ⟨y, hUS.symm ▸ hyS, w, hw, hwy.symm⟩
        rw [hM_eq, Finset.card_univ, Fintype.card_fin]
        have hU_eq : U.card = s := by rw [hUS, hS_card]
        omega
      · have hM_ge' := min_scattering_cut_subset_touch_ge G hS_card hC_ne hC_disj_S hC_pair
          hC_nbrs hmin Finset.inter_subset_right ⟨x, hxU⟩ hUS
        have hM_eq : M = Finset.univ.filter (fun q : Fin (s + 2) =>
            ∃ y ∈ G.neighborFinset (v r) ∩ S, ∃ w ∈ C q, G.Adj y w) := by
          ext q; simp [M, U]
        rw [hM_eq]
        exact hM_ge'
    have hTx_sub_M : T_x ⊆ M := by
      intro q hq
      obtain ⟨w, hwC, hxw⟩ := (hTx_eq q).mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, x, hxU, w, hwC, hxw⟩
    let M_extra := M \ T_x
    have hMex_ge : d r + 2 - (t' + b) ≤ M_extra.card := by
      have hcard := Finset.card_sdiff_add_card_eq_card hTx_sub_M
      dsimp only [M_extra, d, U] at hcard hM_ge ⊢
      omega
    have hB_wit : ∀ q : Fin (s + 2), ∃ w : α,
        q ∈ B → w ∈ C q ∧ w ∈ secondNeighbors G (v r) := by
      intro q
      by_cases hqB : q ∈ B
      · have hqTx : q ∈ T_x := (Finset.mem_sdiff.mp hqB).1
        have hq_nT' : q ∉ T' := (Finset.mem_sdiff.mp hqB).2
        have hqr : q ≠ r := fun heq => hq_nT' (heq ▸ hr)
        obtain ⟨w, hwA⟩ := hA_pos q hqTx
        have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hwA).1
        have hwCq : w ∈ C q := (Finset.mem_filter.mp hwA).2
        have hw_ne : w ≠ v r := fun heq =>
          Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
        have hnvw : ¬ G.Adj (v r) w := by
          intro hadj
          rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact ⟨w, fun _ => ⟨hwCq, mem_secondNeighbors.mpr ⟨hw_ne, hnvw, x, hxv.symm, hxw⟩⟩⟩
      · exact ⟨v r, fun h => False.elim (hqB h)⟩
    choose wB hwB using hB_wit
    have hMex_wit : ∀ q : Fin (s + 2), ∃ w : α,
        q ∈ M_extra → w ∈ C q ∧ w ∈ secondNeighbors G (v r) := by
      intro q
      by_cases hqM : q ∈ M_extra
      · have hq_in := (Finset.mem_sdiff.mp hqM).1
        have hq_nTx := (Finset.mem_sdiff.mp hqM).2
        have hqr : q ≠ r := fun heq => hq_nTx (heq ▸ hT'_sub hr)
        obtain ⟨y, hyU, w, hwCq, hyw⟩ := (Finset.mem_filter.mp hq_in).2
        have hvy : G.Adj (v r) y := (G.mem_neighborFinset (v r) y).mp (Finset.mem_inter.mp hyU).1
        have hw_ne : w ≠ v r := fun heq =>
          Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
        have hnvw : ¬ G.Adj (v r) w := by
          intro hadj
          rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact ⟨w, fun _ => ⟨hwCq, mem_secondNeighbors.mpr ⟨hw_ne, hnvw, y, hvy, hyw⟩⟩⟩
      · exact ⟨v r, fun h => False.elim (hqM h)⟩
    choose wM hwM using hMex_wit
    let S₁ : Finset α := (T'.erase r).biUnion A
    let S₂ : Finset α := B.image wB
    let S₃ : Finset α := M_extra.image wM
    have hS₁_card : S₁.card = ∑ q ∈ T'.erase r, (A q).card := by
      refine Finset.card_biUnion ?_
      intro q₁ _ q₂ _ hq12
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
        Finset.disjoint_left.mp (hC_pair q₁ q₂ hq12)
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    have hS₂_card : S₂.card = b := by
      refine Finset.card_image_of_injOn ?_
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwB q₁ hq₁).1 (heq ▸ (hwB q₂ hq₂).1)
    have hS₃_card : S₃.card = M_extra.card := by
      refine Finset.card_image_of_injOn ?_
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwM q₁ hq₁).1 (heq ▸ (hwM q₂ hq₂).1)
    have hS₁_sub_N2 : S₁ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hq_er, hwAq⟩ := Finset.mem_biUnion.mp hw
      have hqr : q ≠ r := (Finset.mem_erase.mp hq_er).1
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hwAq).1
      have hwCq : w ∈ C q := (Finset.mem_filter.mp hwAq).2
      have hw_ne : w ≠ v r := fun heq =>
        Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvC)
      have hnvw : ¬ G.Adj (v r) w := by
        intro hadj
        rcases hC_nbrs r (v r) hvC w hadj with hwCr | hwS
        · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
        · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
      exact mem_secondNeighbors.mpr ⟨hw_ne, hnvw, x, hxv.symm, hxw⟩
    have hS₂_sub_N2 : S₂ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hw
      exact (hwB q hqB).2
    have hS₃_sub_N2 : S₃ ⊆ secondNeighbors G (v r) := by
      intro w hw
      obtain ⟨q, hqM, rfl⟩ := Finset.mem_image.mp hw
      exact (hwM q hqM).2
    have hS₁₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨q₁, hq₁, hwAq₁⟩ := Finset.mem_biUnion.mp hw₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (heq ▸ (Finset.mem_erase.mp hq₁).2)
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne)
        (Finset.mem_filter.mp hwAq₁).2 (hwB q₂ hq₂).1
    have hS₁₃ : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₃
      obtain ⟨q₁, hq₁, hwAq₁⟩ := Finset.mem_biUnion.mp hw₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hw₃
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (hT'_sub (heq ▸ (Finset.mem_erase.mp hq₁).2))
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne)
        (Finset.mem_filter.mp hwAq₁).2 (hwM q₂ hq₂).1
    have hS₂₃ : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro w hw₂ hw₃
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hw₂
      obtain ⟨q₂, hq₂, hweq⟩ := Finset.mem_image.mp hw₃
      have hne : q₁ ≠ q₂ := fun heq =>
        (Finset.mem_sdiff.mp hq₂).2 (heq ▸ (Finset.mem_sdiff.mp hq₁).1)
      exact Finset.disjoint_left.mp (hC_pair q₁ q₂ hne) (hwB q₁ hq₁).1 (hweq ▸ (hwM q₂ hq₂).1)
    have hunion_sub : S₁ ∪ (S₂ ∪ S₃) ⊆ secondNeighbors G (v r) :=
      Finset.union_subset hS₁_sub_N2 (Finset.union_subset hS₂_sub_N2 hS₃_sub_N2)
    have hcard_le := (Finset.card_le_card hunion_sub).trans (card_secondNeighbors_le_sigma G h hσ (v r))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hS₁₂, hS₁₃⟩),
      Finset.card_union_of_disjoint hS₂₃, hS₁_card, hS₂_card, hS₃_card] at hcard_le
    omega
  have hsum_er_eq : ∑ r ∈ T', ∑ q ∈ T'.erase r, (A q).card = (t' - 1) * ∑ q ∈ T', (A q).card := by
    have hstep : ∀ r ∈ T', (∑ q ∈ T'.erase r, (A q).card) + (A r).card = ∑ q ∈ T', (A q).card :=
      fun r hr => Finset.sum_erase_add T' (fun q => (A q).card) hr
    have hsum1 := Finset.sum_congr rfl hstep
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
    change (∑ r ∈ T', ∑ q ∈ T'.erase r, (A q).card) + ∑ r ∈ T', (A r).card =
      t' * ∑ q ∈ T', (A q).card at hsum1
    have hsplit : t' * ∑ q ∈ T', (A q).card =
        (t' - 1) * ∑ q ∈ T', (A q).card + ∑ q ∈ T', (A q).card := by
      calc t' * ∑ q ∈ T', (A q).card
          = (t' - 1 + 1) * ∑ q ∈ T', (A q).card := by congr 1; omega
        _ = (t' - 1) * ∑ q ∈ T', (A q).card + ∑ q ∈ T', (A q).card := by rw [add_mul, one_mul]
    omega
  have he : (t' - 1) * (∑ r ∈ T', (A r).card) + t' * b + ∑ r ∈ T', (d r + 2 - (t' + b)) ≤ t' * σ := by
    have hsum := Finset.sum_le_sum fun r hr => hd_ineq r hr
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, hsum_er_eq] at hsum
    exact hsum
  have hsumD_le : ∑ r ∈ T', d r ≤ t' * D_max := by
    calc ∑ r ∈ T', d r ≤ ∑ _r ∈ T', D_max := Finset.sum_le_sum fun r hr => (hd_bounds r hr).2
      _ = t' * D_max := by rw [Finset.sum_const, smul_eq_mul]
  let SumA := ∑ r ∈ T', (A r).card
  let SumD := ∑ r ∈ T', d r
  let SumEx := ∑ r ∈ T', (d r + 2 - (t' + b))
  by_cases ht3 : t' = 3
  · have hT_3 : T'.card = 3 := ht3
    have hc' : 3 * (σ + 1) ≤ SumA + σ + SumD := by
      dsimp only [SumA, SumD]; rw [← ht3]; exact hc
    have he' : 2 * SumA + 3 * b + SumEx ≤ 3 * σ := by
      have h2t : 2 = t' - 1 := by omega
      calc 2 * SumA + 3 * b + SumEx
          = (t' - 1) * SumA + t' * b + SumEx := by rw [← h2t]; simp [ht3]
        _ ≤ t' * σ := he
        _ = 3 * σ := by rw [ht3]
    have hD' : SumD ≤ 3 * D_max := by
      dsimp only [SumD]; rw [← ht3]; exact hsumD_le
    dsimp only [σ] at hc' he'
    by_cases hb0 : b = 0
    · have hD_ex : SumD ≤ SumEx + 3 := by
        have hpt : ∀ r ∈ T', d r ≤ (d r + 2 - (t' + b)) + 1 := fun r hr => by
          have := (hd_bounds r hr).1
          omega
        have hs1 := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hT_3] at hs1
        dsimp only [SumD, SumEx]
        omega
      omega
    · have hb_le : b ≤ 1 := hB_card
      have hb1 : b = 1 := by omega
      have hD_ex : 2 * SumD ≤ SumEx + 3 * (D_max + 2) := by
        have hpt : ∀ r ∈ T', 2 * d r ≤ (d r + 2 - (t' + b)) + (D_max + 2) := fun r hr => by
          have := (hd_bounds r hr).2
          omega
        have hs1 := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hT_3] at hs1
        dsimp only [SumD, SumEx]
        omega
      omega
  · have ht4 : 4 ≤ t' := by omega
    by_contra hbad
    have h3D : 3 * D_max ≤ σ + 2 := by omega
    let k := t' - 1
    have hk3 : 3 ≤ k := by omega
    have htk : t' = k + 1 := by omega
    have hA_ub : k * SumA ≤ t' * σ := by
      dsimp only [k, SumA]
      omega
    have hc1 : t' * σ + t' ≤ SumA + σ + t' * D_max := by
      have htc : t' * (σ + 1) = t' * σ + t' := by ring
      dsimp only [SumA]
      omega
    have hc_mul : k * (t' * σ + t') ≤ k * SumA + k * σ + k * (t' * D_max) := by
      calc k * (t' * σ + t')
          ≤ k * (SumA + σ + t' * D_max) := Nat.mul_le_mul_left k hc1
        _ = k * SumA + k * σ + k * (t' * D_max) := by ring
    have hcomb : 3 * k * (t' * σ + t') ≤ 3 * t' * σ + 3 * k * σ + k * t' * (3 * D_max) := by
      have h1 : 3 * k * (t' * σ + t') ≤ 3 * (k * SumA + k * σ + k * (t' * D_max)) := by
        calc 3 * k * (t' * σ + t')
            = 3 * (k * (t' * σ + t')) := by ring
          _ ≤ 3 * (k * SumA + k * σ + k * (t' * D_max)) := Nat.mul_le_mul_left 3 hc_mul
      have h2 : 3 * (k * SumA) ≤ 3 * (t' * σ) := Nat.mul_le_mul_left 3 hA_ub
      linarith
    have hpoly : 3 * k * (t' * σ + t') ≤ 3 * t' * σ + 3 * k * σ + k * t' * (σ + 2) :=
      hcomb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k * t') h3D) _)
    rw [htk] at hpoly
    nlinarith

/-- For any `s`, if `3 * s ≤ σ(G) + 5` and `σ(G) ≤ 2 * s`, then no `2`-connected WOWII 189
graph admits an `s`-scattering cut. -/
theorem not_hasScatteringCut_of_three_mul_le_sigma_add_five [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {s : ℕ} (hs5 : 3 * s ≤ secondSmallestDegree G + 5)
    (h2s : secondSmallestDegree G ≤ 2 * s) :
    ¬ HasScatteringCut G s := by
  classical
  intro hcut
  obtain ⟨s₀, ⟨S, C, hS_card, hC_ne, hC_disj_S, hC_pair, hC_nbrs⟩, hmin⟩ :=
    exists_min_scattering_cut G ⟨s, hcut⟩
  have hs₀_le : s₀ ≤ s := by
    by_contra hgt
    exact hmin s (Nat.lt_of_not_le hgt) hcut
  have hs₀_ge2 : 2 ≤ s₀ :=
    scattering_cut_size_ge_two_of_no_cut G h hno_cut hS_card hC_ne hC_disj_S hC_pair hC_nbrs
  by_cases hs₀_lt : s₀ < s
  · exact not_hasScatteringCut_of_three_mul_le_sigma_add_two G h hσ hno_cut
      (by omega : 3 * s₀ ≤ secondSmallestDegree G + 2) ⟨S, C, hS_card, hC_ne, hC_disj_S, hC_pair, hC_nbrs⟩
  · have hs₀_eq : s₀ = s := by omega
    have h2s₀ : secondSmallestDegree G ≤ 2 * s₀ := hs₀_eq ▸ h2s
    have hcap : ∀ r : Fin (s₀ + 2), ∀ v ∈ C r, (G.neighborFinset v ∩ S).card ≤ s₀ - 1 :=
      fun _ _ hv => min_scattering_cut_degS_le_s_sub_one_of_two_mul_ge_sigma G h hσ hno_cut
        hs₀_ge2 h2s₀ hS_card hC_ne hC_disj_S hC_pair hC_nbrs hmin hv
    let σ := secondSmallestDegree G
    let T : α → Finset (Fin (s₀ + 2)) := fun x =>
      Finset.univ.filter fun r : Fin (s₀ + 2) => ∃ v ∈ C r, G.Adj x v
    by_cases hgood : ∃ x ∈ S, ∀ r ∈ T x, ∃ v ∈ C r, G.Adj x v ∧ σ ≤ G.degree v
    · obtain ⟨x, hxS, hgood_x⟩ := hgood
      have hTx_ge3 : 3 ≤ (T x).card := by
        have hge := min_scattering_cut_vertex_touch_ge_three G hs₀_ge2 hS_card hC_ne hC_disj_S
          hC_pair hC_nbrs hmin hxS
        have hT_eq : T x = Finset.univ.filter (fun i : Fin (s₀ + 2) => ∃ w ∈ C i, G.Adj x w) := by
          ext i; simp [T]
        rw [hT_eq]
        exact hge
      have hB_emp : (T x \ T x).card ≤ 1 := by simp
      have hbad := min_scattering_cut_touch_core_of_cap G h hσ hs₀_ge2 hS_card hC_ne hC_disj_S hC_pair
        hC_nbrs hmin hxS (T x) (T x) (fun r => by simp [T]) Finset.Subset.rfl hTx_ge3 hB_emp hgood_x
        (fun r _ => hcap r)
      omega
    · push Not at hgood
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀S⟩ := hS_ne
      obtain ⟨r₀, hr₀T, hr₀_lt⟩ := hgood x₀ hx₀S
      obtain ⟨w, hwCr₀, hx₀w⟩ := (Finset.mem_filter.mp hr₀T).2
      have hw_deg : G.degree w < σ := hr₀_lt w hwCr₀ hx₀w
      have hhigh_other : ∀ r : Fin (s₀ + 2), r ≠ r₀ → ∀ v ∈ C r, σ ≤ G.degree v := by
        intro r hrr₀ v hvCr
        by_contra hlt_v
        have hvw : v = w := by
          by_contra hne
          have hsub : ({w, v} : Finset α) ⊆ Finset.univ.filter fun z => G.degree z < σ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt_v⟩
          have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
          rw [Finset.card_pair (Ne.symm hne)] at hc
          omega
        exact Finset.disjoint_left.mp (hC_pair r r₀ hrr₀) hvCr (hvw ▸ hwCr₀)
      let R' : Finset (Fin (s₀ + 2)) := Finset.univ.erase r₀
      have hR'_card : R'.card = s₀ + 1 := by
        dsimp only [R']
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hdouble :
          ∑ x ∈ S, ((T x).erase r₀).card =
            ∑ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card := by
        have hL : ∀ x ∈ S, ((T x).erase r₀).card =
            ∑ r ∈ R', if ∃ v ∈ C r, G.Adj x v then 1 else 0 := by
          intro x _
          have hfilt : (T x).erase r₀ = R'.filter (fun r => ∃ v ∈ C r, G.Adj x v) := by
            ext r
            simp only [T, R', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          rw [hfilt, Finset.card_filter]
        have hR : ∀ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card =
            ∑ x ∈ S, if ∃ v ∈ C r, G.Adj x v then 1 else 0 := by
          intro r _
          rw [Finset.card_filter]
        rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
      have hsum_lb : 2 * s₀ + 2 ≤ ∑ x ∈ S, ((T x).erase r₀).card := by
        rw [hdouble]
        calc 2 * s₀ + 2
            = R'.card * 2 := by rw [hR'_card]; omega
          _ = ∑ _r ∈ R', 2 := (Finset.sum_const 2).symm
          _ ≤ ∑ r ∈ R', (S.filter fun x => ∃ v ∈ C r, G.Adj x v).card := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hge := scattering_cut_comp_touch_ge_two_of_no_cut G h hno_cut hC_ne hC_disj_S
                hC_pair hC_nbrs r
              convert hge
      have hex_x : ∃ x ∈ S, 3 ≤ ((T x).erase r₀).card := by
        by_contra hnone
        push Not at hnone
        have hsum_ub : ∑ x ∈ S, ((T x).erase r₀).card ≤ 2 * s₀ := by
          calc ∑ x ∈ S, ((T x).erase r₀).card
              ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x hx => Nat.lt_succ_iff.mp (hnone x hx)
            _ = S.card * 2 := Finset.sum_const 2
            _ = 2 * s₀ := by rw [hS_card]; ring
        omega
      obtain ⟨x, hxS, hx_ge3⟩ := hex_x
      have hB_le1 : (T x \ (T x).erase r₀).card ≤ 1 := by
        have hsub : T x \ (T x).erase r₀ ⊆ {r₀} := by
          intro r hr
          have hm := Finset.mem_sdiff.mp hr
          by_contra hne
          exact hm.2 (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hm.1⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton r₀).le
      have hT'_deg : ∀ r ∈ (T x).erase r₀, ∃ v ∈ C r, G.Adj x v ∧ σ ≤ G.degree v := by
        intro r hr
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hrT : r ∈ T x := (Finset.mem_erase.mp hr).2
        obtain ⟨v, hvCr, hxv⟩ := (Finset.mem_filter.mp hrT).2
        exact ⟨v, hvCr, hxv, hhigh_other r hne v hvCr⟩
      have hbad := min_scattering_cut_touch_core_of_cap G h hσ hs₀_ge2 hS_card hC_ne hC_disj_S hC_pair
        hC_nbrs hmin hxS (T x) ((T x).erase r₀) (fun r => by simp [T])
        (Finset.erase_subset r₀ (T x)) hx_ge3 hB_le1 hT'_deg (fun r _ => hcap r)
      omega

/-- **Complete `3`-Scattering Elimination**: for **all** `σ(G) ≥ 4`, no `2`-connected
WOWII 189 graph admits a `3`-scattering cut. -/
theorem not_hasScatteringCut_three_of_sigma_ge_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hno_cut : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ4 : 4 ≤ secondSmallestDegree G) :
    ¬ HasScatteringCut G 3 := by
  by_cases h7 : 7 ≤ secondSmallestDegree G
  · exact not_hasScatteringCut_three_of_sigma_ge_seven G h hσ hno_cut h7
  · exact not_hasScatteringCut_of_three_mul_le_sigma_add_five G h hσ hno_cut
      (by omega : 3 * 3 ≤ secondSmallestDegree G + 5)
      (by omega : secondSmallestDegree G ≤ 2 * 3)

/-- **Universal Component-Edge Cap**: in any minimum scattering cut `(S, C)` of size `s ≥ 2` in
a connected WOWII 189 graph, `2 * ∑ r, e(S, C r) ≤ 3 * s * σ(G)`. -/
theorem two_mul_comp_edges_le_three_mul_s_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {s : ℕ} (hs2 : 2 ≤ s) {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s') :
    2 * ∑ r : Fin (s + 2), ∑ x ∈ S, ((C r).filter (G.Adj x)).card ≤
      3 * s * secondSmallestDegree G := by
  classical
  let σ := secondSmallestDegree G
  have hper_x : ∀ x ∈ S, 2 * ∑ r : Fin (s + 2), ((C r).filter (G.Adj x)).card ≤ 3 * σ := by
    intro x hxS
    let Tx : Finset (Fin (s + 2)) := Finset.univ.filter fun r => ∃ v ∈ C r, G.Adj x v
    have hTx_ge3 : 3 ≤ Tx.card :=
      min_scattering_cut_vertex_touch_ge_three G hs2 hS_card hC_ne hC_disj_S hC_pair hC_nbrs hmin hxS
    have hsum_eq :
        ∑ r : Fin (s + 2), ((C r).filter (G.Adj x)).card =
          ∑ r ∈ Tx, ((C r).filter (G.Adj x)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r ∈ Tx)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r => r ∉ Tx), ((C r).filter (G.Adj x)).card = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_nt : r ∉ Tx := (Finset.mem_filter.mp hr).2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hxv
        exact hr_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hxv⟩)
      have hfil : Finset.univ.filter (fun r => r ∈ Tx) = Tx := by
        ext r; simp
      rw [hfil, hzero, add_zero]
    have her_le : ∀ r ∈ Tx, ∑ q ∈ Tx.erase r, ((C q).filter (G.Adj x)).card ≤ σ := by
      intro r hr
      obtain ⟨v, hvCr, hxv⟩ := (Finset.mem_filter.mp hr).2
      have hdisj : Set.PairwiseDisjoint (Tx.erase r : Set (Fin (s + 2)))
          (fun q => (C q).filter (G.Adj x)) := by
        intro q₁ _ q₂ _ hq12
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
          Finset.disjoint_left.mp (hC_pair q₁ q₂ hq12)
            (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1
      rw [← Finset.card_biUnion hdisj]
      have hsub : (Tx.erase r).biUnion (fun q => (C q).filter (G.Adj x)) ⊆ secondNeighbors G v := by
        intro w hw
        obtain ⟨q, hq_er, hw_filt⟩ := Finset.mem_biUnion.mp hw
        have hqr : q ≠ r := (Finset.mem_erase.mp hq_er).1
        have hwCq : w ∈ C q := (Finset.mem_filter.mp hw_filt).1
        have hxw : G.Adj x w := (Finset.mem_filter.mp hw_filt).2
        have hwv : w ≠ v := fun heq =>
          Finset.disjoint_left.mp (hC_pair q r hqr) hwCq (heq ▸ hvCr)
        have hnvw : ¬ G.Adj v w := by
          intro hadj
          rcases hC_nbrs r v hvCr w hadj with hwCr | hwS
          · exact Finset.disjoint_left.mp (hC_pair q r hqr) hwCq hwCr
          · exact Finset.disjoint_left.mp (hC_disj_S q) hwCq hwS
        exact mem_secondNeighbors.mpr ⟨hwv, hnvw, x, hxv.symm, hxw⟩
      exact (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ v)
    let D := ∑ r ∈ Tx, ((C r).filter (G.Adj x)).card
    have hsum_er :
        ∑ r ∈ Tx, ∑ q ∈ Tx.erase r, ((C q).filter (G.Adj x)).card = (Tx.card - 1) * D := by
      have hstep : ∀ r ∈ Tx,
          (∑ q ∈ Tx.erase r, ((C q).filter (G.Adj x)).card) + ((C r).filter (G.Adj x)).card = D :=
        fun r hr => Finset.sum_erase_add Tx (fun q => ((C q).filter (G.Adj x)).card) hr
      have hsum1 := Finset.sum_congr rfl hstep
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      change (∑ r ∈ Tx, ∑ q ∈ Tx.erase r, ((C q).filter (G.Adj x)).card) + D = Tx.card * D at hsum1
      have hsplit : Tx.card * D = (Tx.card - 1) * D + D := by
        calc Tx.card * D = (Tx.card - 1 + 1) * D := by congr 1; omega
          _ = (Tx.card - 1) * D + D := by rw [add_mul, one_mul]
      omega
    have hsum_ub : (Tx.card - 1) * D ≤ Tx.card * σ := by
      rw [← hsum_er]
      calc ∑ r ∈ Tx, ∑ q ∈ Tx.erase r, ((C q).filter (G.Adj x)).card
          ≤ ∑ _r ∈ Tx, σ := Finset.sum_le_sum her_le
        _ = Tx.card * σ := by rw [Finset.sum_const, smul_eq_mul]
    have hD_bnd : 2 * D ≤ 3 * σ := by
      have hk1 : (Tx.card - 1) + 1 = Tx.card := by omega
      nlinarith
    rw [hsum_eq]
    exact hD_bnd
  calc 2 * ∑ r : Fin (s + 2), ∑ x ∈ S, ((C r).filter (G.Adj x)).card
      = 2 * ∑ x ∈ S, ∑ r : Fin (s + 2), ((C r).filter (G.Adj x)).card := by
        rw [Finset.sum_comm]
    _ = ∑ x ∈ S, 2 * ∑ r : Fin (s + 2), ((C r).filter (G.Adj x)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _x ∈ S, 3 * σ := Finset.sum_le_sum hper_x
    _ = S.card * (3 * σ) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 3 * s * σ := by rw [hS_card]; ring

/-- **Universal Large-Component Forcing**: in every minimum scattering cut `(S, C)` of size
`s ≥ 2` in a connected WOWII 189 graph with `σ(G) ≥ 4`, there exists a good component `C r`
(all vertices of degree `≥ σ(G)`) of cardinality at least `σ(G)`. -/
theorem exists_good_comp_card_ge_sigma_of_min_scattering_cut [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    {s : ℕ} (hs2 : 2 ≤ s) {S : Finset α} {C : Fin (s + 2) → Finset α}
    (hS_card : S.card = s)
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_disj_S : ∀ i, Disjoint (C i) S)
    (hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_nbrs : ∀ i, ∀ x ∈ C i, ∀ y : α, G.Adj x y → y ∈ C i ∨ y ∈ S)
    (hmin : ∀ s' < s, ¬ HasScatteringCut G s') :
    ∃ r : Fin (s + 2), (∀ v ∈ C r, secondSmallestDegree G ≤ G.degree v) ∧
      secondSmallestDegree G ≤ (C r).card := by
  classical
  let σ := secondSmallestDegree G
  let R_good := Finset.univ.filter fun r : Fin (s + 2) => ∀ v ∈ C r, σ ≤ G.degree v
  have hR_good_ge : s + 1 ≤ R_good.card := by
    let R_bad := Finset.univ \ R_good
    have hbad_le : R_bad.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ R_bad.card := by omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp h2
      have hnot1 : ¬ ∀ v ∈ C r₁, σ ≤ G.degree v := fun hall =>
        (Finset.mem_sdiff.mp hr₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      have hnot2 : ¬ ∀ v ∈ C r₂, σ ≤ G.degree v := fun hall =>
        (Finset.mem_sdiff.mp hr₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      push Not at hnot1 hnot2
      obtain ⟨w₁, hw₁C, hw₁_deg⟩ := hnot1
      obtain ⟨w₂, hw₂C, hw₂_deg⟩ := hnot2
      have hw12 : w₁ ≠ w₂ := fun heq =>
        Finset.disjoint_left.mp (hC_pair r₁ r₂ hr12) hw₁C (heq ▸ hw₂C)
      have hsub : ({w₁, w₂} : Finset α) ⊆ Finset.univ.filter fun u : α => G.degree u < σ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_deg⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_deg⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hw12] at hc
      omega
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun r : Fin (s + 2) => ∀ v ∈ C r, σ ≤ G.degree v) Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    change R_bad.card + R_good.card = s + 2 at hsplit
    omega
  by_contra hnone
  push Not at hnone
  have hsmall : ∀ r ∈ R_good, (C r).card ≤ σ - 1 := fun r hr => by
    have hlt := hnone r (Finset.mem_filter.mp hr).2
    omega
  have hedge_comp : ∀ r ∈ R_good, 2 * (σ - 1) ≤ ∑ x ∈ S, ((C r).filter (G.Adj x)).card := by
    intro r hr
    have hr_deg : ∀ v ∈ C r, σ ≤ G.degree v := (Finset.mem_filter.mp hr).2
    have hm_le : (C r).card ≤ σ - 1 := hsmall r hr
    let r' : Fin (s + 2) := if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hrr' : r ≠ r' := by
      dsimp only [r']
      split_ifs with h0
      · intro heq; rw [h0] at heq; simp at heq
      · exact fun heq => h0 heq
    obtain ⟨z₀, hz₀⟩ := hC_ne r
    obtain ⟨z₁, hz₁⟩ := hC_ne r'
    have hz₁_nCr : z₁ ∉ C r := Finset.disjoint_left.mp (hC_pair r' r hrr'.symm) hz₁
    obtain ⟨p⟩ := h z₀ z₁
    obtain ⟨v₀, hv₀C, x₀, hx₀S, hv₀x₀, _⟩ := exists_walk_exit_src_mem_support (hC_nbrs r) p hz₀ hz₁_nCr
    have hU_ne : (G.neighborFinset v₀ ∩ S).Nonempty :=
      ⟨x₀, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ x₀).mpr hv₀x₀, hx₀S⟩⟩
    have hCr_ge2 : 2 ≤ (C r).card :=
      min_scattering_cut_comp_card_ge_two G h hσ hS_card hC_ne hC_disj_S hC_pair hC_nbrs
        hmin hv₀C hU_ne (hr_deg v₀ hv₀C)
    have hper_v : ∀ v ∈ C r, σ + 1 - (C r).card ≤ (S.filter (G.Adj v)).card := by
      intro v hv
      have hsub : G.neighborFinset v ⊆ (C r).erase v ∪ (S.filter (G.Adj v)) := by
        intro y hy
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
        rcases hC_nbrs r v hv y hvy with hyC | hyS
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvy.ne.symm, hyC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, hvy⟩)
      have hc1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hc1
      have hc2 := Finset.card_union_le ((C r).erase v) (S.filter (G.Adj v))
      rw [Finset.card_erase_of_mem hv] at hc2
      have hdv := hr_deg v hv
      omega
    have hdouble :
        ∑ x ∈ S, ((C r).filter (G.Adj x)).card = ∑ v ∈ C r, (S.filter (G.Adj v)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
      simp [adj_comm]
    have hprod : (C r).card * (σ + 1 - (C r).card) ≤ ∑ x ∈ S, ((C r).filter (G.Adj x)).card := by
      rw [hdouble]
      calc (C r).card * (σ + 1 - (C r).card)
          = ∑ _v ∈ C r, (σ + 1 - (C r).card) := (Finset.sum_const _).symm
        _ ≤ ∑ v ∈ C r, (S.filter (G.Adj v)).card := Finset.sum_le_sum hper_v
    have harith : 2 * (σ - 1) ≤ (C r).card * (σ + 1 - (C r).card) := by
      let m₂ := (C r).card - 2
      let k := σ - 1 - (C r).card
      have hm_eq : (C r).card = m₂ + 2 := by omega
      have hσ1_eq : σ - 1 = m₂ + 2 + k := by omega
      have ha_eq : σ + 1 - (C r).card = k + 2 := by omega
      rw [ha_eq, hm_eq, hσ1_eq]
      nlinarith
    exact harith.trans hprod
  have hsum_good :
      2 * (s + 1) * (σ - 1) ≤ ∑ r : Fin (s + 2), ∑ x ∈ S, ((C r).filter (G.Adj x)).card := by
    calc 2 * (s + 1) * (σ - 1)
        ≤ R_good.card * (2 * (σ - 1)) := by
          have := Nat.mul_le_mul_right (2 * (σ - 1)) hR_good_ge
          linarith
      _ = ∑ _r ∈ R_good, 2 * (σ - 1) := (Finset.sum_const _).symm
      _ ≤ ∑ r ∈ R_good, ∑ x ∈ S, ((C r).filter (G.Adj x)).card := Finset.sum_le_sum hedge_comp
      _ ≤ ∑ r : Fin (s + 2), ∑ x ∈ S, ((C r).filter (G.Adj x)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcap_all := two_mul_comp_edges_le_three_mul_s_sigma G h hσ hs2 hS_card hC_ne hC_disj_S
    hC_pair hC_nbrs hmin
  let σ₁ := σ - 1
  let s₂ := s - 2
  have hσ_eq : σ = σ₁ + 1 := by omega
  have hσ₁_ge : 3 ≤ σ₁ := by omega
  have hs_eq : s = s₂ + 2 := by omega
  dsimp only [σ] at hsum_good hcap_all
  nlinarith

end ScatteringUpper

end Wowii189
