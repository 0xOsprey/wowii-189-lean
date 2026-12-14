module

public import Wowii189.ComplCompDegBound
public import Wowii189.OrderBound
public import Wowii189.DegTwoOrder

/-!
# All-`σ ≥ 5` Degree-2 Singleton-Complement Reduction and Structural Obstructions

Proves the universal all-$\sigma(G) \ge 5$ structural reduction for degree-2 vertices in
non-traceable $2$-connected WOWII 189 graphs, together with universal edge-degree,
Ore-subset order bounds, path obstructions, and non-adjacent degree-2 order bounds:

1. **Universal Edge-Degree-Plus-`compN2` & Ore-Subset Path Bounds (Section 1)**:
   - `degH_add_degH_ge_sigma_add_compN2_of_adj`: for any edge $w \sim w'$ in $H$ with
     $\deg(w), \deg(w') \ge \sigma(G)$,
     $\sigma(G) + |N_2(w) \cap H| \le \deg_H(w) + \deg_H(w')$.
   - `card_ge_of_ore_subset_complComp`: any Ore-Hamiltonian-connected subset
     $H_0 \subseteq H$ ($|H_0| \ge 3$) with $\min_{u \in H_0} |N_P(u)| \ge d_P$ forces
     $r \ge \min(|H_0|, d_P)$ disjoint path segments of size $|H_0|$, giving
     $(r + 1)|H_0| + r \le L + 1$ and $(r + 1)|H_0| + r + |H| \le |V(G)|$.
2. **All-`σ ≥ 5` Elimination of Non-Singleton Components under `deg(w) = 2` (Section 2)**:
   - `not_complComp_card_ge_two_of_exists_deg_two`: no longest path admits any component
     $H$ of size $2|H| \ge \sigma(G) + 4$ and $|N_P(H)| \ge 3$ when $\exists w, \deg(w) = 2$.
   - `compl_eq_singleton_of_exists_deg_two`: in every non-traceable $2$-connected WOWII 189
     graph with $\sigma(G) \ge 5$ and $\deg(w) = 2$, every longest path has length
     $L = |V(G)| - 2$ and misses **only** $w$ ($V(G) = V(P) \cup \{w\}$).
3. **Path Obstructions, `2`-Connectedness of `G - {w}`, and `2|V(G)| ≤ 5σ + 1` (Section 3)**:
   - `deg_two_singleton_path_obstructions`: full index-gap, cycle-cross, insertion, and
     twin-bypass exclusions around $N(w) = \{x, y\}$.
   - `two_mul_card_le_five_sigma_add_one_of_deg_two_nonadj`: all-$\sigma \ge 5$ order bound
     $2|V(G)| \le 5\sigma(G) + 1$ when $N(w) = \{x, y\}$ with $\neg(x \sim y)$.
   - `induce_erase_deg_two_two_connected`: $G - \{w\}$ remains $2$-connected for all $\sigma(G) \ge 5$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DegTwoCompl

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Local Private Walk Helpers -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_support_eq_cons_tail_dc {G : SimpleGraph α} {u v : α} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

omit [Fintype α] [DecidableEq α] in
private lemma append_isPath_of_disjoint_dc {G : SimpleGraph α} {u v w : α}
    {q₁ : G.Walk u v} {q₂ : G.Walk v w}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdisj : ∀ x ∈ q₁.support, x ∈ q₂.support → x = v) :
    (q₁.append q₂).IsPath ∧
      (∀ x, x ∈ (q₁.append q₂).support ↔ x ∈ q₁.support ∨ x ∈ q₂.support) := by
  have hhead : q₂.support = v :: q₂.support.tail := walk_support_eq_cons_tail_dc q₂
  have hnodup₂ : (v :: q₂.support.tail).Nodup := hhead ▸ hq₂.support_nodup
  obtain ⟨hv_nmem, htail_nodup⟩ := List.nodup_cons.mp hnodup₂
  have hsupp : (q₁.append q₂).support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
  have hnodup_app : (q₁.support ++ q₂.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hq₁.support_nodup, htail_nodup, ?_⟩
    intro x hx₁ y hx₂ heq
    have hy₂ : y ∈ q₂.support := by
      rw [hhead]
      exact List.mem_cons_of_mem v hx₂
    have hxv : x = v := hdisj x hx₁ (heq ▸ hy₂)
    rw [← heq, hxv] at hx₂
    exact hv_nmem hx₂
  refine ⟨Walk.IsPath.mk' (hsupp ▸ hnodup_app), fun x => ?_⟩
  rw [hsupp, List.mem_append]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (by rw [hhead]; exact List.mem_cons_of_mem v hx)
  · rintro (hx | hx)
    · exact Or.inl hx
    · rw [hhead, List.mem_cons] at hx
      rcases hx with hx_eq | hx_tail
      · exact Or.inl (hx_eq ▸ q₁.end_mem_support)
      · exact Or.inr hx_tail

omit [Fintype α] [DecidableEq α] in
private lemma walk_suffix_from_dc {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) b,
      q.IsPath ∧ q.length = p.length - i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, i ≤ t ∧ t ≤ p.length ∧ p.getVert t = x) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [Walk.getVert_zero]
    refine ⟨p, hp, by simp, fun x => ?_⟩
    rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨t, ht_eq, ht_le⟩
      exact ⟨t, Nat.zero_le t, ht_le, ht_eq⟩
    · rintro ⟨t, _, ht_le, ht_eq⟩
      exact ⟨t, ht_eq, ht_le⟩
  · have hi_lt : i - 1 < p.length := by omega
    obtain ⟨p₁, _, p₂, _, hp₂_len, hsupp_p, _, hget2⟩ := walk_split_at_path p (i - 1) hi_lt
    have hp₂_nodup : p₂.support.Nodup := by
      have hp_nodup : (p₁.support ++ p₂.support).Nodup := hsupp_p ▸ hp.support_nodup
      exact hp_nodup.of_append_right
    have hi_step : i - 1 + 1 = i := by omega
    have h_eq : p.getVert (i - 1 + 1) = p.getVert i := congrArg p.getVert hi_step
    rw [← h_eq]
    refine ⟨p₂, Walk.IsPath.mk' hp₂_nodup, by omega, fun x => ?_⟩
    rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk_eq, hk_le⟩
      refine ⟨i + k, by omega, by omega, ?_⟩
      rw [hget2 k hk_le, show i - 1 + 1 + k = i + k by omega] at hk_eq
      exact hk_eq
    · rintro ⟨t, hti, htp, ht_eq⟩
      refine ⟨t - i, ?_, by omega⟩
      rw [hget2 (t - i) (by omega), show i - 1 + 1 + (t - i) = t by omega, ht_eq]

omit [Fintype α] [DecidableEq α] in
private lemma walk_subpath_dc {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.IsPath ∧ q.length = j - i ∧
      (∀ x, x ∈ q.support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = x) := by
  by_cases hjL : j = p.length
  · subst hjL
    rw [Walk.getVert_length]
    exact walk_suffix_from_dc hp hij
  · have hj_lt : j < p.length := by omega
    obtain ⟨p_left, _, _, hpL_len, _, hsupp_p, hgetL, _⟩ := walk_split_at_path p j hj_lt
    have hpL_nodup : p_left.support.Nodup := by
      have hp_nodup : (p_left.support ++ _).Nodup := hsupp_p ▸ hp.support_nodup
      exact hp_nodup.of_append_left
    have hpL_path : p_left.IsPath := Walk.IsPath.mk' hpL_nodup
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ := walk_suffix_from_dc hpL_path (by omega : i ≤ p_left.length)
    have hget_i : p_left.getVert i = p.getVert i := hgetL i hij
    rw [← hget_i]
    refine ⟨q, hq_path, by omega, fun x => ?_⟩
    rw [hq_supp x]
    constructor
    · rintro ⟨t, hti, _, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [← hgetL t (by omega), ht_eq]
    · rintro ⟨t, hti, htj, ht_eq⟩
      refine ⟨t, hti, by omega, ?_⟩
      rw [hgetL t htj, ht_eq]

omit [Fintype α] [DecidableEq α] in
private lemma getVert_mem_supp_of_bounds_dc {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ p.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨i, rfl, hi⟩

/-! ## Section 1: Universal Edge-Degree-Plus-`compN2` & Ore-Subset Path Bounds -/

private lemma complComp_filter_eq_inter_dc {G : SimpleGraph α} [DecidableRel G.Adj]
    (H : Finset α) (w : α) :
    ((G.neighborFinset w).filter fun u => u ∈ H) = G.neighborFinset w ∩ H := by
  ext u
  simp

/-- **Universal Edge-Degree-Plus-`compN2` Bound**:
For any edge `w ~ w'` in `H = complComp G p w₀` with `deg(w), deg(w') ≥ σ(G)`,
`σ(G) + |N_2(w) ∩ H| ≤ deg_H(w) + deg_H(w')`. -/
theorem degH_add_degH_ge_sigma_add_compN2_of_adj [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ w w' : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∈ complComp G p w₀) (hw' : w' ∈ complComp G p w₀) (hww' : G.Adj w w')
    (hw_deg : secondSmallestDegree G ≤ G.degree w)
    (hw'_deg : secondSmallestDegree G ≤ G.degree w') :
    secondSmallestDegree G + (compN2 G (complComp G p w₀) w).card ≤
      (G.neighborFinset w ∩ complComp G p w₀).card +
      (G.neighborFinset w' ∩ complComp G p w₀).card := by
  classical
  let H := complComp G p w₀
  let sh := (pathNbrs G p w).filter fun x => ∃ z ∈ H, G.Adj w z ∧ G.Adj z x
  have hbound := card_closedNbhdAttach_add_shared_add_compN2_le_sigma G hG hσ hmax hp hlen hw
  have hP_union : pathNbrs G p w ∪ pathNbrs G p w' ⊆ closedNbhdAttach G p H w := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxw | hxw'
    · obtain ⟨hwx, hx_supp⟩ := mem_pathNbrs.mp hxw
      exact mem_closedNbhdAttach.mpr ⟨hx_supp, Or.inl hwx⟩
    · obtain ⟨hw'x, hx_supp⟩ := mem_pathNbrs.mp hxw'
      exact mem_closedNbhdAttach.mpr ⟨hx_supp, Or.inr ⟨w', hw', hww', hw'x⟩⟩
  have hP_inter : pathNbrs G p w ∩ pathNbrs G p w' ⊆ sh := by
    intro x hx
    obtain ⟨hxw, hxw'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hw'x, _⟩ := mem_pathNbrs.mp hxw'
    exact Finset.mem_filter.mpr ⟨hxw, w', hw', hww', hw'x⟩
  have hc_union := Finset.card_le_card hP_union
  have hc_inter := Finset.card_le_card hP_inter
  have hcard_ui := Finset.card_union_add_card_inter (pathNbrs G p w) (pathNbrs G p w')
  have hdeg_w : G.degree w = (G.neighborFinset w ∩ H).card + (pathNbrs G p w).card := by
    rw [complComp_deg_eq_add_pathNbrs hw, complComp_filter_eq_inter_dc]
  have hdeg_w' : G.degree w' = (G.neighborFinset w' ∩ H).card + (pathNbrs G p w').card := by
    rw [complComp_deg_eq_add_pathNbrs hw', complComp_filter_eq_inter_dc]
  dsimp only [H, sh] at *
  omega

/-- **Ore-Subset Path Segment Order Bound**:
If `H₀ ⊆ H = complComp G p w₀` satisfies Ore's Hamiltonian-connectedness condition (`|H₀| ≥ 3`)
and every `u ∈ H₀` has at least `d_P` path neighbors on `p`, then there exists `r ≥ min |H₀| d_P`
such that `(r + 1) * |H₀| + r ≤ L + 1` and `(r + 1) * |H₀| + r + |H| ≤ |V(G)|`. -/
theorem card_ge_of_ore_subset_complComp
    {G : SimpleGraph α} [DecidableRel G.Adj] {L d_P : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {H₀ : Finset α} (hH₀_sub : H₀ ⊆ complComp G p w₀) (hH₀3 : 3 ≤ H₀.card)
    (hore : ∀ u ∈ H₀, ∀ v ∈ H₀, u ≠ v → ¬ G.Adj u v →
      H₀.card + 1 ≤ (G.neighborFinset u ∩ H₀).card + (G.neighborFinset v ∩ H₀).card)
    (hdP : ∀ u ∈ H₀, d_P ≤ (pathNbrs G p u).card) :
    ∃ r : ℕ, min H₀.card d_P ≤ r ∧
      (1 ≤ r →
        (r + 1) * H₀.card + r ≤ L + 1 ∧
        (r + 1) * H₀.card + r + (complComp G p w₀).card ≤ Fintype.card α) := by
  classical
  let H := complComp G p w₀
  let A₀ : Finset α := p.support.toFinset.filter fun x => ∃ u ∈ H₀, G.Adj u x
  let A_multi : Finset α := A₀.filter fun x => 2 ≤ (G.neighborFinset x ∩ H₀).card
  let Priv (u : α) : Finset α := A₀.filter fun x => G.neighborFinset x ∩ H₀ = {u}
  let H_priv : Finset α := H₀.filter fun u => (Priv u).Nonempty
  let rep : α → α := fun u => if h : (Priv u).Nonempty then h.choose else u
  let A_good : Finset α := A_multi ∪ H_priv.image rep
  have hrep_mem_priv : ∀ u ∈ H_priv, rep u ∈ Priv u := by
    intro u hu
    have hne : (Priv u).Nonempty := (Finset.mem_filter.mp hu).2
    dsimp only [rep]
    simp only [hne, ↓reduceDIte]
    exact hne.choose_spec
  have hAgood_sub : A_good ⊆ A₀ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxm | hxp
    · exact Finset.filter_subset _ _ hxm
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxp
      exact Finset.filter_subset _ _ (hrep_mem_priv u hu)
  have hdistinct_nbrs : ∀ x ∈ A_good, ∀ y ∈ A_good, x ≠ y →
      ∃ u ∈ H₀, ∃ v ∈ H₀, u ≠ v ∧ G.Adj u x ∧ G.Adj v y := by
    intro x hx y hy hxy
    have hx₀ : x ∈ A₀ := hAgood_sub hx
    have hy₀ : y ∈ A₀ := hAgood_sub hy
    rcases Finset.mem_union.mp hx with hxm | hxp
    · obtain ⟨_, v, hvH₀, hvy⟩ := Finset.mem_filter.mp hy₀
      have hcard_er : 1 ≤ ((G.neighborFinset x ∩ H₀).erase v).card := by
        have hm2 := (Finset.mem_filter.mp hxm).2
        have h1 := Finset.card_erase_le (s := G.neighborFinset x ∩ H₀) (a := v)
        by_cases hmem : v ∈ G.neighborFinset x ∩ H₀
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨u, hu_er⟩ := Finset.card_pos.mp hcard_er
      obtain ⟨huv, hu_inter⟩ := Finset.mem_erase.mp hu_er
      obtain ⟨hu_Nx, huH₀⟩ := Finset.mem_inter.mp hu_inter
      exact ⟨u, huH₀, v, hvH₀, huv, ((G.mem_neighborFinset x u).mp hu_Nx).symm, hvy⟩
    · rcases Finset.mem_union.mp hy with hym | hyp
      · obtain ⟨_, u, huH₀, hux⟩ := Finset.mem_filter.mp hx₀
        have hcard_er : 1 ≤ ((G.neighborFinset y ∩ H₀).erase u).card := by
          have hm2 := (Finset.mem_filter.mp hym).2
          by_cases hmem : u ∈ G.neighborFinset y ∩ H₀
          · rw [Finset.card_erase_of_mem hmem]; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hcard_er
        obtain ⟨hvu, hv_inter⟩ := Finset.mem_erase.mp hv_er
        obtain ⟨hv_Ny, hvH₀⟩ := Finset.mem_inter.mp hv_inter
        exact ⟨u, huH₀, v, hvH₀, hvu.symm, hux, ((G.mem_neighborFinset y v).mp hv_Ny).symm⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyp
        have huv : u ≠ v := fun heq => hxy (by rw [heq])
        have hu_mem : u ∈ G.neighborFinset (rep u) ∩ H₀ := by
          rw [(Finset.mem_filter.mp (hrep_mem_priv u hu)).2]
          exact Finset.mem_singleton_self u
        have hv_mem : v ∈ G.neighborFinset (rep v) ∩ H₀ := by
          rw [(Finset.mem_filter.mp (hrep_mem_priv v hv)).2]
          exact Finset.mem_singleton_self v
        exact ⟨u, (Finset.mem_inter.mp hu_mem).2, v, (Finset.mem_inter.mp hv_mem).2, huv,
          ((G.mem_neighborFinset _ u).mp (Finset.mem_inter.mp hu_mem).1).symm,
          ((G.mem_neighborFinset _ v).mp (Finset.mem_inter.mp hv_mem).1).symm⟩
  have hr_ge : min H₀.card d_P ≤ A_good.card := by
    by_cases hfull : H_priv = H₀
    · have hinj : Set.InjOn rep H_priv := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp (hrep_mem_priv u₁ hu₁)).2
        have h2 := (Finset.mem_filter.mp (hrep_mem_priv u₂ hu₂)).2
        rw [heq, h2] at h1
        exact Finset.mem_singleton.mp (h1 ▸ Finset.mem_singleton_self u₁)
      have hc1 : H₀.card = (H_priv.image rep).card := by
        rw [Finset.card_image_of_injOn hinj, hfull]
      have hc2 : (H_priv.image rep).card ≤ A_good.card :=
        Finset.card_le_card Finset.subset_union_right
      exact (min_le_left H₀.card d_P).trans (by omega)
    · have hne : (H₀ \ H_priv).Nonempty := by
        by_contra hnone
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnone
        exact hfull (Finset.Subset.antisymm (Finset.filter_subset _ _) hnone)
      obtain ⟨u, hu_sdiff⟩ := hne
      obtain ⟨huH₀, hu_np⟩ := Finset.mem_sdiff.mp hu_sdiff
      have hPu_sub : pathNbrs G p u ⊆ A_multi := by
        intro x hx
        obtain ⟨hux, hx_supp⟩ := mem_pathNbrs.mp hx
        have hx₀ : x ∈ A₀ := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_supp, u, huH₀, hux⟩
        refine Finset.mem_filter.mpr ⟨hx₀, ?_⟩
        by_contra hlt2
        have hu_mem : u ∈ G.neighborFinset x ∩ H₀ :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr hux.symm, huH₀⟩
        have hcard1 : (G.neighborFinset x ∩ H₀).card = 1 := by
          have hpos := Finset.card_pos.mpr ⟨u, hu_mem⟩
          omega
        have hinter_eq : G.neighborFinset x ∩ H₀ = {u} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun z hz => ?_⟩
          by_contra hzu
          have hsub : ({z, u} : Finset α) ⊆ G.neighborFinset x ∩ H₀ := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hz
            · rw [Finset.mem_singleton.mp hy']; exact hu_mem
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hzu] at hc
          omega
        exact hu_np (Finset.mem_filter.mpr ⟨huH₀, ⟨x, Finset.mem_filter.mpr ⟨hx₀, hinter_eq⟩⟩⟩)
      have hc := (hdP u huH₀).trans (Finset.card_le_card (hPu_sub.trans (Finset.subset_union_left : A_multi ⊆ A_good)))
      exact (min_le_right H₀.card d_P).trans hc
  let r := A_good.card
  refine ⟨r, hr_ge, fun hr1 => ?_⟩
  let I_good : Finset ℕ := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A_good
  have hI_card : I_good.card = r := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      have hi' : i ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      have hj' : j ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact getVert_inj_of_isPath hp hi' hj' heq
    · intro x hx
      have hx₀ := hAgood_sub hx
      have hx_supp := List.mem_toFinset.mp (Finset.mem_filter.mp hx₀).1
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
  let e : Fin r ↪o ℕ := I_good.orderEmbOfFin hI_card
  have he_mem : ∀ k : Fin r, e k ∈ I_good := fun k => I_good.orderEmbOfFin_mem hI_card k
  have he_le : ∀ k : Fin r, e k ≤ L := fun k => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (he_mem k)).1
    omega
  have he_Agood : ∀ k : Fin r, p.getVert (e k) ∈ A_good := fun k =>
    (Finset.mem_filter.mp (he_mem k)).2
  have hbounds_k : ∀ k : Fin r, H₀.card ≤ e k ∧ e k + H₀.card ≤ L := by
    intro k
    have hx₀ := hAgood_sub (he_Agood k)
    obtain ⟨_, u, huH₀, hux⟩ := Finset.mem_filter.mp hx₀
    have her_pos : 0 < (H₀.erase u).card := by
      rw [Finset.card_erase_of_mem huH₀]
      omega
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp her_pos
    obtain ⟨hvu, hvH₀⟩ := Finset.mem_erase.mp hv_er
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ :=
      exists_hamiltonian_path_between_of_ore G hH₀3 hore huH₀ hvH₀ hvu.symm
    have hq_disj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hH₀_sub (hq_supp z hz))
    have hbd := index_bounds_of_disjoint_path hmax hp hlen hq_path hq_disj
      (by rw [hlen]; exact he_le k) hux
    omega
  have hstep_k : ∀ k : ℕ, (hk : k + 1 < r) →
      e ⟨k, by omega⟩ + H₀.card + 1 ≤ e ⟨k + 1, hk⟩ := by
    intro k hk
    let k₀ : Fin r := ⟨k, by omega⟩
    let k₁ : Fin r := ⟨k + 1, hk⟩
    have hk_lt : e k₀ < e k₁ := e.strictMono (by simp [Fin.lt_def, k₀, k₁])
    have hne : p.getVert (e k₀) ≠ p.getVert (e k₁) := fun heq => by
      have hinj := getVert_inj_of_isPath hp (by rw [hlen]; exact he_le k₀)
        (by rw [hlen]; exact he_le k₁) heq
      omega
    obtain ⟨u, huH₀, v, hvH₀, huv, hux, hvy⟩ :=
      hdistinct_nbrs _ (he_Agood k₀) _ (he_Agood k₁) hne
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ :=
      exists_hamiltonian_path_between_of_ore G hH₀3 hore huH₀ hvH₀ huv
    have hq_disj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hH₀_sub (hq_supp z hz))
    have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hq_disj
      hk_lt (by rw [hlen]; exact he_le k₁) hux hvy
    dsimp only [k₀, k₁] at hgap ⊢
    omega
  have hprog : ∀ t : ℕ, (ht : t < r) →
      H₀.card + t * (H₀.card + 1) ≤ e ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
        intro ht
        simpa using (hbounds_k ⟨0, ht⟩).1
    | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hstep := hstep_k t ht
        have hmul : (t + 1) * (H₀.card + 1) = t * (H₀.card + 1) + (H₀.card + 1) := by ring
        omega
  have hlast_prog := hprog (r - 1) (by omega)
  have hlast_bd := (hbounds_k ⟨r - 1, by omega⟩).2
  have halg : (r + 1) * H₀.card + r =
      H₀.card + (r - 1) * (H₀.card + 1) + H₀.card + 1 := by
    have hrm1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hrm1]
    ring
  have hL_bound : (r + 1) * H₀.card + r ≤ L + 1 := by omega
  have hdisj_HP : Disjoint H p.support.toFinset := by
    rw [Finset.disjoint_left]
    intro z hzH hzP
    exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
  have hP_card : p.support.toFinset.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hsum_le : H.card + p.support.toFinset.card ≤ Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj_HP]
    exact Finset.card_le_univ _
  dsimp only [H] at hsum_le ⊢
  exact ⟨hL_bound, by omega⟩

/-! ## Section 2: All-`σ ≥ 5` Elimination of Non-Singleton Components under `deg(w) = 2` -/

omit [DecidableEq α] in
private lemma complComp_eq_of_support_iff_dc {G : SimpleGraph α} {a b a' b' u : α}
    {p : G.Walk a b} {q : G.Walk a' b'}
    (hsupp : ∀ v : α, v ∈ q.support ↔ v ∈ p.support) :
    complComp G q u = complComp G p u := by
  classical
  ext z
  simp only [complComp, Finset.mem_filter, Finset.mem_univ, true_and, hsupp]

private lemma attachSet_eq_of_support_iff_dc {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b a' b' : α} {p : G.Walk a b} {q : G.Walk a' b'} {H : Finset α}
    (hsupp : ∀ v : α, v ∈ q.support ↔ v ∈ p.support) :
    attachSet G q H = attachSet G p H := by
  ext x
  simp only [mem_attachSet, hsupp]

private lemma rotate_deg_two_start_dc [Nontrivial α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (hG : G.Connected) {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) (hdeg_a : G.degree a = 2) :
    ∃ a' : α, a' ≠ a ∧ b ≠ a ∧
      ∃ q : G.Walk a' b, q.IsPath ∧ q.length = L ∧
        (∀ v : α, v ∈ q.support ↔ v ∈ p.support) := by
  classical
  have hL_pos : 1 ≤ p.length := by
    by_contra h0
    have hp0 : p.length = 0 := by omega
    have hua : u ≠ a := fun heq => hu (heq ▸ p.start_mem_support)
    have hdeg_pos : 0 < G.degree a := hG.preconnected.degree_pos_of_nontrivial a
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg_pos)
    have hav : G.Adj a v := (G.mem_neighborFinset a v).mp hv
    have hv_np : v ∉ p.support := fun hm => by
      obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Walk.getVert_zero] at hk_eq
      exact hav.ne hk_eq
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hv_np hav.symm
  have hp1_mem : p.getVert 1 ∈ G.neighborFinset a := by
    rw [G.mem_neighborFinset]
    simpa using p.adj_getVert_succ (i := 0) (by omega)
  have her_pos : 0 < ((G.neighborFinset a).erase (p.getVert 1)).card := by
    rw [Finset.card_erase_of_mem hp1_mem, G.card_neighborFinset_eq_degree, hdeg_a]
    decide
  obtain ⟨z, hz_er⟩ := Finset.card_pos.mp her_pos
  obtain ⟨hz_ne1, hz_nbr⟩ := Finset.mem_erase.mp hz_er
  have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hz_nbr
  have hz_supp : z ∈ p.support := by
    by_contra hzn
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hzn haz.symm
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
  have hj0 : j ≠ 0 := fun h0 => by
    subst h0; rw [Walk.getVert_zero] at hj_eq; exact haz.ne hj_eq
  have hj1 : j ≠ 1 := fun h1 => hz_ne1 (hj_eq.symm.trans (congrArg p.getVert h1))
  have hnab : ¬ G.Adj a b := (longestPath_not_adj_endpoints_and_no_cycle_cross hG hmax hp hlen hu).1
  have hjL : j ≠ p.length := fun hL => hnab (by rw [← Walk.getVert_length p, ← hL, hj_eq]; exact haz)
  have hj_ge2 : 2 ≤ j := by omega
  have hj_lt : j < p.length := by omega
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath_dc hp (Nat.zero_le (j - 1)) (by omega)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath_dc hp (by omega : j ≤ p.length) le_rfl
  have ha_j : G.Adj (p.getVert 0) (p.getVert j) := by rw [Walk.getVert_zero, hj_eq]; exact haz
  have hp0_np2 : p.getVert 0 ∉ p₂.support := fun hm => by
    obtain ⟨t, ht1, ht2, hteq⟩ := (hp₂_supp _).mp hm
    have hinj := getVert_inj_of_isPath hp ht2 (Nat.zero_le _) hteq
    omega
  let s : G.Walk (p.getVert 0) (p.getVert p.length) := Walk.cons ha_j p₂
  have hs : s.IsPath := Walk.IsPath.cons hp₂ hp0_np2
  have hs_supp : ∀ x, x ∈ s.support ↔ x = p.getVert 0 ∨ ∃ t, j ≤ t ∧ t ≤ p.length ∧ p.getVert t = x := by
    intro x
    rw [Walk.support_cons, List.mem_cons, hp₂_supp]
  have hdisj : ∀ x ∈ p₁.reverse.support, x ∈ s.support → x = p.getVert 0 := by
    intro x hx1 hxs
    have hxp1 : x ∈ p₁.support := by simpa using hx1
    obtain ⟨t₁, _, ht₁_hi, ht₁_eq⟩ := (hp₁_supp x).mp hxp1
    rcases (hs_supp x).mp hxs with heq | ⟨t₂, ht₂_lo, ht₂_hi, ht₂_eq⟩
    · exact heq
    · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht₂_hi (ht₁_eq.trans ht₂_eq.symm)
      omega
  obtain ⟨hq', hq'_supp⟩ := append_isPath_of_disjoint_dc hp₁.reverse hs hdisj
  let q' := p₁.reverse.append s
  let q : G.Walk (p.getVert (j - 1)) b := q'.copy rfl (Walk.getVert_length p)
  have hq : q.IsPath := by simpa [q] using hq'
  have hq_len : q.length = L := by
    simp only [q, Walk.length_copy, q', Walk.length_append, Walk.length_reverse, s,
      Walk.length_cons, hp₁_len, hp₂_len, hlen]
    omega
  have hq_supp_iff : ∀ v : α, v ∈ q.support ↔ v ∈ p.support := by
    intro v
    have hq_eq : q.support = q'.support := by simp [q]
    rw [hq_eq, hq'_supp, Walk.support_reverse, List.mem_reverse, hp₁_supp, hs_supp,
      Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro (⟨t, _, ht2, rfl⟩ | h0 | ⟨t, _, ht2, rfl⟩)
      · exact ⟨t, rfl, by omega⟩
      · exact ⟨0, h0.symm, Nat.zero_le _⟩
      · exact ⟨t, rfl, ht2⟩
    · rintro ⟨t, rfl, ht2⟩
      by_cases ht0 : t = 0
      · exact Or.inr (Or.inl (ht0 ▸ rfl))
      · by_cases htj1 : t ≤ j - 1
        · exact Or.inl ⟨t, Nat.zero_le _, htj1, rfl⟩
        · exact Or.inr (Or.inr ⟨t, by omega, ht2, rfl⟩)
  have ha'_ne : p.getVert (j - 1) ≠ a := fun heq => by
    have hinj := getVert_inj_of_isPath hp (by omega : j - 1 ≤ p.length) (Nat.zero_le _)
      (heq.trans (Walk.getVert_zero p).symm)
    omega
  have hb_ne : b ≠ a := fun heq => by
    have hinj := getVert_inj_of_isPath hp le_rfl (Nat.zero_le _)
      ((Walk.getVert_length p).trans (heq.trans (Walk.getVert_zero p).symm))
    omega
  exact ⟨p.getVert (j - 1), ha'_ne, hb_ne, q, hq, hq_len, hq_supp_iff⟩

private lemma exists_longestPath_same_support_high_endpoints_dc [Nontrivial α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.Connected) {L σ : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) (hdeg_w : G.degree w = 2)
    (hother : ∀ v : α, v ≠ w → σ ≤ G.degree v) :
    ∃ a' b' : α, ∃ q : G.Walk a' b', q.IsPath ∧ q.length = L ∧
      (∀ v : α, v ∈ q.support ↔ v ∈ p.support) ∧ σ ≤ G.degree a' ∧ σ ≤ G.degree b' := by
  by_cases haw : a = w
  · subst haw
    obtain ⟨a', ha'w, hbw, q, hq, hq_len, hq_supp⟩ :=
      rotate_deg_two_start_dc hG hmax hp hlen hu hdeg_w
    exact ⟨a', b, q, hq, hq_len, hq_supp, hother a' ha'w, hother b hbw⟩
  · by_cases hbw : b = w
    · subst hbw
      have hu_rev : u ∉ p.reverse.support := by simpa using hu
      obtain ⟨b', hb'w, haw', q_rev, hq_rev, hq_len, hq_supp⟩ :=
        rotate_deg_two_start_dc hG hmax hp.reverse (by simp [hlen]) hu_rev hdeg_w
      exact ⟨b', a, q_rev, hq_rev, hq_len, fun v => by simpa using hq_supp v,
        hother b' hb'w, hother a haw'⟩
    · exact ⟨a, b, p, hp, hlen, fun _ => Iff.rfl, hother a haw, hother b hbw⟩

/-- **All-`σ ≥ 5` Elimination of Non-Singleton Components under `deg(w) = 2`**:
In any nontrivial connected WOWII 189 graph with `σ(G) ≥ 5` having a vertex of degree `2`,
no longest path `p` can admit a complement component `H` with `3 ≤ |H|`, `2 * |H| ≥ σ(G) + 4`,
and `3 ≤ |attachSet G p H|`. -/
theorem not_complComp_card_ge_two_of_exists_deg_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hdeg2 : ∃ w : α, G.degree w = 2)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support)
    (hH3 : 3 ≤ (complComp G p u).card)
    (hH_ge : secondSmallestDegree G + 4 ≤ 2 * (complComp G p u).card)
    (hA3 : 3 ≤ (attachSet G p (complComp G p u)).card) : False := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p u
  have hcard_le : Fintype.card α ≤ 3 * σ + 1 :=
    card_le_three_sigma_add_one_of_exists_degree_two G hG hσ (by omega) hdeg2
  obtain ⟨w, hw2⟩ := hdeg2
  have hw_lt : G.degree w < σ := by dsimp only [σ]; omega
  have hother : ∀ v : α, v ≠ w → σ ≤ G.degree v := fun v hv => by
    by_contra hlt
    have hsub : ({w, v} : Finset α) ⊆ Finset.univ.filter fun z => G.degree z < σ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hv.symm] at hc
    omega
  by_cases hH_ge_σ : σ ≤ H.card
  · obtain ⟨a', b', q, hq, hq_len, hq_supp, ha'_deg, hb'_deg⟩ :=
      exists_longestPath_same_support_high_endpoints_dc hG hmax hp hlen hu hw2 hother
    have hu' : u ∉ q.support := fun hm => hu ((hq_supp u).mp hm)
    have hH_eq' : complComp G q u = H := complComp_eq_of_support_iff_dc hq_supp
    have hA_eq' : attachSet G q (complComp G q u) = attachSet G p H := by
      rw [hH_eq']; exact attachSet_eq_of_support_iff_dc hq_supp
    have hL_ge := longestPath_length_ge_endpoints_add_attach_sub_one hG hmax hq hq_len hu'
      (by rw [hH_eq']; dsimp only [H] at hH3 ⊢; omega)
      (by rw [hA_eq']; dsimp only [H] at hA3 ⊢; omega)
    rw [hA_eq'] at hL_ge
    have hdisj : Disjoint H p.support.toFinset := by
      rw [Finset.disjoint_left]
      intro z hzH hzP
      exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
    have hP_card : p.support.toFinset.card = L + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
    have hsum_le : H.card + p.support.toFinset.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    dsimp only [H, σ] at hL_ge hH_ge_σ hcard_le hsum_le ha'_deg hb'_deg hA3 ⊢
    omega
  · have hH_le_σ1 : H.card ≤ σ - 1 := by omega
    have hσ6 : 6 ≤ σ := by dsimp only [H, σ] at hH_ge hH_le_σ1 ⊢; omega
    have hH5 : 5 ≤ H.card := by dsimp only [H, σ] at hH_ge hσ6 ⊢; omega
    by_cases hwH : w ∈ H
    · by_cases hH_eq : H.card = σ - 1
      · have haw : a ≠ w := fun heq => complComp_disjoint_support hwH (heq ▸ p.start_mem_support)
        have hbw : b ≠ w := fun heq => complComp_disjoint_support hwH (heq ▸ p.end_mem_support)
        have ha_deg := hother a haw
        have hb_deg := hother b hbw
        have hL_ge := longestPath_length_ge_endpoints_add_attach_sub_one hG hmax hp hlen hu
          (by omega) (by omega)
        have hdisj : Disjoint H p.support.toFinset := by
          rw [Finset.disjoint_left]
          intro z hzH hzP
          exact complComp_disjoint_support hzH (List.mem_toFinset.mp hzP)
        have hP_card : p.support.toFinset.card = L + 1 := by
          rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
        have hsum_le : H.card + p.support.toFinset.card ≤ Fintype.card α := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        dsimp only [H, σ] at hL_ge hH_eq hA3 hcard_le hsum_le ⊢
        omega
      · have hH_le_σ2 : H.card ≤ σ - 2 := by omega
        have hσ8 : 8 ≤ σ := by dsimp only [H, σ] at hH_ge hH_le_σ2 ⊢; omega
        have hH6 : 6 ≤ H.card := by dsimp only [H, σ] at hH_ge hσ8 ⊢; omega
        let H' := H.erase w
        have hH'_card : H'.card = H.card - 1 := by
          rw [Finset.card_erase_of_mem hwH]
        have hH'5 : 5 ≤ H'.card := by omega
        have hH'_sub : H' ⊆ H := Finset.erase_subset _ _
        have hore_H' : ∀ x ∈ H', ∀ y ∈ H', x ≠ y → ¬ G.Adj x y →
            H'.card + 1 ≤ (G.neighborFinset x ∩ H').card + (G.neighborFinset y ∩ H').card := by
          intro x hx y hy _ _
          obtain ⟨hxw, hxH⟩ := Finset.mem_erase.mp hx
          obtain ⟨hyw, hyH⟩ := Finset.mem_erase.mp hy
          have hdx := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
            (by dsimp only [H] at hH6 ⊢; omega) hxH (hother x hxw)
          have hdy := two_mul_degH_ge_sigma_of_card_ge_four G hG hσ hσ5 hmax hp hlen
            (by dsimp only [H] at hH6 ⊢; omega) hyH (hother y hyw)
          have hsub_x : (G.neighborFinset x ∩ H).erase w ⊆ G.neighborFinset x ∩ H' := by
            intro z hz
            obtain ⟨hzw, hz_inter⟩ := Finset.mem_erase.mp hz
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz_inter
            exact Finset.mem_inter.mpr ⟨hz_nbr, Finset.mem_erase.mpr ⟨hzw, hzH⟩⟩
          have hsub_y : (G.neighborFinset y ∩ H).erase w ⊆ G.neighborFinset y ∩ H' := by
            intro z hz
            obtain ⟨hzw, hz_inter⟩ := Finset.mem_erase.mp hz
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz_inter
            exact Finset.mem_inter.mpr ⟨hz_nbr, Finset.mem_erase.mpr ⟨hzw, hzH⟩⟩
          have hcx : (G.neighborFinset x ∩ H).card - 1 ≤ (G.neighborFinset x ∩ H').card := by
            by_cases hm : w ∈ G.neighborFinset x ∩ H
            · calc (G.neighborFinset x ∩ H).card - 1
                  = ((G.neighborFinset x ∩ H).erase w).card := (Finset.card_erase_of_mem hm).symm
                _ ≤ (G.neighborFinset x ∩ H').card := Finset.card_le_card hsub_x
            · rw [Finset.erase_eq_of_notMem hm] at hsub_x
              exact (Nat.sub_le _ _).trans (Finset.card_le_card hsub_x)
          have hcy : (G.neighborFinset y ∩ H).card - 1 ≤ (G.neighborFinset y ∩ H').card := by
            by_cases hm : w ∈ G.neighborFinset y ∩ H
            · calc (G.neighborFinset y ∩ H).card - 1
                  = ((G.neighborFinset y ∩ H).erase w).card := (Finset.card_erase_of_mem hm).symm
                _ ≤ (G.neighborFinset y ∩ H').card := Finset.card_le_card hsub_y
            · rw [Finset.erase_eq_of_notMem hm] at hsub_y
              exact (Nat.sub_le _ _).trans (Finset.card_le_card hsub_y)
          dsimp only [H, σ] at hdx hdy hcx hcy hH'_card hH_le_σ2 ⊢
          omega
        have hdP_H' : ∀ v ∈ H', σ - H'.card ≤ (pathNbrs G p v).card := by
          intro v hv
          obtain ⟨hvw, hvH⟩ := Finset.mem_erase.mp hv
          have hdeg_split : G.degree v = (G.neighborFinset v ∩ H).card + (pathNbrs G p v).card := by
            rw [complComp_deg_eq_add_pathNbrs hvH, complComp_filter_eq_inter_dc]
          have hsub_H : G.neighborFinset v ∩ H ⊆ H.erase v := by
            intro z hz
            obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp hz_nbr).ne.symm, hzH⟩
          have hc_H := (Finset.card_le_card hsub_H).trans (by rw [Finset.card_erase_of_mem hvH])
          have hv_deg := hother v hvw
          omega
        obtain ⟨r, hr_min, hr_bd⟩ := card_ge_of_ore_subset_complComp hmax hp hlen hH'_sub
          (by omega) hore_H' hdP_H'
        have hr_ge3 : 3 ≤ r := by
          have : 3 ≤ min H'.card (σ - H'.card) := le_min (by omega) (by omega)
          omega
        have hV_ge := (hr_bd (by omega)).2
        dsimp only [H, σ] at hV_ge hcard_le hH'_card hH_ge hσ8 hH_le_σ2 ⊢
        by_cases hlast : H'.card = σ - 3
        · have : 5 * H'.card + 4 ≤ (r + 1) * H'.card + r + (H'.card + 1) := by nlinarith
          omega
        · have : 4 ≤ σ - H'.card := by omega
          have hr_ge4 : 4 ≤ r := le_trans (le_min (by omega) this) hr_min
          have : 6 * H'.card + 5 ≤ (r + 1) * H'.card + r + (H'.card + 1) := by nlinarith
          omega
    · have hH_deg : ∀ v ∈ H, σ ≤ G.degree v := fun v hv =>
        hother v (fun heq => hwH (heq ▸ hv))
      have hore_H := ore_of_complComp_card_le_sigma_sub_one G hG hσ hσ5 hmax hp hlen
        (by dsimp only [H] at hH5 ⊢; omega) hH_le_σ1 hH_deg
      have hdP_H : ∀ v ∈ H, σ + 1 - H.card ≤ (pathNbrs G p v).card := by
        intro v hv
        have hdeg_split : G.degree v = (G.neighborFinset v ∩ H).card + (pathNbrs G p v).card := by
          rw [complComp_deg_eq_add_pathNbrs hv, complComp_filter_eq_inter_dc]
        have hsub_H : G.neighborFinset v ∩ H ⊆ H.erase v := by
          intro z hz
          obtain ⟨hz_nbr, hzH⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp hz_nbr).ne.symm, hzH⟩
        have hc_H := (Finset.card_le_card hsub_H).trans (by rw [Finset.card_erase_of_mem hv])
        have hv_deg := hH_deg v hv
        omega
      obtain ⟨r, hr_min, hr_bd⟩ := card_ge_of_ore_subset_complComp hmax hp hlen
        (Finset.Subset.rfl : H ⊆ complComp G p u) (by dsimp only [H] at hH3 ⊢; omega) hore_H hdP_H
      have hr_ge2 : 2 ≤ r := by
        have : 2 ≤ min H.card (σ + 1 - H.card) := le_min (by omega) (by omega)
        omega
      have hV_ge := (hr_bd (by omega)).2
      dsimp only [H, σ] at hr_min hV_ge hcard_le hH_ge hσ6 hH5 hH_le_σ1 ⊢
      by_cases h1 : (complComp G p u).card = secondSmallestDegree G - 1
      · have : 4 * (complComp G p u).card + 2 ≤ (r + 1) * (complComp G p u).card + r + (complComp G p u).card := by nlinarith
        omega
      · by_cases h2 : (complComp G p u).card = secondSmallestDegree G - 2
        · have : 3 ≤ min (complComp G p u).card (secondSmallestDegree G + 1 - (complComp G p u).card) := le_min (by omega) (by omega)
          have hr_ge3 : 3 ≤ r := le_trans this hr_min
          have : 5 * (complComp G p u).card + 3 ≤ (r + 1) * (complComp G p u).card + r + (complComp G p u).card := by nlinarith
          omega
        · have : 4 ≤ min (complComp G p u).card (secondSmallestDegree G + 1 - (complComp G p u).card) := le_min (by omega) (by omega)
          have hr_ge4 : 4 ≤ r := le_trans this hr_min
          have : 6 * (complComp G p u).card + 4 ≤ (r + 1) * (complComp G p u).card + r + (complComp G p u).card := by nlinarith
          omega

/-- **All-`σ ≥ 5` Degree-2 Singleton-Complement Reduction**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 5` having a vertex
`w` of degree `2`, every longest path `p` has length `L = |V(G)| - 2` and misses **only** `w`
(`V(G) = V(p) ∪ {w}`). -/
theorem compl_eq_singleton_of_exists_deg_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    {w : α} (hw2 : G.degree w = 2) :
    ∃ L : ℕ, L + 2 = Fintype.card α ∧
      (∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L) ∧
      (∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = L) ∧
      ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L →
        w ∉ p.support ∧ ∀ v : α, v ∉ p.support → v = w := by
  classical
  have hnt' : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = Fintype.card α := by
    rintro ⟨a, b, p, hp, hlen⟩
    have hcard : p.support.toFinset.card = Fintype.card α := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
    have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact hnt ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp fun v => by
      rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ v⟩
  obtain ⟨L, hmax, hexL, hbranch⟩ :=
    longestPath_dichotomy_ge_sigma_add_four G hG h2c hσ hσ5 hnt'
  rcases hbranch with ⟨a, b, p, hp, hlen, ⟨u, hu⟩, hcomp⟩ | ⟨w', hw'_lt, _, _, hfor⟩
  · obtain ⟨hH3, hH_ge, hA3⟩ := hcomp u hu
    exact False.elim (not_complComp_card_ge_two_of_exists_deg_two G hG hσ hσ5 ⟨w, hw2⟩
      hmax hp hlen hu hH3 hH_ge hA3)
  · have hw'_eq : w' = w := by
      by_contra hne
      have hsub : ({w', w} : Finset α) ⊆
          Finset.univ.filter fun z => G.degree z < secondSmallestDegree G := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_lt⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hne] at hc
      omega
    rw [← hw'_eq] at hw2
    have hfor_eq : ∀ a b : α, ∀ p : G.Walk a b, p.IsPath → p.length = L →
        w' ∉ p.support ∧ ∀ v : α, v ∉ p.support → v = w' := by
      intro a b p hp hlen
      obtain ⟨hw_np, _, hother_comp⟩ := hfor a b p hp hlen
      refine ⟨hw_np, fun v hv => ?_⟩
      by_contra hvw
      obtain ⟨hH3, hH_ge, hA3⟩ := hother_comp v hv hvw
      exact not_complComp_card_ge_two_of_exists_deg_two G hG hσ hσ5 ⟨w', hw2⟩
        hmax hp hlen hv hH3 hH_ge hA3
    rcases hexL with ⟨a₀, b₀, p₀, hp₀, hlen₀⟩
    obtain ⟨hw₀, hW_eq₀⟩ := hfor_eq a₀ b₀ p₀ hp₀ hlen₀
    have hP_eq : p₀.support.toFinset = (Finset.univ : Finset α).erase w' := by
      ext z
      simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun hz heq => hw₀ (heq ▸ hz)
      · intro hzw
        by_contra hnp
        exact hzw (hW_eq₀ z hnp)
    have hP_card : p₀.support.toFinset.card = L + 1 := by
      rw [List.toFinset_card_of_nodup hp₀.support_nodup, Walk.length_support, hlen₀]
    have hL2 : L + 2 = Fintype.card α := by
      have hc := congrArg Finset.card hP_eq
      rw [hP_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos
      omega
    exact ⟨L, hL2, hmax, ⟨a₀, b₀, p₀, hp₀, hlen₀⟩, fun a b p hp hlen => by simpa [hw'_eq] using hfor_eq a b p hp hlen⟩

/-! ## Section 3: Path Obstructions, `2`-Connectedness of `G - {w}`, and `2|V(G)| ≤ 5σ + 1` -/

omit [Fintype α] [DecidableEq α] in
private lemma not_adj_succ_succ_of_universal_missed_dc
    {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    {ix iy : ℕ} (hix_lt : ix + 3 ≤ iy) (hiy_le : iy + 2 ≤ L)
    (hwi : G.Adj w (p.getVert ix)) (hwj : G.Adj w (p.getVert iy)) :
    ¬ G.Adj (p.getVert (ix + 1)) (p.getVert (iy + 1)) := by
  intro hadj
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath_dc hp (Nat.zero_le ix) (by omega : ix ≤ p.length)
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath_dc hp (by omega : ix + 1 ≤ iy) (by omega : iy ≤ p.length)
  obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath_dc hp (by omega : iy + 1 ≤ p.length) le_rfl
  have hpi1_np3 : p.getVert (ix + 1) ∉ p₃.support := fun hm => by
    obtain ⟨t, _, ht2, hteq⟩ := (hp₃_supp _).mp hm
    have := getVert_inj_of_isPath hp (by omega : ix + 1 ≤ p.length) ht2 hteq.symm
    omega
  let s₁ : G.Walk (p.getVert (ix + 1)) (p.getVert p.length) := Walk.cons hadj p₃
  have hs₁ : s₁.IsPath := Walk.IsPath.cons hp₃ hpi1_np3
  have hs₁_supp : ∀ z, z ∈ s₁.support ↔
      z = p.getVert (ix + 1) ∨ ∃ t, iy + 1 ≤ t ∧ t ≤ p.length ∧ p.getVert t = z := fun z => by
    rw [Walk.support_cons, List.mem_cons, hp₃_supp z]
  have hdisj21 : ∀ z ∈ p₂.reverse.support, z ∈ s₁.support → z = p.getVert (ix + 1) := by
    intro z hz2 hzs1
    have hzp2 : z ∈ p₂.support := by simpa using hz2
    obtain ⟨t₂, _, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hzp2
    rcases (hs₁_supp z).mp hzs1 with heq | ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩
    · exact heq
    · have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) ht3_hi (ht2_eq.trans ht3_eq.symm)
      omega
  obtain ⟨hs₂, hs₂_supp⟩ := append_isPath_of_disjoint_dc hp₂.reverse hs₁ hdisj21
  let s₂ := p₂.reverse.append s₁
  have hw_ns2 : w ∉ s₂.support := by
    intro hm
    rw [hs₂_supp] at hm
    rcases hm with hz2 | hzs1
    · have hzp2 : w ∈ p₂.support := by simpa using hz2
      obtain ⟨t, _, ht2, hteq⟩ := (hp₂_supp w).mp hzp2
      exact hw (hteq ▸ getVert_mem_supp_of_bounds_dc (by omega))
    · rcases (hs₁_supp w).mp hzs1 with heq | ⟨t, _, ht2, hteq⟩
      · exact hw (heq ▸ getVert_mem_supp_of_bounds_dc (by omega : ix + 1 ≤ p.length))
      · exact hw (hteq ▸ getVert_mem_supp_of_bounds_dc ht2)
  let s₃ : G.Walk w (p.getVert p.length) := Walk.cons hwj s₂
  have hs₃ : s₃.IsPath := Walk.IsPath.cons hs₂ hw_ns2
  have hpix_ns3 : p.getVert ix ∉ s₃.support := by
    intro hm
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with heq | hms2
    · exact hw (heq ▸ getVert_mem_supp_of_bounds_dc (by omega : ix ≤ p.length))
    · rw [hs₂_supp] at hms2
      rcases hms2 with hz2 | hzs1
      · have hzp2 : p.getVert ix ∈ p₂.support := by simpa using hz2
        obtain ⟨t, ht1, ht2, hteq⟩ := (hp₂_supp _).mp hzp2
        have := getVert_inj_of_isPath hp (by omega : t ≤ p.length) (by omega : ix ≤ p.length) hteq
        omega
      · rcases (hs₁_supp _).mp hzs1 with heq | ⟨t, ht1, ht2, hteq⟩
        · have := getVert_inj_of_isPath hp (by omega : ix ≤ p.length) (by omega : ix + 1 ≤ p.length) heq
          omega
        · have := getVert_inj_of_isPath hp (by omega : ix ≤ p.length) ht2 hteq.symm
          omega
  let s₄ : G.Walk (p.getVert ix) (p.getVert p.length) := Walk.cons hwi.symm s₃
  have hs₄ : s₄.IsPath := Walk.IsPath.cons hs₃ hpix_ns3
  have hdisj14 : ∀ z ∈ p₁.support, z ∈ s₄.support → z = p.getVert ix := by
    intro z hz1 hzs4
    obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := (hp₁_supp z).mp hz1
    rw [Walk.support_cons, List.mem_cons] at hzs4
    rcases hzs4 with heq | hzs3
    · exact heq
    · rw [Walk.support_cons, List.mem_cons] at hzs3
      rcases hzs3 with heqw | hms2
      · exact absurd (heqw ▸ ht1_eq ▸ getVert_mem_supp_of_bounds_dc (by omega : t₁ ≤ p.length)) hw
      · rw [hs₂_supp] at hms2
        rcases hms2 with hz2 | hzs1
        · have hzp2 : z ∈ p₂.support := by simpa using hz2
          obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hzp2
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht1_eq.trans ht2_eq.symm)
          omega
        · rcases (hs₁_supp z).mp hzs1 with heq | ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : ix + 1 ≤ p.length)
              (ht1_eq.trans heq)
            omega
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht3_hi
              (ht1_eq.trans ht3_eq.symm)
            omega
  obtain ⟨hq, _⟩ := append_isPath_of_disjoint_dc hp₁ hs₄ hdisj14
  let q := p₁.append s₄
  have hq_len : q.length = L + 1 := by
    simp only [q, Walk.length_append, s₄, s₃, s₂, s₁, Walk.length_cons, Walk.length_reverse,
      hp₁_len, hp₂_len, hp₃_len, hlen]
    omega
  have hle := hmax (p.getVert 0) (p.getVert p.length) q hq
  omega

omit [Fintype α] [DecidableEq α] in
private lemma twin_bypass_not_adj_dc
    {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    {ix iy : ℕ} (hix_ge : 2 ≤ ix) (hix_lt : ix + 3 ≤ iy) (hiy_le : iy + 2 ≤ L)
    (hwx : G.Adj w (p.getVert ix)) (hwy : G.Adj w (p.getVert iy))
    (hbyp : G.Adj (p.getVert (ix - 1)) (p.getVert (ix + 1))) :
    ¬ G.Adj (p.getVert ix) (p.getVert (iy - 1)) ∧
    ¬ G.Adj (p.getVert ix) (p.getVert (iy + 1)) := by
  constructor
  · intro hadj
    obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath_dc hp (Nat.zero_le (ix - 1)) (by omega : ix - 1 ≤ p.length)
    obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath_dc hp (by omega : ix + 1 ≤ iy - 1) (by omega : iy - 1 ≤ p.length)
    obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath_dc hp (by omega : iy ≤ p.length) le_rfl
    have hw_np3 : w ∉ p₃.support := fun hm => by
      obtain ⟨t, _, ht2, hteq⟩ := (hp₃_supp w).mp hm
      exact hw (hteq ▸ getVert_mem_supp_of_bounds_dc ht2)
    let r₁ : G.Walk w (p.getVert p.length) := Walk.cons hwy p₃
    have hr₁ : r₁.IsPath := Walk.IsPath.cons hp₃ hw_np3
    have hix_nr1 : p.getVert ix ∉ r₁.support := fun hm => by
      rw [Walk.support_cons, List.mem_cons] at hm
      rcases hm with heqw | hm3
      · exact hw (heqw ▸ getVert_mem_supp_of_bounds_dc (by omega : ix ≤ p.length))
      · obtain ⟨t, ht1, ht2, hteq⟩ := (hp₃_supp _).mp hm3
        have := getVert_inj_of_isPath hp (by omega : ix ≤ p.length) ht2 hteq.symm
        omega
    let r₂ : G.Walk (p.getVert ix) (p.getVert p.length) := Walk.cons hwx.symm r₁
    have hr₂ : r₂.IsPath := Walk.IsPath.cons hr₁ hix_nr1
    have him1_nr2 : p.getVert (iy - 1) ∉ r₂.support := fun hm => by
      rw [Walk.support_cons, List.mem_cons] at hm
      rcases hm with heqix | hmr1
      · have := getVert_inj_of_isPath hp (by omega : ix ≤ p.length) (by omega : iy - 1 ≤ p.length) heqix.symm
        omega
      · rw [Walk.support_cons, List.mem_cons] at hmr1
        rcases hmr1 with heqw | hm3
        · exact hw (heqw ▸ getVert_mem_supp_of_bounds_dc (by omega : iy - 1 ≤ p.length))
        · obtain ⟨t, ht1, ht2, hteq⟩ := (hp₃_supp _).mp hm3
          have := getVert_inj_of_isPath hp (by omega : iy - 1 ≤ p.length) ht2 hteq.symm
          omega
    let r₃ : G.Walk (p.getVert (iy - 1)) (p.getVert p.length) := Walk.cons hadj.symm r₂
    have hr₃ : r₃.IsPath := Walk.IsPath.cons hr₂ him1_nr2
    have hdisj23 : ∀ z ∈ p₂.support, z ∈ r₃.support → z = p.getVert (iy - 1) := by
      intro z hz2 hzr3
      obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
      rw [Walk.support_cons, List.mem_cons] at hzr3
      rcases hzr3 with heq | hzr2
      · exact heq
      · rw [Walk.support_cons, List.mem_cons] at hzr2
        rcases hzr2 with heqix | hzr1
        · have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) (by omega : ix ≤ p.length)
            (ht2_eq.trans heqix)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hzr1
          rcases hzr1 with heqw | hm3
          · exact absurd (heqw ▸ ht2_eq ▸ getVert_mem_supp_of_bounds_dc (by omega : t₂ ≤ p.length)) hw
          · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp z).mp hm3
            have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) ht3_hi
              (ht2_eq.trans ht3_eq.symm)
            omega
    obtain ⟨hr₄, hr₄_supp⟩ := append_isPath_of_disjoint_dc hp₂ hr₃ hdisj23
    let r₄ := p₂.append r₃
    have him_nr4 : p.getVert (ix - 1) ∉ r₄.support := by
      intro hm
      rw [hr₄_supp] at hm
      rcases hm with hz2 | hzr3
      · obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp _).mp hz2
        have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : t₂ ≤ p.length)
          ht2_eq.symm
        omega
      · rw [Walk.support_cons, List.mem_cons] at hzr3
        rcases hzr3 with heq | hzr2
        · have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : iy - 1 ≤ p.length) heq
          omega
        · rw [Walk.support_cons, List.mem_cons] at hzr2
          rcases hzr2 with heqix | hzr1
          · have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : ix ≤ p.length) heqix
            omega
          · rw [Walk.support_cons, List.mem_cons] at hzr1
            rcases hzr1 with heqw | hm3
            · exact hw (heqw ▸ getVert_mem_supp_of_bounds_dc (by omega : ix - 1 ≤ p.length))
            · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp _).mp hm3
              have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) ht3_hi ht3_eq.symm
              omega
    let r₅ : G.Walk (p.getVert (ix - 1)) (p.getVert p.length) := Walk.cons hbyp r₄
    have hr₅ : r₅.IsPath := Walk.IsPath.cons hr₄ him_nr4
    have hdisj15 : ∀ z ∈ p₁.support, z ∈ r₅.support → z = p.getVert (ix - 1) := by
      intro z hz1 hzr5
      obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := (hp₁_supp z).mp hz1
      rw [Walk.support_cons, List.mem_cons] at hzr5
      rcases hzr5 with heq | hzr4
      · exact heq
      · rw [hr₄_supp] at hzr4
        rcases hzr4 with hz2 | hzr3
        · obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht1_eq.trans ht2_eq.symm)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hzr3
          rcases hzr3 with heq | hzr2
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : iy - 1 ≤ p.length)
              (ht1_eq.trans heq)
            omega
          · rw [Walk.support_cons, List.mem_cons] at hzr2
            rcases hzr2 with heqix | hzr1
            · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : ix ≤ p.length)
                (ht1_eq.trans heqix)
              omega
            · rw [Walk.support_cons, List.mem_cons] at hzr1
              rcases hzr1 with heqw | hm3
              · exact absurd (heqw ▸ ht1_eq ▸ getVert_mem_supp_of_bounds_dc (by omega : t₁ ≤ p.length)) hw
              · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp z).mp hm3
                have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht3_hi
                  (ht1_eq.trans ht3_eq.symm)
                omega
    obtain ⟨hq, _⟩ := append_isPath_of_disjoint_dc hp₁ hr₅ hdisj15
    let q := p₁.append r₅
    have hq_len : q.length = L + 1 := by
      simp only [q, Walk.length_append, r₅, r₄, r₃, r₂, r₁, Walk.length_cons,
        hp₁_len, hp₂_len, hp₃_len, hlen]
      omega
    have hle := hmax (p.getVert 0) (p.getVert p.length) q hq
    omega
  · intro hadj
    obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := walk_subpath_dc hp (Nat.zero_le (ix - 1)) (by omega : ix - 1 ≤ p.length)
    obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := walk_subpath_dc hp (by omega : ix + 1 ≤ iy) (by omega : iy ≤ p.length)
    obtain ⟨p₃, hp₃, hp₃_len, hp₃_supp⟩ := walk_subpath_dc hp (by omega : iy + 1 ≤ p.length) le_rfl
    have hix_np3 : p.getVert ix ∉ p₃.support := fun hm => by
      obtain ⟨t, ht1, ht2, hteq⟩ := (hp₃_supp _).mp hm
      have := getVert_inj_of_isPath hp (by omega : ix ≤ p.length) ht2 hteq.symm
      omega
    let r₁ : G.Walk (p.getVert ix) (p.getVert p.length) := Walk.cons hadj p₃
    have hr₁ : r₁.IsPath := Walk.IsPath.cons hp₃ hix_np3
    have hw_nr1 : w ∉ r₁.support := fun hm => by
      rw [Walk.support_cons, List.mem_cons] at hm
      rcases hm with heqix | hm3
      · exact hw (heqix ▸ getVert_mem_supp_of_bounds_dc (by omega : ix ≤ p.length))
      · obtain ⟨t, _, ht2, hteq⟩ := (hp₃_supp w).mp hm3
        exact hw (hteq ▸ getVert_mem_supp_of_bounds_dc ht2)
    let r₂ : G.Walk w (p.getVert p.length) := Walk.cons hwx r₁
    have hr₂ : r₂.IsPath := Walk.IsPath.cons hr₁ hw_nr1
    have hiy_nr2 : p.getVert iy ∉ r₂.support := fun hm => by
      rw [Walk.support_cons, List.mem_cons] at hm
      rcases hm with heqw | hmr1
      · exact hw (heqw ▸ getVert_mem_supp_of_bounds_dc (by omega : iy ≤ p.length))
      · rw [Walk.support_cons, List.mem_cons] at hmr1
        rcases hmr1 with heqix | hm3
        · have := getVert_inj_of_isPath hp (by omega : iy ≤ p.length) (by omega : ix ≤ p.length) heqix
          omega
        · obtain ⟨t, ht1, ht2, hteq⟩ := (hp₃_supp _).mp hm3
          have := getVert_inj_of_isPath hp (by omega : iy ≤ p.length) ht2 hteq.symm
          omega
    let r₃ : G.Walk (p.getVert iy) (p.getVert p.length) := Walk.cons hwy.symm r₂
    have hr₃ : r₃.IsPath := Walk.IsPath.cons hr₂ hiy_nr2
    have hdisj23 : ∀ z ∈ p₂.support, z ∈ r₃.support → z = p.getVert iy := by
      intro z hz2 hzr3
      obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
      rw [Walk.support_cons, List.mem_cons] at hzr3
      rcases hzr3 with heq | hzr2
      · exact heq
      · rw [Walk.support_cons, List.mem_cons] at hzr2
        rcases hzr2 with heqw | hzr1
        · exact absurd (heqw ▸ ht2_eq ▸ getVert_mem_supp_of_bounds_dc (by omega : t₂ ≤ p.length)) hw
        · rw [Walk.support_cons, List.mem_cons] at hzr1
          rcases hzr1 with heqix | hm3
          · have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) (by omega : ix ≤ p.length)
              (ht2_eq.trans heqix)
            omega
          · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp z).mp hm3
            have := getVert_inj_of_isPath hp (by omega : t₂ ≤ p.length) ht3_hi
              (ht2_eq.trans ht3_eq.symm)
            omega
    obtain ⟨hr₄, hr₄_supp⟩ := append_isPath_of_disjoint_dc hp₂ hr₃ hdisj23
    let r₄ := p₂.append r₃
    have him_nr4 : p.getVert (ix - 1) ∉ r₄.support := by
      intro hm
      rw [hr₄_supp] at hm
      rcases hm with hz2 | hzr3
      · obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp _).mp hz2
        have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : t₂ ≤ p.length)
          ht2_eq.symm
        omega
      · rw [Walk.support_cons, List.mem_cons] at hzr3
        rcases hzr3 with heq | hzr2
        · have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : iy ≤ p.length) heq
          omega
        · rw [Walk.support_cons, List.mem_cons] at hzr2
          rcases hzr2 with heqw | hzr1
          · exact hw (heqw ▸ getVert_mem_supp_of_bounds_dc (by omega : ix - 1 ≤ p.length))
          · rw [Walk.support_cons, List.mem_cons] at hzr1
            rcases hzr1 with heqix | hm3
            · have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) (by omega : ix ≤ p.length) heqix
              omega
            · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp _).mp hm3
              have := getVert_inj_of_isPath hp (by omega : ix - 1 ≤ p.length) ht3_hi ht3_eq.symm
              omega
    let r₅ : G.Walk (p.getVert (ix - 1)) (p.getVert p.length) := Walk.cons hbyp r₄
    have hr₅ : r₅.IsPath := Walk.IsPath.cons hr₄ him_nr4
    have hdisj15 : ∀ z ∈ p₁.support, z ∈ r₅.support → z = p.getVert (ix - 1) := by
      intro z hz1 hzr5
      obtain ⟨t₁, _, ht1_hi, ht1_eq⟩ := (hp₁_supp z).mp hz1
      rw [Walk.support_cons, List.mem_cons] at hzr5
      rcases hzr5 with heq | hzr4
      · exact heq
      · rw [hr₄_supp] at hzr4
        rcases hzr4 with hz2 | hzr3
        · obtain ⟨t₂, ht2_lo, ht2_hi, ht2_eq⟩ := (hp₂_supp z).mp hz2
          have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : t₂ ≤ p.length)
            (ht1_eq.trans ht2_eq.symm)
          omega
        · rw [Walk.support_cons, List.mem_cons] at hzr3
          rcases hzr3 with heq | hzr2
          · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : iy ≤ p.length)
              (ht1_eq.trans heq)
            omega
          · rw [Walk.support_cons, List.mem_cons] at hzr2
            rcases hzr2 with heqw | hzr1
            · exact absurd (heqw ▸ ht1_eq ▸ getVert_mem_supp_of_bounds_dc (by omega : t₁ ≤ p.length)) hw
            · rw [Walk.support_cons, List.mem_cons] at hzr1
              rcases hzr1 with heqix | hm3
              · have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) (by omega : ix ≤ p.length)
                  (ht1_eq.trans heqix)
                omega
              · obtain ⟨t₃, ht3_lo, ht3_hi, ht3_eq⟩ := (hp₃_supp z).mp hm3
                have := getVert_inj_of_isPath hp (by omega : t₁ ≤ p.length) ht3_hi
                  (ht1_eq.trans ht3_eq.symm)
                omega
    obtain ⟨hq, _⟩ := append_isPath_of_disjoint_dc hp₁ hr₅ hdisj15
    let q := p₁.append r₅
    have hq_len : q.length = L + 1 := by
      simp only [q, Walk.length_append, r₅, r₄, r₃, r₂, r₁, Walk.length_cons,
        hp₁_len, hp₂_len, hp₃_len, hlen]
      omega
    have hle := hmax (p.getVert 0) (p.getVert p.length) q hq
    omega

/-- **Universal Degree-2 Singleton-Path Obstructions**:
Along a longest path `p : G.Walk a b` missing only `w` with `N(w) = {x, y}` (`x = p.getVert ix`,
`y = p.getVert iy`, `ix < iy ≤ L`), `w`'s missed-path invariance forces full index separation,
cycle-cross exclusions, endpoint exclusions, insertion exclusions, and twin-bypass exclusions. -/
theorem deg_two_singleton_path_obstructions
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.Connected) {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w x y : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_all : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length = L → w ∉ q.support)
    (hnbr : G.neighborFinset w = {x, y})
    {ix iy : ℕ} (hix_lt : ix < iy) (hiy_le : iy ≤ L)
    (hix_eq : p.getVert ix = x) (hiy_eq : p.getVert iy = y) :
    (2 ≤ ix ∧ ix + 3 ≤ iy ∧ iy + 2 ≤ L) ∧
    (¬ G.Adj a b ∧ ∀ k < L, ¬ (G.Adj a (p.getVert (k + 1)) ∧ G.Adj b (p.getVert k))) ∧
    (¬ G.Adj a (p.getVert (ix + 1)) ∧ ¬ G.Adj a (p.getVert (iy + 1)) ∧
      ¬ G.Adj b (p.getVert (ix - 1)) ∧ ¬ G.Adj b (p.getVert (iy - 1))) ∧
    (¬ G.Adj (p.getVert (ix - 1)) (p.getVert (iy - 1)) ∧
      ¬ G.Adj (p.getVert (ix + 1)) (p.getVert (iy + 1))) ∧
    ((G.Adj (p.getVert (ix - 1)) (p.getVert (ix + 1)) →
        ¬ G.Adj x (p.getVert (iy - 1)) ∧ ¬ G.Adj x (p.getVert (iy + 1))) ∧
      (G.Adj (p.getVert (iy - 1)) (p.getVert (iy + 1)) →
        ¬ G.Adj y (p.getVert (ix - 1)) ∧ ¬ G.Adj y (p.getVert (ix + 1)))) := by
  have hwx_adj : G.Adj w (p.getVert ix) := by
    rw [hix_eq]; exact (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy_adj : G.Adj w (p.getVert iy) := by
    rw [hiy_eq]; exact (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hL1 : 1 ≤ L := by omega
  have hix0 : ix ≠ 0 := fun h0 => by
    subst h0; rw [Walk.getVert_zero] at hwx_adj
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hwx_adj
  have hix1 : ix ≠ 1 := fun h1 => by
    subst h1; exact not_adj_one_of_universal_missed hp hlen hw hw_all hL1 hwx_adj
  have hiyL : iy ≠ L := fun hL => by
    subst hL; rw [← hlen, Walk.getVert_length] at hwy_adj
    exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hwy_adj
  have hiyL1 : iy ≠ L - 1 := fun hL1_eq => by
    rw [hL1_eq] at hwy_adj
    exact not_adj_pred_length_of_universal_missed hp hlen hw hw_all hL1 hwy_adj
  have hiy1 : iy ≠ ix + 1 := fun heq => by
    rw [heq] at hwy_adj
    exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega : ix < p.length) hwx_adj hwy_adj
  have hiy2 : iy ≠ ix + 2 := fun heq => by
    have hle : ix + 2 ≤ L := by omega
    rw [heq] at hwy_adj
    exact not_adj_stride_two_of_universal_missed hp hlen hw hw_all hle hwx_adj hwy_adj
  have hidx : 2 ≤ ix ∧ ix + 3 ≤ iy ∧ iy + 2 ≤ L := by omega
  have hcc := longestPath_not_adj_endpoints_and_no_cycle_cross hG hmax hp hlen hw
  have ha1 : ¬ G.Adj a (p.getVert (ix + 1)) :=
    longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : ix < p.length) hwx_adj
  have ha2 : ¬ G.Adj a (p.getVert (iy + 1)) :=
    longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw (by omega : iy < p.length) hwy_adj
  have hb1 : ¬ G.Adj b (p.getVert (ix - 1)) :=
    longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by omega) (by omega) hwx_adj
  have hb2 : ¬ G.Adj b (p.getVert (iy - 1)) :=
    longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw (by omega) (by omega) hwy_adj
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hw_rev : w ∉ p.reverse.support := by simpa using hw
  let ix' := L - iy
  let iy' := L - ix
  have hix'_ge : 2 ≤ ix' := by omega
  have hix'_lt : ix' + 3 ≤ iy' := by omega
  have hiy'_le : iy' + 2 ≤ L := by omega
  have hget_ix' : p.reverse.getVert ix' = p.getVert iy := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget_iy' : p.reverse.getVert iy' = p.getVert ix := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget_ix'_sub1 : p.reverse.getVert (ix' - 1) = p.getVert (iy + 1) := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget_ix'_add1 : p.reverse.getVert (ix' + 1) = p.getVert (iy - 1) := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget_iy'_sub1 : p.reverse.getVert (iy' - 1) = p.getVert (ix + 1) := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hget_iy'_add1 : p.reverse.getVert (iy' + 1) = p.getVert (ix - 1) := by
    rw [Walk.getVert_reverse, hlen]; congr 1; omega
  have hss : ¬ G.Adj (p.getVert (ix + 1)) (p.getVert (iy + 1)) :=
    not_adj_succ_succ_of_universal_missed_dc hmax hp hlen hw hidx.2.1 hidx.2.2 hwx_adj hwy_adj
  have hpp : ¬ G.Adj (p.getVert (ix - 1)) (p.getVert (iy - 1)) := by
    have hrev := not_adj_succ_succ_of_universal_missed_dc hmax hp_rev hlen_rev hw_rev
      hix'_lt hiy'_le (hget_ix' ▸ hwy_adj) (hget_iy' ▸ hwx_adj)
    rw [hget_ix'_add1, hget_iy'_add1] at hrev
    exact fun hadj => hrev hadj.symm
  have hbyp_x : G.Adj (p.getVert (ix - 1)) (p.getVert (ix + 1)) →
      ¬ G.Adj x (p.getVert (iy - 1)) ∧ ¬ G.Adj x (p.getVert (iy + 1)) := fun hb => by
    simpa [hix_eq] using twin_bypass_not_adj_dc hmax hp hlen hw hidx.1 hidx.2.1 hidx.2.2
      hwx_adj hwy_adj hb
  have hbyp_y : G.Adj (p.getVert (iy - 1)) (p.getVert (iy + 1)) →
      ¬ G.Adj y (p.getVert (ix - 1)) ∧ ¬ G.Adj y (p.getVert (ix + 1)) := fun hb => by
    have hb' : G.Adj (p.reverse.getVert (ix' - 1)) (p.reverse.getVert (ix' + 1)) := by
      rw [hget_ix'_sub1, hget_ix'_add1]; exact hb.symm
    have hres := twin_bypass_not_adj_dc hmax hp_rev hlen_rev hw_rev hix'_ge hix'_lt hiy'_le
      (hget_ix' ▸ hwy_adj) (hget_iy' ▸ hwx_adj) hb'
    rw [hget_ix', hiy_eq, hget_iy'_sub1, hget_iy'_add1] at hres
    exact ⟨hres.2, hres.1⟩
  exact ⟨hidx, hcc, ⟨ha1, ha2, hb1, hb2⟩, ⟨hpp, hss⟩, hbyp_x, hbyp_y⟩

private lemma deg_two_nonadj_side_props_dc [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {w x y zx : α} (hnbr : G.neighborFinset w = {x, y})
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    (hBx_eq : G.neighborFinset x \ {w, y} = (G.neighborFinset x).erase w)
    (hBy_eq : G.neighborFinset y \ {w, x} = (G.neighborFinset y).erase w)
    (hN2w_eq : (G.neighborFinset x \ {w, y}) ∪ (G.neighborFinset y \ {w, x}) = secondNeighbors G w)
    (hecc : ∀ v : α, G.dist w v ≤ 3)
    (hdeg_ge_σ : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v)
    (hBx_sdiff : (G.neighborFinset x \ {w, y}) \ (G.neighborFinset y \ {w, x}) = {zx})
    (hU_sub : ∀ u ∈ Finset.univ.filter (fun v => G.dist w v = 3),
      u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y)
    (hUx_add : ((Finset.univ.filter (fun v => G.dist w v = 3)).filter
      fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y).card +
      ((Finset.univ.filter (fun v => G.dist w v = 3)).filter
      fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y).card + 1 ≤
      secondSmallestDegree G) :
    let By := G.neighborFinset y \ {w, x}
    let U := Finset.univ.filter fun v => G.dist w v = 3
    let Ux := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
    let Uy := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
    ∀ u ∈ Ux, G.Adj zx u ∧ (∀ b ∈ By, ¬ G.Adj b u) ∧ ∃ v ∈ Uy, G.Adj u v := by
  intro By U Ux Uy u hu
  let Bx := G.neighborFinset x \ {w, y}
  let Uxy := U.filter fun z => z ∈ secondNeighbors G x ∧ z ∈ secondNeighbors G y
  obtain ⟨huU, huN2x, hu_nN2y⟩ := Finset.mem_filter.mp hu
  have hd3 := (Finset.mem_filter.mp huU).2
  have hu_nBy : ∀ b ∈ By, ¬ G.Adj b u := fun b hb hadj => by
    have hb' : b ∈ G.neighborFinset y \ {w, x} := hb
    rw [hBy_eq] at hb'
    have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hb').2
    have huy : u ≠ y := fun heq => by
      rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hd3; omega
    have hnady : ¬ G.Adj y u := fun he => by
      have hle : G.dist w u ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he .nil))
      omega
    exact hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnady, b, hyb, hadj⟩)
  obtain ⟨_, _, c, hxc, hcu⟩ := mem_secondNeighbors.mp huN2x
  have hcw : c ≠ w := fun heq => by
    rw [heq] at hcu
    have hle : G.dist w u ≤ 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcu |>.le
    omega
  have hc_Bx : c ∈ Bx := by
    change c ∈ G.neighborFinset x \ {w, y}
    rw [hBx_eq]; exact Finset.mem_erase.mpr ⟨hcw, (G.mem_neighborFinset x c).mpr hxc⟩
  have hc_sdiff : c ∈ Bx \ By := Finset.mem_sdiff.mpr ⟨hc_Bx, fun hcBy => hu_nBy c hcBy hcu⟩
  rw [hBx_sdiff, Finset.mem_singleton] at hc_sdiff
  have hzx_u : G.Adj zx u := hc_sdiff ▸ hcu
  have hex_Uy : ∃ v ∈ Uy, G.Adj u v := by
    by_contra hno; push Not at hno
    have hsub_u : G.neighborFinset u ⊆ insert zx ((Ux.erase u) ∪ Uxy) := by
      intro z hz
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      have hzw : z ≠ w := fun heq => by
        rw [heq] at huz; have := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm; omega
      have hzx_w : z ≠ x := fun heq => by
        rw [heq] at huz
        have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons huz.symm .nil))
        omega
      have hzy_w : z ≠ y := fun heq => by
        rw [heq] at huz
        have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons huz.symm .nil))
        omega
      have hdz_le3 := hecc z
      have hdz_ge2 : 2 ≤ G.dist w z := by
        by_contra hlt2
        have hdz1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
        have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp hdz1
        have hz_mem : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
        rcases Finset.mem_insert.mp hz_mem with rfl | hz_y
        · exact hzx_w rfl
        · exact hzy_w (Finset.mem_singleton.mp hz_y)
      rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz_gt2
      · have hz_N2 : z ∈ Bx ∪ By := by
          have := mem_secondNeighbors_of_dist_eq_two h hdz2.symm
          rwa [← hN2w_eq] at this
        have hz_nBy : z ∉ By := fun hzBy => hu_nBy z hzBy huz.symm
        have hz_sdiff : z ∈ Bx \ By := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp hz_N2).resolve_right hz_nBy, hz_nBy⟩
        rw [hBx_sdiff, Finset.mem_singleton] at hz_sdiff
        rw [hz_sdiff]; exact Finset.mem_insert_self _ _
      · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rcases hU_sub z hzU with hzN2x | hzN2y
        · by_cases hzN2y' : z ∈ secondNeighbors G y
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩⟩))
        · by_cases hzN2x' : z ∈ secondNeighbors G x
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
          · exact absurd huz (hno z (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
    have hdisj : Disjoint (Ux.erase u) Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.2 (Finset.mem_filter.mp h2).2.2
    have hcard_u : G.degree u ≤ 1 + (Ux.card - 1) + Uxy.card := by
      rw [← G.card_neighborFinset_eq_degree]
      calc (G.neighborFinset u).card ≤ (insert zx ((Ux.erase u) ∪ Uxy)).card := Finset.card_le_card hsub_u
        _ ≤ 1 + ((Ux.erase u) ∪ Uxy).card := by have := Finset.card_insert_le zx ((Ux.erase u) ∪ Uxy); omega
        _ = 1 + ((Ux.erase u).card + Uxy.card) := by rw [Finset.card_union_of_disjoint hdisj]
        _ = 1 + (Ux.card - 1) + Uxy.card := by rw [Finset.card_erase_of_mem hu]; omega
    have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd3; omega
    have hdeg_u := hdeg_ge_σ u huw
    have hUx_pos : 1 ≤ Ux.card := Finset.card_pos.mpr ⟨u, hu⟩
    change Ux.card + Uxy.card + 1 ≤ secondSmallestDegree G at hUx_add
    omega
  exact ⟨hzx_u, hu_nBy, hex_Uy⟩

private lemma deg_two_nonadj_cx_side_dc [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {w x y zx : α} (hnadj : ¬ G.Adj x y)
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    (hBx_eq : G.neighborFinset x \ {w, y} = (G.neighborFinset x).erase w)
    (hBy_eq : G.neighborFinset y \ {w, x} = (G.neighborFinset y).erase w)
    (hN2w_eq : (G.neighborFinset x \ {w, y}) ∪ (G.neighborFinset y \ {w, x}) = secondNeighbors G w)
    (hBx_sdiff : (G.neighborFinset x \ {w, y}) \ (G.neighborFinset y \ {w, x}) = {zx})
    (hM_eq : ((G.neighborFinset x \ {w, y}) ∩ (G.neighborFinset y \ {w, x})).card =
      secondSmallestDegree G - 2)
    (hUy_ge2 : 2 ≤ ((Finset.univ.filter (fun v => G.dist w v = 3)).filter
      fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y).card)
    (hUy_N2zx : ((Finset.univ.filter (fun v => G.dist w v = 3)).filter
      fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y) ⊆ secondNeighbors G zx) :
    let Bx := G.neighborFinset x \ {w, y}
    let By := G.neighborFinset y \ {w, x}
    let U := Finset.univ.filter fun v => G.dist w v = 3
    let Uy := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
    let Cx := (Bx ∩ By).filter fun b => G.Adj zx b
    y ∈ secondNeighbors G zx ∧ zx ∈ secondNeighbors G y ∧ Uy.card ≤ Cx.card := by
  intro Bx By U Uy Cx
  have hzx_sdiff := hBx_sdiff ▸ Finset.mem_singleton_self zx
  have hzx_Bx : zx ∈ Bx := (Finset.mem_sdiff.mp hzx_sdiff).1
  have hzx_nBy : zx ∉ By := (Finset.mem_sdiff.mp hzx_sdiff).2
  have hzx_nbr_x : G.Adj x zx := by
    have hz : zx ∈ G.neighborFinset x \ {w, y} := hzx_Bx
    rw [hBx_eq] at hz
    exact (G.mem_neighborFinset x zx).mp (Finset.mem_erase.mp hz).2
  have hzx_w_ne : zx ≠ w := by
    have hz : zx ∈ G.neighborFinset x \ {w, y} := hzx_Bx
    rw [hBx_eq] at hz; exact (Finset.mem_erase.mp hz).1
  have hzx_w_nadj : ¬ G.Adj w zx := by
    have hm : zx ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
    exact (mem_secondNeighbors.mp hm).2.1
  have hzx_y_nadj : ¬ G.Adj y zx := fun hadj => by
    have h1 : zx ∉ G.neighborFinset y \ {w, x} := hzx_nBy
    rw [hBy_eq] at h1
    exact h1 (Finset.mem_erase.mpr ⟨hzx_w_ne, (G.mem_neighborFinset y zx).mpr hadj⟩)
  have hw_N2zx : w ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨hzx_w_ne.symm, fun he => hzx_w_nadj he.symm, x, hzx_nbr_x.symm, hwx.symm⟩
  have hM_sub_zx : ((Bx ∩ By) \ Cx) ⊆ secondNeighbors G zx := fun b hb => by
    obtain ⟨hbM, hbnCx⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbBx, hbBy⟩ := Finset.mem_inter.mp hbM
    have hne : b ≠ zx := fun heq => hzx_nBy (heq ▸ hbBy)
    have hnadj_b : ¬ G.Adj zx b := fun hadj => hbnCx (Finset.mem_filter.mpr ⟨hbM, hadj⟩)
    have hbBx' : b ∈ G.neighborFinset x \ {w, y} := hbBx
    rw [hBx_eq] at hbBx'
    have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_erase.mp hbBx').2
    exact mem_secondNeighbors.mpr ⟨hne, hnadj_b, x, hzx_nbr_x.symm, hxb⟩
  have hw_nUy : w ∉ Uy := fun hw => by
    have hd3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    rw [SimpleGraph.dist_self] at hd3; omega
  have hw_nM : ∀ S : Finset α, S ⊆ Bx ∩ By → w ∉ S := fun S hS hwS => by
    have hwBx : w ∈ G.neighborFinset x \ {w, y} := (Finset.mem_inter.mp (hS hwS)).1
    rw [hBx_eq] at hwBx; exact (Finset.mem_erase.mp hwBx).1 rfl
  have hU_disj_M : ∀ S : Finset α, S ⊆ Bx ∩ By → Disjoint Uy S := fun S hS =>
    Finset.disjoint_left.mpr fun z hzU hzS => by
      have h1 : G.dist w z = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hzU).1).2
      have hzN2 : z ∈ secondNeighbors G w := by
        rw [← hN2w_eq]; exact Finset.mem_union_left _ (Finset.mem_inter.mp (hS hzS)).1
      have h2 := dist_eq_two_of_mem_secondNeighbors h hzN2
      omega
  have hCx_ne : Cx.Nonempty := by
    by_contra hce
    rw [Finset.not_nonempty_iff_eq_empty] at hce
    have hdisj_w : Disjoint ({w} : Finset α) (Uy ∪ (Bx ∩ By)) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        rw [Finset.mem_singleton.mp hz1] at hz2
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hw_nUy h1
        · exact hw_nM (Bx ∩ By) Finset.Subset.rfl h1
    have hdisj_UM := hU_disj_M (Bx ∩ By) Finset.Subset.rfl
    have hsub : {w} ∪ (Uy ∪ (Bx ∩ By)) ⊆ secondNeighbors G zx := fun z hz => by
      rcases Finset.mem_union.mp hz with hzw | hz2
      · rw [Finset.mem_singleton.mp hzw]; exact hw_N2zx
      · rcases Finset.mem_union.mp hz2 with hzUy | hzM
        · exact hUy_N2zx hzUy
        · exact hM_sub_zx (Finset.mem_sdiff.mpr ⟨hzM, by rw [hce]; simp⟩)
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ zx)
    rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_UM,
      Finset.card_singleton] at hc
    dsimp only [Bx, By, Uy, U] at hc hUy_ge2 hM_eq
    omega
  obtain ⟨bx, hbx⟩ := hCx_ne
  obtain ⟨hbxM, hzx_bx⟩ := Finset.mem_filter.mp hbx
  have hbxBy : bx ∈ G.neighborFinset y \ {w, x} := (Finset.mem_inter.mp hbxM).2
  have hbx_y : G.Adj y bx := by
    rw [hBy_eq] at hbxBy; exact (G.mem_neighborFinset y bx).mp (Finset.mem_erase.mp hbxBy).2
  have hy_ne_zx : y ≠ zx := fun heq => by rw [← heq] at hzx_w_nadj; exact hzx_w_nadj hwy
  have hy_N2zx : y ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨hy_ne_zx, fun he => hzx_y_nadj he.symm, bx, hzx_bx, hbx_y.symm⟩
  have hzx_N2y : zx ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨hy_ne_zx.symm, hzx_y_nadj, bx, hbx_y, hzx_bx.symm⟩
  have hy_nU : y ∉ U := fun hyU => by
    have hd3 := (Finset.mem_filter.mp hyU).2
    have hd1 : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
    omega
  have hUy_le_Cx : Uy.card ≤ Cx.card := by
    have hdisj1 : Disjoint ({w, y} : Finset α) (Uy ∪ ((Bx ∩ By) \ Cx)) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · rcases Finset.mem_union.mp hz2 with h1 | h1
          · exact hw_nUy h1
          · exact hw_nM _ Finset.sdiff_subset h1
        · rw [Finset.mem_singleton.mp hz1'] at hz2
          rcases Finset.mem_union.mp hz2 with h1 | h1
          · exact hy_nU (Finset.mem_filter.mp h1).1
          · have hyBx : y ∈ G.neighborFinset x \ {w, y} := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
            rw [hBx_eq] at hyBx
            exact hnadj ((G.mem_neighborFinset x y).mp (Finset.mem_erase.mp hyBx).2)
    have hdisj2 := hU_disj_M ((Bx ∩ By) \ Cx) Finset.sdiff_subset
    have hsub : {w, y} ∪ (Uy ∪ ((Bx ∩ By) \ Cx)) ⊆ secondNeighbors G zx := fun z hz => by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hw_N2zx
        · rw [Finset.mem_singleton.mp hz1']; exact hy_N2zx
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hUy_N2zx h1
        · exact hM_sub_zx h1
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ zx)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hwy.ne] at hc
    have hc_sdiff : ((Bx ∩ By) \ Cx).card + Cx.card = (Bx ∩ By).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    dsimp only [Bx, By, Uy, U, Cx] at hc hc_sdiff hM_eq ⊢
    omega
  exact ⟨hy_N2zx, hzx_N2y, hUy_le_Cx⟩

/-- **All-`σ ≥ 5` Order Bound for Degree-2 Non-Adjacent Neighbors**:
If `σ(G) ≥ 5` and a degree-2 vertex `w` has `N(w) = {x, y}` with `¬ G.Adj x y`, then
`2 * |V(G)| ≤ 5 * σ(G) + 1`. -/
theorem two_mul_card_le_five_sigma_add_one_of_deg_two_nonadj [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hnadj : ¬ G.Adj x y) :
    2 * Fintype.card α ≤ 5 * secondSmallestDegree G + 1 := by
  classical
  by_cases hsmall : Fintype.card α ≤ 2 * secondSmallestDegree G + 3
  · omega
  have hcard_ge : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α := by omega
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hdeg_ge_σ : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v := fun v hv => by
    by_contra hlt
    have hsub : ({w, v} : Finset α) ⊆
        Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hv.symm] at hc
    omega
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  let Bx : Finset α := G.neighborFinset x \ {w, y}
  let By : Finset α := G.neighborFinset y \ {w, x}
  have hBx_eq : Bx = (G.neighborFinset x).erase w := by
    ext z; simp only [Bx, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
    refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
    rw [heq] at hz; exact hnadj ((G.mem_neighborFinset x y).mp hz)
  have hBy_eq : By = (G.neighborFinset y).erase w := by
    ext z; simp only [By, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
    refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
    rw [heq] at hz; exact hnadj ((G.mem_neighborFinset y x).mp hz).symm
  have hBx_card : secondSmallestDegree G - 1 ≤ Bx.card := by
    rw [hBx_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset x w).mpr hwx.symm),
      G.card_neighborFinset_eq_degree]
    have := hdeg_ge_σ x hwx.ne.symm; omega
  have hBy_card : secondSmallestDegree G - 1 ≤ By.card := by
    rw [hBy_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset y w).mpr hwy.symm),
      G.card_neighborFinset_eq_degree]
    have := hdeg_ge_σ y hwy.ne.symm; omega
  have hN2w_eq : Bx ∪ By = secondNeighbors G w := by
    ext z; constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hzx | hzy
      · rw [hBx_eq] at hzx; obtain ⟨hzw, hzx_n⟩ := Finset.mem_erase.mp hzx
        have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzx_n
        have hnwz : ¬ G.Adj w z := fun hadj => by
          have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj
          rcases Finset.mem_insert.mp hm with rfl | hz_y
          · exact G.loopless.irrefl _ hxz
          · rw [Finset.mem_singleton.mp hz_y] at hxz; exact hnadj hxz
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, x, hwx, hxz⟩
      · rw [hBy_eq] at hzy; obtain ⟨hzw, hzy_n⟩ := Finset.mem_erase.mp hzy
        have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy_n
        have hnwz : ¬ G.Adj w z := fun hadj => by
          have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj
          rcases Finset.mem_insert.mp hm with rfl | hz_y
          · exact hnadj hyz.symm
          · rw [Finset.mem_singleton.mp hz_y] at hyz; exact G.loopless.irrefl _ hyz
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, y, hwy, hyz⟩
    · intro hz
      obtain ⟨hzw, _, u, hwu, huz⟩ := mem_secondNeighbors.mp hz
      have hu_mem : u ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr hwu
      rcases Finset.mem_insert.mp hu_mem with hu_x | hu_y
      · rw [hu_x] at huz; rw [Finset.mem_union, hBx_eq]
        exact Or.inl (Finset.mem_erase.mpr ⟨hzw, (G.mem_neighborFinset x z).mpr huz⟩)
      · rw [Finset.mem_singleton.mp hu_y] at huz; rw [Finset.mem_union, hBy_eq]
        exact Or.inr (Finset.mem_erase.mpr ⟨hzw, (G.mem_neighborFinset y z).mpr huz⟩)
  have hN2w_le : (Bx ∪ By).card ≤ secondSmallestDegree G := by
    rw [hN2w_eq]; exact card_secondNeighbors_le_sigma G h hσ w
  have hnot_sub_xy : ¬ (Bx ⊆ By) := fun hsub =>
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy hnbr hsub
    by omega
  have hnot_sub_yx : ¬ (By ⊆ Bx) := fun hsub =>
    have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm hnbr' hsub
    by omega
  obtain ⟨zx, hzx_sdiff⟩ := Finset.not_subset.mp hnot_sub_xy
  obtain ⟨zy, hzy_sdiff⟩ := Finset.not_subset.mp hnot_sub_yx
  have hBxBy_s := Finset.card_sdiff_add_card_inter Bx By
  have hByBx_s := Finset.card_sdiff_add_card_inter By Bx
  rw [Finset.inter_comm] at hByBx_s
  have hunion_add := Finset.card_union_add_card_inter Bx By
  have hzx_ge1 : 1 ≤ (Bx \ By).card := Finset.card_pos.mpr ⟨zx, Finset.mem_sdiff.mpr hzx_sdiff⟩
  have hzy_ge1 : 1 ≤ (By \ Bx).card := Finset.card_pos.mpr ⟨zy, Finset.mem_sdiff.mpr hzy_sdiff⟩
  have hsdiff_x_eq1 : (Bx \ By).card = 1 := by omega
  have hsdiff_y_eq1 : (By \ Bx).card = 1 := by omega
  have hinter_eq : (Bx ∩ By).card = secondSmallestDegree G - 2 := by omega
  have hN2w_card_eq : (secondNeighbors G w).card = secondSmallestDegree G := by
    rw [← hN2w_eq]; omega
  have hBx_sdiff_eq : Bx \ By = {zx} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr hzx_sdiff, fun z hz => by
      by_contra hne
      have hc := Finset.card_le_card (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr hzx_sdiff)))
      rw [Finset.card_pair hne] at hc; omega⟩
  have hBy_sdiff_eq : By \ Bx = {zy} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr hzy_sdiff, fun z hz => by
      by_contra hne
      have hc := Finset.card_le_card (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr hzy_sdiff)))
      rw [Finset.card_pair hne] at hc; omega⟩
  have hecc : ∀ v : α, G.dist w v ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ hN2w_card_eq
  let U : Finset α := Finset.univ.filter fun v => G.dist w v = 3
  have hcover_U : (Finset.univ : Finset α) ⊆
      ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ U) := fun v _ => by
    have hv3 := hecc v
    have hc4 : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
    rcases hc4 with h0 | h1 | h2 | h3
    · rw [((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm]; simp
    · have hwv : G.Adj w v := SimpleGraph.dist_eq_one_iff_adj.mp h1
      have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hm with rfl | hv_y
      · simp
      · rw [Finset.mem_singleton.mp hv_y]; simp
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_secondNeighbors_of_dist_eq_two h h2))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hc_3 : ({w, x, y} : Finset α).card ≤ 3 := by
    have := Finset.card_insert_le w ({x, y} : Finset α); rw [Finset.card_pair hxy] at this; exact this
  have hV_le_U : Fintype.card α ≤ 3 + secondSmallestDegree G + U.card := by
    have hc := Finset.card_le_card hcover_U
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ U)
    have hu2 := Finset.card_union_le (secondNeighbors G w) U
    rw [Finset.card_univ] at hc; omega
  have hU_ge : secondSmallestDegree G + 1 ≤ U.card := by omega
  have hU_sub : ∀ u ∈ U, u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y := fun u hu => by
    have hd3 := (Finset.mem_filter.mp hu).2
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
    rw [hd3] at hq
    have hq_adj : G.Adj w (q.getVert 1) := by simpa using q.adj_getVert_succ (i := 0) (by omega)
    have hv1_mem : q.getVert 1 ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
    have hmem_N2 : ∀ {u₀ v₀ : α}, G.neighborFinset w = {u₀, v₀} → q.getVert 1 = u₀ →
        u ∈ secondNeighbors G u₀ := fun {u₀ v₀} hnb hq1 => by
      have hwu₀ : G.Adj w u₀ := (G.mem_neighborFinset w u₀).mp (by rw [hnb]; simp)
      have hne : u ≠ u₀ := fun heq => by
        have := SimpleGraph.dist_eq_one_iff_adj.mpr hwu₀; rw [heq] at hd3; omega
      have hnadj : ¬ G.Adj u₀ u := fun hadj => by
        have hle : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwu₀ (Walk.cons hadj .nil))
        omega
      have ha12 : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (i := 1) (by omega)
      have ha23 : G.Adj (q.getVert 2) (q.getVert 3) := q.adj_getVert_succ (i := 2) (by omega)
      have h3u : q.getVert 3 = u := by rw [← hq, Walk.getVert_length]
      rw [hq1] at ha12
      rw [h3u] at ha23
      exact mem_secondNeighbors.mpr ⟨hne, hnadj, q.getVert 2, ha12, ha23⟩
    rcases Finset.mem_insert.mp hv1_mem with h1 | h1
    · exact Or.inl (hmem_N2 hnbr h1)
    · exact Or.inr (hmem_N2 (by rw [hnbr, Finset.pair_comm]) (Finset.mem_singleton.mp h1))
  let Ux : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
  let Uy : Finset α := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  let Uxy : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  have hU_sum : Ux.card + Uy.card + Uxy.card = U.card := by
    have hdisj1 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdisj2 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun u h1 h2 => by
      have hm2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hu | hu
      · exact (Finset.mem_filter.mp hu).2.2 hm2.2
      · exact (Finset.mem_filter.mp hu).2.1 hm2.1
    have hunion : (Ux ∪ Uy) ∪ Uxy = U := by
      ext u; constructor
      · intro hu
        rcases Finset.mem_union.mp hu with h1 | h1
        · rcases Finset.mem_union.mp h1 with h2 | h2
          · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h1).1
      · intro hu
        rcases hU_sub u hu with hx_m | hy_m
        · by_cases hy_b : u ∈ secondNeighbors G y
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩))
        · by_cases hx_b : u ∈ secondNeighbors G x
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩))
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hy_N2x : y ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨hxy.symm, hnadj, w, hwx.symm, hwy⟩
  have hx_N2y : x ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨hxy, fun hadj => hnadj hadj.symm, w, hwy.symm, hwx⟩
  have hy_nU : y ∉ U := fun hyU => by
    have hd3 := (Finset.mem_filter.mp hyU).2; have := SimpleGraph.dist_eq_one_iff_adj.mpr hwy; omega
  have hx_nU : x ∉ U := fun hxU => by
    have hd3 := (Finset.mem_filter.mp hxU).2; have := SimpleGraph.dist_eq_one_iff_adj.mpr hwx; omega
  have hUxUxy_pre : Ux.card + Uxy.card + 1 ≤ secondSmallestDegree G := by
    have hdisj : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : insert y (Ux ∪ Uxy) ⊆ secondNeighbors G x := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hy_N2x
      · rcases Finset.mem_union.mp hz' with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h1).2.1
    have hyn : y ∉ Ux ∪ Uxy := fun hy => hy_nU (by
      rcases Finset.mem_union.mp hy with h1 | h1
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h1).1)
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x)
    rw [Finset.card_insert_of_notMem hyn, Finset.card_union_of_disjoint hdisj] at hc; omega
  have hUyUxy_pre : Uy.card + Uxy.card + 1 ≤ secondSmallestDegree G := by
    have hdisj : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : insert x (Uy ∪ Uxy) ⊆ secondNeighbors G y := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_N2y
      · rcases Finset.mem_union.mp hz' with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.2
        · exact (Finset.mem_filter.mp h1).2.2
    have hxn : x ∉ Uy ∪ Uxy := fun hx => hx_nU (by
      rcases Finset.mem_union.mp hx with h1 | h1
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h1).1)
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ y)
    rw [Finset.card_insert_of_notMem hxn, Finset.card_union_of_disjoint hdisj] at hc; omega
  have hUx_ge2 : 2 ≤ Ux.card := by omega
  have hUy_ge2 : 2 ≤ Uy.card := by omega
  have hUx_props := deg_two_nonadj_side_props_dc G h hnbr hwx hwy hBx_eq hBy_eq hN2w_eq
    hecc hdeg_ge_σ hBx_sdiff_eq hU_sub hUxUxy_pre
  have hUy_props := deg_two_nonadj_side_props_dc G h (by rw [hnbr, Finset.pair_comm]) hwy hwx
    hBy_eq hBx_eq (by rw [Finset.union_comm]; exact hN2w_eq) hecc hdeg_ge_σ hBy_sdiff_eq
    (fun u hu => (hU_sub u hu).symm) (by
      have heq1 : (U.filter fun u => u ∈ secondNeighbors G y ∧ u ∉ secondNeighbors G x) = Uy := by
        ext u; simp only [Uy, Finset.mem_filter]; tauto
      have heq2 : (U.filter fun u => u ∈ secondNeighbors G y ∧ u ∈ secondNeighbors G x) = Uxy := by
        ext u; simp only [Uxy, Finset.mem_filter]; tauto
      rw [heq1, heq2]; exact hUyUxy_pre)
  have hzx_Bx : zx ∈ Bx := (Finset.mem_sdiff.mp (hBx_sdiff_eq ▸ Finset.mem_singleton_self zx)).1
  have hzy_By : zy ∈ By := (Finset.mem_sdiff.mp (hBy_sdiff_eq ▸ Finset.mem_singleton_self zy)).1
  have hUy_N2zx : Uy ⊆ secondNeighbors G zx := fun v hv => by
    have hv' : v ∈ U.filter fun u => u ∈ secondNeighbors G y ∧ u ∉ secondNeighbors G x := by
      have hm := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2, hm.2.1⟩
    obtain ⟨_, hv_nBx, u, hu_m, hvu⟩ := hUy_props v hv'
    have hu : u ∈ Ux := by
      have hm := Finset.mem_filter.mp hu_m
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2, hm.2.1⟩
    have hv_ne : v ≠ zx := fun heq => by
      have h1 : G.dist w v = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hvN2 : zx ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
      have h2 := dist_eq_two_of_mem_secondNeighbors h hvN2
      rw [heq] at h1; omega
    exact mem_secondNeighbors.mpr ⟨hv_ne, hv_nBx zx hzx_Bx, u, (hUx_props u hu).1, hvu.symm⟩
  have hUx_N2zy : Ux ⊆ secondNeighbors G zy := fun u hu => by
    obtain ⟨_, hu_nBy, v, hv, huv⟩ := hUx_props u hu
    have hu_ne : u ≠ zy := fun heq => by
      have h1 : G.dist w u = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have huN2 : zy ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_right _ hzy_By
      have h2 := dist_eq_two_of_mem_secondNeighbors h huN2
      rw [heq] at h1; omega
    exact mem_secondNeighbors.mpr ⟨hu_ne, hu_nBy zy hzy_By, v, (hUy_props v (by
      have hm := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2, hm.2.1⟩)).1, huv.symm⟩
  let Cx : Finset α := (Bx ∩ By).filter fun b => G.Adj zx b
  let Cy : Finset α := (Bx ∩ By).filter fun b => G.Adj zy b
  obtain ⟨hy_N2zx, hzx_N2y, hUy_le_Cx⟩ := deg_two_nonadj_cx_side_dc G h hσ hnadj hwx hwy
    hBx_eq hBy_eq hN2w_eq hBx_sdiff_eq hinter_eq hUy_ge2 hUy_N2zx
  obtain ⟨hx_N2zy, hzy_N2x, hUx_le_Cy⟩ := deg_two_nonadj_cx_side_dc G h hσ (fun he => hnadj he.symm)
    hwy hwx hBy_eq hBx_eq (by rw [Finset.union_comm]; exact hN2w_eq) hBy_sdiff_eq
    (by rw [Finset.inter_comm]; exact hinter_eq) (by
      have heq : (U.filter fun u => u ∉ secondNeighbors G y ∧ u ∈ secondNeighbors G x) = Ux := by
        ext u; simp only [Ux, Finset.mem_filter]; tauto
      rw [heq]; exact hUx_ge2)
    (fun u hu => hUx_N2zy (by
      have hm := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2, hm.2.1⟩))
  have hzx_nbr_x : G.Adj x zx := by
    have hz := hzx_Bx; rw [hBx_eq] at hz; exact (G.mem_neighborFinset x zx).mp (Finset.mem_erase.mp hz).2
  have hzy_nbr_y : G.Adj y zy := by
    have hz := hzy_By; rw [hBy_eq] at hz; exact (G.mem_neighborFinset y zy).mp (Finset.mem_erase.mp hz).2
  have hUxUxy_le : Ux.card + Uxy.card ≤ secondSmallestDegree G - 2 := by
    have hdisj1 : Disjoint ({y, zy} : Finset α) (Ux ∪ Uxy) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        have hzU : z ∈ U := by
          rcases Finset.mem_union.mp hz2 with h1 | h1 <;> exact (Finset.mem_filter.mp h1).1
        have hd3 := (Finset.mem_filter.mp hzU).2
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hy_nU hzU
        · rw [Finset.mem_singleton.mp hz1'] at hd3
          have hzyN2 : zy ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_right _ hzy_By
          have hd2 := dist_eq_two_of_mem_secondNeighbors h hzyN2
          omega
    have hdisj2 : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : {y, zy} ∪ (Ux ∪ Uxy) ⊆ secondNeighbors G x := fun z hz => by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hy_N2x
        · rw [Finset.mem_singleton.mp hz1']; exact hzy_N2x
      · rcases Finset.mem_union.mp hz2 with h1 | h1 <;> exact (Finset.mem_filter.mp h1).2.1
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hzy_nbr_y.ne] at hc
    omega
  have hUyUxy_le : Uy.card + Uxy.card ≤ secondSmallestDegree G - 2 := by
    have hdisj1 : Disjoint ({x, zx} : Finset α) (Uy ∪ Uxy) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        have hzU : z ∈ U := by
          rcases Finset.mem_union.mp hz2 with h1 | h1 <;> exact (Finset.mem_filter.mp h1).1
        have hd3 := (Finset.mem_filter.mp hzU).2
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hx_nU hzU
        · rw [Finset.mem_singleton.mp hz1'] at hd3
          have hzxN2 : zx ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
          have hd2 := dist_eq_two_of_mem_secondNeighbors h hzxN2
          omega
    have hdisj2 : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : {x, zx} ∪ (Uy ∪ Uxy) ⊆ secondNeighbors G y := fun z hz => by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hx_N2y
        · rw [Finset.mem_singleton.mp hz1']; exact hzx_N2y
      · rcases Finset.mem_union.mp hz2 with h1 | h1 <;> exact (Finset.mem_filter.mp h1).2.2
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ y)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hzx_nbr_x.ne] at hc
    omega
  have hUxUy_le : Ux.card + Uy.card ≤ secondSmallestDegree G - 1 := by
    have hCy_eq : ((By ∩ Bx).filter fun b => G.Adj zy b) = Cy := by
      ext b; simp [Cy, Finset.inter_comm]
    rw [hCy_eq] at hUx_le_Cy
    by_cases hinter_ne : (Cx ∩ Cy).Nonempty
    · obtain ⟨b, hb⟩ := hinter_ne
      obtain ⟨hbCx, hbCy⟩ := Finset.mem_inter.mp hb
      obtain ⟨hbM, hzx_b⟩ := Finset.mem_filter.mp hbCx
      have hzy_b := (Finset.mem_filter.mp hbCy).2
      have hbBx := (Finset.mem_inter.mp hbM).1
      have hxb : G.Adj x b := by
        rw [hBx_eq] at hbBx; exact (G.mem_neighborFinset x b).mp (Finset.mem_erase.mp hbBx).2
      have hbw_nadj : ¬ G.Adj w b := by
        have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
        exact (mem_secondNeighbors.mp hbN2).2.1
      have hbw_ne : w ≠ b := by
        have hz := hbBx; rw [hBx_eq] at hz; exact (Finset.mem_erase.mp hz).1.symm
      have hw_N2b : w ∈ secondNeighbors G b :=
        mem_secondNeighbors.mpr ⟨hbw_ne, fun he => hbw_nadj he.symm, x, hxb.symm, hwx.symm⟩
      have hUx_N2b : Ux ⊆ secondNeighbors G b := fun u hu => by
        obtain ⟨hzx_u, hu_nBy, _⟩ := hUx_props u hu
        have hub : u ≠ b := fun heq => by
          have h1 : G.dist w u = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
          have h2 := dist_eq_two_of_mem_secondNeighbors h hbN2
          rw [heq] at h1; omega
        exact mem_secondNeighbors.mpr ⟨hub, hu_nBy b (Finset.mem_inter.mp hbM).2, zx, hzx_b.symm, hzx_u⟩
      have hUy_N2b : Uy ⊆ secondNeighbors G b := fun v hv => by
        have hv' : v ∈ U.filter fun u => u ∈ secondNeighbors G y ∧ u ∉ secondNeighbors G x := by
          have hm := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2, hm.2.1⟩
        obtain ⟨hzy_v, hv_nBx, _⟩ := hUy_props v hv'
        have hvb : v ≠ b := fun heq => by
          have h1 : G.dist w v = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
          have h2 := dist_eq_two_of_mem_secondNeighbors h hbN2
          rw [heq] at h1; omega
        exact mem_secondNeighbors.mpr ⟨hvb, hv_nBx b hbBx, zy, hzy_b.symm, hzy_v⟩
      have hw_nUx : w ∉ Ux := fun hw => by
        have hd3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        rw [SimpleGraph.dist_self] at hd3; omega
      have hw_nUy : w ∉ Uy := fun hw => by
        have hd3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        rw [SimpleGraph.dist_self] at hd3; omega
      have hdisj_w : Disjoint ({w} : Finset α) (Ux ∪ Uy) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rw [Finset.mem_singleton.mp hz1] at hz2
          rcases Finset.mem_union.mp hz2 with h1 | h1
          · exact hw_nUx h1
          · exact hw_nUy h1
      have hdisj_xy : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      have hsub : {w} ∪ (Ux ∪ Uy) ⊆ secondNeighbors G b := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · rw [Finset.mem_singleton.mp h1]; exact hw_N2b
        · rcases Finset.mem_union.mp h2 with hu | hv
          · exact hUx_N2b hu
          · exact hUy_N2b hv
      have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ b)
      rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_xy,
        Finset.card_singleton] at hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hinter_ne
      have hdisjC : Disjoint Cx Cy := Finset.disjoint_iff_inter_eq_empty.mpr hinter_ne
      have hC_sub : Cx ∪ Cy ⊆ Bx ∩ By :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hC_sub
      rw [Finset.card_union_of_disjoint hdisjC] at hc
      have hUx_eq' : (U.filter fun u => u ∉ secondNeighbors G y ∧ u ∈ secondNeighbors G x) = Ux := by
        ext u; simp only [Ux, Finset.mem_filter]; tauto
      rw [hUx_eq'] at hUx_le_Cy
      change Uy.card ≤ Cx.card at hUy_le_Cx
      change Ux.card ≤ Cy.card at hUx_le_Cy
      omega
  omega

omit [Fintype α] [DecidableEq α] in
private lemma walk_to_induce_avoiding_dc {G : SimpleGraph α} (S : Set α) :
    ∀ {u v : α} (q : G.Walk u v), (∀ z ∈ q.support, z ∈ S) →
      ∀ (hu : u ∈ S) (hv : v ∈ S), Nonempty ((G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩)
  | _, _, .nil, _, hu, hv => ⟨.nil⟩
  | u, _, .cons (v := m) hum q', hS, hu, hv => by
      have hm : m ∈ S := hS m (List.mem_cons_of_mem u q'.start_mem_support)
      have hS' : ∀ z ∈ q'.support, z ∈ S := fun z hz => hS z (List.mem_cons_of_mem u hz)
      obtain ⟨r⟩ := walk_to_induce_avoiding_dc S q' hS' hm hv
      exact ⟨Walk.cons (show (G.induce S).Adj ⟨u, hu⟩ ⟨m, hm⟩ from hum) r⟩

/-- **2-Connectedness of `G - {w}`**:
In any nontrivial `2`-connected non-traceable WOWII 189 graph with `σ(G) ≥ 5` having a vertex
`w` of degree `2`, the vertex-deleted graph `G - {w}` remains `2`-connected. -/
theorem induce_erase_deg_two_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ5 : 5 ≤ secondSmallestDegree G)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian)
    {w : α} (hw2 : G.degree w = 2) :
    ∀ c : α, c ≠ w → (G.induce {v : α | v ≠ w ∧ v ≠ c}).Connected := by
  classical
  intro c hcw
  have hcard_ge : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α := by
    by_contra hlt
    exact hnt (conjecture189_of_card_le_two_sigma_add_three G hG hσ (by omega))
  have hcard_nbr : (G.neighborFinset w).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hw2]
  obtain ⟨x, y, hxy, hnbr⟩ := Finset.card_eq_two.mp hcard_nbr
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdeg_ge_σ : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v := fun v hv => by
    by_contra hlt
    have hsub : ({w, v} : Finset α) ⊆
        Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hv.symm] at hc
    omega
  have hex_bypass_xy : x ≠ c → y ≠ c →
      ∃ r : G.Walk x y, w ∉ r.support ∧ c ∉ r.support := by
    intro hxc hyc
    by_cases hadj : G.Adj x y
    · refine ⟨Walk.cons hadj .nil, ?_, ?_⟩
      · simp [Walk.support_cons, hwx.ne, hwy.ne]
      · simp [Walk.support_cons, hxc.symm, hyc.symm]
    · let Bx : Finset α := G.neighborFinset x \ {w, y}
      let By : Finset α := G.neighborFinset y \ {w, x}
      have hBx_eq : Bx = (G.neighborFinset x).erase w := by
        ext z; simp only [Bx, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
        refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
        rw [heq] at hz; exact hadj ((G.mem_neighborFinset x y).mp hz)
      have hBy_eq : By = (G.neighborFinset y).erase w := by
        ext z; simp only [By, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
        refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
        rw [heq] at hz; exact hadj ((G.mem_neighborFinset y x).mp hz).symm
      have hBx_card : secondSmallestDegree G - 1 ≤ Bx.card := by
        rw [hBx_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset x w).mpr hwx.symm),
          G.card_neighborFinset_eq_degree]
        have := hdeg_ge_σ x hwx.ne.symm; omega
      have hBy_card : secondSmallestDegree G - 1 ≤ By.card := by
        rw [hBy_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset y w).mpr hwy.symm),
          G.card_neighborFinset_eq_degree]
        have := hdeg_ge_σ y hwy.ne.symm; omega
      have hN2w_sub : Bx ∪ By ⊆ secondNeighbors G w := fun z hz => by
        rcases Finset.mem_union.mp hz with hzx | hzy
        · rw [hBx_eq] at hzx; obtain ⟨hzw, hzx_n⟩ := Finset.mem_erase.mp hzx
          have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzx_n
          have hnwz : ¬ G.Adj w z := fun hadj' => by
            have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj'
            rcases Finset.mem_insert.mp hm with rfl | hz_y
            · exact G.loopless.irrefl _ hxz
            · rw [Finset.mem_singleton.mp hz_y] at hxz; exact hadj hxz
          exact mem_secondNeighbors.mpr ⟨hzw, hnwz, x, hwx, hxz⟩
        · rw [hBy_eq] at hzy; obtain ⟨hzw, hzy_n⟩ := Finset.mem_erase.mp hzy
          have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy_n
          have hnwz : ¬ G.Adj w z := fun hadj' => by
            have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj'
            rcases Finset.mem_insert.mp hm with rfl | hz_y
            · exact hadj hyz.symm
            · rw [Finset.mem_singleton.mp hz_y] at hyz; exact G.loopless.irrefl _ hyz
          exact mem_secondNeighbors.mpr ⟨hzw, hnwz, y, hwy, hyz⟩
      have hN2w_le : (Bx ∪ By).card ≤ secondSmallestDegree G :=
        (Finset.card_le_card hN2w_sub).trans (card_secondNeighbors_le_sigma G hG hσ w)
      have hnot_sub_xy : ¬ (Bx ⊆ By) := fun hsub =>
        have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G hG hσ hxy hnbr hsub
        by omega
      have hnot_sub_yx : ¬ (By ⊆ Bx) := fun hsub =>
        have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
        have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G hG hσ hxy.symm hnbr' hsub
        by omega
      obtain ⟨zx, hzx⟩ := Finset.not_subset.mp hnot_sub_xy
      obtain ⟨zy, hzy⟩ := Finset.not_subset.mp hnot_sub_yx
      have hBxBy_s := Finset.card_sdiff_add_card_inter Bx By
      have hByBx_s := Finset.card_sdiff_add_card_inter By Bx
      rw [Finset.inter_comm] at hByBx_s
      have hunion_add := Finset.card_union_add_card_inter Bx By
      have hzx_ge1 : 1 ≤ (Bx \ By).card := Finset.card_pos.mpr ⟨zx, Finset.mem_sdiff.mpr hzx⟩
      have hzy_ge1 : 1 ≤ (By \ Bx).card := Finset.card_pos.mpr ⟨zy, Finset.mem_sdiff.mpr hzy⟩
      have hinter_ge3 : 3 ≤ (Bx ∩ By).card := by omega
      have her_pos : 0 < ((Bx ∩ By).erase c).card := by
        have := Finset.card_erase_le (s := Bx ∩ By) (a := c)
        by_cases hmem : c ∈ Bx ∩ By
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨b, hb_er⟩ := Finset.card_pos.mp her_pos
      obtain ⟨hbc, hbM⟩ := Finset.mem_erase.mp hb_er
      obtain ⟨hbBx, hbBy⟩ := Finset.mem_inter.mp hbM
      have hbw : b ≠ w := by rw [hBx_eq] at hbBx; exact (Finset.mem_erase.mp hbBx).1
      have hxb : G.Adj x b := by
        rw [hBx_eq] at hbBx; exact (G.mem_neighborFinset x b).mp (Finset.mem_erase.mp hbBx).2
      have hby : G.Adj b y := by
        rw [hBy_eq] at hbBy; exact ((G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hbBy).2).symm
      refine ⟨Walk.cons hxb (Walk.cons hby .nil), ?_, ?_⟩
      · simp [Walk.support_cons, hwx.ne, hwy.ne, hbw.symm]
      · simp [Walk.support_cons, hxc.symm, hyc.symm, hbc.symm]
  have havoid_w : ∀ n : ℕ, ∀ {u v : α} (q : G.Walk u v), q.length = n →
      u ≠ w → v ≠ w → c ∉ q.support →
      ∃ q' : G.Walk u v, w ∉ q'.support ∧ c ∉ q'.support := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro u v q hqn huw hvw hnc
        cases q with
        | nil =>
            refine ⟨.nil, ?_, hnc⟩
            simp [Walk.support_nil, huw.symm]
        | @cons _ m _ hum q₁ =>
            by_cases hmw : m = w
            · subst m
              cases q₁ with
              | nil => exact absurd rfl hvw
              | @cons _ m₂ _ hwm₂ q₂ =>
                  have hnc2 : c ∉ q₂.support := fun hm =>
                    hnc (List.mem_cons_of_mem u (List.mem_cons_of_mem w hm))
                  have hlen2 : q₂.length < n := by
                    simp only [Walk.length_cons] at hqn
                    omega
                  obtain ⟨q₂', hq₂'_nw, hq₂'_nc⟩ := ih q₂.length hlen2 q₂ rfl hwm₂.ne.symm hvw hnc2
                  have huc : u ≠ c := fun heq => hnc (heq ▸ Walk.start_mem_support _)
                  have hm₂c : m₂ ≠ c := fun heq =>
                    hnc (heq ▸ List.mem_cons_of_mem u (List.mem_cons_of_mem w q₂.start_mem_support))
                  by_cases hum₂ : u = m₂
                  · subst hum₂
                    exact ⟨q₂', hq₂'_nw, hq₂'_nc⟩
                  · have hu_mem : u ∈ ({x, y} : Finset α) := by
                      rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr hum.symm
                    have hm₂_mem : m₂ ∈ ({x, y} : Finset α) := by
                      rw [← hnbr]; exact (G.mem_neighborFinset w m₂).mpr hwm₂
                    have hxc : x ≠ c := by
                      rcases Finset.mem_insert.mp hu_mem with rfl | hux
                      · exact huc
                      · have huy : u = y := Finset.mem_singleton.mp hux
                        rcases Finset.mem_insert.mp hm₂_mem with rfl | hm₂y
                        · exact hm₂c
                        · exact absurd (huy.trans (Finset.mem_singleton.mp hm₂y).symm) hum₂
                    have hyc : y ≠ c := by
                      rcases Finset.mem_insert.mp hu_mem with rfl | hux
                      · rcases Finset.mem_insert.mp hm₂_mem with rfl | hm₂y
                        · exact absurd rfl hum₂
                        · exact (Finset.mem_singleton.mp hm₂y) ▸ hm₂c
                      · exact (Finset.mem_singleton.mp hux) ▸ huc
                    obtain ⟨r_xy, hr_nw, hr_nc⟩ := hex_bypass_xy hxc hyc
                    have hr_um2 : ∃ r : G.Walk u m₂, w ∉ r.support ∧ c ∉ r.support := by
                      rcases Finset.mem_insert.mp hu_mem with rfl | hux
                      · rcases Finset.mem_insert.mp hm₂_mem with rfl | hm₂y
                        · exact absurd rfl hum₂
                        · rw [Finset.mem_singleton.mp hm₂y]; exact ⟨r_xy, hr_nw, hr_nc⟩
                      · rw [Finset.mem_singleton.mp hux]
                        rcases Finset.mem_insert.mp hm₂_mem with rfl | hm₂y
                        · exact ⟨r_xy.reverse, by simpa using hr_nw, by simpa using hr_nc⟩
                        · rw [Finset.mem_singleton.mp hm₂y] at hum₂
                          exact absurd (Finset.mem_singleton.mp hux) hum₂
                    obtain ⟨r, hr_nw, hr_nc⟩ := hr_um2
                    refine ⟨r.append q₂', ?_, ?_⟩
                    · intro hm
                      rw [Walk.support_append, List.mem_append] at hm
                      rcases hm with h1 | h2
                      · exact hr_nw h1
                      · exact hq₂'_nw (List.mem_of_mem_tail h2)
                    · intro hm
                      rw [Walk.support_append, List.mem_append] at hm
                      rcases hm with h1 | h2
                      · exact hr_nc h1
                      · exact hq₂'_nc (List.mem_of_mem_tail h2)
            · have hnc1 : c ∉ q₁.support := fun hm => hnc (List.mem_cons_of_mem u hm)
              have hlen1 : q₁.length < n := by simp only [Walk.length_cons] at hqn; omega
              obtain ⟨q₁', hq₁'_nw, hq₁'_nc⟩ := ih q₁.length hlen1 q₁ rfl hmw hvw hnc1
              have huc : u ≠ c := fun heq => hnc (heq ▸ Walk.start_mem_support _)
              refine ⟨Walk.cons hum q₁', ?_, ?_⟩
              · rw [Walk.support_cons, List.mem_cons]; rintro (rfl | hm)
                · exact huw rfl
                · exact hq₁'_nw hm
              · rw [Walk.support_cons, List.mem_cons]; rintro (rfl | hm)
                · exact huc rfl
                · exact hq₁'_nc hm
  have hne : Nonempty {v : α | v ≠ w ∧ v ≠ c} := by
    have hdiff_pos : 0 < (Finset.univ \ ({w, c} : Finset α)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) ({w, c} : Finset α)
      have h2 := Finset.card_le_card (Finset.inter_subset_right : Finset.univ ∩ ({w, c} : Finset α) ⊆ {w, c})
      have hpair := Finset.card_le_two (a := w) (b := c)
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
    have hvn := (Finset.mem_sdiff.mp hv).2
    exact ⟨⟨v, fun h => hvn (by simp [h]), fun h => hvn (by simp [h])⟩⟩
  refine ⟨fun ⟨u, huw, huc⟩ ⟨v, hvw, hvc⟩ => ?_⟩
  obtain ⟨q_ind⟩ := (h2c c) ⟨u, huc⟩ ⟨v, hvc⟩
  let q : G.Walk u v := q_ind.map ⟨Subtype.val, fun hadj => hadj⟩
  have hnc : c ∉ q.support := by
    intro hm
    dsimp only [q] at hm
    rw [Walk.support_map] at hm
    obtain ⟨⟨z, hzc⟩, _, hzeq⟩ := List.mem_map.mp hm
    exact hzc hzeq
  obtain ⟨q', hq'_nw, hq'_nc⟩ := havoid_w q.length q rfl huw hvw hnc
  exact walk_to_induce_avoiding_dc {z : α | z ≠ w ∧ z ≠ c} q'
    (fun z hz => ⟨fun heq => hq'_nw (heq ▸ hz), fun heq => hq'_nc (heq ▸ hz)⟩)
    ⟨huw, huc⟩ ⟨hvw, hvc⟩

end DegTwoCompl

end Wowii189

