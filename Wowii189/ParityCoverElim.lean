module

public import Wowii189.TightBranch1Elim
public import Wowii189.PackingAndIndep
public import Wowii189.MaxDegreeBound

/-!
# Universal Attachment-Parity Cover, Large-Clique Elimination, and Tight Branch 2 3-Packing

Proves three universal all-`σ` structural theorems toward full resolution of WOWII Conjecture 189:

1. **Universal Attachment-Parity Cover (Section 1)**:
   - `mem_posEvenDist_cover_of_complComp`, `card_path_le_of_complComp_parity_cover`, and
     `card_path_le_mul_sigma_of_complComp`: for any path `p` and outside vertex `u ∉ V(p)` with
     component `H = complComp G p u` and attachment set `A = attachSet G p H`, every vertex of
     `V(p)` lies in `E^+(u) ∪ A_odd ∪ (⋃ x ∈ A_odd, E^+(x)) ∪ (⋃ b ∈ B_even, E^+(b))`, giving
     `|V(p)| ≤ |A| + (1 + |A|) * σ(G)` (and even tighter with `H`-overlap subtraction).
2. **Elimination of Long-Path and Large-Clique Complement Components (Section 2)**:
   - `not_complComp_of_path_len_ge_sigma`: any `H` admitting paths of length `≥ σ(G)` between
     every attachment pair (with `|A| ≥ 2`) is impossible for all `σ(G)`.
   - `not_clique_complComp_of_card_ge_sigma_add_one`: in any `2`-connected WOWII 189 graph, no
     longest path can admit a clique complement component `H` of size `|H| ≥ σ(G) + 1`.
3. **Unconditional 3-Packing in Tight Branch 2 (Section 3)**:
   - `exists_three_packing_of_tight_branch2`: unconditionally upgrades
     `tight_branch2_four_cover_card_le` (removing the `y' ∉ N(y)` non-clique hypothesis via an
     exact `4k`-layer counting argument when `N(w)` is a clique) to produce a vertex `z ∈ L_3(w)`
     at odd distance `≥ 3` from all four vertices `w, y, x, a` (in particular, `{w, z, ...}` /
     `{w, y, x, a, z}` witnesses a `2`-packing `{w, z}` and `{y, z}` etc., giving `{w, a, ...}` —
     wait: `dist(w, z) = 3`, `dist(a, z) ≥ 3`, `dist(w, a) = 3`, so `{w, a, z}` is a 3-packing!).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section ParityCoverElim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Universal Attachment-Parity Cover -/

omit [DecidableEq α] in
private lemma complComp_reverse_eq' (G : SimpleGraph α) {a b : α} (p : G.Walk a b) (w₀ : α) :
    complComp G p.reverse w₀ = complComp G p w₀ := by
  classical
  ext w
  simp only [complComp, Finset.mem_filter, Finset.mem_univ, true_and, Walk.support_reverse,
    List.mem_reverse]

private lemma attachSet_reverse_eq' (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (w₀ : α) :
    attachSet G p.reverse (complComp G p.reverse w₀) = attachSet G p (complComp G p w₀) := by
  classical
  ext x
  simp only [mem_attachSet, Walk.support_reverse, List.mem_reverse, complComp_reverse_eq']

omit [Fintype α] [DecidableEq α] in
private lemma walk_take_drop' {G : SimpleGraph α} :
    ∀ {u x : α} (q : G.Walk u x) (k : ℕ), k ≤ q.length →
      ∃ (p₁ : G.Walk u (q.getVert k)) (p₂ : G.Walk (q.getVert k) x),
        p₁.length = k ∧ p₂.length = q.length - k
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons h q', 0, _ => ⟨.nil, .cons h q', rfl, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons h q', k + 1, hk => by
      have hk' : k ≤ q'.length := by simpa using hk
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := walk_take_drop' q' k hk'
      exact ⟨.cons h r₁, r₂, by simp [hr₁], by simp [hr₂]⟩

omit [Fintype α] [DecidableEq α] in
private lemma dist_getVert_eq_of_shortest {G : SimpleGraph α} (h : G.Connected)
    {u x : α} (q : G.Walk u x) (hq : q.length = G.dist u x)
    {k : ℕ} (hk : k ≤ q.length) :
    G.dist u (q.getVert k) = k ∧ G.dist (q.getVert k) x = G.dist u x - k := by
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := walk_take_drop' q k hk
  have h1 : G.dist u (q.getVert k) ≤ k := by simpa [hp₁] using SimpleGraph.dist_le p₁
  have h2 : G.dist (q.getVert k) x ≤ G.dist u x - k := by
    rw [← hq, ← hp₂]
    exact SimpleGraph.dist_le p₂
  have htri : G.dist u x ≤ G.dist u (q.getVert k) + G.dist (q.getVert k) x := h.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
private lemma dist_eq_two_of_adj_adj_not_adj' {G : SimpleGraph α} (h : G.Connected)
    {a b c : α} (hac : a ≠ c) (hnadj : ¬ G.Adj a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.dist a c = 2 := by
  have hle : G.dist a c ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hab (Walk.cons hbc .nil))
  have hpos : 0 < G.dist a c := h.pos_dist_of_ne hac
  have hne1 : G.dist a c ≠ 1 := fun h1 => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

omit [DecidableEq α] in
private lemma complComp_subset_of_mem (G : SimpleGraph α) {a b : α} {p : G.Walk a b}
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

private lemma exists_walk_first_mem_support {G : SimpleGraph α} [DecidableRel G.Adj]
    {a b : α} {p : G.Walk a b} :
    ∀ {u z : α} (q : G.Walk u z), u ∉ p.support → z ∈ p.support →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ q.length ∧ q.getVert k ∈ p.support ∧
        (∀ j < k, q.getVert j ∉ p.support) ∧
        q.getVert (k - 1) ∈ complComp G p u ∧
        G.Adj (q.getVert (k - 1)) (q.getVert k) ∧
        q.getVert k ∈ attachSet G p (complComp G p u)
  | u, _, .nil, hu, hz => False.elim (hu hz)
  | u, _, .cons (v := m) hum q', hu, hz => by
      by_cases hm : m ∈ p.support
      · refine ⟨1, le_rfl, by simp, by simpa using hm, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          simpa using hu
        · simpa using mem_complComp_self G hu
        · simpa using hum
        · exact mem_attachSet.mpr ⟨by simpa using hm, u, mem_complComp_self G hu, by simpa using hum⟩
      · obtain ⟨k', hk1, hk_le, hk_supp, hprev_nmem, hprev_comp, hadj, _⟩ :=
          exists_walk_first_mem_support q' hm hz
        have hm_comp : m ∈ complComp G p u := complComp_adj_mem (mem_complComp_self G hu) hm hum
        have hprev_comp' : q'.getVert (k' - 1) ∈ complComp G p u :=
          complComp_subset_of_mem G hm_comp hprev_comp
        obtain ⟨t, rfl⟩ : ∃ t, k' = t + 1 := ⟨k' - 1, by omega⟩
        have h_get : (Walk.cons hum q').getVert (t + 1 + 1 - 1) = q'.getVert (t + 1 - 1) := by
          simp
        have h_succ : (Walk.cons hum q').getVert (t + 1 + 1) = q'.getVert (t + 1) := by simp
        have h_att : (Walk.cons hum q').getVert (t + 1 + 1) ∈ attachSet G p (complComp G p u) := by
          rw [h_succ]
          exact mem_attachSet.mpr ⟨hk_supp, q'.getVert (t + 1 - 1), hprev_comp', hadj⟩
        refine ⟨t + 1 + 1, by omega, by simp; omega, by rw [h_succ]; exact hk_supp,
          fun j hj => by
            cases j with
            | zero => simpa using hu
            | succ j' => simpa using hprev_nmem j' (by omega),
          by rw [h_get]; exact hprev_comp', by rw [h_get, h_succ]; exact hadj, h_att⟩

/-- **Universal Attachment-Parity Cover**:
For any longest/arbitrary path `p` and outside vertex `u ∉ V(p)` with complement component
`H = complComp G p u` and attachment set `A = attachSet G p H`, let:
- `A_odd = {x ∈ A | Odd (dist(u, x))}`,
- `A_even_entry = {x ∈ A | Even (dist(u, x)) ∧ ∃ b ∈ H, G.Adj b x ∧ dist(u, b) + 1 = dist(u, x)}`,
- `B_even ⊆ H` pick one such predecessor `b` for each `x ∈ A_even_entry`.
Then every vertex `z ∈ V(p)` lies in `E^+(u) ∪ A_odd ∪ (⋃ x ∈ A_odd, E^+(x)) ∪ (⋃ b ∈ B_even, E^+(b))`. -/
theorem mem_posEvenDist_cover_of_complComp
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {a b u : α} {p : G.Walk a b} (hu : u ∉ p.support)
    {f_b : α → α}
    (hf_b : ∀ x ∈ attachSet G p (complComp G p u),
      Even (G.dist u x) →
      (∃ b₀ ∈ complComp G p u, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x) →
      f_b x ∈ complComp G p u ∧ G.Adj (f_b x) x ∧ G.dist u (f_b x) + 1 = G.dist u x) :
    let H := complComp G p u
    let A := attachSet G p H
    let A_odd := A.filter fun x => ¬ Even (G.dist u x)
    let A_even_entry := A.filter fun x =>
      Even (G.dist u x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x
    let B_even := A_even_entry.image f_b
    ∀ z ∈ p.support,
      z ∈ posEvenDist G u ∨ z ∈ A_odd ∨
        (∃ x ∈ A_odd, z ∈ posEvenDist G x) ∨ (∃ b₀ ∈ B_even, z ∈ posEvenDist G b₀) := by
  classical
  intro H A A_odd A_even_entry B_even z hz
  by_cases hev_uz : Even (G.dist u z)
  · have hzu : z ≠ u := fun heq => hu (heq ▸ hz)
    exact Or.inl (mem_posEvenDist.mpr ⟨hzu, hev_uz⟩)
  · obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u z
    obtain ⟨k, hk1, hk_le, _, _, hbk_H, hadj_bk, hxk_A⟩ :=
      exists_walk_first_mem_support q hu hz
    let x := q.getVert k
    let b₀ := q.getVert (k - 1)
    have hdxz := dist_getVert_eq_of_shortest h q hq hk_le
    have hdux : G.dist u x = k := hdxz.1
    have hd_xz : G.dist x z = G.dist u z - G.dist u x := by
      dsimp only [x]; rw [hdux]; exact hdxz.2
    have hdub₀ : G.dist u b₀ = k - 1 :=
      (dist_getVert_eq_of_shortest h q hq (by omega : k - 1 ≤ q.length)).1
    by_cases hev_ux : Even (G.dist u x)
    · have hex : ∃ b₁ ∈ H, G.Adj b₁ x ∧ G.dist u b₁ + 1 = G.dist u x :=
        ⟨b₀, hbk_H, hadj_bk, by omega⟩
      have hx_ev : x ∈ A_even_entry :=
        Finset.mem_filter.mpr ⟨hxk_A, hev_ux, hex⟩
      have hfb_mem : f_b x ∈ B_even := Finset.mem_image.mpr ⟨x, hx_ev, rfl⟩
      obtain ⟨_, hfb_adj, hfb_dist⟩ := hf_b x hxk_A hev_ux hex
      have htri1 : G.dist u z ≤ G.dist u (f_b x) + G.dist (f_b x) z := h.dist_triangle
      have htri2 : G.dist (f_b x) z ≤ G.dist (f_b x) x + G.dist x z := h.dist_triangle
      have hfbx1 : G.dist (f_b x) x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hfb_adj
      have hk_le_uz : G.dist u x ≤ G.dist u z := by rw [hdux, ← hq]; exact hk_le
      have h_xz_ge1 : 1 ≤ G.dist x z := by
        rw [Nat.even_iff] at hev_uz hev_ux
        omega
      have hd_fbz : G.dist (f_b x) z = G.dist x z + 1 := by omega
      have hne_fbz : z ≠ f_b x := fun heq => by
        rw [heq, SimpleGraph.dist_self] at hd_fbz
        omega
      have hev_fbz : Even (G.dist (f_b x) z) := by
        rw [Nat.even_iff] at hev_uz hev_ux ⊢
        omega
      exact Or.inr (Or.inr (Or.inr ⟨f_b x, hfb_mem, mem_posEvenDist.mpr ⟨hne_fbz, hev_fbz⟩⟩))
    · have hx_odd : x ∈ A_odd := Finset.mem_filter.mpr ⟨hxk_A, hev_ux⟩
      by_cases hzx : z = x
      · rw [hzx]
        exact Or.inr (Or.inl hx_odd)
      · have hk_le_uz : G.dist u x ≤ G.dist u z := by rw [hdux, ← hq]; exact hk_le
        have hev_xz : Even (G.dist x z) := by
          rw [Nat.even_iff] at hev_uz hev_ux ⊢
          omega
        exact Or.inr (Or.inr (Or.inl ⟨x, hx_odd, mem_posEvenDist.mpr ⟨hzx, hev_xz⟩⟩))

/-- **Quantitative Attachment-Parity Path Bound with `H`-Overlap Subtraction**:
Let `p` be a path of length `L` and `u ∉ V(p)` with `H = complComp G p u` and `A = attachSet G p H`.
Because `H` and `V(p)` are disjoint, every vertex in `E^+(v) ∩ H` subtracts from the `σ(G)`
capacity of `E^+(v) ∩ V(p)`, giving an explicit bound in terms of `A_odd` and `B_even`. -/
theorem card_path_le_of_complComp_parity_cover [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    let H := complComp G p u
    let A := attachSet G p H
    let A_odd := A.filter fun x => ¬ Even (G.dist u x)
    let A_even_entry := A.filter fun x =>
      Even (G.dist u x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x
    ∃ B_even : Finset α, B_even ⊆ H ∧ B_even.card ≤ A_even_entry.card ∧
      L + 1 ≤ A_odd.card + (secondSmallestDegree G - (posEvenDist G u ∩ H).card) +
        (∑ x ∈ A_odd, (secondSmallestDegree G - (posEvenDist G x ∩ H).card)) +
        (∑ b₀ ∈ B_even, (secondSmallestDegree G - (posEvenDist G b₀ ∩ H).card)) := by
  classical
  let H := complComp G p u
  let A := attachSet G p H
  let A_odd := A.filter fun x => ¬ Even (G.dist u x)
  let A_even_entry := A.filter fun x =>
    Even (G.dist u x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x
  let f_b : α → α := fun x =>
    if hx : ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x then
      Classical.choose hx
    else u
  have hf_b : ∀ x ∈ A, Even (G.dist u x) →
      (∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x) →
      f_b x ∈ H ∧ G.Adj (f_b x) x ∧ G.dist u (f_b x) + 1 = G.dist u x := by
    intro x _ _ hex
    dsimp only [f_b]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let B_even := A_even_entry.image f_b
  have hB_sub_H : B_even ⊆ H := by
    intro b₀ hb₀
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb₀
    have hxA := (Finset.mem_filter.mp hx).1
    obtain ⟨hev, hex⟩ := (Finset.mem_filter.mp hx).2
    exact (hf_b x hxA hev hex).1
  have hB_card : B_even.card ≤ A_even_entry.card := Finset.card_image_le
  have hcov := mem_posEvenDist_cover_of_complComp h hu hf_b
  let P := p.support.toFinset
  have hP_card : P.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hdisj_H_P : ∀ v : α, Disjoint (posEvenDist G v ∩ P) (posEvenDist G v ∩ H) := by
    intro v
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact complComp_disjoint_support (Finset.mem_inter.mp hz2).2
      (List.mem_toFinset.mp (Finset.mem_inter.mp hz1).2)
  have hcap : ∀ v : α, (posEvenDist G v ∩ P).card ≤ secondSmallestDegree G - (posEvenDist G v ∩ H).card := by
    intro v
    have hsub : (posEvenDist G v ∩ P) ∪ (posEvenDist G v ∩ H) ⊆ posEvenDist G v :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ v)
    rw [Finset.card_union_of_disjoint (hdisj_H_P v)] at hc
    omega
  have hP_sub : P ⊆ A_odd ∪ (posEvenDist G u ∩ P) ∪
      (A_odd.biUnion fun x => posEvenDist G x ∩ P) ∪
      (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P) := by
    intro z hzP
    have hz_supp : z ∈ p.support := List.mem_toFinset.mp hzP
    rcases hcov z hz_supp with hz_u | hz_A | ⟨x, hx, hzx⟩ | ⟨b₀, hb₀, hzb⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_u, hzP⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz_A))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_inter.mpr ⟨hzx, hzP⟩⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b₀, hb₀, Finset.mem_inter.mpr ⟨hzb, hzP⟩⟩)
  have hc1 := Finset.card_le_card hP_sub
  have hc2 := Finset.card_union_le
    (A_odd ∪ (posEvenDist G u ∩ P) ∪ (A_odd.biUnion fun x => posEvenDist G x ∩ P))
    (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P)
  have hc3 := Finset.card_union_le
    (A_odd ∪ (posEvenDist G u ∩ P))
    (A_odd.biUnion fun x => posEvenDist G x ∩ P)
  have hc4 := Finset.card_union_le A_odd (posEvenDist G u ∩ P)
  have hb1 : (A_odd.biUnion fun x => posEvenDist G x ∩ P).card ≤
      ∑ x ∈ A_odd, (secondSmallestDegree G - (posEvenDist G x ∩ H).card) :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun x _ => hcap x)
  have hb2 : (B_even.biUnion fun b₀ => posEvenDist G b₀ ∩ P).card ≤
      ∑ b₀ ∈ B_even, (secondSmallestDegree G - (posEvenDist G b₀ ∩ H).card) :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun b₀ _ => hcap b₀)
  have hcu := hcap u
  refine ⟨B_even, hB_sub_H, hB_card, ?_⟩
  dsimp only [A_odd, A_even_entry, A, H] at *
  omega

/-- **Universal Attachment-Parity Path Length Bound**:
`|V(p)| = L + 1 ≤ |attachSet G p H| + (1 + |attachSet G p H|) * σ(G)`. -/
theorem card_path_le_mul_sigma_of_complComp [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} {a b u : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hu : u ∉ p.support) :
    L + 1 ≤ (attachSet G p (complComp G p u)).card +
      (1 + (attachSet G p (complComp G p u)).card) * secondSmallestDegree G := by
  classical
  let H := complComp G p u
  let A := attachSet G p H
  let A_odd := A.filter fun x => ¬ Even (G.dist u x)
  let A_even_entry := A.filter fun x =>
    Even (G.dist u x) ∧ ∃ b₀ ∈ H, G.Adj b₀ x ∧ G.dist u b₀ + 1 = G.dist u x
  obtain ⟨B_even, _, hB_card, hbound⟩ :=
    card_path_le_of_complComp_parity_cover G h hσ hp hlen hu
  have hsum_odd : (∑ x ∈ A_odd, (secondSmallestDegree G - (posEvenDist G x ∩ H).card)) ≤
      A_odd.card * secondSmallestDegree G :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_B : (∑ b₀ ∈ B_even, (secondSmallestDegree G - (posEvenDist G b₀ ∩ H).card)) ≤
      B_even.card * secondSmallestDegree G :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have h_u_le : secondSmallestDegree G - (posEvenDist G u ∩ H).card ≤ secondSmallestDegree G :=
    Nat.sub_le _ _
  have h_disj : Disjoint A_odd A_even_entry := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2.1
  have h_un_sub : A_odd ∪ A_even_entry ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hA_sum : A_odd.card + B_even.card ≤ A.card := by
    have hc := Finset.card_le_card h_un_sub
    rw [Finset.card_union_of_disjoint h_disj] at hc
    dsimp only [A_odd, A_even_entry, A, H] at hc hB_card ⊢
    omega
  have hA_odd_le : A_odd.card ≤ A.card := Finset.card_filter_le _ _
  have h_mul : (A_odd.card + B_even.card) * secondSmallestDegree G ≤
      A.card * secondSmallestDegree G :=
    Nat.mul_le_mul_right _ hA_sum
  have h_distrib : (1 + A.card) * secondSmallestDegree G =
      secondSmallestDegree G + A.card * secondSmallestDegree G := by ring
  have h_distrib2 : (A_odd.card + B_even.card) * secondSmallestDegree G =
      A_odd.card * secondSmallestDegree G + B_even.card * secondSmallestDegree G := by ring
  dsimp only [A_odd, A_even_entry, A, H] at hsum_odd hsum_B h_u_le hA_odd_le h_mul h_distrib h_distrib2 hbound ⊢
  omega

/-! ## Section 2: Elimination of Long-Path and Large-Clique Complement Components -/

private lemma not_complComp_of_path_len_ge_sigma_of_deg_a [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    (hpath_from : ∀ x ∈ attachSet G p (complComp G p w₀),
      ∃ u ∈ complComp G p w₀, G.Adj u x ∧ ∃ v ∈ complComp G p w₀, ∃ q : G.Walk u v,
        q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧ ∀ z ∈ q.support, z ∈ complComp G p w₀)
    (hpath_between : ∀ x ∈ attachSet G p (complComp G p w₀),
      ∀ y ∈ attachSet G p (complComp G p w₀), x ≠ y →
      ∃ u ∈ complComp G p w₀, ∃ v ∈ complComp G p w₀, G.Adj u x ∧ G.Adj v y ∧
        ∃ q : G.Walk u v, q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧
          ∀ z ∈ q.support, z ∈ complComp G p w₀) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  let A := attachSet G p H
  let I := (Finset.range (L + 1)).filter fun i => p.getVert i ∈ A
  have hI_sub : I ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
  have hI_card : I.card = A.card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      exact getVert_inj_of_isPath hp (by omega) (by omega) heq
    · intro x hx
      obtain ⟨i, hi_eq, hi_le⟩ :=
        Walk.mem_support_iff_exists_getVert.mp (mem_attachSet.mp hx).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi_eq ▸ hx⟩, hi_eq⟩
  have hσ_pos : 1 ≤ σ := secondSmallestDegree_pos_of_connected G hG
  let h := σ + 1
  have hh_pos : 1 ≤ h := by omega
  have hI_bounds : ∀ i ∈ I, h ≤ i ∧ i + h ≤ L := fun i hi => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI_sub hi); omega
    obtain ⟨u, huH, hui, v, hvH, q, hq_path, hq_len, hq_supp⟩ :=
      hpath_from (p.getVert i) (Finset.mem_filter.mp hi).2
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hb := index_bounds_of_disjoint_path hmax hp hlen hq_path hdisj hi_le hui
    dsimp only [h, σ] at hq_len ⊢; omega
  have hI_gap : ∀ i ∈ I, ∀ j ∈ I, i < j → h + 1 ≤ j - i := fun i hi j hj hij => by
    have hj_le : j ≤ p.length := by have := Finset.mem_range.mp (hI_sub hj); omega
    have hne_ij : p.getVert i ≠ p.getVert j := fun heq => by
      have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI_sub hi); omega
      have := getVert_inj_of_isPath hp hi_le hj_le heq
      omega
    obtain ⟨u, huH, v, hvH, hui, hvj, q, hq_path, hq_len, hq_supp⟩ :=
      hpath_between (p.getVert i) (Finset.mem_filter.mp hi).2
        (p.getVert j) (Finset.mem_filter.mp hj).2 hne_ij
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    have hgap := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq_path hdisj
      hij hj_le hui hvj
    dsimp only [h, σ] at hq_len ⊢; omega
  have hI_no_block : ∀ i ∈ I, ∀ t : ℕ, 1 ≤ t → t ≤ h → i + t ≤ L →
      ¬ G.Adj a (p.getVert (i + t)) := fun i hi t ht1 hth hit => by
    have hi_le : i ≤ p.length := by have := Finset.mem_range.mp (hI_sub hi); omega
    obtain ⟨u, huH, hui, v, hvH, q, hq_path, hq_len, hq_supp⟩ :=
      hpath_from (p.getVert i) (Finset.mem_filter.mp hi).2
    have hdisj : ∀ z ∈ q.support, z ∉ p.support := fun z hz =>
      complComp_disjoint_support (hq_supp z hz)
    dsimp only [h, σ] at hth hq_len
    exact not_adj_start_add_of_disjoint_path hmax hp hlen hq_path hdisj ht1 (by omega) hit hui
  have hcore := (longestPath_length_ge_of_clique_attach_core hG hmax hp hlen hw₀ hh_pos hI_sub
    (by dsimp only [A, H] at hI_card; omega) hI_bounds hI_gap hI_no_block ha_deg).1
  have hc_le : (I.filter fun i => G.Adj a (p.getVert i)).card ≤ I.card :=
    Finset.card_filter_le _ _
  have hpar := card_path_le_mul_sigma_of_complComp G hG hσ hp hlen hw₀
  dsimp only [A, H] at hI_card
  rw [← hI_card] at hpar
  dsimp only [h, σ] at hcore hpar ⊢
  have h_mul1 : I.card * (secondSmallestDegree G + 1) =
      I.card * secondSmallestDegree G + I.card := by ring
  have h_mul2 : (1 + I.card) * secondSmallestDegree G =
      secondSmallestDegree G + I.card * secondSmallestDegree G := by ring
  omega

/-- **Elimination of Long-Path Complement Components (`ℓ ≥ σ`)**:
In any nontrivial connected WOWII 189 graph, no longest path can admit a complement component `H`
with `|N_p(H)| ≥ 2` such that every attachment reaches a path of length `≥ σ(G)` in `H` and
every pair of distinct attachments is connected by a path of length `≥ σ(G)` inside `H`. -/
theorem not_complComp_of_path_len_ge_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hA2 : 2 ≤ (attachSet G p (complComp G p w₀)).card)
    (hpath_from : ∀ x ∈ attachSet G p (complComp G p w₀),
      ∃ u ∈ complComp G p w₀, G.Adj u x ∧ ∃ v ∈ complComp G p w₀, ∃ q : G.Walk u v,
        q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧ ∀ z ∈ q.support, z ∈ complComp G p w₀)
    (hpath_between : ∀ x ∈ attachSet G p (complComp G p w₀),
      ∀ y ∈ attachSet G p (complComp G p w₀), x ≠ y →
      ∃ u ∈ complComp G p w₀, ∃ v ∈ complComp G p w₀, G.Adj u x ∧ G.Adj v y ∧
        ∃ q : G.Walk u v, q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧
          ∀ z ∈ q.support, z ∈ complComp G p w₀) :
    False := by
  by_cases ha_deg : secondSmallestDegree G ≤ G.degree a
  · exact not_complComp_of_path_len_ge_sigma_of_deg_a G hG hσ hmax hp hlen hw₀
      ha_deg hA2 hpath_from hpath_between
  · have hlt1 := card_degree_lt_sigma_le_one G
    have hab : a ≠ b := by
      intro heq; subst heq
      have hp0 : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons _ q' =>
            exfalso
            have := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at this
            exact this.1 q'.end_mem_support
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (attachSet G p (complComp G p w₀)).card)
      obtain ⟨hx_supp, u, huH, hux⟩ := mem_attachSet.mp hx
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
      have hi0 : i = 0 := by omega
      subst hi0; rw [Walk.getVert_zero] at hi_eq
      exact longestPath_not_adj_start_of_not_mem hmax hp hlen
        (complComp_disjoint_support huH) (hi_eq ▸ hux)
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
    have hA2_rev : 2 ≤ (attachSet G p.reverse (complComp G p.reverse w₀)).card := by
      rw [attachSet_reverse_eq']; exact hA2
    have hpf_rev : ∀ x ∈ attachSet G p.reverse (complComp G p.reverse w₀),
        ∃ u ∈ complComp G p.reverse w₀, G.Adj u x ∧ ∃ v ∈ complComp G p.reverse w₀, ∃ q : G.Walk u v,
          q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧
            ∀ z ∈ q.support, z ∈ complComp G p.reverse w₀ := fun x hx => by
      rw [attachSet_reverse_eq'] at hx
      simpa only [complComp_reverse_eq'] using hpath_from x hx
    have hpb_rev : ∀ x ∈ attachSet G p.reverse (complComp G p.reverse w₀),
        ∀ y ∈ attachSet G p.reverse (complComp G p.reverse w₀), x ≠ y →
        ∃ u ∈ complComp G p.reverse w₀, ∃ v ∈ complComp G p.reverse w₀, G.Adj u x ∧ G.Adj v y ∧
          ∃ q : G.Walk u v, q.IsPath ∧ secondSmallestDegree G ≤ q.length ∧
            ∀ z ∈ q.support, z ∈ complComp G p.reverse w₀ := fun x hx y hy hxy => by
      rw [attachSet_reverse_eq'] at hx hy
      simpa only [complComp_reverse_eq'] using hpath_between x hx y hy hxy
    exact not_complComp_of_path_len_ge_sigma_of_deg_a G hG hσ hmax hp.reverse (by simp [hlen])
      hw₀_rev hb_deg hA2_rev hpf_rev hpb_rev

omit [Fintype α] [DecidableEq α] in
private lemma induce_walk_to_graph' {G : SimpleGraph α} {c : α} :
    ∀ {u v : {x : α // x ≠ c}}, (G.induce {x : α | x ≠ c}).Walk u v →
      ∃ q : G.Walk u.1 v.1, c ∉ q.support
  | u, _, .nil => ⟨.nil, fun h => by
      simp only [Walk.support_nil, List.mem_singleton] at h
      exact u.2 h.symm⟩
  | u, _, .cons hadj q₀ => by
      obtain ⟨q₀', hnc⟩ := induce_walk_to_graph' q₀
      exact ⟨.cons hadj q₀', fun hc => by
        rcases List.mem_cons.mp hc with heq | hc'
        · exact u.2 heq.symm
        · exact hnc hc'⟩

/-- **All-`σ` Elimination of Large Clique Complement Components (`|H| ≥ σ(G) + 1`)**:
In any nontrivial `2`-connected WOWII 189 graph, no longest path can admit a clique
complement component `H` of cardinality at least `σ(G) + 1`. -/
theorem not_clique_complComp_of_card_ge_sigma_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hcl : ∀ x ∈ complComp G p w₀, ∀ y ∈ complComp G p w₀, x ≠ y → G.Adj x y)
    (hH_ge : secondSmallestDegree G + 1 ≤ (complComp G p w₀).card) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let H := complComp G p w₀
  let A := attachSet G p H
  have hσ_pos : 1 ≤ σ := secondSmallestDegree_pos_of_connected G hG
  have hH2 : 2 ≤ H.card := by dsimp only [H, σ] at *; omega
  have hA2 : 2 ≤ A.card := by
    by_contra hA_lt
    have hA_le1 : A.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos A.card with hA0 | hA1_pos
    · obtain ⟨q⟩ := hG.preconnected w₀ a
      obtain ⟨k', _, _, _, _, _, _, hxk_A⟩ := exists_walk_first_mem_support q hw₀ p.start_mem_support
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨q.getVert k', hxk_A⟩
      omega
    · have hA_eq1 : A.card = 1 := by omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hA_eq1
      have hcA : c ∈ A := hc_eq ▸ Finset.mem_singleton_self c
      obtain ⟨hc_supp, v, hvH, hvc⟩ := mem_attachSet.mp hcA
      obtain ⟨i_c, hic_eq, hic_le⟩ := Walk.mem_support_iff_exists_getVert.mp hc_supp
      obtain ⟨v', _, qv, hqv_path, hqv_len, hqv_supp⟩ := exists_path_in_clique_from G hcl hvH
      have hdisj_v : ∀ z ∈ qv.support, z ∉ p.support := fun z hz =>
        complComp_disjoint_support (hqv_supp z hz)
      have hbd := index_bounds_of_disjoint_path hmax hp hlen hqv_path hdisj_v hic_le (hic_eq ▸ hvc)
      have hic_pos : 0 < i_c := by omega
      have hca : a ≠ c := fun heq => by
        have := getVert_inj_of_isPath hp (Nat.zero_le _) hic_le ((Walk.getVert_zero p).trans (heq.trans hic_eq.symm))
        omega
      have hw₀_ne : w₀ ≠ c := fun heq => hw₀ (heq ▸ hc_supp)
      obtain ⟨qw⟩ := (h2c c).preconnected ⟨w₀, hw₀_ne⟩ ⟨a, hca⟩
      obtain ⟨q, hnc⟩ := induce_walk_to_graph' qw
      obtain ⟨k', _, _, _, _, _, _, hxk_A⟩ := exists_walk_first_mem_support q hw₀ p.start_mem_support
      change q.getVert k' ∈ A at hxk_A
      rw [hc_eq] at hxk_A
      have hxk_c : q.getVert k' = c := Finset.mem_singleton.mp hxk_A
      have hmem := Walk.getVert_mem_support q k'
      rw [hxk_c] at hmem
      exact hnc hmem
  have hdegH_ge2 : ∀ x ∈ A, 2 ≤ (G.neighborFinset x ∩ H).card := fun x hxA => by
    by_contra hlt2
    have hle1 : (G.neighborFinset x ∩ H).card ≤ 1 := by omega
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
      rw [Finset.card_pair (Ne.symm hzv)] at hc; omega
    have hHer_sub_N2 : H.erase v ⊆ secondNeighbors G x := fun z hz => by
      obtain ⟨hzv, hzH⟩ := Finset.mem_erase.mp hz
      have hzx : z ≠ x := fun heq => complComp_disjoint_support hzH (heq ▸ hx_supp)
      have hnxz : ¬ G.Adj x z := fun hxz => by
        have hzm : z ∈ G.neighborFinset x ∩ H :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzH⟩
        rw [hinter_eq, Finset.mem_singleton] at hzm
        exact hzv hzm
      exact mem_secondNeighbors.mpr ⟨hzx, hnxz, v, hvx.symm, hcl v hvH z hzH hzv.symm⟩
    have hHer_card : σ ≤ (H.erase v).card := by
      rw [Finset.card_erase_of_mem hvH]
      dsimp only [H, σ] at hH_ge ⊢; omega
    have hN2x_le := card_secondNeighbors_le_sigma G hG hσ x
    have hN2x_eq : secondNeighbors G x = H.erase v :=
      (Finset.eq_of_subset_of_card_le hHer_sub_N2 (by dsimp only [σ] at *; omega)).symm
    have hN2x_disj_p : Disjoint (secondNeighbors G x) p.support.toFinset := by
      rw [hN2x_eq, Finset.disjoint_left]
      intro z hz1 hz2
      exact complComp_disjoint_support (Finset.mem_erase.mp hz1).2 (List.mem_toFinset.mp hz2)
    obtain ⟨i_x, hix_eq, hix_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
    have h_right : ∀ k : ℕ, 1 ≤ k → i_x + k ≤ L → G.Adj x (p.getVert (i_x + k)) := by
      intro k
      induction k with
      | zero => intro h0 _; omega
      | succ k ih =>
          intro hk1 hik
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have ha1 := p.adj_getVert_succ (i := i_x) (by omega)
            simpa [hix_eq] using ha1
          · have hprev := ih hk_pos (by omega)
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
      | succ k ih =>
          intro hk1 hki
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have ha1 := p.adj_getVert_succ (i := i_x - 1) (by omega)
            rw [show i_x - 1 + 1 = i_x by omega, hix_eq] at ha1
            exact ha1.symm
          · have hprev := ih hk_pos (by omega)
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
    -- Now find another attachment z ≠ x via G - {v} to force L ≥ 3 * H.card ≥ 3 * σ + 3
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by dsimp only [H, σ] at hH_ge hσ_pos; rw [Finset.card_erase_of_mem hvH]; omega : 0 < (H.erase v).card)
    obtain ⟨hwv, hwH⟩ := Finset.mem_erase.mp hw_er
    have hv_nmem : v ∉ p.support := complComp_disjoint_support hvH
    have hva : a ≠ v := fun heq => hv_nmem (heq ▸ p.start_mem_support)
    obtain ⟨qw⟩ := (h2c v).preconnected ⟨w, hwv⟩ ⟨a, hva⟩
    obtain ⟨q, hnv_q⟩ := induce_walk_to_graph' qw
    have hw_nmem : w ∉ p.support := complComp_disjoint_support hwH
    obtain ⟨k, _, hk_le, hz_supp, _, hw'_H, hw'z, _⟩ :=
      exists_walk_first_mem_support q hw_nmem p.start_mem_support
    let z := q.getVert k
    let w' := q.getVert (k - 1)
    have hw'_comp : w' ∈ H := complComp_subset_of_mem G hwH hw'_H
    have hw'_v : w' ≠ v := fun heq => by
      have hmem := Walk.getVert_mem_support q (k - 1)
      change w' ∈ q.support at hmem
      rw [heq] at hmem
      exact hnv_q hmem
    have hzx : z ≠ x := fun heq => by
      have hm : w' ∈ G.neighborFinset x ∩ H :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w').mpr (heq ▸ hw'z.symm), hw'_comp⟩
      rw [hinter_eq, Finset.mem_singleton] at hm
      exact hw'_v hm
    obtain ⟨i_z, hiz_eq, hiz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
    obtain ⟨_, _, q1, hq1_p, hq1_len, hq1_s⟩ := exists_path_in_clique_from G hcl hvH
    obtain ⟨_, _, q2, hq2_p, hq2_len, hq2_s⟩ := exists_path_in_clique_from G hcl hw'_comp
    obtain ⟨q12, hq12_p, hq12_len, hq12_s⟩ := exists_path_in_clique_between G hcl hvH hw'_comp hw'_v.symm
    obtain ⟨q21, hq21_p, hq21_len, hq21_s⟩ := exists_path_in_clique_between G hcl hw'_comp hvH hw'_v
    have hb1 := index_bounds_of_disjoint_path hmax hp hlen hq1_p
      (fun y hy => complComp_disjoint_support (hq1_s y hy)) hix_le (hix_eq ▸ hvx)
    have hb2 := index_bounds_of_disjoint_path hmax hp hlen hq2_p
      (fun y hy => complComp_disjoint_support (hq2_s y hy)) hiz_le (hiz_eq ▸ hw'z)
    have hL_ge : 3 * H.card ≤ L := by
      dsimp only [H] at hq1_len hq2_len hq12_len hq21_len ⊢
      rcases lt_or_gt_of_ne (fun heq : i_x = i_z => hzx (hiz_eq.symm.trans (heq ▸ hix_eq))) with hlt | hgt
      · have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq12_p
          (fun y hy => complComp_disjoint_support (hq12_s y hy)) hlt hiz_le (hix_eq ▸ hvx) (hiz_eq ▸ hw'z)
        omega
      · have hg := path_len_add_two_le_index_sub_of_disjoint_path hmax hp hlen hq21_p
          (fun y hy => complComp_disjoint_support (hq21_s y hy)) hgt hix_le (hiz_eq ▸ hw'z) (hix_eq ▸ hvx)
        omega
    have hdeg_le := degree_le_three_sigma_sub_one G hG hσ x
    dsimp only [H, σ] at hH_ge hL_ge hdeg_le
    omega
  refine not_complComp_of_path_len_ge_sigma G hG hσ hmax hp hlen hw₀ hA2 ?_ ?_
  · intro x hx
    obtain ⟨_, u, huH, hux⟩ := mem_attachSet.mp hx
    obtain ⟨v, hvH, q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_from G hcl huH
    refine ⟨u, huH, hux, v, hvH, q, hq_path, ?_, hq_supp⟩
    omega
  · intro x hx y hy hxy
    have hx_sub := hdegH_ge2 x hx
    have hy_sub := hdegH_ge2 y hy
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ H).card)
    have hux := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).1
    have huH := (Finset.mem_inter.mp hu).2
    have h_er_pos : 0 < ((G.neighborFinset y ∩ H).erase u).card := by
      have := Finset.card_erase_le (s := G.neighborFinset y ∩ H) (a := u)
      by_cases hum : u ∈ G.neighborFinset y ∩ H
      · rw [Finset.card_erase_of_mem hum]; omega
      · rw [Finset.erase_eq_of_notMem hum]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp h_er_pos
    obtain ⟨hvu, hv_inter⟩ := Finset.mem_erase.mp hv
    have hvy := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hv_inter).1
    have hvH := (Finset.mem_inter.mp hv_inter).2
    obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_path_in_clique_between G hcl huH hvH hvu.symm
    refine ⟨u, huH, v, hvH, hux.symm, hvy.symm, q, hq_path, ?_, hq_supp⟩
    omega

/-! ## Section 3: Unconditional 3-Packing Forcing in Tight Branch 2 (`2 * deg(w) = σ(G)`) -/

/-- **Unconditional 3-Packing Forcing in Tight Branch 2**:
Under the hypotheses of `tight_branch2_four_cover_card_le` (regardless of whether `N(w)` is a clique
or not), there exists a vertex `z ∈ L₃(w)` outside `E^+(w) ∪ E^+(y) ∪ E^+(x) ∪ E^+(a)`.
Consequently `dist(w, z) = 3` and `z` is at odd distance `≥ 3` from each of `w, y, x, a`
(witnessing a 3-packing `{w, a, z}` since `dist(w, a) = 3`). -/
theorem exists_three_packing_of_tight_branch2 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hw_nbrs : ∀ z : α, G.Adj w z → z ∈ p.support)
    (hw_all : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length = L → w ∉ q'.support)
    (hdw : 2 ≤ G.degree w)
    (ha_deg : secondSmallestDegree G ≤ G.degree a)
    (hb_deg : secondSmallestDegree G ≤ G.degree b)
    (h2d : 2 * G.degree w = secondSmallestDegree G)
    {q : G.Walk w a} (hq : q.length = G.dist w a) :
    let y := q.getVert 1
    let x := q.getVert 2
    let U := posEvenDist G w ∪ posEvenDist G y ∪ posEvenDist G x ∪ posEvenDist G a
    ∃ z : α, z ∉ U ∧
      G.dist w z = 3 ∧
      3 ≤ G.dist y z ∧ ¬ Even (G.dist y z) ∧
      3 ≤ G.dist x z ∧ ¬ Even (G.dist x z) ∧
      3 ≤ G.dist a z ∧ ¬ Even (G.dist a z) := by
  classical
  let σ := secondSmallestDegree G
  let k := G.degree w
  let y := q.getVert 1
  let x := q.getVert 2
  let U := posEvenDist G w ∪ posEvenDist G y ∪ posEvenDist G x ∪ posEvenDist G a
  let M₁ := pathNbrPreds G p w
  let M₂ := pathNbrSuccs G p w
  obtain ⟨hM₁_card, hM₂_card, hM_disj, hM_eq_E, hM₁_ind, hM₂_ind, hda, _, ha_nM₂, _⟩ :=
    tight_branch2_layer_structure G h hσ hmax hp hlen hw hw_nbrs hw_all ha_deg hb_deg h2d
  obtain ⟨hx_M₁, hU_le2, hU_noncl⟩ :=
    tight_branch2_four_cover_card_le G h hσ hmax hp hlen hw hw_nbrs hw_all hdw ha_deg hb_deg h2d hq
  obtain ⟨_, _, h7sig⟩ :=
    longestPath_length_ge_seven_halves_sigma_of_two_mul_deg_eq_sigma
      G h hσ hmax hp hlen hw hw_nbrs hw_all hdw ha_deg hb_deg h2d
  have hq_len : q.length = 3 := hq.trans hda
  have hwy : G.Adj w y := by
    have := q.adj_getVert_succ (i := 0) (by omega)
    simpa [Walk.getVert_zero] using this
  have hyx : G.Adj y x := q.adj_getVert_succ (i := 1) (by omega)
  have hxa : G.Adj x a := by
    have := q.adj_getVert_succ (i := 2) (by omega)
    have hq3 : q.getVert 3 = a := by rw [← hq_len, Walk.getVert_length]
    simpa [hq3] using this
  have hex_nmem : ∃ z : α, z ∉ U := by
    by_cases hnoncl : ∃ y' ∈ G.neighborFinset w, y' ≠ y ∧ ¬ G.Adj y y'
    · have hU_le := hU_noncl hnoncl
      have hlt : U.card < Fintype.card α := by dsimp only [U, y, x, σ] at *; omega
      have hne : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by
        have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) U
        rw [Finset.card_univ, Finset.univ_inter] at hs
        have hle := Finset.card_le_univ U
        omega)
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩
    · push Not at hnoncl
      let M := M₁ ∪ M₂
      let L₃ := distLayer G w 3
      have hM_card : M.card = 2 * k := by
        rw [Finset.card_union_of_disjoint hM_disj, hM₁_card, hM₂_card]
        dsimp only [k]; omega
      have hM_dist2 : ∀ u ∈ M, G.dist w u = 2 ∧ ∃ y' ∈ G.neighborFinset w, G.Adj y' u := by
        intro u hu
        have hu_Ew : u ∈ posEvenDist G w := by dsimp only [M] at hu; rw [← hM_eq_E]; exact hu
        obtain ⟨hu_ne, hu_ev⟩ := mem_posEvenDist.mp hu_Ew
        have hex_nbr : ∃ y' ∈ G.neighborFinset w, G.Adj y' u := by
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu1
            have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            have hi_adj : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
            have hi_pos : 1 ≤ i := by
              by_contra h0; have hi0 : i = 0 := by omega
              rw [hi0, Walk.getVert_zero] at hi_adj
              exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hi_adj
            have ha := p.adj_getVert_succ (i := i - 1) (by omega)
            rw [show i - 1 + 1 = i by omega] at ha
            exact ⟨p.getVert i, (G.mem_neighborFinset w _).mpr hi_adj, ha.symm⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu2
            have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            have hi_adj : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
            have hi_lt : i < p.length := by
              by_contra hge
              have hiL : i = p.length := by omega
              rw [hiL, Walk.getVert_length] at hi_adj
              exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hi_adj
            exact ⟨p.getVert i, (G.mem_neighborFinset w _).mpr hi_adj, p.adj_getVert_succ hi_lt⟩
        obtain ⟨y', hy', hy'u⟩ := hex_nbr
        have hwy' := (G.mem_neighborFinset w y').mp hy'
        have hd_le2 : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy' (Walk.cons hy'u .nil))
        have hd_pos : 0 < G.dist w u := h.pos_dist_of_ne hu_ne.symm
        rcases hu_ev with ⟨m, hm⟩
        exact ⟨by omega, y', hy', hy'u⟩
      have hecc3 : ∀ v : α, G.dist w v ≤ 3 := by
        intro v
        by_contra hgt
        obtain ⟨qv, hqv⟩ := h.exists_walk_length_eq_dist w v
        have hqv4 : 4 ≤ qv.length := by omega
        let z₄ := qv.getVert 4
        have hd4 : G.dist w z₄ = 4 := (dist_getVert_eq_of_shortest h qv hqv hqv4).1
        have hz₄_ne : z₄ ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd4; omega
        have hz₄_M : z₄ ∈ M := by
          dsimp only [M]; rw [hM_eq_E]
          exact mem_posEvenDist.mpr ⟨hz₄_ne, hd4 ▸ ⟨2, rfl⟩⟩
        have hz₄_2 := (hM_dist2 z₄ hz₄_M).1
        omega
      have huniv_sub : (Finset.univ : Finset α) ⊆
          insert w (G.neighborFinset w) ∪ (posEvenDist G w ∪ L₃) := by
        intro v _
        by_cases hvw : v = w
        · subst hvw; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · have hd_le := hecc3 v
          have hd_pos : 0 < G.dist w v := h.pos_dist_of_ne (Ne.symm hvw)
          rcases (by omega : G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3) with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
              ((G.mem_neighborFinset w v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1)))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (mem_posEvenDist.mpr ⟨hvw, h2 ▸ ⟨1, rfl⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_distLayer.mpr h3))
      have hL3_ge : 4 * k ≤ L₃.card := by
        have hc := Finset.card_le_card huniv_sub
        rw [Finset.card_univ] at hc
        have h1 := Finset.card_union_le (insert w (G.neighborFinset w)) (posEvenDist G w ∪ L₃)
        have h2 := Finset.card_union_le (posEvenDist G w) L₃
        have h3 := Finset.card_insert_le w (G.neighborFinset w)
        rw [G.card_neighborFinset_eq_degree, ← hM_eq_E, hM_card] at *
        dsimp only [k, σ] at h2d h7sig ⊢
        omega
      have hM_disj_L3 : Disjoint M L₃ := by
        rw [Finset.disjoint_left]
        intro u huM hu3
        have := (hM_dist2 u huM).1
        have := mem_distLayer.mp hu3
        omega
      have hEw_disj_L3 : Disjoint (posEvenDist G w) L₃ := hM_eq_E ▸ hM_disj_L3
      let Sy := G.neighborFinset y ∩ M
      let Tx := G.neighborFinset x ∩ M₂
      have hSy_diff_sub : M \ Sy ⊆ posEvenDist G y \ L₃ := by
        intro u hu
        have huM := (Finset.mem_sdiff.mp hu).1
        have hunSy := (Finset.mem_sdiff.mp hu).2
        have hnu_y : ¬ G.Adj y u := fun hyu => hunSy (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr hyu, huM⟩)
        obtain ⟨hd_u, y', hy', hy'u⟩ := hM_dist2 u huM
        have huy : u ≠ y := fun heq => by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
          rw [← heq] at this; omega
        have hy'y : y' ≠ y := fun heq => hnu_y (heq ▸ hy'u)
        have hyy' := hnoncl y' hy' hy'y
        have hd2 : G.dist y u = 2 := dist_eq_two_of_adj_adj_not_adj' h (Ne.symm huy) hnu_y hyy' hy'u
        exact Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨huy, hd2 ▸ ⟨1, rfl⟩⟩,
          fun hu3 => Finset.disjoint_left.mp hM_disj_L3 huM hu3⟩
      have hEy_L3 : (posEvenDist G y ∩ L₃).card ≤ Sy.card := by
        have hsub : (posEvenDist G y ∩ L₃) ∪ (M \ Sy) ⊆ posEvenDist G y :=
          Finset.union_subset Finset.inter_subset_left
            (hSy_diff_sub.trans (fun _ hz => (Finset.mem_sdiff.mp hz).1))
        have hdisj : Disjoint (posEvenDist G y ∩ L₃) (M \ Sy) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact Finset.disjoint_left.mp hM_disj_L3 (Finset.mem_sdiff.mp hz2).1 (Finset.mem_inter.mp hz1).2
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ y)
        rw [Finset.card_union_of_disjoint hdisj] at hc
        have hsp := Finset.card_sdiff_add_card_inter M Sy
        have hinter : M ∩ Sy = Sy := Finset.inter_eq_right.mpr Finset.inter_subset_right
        rw [hinter, hM_card] at hsp
        omega
      have hx_Sy : x ∈ Sy := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset y x).mpr hyx, Finset.mem_union_left _ hx_M₁⟩
      let Sx_sub := insert w ((Sy.erase x) \ G.neighborFinset x)
      have hSx_sub_Ex : Sx_sub ⊆ posEvenDist G x \ L₃ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with huw | hu'
        · rw [huw]
          have hdx : G.dist w x = 2 := (dist_getVert_eq_of_shortest h q hq (by omega : 2 ≤ q.length)).1
          have hwx_ne : w ≠ x := fun heq => by rw [heq, SimpleGraph.dist_self] at hdx; omega
          have hw_nL3 : w ∉ L₃ := fun hw3 => by
            have := mem_distLayer.mp hw3
            rw [SimpleGraph.dist_self] at this; omega
          exact Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨hwx_ne, by rw [SimpleGraph.dist_comm, hdx]; exact ⟨1, rfl⟩⟩, hw_nL3⟩
        · have hu_er := (Finset.mem_sdiff.mp hu').1
          have hu_nx := (Finset.mem_sdiff.mp hu').2
          obtain ⟨hux, hu_Sy⟩ := Finset.mem_erase.mp hu_er
          obtain ⟨hu_Ny, hu_M⟩ := Finset.mem_inter.mp hu_Sy
          have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp hu_Ny
          have hnxu : ¬ G.Adj x u := fun hxu => hu_nx ((G.mem_neighborFinset x u).mpr hxu)
          have hd2 : G.dist x u = 2 := dist_eq_two_of_adj_adj_not_adj' h (Ne.symm hux) hnxu hyx.symm hyu
          exact Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨hux, hd2 ▸ ⟨1, rfl⟩⟩,
            fun hu3 => Finset.disjoint_left.mp hM_disj_L3 hu_M hu3⟩
      have hw_nSux : w ∉ (Sy.erase x) \ G.neighborFinset x := fun hw_m => by
        have hw_M := (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_m).1).2).2
        have hw_Ew : w ∈ posEvenDist G w := by dsimp only [M] at hw_M; rw [← hM_eq_E]; exact hw_M
        exact (mem_posEvenDist.mp hw_Ew).1 rfl
      have hSux_inter_sub : (Sy.erase x) ∩ G.neighborFinset x ⊆ Tx := by
        intro u hu
        obtain ⟨hu_er, hu_Nx⟩ := Finset.mem_inter.mp hu
        have hux := (Finset.mem_erase.mp hu_er).1
        have hu_M := (Finset.mem_inter.mp (Finset.mem_erase.mp hu_er).2).2
        have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp hu_Nx
        rcases Finset.mem_union.mp hu_M with hu1 | hu2
        · exact absurd hxu (hM₁_ind x hx_M₁ u hu1)
        · exact Finset.mem_inter.mpr ⟨hu_Nx, hu2⟩
      have hEx_L3 : (posEvenDist G x ∩ L₃).card + Sy.card ≤ 2 * k + Tx.card := by
        have hsub : (posEvenDist G x ∩ L₃) ∪ Sx_sub ⊆ posEvenDist G x :=
          Finset.union_subset Finset.inter_subset_left
            (hSx_sub_Ex.trans (fun _ hz => (Finset.mem_sdiff.mp hz).1))
        have hdisj : Disjoint (posEvenDist G x ∩ L₃) Sx_sub := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hSx_sub_Ex hz2)).2 (Finset.mem_inter.mp hz1).2
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ x)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hw_nSux] at hc
        have hsp := Finset.card_sdiff_add_card_inter (Sy.erase x) (G.neighborFinset x)
        have hc_er := Finset.card_erase_add_one hx_Sy
        have hle_tx := Finset.card_le_card hSux_inter_sub
        dsimp only [σ, k] at h2d ⊢; omega
      have hya_ne : y ≠ a := fun heq => by
        have h1 : G.dist w y ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hwy .nil)
        rw [heq, hda] at h1; omega
      have hnya : ¬ G.Adj a y := fun hay => by
        have h3 : G.dist w a ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hay.symm .nil))
        omega
      have hy_nTx : y ∉ Tx := fun hy_m => by
        have hy_M₂ := (Finset.mem_inter.mp hy_m).2
        have := (hM_dist2 y (Finset.mem_union_right _ hy_M₂)).1
        have := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
        omega
      let Sa_sub := insert y Tx
      have hSa_sub_Ea : Sa_sub ⊆ posEvenDist G a \ L₃ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with huy | hu'
        · rw [huy]
          have hy_nL3 : y ∉ L₃ := fun hy3 => by
            have := mem_distLayer.mp hy3
            have := SimpleGraph.dist_eq_one_iff_adj.mpr hwy; omega
          have hd2 := dist_eq_two_of_adj_adj_not_adj' h (Ne.symm hya_ne) hnya hxa.symm hyx.symm
          exact Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨hya_ne, hd2 ▸ ⟨1, rfl⟩⟩, hy_nL3⟩
        · obtain ⟨hu_Nx, hu_M₂⟩ := Finset.mem_inter.mp hu'
          have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp hu_Nx
          have hua : u ≠ a := fun heq => by
            have := (hM_dist2 u (Finset.mem_union_right _ hu_M₂)).1
            rw [heq, hda] at this; omega
          have hnau : ¬ G.Adj a u := ha_nM₂ u hu_M₂
          have hd2 := dist_eq_two_of_adj_adj_not_adj' h (Ne.symm hua) hnau hxa.symm hxu
          exact Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨hua, hd2 ▸ ⟨1, rfl⟩⟩,
            fun hu3 => Finset.disjoint_left.mp hM_disj_L3 (Finset.mem_union_right _ hu_M₂) hu3⟩
      have hEa_L3 : (posEvenDist G a ∩ L₃).card + 1 + Tx.card ≤ 2 * k := by
        have hsub : (posEvenDist G a ∩ L₃) ∪ Sa_sub ⊆ posEvenDist G a :=
          Finset.union_subset Finset.inter_subset_left
            (hSa_sub_Ea.trans (fun _ hz => (Finset.mem_sdiff.mp hz).1))
        have hdisj : Disjoint (posEvenDist G a ∩ L₃) Sa_sub := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hSa_sub_Ea hz2)).2 (Finset.mem_inter.mp hz1).2
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ a)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hy_nTx] at hc
        dsimp only [σ, k] at h2d ⊢; omega
      have hU_inter_lt : (U ∩ L₃).card < L₃.card := by
        have hun : U ∩ L₃ ⊆ (posEvenDist G y ∩ L₃) ∪ (posEvenDist G x ∩ L₃) ∪
            (posEvenDist G a ∩ L₃) := by
          intro z hz
          obtain ⟨hzU, hzL⟩ := Finset.mem_inter.mp hz
          rcases Finset.mem_union.mp hzU with hz1 | hza
          · rcases Finset.mem_union.mp hz1 with hz2 | hzx
            · rcases Finset.mem_union.mp hz2 with hzw | hzy
              · exact False.elim (Finset.disjoint_left.mp hEw_disj_L3 hzw hzL)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzy, hzL⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzx, hzL⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hza, hzL⟩)
        have hc := Finset.card_le_card hun
        have h1 := Finset.card_union_le
          ((posEvenDist G y ∩ L₃) ∪ (posEvenDist G x ∩ L₃)) (posEvenDist G a ∩ L₃)
        have h2 := Finset.card_union_le (posEvenDist G y ∩ L₃) (posEvenDist G x ∩ L₃)
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        have hs := Finset.card_sdiff_add_card_inter L₃ U
        have hc := Finset.inter_comm L₃ U
        rw [hc] at hs; omega : 0 < (L₃ \ U).card)
      exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩
  obtain ⟨z, hz_nU⟩ := hex_nmem
  have hz_nU' : z ∉ posEvenDist G (q.getVert 0) ∪ posEvenDist G (q.getVert 1) ∪
      posEvenDist G (q.getVert 2) ∪ posEvenDist G (q.getVert 3) := by
    rw [Walk.getVert_zero, show q.getVert 3 = a by rw [← hq_len, Walk.getVert_length]]
    exact hz_nU
  have hdist := dist_ge_three_and_odd_of_not_mem_four_even_union h q hq hq_len hz_nU'
  have hz_ne_w : z ≠ w := fun heq => by
    have h0 := (hdist 0).1
    simp only [Fin.val_zero, Walk.getVert_zero] at h0
    rw [heq, SimpleGraph.dist_self] at h0; omega
  have hdwz_le3 : G.dist w z ≤ 3 := by
    by_contra hgt
    obtain ⟨qz, hqz⟩ := h.exists_walk_length_eq_dist w z
    have hqz4 : 4 ≤ qz.length := by omega
    have hz4 := (dist_getVert_eq_of_shortest h qz hqz hqz4).1
    have hq4_M : qz.getVert 4 ∈ M₁ ∪ M₂ := hM_eq_E ▸
      mem_posEvenDist.mpr ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hz4; omega, by rw [hz4]; exact ⟨2, rfl⟩⟩
    have hq4_le2 : G.dist w (qz.getVert 4) ≤ 2 := by
      rcases Finset.mem_union.mp hq4_M with h1 | h2
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h1
        have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hi_adj : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
        have hi_pos : 1 ≤ i := by
          by_contra h0; have hi0 : i = 0 := by omega
          rw [hi0, Walk.getVert_zero] at hi_adj
          exact longestPath_not_adj_start_of_not_mem hmax hp hlen hw hi_adj
        have ha := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at ha
        simpa [← heq] using SimpleGraph.dist_le (Walk.cons hi_adj (Walk.cons ha.symm .nil))
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
        have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hi_adj : G.Adj w (p.getVert i) := (Finset.mem_filter.mp hi).2
        have hi_lt : i < p.length := by
          by_contra hge; have hiL : i = p.length := by omega
          rw [hiL, Walk.getVert_length] at hi_adj
          exact longestPath_not_adj_end_of_not_mem hmax hp hlen hw hi_adj
        simpa [← heq] using SimpleGraph.dist_le
          (Walk.cons hi_adj (Walk.cons (p.adj_getVert_succ hi_lt) .nil))
    omega
  have hwz3 : G.dist w z = 3 := by
    have h0 := (hdist 0).1
    simp only [Fin.val_zero, Walk.getVert_zero] at h0
    omega
  have h1 := hdist 1
  have h2 := hdist 2
  have h3 := hdist 3
  have hq3 : q.getVert 3 = a := by rw [← hq_len, Walk.getVert_length]
  change 3 ≤ G.dist (q.getVert 3) z ∧ ¬ Even (G.dist (q.getVert 3) z) at h3
  rw [hq3] at h3
  exact ⟨z, hz_nU, hwz3, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

end ParityCoverElim

end Wowii189
