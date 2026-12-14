module

public import Wowii189.Defs

/-!
# Universal Diameter Bounds for WOWII Conjecture 189

Proves universal diameter bounds valid across **all** $\sigma(G) \ge 1$ in any nontrivial
connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$:

1. `two_mul_deg_triple_le_sum_even_of_dist_six`: for any isometric $6$-edge path $p_0, \dots, p_6$,
   $$2(\deg p_0 + \deg p_3 + \deg p_6) + 7 \le \sum_{i=1}^6 |E^+(p_i)|.$$
2. `not_dist_six_of_triple_deg_ge`: no isometric $6$-edge path has
   $\deg p_0, \deg p_3, \deg p_6 \ge \sigma(G)$.
3. `diam_le_six`: $\operatorname{diam}(G) \le 6$ unconditionally.
4. `diam_le_five_of_min_deg_ge_sigma`: if $\delta(G) \ge \sigma(G)$, then $\operatorname{diam}(G) \le 5$.
5. `dist_eq_six_endpoint_lt_sigma`: if $\operatorname{dist}_G(u, v) = 6$, then
   $\deg(u) < \sigma(G)$ or $\deg(v) < \sigma(G)$ (so any diametral pair at distance $6$
   contains the unique low-degree vertex).
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DiamBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Isometric Subpath Distance Helpers -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_three {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (i j : ℕ), i ≤ j → j ≤ p.length →
      ∃ (p₁ : G.Walk u (p.getVert i))
        (p₂ : G.Walk (p.getVert i) (p.getVert j))
        (p₃ : G.Walk (p.getVert j) v),
        p₁.length = i ∧ p₂.length = j - i ∧ p₃.length = p.length - j
  | _, _, .nil, 0, 0, _, _ => ⟨.nil, .nil, .nil, rfl, rfl, rfl⟩
  | _, _, .nil, 0, _ + 1, _, hj => by simp at hj
  | _, _, .nil, _ + 1, _, hi, hj => by simp at hj; omega
  | _, _, .cons h q, 0, 0, _, _ =>
      ⟨.nil, .nil, .cons h q, rfl, rfl, rfl⟩
  | _, _, .cons h q, 0, j + 1, _, hj => by
      have hj' : j ≤ q.length := by simpa using hj
      obtain ⟨_, q₂, q₃, -, hq₂, hq₃⟩ := walk_split_three q 0 j (Nat.zero_le j) hj'
      let q₂' : G.Walk _ (q.getVert j) := q₂.copy (Walk.getVert_zero q) rfl
      have hlen2 : (Walk.cons h q₂').length = j + 1 := by
        have hlen_c : (Walk.cons h q₂').length = q₂'.length + 1 := rfl
        have hlen_cp : q₂'.length = q₂.length := Walk.length_copy q₂ _ _
        omega
      exact ⟨.nil, Walk.cons h q₂', q₃, rfl, hlen2, by simpa using hq₃⟩
  | _, _, .cons h q, i + 1, j + 1, hi, hj => by
      have hij : i ≤ j := by omega
      have hj' : j ≤ q.length := by simpa using hj
      obtain ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃⟩ := walk_split_three q i j hij hj'
      exact ⟨Walk.cons h q₁, q₂, q₃, by simp [hq₁], by simpa using hq₂, by simpa using hq₃⟩

omit [Fintype α] [DecidableEq α] in
lemma dist_getVert_eq_sub {G : SimpleGraph α} (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃⟩ := walk_split_three p i j hi hj
  have hd₁ : G.dist u (p.getVert i) ≤ i := by simpa [hp₁] using SimpleGraph.dist_le p₁
  have hd₂ : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    simpa [hp₂] using SimpleGraph.dist_le p₂
  have hd₃ : G.dist (p.getVert j) v ≤ p.length - j := by
    simpa [hp₃] using SimpleGraph.dist_le p₃
  have htri₁ : G.dist u v ≤ G.dist u (p.getVert j) + G.dist (p.getVert j) v := h.dist_triangle
  have htri₂ : G.dist u (p.getVert j) ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    h.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
lemma dist_getVert_abs {G : SimpleGraph α} (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = if i ≤ j then j - i else i - j := by
  by_cases hij : i ≤ j
  · simp [hij, dist_getVert_eq_sub h p hp hij hj]
  · simp only [hij, ↓reduceIte]
    rw [SimpleGraph.dist_comm]
    exact dist_getVert_eq_sub h p hp (by omega) hi

/-! ## Section 2: Arithmetic Lemmas on Distance Profiles of Length 7 -/

private lemma card_filter_ge_two_of_mem {β : Type*} [DecidableEq β]
    {s : Finset β} {i₁ i₂ : β} (hne : i₁ ≠ i₂) (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) :
    2 ≤ s.card := by
  have hsub : ({i₁, i₂} : Finset β) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi₁
    · rw [Finset.mem_singleton.mp hx']; exact hi₂
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact hc

private lemma count_even_of_adj_zero {d : Fin 7 → ℕ}
    (hpos : ∀ i : Fin 7, 1 ≤ d i) (hd0 : d 0 = 1)
    (hstep : ∀ i : Fin 6, d i.castSucc ≤ d i.succ + 1 ∧ d i.succ ≤ d i.castSucc + 1)
    (htri : ∀ i : Fin 7, i.1 ≤ 1 + d i) :
    2 ≤ (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 5 ∧ Even (d i)).card := by
  classical
  let F := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 5 ∧ Even (d i)
  have hmem : ∀ i : Fin 7, 1 ≤ i.1 → i.1 ≤ 5 → Even (d i) → i ∈ F := fun i h1 h5 he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h5, he⟩
  have hs0 := hstep 0; have hs1 := hstep 1; have hs2 := hstep 2
  have hs3 := hstep 3; have hs4 := hstep 4
  have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3
  have hp4 := hpos 4; have hp5 := hpos 5
  have ht3 := htri 3; have ht4 := htri 4; have ht5 := htri 5
  dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs0
  change d 1 ≤ d 2 + 1 ∧ d 2 ≤ d 1 + 1 at hs1
  change d 2 ≤ d 3 + 1 ∧ d 3 ≤ d 2 + 1 at hs2
  change d 3 ≤ d 4 + 1 ∧ d 4 ≤ d 3 + 1 at hs3
  change d 4 ≤ d 5 + 1 ∧ d 5 ≤ d 4 + 1 at hs4
  change 3 ≤ 1 + d 3 at ht3
  change 4 ≤ 1 + d 4 at ht4
  change 5 ≤ 1 + d 5 at ht5
  by_cases h1 : Even (d 1)
  · by_cases h2 : Even (d 2)
    · exact card_filter_ge_two_of_mem (by decide)
        (hmem 1 (by decide) (by decide) h1) (hmem 2 (by decide) (by decide) h2)
    · by_cases h3 : Even (d 3)
      · exact card_filter_ge_two_of_mem (by decide)
          (hmem 1 (by decide) (by decide) h1) (hmem 3 (by decide) (by decide) h3)
      · by_cases h4 : Even (d 4)
        · exact card_filter_ge_two_of_mem (by decide)
            (hmem 1 (by decide) (by decide) h1) (hmem 4 (by decide) (by decide) h4)
        · have ⟨k₁, hk₁⟩ := h1
          have hd1 : d 1 = 2 := by omega
          have hd2_3 : d 2 = 3 := by
            by_cases hd2_1 : d 2 = 1
            · exfalso; apply h3; exact ⟨1, by omega⟩
            · have : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
              omega
          have hd3_3 : d 3 = 3 := by
            have hd3_ne2 : d 3 ≠ 2 := fun hh => h3 ⟨1, by omega⟩
            have hd3_ne4 : d 3 ≠ 4 := fun hh => h3 ⟨2, by omega⟩
            omega
          have hd4_3 : d 4 = 3 := by
            have hd4_ne4 : d 4 ≠ 4 := fun hh => h4 ⟨2, by omega⟩
            omega
          have h5 : Even (d 5) := ⟨2, by omega⟩
          exact card_filter_ge_two_of_mem (by decide)
            (hmem 1 (by decide) (by decide) h1) (hmem 5 (by decide) (by decide) h5)
  · have hd1 : d 1 = 1 := by
      have hd1_ne2 : d 1 ≠ 2 := fun hh => h1 ⟨1, by omega⟩
      omega
    by_cases h2 : Even (d 2)
    · by_cases h3 : Even (d 3)
      · exact card_filter_ge_two_of_mem (by decide)
          (hmem 2 (by decide) (by decide) h2) (hmem 3 (by decide) (by decide) h3)
      · by_cases h4 : Even (d 4)
        · exact card_filter_ge_two_of_mem (by decide)
            (hmem 2 (by decide) (by decide) h2) (hmem 4 (by decide) (by decide) h4)
        · have ⟨k₂, hk₂⟩ := h2
          have hd2 : d 2 = 2 := by omega
          have hd3 : d 3 = 3 := by
            have hd3_ne2 : d 3 ≠ 2 := fun hh => h3 ⟨1, by omega⟩
            omega
          have hd4 : d 4 = 3 := by
            have hd4_ne4 : d 4 ≠ 4 := fun hh => h4 ⟨2, by omega⟩
            omega
          have h5 : Even (d 5) := ⟨2, by omega⟩
          exact card_filter_ge_two_of_mem (by decide)
            (hmem 2 (by decide) (by decide) h2) (hmem 5 (by decide) (by decide) h5)
    · have hd2 : d 2 = 1 := by
        have hd2_ne2 : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
        omega
      have hd3 : d 3 = 2 := by omega
      have hd4 : d 4 = 3 := by omega
      have hd5 : d 5 = 4 := by omega
      exact card_filter_ge_two_of_mem (by decide)
        (hmem 3 (by decide) (by decide) ⟨1, by omega⟩)
        (hmem 5 (by decide) (by decide) ⟨2, by omega⟩)

private lemma count_even_of_adj_three {d : Fin 7 → ℕ}
    (hpos : ∀ i : Fin 7, 1 ≤ d i) (hd3 : d 3 = 1)
    (hstep : ∀ i : Fin 6, d i.castSucc ≤ d i.succ + 1 ∧ d i.succ ≤ d i.castSucc + 1)
    (htri : ∀ i j : Fin 7, (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ d i + d j) :
    2 ≤ (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ Even (d i)).card := by
  classical
  let F := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ Even (d i)
  have hmem : ∀ i : Fin 7, 1 ≤ i.1 → Even (d i) → i ∈ F := fun i h1 he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, he⟩
  have hs1 := hstep 1; have hs2 := hstep 2
  have hs3 := hstep 3; have hs4 := hstep 4; have hs5 := hstep 5
  have hp1 := hpos 1; have hp2 := hpos 2
  have hp4 := hpos 4; have hp5 := hpos 5; have hp6 := hpos 6
  have ht36 := htri 3 6
  have ht14 := htri 1 4; have ht15 := htri 1 5; have ht16 := htri 1 6
  change d 1 ≤ d 2 + 1 ∧ d 2 ≤ d 1 + 1 at hs1
  change d 2 ≤ d 3 + 1 ∧ d 3 ≤ d 2 + 1 at hs2
  change d 3 ≤ d 4 + 1 ∧ d 4 ≤ d 3 + 1 at hs3
  change d 4 ≤ d 5 + 1 ∧ d 5 ≤ d 4 + 1 at hs4
  change d 5 ≤ d 6 + 1 ∧ d 6 ≤ d 5 + 1 at hs5
  change 3 ≤ d 3 + d 6 at ht36
  change 3 ≤ d 1 + d 4 at ht14
  change 4 ≤ d 1 + d 5 at ht15
  change 5 ≤ d 1 + d 6 at ht16
  have hright : ∃ i₂ : Fin 7, 4 ≤ i₂.1 ∧ Even (d i₂) := by
    by_cases h4 : Even (d 4)
    · exact ⟨4, by decide, h4⟩
    · have hd4 : d 4 = 1 := by
        have hd4_ne2 : d 4 ≠ 2 := fun hh => h4 ⟨1, by omega⟩
        omega
      by_cases h5 : Even (d 5)
      · exact ⟨5, by decide, h5⟩
      · have hd5 : d 5 = 1 := by
          have hd5_ne2 : d 5 ≠ 2 := fun hh => h5 ⟨1, by omega⟩
          omega
        exact ⟨6, by decide, ⟨1, by omega⟩⟩
  obtain ⟨i₂, hi₂_ge, hi₂_ev⟩ := hright
  by_cases h1 : Even (d 1)
  · have hne : (1 : Fin 7) ≠ i₂ := fun heq => by subst heq; simp at hi₂_ge
    exact card_filter_ge_two_of_mem hne (hmem 1 (by decide) h1) (hmem i₂ (by omega) hi₂_ev)
  · by_cases h2 : Even (d 2)
    · have hne : (2 : Fin 7) ≠ i₂ := fun heq => by subst heq; simp at hi₂_ge
      exact card_filter_ge_two_of_mem hne (hmem 2 (by decide) h2) (hmem i₂ (by omega) hi₂_ev)
    · have hd2 : d 2 = 1 := by
        have hd2_ne2 : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
        omega
      have hd1 : d 1 = 1 := by
        have hd1_ne2 : d 1 ≠ 2 := fun hh => h1 ⟨1, by omega⟩
        omega
      have hd4 : d 4 = 2 := by omega
      have hd5 : d 5 = 3 := by omega
      have hd6 : d 6 = 4 := by omega
      exact card_filter_ge_two_of_mem (by decide)
        (hmem 4 (by decide) ⟨1, by omega⟩) (hmem 6 (by decide) ⟨2, by omega⟩)

private lemma count_even_drop3_of_adj {d : Fin 7 → ℕ}
    (hpos : ∀ i : Fin 7, 1 ≤ d i)
    (hstep : ∀ i : Fin 6, d i.castSucc ≤ d i.succ + 1 ∧ d i.succ ≤ d i.castSucc + 1)
    (htri : ∀ i j : Fin 7, (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ d i + d j)
    (htri2 : ∀ i j : Fin 7, d i ≤ (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) + d j) :
    (if d 0 = 1 then 1 else 0) + (if d 4 = 1 then 1 else 0) + (if d 6 = 1 then 1 else 0) ≤
      (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3 ∧ Even (d i)).card := by
  classical
  let F := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3 ∧ Even (d i)
  have hmem : ∀ i : Fin 7, 1 ≤ i.1 → i.1 ≤ 3 → Even (d i) → i ∈ F := fun i h1 h3 he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h3, he⟩
  have hge1 : ∀ i : Fin 7, 1 ≤ i.1 → i.1 ≤ 3 → Even (d i) → 1 ≤ F.card := fun i h1 h3 he =>
    Finset.card_pos.mpr ⟨i, hmem i h1 h3 he⟩
  have hs0 := hstep 0; have hs1 := hstep 1; have hs2 := hstep 2; have hs3 := hstep 3
  have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3
  have ht03 := htri 0 3; have ht04 := htri 0 4; have ht06 := htri 0 6
  have ht14 := htri 1 4; have ht16 := htri 1 6; have ht26 := htri 2 6; have ht36 := htri 3 6
  have h2_36 := htri2 3 6
  dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs0
  change d 1 ≤ d 2 + 1 ∧ d 2 ≤ d 1 + 1 at hs1
  change d 2 ≤ d 3 + 1 ∧ d 3 ≤ d 2 + 1 at hs2
  change d 3 ≤ d 4 + 1 ∧ d 4 ≤ d 3 + 1 at hs3
  change 3 ≤ d 0 + d 3 at ht03
  change 4 ≤ d 0 + d 4 at ht04
  change 6 ≤ d 0 + d 6 at ht06
  change 3 ≤ d 1 + d 4 at ht14
  change 5 ≤ d 1 + d 6 at ht16
  change 4 ≤ d 2 + d 6 at ht26
  change 3 ≤ d 3 + d 6 at ht36
  change d 3 ≤ 3 + d 6 at h2_36
  by_cases h0 : d 0 = 1
  · have h4ne : d 4 ≠ 1 := by omega
    have h6ne : d 6 ≠ 1 := by omega
    simp only [h0, ↓reduceIte, h4ne, h6ne, add_zero]
    by_cases h1 : Even (d 1)
    · exact hge1 1 (by decide) (by decide) h1
    · by_cases h2 : Even (d 2)
      · exact hge1 2 (by decide) (by decide) h2
      · have hd1 : d 1 = 1 := by
          have : d 1 ≠ 2 := fun hh => h1 ⟨1, by omega⟩
          omega
        have hd2 : d 2 = 1 := by
          have : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
          omega
        have hd3 : d 3 = 2 := by omega
        exact hge1 3 (by decide) (by decide) ⟨1, by omega⟩
  · by_cases h4 : d 4 = 1
    · by_cases h6 : d 6 = 1
      · simp only [h0, ↓reduceIte, h4, h6, zero_add]
        have hd3 : d 3 = 2 := by omega
        have hd2 : d 2 = 3 := by omega
        have hd1 : d 1 = 4 := by omega
        exact card_filter_ge_two_of_mem (by decide)
          (hmem 1 (by decide) (by decide) ⟨2, by omega⟩)
          (hmem 3 (by decide) (by decide) ⟨1, by omega⟩)
      · simp only [h0, ↓reduceIte, h4, h6, zero_add, add_zero]
        by_cases h3 : Even (d 3)
        · exact hge1 3 (by decide) (by decide) h3
        · by_cases h2 : Even (d 2)
          · exact hge1 2 (by decide) (by decide) h2
          · have hd3 : d 3 = 1 := by
              have : d 3 ≠ 2 := fun hh => h3 ⟨1, by omega⟩
              omega
            have hd2 : d 2 = 1 := by
              have : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
              omega
            have hd1 : d 1 = 2 := by omega
            exact hge1 1 (by decide) (by decide) ⟨1, by omega⟩
    · by_cases h6 : d 6 = 1
      · simp only [h0, ↓reduceIte, h4, h6, zero_add]
        by_cases h3 : Even (d 3)
        · exact hge1 3 (by decide) (by decide) h3
        · by_cases h2 : Even (d 2)
          · exact hge1 2 (by decide) (by decide) h2
          · have hd3 : d 3 = 3 := by
              have hn2 : d 3 ≠ 2 := fun hh => h3 ⟨1, by omega⟩
              have hn4 : d 3 ≠ 4 := fun hh => h3 ⟨2, by omega⟩
              omega
            have hd2 : d 2 = 3 := by
              have hn2 : d 2 ≠ 2 := fun hh => h2 ⟨1, by omega⟩
              have hn4 : d 2 ≠ 4 := fun hh => h2 ⟨2, by omega⟩
              omega
            have hd1 : d 1 = 4 := by omega
            exact hge1 1 (by decide) (by decide) ⟨2, by omega⟩
      · simp only [h0, ↓reduceIte, h4, h6, add_zero, Nat.zero_le]

/-! ## Section 3: Isometric $6$-Path Inequalities and Diameter Theorems -/

omit [Fintype α] [DecidableEq α] in
private lemma fin7_inj_of_isometric {G : SimpleGraph α} (q : Fin 7 → α)
    (hdist : ∀ i j : Fin 7,
      G.dist (q i) (q j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) :
    Function.Injective q := by
  intro i j heq
  have hd : G.dist (q i) (q j) = 0 := by rw [heq, SimpleGraph.dist_self]
  rw [hdist i j] at hd
  ext
  by_cases hij : i.1 ≤ j.1
  · simp only [hij, ↓reduceIte] at hd; omega
  · simp only [hij, ↓reduceIte] at hd; omega

private lemma ite_eq_ite_of_iff {P Q : Prop} [d₁ : Decidable P] [d₂ : Decidable Q]
    (h : P ↔ Q) (a b : ℕ) :
    (@ite ℕ P d₁ a b) = (@ite ℕ Q d₂ a b) := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

private lemma p7_lhs_eval (f : Fin 7 → ℕ)
    (hf : ∀ j : Fin 7, f j = 2 * (
      (if (if (0 : Fin 7).1 ≤ j.1 then j.1 - (0 : Fin 7).1 else (0 : Fin 7).1 - j.1) = 1
        then 1 else 0) +
      (if (if (3 : Fin 7).1 ≤ j.1 then j.1 - (3 : Fin 7).1 else (3 : Fin 7).1 - j.1) = 1
        then 1 else 0) +
      (if (if (6 : Fin 7).1 ≤ j.1 then j.1 - (6 : Fin 7).1 else (6 : Fin 7).1 - j.1) = 1
        then 1 else 0))) :
    (∑ j : Fin 7, f j) = 8 := by
  simp_rw [hf]
  decide

private lemma p7_rhs_eval (f : Fin 7 → Fin 7 → ℕ) (I : Finset (Fin 7))
    (hI : ∀ i : Fin 7, i ∈ I ↔ 1 ≤ i.1)
    (hf : ∀ j i : Fin 7, f j i =
      if j ≠ i ∧ Even (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) then 1 else 0) :
    (∑ j : Fin 7, ∑ i ∈ I, f j i) = 15 := by
  have hI_eq : I = Finset.univ.filter (fun i : Fin 7 => 1 ≤ i.1) := by
    ext i; simp [hI]
  rw [hI_eq]
  simp_rw [hf]
  decide

private lemma p7_drop3_lhs_eval (f : Fin 7 → ℕ)
    (hf : ∀ j : Fin 7, f j =
      (if (if (0 : Fin 7).1 ≤ j.1 then j.1 - (0 : Fin 7).1 else (0 : Fin 7).1 - j.1) = 1
        then 1 else 0) +
      (if (if (4 : Fin 7).1 ≤ j.1 then j.1 - (4 : Fin 7).1 else (4 : Fin 7).1 - j.1) = 1
        then 1 else 0) +
      (if (if (6 : Fin 7).1 ≤ j.1 then j.1 - (6 : Fin 7).1 else (6 : Fin 7).1 - j.1) = 1
        then 1 else 0)) :
    (∑ j : Fin 7, f j) = 4 := by
  simp_rw [hf]
  decide

private lemma p7_drop3_rhs_eval (f : Fin 7 → Fin 7 → ℕ) (I : Finset (Fin 7))
    (hI : ∀ i : Fin 7, i ∈ I ↔ 1 ≤ i.1 ∧ i.1 ≤ 3)
    (hf : ∀ j i : Fin 7, f j i =
      if j ≠ i ∧ Even (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) then 1 else 0) :
    (∑ j : Fin 7, ∑ i ∈ I, f j i) = 7 := by
  have hI_eq : I = Finset.univ.filter (fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3) := by
    ext i; simp [hI]
  rw [hI_eq]
  simp_rw [hf]
  decide

private theorem two_mul_deg_triple_le_sum_even_of_isometric [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (q : Fin 7 → α)
    (hadj : ∀ i : Fin 6, G.Adj (q i.castSucc) (q i.succ))
    (hdist : ∀ i j : Fin 7,
      G.dist (q i) (q j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) :
    2 * (G.degree (q 0) + G.degree (q 3) + G.degree (q 6)) + 7 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ i.1),
        (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card := by
  classical
  let P7 : Finset α := Finset.univ.image q
  let I16 : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1
  have hq_inj := fin7_inj_of_isometric q hdist
  have hdeg_sum : ∀ a : Fin 7, G.degree (q a) =
      ∑ w : α, if G.Adj (q a) w then 1 else 0 := by
    intro a
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      ← Finset.sum_filter (fun w : α => G.Adj (q a) w) (fun _ => 1)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [G.mem_neighborFinset]
  have hev_sum : ∀ i : Fin 7,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card =
        ∑ w : α, if w ≠ q i ∧ Even (G.dist (q i) w) then 1 else 0 := by
    intro i
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let lhs : α → ℕ := fun w =>
    2 * ((if G.Adj (q 0) w then 1 else 0) + (if G.Adj (q 3) w then 1 else 0) +
      (if G.Adj (q 6) w then 1 else 0))
  let rhs : α → ℕ := fun w =>
    ∑ i ∈ I16, if w ≠ q i ∧ Even (G.dist (q i) w) then 1 else 0
  have hL_eq : 2 * (G.degree (q 0) + G.degree (q 3) + G.degree (q 6)) = ∑ w : α, lhs w := by
    rw [hdeg_sum 0, hdeg_sum 3, hdeg_sum 6, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
  have hR_eq : ∑ i ∈ I16,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card =
      ∑ w : α, rhs w := by
    simp_rw [hev_sum]
    exact Finset.sum_comm
  rw [hL_eq, hR_eq, ← Finset.sum_sdiff (Finset.subset_univ P7),
    ← Finset.sum_sdiff (Finset.subset_univ P7)]
  have hP7_lhs : ∑ w ∈ P7, lhs w = 8 := by
    rw [Finset.sum_image (fun i _ j _ hij => hq_inj hij)]
    have hsim : ∀ a j : Fin 7,
        G.Adj (q a) (q j) ↔ (if a.1 ≤ j.1 then j.1 - a.1 else a.1 - j.1) = 1 := by
      intro a j
      rw [← SimpleGraph.dist_eq_one_iff_adj, hdist a j]
    exact p7_lhs_eval (fun j => lhs (q j)) fun j => by
      dsimp only [lhs]
      rw [ite_eq_ite_of_iff (hsim 0 j) 1 0, ite_eq_ite_of_iff (hsim 3 j) 1 0,
        ite_eq_ite_of_iff (hsim 6 j) 1 0]
  have hP7_rhs : ∑ w ∈ P7, rhs w = 15 := by
    rw [Finset.sum_image (fun i _ j _ hij => hq_inj hij)]
    have hsim : ∀ j i : Fin 7,
        (q j ≠ q i ∧ Even (G.dist (q i) (q j))) ↔
          (j ≠ i ∧ Even (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1)) := by
      intro j i
      rw [hq_inj.ne_iff, hdist i j]
    exact p7_rhs_eval (fun j i => if q j ≠ q i ∧ Even (G.dist (q i) (q j)) then 1 else 0) I16
      (fun i => by simp [I16])
      fun j i => ite_eq_ite_of_iff (hsim j i) 1 0
  have hcomp_le : ∑ w ∈ Finset.univ \ P7, lhs w ≤ ∑ w ∈ Finset.univ \ P7, rhs w := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_not : ∀ i : Fin 7, w ≠ q i := fun i heq =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    let d : Fin 7 → ℕ := fun i => G.dist (q i) w
    have hpos : ∀ i : Fin 7, 1 ≤ d i := fun i => h.pos_dist_of_ne (hw_not i).symm
    have hstep : ∀ i : Fin 6, d i.castSucc ≤ d i.succ + 1 ∧ d i.succ ≤ d i.castSucc + 1 := by
      intro i
      have h1 : G.dist (q i.castSucc) (q i.succ) ≤ 1 := SimpleGraph.dist_le (Walk.cons (hadj i) .nil)
      have h2 : G.dist (q i.succ) (q i.castSucc) ≤ 1 :=
        SimpleGraph.dist_le (Walk.cons (hadj i).symm .nil)
      have ht1 : G.dist (q i.castSucc) w ≤ G.dist (q i.castSucc) (q i.succ) + G.dist (q i.succ) w :=
        h.dist_triangle
      have ht2 : G.dist (q i.succ) w ≤ G.dist (q i.succ) (q i.castSucc) + G.dist (q i.castSucc) w :=
        h.dist_triangle
      dsimp only [d]
      omega
    have htri : ∀ i j : Fin 7,
        (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ d i + d j := by
      intro i j
      rw [← hdist i j]
      have ht : G.dist (q i) (q j) ≤ G.dist (q i) w + G.dist w (q j) := h.dist_triangle
      have hcomm : G.dist w (q j) = G.dist (q j) w := SimpleGraph.dist_comm
      dsimp only [d]
      omega
    have hrhs_ge : (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ Even (d i)).card ≤ rhs w := by
      dsimp only [rhs, I16]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h1 : 1 ≤ i.1 <;> by_cases hev : Even (d i) <;> simp [h1, hev, hw_not i, d]
    by_cases ha0 : G.Adj (q 0) w
    · have hd0 : d 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha0
      have hn3 : ¬ G.Adj (q 3) w := by
        intro ha3
        have hd3 : d 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha3
        have ht := htri 0 3
        change 3 ≤ d 0 + d 3 at ht
        omega
      have hn6 : ¬ G.Adj (q 6) w := by
        intro ha6
        have hd6 : d 6 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha6
        have ht := htri 0 6
        change 6 ≤ d 0 + d 6 at ht
        omega
      have hlhs : lhs w = 2 := by simp [lhs, ha0, hn3, hn6]
      have hcnt := count_even_of_adj_zero hpos hd0 hstep (fun i => by
        have ht := htri 0 i
        change (if (0 : Fin 7).1 ≤ i.1 then i.1 - (0 : Fin 7).1 else (0 : Fin 7).1 - i.1) ≤
          d 0 + d i at ht
        have hi0 : (0 : Fin 7).1 = 0 := rfl
        rw [hi0] at ht
        have hle0 : 0 ≤ i.1 := Nat.zero_le i.1
        simp only [hle0, ↓reduceIte, Nat.sub_zero] at ht
        omega)
      have hsub15 : (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 5 ∧ Even (d i)).card ≤
          (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ Even (d i)).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.1, hi.2.2⟩
      omega
    · by_cases ha3 : G.Adj (q 3) w
      · have hd3 : d 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha3
        have hn6 : ¬ G.Adj (q 6) w := by
          intro ha6
          have hd6 : d 6 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha6
          have ht := htri 3 6
          change 3 ≤ d 3 + d 6 at ht
          omega
        have hlhs : lhs w = 2 := by simp [lhs, ha0, ha3, hn6]
        have hcnt := count_even_of_adj_three hpos hd3 hstep htri
        omega
      · by_cases ha6 : G.Adj (q 6) w
        · have hlhs : lhs w = 2 := by simp [lhs, ha0, ha3, ha6]
          let d' : Fin 7 → ℕ := fun i => d ⟨6 - i.1, by omega⟩
          have hd'0 : d' 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha6
          have hpos' : ∀ i : Fin 7, 1 ≤ d' i := fun i => hpos _
          have hstep' : ∀ i : Fin 6, d' i.castSucc ≤ d' i.succ + 1 ∧ d' i.succ ≤ d' i.castSucc + 1 := by
            intro i
            let j : Fin 6 := ⟨5 - i.1, by omega⟩
            have hsj := hstep j
            have h1 : (⟨6 - i.castSucc.1, by omega⟩ : Fin 7) = j.succ := by
              ext; simp [j]; omega
            have h2 : (⟨6 - i.succ.1, by omega⟩ : Fin 7) = j.castSucc := by
              ext; simp [j]
            dsimp only [d']
            rw [h1, h2]
            exact ⟨hsj.2, hsj.1⟩
          have htri' : ∀ i : Fin 7, i.1 ≤ 1 + d' i := by
            intro i
            have ht := htri ⟨6 - i.1, by omega⟩ 6
            have hd6 : d 6 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha6
            have hle6 : 6 - i.1 ≤ (6 : Fin 7).1 := by change 6 - i.1 ≤ 6; omega
            dsimp only [d']
            simp only [hle6, ↓reduceIte] at ht
            change 6 - (6 - i.1) ≤ d ⟨6 - i.1, by omega⟩ + d 6 at ht
            have hi6 : i.1 ≤ 6 := Nat.le_of_lt_succ i.isLt
            omega
          have hcnt' := count_even_of_adj_zero hpos' hd'0 hstep' htri'
          have hmap :
              (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 5 ∧ Even (d' i)).card ≤
                (Finset.univ.filter fun j : Fin 7 => 1 ≤ j.1 ∧ Even (d j)).card := by
            refine Finset.card_le_card_of_injOn (fun i => ⟨6 - i.1, by omega⟩) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨by omega, hi.2.2⟩
            · intro i₁ hi₁ i₂ hi₂ heq
              simp only [Fin.ext_iff] at heq
              ext
              omega
          omega
        · have hlhs : lhs w = 0 := by simp [lhs, ha0, ha3, ha6]
          omega
  rw [hP7_lhs, hP7_rhs]
  omega

/-- Along any shortest walk `p` of length `6`,
$$2(\deg(p_0) + \deg(p_3) + \deg(p_6)) + 7 \le \sum_{i=1}^6 |E^+(p_i)|.$$ -/
theorem two_mul_deg_triple_le_sum_even_of_dist_six [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) (hlen : p.length = 6) :
    2 * (G.degree (p.getVert 0) + G.degree (p.getVert 3) + G.degree (p.getVert 6)) + 7 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ i.1),
        (Finset.univ.filter fun w : α => w ≠ p.getVert i.1 ∧ Even (G.dist (p.getVert i.1) w)).card := by
  have hp6 : 6 ≤ p.length := by omega
  exact two_mul_deg_triple_le_sum_even_of_isometric G h (fun i => p.getVert i.1)
    (fun i => by
      have hi6 : i.1 < 6 := i.isLt
      exact p.adj_getVert_succ (i := i.1) (by omega))
    (fun i j => dist_getVert_abs h p hp (by omega) (by omega))

private lemma not_isometric_six_of_triple_deg_ge [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (q : Fin 7 → α)
    (hadj : ∀ i : Fin 6, G.Adj (q i.castSucc) (q i.succ))
    (hdist : ∀ i j : Fin 7,
      G.dist (q i) (q j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1)
    (hd0 : secondSmallestDegree G ≤ G.degree (q 0))
    (hd3 : secondSmallestDegree G ≤ G.degree (q 3))
    (hd6 : secondSmallestDegree G ≤ G.degree (q 6)) : False := by
  classical
  let σ := secondSmallestDegree G
  let I16 : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1
  have hI16_card : I16.card = 6 := by decide
  have hineq := two_mul_deg_triple_le_sum_even_of_isometric G h q hadj hdist
  have hsum_ub : ∑ i ∈ I16,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card ≤ 6 * σ := by
    calc ∑ i ∈ I16, (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card
        ≤ ∑ _i ∈ I16, σ := Finset.sum_le_sum fun i _ => card_pos_even_dist_le_sigma G hσ (q i)
      _ = I16.card * σ := Finset.sum_const σ
      _ = 6 * σ := by rw [hI16_card]
  dsimp only [I16] at hsum_ub
  dsimp only [σ] at hd0 hd3 hd6 hsum_ub
  omega

/-- No shortest walk of length `6` in a connected WOWII 189 graph can have all three of
`p_0`, `p_3`, `p_6` of degree at least `σ(G)`. -/
theorem not_dist_six_of_triple_deg_ge [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) (hlen : p.length = 6)
    (hd0 : secondSmallestDegree G ≤ G.degree (p.getVert 0))
    (hd3 : secondSmallestDegree G ≤ G.degree (p.getVert 3))
    (hd6 : secondSmallestDegree G ≤ G.degree (p.getVert 6)) : False := by
  have hp6 : 6 ≤ p.length := by omega
  exact not_isometric_six_of_triple_deg_ge G h hσ (fun i => p.getVert i.1)
    (fun i => by
      have hi6 : i.1 < 6 := i.isLt
      exact p.adj_getVert_succ (i := i.1) (by omega))
    (fun i j => dist_getVert_abs h p hp (by omega) (by omega))
    hd0 hd3 hd6

private theorem deg_drop3_le_sum_even_of_isometric [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (q : Fin 7 → α)
    (hadj : ∀ i : Fin 6, G.Adj (q i.castSucc) (q i.succ))
    (hdist : ∀ i j : Fin 7,
      G.dist (q i) (q j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) :
    G.degree (q 0) + G.degree (q 4) + G.degree (q 6) + 3 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3),
        (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card := by
  classical
  let P7 : Finset α := Finset.univ.image q
  let I13 : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3
  have hq_inj := fin7_inj_of_isometric q hdist
  have hdeg_sum : ∀ a : Fin 7, G.degree (q a) =
      ∑ w : α, if G.Adj (q a) w then 1 else 0 := by
    intro a
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      ← Finset.sum_filter (fun w : α => G.Adj (q a) w) (fun _ => 1)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [G.mem_neighborFinset]
  have hev_sum : ∀ i : Fin 7,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card =
        ∑ w : α, if w ≠ q i ∧ Even (G.dist (q i) w) then 1 else 0 := by
    intro i
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let lhs : α → ℕ := fun w =>
    (if G.Adj (q 0) w then 1 else 0) + (if G.Adj (q 4) w then 1 else 0) +
      (if G.Adj (q 6) w then 1 else 0)
  let rhs : α → ℕ := fun w =>
    ∑ i ∈ I13, if w ≠ q i ∧ Even (G.dist (q i) w) then 1 else 0
  have hL_eq : G.degree (q 0) + G.degree (q 4) + G.degree (q 6) = ∑ w : α, lhs w := by
    rw [hdeg_sum 0, hdeg_sum 4, hdeg_sum 6, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hR_eq : ∑ i ∈ I13,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card =
      ∑ w : α, rhs w := by
    simp_rw [hev_sum]
    exact Finset.sum_comm
  rw [hL_eq, hR_eq, ← Finset.sum_sdiff (Finset.subset_univ P7),
    ← Finset.sum_sdiff (Finset.subset_univ P7)]
  have hP7_lhs : ∑ w ∈ P7, lhs w = 4 := by
    rw [Finset.sum_image (fun i _ j _ hij => hq_inj hij)]
    have hsim : ∀ a j : Fin 7,
        G.Adj (q a) (q j) ↔ (if a.1 ≤ j.1 then j.1 - a.1 else a.1 - j.1) = 1 := by
      intro a j
      rw [← SimpleGraph.dist_eq_one_iff_adj, hdist a j]
    exact p7_drop3_lhs_eval (fun j => lhs (q j)) fun j => by
      dsimp only [lhs]
      rw [ite_eq_ite_of_iff (hsim 0 j) 1 0, ite_eq_ite_of_iff (hsim 4 j) 1 0,
        ite_eq_ite_of_iff (hsim 6 j) 1 0]
  have hP7_rhs : ∑ w ∈ P7, rhs w = 7 := by
    rw [Finset.sum_image (fun i _ j _ hij => hq_inj hij)]
    have hsim : ∀ j i : Fin 7,
        (q j ≠ q i ∧ Even (G.dist (q i) (q j))) ↔
          (j ≠ i ∧ Even (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1)) := by
      intro j i
      rw [hq_inj.ne_iff, hdist i j]
    exact p7_drop3_rhs_eval (fun j i => if q j ≠ q i ∧ Even (G.dist (q i) (q j)) then 1 else 0) I13
      (fun i => by simp [I13])
      fun j i => ite_eq_ite_of_iff (hsim j i) 1 0
  have hcomp_le : ∑ w ∈ Finset.univ \ P7, lhs w ≤ ∑ w ∈ Finset.univ \ P7, rhs w := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_not : ∀ i : Fin 7, w ≠ q i := fun i heq =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    let d : Fin 7 → ℕ := fun i => G.dist (q i) w
    have hpos : ∀ i : Fin 7, 1 ≤ d i := fun i => h.pos_dist_of_ne (hw_not i).symm
    have hstep : ∀ i : Fin 6, d i.castSucc ≤ d i.succ + 1 ∧ d i.succ ≤ d i.castSucc + 1 := by
      intro i
      have h1 : G.dist (q i.castSucc) (q i.succ) ≤ 1 := SimpleGraph.dist_le (Walk.cons (hadj i) .nil)
      have h2 : G.dist (q i.succ) (q i.castSucc) ≤ 1 :=
        SimpleGraph.dist_le (Walk.cons (hadj i).symm .nil)
      have ht1 : G.dist (q i.castSucc) w ≤ G.dist (q i.castSucc) (q i.succ) + G.dist (q i.succ) w :=
        h.dist_triangle
      have ht2 : G.dist (q i.succ) w ≤ G.dist (q i.succ) (q i.castSucc) + G.dist (q i.castSucc) w :=
        h.dist_triangle
      dsimp only [d]
      omega
    have htri : ∀ i j : Fin 7,
        (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ d i + d j := by
      intro i j
      rw [← hdist i j]
      have ht : G.dist (q i) (q j) ≤ G.dist (q i) w + G.dist w (q j) := h.dist_triangle
      have hcomm : G.dist w (q j) = G.dist (q j) w := SimpleGraph.dist_comm
      dsimp only [d]
      omega
    have htri2 : ∀ i j : Fin 7,
        d i ≤ (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) + d j := by
      intro i j
      rw [← hdist i j]
      exact h.dist_triangle
    have hrhs_ge :
        (Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3 ∧ Even (d i)).card ≤ rhs w := by
      dsimp only [rhs, I13]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h13 : 1 ≤ i.1 ∧ i.1 ≤ 3 <;> by_cases hev : Even (d i) <;>
        simp [h13, hev, hw_not i, d]
    have hcnt := count_even_drop3_of_adj hpos hstep htri htri2
    have hadj_eq : ∀ a : Fin 7, (G.Adj (q a) w ↔ d a = 1) := fun a =>
      SimpleGraph.dist_eq_one_iff_adj.symm
    have hlhs_eq : lhs w = (if d 0 = 1 then 1 else 0) + (if d 4 = 1 then 1 else 0) +
        (if d 6 = 1 then 1 else 0) := by
      simp [lhs, hadj_eq]
    omega
  rw [hP7_lhs, hP7_rhs]
  omega

/-- **Universal Diameter Bound**: Every nontrivial connected finite simple graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ has $\operatorname{diam}(G) \le 6$. -/
theorem diam_le_six [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) :
    ∀ u v : α, G.dist u v ≤ 6 := by
  classical
  intro u v
  by_contra hlt
  have hge7 : 7 ≤ G.dist u v := by omega
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp7 : 7 ≤ p.length := by omega
  let σ := secondSmallestDegree G
  let qA : Fin 7 → α := fun i => p.getVert i.1
  let qB : Fin 7 → α := fun i => p.getVert (1 + i.1)
  have hqA_adj : ∀ i : Fin 6, G.Adj (qA i.castSucc) (qA i.succ) := fun i => by
    have hi6 : i.1 < 6 := i.isLt
    exact p.adj_getVert_succ (i := i.1) (by omega)
  have hqB_adj : ∀ i : Fin 6, G.Adj (qB i.castSucc) (qB i.succ) := fun i => by
    have hi6 : i.1 < 6 := i.isLt
    dsimp only [qB]
    rw [show (i.succ).1 = i.1 + 1 from rfl, show 1 + (i.1 + 1) = (1 + i.1) + 1 by omega]
    exact p.adj_getVert_succ (i := 1 + i.1) (by omega)
  have hqA_dist : ∀ i j : Fin 7,
      G.dist (qA i) (qA j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1 := fun i j =>
    dist_getVert_abs h p hp (by omega) (by omega)
  have hqB_dist : ∀ i j : Fin 7,
      G.dist (qB i) (qB j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1 := by
    intro i j
    dsimp only [qB]
    rw [dist_getVert_abs h p hp (by omega) (by omega)]
    by_cases hij : i.1 ≤ j.1 <;> simp [hij] <;> omega
  have hp_inj : ∀ a b : ℕ, a ≤ 7 → b ≤ 7 → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb heq
    have hd : G.dist (p.getVert a) (p.getVert b) = 0 := by rw [heq, SimpleGraph.dist_self]
    rw [dist_getVert_abs h p hp (by omega) (by omega)] at hd
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte] at hd; omega
    · simp only [hab, ↓reduceIte] at hd; omega
  by_cases hA : σ ≤ G.degree (qA 0) ∧ σ ≤ G.degree (qA 3) ∧ σ ≤ G.degree (qA 6)
  · exact not_isometric_six_of_triple_deg_ge G h hσ qA hqA_adj hqA_dist hA.1 hA.2.1 hA.2.2
  · have hexA : ∃ x ∈ ({qA 0, qA 3, qA 6} : Finset α), G.degree x < σ := by
      by_cases h0 : σ ≤ G.degree (qA 0)
      · by_cases h3 : σ ≤ G.degree (qA 3)
        · exact ⟨qA 6, by simp, by omega⟩
        · exact ⟨qA 3, by simp, by omega⟩
      · exact ⟨qA 0, by simp, by omega⟩
    obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := hexA
    have hdisj : Disjoint ({qA 0, qA 3, qA 6} : Finset α) ({qB 0, qB 3, qB 6} : Finset α) := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      simp only [Finset.mem_insert, Finset.mem_singleton, qA, qB] at hyA hyB
      rcases hyA with rfl | rfl | rfl <;> rcases hyB with hB | hB | hB
      all_goals
        have := hp_inj _ _ (by omega) (by omega) hB
        omega
    have hx₀_not_B : x₀ ∉ ({qB 0, qB 3, qB 6} : Finset α) :=
      Finset.disjoint_left.mp hdisj hx₀_mem
    have hdeg_B : ∀ y ∈ ({qB 0, qB 3, qB 6} : Finset α), σ ≤ G.degree y := by
      intro y hy
      by_contra hlt_y
      have hyx₀ : y ≠ x₀ := fun heq => hx₀_not_B (heq ▸ hy)
      have hsub : ({x₀, y} : Finset α) ⊆ Finset.univ.filter fun z => G.degree z < σ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_lt⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt_y⟩
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hyx₀.symm] at hc
      omega
    exact not_isometric_six_of_triple_deg_ge G h hσ qB hqB_adj hqB_dist
      (hdeg_B (qB 0) (by simp)) (hdeg_B (qB 3) (by simp)) (hdeg_B (qB 6) (by simp))

/-- If $\delta(G) \ge \sigma(G)$, then $\operatorname{diam}(G) \le 5$. -/
theorem diam_le_five_of_min_deg_ge_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hmin : ∀ v : α, secondSmallestDegree G ≤ G.degree v) :
    ∀ u v : α, G.dist u v ≤ 5 := by
  intro u v
  by_contra hlt
  have hge6 : 6 ≤ G.dist u v := by omega
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp6 : 6 ≤ p.length := by omega
  let q : Fin 7 → α := fun i => p.getVert i.1
  exact not_isometric_six_of_triple_deg_ge G h hσ q
    (fun i => by
      have hi6 : i.1 < 6 := i.isLt
      exact p.adj_getVert_succ (i := i.1) (by omega))
    (fun i j => dist_getVert_abs h p hp (by omega) (by omega))
    (hmin (q 0)) (hmin (q 3)) (hmin (q 6))

/-- Every pair of vertices at distance `6` in a connected WOWII 189 graph has at least one
endpoint of degree strictly less than `σ(G)`. -/
theorem dist_eq_six_endpoint_lt_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {u v : α} (hd6 : G.dist u v = 6) :
    G.degree u < secondSmallestDegree G ∨ G.degree v < secondSmallestDegree G := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hdu, hdv⟩ := hboth
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hlen : p.length = 6 := hp.trans hd6
  have hp6 : 6 ≤ p.length := by omega
  let q : Fin 7 → α := fun i => p.getVert i.1
  have hq0 : q 0 = u := Walk.getVert_zero p
  have hq6 : q 6 = v := by
    have h6 : (6 : ℕ) = p.length := hlen.symm
    change p.getVert 6 = v
    rw [h6, Walk.getVert_length]
  have hq_adj : ∀ i : Fin 6, G.Adj (q i.castSucc) (q i.succ) := fun i => by
    have hi6 : i.1 < 6 := i.isLt
    exact p.adj_getVert_succ (i := i.1) (by omega)
  have hq_dist : ∀ i j : Fin 7,
      G.dist (q i) (q j) = if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1 := fun i j =>
    dist_getVert_abs h p hp (by omega) (by omega)
  have hlt3 : G.degree (q 3) < secondSmallestDegree G := by
    by_contra h3
    exact not_isometric_six_of_triple_deg_ge G h hσ q hq_adj hq_dist
      (hq0 ▸ hdu) (Nat.le_of_not_lt h3) (hq6 ▸ hdv)
  have hne34 : q 4 ≠ q 3 := by
    intro heq
    have hd : G.dist (q 4) (q 3) = 0 := by rw [heq, SimpleGraph.dist_self]
    rw [hq_dist 4 3] at hd
    simp at hd
  have h4 : secondSmallestDegree G ≤ G.degree (q 4) := by
    by_contra hlt4
    have hsub : ({q 3, q 4} : Finset α) ⊆
        Finset.univ.filter fun z => G.degree z < secondSmallestDegree G := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt3⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt4⟩
    have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
    rw [Finset.card_pair hne34.symm] at hc
    omega
  have hineq := deg_drop3_le_sum_even_of_isometric G h q hq_adj hq_dist
  let I13 : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => 1 ≤ i.1 ∧ i.1 ≤ 3
  have hI13_card : I13.card = 3 := by decide
  have hsum_ub : ∑ i ∈ I13,
      (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card ≤
        3 * secondSmallestDegree G := by
    calc ∑ i ∈ I13, (Finset.univ.filter fun w : α => w ≠ q i ∧ Even (G.dist (q i) w)).card
        ≤ ∑ _i ∈ I13, secondSmallestDegree G :=
          Finset.sum_le_sum fun i _ => card_pos_even_dist_le_sigma G hσ (q i)
      _ = I13.card * secondSmallestDegree G := Finset.sum_const _
      _ = 3 * secondSmallestDegree G := by rw [hI13_card]
  have hdu0 : secondSmallestDegree G ≤ G.degree (q 0) := hq0 ▸ hdu
  have hdv6 : secondSmallestDegree G ≤ G.degree (q 6) := hq6 ▸ hdv
  dsimp only [I13] at hsum_ub
  omega

end DiamBound

end Wowii189
