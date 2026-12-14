module

public import Wowii189.ComponentBounds
public import Wowii189.OrderBound
public import Wowii189.OrderTwoSigmaAddThree
public import Wowii189.Scattering
public import Wowii189.TightOutside

/-!
# Degree-2 Order Bounds and $\sigma(G) = 4$ Low-Degree Vertex Elimination

Proves universal and $\sigma \le 6$ order bounds in the presence of a degree-2 vertex,
together with complete elimination of degree-2 vertices and singleton complements at $\sigma(G) = 4$:

1. `card_le_two_sigma_add_three_of_deg_two_nbr_subset`: for all $\sigma$, if $N(w) = \{x, y\}$ and
   $N(x) \setminus \{w, y\} \subseteq N(y) \setminus \{w, x\}$, then $|V(G)| \le 2\sigma(G) + 3$.
2. `card_le_two_sigma_add_three_of_deg_two_nonadj_of_sigma_le_six`: for all $2 \le \sigma(G) \le 6$,
   if $N(w) = \{x, y\}$ with $\neg(x \sim y)$, then $|V(G)| \le 2\sigma(G) + 3$.
3. `card_le_eleven_of_sigma_eq_four_of_exists_deg_two`: if $\sigma(G) = 4$ and $\exists w, \deg(w) = 2$,
   then $|V(G)| \le 11$.
4. `conjecture189_of_sigma_eq_four_of_exists_deg_two`: if $\sigma(G) = 4$ and $\exists w, \deg(w) = 2$,
   then $G$ admits a Hamiltonian path.
5. `minDeg_ge_three_of_sigma_eq_four_of_not_traceable` & `not_singleton_compl_of_sigma_eq_four`:
   every non-traceable $2$-connected WOWII 189 graph with $\sigma(G) = 4$ has $\delta(G) \ge 3$ and no
   longest path missing only a single vertex.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section DegTwoOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma degree_ge_sigma_of_lt_unique [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {w : α} (hw : G.degree w < secondSmallestDegree G)
    {v : α} (hv : v ≠ w) : secondSmallestDegree G ≤ G.degree v := by
  classical
  by_contra hlt
  have hlt' : G.degree v < secondSmallestDegree G := Nat.lt_of_not_le hlt
  have hsub : ({w, v} : Finset α) ⊆
      Finset.univ.filter fun u : α => G.degree u < secondSmallestDegree G := by
    intro u hu
    rcases Finset.mem_insert.mp hu with hu_w | hu'
    · rw [hu_w]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    · rw [Finset.mem_singleton.mp hu']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
  have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
  rw [Finset.card_pair hv.symm] at hc
  omega


omit [Fintype α] [DecidableEq α] in
private lemma walk_getVert_adj_succ {G : SimpleGraph α} :
    ∀ {u v : α} (q : G.Walk u v) (k : ℕ), k < q.length → G.Adj (q.getVert k) (q.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons hadj _, 0, _ => by simpa [Walk.getVert_cons] using hadj
  | _, _, .cons _ q', k + 1, hk => by
      have hk' : k < q'.length := by simpa using hk
      simpa [Walk.getVert_cons] using walk_getVert_adj_succ q' k hk'


omit [Fintype α] in
private lemma union_three_three {a b c d : α} :
    ({a, b, c} : Finset α) ∪ {b, c, d} = {a, b, c, d} := by
  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma union_three_two {a b c d : α} :
    ({a, b, c} : Finset α) ∪ {c, d} = {a, b, c, d} := by
  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma union_two_three {a b c d : α} :
    ({a, b} : Finset α) ∪ {b, c, d} = {a, b, c, d} := by
  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma union_two_two {a b c : α} :
    ({a, b} : Finset α) ∪ {b, c} = {a, b, c} := by
  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Universal order bound when a degree-2 vertex `w` with `N(w) = {x, y}` has
`N(x) \ {w, y} ⊆ N(y) \ {w, x}`: `|V(G)| ≤ 2 * σ(G) + 3`. -/
theorem card_le_two_sigma_add_three_of_deg_two_nbr_subset [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hsub : (G.neighborFinset x \ {w, y}) ⊆ (G.neighborFinset y \ {w, x})) :
    Fintype.card α ≤ 2 * secondSmallestDegree G + 3 := by
  classical
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdw_y : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
  let O_w : Finset α := Finset.univ.filter fun v => 3 ≤ G.dist w v ∧ ¬ Even (G.dist w v)
  have hOw_sub : O_w ⊆ posEvenDist G y := by
    intro v hv
    obtain ⟨hd_ge3, hodd⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w v
    cases q with
    | nil =>
        simp only [Walk.length_nil] at hq
        omega
    | @cons _ u _ hwu q' =>
        have hu_mem : u ∈ ({x, y} : Finset α) := by
          rw [← hnbr]
          exact (G.mem_neighborFinset w u).mpr hwu
        have hq'_len : q'.length = G.dist w v - 1 := by
          simp only [Walk.length_cons] at hq
          omega
        have hdw_u : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwu
        have hdu_tri : G.dist w v ≤ G.dist w u + G.dist u v := h.dist_triangle
        have hdu_le : G.dist u v ≤ q'.length := SimpleGraph.dist_le q'
        have hdu_eq : G.dist u v = G.dist w v - 1 := by omega
        have hev_v : Even (G.dist w v - 1) := by
          rw [Nat.even_iff] at hodd ⊢
          omega
        rcases Finset.mem_insert.mp hu_mem with hu_x | hu_y
        · cases q' with
          | nil =>
              simp only [Walk.length_nil] at hq'_len
              omega
          | @cons _ z _ hxz q'' =>
              have hq_len2 : 2 ≤ (Walk.cons hwu (Walk.cons hxz q'')).length := by
                simp only [Walk.length_cons]
                omega
              have hd2 : G.dist w z = 2 := by
                have hgv := dist_getVert_of_shortest hq hq_len2
                simpa [Walk.getVert_cons] using hgv
              have hzw : z ≠ w := by
                intro heq
                rw [heq, SimpleGraph.dist_self] at hd2
                omega
              have hzy : z ≠ y := by
                intro heq
                rw [heq, hdw_y] at hd2
                omega
              have hz_Bx : z ∈ G.neighborFinset x \ {w, y} := by
                rw [hu_x] at hxz
                refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, ?_⟩
                simp [hzw, hzy]
              have hz_By : z ∈ G.neighborFinset y \ {w, x} := hsub hz_Bx
              have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hz_By).1
              have hdy_le : G.dist y v ≤ (Walk.cons hyz q'').length := SimpleGraph.dist_le _
              have hq''_len : (Walk.cons hyz q'').length = G.dist w v - 1 := by
                simp only [Walk.length_cons] at hq'_len ⊢
                exact hq'_len
              have hdy_tri : G.dist w v ≤ G.dist w y + G.dist y v := h.dist_triangle
              have hdy_eq : G.dist y v = G.dist w v - 1 := by omega
              have hvy : v ≠ y := by
                intro heq
                rw [heq, hdw_y] at hd_ge3
                omega
              exact mem_posEvenDist.mpr ⟨hvy, hdy_eq ▸ hev_v⟩
        · have rfl_u : u = y := Finset.mem_singleton.mp hu_y
          rw [rfl_u] at hdu_eq
          have hvy : v ≠ y := by
            intro heq
            rw [heq, hdw_y] at hd_ge3
            omega
          exact mem_posEvenDist.mpr ⟨hvy, hdu_eq ▸ hev_v⟩
  have hcover : (Finset.univ : Finset α) ⊆
      ({w, x, y} : Finset α) ∪ (posEvenDist G w ∪ posEvenDist G y) := by
    intro v _
    by_cases hv3 : v ∈ ({w, x, y} : Finset α)
    · exact Finset.mem_union_left _ hv3
    · refine Finset.mem_union_right _ ?_
      have hvw : v ≠ w := fun heq => hv3 (by simp [heq])
      have hvx : v ≠ x := fun heq => hv3 (by simp [heq])
      have hvy : v ≠ y := fun heq => hv3 (by simp [heq])
      have hnw : ¬ G.Adj w v := by
        intro hadj
        have hv_mem : v ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hadj
        rcases Finset.mem_insert.mp hv_mem with rfl | hmem
        · exact hvx rfl
        · exact hvy (Finset.mem_singleton.mp hmem)
      have hpos : 0 < G.dist w v := h.pos_dist_of_ne hvw.symm
      have hne1 : G.dist w v ≠ 1 := by
        simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnw
      have hge2 : 2 ≤ G.dist w v := by omega
      by_cases hev : Even (G.dist w v)
      · exact Finset.mem_union_left _ (mem_posEvenDist.mpr ⟨hvw, hev⟩)
      · have hge3 : 3 ≤ G.dist w v := by
          rcases eq_or_lt_of_le hge2 with hd2 | hgt2
          · exact absurd (hd2 ▸ ⟨1, rfl⟩) hev
          · exact hgt2
        exact Finset.mem_union_right _ (hOw_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3, hev⟩))
  have hc_univ := Finset.card_le_card hcover
  have hc_3 : ({w, x, y} : Finset α).card ≤ 3 := by
    calc
      ({w, x, y} : Finset α).card ≤ 1 + ({x, y} : Finset α).card := by
        have := Finset.card_insert_le w ({x, y} : Finset α)
        omega
      _ = 3 := by rw [Finset.card_pair hxy]
  have hc_Ew := card_posEvenDist_le_sigma G hσ w
  have hc_Ey := card_posEvenDist_le_sigma G hσ y
  have hc_u1 := Finset.card_union_le ({w, x, y} : Finset α) (posEvenDist G w ∪ posEvenDist G y)
  have hc_u2 := Finset.card_union_le (posEvenDist G w) (posEvenDist G y)
  rw [Finset.card_univ] at hc_univ
  omega

private lemma mem_secondNeighbors_of_dist_three_via_x
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {w x y u : α} (hnbr : G.neighborFinset w = {x, y})
    {q : G.Walk w u} (hq : q.length = 3) (hd3 : G.dist w u = 3)
    (hx_eq : q.getVert 1 = x) :
    u ∈ secondNeighbors G x := by
  have hux : u ≠ x := by
    intro heq
    have : G.dist w x ≤ 1 := by
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hwx |>.le
    rw [heq] at hd3
    omega
  have hnadj : ¬ G.Adj x u := by
    intro hadj
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
    have hle : G.dist w u ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hadj .nil))
    omega
  cases q with
  | nil => simp at hq
  | @cons _ v₁ _ hwv₁ q₁ =>
      cases q₁ with
      | nil => simp at hq
      | @cons _ v₂ _ hv₁v₂ q₂ =>
          cases q₂ with
          | nil => simp at hq
          | @cons _ v₃ _ hv₂v₃ q₃ =>
              cases q₃ with
              | nil =>
                  have hv₁ : v₁ = x := by simpa [Walk.getVert_cons] using hx_eq
                  rw [hv₁] at hv₁v₂
                  exact mem_secondNeighbors.mpr ⟨hux, hnadj, v₂, hv₁v₂, hv₂v₃⟩
              | cons _ _ => simp at hq

private lemma dist_two_split_of_neighborFinset_pair
    {G : SimpleGraph α} [DecidableRel G.Adj] (h : G.Connected)
    {w x y z : α} (_hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hdist : G.dist w z = 2) :
    z ∈ (G.neighborFinset x \ {w, y}) ∪ (G.neighborFinset y \ {w, x}) := by
  have hzw : z ≠ w := by
    intro heq; rw [heq, SimpleGraph.dist_self] at hdist; omega
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hzx : z ≠ x := by
    intro heq; rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hdist; omega
  have hzy : z ≠ y := by
    intro heq; rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hdist; omega
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w z
  rw [hdist] at hq
  cases q with
  | nil => simp at hq
  | @cons _ v₁ _ hwv₁ q₁ =>
      cases q₁ with
      | nil => simp at hq
      | @cons _ v₂ _ hv₁v₂ q₂ =>
          cases q₂ with
          | nil =>
              have hv₁_mem : v₁ ∈ ({x, y} : Finset α) := by
                rw [← hnbr]; exact (G.mem_neighborFinset w v₁).mpr hwv₁
              rcases Finset.mem_insert.mp hv₁_mem with hv₁_x | hv₁_y
              · rw [hv₁_x] at hv₁v₂
                refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
                · exact (G.mem_neighborFinset x z).mpr hv₁v₂
                · simp [hzw, hzy]
              · have rfl_v₁ : v₁ = y := Finset.mem_singleton.mp hv₁_y
                rw [rfl_v₁] at hv₁v₂
                refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
                · exact (G.mem_neighborFinset y z).mpr hv₁v₂
                · simp [hzw, hzx]
          | cons _ _ => simp at hq

/-- For `2 ≤ σ(G) ≤ 6`, a degree-2 vertex `w` with non-adjacent neighbors forces `|V(G)| ≤ 2σ(G) + 3`. -/
theorem card_le_two_sigma_add_three_of_deg_two_nonadj_of_sigma_le_six [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : 2 ≤ secondSmallestDegree G) (hσ6 : secondSmallestDegree G ≤ 6)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y})
    (hnadj : ¬ G.Adj x y) :
    Fintype.card α ≤ 2 * secondSmallestDegree G + 3 := by
  classical
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  by_cases hσ2_eq : secondSmallestDegree G = 2
  · have h3 := card_le_three_sigma_add_one_of_exists_degree_two G h hσ hσ2 ⟨w, hdeg_w⟩
    omega
  have hσ3 : 3 ≤ secondSmallestDegree G := by omega
  by_contra hlt_card
  have hcard_ge : 2 * secondSmallestDegree G + 4 ≤ Fintype.card α := by omega
  have hdeg_ge_σ : ∀ v : α, v ≠ w → secondSmallestDegree G ≤ G.degree v :=
    fun v hv => degree_ge_sigma_of_lt_unique G (by omega) hv
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hxw : x ≠ w := hwx.ne.symm
  have hyw : y ≠ w := hwy.ne.symm
  let Bx : Finset α := G.neighborFinset x \ {w, y}
  let By : Finset α := G.neighborFinset y \ {w, x}
  have hBx_eq : Bx = (G.neighborFinset x).erase w := by
    ext z
    simp only [Bx, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, not_or]
    refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
    rw [heq] at hz
    exact hnadj ((G.mem_neighborFinset x y).mp hz)
  have hBy_eq : By = (G.neighborFinset y).erase w := by
    ext z
    simp only [By, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, not_or]
    refine ⟨fun ⟨hz, hzw, _⟩ => ⟨hzw, hz⟩, fun ⟨hzw, hz⟩ => ⟨hz, hzw, fun heq => ?_⟩⟩
    rw [heq] at hz
    exact hnadj ((G.mem_neighborFinset y x).mp hz).symm
  have hBx_card : secondSmallestDegree G - 1 ≤ Bx.card := by
    rw [hBx_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset x w).mpr hwx.symm),
      G.card_neighborFinset_eq_degree]
    have := hdeg_ge_σ x hxw
    omega
  have hBy_card : secondSmallestDegree G - 1 ≤ By.card := by
    rw [hBy_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset y w).mpr hwy.symm),
      G.card_neighborFinset_eq_degree]
    have := hdeg_ge_σ y hyw
    omega
  have hN2w_eq : Bx ∪ By = secondNeighbors G w := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hzx | hzy
      · rw [hBx_eq] at hzx
        obtain ⟨hzw, hzx_nbr⟩ := Finset.mem_erase.mp hzx
        have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzx_nbr
        have hnwz : ¬ G.Adj w z := by
          intro hadj
          have hz_mem : z ∈ ({x, y} : Finset α) := by
            rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj
          rcases Finset.mem_insert.mp hz_mem with hz_x | hz_y
          · rw [hz_x] at hxz; exact G.loopless.irrefl _ hxz
          · rw [Finset.mem_singleton.mp hz_y] at hxz; exact hnadj hxz
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, x, hwx, hxz⟩
      · rw [hBy_eq] at hzy
        obtain ⟨hzw, hzy_nbr⟩ := Finset.mem_erase.mp hzy
        have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy_nbr
        have hnwz : ¬ G.Adj w z := by
          intro hadj
          have hz_mem : z ∈ ({x, y} : Finset α) := by
            rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hadj
          rcases Finset.mem_insert.mp hz_mem with rfl | hz_y
          · exact hnadj hyz.symm
          · rw [Finset.mem_singleton.mp hz_y] at hyz; exact G.loopless.irrefl _ hyz
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, y, hwy, hyz⟩
    · intro hz
      obtain ⟨hzw, hnwz, u, hwu, huz⟩ := mem_secondNeighbors.mp hz
      have hu_mem : u ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr hwu
      rcases Finset.mem_insert.mp hu_mem with hu_x | hu_y
      · rw [hu_x] at huz; rw [Finset.mem_union, hBx_eq]
        exact Or.inl (Finset.mem_erase.mpr ⟨hzw, (G.mem_neighborFinset x z).mpr huz⟩)
      · rw [Finset.mem_singleton.mp hu_y] at huz
        rw [Finset.mem_union, hBy_eq]
        exact Or.inr (Finset.mem_erase.mpr ⟨hzw, (G.mem_neighborFinset y z).mpr huz⟩)
  have hN2w_le : (Bx ∪ By).card ≤ secondSmallestDegree G := by
    rw [hN2w_eq]
    exact card_secondNeighbors_le_sigma G h hσ w
  have hnot_sub_xy : ¬ (Bx ⊆ By) := fun hsub =>
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy hnbr hsub
    by omega
  have hnot_sub_yx : ¬ (By ⊆ Bx) := fun hsub =>
    have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm hnbr' hsub
    by omega
  obtain ⟨zx, hzx_sdiff⟩ := Finset.not_subset.mp hnot_sub_xy
  obtain ⟨zy, hzy_sdiff⟩ := Finset.not_subset.mp hnot_sub_yx
  have hzx_Bx : zx ∈ Bx := hzx_sdiff.1
  have hzx_nBy : zx ∉ By := hzx_sdiff.2
  have hzy_By : zy ∈ By := hzy_sdiff.1
  have hzy_nBx : zy ∉ Bx := hzy_sdiff.2
  have hBxBy_disj_sdiff : (Bx \ By).card + (Bx ∩ By).card = Bx.card :=
    Finset.card_sdiff_add_card_inter Bx By
  have hByBx_disj_sdiff : (By \ Bx).card + (Bx ∩ By).card = By.card := by
    have hcard := Finset.card_sdiff_add_card_inter By Bx
    rwa [Finset.inter_comm] at hcard
  have hunion_add : (Bx ∪ By).card + (Bx ∩ By).card = Bx.card + By.card :=
    Finset.card_union_add_card_inter Bx By
  have hzx_ge1 : 1 ≤ (Bx \ By).card := Finset.card_pos.mpr ⟨zx, Finset.mem_sdiff.mpr hzx_sdiff⟩
  have hzy_ge1 : 1 ≤ (By \ Bx).card := Finset.card_pos.mpr ⟨zy, Finset.mem_sdiff.mpr hzy_sdiff⟩
  have hsdiff_x_eq1 : (Bx \ By).card = 1 := by omega
  have hsdiff_y_eq1 : (By \ Bx).card = 1 := by omega
  have hinter_eq : (Bx ∩ By).card = secondSmallestDegree G - 2 := by omega
  have hN2w_card_eq : (secondNeighbors G w).card = secondSmallestDegree G := by
    rw [← hN2w_eq]; omega
  have hBx_sdiff_eq : Bx \ By = {zx} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr hzx_sdiff, fun z hz => by
      have h1 : ({z, zx} : Finset α) ⊆ Bx \ By := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hz
        · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_sdiff.mpr hzx_sdiff
      by_contra hne
      have hc := Finset.card_le_card h1
      rw [Finset.card_pair hne] at hc
      omega⟩
  have hBy_sdiff_eq : By \ Bx = {zy} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr hzy_sdiff, fun z hz => by
      have h1 : ({z, zy} : Finset α) ⊆ By \ Bx := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hz
        · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_sdiff.mpr hzy_sdiff
      by_contra hne
      have hc := Finset.card_le_card h1
      rw [Finset.card_pair hne] at hc
      omega⟩
  have hecc : ∀ v : α, G.dist w v ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ hN2w_card_eq
  let U : Finset α := Finset.univ.filter fun v => G.dist w v = 3
  have hcover_U : (Finset.univ : Finset α) ⊆
      ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ U) := by
    intro v _
    have hv3 := hecc v
    have hdist_cases : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
    rcases hdist_cases with h0 | h1 | h2 | h3
    · have hvw : v = w := ((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm
      rw [hvw]; simp
    · have hwv : G.Adj w v := SimpleGraph.dist_eq_one_iff_adj.mp h1
      have hv_mem : v ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hv_mem with rfl | hv_y
      · simp
      · rw [Finset.mem_singleton.mp hv_y]; simp
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_secondNeighbors_of_dist_eq_two h h2))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hc_3 : ({w, x, y} : Finset α).card ≤ 3 := by
    have := Finset.card_insert_le w ({x, y} : Finset α)
    rw [Finset.card_pair hxy] at this
    exact this
  have hU_ge : secondSmallestDegree G + 1 ≤ U.card := by
    have hc := Finset.card_le_card hcover_U
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ U)
    have hu2 := Finset.card_union_le (secondNeighbors G w) U
    rw [Finset.card_univ] at hc
    omega
  have hU_sub : ∀ u ∈ U, u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y := by
    intro u hu
    have hd3 : G.dist w u = 3 := (Finset.mem_filter.mp hu).2
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
    rw [hd3] at hq
    have hlen1 : 1 ≤ q.length := by omega
    have hq_adj : G.Adj w (q.getVert 1) := by simpa using walk_getVert_adj_succ q 0 (by omega)
    have hv1_mem : q.getVert 1 ∈ ({x, y} : Finset α) := by
      rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
    rcases Finset.mem_insert.mp hv1_mem with hv1_x | hv1_y
    · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hq hd3 hv1_x)
    · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
      exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hq hd3
        (Finset.mem_singleton.mp hv1_y))
  let Ux : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
  let Uy : Finset α := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  let Uxy : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  have hU_sum : Ux.card + Uy.card + Uxy.card = U.card := by
    have hdisj1 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu1 hu2 =>
      (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
    have hdisj2 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h1 | h1
      · exact (Finset.mem_filter.mp h1).2.2 h2.2
      · exact (Finset.mem_filter.mp h1).2.1 h2.1
    have hunion : (Ux ∪ Uy) ∪ Uxy = U := by
      ext u
      constructor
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
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩))
        · by_cases hx_b : u ∈ secondNeighbors G x
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩))
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hy_N2x : y ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨hxy.symm, hnadj, w, hwx.symm, hwy⟩
  have hx_N2y : x ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨hxy, fun hadj => hnadj hadj.symm, w, hwy.symm, hwx⟩
  have hy_nU : y ∉ U := by
    intro hyU
    have hd3 := (Finset.mem_filter.mp hyU).2
    have hd1 : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
    omega
  have hx_nU : x ∉ U := by
    intro hxU
    have hd3 := (Finset.mem_filter.mp hxU).2
    have hd1 : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
    omega
  have hUxUxy_pre : Ux.card + Uxy.card + 1 ≤ secondSmallestDegree G := by
    have hdisj : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : insert y (Ux ∪ Uxy) ⊆ secondNeighbors G x := by
      intro z hz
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
    rw [Finset.card_insert_of_notMem hyn, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hUyUxy_pre : Uy.card + Uxy.card + 1 ≤ secondSmallestDegree G := by
    have hdisj : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : insert x (Uy ∪ Uxy) ⊆ secondNeighbors G y := by
      intro z hz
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
    rw [Finset.card_insert_of_notMem hxn, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hUx_ge2 : 2 ≤ Ux.card := by omega
  have hUy_ge2 : 2 ≤ Uy.card := by omega
  have hUx_props : ∀ u ∈ Ux, G.Adj zx u ∧ (∀ b ∈ By, ¬ G.Adj b u) ∧ ∃ v ∈ Uy, G.Adj u v := by
    intro u hu
    obtain ⟨huU, huN2x, hu_nN2y⟩ := Finset.mem_filter.mp hu
    have hd3 := (Finset.mem_filter.mp huU).2
    have hu_nBy : ∀ b ∈ By, ¬ G.Adj b u := by
      intro b hb hadj
      rw [hBy_eq] at hb
      obtain ⟨hbw, hby⟩ := Finset.mem_erase.mp hb
      have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp hby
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
      rw [hBx_eq]
      exact Finset.mem_erase.mpr ⟨hcw, (G.mem_neighborFinset x c).mpr hxc⟩
    have hc_nBy : c ∉ By := fun hcBy => hu_nBy c hcBy hcu
    have hc_sdiff : c ∈ Bx \ By := Finset.mem_sdiff.mpr ⟨hc_Bx, hc_nBy⟩
    rw [hBx_sdiff_eq, Finset.mem_singleton] at hc_sdiff
    have hzx_u : G.Adj zx u := hc_sdiff ▸ hcu
    have hex_Uy : ∃ v ∈ Uy, G.Adj u v := by
      by_contra hno
      push Not at hno
      have hsub_u : G.neighborFinset u ⊆ insert zx ((Ux.erase u) ∪ Uxy) := by
        intro z hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        have hzw : z ≠ w := fun heq => by
          rw [heq] at huz
          have : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm
          omega
        have hzx_w : z ≠ x := fun heq => by
          rw [heq] at huz
          have : G.dist w u ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons huz.symm .nil))
          omega
        have hzy_w : z ≠ y := fun heq => by
          rw [heq] at huz
          have : G.dist w u ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons huz.symm .nil))
          omega
        have hdz_le3 := hecc z
        have hdz_ge2 : 2 ≤ G.dist w z := by
          by_contra hlt2
          have hdz1 : G.dist w z = 1 := by
            have := h.pos_dist_of_ne hzw.symm
            omega
          have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp hdz1
          have hz_mem : z ∈ ({x, y} : Finset α) := by
            rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
          rcases Finset.mem_insert.mp hz_mem with heqx | hz_y
          · exact hzx_w heqx
          · exact hzy_w (Finset.mem_singleton.mp hz_y)
        rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz_gt2
        · have hz_N2 : z ∈ Bx ∪ By := by
            have := mem_secondNeighbors_of_dist_eq_two h hdz2.symm
            rwa [← hN2w_eq] at this
          have hz_nBy : z ∉ By := fun hzBy => hu_nBy z hzBy huz.symm
          have hz_Bx : z ∈ Bx := (Finset.mem_union.mp hz_N2).resolve_right hz_nBy
          have hz_sdiff : z ∈ Bx \ By := Finset.mem_sdiff.mpr ⟨hz_Bx, hz_nBy⟩
          rw [hBx_sdiff_eq, Finset.mem_singleton] at hz_sdiff
          rw [hz_sdiff]; exact Finset.mem_insert_self _ _
        · have hdz3 : G.dist w z = 3 := by omega
          have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdz3⟩
          rcases hU_sub z hzU with hzN2x | hzN2y
          · by_cases hzN2y' : z ∈ secondNeighbors G y
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩⟩))
          · by_cases hzN2x' : z ∈ secondNeighbors G x
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
            · exact absurd huz (hno z (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
      have hdisj : Disjoint (Ux.erase u) Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.2 (Finset.mem_filter.mp h2).2.2
      have hcard_u : G.degree u ≤ 1 + (Ux.card - 1) + Uxy.card := by
        rw [← G.card_neighborFinset_eq_degree]
        calc
          (G.neighborFinset u).card ≤ (insert zx ((Ux.erase u) ∪ Uxy)).card :=
            Finset.card_le_card hsub_u
          _ ≤ 1 + ((Ux.erase u) ∪ Uxy).card := by
            have := Finset.card_insert_le zx ((Ux.erase u) ∪ Uxy); omega
          _ = 1 + ((Ux.erase u).card + Uxy.card) := by
            rw [Finset.card_union_of_disjoint hdisj]
          _ = 1 + (Ux.card - 1) + Uxy.card := by
            rw [Finset.card_erase_of_mem hu]; omega
      have huw : u ≠ w := fun heq => by
        rw [heq, SimpleGraph.dist_self] at hd3; omega
      have hdeg_u := hdeg_ge_σ u huw
      omega
    exact ⟨hzx_u, hu_nBy, hex_Uy⟩
  have hUy_props : ∀ v ∈ Uy, G.Adj zy v ∧ (∀ b ∈ Bx, ¬ G.Adj b v) ∧ ∃ u ∈ Ux, G.Adj v u := by
    intro v hv
    obtain ⟨hvU, hv_nN2x, hvN2y⟩ := Finset.mem_filter.mp hv
    have hd3 := (Finset.mem_filter.mp hvU).2
    have hv_nBx : ∀ b ∈ Bx, ¬ G.Adj b v := by
      intro b hb hadj
      rw [hBx_eq] at hb
      obtain ⟨hbw, hbx⟩ := Finset.mem_erase.mp hb
      have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp hbx
      have hvx : v ≠ x := fun heq => by
        rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hd3; omega
      have hnadv : ¬ G.Adj x v := fun he => by
        have hle : G.dist w v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he .nil))
        omega
      exact hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnadv, b, hxb, hadj⟩)
    obtain ⟨_, _, c, hyc, hcv⟩ := mem_secondNeighbors.mp hvN2y
    have hcw : c ≠ w := fun heq => by
      rw [heq] at hcv
      have hle : G.dist w v ≤ 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcv |>.le
      omega
    have hc_By : c ∈ By := by
      rw [hBy_eq]
      exact Finset.mem_erase.mpr ⟨hcw, (G.mem_neighborFinset y c).mpr hyc⟩
    have hc_nBx : c ∉ Bx := fun hcBx => hv_nBx c hcBx hcv
    have hc_sdiff : c ∈ By \ Bx := Finset.mem_sdiff.mpr ⟨hc_By, hc_nBx⟩
    rw [hBy_sdiff_eq, Finset.mem_singleton] at hc_sdiff
    have hzy_v : G.Adj zy v := hc_sdiff ▸ hcv
    have hex_Ux : ∃ u ∈ Ux, G.Adj v u := by
      by_contra hno
      push Not at hno
      have hsub_v : G.neighborFinset v ⊆ insert zy ((Uy.erase v) ∪ Uxy) := by
        intro z hz
        have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
        have hzw : z ≠ w := fun heq => by
          rw [heq] at hvz
          have : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm
          omega
        have hzx_w : z ≠ x := fun heq => by
          rw [heq] at hvz
          have : G.dist w v ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hvz.symm .nil))
          omega
        have hzy_w : z ≠ y := fun heq => by
          rw [heq] at hvz
          have : G.dist w v ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hvz.symm .nil))
          omega
        have hdz_le3 := hecc z
        have hdz_ge2 : 2 ≤ G.dist w z := by
          by_contra hlt2
          have hdz1 : G.dist w z = 1 := by
            have := h.pos_dist_of_ne hzw.symm
            omega
          have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp hdz1
          have hz_mem : z ∈ ({x, y} : Finset α) := by
            rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
          rcases Finset.mem_insert.mp hz_mem with heqx | hz_y
          · exact hzx_w heqx
          · exact hzy_w (Finset.mem_singleton.mp hz_y)
        rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz_gt2
        · have hz_N2 : z ∈ Bx ∪ By := by
            have := mem_secondNeighbors_of_dist_eq_two h hdz2.symm
            rwa [← hN2w_eq] at this
          have hz_nBx : z ∉ Bx := fun hzBx => hv_nBx z hzBx hvz.symm
          have hz_By : z ∈ By := (Finset.mem_union.mp hz_N2).resolve_left hz_nBx
          have hz_sdiff : z ∈ By \ Bx := Finset.mem_sdiff.mpr ⟨hz_By, hz_nBx⟩
          rw [hBy_sdiff_eq, Finset.mem_singleton] at hz_sdiff
          exact hz_sdiff ▸ Finset.mem_insert_self _ _
        · have hdz3 : G.dist w z = 3 := by omega
          have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdz3⟩
          rcases hU_sub z hzU with hzN2x | hzN2y
          · by_cases hzN2y' : z ∈ secondNeighbors G y
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
            · exact absurd hvz (hno z (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
          · by_cases hzN2x' : z ∈ secondNeighbors G x
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨hvz.ne.symm, Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩⟩))
      have hdisj : Disjoint (Uy.erase v) Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.1 (Finset.mem_filter.mp h2).2.1
      have hcard_v : G.degree v ≤ 1 + (Uy.card - 1) + Uxy.card := by
        rw [← G.card_neighborFinset_eq_degree]
        calc
          (G.neighborFinset v).card ≤ (insert zy ((Uy.erase v) ∪ Uxy)).card :=
            Finset.card_le_card hsub_v
          _ ≤ 1 + ((Uy.erase v) ∪ Uxy).card := by
            have := Finset.card_insert_le zy ((Uy.erase v) ∪ Uxy); omega
          _ = 1 + ((Uy.erase v).card + Uxy.card) := by
            rw [Finset.card_union_of_disjoint hdisj]
          _ = 1 + (Uy.card - 1) + Uxy.card := by
            rw [Finset.card_erase_of_mem hv]; omega
      have hvw : v ≠ w := fun heq => by
        rw [heq, SimpleGraph.dist_self] at hd3; omega
      have hdeg_v := hdeg_ge_σ v hvw
      omega
    exact ⟨hzy_v, hv_nBx, hex_Ux⟩
  have hzx_w_nadj : ¬ G.Adj w zx := by
    have hzx_N2 : zx ∈ secondNeighbors G w := by
      rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
    exact (mem_secondNeighbors.mp hzx_N2).2.1
  have hzy_w_nadj : ¬ G.Adj w zy := by
    have hzy_N2 : zy ∈ secondNeighbors G w := by
      rw [← hN2w_eq]; exact Finset.mem_union_right _ hzy_By
    exact (mem_secondNeighbors.mp hzy_N2).2.1
  have hzx_nbr_x : G.Adj x zx := by
    rw [hBx_eq] at hzx_Bx
    exact (G.mem_neighborFinset x zx).mp (Finset.mem_erase.mp hzx_Bx).2
  have hzy_nbr_y : G.Adj y zy := by
    rw [hBy_eq] at hzy_By
    exact (G.mem_neighborFinset y zy).mp (Finset.mem_erase.mp hzy_By).2
  have hzx_w_ne : zx ≠ w := by
    have hz := hzx_Bx; rw [hBx_eq] at hz; exact (Finset.mem_erase.mp hz).1
  have hzy_w_ne : zy ≠ w := by
    have hz := hzy_By; rw [hBy_eq] at hz; exact (Finset.mem_erase.mp hz).1
  have hzx_y_nadj : ¬ G.Adj y zx := by
    intro hadj
    rw [hBy_eq] at hzx_nBy
    exact hzx_nBy (Finset.mem_erase.mpr ⟨hzx_w_ne, (G.mem_neighborFinset y zx).mpr hadj⟩)
  have hzy_x_nadj : ¬ G.Adj x zy := by
    intro hadj
    rw [hBx_eq] at hzy_nBx
    exact hzy_nBx (Finset.mem_erase.mpr ⟨hzy_w_ne, (G.mem_neighborFinset x zy).mpr hadj⟩)
  have hUy_N2zx : Uy ⊆ secondNeighbors G zx := by
    intro v hv
    obtain ⟨_, hv_nBx, u, hu, hvu⟩ := hUy_props v hv
    have hv_ne : v ≠ zx := fun heq => by
      have h1 : G.dist w v = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hvN2 : zx ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
      have h2 : G.dist w zx = 2 := dist_eq_two_of_mem_secondNeighbors h hvN2
      rw [heq] at h1; omega
    have hzx_v_nadj : ¬ G.Adj zx v := hv_nBx zx hzx_Bx
    have hzx_u : G.Adj zx u := (hUx_props u hu).1
    exact mem_secondNeighbors.mpr ⟨hv_ne, hzx_v_nadj, u, hzx_u, hvu.symm⟩
  have hUx_N2zy : Ux ⊆ secondNeighbors G zy := by
    intro u hu
    obtain ⟨_, hu_nBy, v, hv, huv⟩ := hUx_props u hu
    have hu_ne : u ≠ zy := fun heq => by
      have h1 : G.dist w u = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have huN2 : zy ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_right _ hzy_By
      have h2 : G.dist w zy = 2 := dist_eq_two_of_mem_secondNeighbors h huN2
      rw [heq] at h1; omega
    have hzy_u_nadj : ¬ G.Adj zy u := hu_nBy zy hzy_By
    have hzy_v : G.Adj zy v := (hUy_props v hv).1
    exact mem_secondNeighbors.mpr ⟨hu_ne, hzy_u_nadj, v, hzy_v, huv.symm⟩
  let Cx : Finset α := (Bx ∩ By).filter fun b => G.Adj zx b
  let Cy : Finset α := (Bx ∩ By).filter fun b => G.Adj zy b
  have hw_N2zx : w ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨hzx_w_ne.symm, fun he => hzx_w_nadj he.symm,
      x, hzx_nbr_x.symm, hwx.symm⟩
  have hw_N2zy : w ∈ secondNeighbors G zy :=
    mem_secondNeighbors.mpr ⟨hzy_w_ne.symm, fun he => hzy_w_nadj he.symm,
      y, hzy_nbr_y.symm, hwy.symm⟩
  have hM_sub_zx : ((Bx ∩ By) \ Cx) ⊆ secondNeighbors G zx := by
    intro b hb
    obtain ⟨hbM, hbnCx⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbBx, hbBy⟩ := Finset.mem_inter.mp hbM
    have hne : b ≠ zx := fun heq => hzx_nBy (heq ▸ hbBy)
    have hnadj_b : ¬ G.Adj zx b := fun hadj => hbnCx (Finset.mem_filter.mpr ⟨hbM, hadj⟩)
    rw [hBx_eq] at hbBx
    have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_erase.mp hbBx).2
    exact mem_secondNeighbors.mpr ⟨hne, hnadj_b, x, hzx_nbr_x.symm, hxb⟩
  have hM_sub_zy : ((Bx ∩ By) \ Cy) ⊆ secondNeighbors G zy := by
    intro b hb
    obtain ⟨hbM, hbnCy⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbBx, hbBy⟩ := Finset.mem_inter.mp hbM
    have hne : b ≠ zy := fun heq => hzy_nBx (heq ▸ hbBx)
    have hnadj_b : ¬ G.Adj zy b := fun hadj => hbnCy (Finset.mem_filter.mpr ⟨hbM, hadj⟩)
    rw [hBy_eq] at hbBy
    have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hbBy).2
    exact mem_secondNeighbors.mpr ⟨hne, hnadj_b, y, hzy_nbr_y.symm, hyb⟩
  have hw_nUy : w ∉ Uy := fun hw => by
    have hd3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    rw [SimpleGraph.dist_self] at hd3; omega
  have hw_nUx : w ∉ Ux := fun hw => by
    have hd3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    rw [SimpleGraph.dist_self] at hd3; omega
  have hw_nM : ∀ S : Finset α, S ⊆ Bx ∩ By → w ∉ S := fun S hS hwS => by
    have hwBx := (Finset.mem_inter.mp (hS hwS)).1
    rw [hBx_eq] at hwBx; exact (Finset.mem_erase.mp hwBx).1 rfl
  have hU_disj_M : ∀ T S : Finset α, T ⊆ U → S ⊆ Bx ∩ By → Disjoint T S := by
    intro T S hT hS
    refine Finset.disjoint_left.mpr fun z hzT hzS => ?_
    have h1 : G.dist w z = 3 := (Finset.mem_filter.mp (hT hzT)).2
    have hzN2 : z ∈ secondNeighbors G w := by
      rw [← hN2w_eq]; exact Finset.mem_union_left _ (Finset.mem_inter.mp (hS hzS)).1
    have h2 : G.dist w z = 2 := dist_eq_two_of_mem_secondNeighbors h hzN2
    omega
  have hCx_ne : Cx.Nonempty := by
    by_contra hce
    rw [Finset.not_nonempty_iff_eq_empty] at hce
    have hdisj_w : Disjoint ({w} : Finset α) (Uy ∪ (Bx ∩ By)) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rw [Finset.mem_singleton.mp hz1] at hz2
      rcases Finset.mem_union.mp hz2 with hzUy | hzM
      · exact hw_nUy hzUy
      · exact hw_nM (Bx ∩ By) Finset.Subset.rfl hzM
    have hdisj_UM := hU_disj_M Uy (Bx ∩ By) (Finset.filter_subset _ _) Finset.Subset.rfl
    have hsub : {w} ∪ (Uy ∪ (Bx ∩ By)) ⊆ secondNeighbors G zx := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzw | hz2
      · rw [Finset.mem_singleton.mp hzw]; exact hw_N2zx
      · rcases Finset.mem_union.mp hz2 with hzUy | hzM
        · exact hUy_N2zx hzUy
        · exact hM_sub_zx (Finset.mem_sdiff.mpr ⟨hzM, by rw [hce]; simp⟩)
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ zx)
    rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_UM,
      Finset.card_singleton] at hc
    omega
  have hCy_ne : Cy.Nonempty := by
    by_contra hce
    rw [Finset.not_nonempty_iff_eq_empty] at hce
    have hdisj_w : Disjoint ({w} : Finset α) (Ux ∪ (Bx ∩ By)) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rw [Finset.mem_singleton.mp hz1] at hz2
      rcases Finset.mem_union.mp hz2 with hzUx | hzM
      · exact hw_nUx hzUx
      · exact hw_nM (Bx ∩ By) Finset.Subset.rfl hzM
    have hdisj_UM := hU_disj_M Ux (Bx ∩ By) (Finset.filter_subset _ _) Finset.Subset.rfl
    have hsub : {w} ∪ (Ux ∪ (Bx ∩ By)) ⊆ secondNeighbors G zy := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzw | hz2
      · rw [Finset.mem_singleton.mp hzw]; exact hw_N2zy
      · rcases Finset.mem_union.mp hz2 with hzUx | hzM
        · exact hUx_N2zy hzUx
        · exact hM_sub_zy (Finset.mem_sdiff.mpr ⟨hzM, by rw [hce]; simp⟩)
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ zy)
    rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_UM,
      Finset.card_singleton] at hc
    omega
  obtain ⟨bx, hbx⟩ := hCx_ne
  obtain ⟨hbxM, hzx_bx⟩ := Finset.mem_filter.mp hbx
  have hbxBy := (Finset.mem_inter.mp hbxM).2
  have hbx_y : G.Adj y bx := by
    rw [hBy_eq] at hbxBy
    exact (G.mem_neighborFinset y bx).mp (Finset.mem_erase.mp hbxBy).2
  have hy_ne_zx : y ≠ zx := fun heq => by rw [← heq] at hzx_w_nadj; exact hzx_w_nadj hwy
  have hy_N2zx : y ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨hy_ne_zx, fun he => hzx_y_nadj he.symm, bx, hzx_bx, hbx_y.symm⟩
  have hzx_N2y : zx ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨hy_ne_zx.symm, hzx_y_nadj, bx, hbx_y, hzx_bx.symm⟩
  obtain ⟨by', hby'⟩ := hCy_ne
  obtain ⟨hby'M, hzy_by'⟩ := Finset.mem_filter.mp hby'
  have hby'Bx := (Finset.mem_inter.mp hby'M).1
  have hby'_x : G.Adj x by' := by
    rw [hBx_eq] at hby'Bx
    exact (G.mem_neighborFinset x by').mp (Finset.mem_erase.mp hby'Bx).2
  have hx_ne_zy : x ≠ zy := fun heq => by rw [← heq] at hzy_w_nadj; exact hzy_w_nadj hwx
  have hx_N2zy : x ∈ secondNeighbors G zy :=
    mem_secondNeighbors.mpr ⟨hx_ne_zy, fun he => hzy_x_nadj he.symm, by', hzy_by', hby'_x.symm⟩
  have hzy_N2x : zy ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨hx_ne_zy.symm, hzy_x_nadj, by', hby'_x, hzy_by'.symm⟩
  have hUxUxy_le : Ux.card + Uxy.card ≤ secondSmallestDegree G - 2 := by
    have hdisj1 : Disjoint ({y, zy} : Finset α) (Ux ∪ Uxy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have hd3 := (Finset.mem_filter.mp hzU).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · have hd1 : G.dist w z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
        omega
      · rw [Finset.mem_singleton.mp hz1'] at hd3
        have hzyN2 : zy ∈ secondNeighbors G w := by
          rw [← hN2w_eq]; exact Finset.mem_union_right _ hzy_By
        have hd2 := dist_eq_two_of_mem_secondNeighbors h hzyN2
        omega
    have hdisj2 : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hsub : {y, zy} ∪ (Ux ∪ Uxy) ⊆ secondNeighbors G x := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hy_N2x
        · rw [Finset.mem_singleton.mp hz1']; exact hzy_N2x
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h1).2.1
    have hne_yzy : y ≠ zy := hzy_nbr_y.ne
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ x)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hne_yzy] at hc
    omega
  have hUyUxy_le : Uy.card + Uxy.card ≤ secondSmallestDegree G - 2 := by
    have hdisj1 : Disjoint ({x, zx} : Finset α) (Uy ∪ Uxy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have hd3 := (Finset.mem_filter.mp hzU).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · have hd1 : G.dist w z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
        omega
      · rw [Finset.mem_singleton.mp hz1'] at hd3
        have hzxN2 : zx ∈ secondNeighbors G w := by
          rw [← hN2w_eq]; exact Finset.mem_union_left _ hzx_Bx
        have hd2 := dist_eq_two_of_mem_secondNeighbors h hzxN2
        omega
    have hdisj2 : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : {x, zx} ∪ (Uy ∪ Uxy) ⊆ secondNeighbors G y := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hx_N2y
        · rw [Finset.mem_singleton.mp hz1']; exact hzx_N2y
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.2
        · exact (Finset.mem_filter.mp h1).2.2
    have hne_xzx : x ≠ zx := hzx_nbr_x.ne
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ y)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hne_xzx] at hc
    omega
  have hUy_le_Cx : Uy.card ≤ Cx.card := by
    have hdisj1 : Disjoint ({w, y} : Finset α) (Uy ∪ ((Bx ∩ By) \ Cx)) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hw_nUy h1
        · exact hw_nM _ Finset.sdiff_subset h1
      · have heq : z = y := Finset.mem_singleton.mp hz1'
        rw [heq] at hz2
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hy_nU (Finset.mem_filter.mp h1).1
        · have hyBx := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
          rw [hBx_eq] at hyBx
          exact hnadj ((G.mem_neighborFinset x y).mp (Finset.mem_erase.mp hyBx).2)
    have hdisj2 := hU_disj_M Uy ((Bx ∩ By) \ Cx) (Finset.filter_subset _ _) Finset.sdiff_subset
    have hsub : {w, y} ∪ (Uy ∪ ((Bx ∩ By) \ Cx)) ⊆ secondNeighbors G zx := by
      intro z hz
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
    have hcx_sub : Cx ⊆ Bx ∩ By := Finset.filter_subset _ _
    have hc_sdiff : ((Bx ∩ By) \ Cx).card + Cx.card = (Bx ∩ By).card :=
      Finset.card_sdiff_add_card_eq_card hcx_sub
    omega
  have hUx_le_Cy : Ux.card ≤ Cy.card := by
    have hdisj1 : Disjoint ({w, x} : Finset α) (Ux ∪ ((Bx ∩ By) \ Cy)) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hw_nUx h1
        · exact hw_nM _ Finset.sdiff_subset h1
      · have heq : z = x := Finset.mem_singleton.mp hz1'
        rw [heq] at hz2
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hx_nU (Finset.mem_filter.mp h1).1
        · have hxBy := (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
          rw [hBy_eq] at hxBy
          exact hnadj ((G.mem_neighborFinset y x).mp (Finset.mem_erase.mp hxBy).2).symm
    have hdisj2 := hU_disj_M Ux ((Bx ∩ By) \ Cy) (Finset.filter_subset _ _) Finset.sdiff_subset
    have hsub : {w, x} ∪ (Ux ∪ ((Bx ∩ By) \ Cy)) ⊆ secondNeighbors G zy := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hw_N2zy
        · rw [Finset.mem_singleton.mp hz1']; exact hx_N2zy
      · rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hUx_N2zy h1
        · exact hM_sub_zy h1
    have hc := (Finset.card_le_card hsub).trans (card_secondNeighbors_le_sigma G h hσ zy)
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hwx.ne] at hc
    have hcy_sub : Cy ⊆ Bx ∩ By := Finset.filter_subset _ _
    have hc_sdiff : ((Bx ∩ By) \ Cy).card + Cy.card = (Bx ∩ By).card :=
      Finset.card_sdiff_add_card_eq_card hcy_sub
    omega
  have hUxUy_le : Ux.card + Uy.card ≤ secondSmallestDegree G - 1 := by
    by_cases hinter_ne : (Cx ∩ Cy).Nonempty
    · obtain ⟨b, hb⟩ := hinter_ne
      obtain ⟨hbCx, hbCy⟩ := Finset.mem_inter.mp hb
      obtain ⟨hbM, hzx_b⟩ := Finset.mem_filter.mp hbCx
      have hzy_b := (Finset.mem_filter.mp hbCy).2
      have hbBx := (Finset.mem_inter.mp hbM).1
      have hxb : G.Adj x b := by
        rw [hBx_eq] at hbBx
        exact (G.mem_neighborFinset x b).mp (Finset.mem_erase.mp hbBx).2
      have hbw_nadj : ¬ G.Adj w b := by
        have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
        exact (mem_secondNeighbors.mp hbN2).2.1
      have hbw_ne : w ≠ b := by
        have hz := hbBx; rw [hBx_eq] at hz; exact (Finset.mem_erase.mp hz).1.symm
      have hw_N2b : w ∈ secondNeighbors G b :=
        mem_secondNeighbors.mpr ⟨hbw_ne, fun he => hbw_nadj he.symm,
          x, hxb.symm, hwx.symm⟩
      have hUx_N2b : Ux ⊆ secondNeighbors G b := by
        intro u hu
        obtain ⟨hzx_u, hu_nBy, _⟩ := hUx_props u hu
        have hub : u ≠ b := fun heq => by
          have h1 : G.dist w u = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
          have h2 : G.dist w b = 2 := dist_eq_two_of_mem_secondNeighbors h hbN2
          rw [heq] at h1; omega
        have hnbu : ¬ G.Adj b u := hu_nBy b (Finset.mem_inter.mp hbM).2
        exact mem_secondNeighbors.mpr ⟨hub, hnbu, zx, hzx_b.symm, hzx_u⟩
      have hUy_N2b : Uy ⊆ secondNeighbors G b := by
        intro v hv
        obtain ⟨hzy_v, hv_nBx, _⟩ := hUy_props v hv
        have hvb : v ≠ b := fun heq => by
          have h1 : G.dist w v = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          have hbN2 : b ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hbBx
          have h2 : G.dist w b = 2 := dist_eq_two_of_mem_secondNeighbors h hbN2
          rw [heq] at h1; omega
        have hnbv : ¬ G.Adj b v := hv_nBx b hbBx
        exact mem_secondNeighbors.mpr ⟨hvb, hnbv, zy, hzy_b.symm, hzy_v⟩
      have hdisj_w : Disjoint ({w} : Finset α) (Ux ∪ Uy) := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        rw [Finset.mem_singleton.mp hz1] at hz2
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact hw_nUx h1
        · exact hw_nUy h1
      have hdisj_xy : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      have hsub : {w} ∪ (Ux ∪ Uy) ⊆ secondNeighbors G b := by
        intro z hz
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
      omega
  omega

/-- Auxiliary lemma for Case `(1, 1, 1)` when `σ(G) = 4`, `G.Adj x y`, and `¬ G.Adj b zx`. -/
private lemma sigma_four_deg_two_adj_case_111_aux [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    {w x y zx b zy : α} (hxy : x ≠ y)
    (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (hdeg_ge4 : ∀ v : α, v ≠ w → 4 ≤ G.degree v)
    (hBx_eq : G.neighborFinset x \ {w, y} = {zx, b})
    (hBy_eq : G.neighborFinset y \ {w, x} = {b, zy})
    (hzx_b : zx ≠ b) (hzy_b : b ≠ zy) (hzx_zy : zx ≠ zy)
    (h_or_bzx : ¬ G.Adj b zx ∨ G.Adj b zy)
    (hcard_ge : 12 ≤ Fintype.card α) : False := by
  classical
  let Bx : Finset α := G.neighborFinset x \ {w, y}
  let By : Finset α := G.neighborFinset y \ {w, x}
  let O_w : Finset α := Finset.univ.filter fun v => 3 ≤ G.dist w v ∧ ¬ Even (G.dist w v)
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdw_x : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
  have hdw_y : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
  have hxzx : G.Adj x zx := (G.mem_neighborFinset x zx).mp (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hzx_y : ¬ G.Adj y zx := by
    intro he
    have hmem : zx ∈ G.neighborFinset y \ {w, x} := by
      refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y zx).mpr he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hzxw : zx ≠ w := (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 |> fun h =>
        fun h1 => h (by simp [h1])
      exact ⟨hzxw, hxzx.ne.symm⟩
    rw [hBy_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hzx_b h1
    · exact hzx_zy (Finset.mem_singleton.mp h2)
  have hzy_x : ¬ G.Adj x zy := by
    intro he
    have hmem : zy ∈ G.neighborFinset x \ {w, y} := by
      refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x zy).mpr he, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hzyw : zy ≠ w := (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 |> fun h =>
        fun h1 => h (by simp [h1])
      exact ⟨hzyw, hyzy.ne.symm⟩
    rw [hBx_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hzx_zy h1.symm
    · exact hzy_b (Finset.mem_singleton.mp h2).symm
  have hN2w_sub : ({zx, b, zy} : Finset α) = secondNeighbors G w := by
    ext z
    constructor
    · intro hz
      have hdist2 : G.dist w z ≤ 2 := by
        rcases Finset.mem_insert.mp hz with hzzx | hz'
        · rw [hzzx]; simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxzx .nil))
        · rcases Finset.mem_insert.mp hz' with hzb | hz''
          · rw [hzb]; simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxb .nil))
          · rw [Finset.mem_singleton.mp hz'']
            simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hyzy .nil))
      have hzw : z ≠ w := by
        rcases Finset.mem_insert.mp hz with hz_zx | hz'
        · rw [hz_zx]
          exact fun heq => (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
        · rcases Finset.mem_insert.mp hz' with hz_b | hz''
          · rw [hz_b]
            exact fun heq => (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
          · rw [Finset.mem_singleton.mp hz'']
            exact fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])
      have hzx : z ≠ x := by
        rcases Finset.mem_insert.mp hz with hzzx | hz'
        · rw [hzzx]; exact hxzx.ne.symm
        · rcases Finset.mem_insert.mp hz' with hzb | hz''
          · rw [hzb]; exact hxb.ne.symm
          · rw [Finset.mem_singleton.mp hz'']; exact fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])
      have hzy : z ≠ y := by
        rcases Finset.mem_insert.mp hz with hzzx | hz'
        · rw [hzzx]; exact fun heq => (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
        · rcases Finset.mem_insert.mp hz' with hzb | hz''
          · rw [hzb]; exact hyb.ne.symm
          · rw [Finset.mem_singleton.mp hz'']; exact hyzy.ne.symm
      have hnwz : ¬ G.Adj w z := by
        intro he
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr he
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hzx h1
        · exact hzy (Finset.mem_singleton.mp h2)
      have hpos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
      have hne1 : G.dist w z ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnwz
      have hd2 : G.dist w z = 2 := by omega
      exact mem_secondNeighbors_of_dist_eq_two h hd2
    · intro hz
      have hd2 := dist_eq_two_of_mem_secondNeighbors h hz
      have hm := dist_two_split_of_neighborFinset_pair h hxy hnbr hd2
      rw [hBx_eq, hBy_eq] at hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · rw [Finset.mem_singleton.mp h1']; simp
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · simp
        · rw [Finset.mem_singleton.mp h2']; simp
  have hN2w_card : (secondNeighbors G w).card = 3 := by
    rw [← hN2w_sub]
    have h1 : b ∉ ({zy} : Finset α) := by simp [hzy_b]
    have h2 : zx ∉ ({b, zy} : Finset α) := by simp [hzx_b, hzx_zy]
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hd2_L2 : ∀ z : α, G.dist w z = 2 ↔ z ∈ ({zx, b, zy} : Finset α) := fun z => by
    rw [hN2w_sub]
    exact ⟨fun hd => mem_secondNeighbors_of_dist_eq_two h hd,
      fun hz => dist_eq_two_of_mem_secondNeighbors h hz⟩
  have hcover_w : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (posEvenDist G w ∪ O_w) := by
    intro v _
    by_cases hv3 : v ∈ ({w, x, y} : Finset α)
    · exact Finset.mem_union_left _ hv3
    · refine Finset.mem_union_right _ ?_
      have hvw : v ≠ w := fun he => hv3 (by simp [he])
      have hvx : v ≠ x := fun he => hv3 (by simp [he])
      have hvy : v ≠ y := fun he => hv3 (by simp [he])
      have hnw : ¬ G.Adj w v := by
        intro he
        have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr he
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hvx h1
        · exact hvy (Finset.mem_singleton.mp h2)
      have hpos : 0 < G.dist w v := h.pos_dist_of_ne hvw.symm
      have hne1 : G.dist w v ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnw
      have hge2 : 2 ≤ G.dist w v := by omega
      by_cases hev : Even (G.dist w v)
      · exact Finset.mem_union_left _ (mem_posEvenDist.mpr ⟨hvw, hev⟩)
      · have hge3 : 3 ≤ G.dist w v := by
          rcases eq_or_lt_of_le hge2 with h2 | h3
          · exact absurd (h2 ▸ ⟨1, rfl⟩) hev
          · exact h3
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3, hev⟩)
  have hEw_le4 : (posEvenDist G w).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ w
  have hEx_le4 : (posEvenDist G x).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ x
  have hEy_le4 : (posEvenDist G y).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ y
  have hEzx_le4 : (secondNeighbors G zx).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ zx
  have hEb_le4 : (secondNeighbors G b).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ b
  have hOw_ge5 : 5 ≤ O_w.card := by
    have hc := Finset.card_le_card hcover_w
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (posEvenDist G w ∪ O_w)
    have hu2 := Finset.card_union_le (posEvenDist G w) O_w
    have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le w ({x, y} : Finset α)
      rw [Finset.card_pair hxy] at this; exact this
    rw [Finset.card_univ] at hc
    omega
  have hOw_sub_xy : O_w ⊆ posEvenDist G x ∪ posEvenDist G y := by
    intro v hv
    obtain ⟨hd_ge3, hodd⟩ := (Finset.mem_filter.mp hv).2
    have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd_ge3; omega
    have hnw : ¬ G.Adj w v := fun he => by
      have : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr he
      omega
    rcases mem_posEvenDist_union_nbrs h hvw hnw with hEw | ⟨u, hu, hvu⟩
    · exact absurd (mem_posEvenDist.mp hEw).2 hodd
    · rw [hnbr] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu_y
      · exact Finset.mem_union_left _ hvu
      · rw [Finset.mem_singleton.mp hu_y] at hvu
        exact Finset.mem_union_right _ hvu
  let Ox_all : Finset α := O_w ∩ posEvenDist G x
  let Oy_all : Finset α := O_w ∩ posEvenDist G y
  have hzy_Ex : zy ∈ posEvenDist G x := by
    have hne : zy ≠ x := fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])
    have hle : G.dist x zy ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hadj (Walk.cons hyzy .nil))
    have hpos : 0 < G.dist x zy := h.pos_dist_of_ne hne.symm
    have hne1 : G.dist x zy ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hzy_x
    have hd2 : G.dist x zy = 2 := by omega
    exact mem_posEvenDist.mpr ⟨hne, hd2 ▸ ⟨1, rfl⟩⟩
  have hzx_Ey : zx ∈ posEvenDist G y := by
    have hne : zx ≠ y := fun heq => (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
    have hle : G.dist y zx ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hadj.symm (Walk.cons hxzx .nil))
    have hpos : 0 < G.dist y zx := h.pos_dist_of_ne hne.symm
    have hne1 : G.dist y zx ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hzx_y
    have hd2 : G.dist y zx = 2 := by omega
    exact mem_posEvenDist.mpr ⟨hne, hd2 ▸ ⟨1, rfl⟩⟩
  have hzy_nOw : zy ∉ O_w := fun hmem => by
    have h1 := (Finset.mem_filter.mp hmem).2.1
    have h2 : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp)
    omega
  have hzx_nOw : zx ∉ O_w := fun hmem => by
    have h1 := (Finset.mem_filter.mp hmem).2.1
    have h2 : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp)
    omega
  have hOx_all_le : Ox_all.card ≤ 3 := by
    have hsub : insert zy Ox_all ⊆ posEvenDist G x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hzy_Ex
      · exact (Finset.mem_inter.mp hz').2
    have hyn : zy ∉ Ox_all := fun hm => hzy_nOw (Finset.mem_inter.mp hm).1
    have hc := (Finset.card_le_card hsub).trans hEx_le4
    rw [Finset.card_insert_of_notMem hyn] at hc
    omega
  have hOy_all_le : Oy_all.card ≤ 3 := by
    have hsub : insert zx Oy_all ⊆ posEvenDist G y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hzx_Ey
      · exact (Finset.mem_inter.mp hz').2
    have hxn : zx ∉ Oy_all := fun hm => hzx_nOw (Finset.mem_inter.mp hm).1
    have hc := (Finset.card_le_card hsub).trans hEy_le4
    rw [Finset.card_insert_of_notMem hxn] at hc
    omega
  have hOw_eq_un : O_w = Ox_all ∪ Oy_all := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp (hOw_sub_xy hv) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h2⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · exact (Finset.mem_inter.mp h2).1
  let E4 : Finset α := posEvenDist G w \ secondNeighbors G w
  have hE4_card_le : E4.card ≤ 1 := by
    have hsub_n2 : secondNeighbors G w ⊆ posEvenDist G w := secondNeighbors_subset_posEvenDist h w
    have hs := Finset.card_sdiff_add_card_eq_card hsub_n2
    dsimp only [E4]
    omega
  by_cases hE4_empty : E4 = ∅
  · have hecc : ∀ v : α, G.dist w v ≤ 3 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨v, hv⟩ := hlt
      obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w v
      have hlen4 : 4 ≤ q.length := by omega
      have hd4 := dist_getVert_of_shortest hq hlen4
      let r := q.getVert 4
      have hr_Ew : r ∈ posEvenDist G w := by
        refine mem_posEvenDist.mpr ⟨fun heq => ?_, by dsimp only [r]; rw [hd4]; decide⟩
        dsimp only [r] at heq; rw [heq, SimpleGraph.dist_self] at hd4; omega
      have hr_nN2 : r ∉ secondNeighbors G w := fun hrN2 => by
        have := dist_eq_two_of_mem_secondNeighbors h hrN2
        dsimp only [r] at this
        omega
      have hr_E4 : r ∈ E4 := Finset.mem_sdiff.mpr ⟨hr_Ew, hr_nN2⟩
      rw [hE4_empty] at hr_E4
      simp at hr_E4
    have hOw_ge6 : 6 ≤ O_w.card := by
      have hcov' : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ O_w) := by
        intro v _
        have hv3 := hecc v
        have hc4 : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
        rcases hc4 with h0 | h1 | h2 | h3
        · have hvw : v = w := ((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm; rw [hvw]; simp
        · have hwv := SimpleGraph.dist_eq_one_iff_adj.mp h1
          have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
          rcases Finset.mem_insert.mp hm with rfl | h2
          · simp
          · rw [Finset.mem_singleton.mp h2]; simp
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_secondNeighbors_of_dist_eq_two h h2))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [h3]; decide⟩))
      have hc := Finset.card_le_card hcov'
      have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ O_w)
      have hu2 := Finset.card_union_le (secondNeighbors G w) O_w
      have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
        have := Finset.card_insert_le w ({x, y} : Finset α)
        rw [Finset.card_pair hxy] at this; exact this
      rw [Finset.card_univ] at hc
      omega
    have hdisj_OxOy : Disjoint Ox_all Oy_all := by
      have h_un := Finset.card_union_add_card_inter Ox_all Oy_all
      rw [← hOw_eq_un] at h_un
      have hz : (Ox_all ∩ Oy_all).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
    have hOx_eq3 : Ox_all.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj_OxOy
      rw [← hOw_eq_un] at this
      omega
    have hOy_eq3 : Oy_all.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj_OxOy
      rw [← hOw_eq_un] at this
      omega
    have hOy_nbr_Ox : ∀ v ∈ Oy_all, G.Adj zy v ∧ ∃ u ∈ Ox_all, G.Adj v u := by
      intro v hv
      have hvOw := (Finset.mem_inter.mp hv).1
      have hv_nEx : v ∉ posEvenDist G x := fun hvx =>
        Finset.disjoint_left.mp hdisj_OxOy (Finset.mem_inter.mpr ⟨hvOw, hvx⟩) hv
      have hv_nN2x : v ∉ secondNeighbors G x := fun hv2 =>
        hv_nEx (secondNeighbors_subset_posEvenDist h x hv2)
      have hdv3 : G.dist w v = 3 := (Finset.mem_filter.mp hvOw).2.1 |> fun h1 => by have := hecc v; omega
      have hvx : v ≠ x := fun heq => by rw [heq, hdw_x] at hdv3; omega
      have hvy : v ≠ y := fun heq => by rw [heq, hdw_y] at hdv3; omega
      have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdv3; omega
      have hnv_adj_x : ¬ G.Adj x v := fun he => hv_nN2x (by
        have hle : G.dist w v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he .nil))
        omega)
      have hv_nN2y : v ∈ secondNeighbors G y := by
        obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w v
        rw [hdv3] at hq
        have hq_adj : G.Adj w (q.getVert 1) := by simpa using walk_getVert_adj_succ q 0 (by omega)
        have hm1 : q.getVert 1 ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
        rcases Finset.mem_insert.mp hm1 with hx1 | hy1
        · exact absurd (mem_secondNeighbors_of_dist_three_via_x hnbr hq hdv3 hx1) hv_nN2x
        · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
          exact mem_secondNeighbors_of_dist_three_via_x hnbr' hq hdv3 (Finset.mem_singleton.mp hy1)
      have hv_nBx : ∀ c ∈ ({zx, b} : Finset α), ¬ G.Adj c v := by
        intro c hc hadj
        have hxc : G.Adj x c := by
          rcases Finset.mem_insert.mp hc with hczx | hc'
          · rw [hczx]; exact hxzx
          · rw [Finset.mem_singleton.mp hc']; exact hxb
        exact hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnv_adj_x, c, hxc, hadj⟩)
      have hzy_v : G.Adj zy v := by
        obtain ⟨_, _, c, hyc, hcv⟩ := mem_secondNeighbors.mp hv_nN2y
        have hcw : c ≠ w := fun heq => by
          rw [heq] at hcv
          have : G.dist w v ≤ 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcv |>.le
          omega
        have hcx : c ≠ x := fun heq => by
          rw [heq] at hcv
          have : G.dist w v ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hcv .nil))
          omega
        have hcBy : c ∈ G.neighborFinset y \ {w, x} :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y c).mpr hyc, by simp [hcw, hcx]⟩
        rw [hBy_eq] at hcBy
        rcases Finset.mem_insert.mp hcBy with hcb | hc'
        · rw [hcb] at hcv; exact absurd hcv (hv_nBx b (by simp))
        · rw [Finset.mem_singleton.mp hc'] at hcv; exact hcv
      have hex_Ox : ∃ u ∈ Ox_all, G.Adj v u := by
        by_contra hno
        push Not at hno
        have hsub_v : G.neighborFinset v ⊆ insert zy (Oy_all.erase v) := by
          intro z hz
          have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
          have hdz3 := hecc z
          have hzw : z ≠ w := fun heq => by
            rw [heq] at hvz; have := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm; omega
          have hzx' : z ≠ x := fun heq => by
            rw [heq] at hvz
            have hle : G.dist w v ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hvz.symm .nil))
            omega
          have hzy' : z ≠ y := fun heq => by
            rw [heq] at hvz
            have hle : G.dist w v ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hvz.symm .nil))
            omega
          have hdz_ge2 : 2 ≤ G.dist w z := by
            by_contra hlt2
            have h1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
            have hwz := SimpleGraph.dist_eq_one_iff_adj.mp h1
            have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hzx' h1
            · exact hzy' (Finset.mem_singleton.mp h2)
          rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz_gt2
          · have hm : z ∈ ({zx, b, zy} : Finset α) := (hd2_L2 z).mp hdz2.symm
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact absurd hvz.symm (hv_nBx z (by simp))
            · rcases Finset.mem_insert.mp hm' with rfl | hm''
              · exact absurd hvz.symm (hv_nBx z (by simp))
              · rw [Finset.mem_singleton.mp hm'']; exact Finset.mem_insert_self _ _
          · have hdz3' : G.dist w z = 3 := by omega
            have hzOw : z ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdz3']; decide⟩
            rw [hOw_eq_un] at hzOw
            rcases Finset.mem_union.mp hzOw with hzOx | hzOy
            · exact absurd hvz (hno z hzOx)
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz.ne.symm, hzOy⟩)
        have hdeg_v := hdeg_ge4 v hvw
        have hc : G.degree v ≤ 1 + (Oy_all.card - 1) := by
          rw [← G.card_neighborFinset_eq_degree]
          calc (G.neighborFinset v).card ≤ (insert zy (Oy_all.erase v)).card := Finset.card_le_card hsub_v
            _ ≤ 1 + (Oy_all.erase v).card := by
              have := Finset.card_insert_le zy (Oy_all.erase v); omega
            _ = 1 + (Oy_all.card - 1) := by rw [Finset.card_erase_of_mem hv]
        omega
      exact ⟨hzy_v, hex_Ox⟩
    have hOx_props : ∀ u ∈ Ox_all, G.Adj zx u := by
      intro u hu
      have huOw := (Finset.mem_inter.mp hu).1
      have hu_nEy : u ∉ posEvenDist G y := fun huy =>
        Finset.disjoint_left.mp hdisj_OxOy hu (Finset.mem_inter.mpr ⟨huOw, huy⟩)
      have hu_nN2y : u ∉ secondNeighbors G y := fun hu2 =>
        hu_nEy (secondNeighbors_subset_posEvenDist h y hu2)
      have hdu3 : G.dist w u = 3 := by have := (Finset.mem_filter.mp huOw).2.1; have := hecc u; omega
      have hux : u ≠ x := fun heq => by rw [heq, hdw_x] at hdu3; omega
      have hu_N2x : u ∈ secondNeighbors G x := by
        obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
        rw [hdu3] at hq
        have hq_adj : G.Adj w (q.getVert 1) := by simpa using walk_getVert_adj_succ q 0 (by omega)
        have hm1 : q.getVert 1 ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
        rcases Finset.mem_insert.mp hm1 with hx1 | hy1
        · exact mem_secondNeighbors_of_dist_three_via_x hnbr hq hdu3 hx1
        · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
          exact absurd (mem_secondNeighbors_of_dist_three_via_x hnbr' hq hdu3 (Finset.mem_singleton.mp hy1))
            hu_nN2y
      obtain ⟨_, _, c, hxc, hcu⟩ := mem_secondNeighbors.mp hu_N2x
      have hcw : c ≠ w := fun heq => by
        rw [heq] at hcu; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcu |>.le; omega
      have hcy : c ≠ y := fun heq => by
        rw [heq] at hcu
        have : G.dist w u ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hcu .nil))
        omega
      have hcBx : c ∈ G.neighborFinset x \ {w, y} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x c).mpr hxc, by simp [hcw, hcy]⟩
      rw [hBx_eq] at hcBx
      rcases Finset.mem_insert.mp hcBx with hczx | hc'
      · rw [hczx] at hcu; exact hcu
      · rw [Finset.mem_singleton.mp hc'] at hcu
        exfalso
        apply hu_nN2y
        have huy : u ≠ y := fun heq => by rw [heq, hdw_y] at hdu3; omega
        have hnyu : ¬ G.Adj y u := fun he => by
          have : G.dist w u ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he .nil))
          omega
        exact mem_secondNeighbors.mpr ⟨huy, hnyu, b, hyb, hcu⟩
    have hw_N2zx : w ∈ secondNeighbors G zx := by
      have hzw : w ≠ zx := fun heq => by
        have := (hd2_L2 zx).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
      have hn : ¬ G.Adj zx w := fun he => by
        have := (hd2_L2 zx).mpr (by simp)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm
        omega
      exact mem_secondNeighbors.mpr ⟨hzw, hn, x, hxzx.symm, hwx.symm⟩
    have hy_N2zx : y ∈ secondNeighbors G zx :=
      mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), fun he => hzx_y he.symm, x, hxzx.symm, hadj⟩
    have hOy_N2zx : Oy_all ⊆ secondNeighbors G zx := by
      intro v hv
      have hvOw := (Finset.mem_inter.mp hv).1
      have hdv3 : G.dist w v = 3 := by have := (Finset.mem_filter.mp hvOw).2.1; have := hecc v; omega
      have hv_nEx : v ∉ posEvenDist G x := fun hvx =>
        Finset.disjoint_left.mp hdisj_OxOy (Finset.mem_inter.mpr ⟨hvOw, hvx⟩) hv
      have hv_ne_zx : v ≠ zx := fun heq => by
        have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp); rw [← heq] at this; omega
      have hnv_zx : ¬ G.Adj zx v := fun he => by
        have hle : G.dist x v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hxzx (Walk.cons he .nil))
        have hvx : v ≠ x := fun heq => by rw [heq, hdw_x] at hdv3; omega
        have hpos : 0 < G.dist x v := h.pos_dist_of_ne hvx.symm
        have hne1 : G.dist x v ≠ 1 := by
          intro h1
          have := SimpleGraph.dist_eq_one_iff_adj.mp h1
          have hle2 : G.dist w v ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons this .nil))
          omega
        exact hv_nEx (mem_posEvenDist.mpr ⟨hvx, ⟨1, by omega⟩⟩)
      obtain ⟨_, u, hu, hvu⟩ := hOy_nbr_Ox v hv
      exact mem_secondNeighbors.mpr ⟨hv_ne_zx, hnv_zx, u, hOx_props u hu, hvu.symm⟩
    have hsub_zx : {w, y} ∪ Oy_all ⊆ secondNeighbors G zx := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hw_N2zx
        · rw [Finset.mem_singleton.mp h1']; exact hy_N2zx
      · exact hOy_N2zx h2
    have hdisj_wy_Oy : Disjoint ({w, y} : Finset α) Oy_all := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz2).1).2.1
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rw [SimpleGraph.dist_self] at h1; omega
      · rw [Finset.mem_singleton.mp hz1'] at h1; omega
    have hc := (Finset.card_le_card hsub_zx).trans hEzx_le4
    rw [Finset.card_union_of_disjoint hdisj_wy_Oy, Finset.card_pair hwy.ne] at hc
    omega
  -- Check if G.Adj b zx ∧ G.Adj b zy in E4 = {q} case? We do it cleanly right after hOy_adj_zy!
  -- Subcase 1b: E4.card = 1
  have hE4_card1 : E4.card = 1 := by
    have hpos : 0 < E4.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE4_empty)
    omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hE4_card1
  have hq_E4 : q ∈ E4 := by rw [hq_eq]; simp
  have hq_Ew : q ∈ posEvenDist G w := (Finset.mem_sdiff.mp hq_E4).1
  have hq_nN2w : q ∉ secondNeighbors G w := (Finset.mem_sdiff.mp hq_E4).2
  have hq_dist4 : G.dist w q = 4 := by
    obtain ⟨hqw, hqev⟩ := mem_posEvenDist.mp hq_Ew
    have hpos : 0 < G.dist w q := h.pos_dist_of_ne hqw.symm
    have hne2 : G.dist w q ≠ 2 := fun h2 => hq_nN2w (mem_secondNeighbors_of_dist_eq_two h h2)
    have hge4 : 4 ≤ G.dist w q := by
      obtain ⟨k, hk⟩ := hqev
      omega
    obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w q
    have hlen4 : 4 ≤ walk.length := by omega
    have hd4 := dist_getVert_of_shortest hwalk hlen4
    have hr_E4 : walk.getVert 4 ∈ E4 := by
      refine Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨fun heq => ?_, by rw [hd4]; decide⟩, fun hrN2 => ?_⟩
      · rw [heq, SimpleGraph.dist_self] at hd4; omega
      · have := dist_eq_two_of_mem_secondNeighbors h hrN2; omega
    rw [hq_eq, Finset.mem_singleton] at hr_E4
    rw [← hr_E4, hd4]
  have hdist_le5 : ∀ v : α, G.dist w v ≤ 5 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv⟩ := hlt
    obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w v
    have hlen6 : 6 ≤ walk.length := by omega
    have hd6 := dist_getVert_of_shortest hwalk hlen6
    have hr_E4 : walk.getVert 6 ∈ E4 := by
      refine Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨fun heq => ?_, by rw [hd6]; decide⟩, fun hrN2 => ?_⟩
      · rw [heq, SimpleGraph.dist_self] at hd6; omega
      · have := dist_eq_two_of_mem_secondNeighbors h hrN2; omega
    rw [hq_eq, Finset.mem_singleton] at hr_E4
    rw [hr_E4, hq_dist4] at hd6
    omega
  have hL4_uniq : ∀ v : α, G.dist w v = 4 → v = q := fun v hv4 => by
    have hvE4 : v ∈ E4 := Finset.mem_sdiff.mpr ⟨mem_posEvenDist.mpr ⟨fun heq => by
      rw [heq, SimpleGraph.dist_self] at hv4; omega, hv4 ▸ ⟨2, rfl⟩⟩, fun hN2 => by
      have := dist_eq_two_of_mem_secondNeighbors h hN2; omega⟩
    rw [hq_eq, Finset.mem_singleton] at hvE4
    exact hvE4
  have hxq_dist3 : G.dist x q = 3 := by
    have htri1 : G.dist w q ≤ G.dist w x + G.dist x q := h.dist_triangle
    have hx_ge3 : 3 ≤ G.dist x q := by omega
    by_contra hne3
    have hx_ge4 : 4 ≤ G.dist x q := by omega
    have hqy3 : G.dist y q = 3 := by
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w q
      have hlen1 : 1 ≤ walk.length := by omega
      have h1_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
      have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
      have hd_rest : G.dist (walk.getVert 1) q = 3 := by
        have : G.dist w (walk.getVert 1) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1_adj
        have htri_l : G.dist w q ≤ G.dist w (walk.getVert 1) + G.dist (walk.getVert 1) q := h.dist_triangle
        have hd_walk : G.dist (walk.getVert 1) q ≤ 3 := by
          cases walk with
          | nil => simp at hlen1
          | cons _ q' =>
              have hq'_len : q'.length = 3 := by simp only [Walk.length_cons] at hwalk; omega
              simpa [Walk.getVert_cons, hq'_len] using SimpleGraph.dist_le q'
        omega
      rcases Finset.mem_insert.mp hm1 with h1 | h2
      · rw [h1] at hd_rest; omega
      · rw [Finset.mem_singleton.mp h2] at hd_rest; exact hd_rest
    have hx_le4 : G.dist x q ≤ 4 := by
      have := h.dist_triangle (u := x) (v := y) (w := q)
      have hxy1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    have hqx_eq4 : G.dist x q = 4 := by omega
    have hq_Ex : q ∈ posEvenDist G x :=
      mem_posEvenDist.mpr ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hqx_eq4; omega, hqx_eq4 ▸ ⟨2, rfl⟩⟩
    have hq_nOw : q ∉ O_w := fun hmem => by
      have := (Finset.mem_filter.mp hmem).2.1; have := (Finset.mem_filter.mp hmem).2.2
      rw [hq_dist4] at this; exact this ⟨2, rfl⟩
    have hOx_le2 : Ox_all.card ≤ 2 := by
      have hsub : {zy, q} ∪ Ox_all ⊆ posEvenDist G x := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hzy_Ex
          · rw [Finset.mem_singleton.mp h1']; exact hq_Ex
        · exact (Finset.mem_inter.mp h2).2
      have hdisj : Disjoint ({zy, q} : Finset α) Ox_all := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have hzOw := (Finset.mem_inter.mp hz2).1
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hzy_nOw hzOw
        · rw [Finset.mem_singleton.mp hz1'] at hzOw; exact hq_nOw hzOw
      have hne_zyq : zy ≠ q := fun heq => by
        have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp); rw [heq] at this; omega
      have hc := (Finset.card_le_card hsub).trans hEx_le4
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_zyq] at hc
      omega
    have hdisj_OxOy : Disjoint Ox_all Oy_all := by
      have h_un := Finset.card_union_add_card_inter Ox_all Oy_all
      rw [← hOw_eq_un] at h_un
      have hz : (Ox_all ∩ Oy_all).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
    have hOy_eq3 : Oy_all.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj_OxOy
      rw [← hOw_eq_un] at this
      omega
    let L5 : Finset α := Finset.univ.filter fun u => G.dist w u = 5
    have hL5_sub_Oy : L5 ⊆ Oy_all := by
      intro u hu
      have hdu5 := (Finset.mem_filter.mp hu).2
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w u
      have hlen4 : 4 ≤ walk.length := by omega
      have hd4 := dist_getVert_of_shortest hwalk hlen4
      have hr_eq_q : walk.getVert 4 = q := hL4_uniq _ hd4
      have hqu : G.Adj q u := by
        have hadj4 := walk_getVert_adj_succ walk 4 (by rw [hwalk, hdu5]; omega)
        have h5 : walk.getVert 5 = u := by
          simpa [hwalk, hdu5] using Walk.getVert_length walk
        rw [hr_eq_q, h5] at hadj4
        exact hadj4
      have hdyu_le4 : G.dist y u ≤ 4 := by
        have htri := h.dist_triangle (u := y) (v := q) (w := u)
        have hdqu := SimpleGraph.dist_eq_one_iff_adj.mpr hqu
        omega
      have hdyu_ge4 : 4 ≤ G.dist y u := by
        have htri := h.dist_triangle (u := w) (v := y) (w := u)
        omega
      have hdyu_eq4 : G.dist y u = 4 := by omega
      have huOw : u ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdu5]; decide⟩
      exact Finset.mem_inter.mpr ⟨huOw, mem_posEvenDist.mpr ⟨fun heq => by
        rw [heq, SimpleGraph.dist_self] at hdyu_eq4; omega, hdyu_eq4 ▸ ⟨2, rfl⟩⟩⟩
    have hL5_empty : L5 = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hdu5 := (Finset.mem_filter.mp hu).2
      have hsub_u : G.neighborFinset u ⊆ insert q (L5.erase u) := by
        intro z hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        have hdz_le5 := hdist_le5 z
        have hdz_ge4 : 4 ≤ G.dist w z := by
          have htri := h.dist_triangle (u := w) (v := z) (w := u)
          have hduz := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm
          omega
        rcases eq_or_lt_of_le hdz_ge4 with h4 | h5
        · rw [hL4_uniq z h4.symm]; exact Finset.mem_insert_self _ _
        · have hdz5 : G.dist w z = 5 := by omega
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huz.ne.symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdz5⟩⟩)
      have hL5_le3 : L5.card ≤ 3 := (Finset.card_le_card hL5_sub_Oy).trans (by omega)
      have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu5; omega
      have hdeg_u := hdeg_ge4 u huw
      have hc : G.degree u ≤ 1 + (L5.card - 1) := by
        rw [← G.card_neighborFinset_eq_degree]
        calc (G.neighborFinset u).card ≤ (insert q (L5.erase u)).card := Finset.card_le_card hsub_u
          _ ≤ 1 + (L5.erase u).card := by
            have := Finset.card_insert_le q (L5.erase u); omega
          _ = 1 + (L5.card - 1) := by rw [Finset.card_erase_of_mem hu]
      omega
    have hNq_sub : G.neighborFinset q ⊆ Oy_all := by
      intro v hv
      have hqv : G.Adj q v := (G.mem_neighborFinset q v).mp hv
      have hdv_le5 := hdist_le5 v
      have hdv_ne5 : G.dist w v ≠ 5 := fun h5 => by
        have : v ∈ L5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩
        rw [hL5_empty] at this; simp at this
      have hdv_ge3 : 3 ≤ G.dist w v := by
        have htri := h.dist_triangle (u := w) (v := v) (w := q)
        have hdqv := SimpleGraph.dist_eq_one_iff_adj.mpr hqv.symm
        omega
      have hdv3 : G.dist w v = 3 := by
        by_contra hne3
        have h4 : G.dist w v = 4 := by omega
        have heqv := hL4_uniq v h4
        rw [heqv] at hqv
        exact G.loopless.irrefl _ hqv
      have hv_N2 : v ∈ secondNeighbors G x ∨ v ∈ secondNeighbors G y := by
        obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w v
        rw [hdv3] at hwalk
        have h1_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
        have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
        rcases Finset.mem_insert.mp hm1 with hx1 | hy1
        · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hwalk hdv3 hx1)
        · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
          exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hwalk hdv3
            (Finset.mem_singleton.mp hy1))
      have hv_nN2x : v ∉ secondNeighbors G x := fun hvN2 => by
        have hdxv := dist_eq_two_of_mem_secondNeighbors h hvN2
        have htri := h.dist_triangle (u := x) (v := v) (w := q)
        have hdvq := SimpleGraph.dist_eq_one_iff_adj.mpr hqv.symm
        omega
      have hvN2y := hv_N2.resolve_left hv_nN2x
      have hvOw : v ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdv3]; decide⟩
      exact Finset.mem_inter.mpr ⟨hvOw, secondNeighbors_subset_posEvenDist h y hvN2y⟩
    have hqw : q ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hq_dist4; omega
    have hc := (Finset.card_le_card hNq_sub)
    rw [G.card_neighborFinset_eq_degree] at hc
    have hdeg_q := hdeg_ge4 q hqw
    omega
  -- Symmetric check for G.dist y q = 3
  have hyq_dist3 : G.dist y q = 3 := by
    have htri1 : G.dist w q ≤ G.dist w y + G.dist y q := h.dist_triangle
    have hy_ge3 : 3 ≤ G.dist y q := by omega
    have hy_le4 : G.dist y q ≤ 4 := by
      have := h.dist_triangle (u := y) (v := x) (w := q)
      have hyx1 : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      omega
    by_contra hne3
    have hqy_eq4 : G.dist y q = 4 := by omega
    have hq_Ey : q ∈ posEvenDist G y :=
      mem_posEvenDist.mpr ⟨fun heq => by rw [heq, SimpleGraph.dist_self] at hqy_eq4; omega, hqy_eq4 ▸ ⟨2, rfl⟩⟩
    have hq_nOw : q ∉ O_w := fun hmem => by
      have := (Finset.mem_filter.mp hmem).2.2
      rw [hq_dist4] at this; exact this ⟨2, rfl⟩
    have hOy_le2 : Oy_all.card ≤ 2 := by
      have hsub : {zx, q} ∪ Oy_all ⊆ posEvenDist G y := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hzx_Ey
          · rw [Finset.mem_singleton.mp h1']; exact hq_Ey
        · exact (Finset.mem_inter.mp h2).2
      have hdisj : Disjoint ({zx, q} : Finset α) Oy_all := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have hzOw := (Finset.mem_inter.mp hz2).1
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · exact hzx_nOw hzOw
        · rw [Finset.mem_singleton.mp hz1'] at hzOw; exact hq_nOw hzOw
      have hne_zxq : zx ≠ q := fun heq => by
        have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp); rw [heq] at this; omega
      have hc := (Finset.card_le_card hsub).trans hEy_le4
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_zxq] at hc
      omega
    have hdisj_OxOy : Disjoint Ox_all Oy_all := by
      have h_un := Finset.card_union_add_card_inter Ox_all Oy_all
      rw [← hOw_eq_un] at h_un
      have hz : (Ox_all ∩ Oy_all).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
    have hOx_eq3 : Ox_all.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj_OxOy
      rw [← hOw_eq_un] at this
      omega
    let L5 : Finset α := Finset.univ.filter fun u => G.dist w u = 5
    have hL5_sub_Ox : L5 ⊆ Ox_all := by
      intro u hu
      have hdu5 := (Finset.mem_filter.mp hu).2
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w u
      have hlen4 : 4 ≤ walk.length := by omega
      have hd4 := dist_getVert_of_shortest hwalk hlen4
      have hr_eq_q : walk.getVert 4 = q := hL4_uniq _ hd4
      have hqu : G.Adj q u := by
        have hadj4 := walk_getVert_adj_succ walk 4 (by rw [hwalk, hdu5]; omega)
        have h5 : walk.getVert 5 = u := by
          simpa [hwalk, hdu5] using Walk.getVert_length walk
        rw [hr_eq_q, h5] at hadj4
        exact hadj4
      have hdxu_le4 : G.dist x u ≤ 4 := by
        have htri := h.dist_triangle (u := x) (v := q) (w := u)
        have hdqu := SimpleGraph.dist_eq_one_iff_adj.mpr hqu
        omega
      have hdxu_ge4 : 4 ≤ G.dist x u := by
        have htri := h.dist_triangle (u := w) (v := x) (w := u)
        omega
      have hdxu_eq4 : G.dist x u = 4 := by omega
      have huOw : u ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdu5]; decide⟩
      exact Finset.mem_inter.mpr ⟨huOw, mem_posEvenDist.mpr ⟨fun heq => by
        rw [heq, SimpleGraph.dist_self] at hdxu_eq4; omega, hdxu_eq4 ▸ ⟨2, rfl⟩⟩⟩
    have hL5_empty : L5 = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hdu5 := (Finset.mem_filter.mp hu).2
      have hsub_u : G.neighborFinset u ⊆ insert q (L5.erase u) := by
        intro z hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        have hdz_le5 := hdist_le5 z
        have hdz_ge4 : 4 ≤ G.dist w z := by
          have htri := h.dist_triangle (u := w) (v := z) (w := u)
          have hduz := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm
          omega
        rcases eq_or_lt_of_le hdz_ge4 with h4 | h5
        · rw [hL4_uniq z h4.symm]; exact Finset.mem_insert_self _ _
        · have hdz5 : G.dist w z = 5 := by omega
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huz.ne.symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdz5⟩⟩)
      have hL5_le3 : L5.card ≤ 3 := (Finset.card_le_card hL5_sub_Ox).trans (by omega)
      have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu5; omega
      have hdeg_u := hdeg_ge4 u huw
      have hc : G.degree u ≤ 1 + (L5.card - 1) := by
        rw [← G.card_neighborFinset_eq_degree]
        calc (G.neighborFinset u).card ≤ (insert q (L5.erase u)).card := Finset.card_le_card hsub_u
          _ ≤ 1 + (L5.erase u).card := by
            have := Finset.card_insert_le q (L5.erase u); omega
          _ = 1 + (L5.card - 1) := by rw [Finset.card_erase_of_mem hu]
      omega
    have hNq_sub : G.neighborFinset q ⊆ Ox_all := by
      intro v hv
      have hqv : G.Adj q v := (G.mem_neighborFinset q v).mp hv
      have hdv_le5 := hdist_le5 v
      have hdv_ne5 : G.dist w v ≠ 5 := fun h5 => by
        have : v ∈ L5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩
        rw [hL5_empty] at this; simp at this
      have hdv_ge3 : 3 ≤ G.dist w v := by
        have htri := h.dist_triangle (u := w) (v := v) (w := q)
        have hdqv := SimpleGraph.dist_eq_one_iff_adj.mpr hqv.symm
        omega
      have hdv3 : G.dist w v = 3 := by
        by_contra hne3
        have h4 : G.dist w v = 4 := by omega
        have heqv := hL4_uniq v h4
        rw [heqv] at hqv
        exact G.loopless.irrefl _ hqv
      have hv_N2 : v ∈ secondNeighbors G x ∨ v ∈ secondNeighbors G y := by
        obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w v
        rw [hdv3] at hwalk
        have h1_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
        have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
          rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
        rcases Finset.mem_insert.mp hm1 with hx1 | hy1
        · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hwalk hdv3 hx1)
        · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
          exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hwalk hdv3
            (Finset.mem_singleton.mp hy1))
      have hv_nN2y : v ∉ secondNeighbors G y := fun hvN2 => by
        have hdyv := dist_eq_two_of_mem_secondNeighbors h hvN2
        have htri := h.dist_triangle (u := y) (v := v) (w := q)
        have hdvq := SimpleGraph.dist_eq_one_iff_adj.mpr hqv.symm
        omega
      have hvN2x := hv_N2.resolve_right hv_nN2y
      have hvOw : v ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdv3]; decide⟩
      exact Finset.mem_inter.mpr ⟨hvOw, secondNeighbors_subset_posEvenDist h x hvN2x⟩
    have hqw : q ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hq_dist4; omega
    have hc := Finset.card_le_card hNq_sub
    rw [G.card_neighborFinset_eq_degree] at hc
    have hdeg_q := hdeg_ge4 q hqw
    omega
  -- Now G.dist x q = 3 and G.dist y q = 3!
  let Oxy : Finset α := Ox_all ∩ Oy_all
  let Ox : Finset α := Ox_all \ Oy_all
  let Oy : Finset α := Oy_all \ Ox_all
  have hOxy_le1 : Oxy.card ≤ 1 := by
    have h_un := Finset.card_union_add_card_inter Ox_all Oy_all
    rw [← hOw_eq_un] at h_un
    dsimp only [Oxy]
    omega
  have hL5_empty : ∀ v : α, G.dist w v ≤ 4 := by
    let L5 : Finset α := Finset.univ.filter fun u => G.dist w u = 5
    have hL5_sub_Oxy : L5 ⊆ Oxy := by
      intro u hu
      have hdu5 := (Finset.mem_filter.mp hu).2
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w u
      have hlen4 : 4 ≤ walk.length := by omega
      have hd4 := dist_getVert_of_shortest hwalk hlen4
      have hr_eq_q : walk.getVert 4 = q := hL4_uniq _ hd4
      have hqu : G.Adj q u := by
        have hadj4 := walk_getVert_adj_succ walk 4 (by rw [hwalk, hdu5]; omega)
        have h5 : walk.getVert 5 = u := by
          simpa [hwalk, hdu5] using Walk.getVert_length walk
        rw [hr_eq_q, h5] at hadj4
        exact hadj4
      have hdxu4 : G.dist x u = 4 := by
        have t1 := h.dist_triangle (u := x) (v := q) (w := u)
        have t2 := h.dist_triangle (u := w) (v := x) (w := u)
        have hdqu := SimpleGraph.dist_eq_one_iff_adj.mpr hqu
        omega
      have hdyu4 : G.dist y u = 4 := by
        have t1 := h.dist_triangle (u := y) (v := q) (w := u)
        have t2 := h.dist_triangle (u := w) (v := y) (w := u)
        have hdqu := SimpleGraph.dist_eq_one_iff_adj.mpr hqu
        omega
      have huOw : u ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdu5]; decide⟩
      refine Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨huOw, mem_posEvenDist.mpr ⟨fun heq => by
            rw [heq, SimpleGraph.dist_self] at hdxu4; omega, hdxu4 ▸ ⟨2, rfl⟩⟩⟩,
         Finset.mem_inter.mpr ⟨huOw, mem_posEvenDist.mpr ⟨fun heq => by
            rw [heq, SimpleGraph.dist_self] at hdyu4; omega, hdyu4 ▸ ⟨2, rfl⟩⟩⟩⟩
    have hL5_emp : L5 = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hdu5 := (Finset.mem_filter.mp hu).2
      have hsub_u : G.neighborFinset u ⊆ ({q} : Finset α) := by
        intro z hz
        have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
        have hdz_le5 := hdist_le5 z
        have hdz_ge4 : 4 ≤ G.dist w z := by
          have htri := h.dist_triangle (u := w) (v := z) (w := u)
          have hduz := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm
          omega
        rcases eq_or_lt_of_le hdz_ge4 with h4 | h5
        · rw [hL4_uniq z h4.symm]; simp
        · have hzL5 : z ∈ L5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hL5_le1 : L5.card ≤ 1 := (Finset.card_le_card hL5_sub_Oxy).trans hOxy_le1
          have h2 : ({u, z} : Finset α) ⊆ L5 := by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact hu
            · rw [Finset.mem_singleton.mp ht']; exact hzL5
          have hc2 := Finset.card_le_card h2
          rw [Finset.card_pair huz.ne] at hc2
          omega
      have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu5; omega
      have hdeg_u := hdeg_ge4 u huw
      have hc := Finset.card_le_card hsub_u
      rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
      omega
    intro v
    have hle5 := hdist_le5 v
    by_contra hgt4
    have h5 : v ∈ L5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hL5_emp] at h5
    simp at h5
  have hOw_dist3 : ∀ v ∈ O_w, G.dist w v = 3 := fun v hv => by
    have h3 := (Finset.mem_filter.mp hv).2.1
    have hodd := (Finset.mem_filter.mp hv).2.2
    have h4 := hL5_empty v
    rcases eq_or_lt_of_le h3 with h3' | h4'
    · exact h3'.symm
    · have : G.dist w v = 4 := by omega
      exact absurd (this ▸ ⟨2, rfl⟩) hodd
  have hOx_card_part : Ox.card + Oxy.card = Ox_all.card := Finset.card_sdiff_add_card_inter Ox_all Oy_all
  have hOy_card_part : Oy.card + Oxy.card = Oy_all.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter Oy_all Ox_all
  have hOw_part : Ox.card + Oy.card + Oxy.card = O_w.card := by
    have h_un := Finset.card_union_add_card_inter Ox_all Oy_all
    rw [← hOw_eq_un] at h_un
    dsimp only [Oxy] at hOx_card_part hOy_card_part ⊢
    omega
  have hOx_ge2 : 2 ≤ Ox.card := by omega
  have hOy_ge2 : 2 ≤ Oy.card := by omega
  have hOx_adj_zx : ∀ u ∈ Ox, G.Adj zx u ∧ ¬ G.Adj b u ∧ ¬ G.Adj zy u := by
    intro u hu
    obtain ⟨huOx_all, hu_nOy⟩ := Finset.mem_sdiff.mp hu
    have huOw := (Finset.mem_inter.mp huOx_all).1
    have hdu3 := hOw_dist3 u huOw
    have hu_nEy : u ∉ posEvenDist G y := fun huy => hu_nOy (Finset.mem_inter.mpr ⟨huOw, huy⟩)
    have hu_nN2y : u ∉ secondNeighbors G y := fun h2 => hu_nEy (secondNeighbors_subset_posEvenDist h y h2)
    have hbu : ¬ G.Adj b u := fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨
      fun heq => by rw [heq, hdw_y] at hdu3; omega,
      fun he2 => by
        have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he2 .nil))
        omega,
      b, hyb, he⟩)
    have hzyu : ¬ G.Adj zy u := fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨
      fun heq => by rw [heq, hdw_y] at hdu3; omega,
      fun he2 => by
        have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he2 .nil))
        omega,
      zy, hyzy, he⟩)
    have hu_N2x : u ∈ secondNeighbors G x := by
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w u
      rw [hdu3] at hwalk
      have h1_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
      have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
      rcases Finset.mem_insert.mp hm1 with hx1 | hy1
      · exact mem_secondNeighbors_of_dist_three_via_x hnbr hwalk hdu3 hx1
      · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
        exact absurd (mem_secondNeighbors_of_dist_three_via_x hnbr' hwalk hdu3 (Finset.mem_singleton.mp hy1))
          hu_nN2y
    obtain ⟨_, _, c, hxc, hcu⟩ := mem_secondNeighbors.mp hu_N2x
    have hcw : c ≠ w := fun heq => by
      rw [heq] at hcu; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcu |>.le; omega
    have hcy : c ≠ y := fun heq => by
      rw [heq] at hcu
      have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hcu .nil))
      omega
    have hcBx : c ∈ G.neighborFinset x \ {w, y} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x c).mpr hxc, by simp [hcw, hcy]⟩
    rw [hBx_eq] at hcBx
    rcases Finset.mem_insert.mp hcBx with hczx | hc'
    · rw [hczx] at hcu; exact ⟨hcu, hbu, hzyu⟩
    · rw [Finset.mem_singleton.mp hc'] at hcu
      exact absurd hcu hbu
  have hOy_adj_zy : ∀ v ∈ Oy, G.Adj zy v ∧ ¬ G.Adj b v ∧ ¬ G.Adj zx v := by
    intro v hv
    obtain ⟨huOy_all, hu_nOx⟩ := Finset.mem_sdiff.mp hv
    have hvOw := (Finset.mem_inter.mp huOy_all).1
    have hdv3 := hOw_dist3 v hvOw
    have hv_nEx : v ∉ posEvenDist G x := fun hvx => hu_nOx (Finset.mem_inter.mpr ⟨hvOw, hvx⟩)
    have hv_nN2x : v ∉ secondNeighbors G x := fun h2 => hv_nEx (secondNeighbors_subset_posEvenDist h x h2)
    have hbv : ¬ G.Adj b v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨
      fun heq => by rw [heq, hdw_x] at hdv3; omega,
      fun he2 => by
        have : G.dist w v ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he2 .nil))
        omega,
      b, hxb, he⟩)
    have hzxv : ¬ G.Adj zx v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨
      fun heq => by rw [heq, hdw_x] at hdv3; omega,
      fun he2 => by
        have : G.dist w v ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he2 .nil))
        omega,
      zx, hxzx, he⟩)
    have hv_N2y : v ∈ secondNeighbors G y := by
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w v
      rw [hdv3] at hwalk
      have h1_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
      have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr h1_adj
      rcases Finset.mem_insert.mp hm1 with hx1 | hy1
      · exact absurd (mem_secondNeighbors_of_dist_three_via_x hnbr hwalk hdv3 hx1) hv_nN2x
      · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
        exact mem_secondNeighbors_of_dist_three_via_x hnbr' hwalk hdv3 (Finset.mem_singleton.mp hy1)
    obtain ⟨_, _, c, hyc, hcv⟩ := mem_secondNeighbors.mp hv_N2y
    have hcw : c ≠ w := fun heq => by
      rw [heq] at hcv; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcv |>.le; omega
    have hcx : c ≠ x := fun heq => by
      rw [heq] at hcv
      have : G.dist w v ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hcv .nil))
      omega
    have hcBy : c ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y c).mpr hyc, by simp [hcw, hcx]⟩
    rw [hBy_eq] at hcBy
    rcases Finset.mem_insert.mp hcBy with hcb | hc'
    · rw [hcb] at hcv; exact absurd hcv hbv
    · rw [Finset.mem_singleton.mp hc'] at hcv
      exact ⟨hcv, hbv, hzxv⟩
  have h_nadj_bzx : ¬ G.Adj b zx := by
    intro hbzx
    have hbzy : G.Adj b zy := h_or_bzx.resolve_left (fun hno => hno hbzx)
    have hbw : b ≠ w := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
    have hw_N2b : w ∈ secondNeighbors G b := by
      have hnw : ¬ G.Adj b w := fun he => by
        have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
      exact mem_secondNeighbors.mpr ⟨hbw.symm, hnw, x, hxb.symm, hwx.symm⟩
    have hOx_N2b : Ox ⊆ secondNeighbors G b := fun u hu => by
      have huOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
      have hdu3 := hOw_dist3 u huOw
      have hub : u ≠ b := fun heq => by
        have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
      exact mem_secondNeighbors.mpr ⟨hub, (hOx_adj_zx u hu).2.1, zx, hbzx, (hOx_adj_zx u hu).1⟩
    have hOy_N2b : Oy ⊆ secondNeighbors G b := fun v hv => by
      have hvOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
      have hdv3 := hOw_dist3 v hvOw
      have hvb : v ≠ b := fun heq => by
        have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
      exact mem_secondNeighbors.mpr ⟨hvb, (hOy_adj_zy v hv).2.1, zy, hbzy, (hOy_adj_zy v hv).1⟩
    have hdisj_w : Disjoint ({w} : Finset α) (Ox ∪ Oy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rw [Finset.mem_singleton.mp hz1] at hz2
      rcases Finset.mem_union.mp hz2 with h1 | h1
      · have h1' := hOw_dist3 w (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
        rw [SimpleGraph.dist_self] at h1'; omega
      · have h1' := hOw_dist3 w (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
        rw [SimpleGraph.dist_self] at h1'; omega
    have hdisj_OxOy_sdiff : Disjoint Ox Oy := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hsub_b : {w} ∪ (Ox ∪ Oy) ⊆ secondNeighbors G b := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact hw_N2b
      · rcases Finset.mem_union.mp h2 with hu | hv
        · exact hOx_N2b hu
        · exact hOy_N2b hv
    have hc := (Finset.card_le_card hsub_b).trans hEb_le4
    rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_OxOy_sdiff,
      Finset.card_singleton] at hc
    omega
  have hq_N2zx : q ∈ secondNeighbors G zx := by
    have hex_Ox : ∃ u ∈ Ox, G.Adj u q := by
      by_contra hno
      push Not at hno
      have hsub_q : G.neighborFinset q ⊆ Oy ∪ Oxy := by
        intro v hv
        have hqv : G.Adj q v := (G.mem_neighborFinset q v).mp hv
        have hdv_le4 := hL5_empty v
        have hdv_ge3 : 3 ≤ G.dist w v := by
          have htri := h.dist_triangle (u := w) (v := v) (w := q)
          have hdqv := SimpleGraph.dist_eq_one_iff_adj.mpr hqv.symm
          omega
        have hdv3 : G.dist w v = 3 := by
          by_contra hne3
          have h4 := hL4_uniq v (by omega)
          rw [h4] at hqv; exact G.loopless.irrefl _ hqv
        have hvOw : v ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [hdv3]; decide⟩
        rw [hOw_eq_un] at hvOw
        by_cases hvOy : v ∈ Oy_all
        · by_cases hvOx : v ∈ Ox_all
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvOx, hvOy⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvOy, hvOx⟩)
        · have hvOx : v ∈ Ox_all := (Finset.mem_union.mp hvOw).resolve_right hvOy
          exact absurd hqv.symm (hno v (Finset.mem_sdiff.mpr ⟨hvOx, hvOy⟩))
      have hdisj : Disjoint Oy Oxy := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hqw : q ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hq_dist4; omega
      have hdeg_q := hdeg_ge4 q hqw
      have hc := Finset.card_le_card hsub_q
      rw [G.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj] at hc
      omega
    obtain ⟨u, huOx, huq⟩ := hex_Ox
    have hzx_q_ne : q ≠ zx := fun heq => by
      have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp); rw [← heq] at this; omega
    have hzx_q_nadj : ¬ G.Adj zx q := fun he => by
      have hle : G.dist w q ≤ 3 := by
        simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxzx (Walk.cons he .nil)))
      omega
    exact mem_secondNeighbors.mpr ⟨hzx_q_ne, hzx_q_nadj, u, (hOx_adj_zx u huOx).1, huq⟩
  have hw_N2zx : w ∈ secondNeighbors G zx := by
    have hne : w ≠ zx := fun heq => by
      have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
    have hn : ¬ G.Adj zx w := fun he => by
      have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm
      omega
    exact mem_secondNeighbors.mpr ⟨hne, hn, x, hxzx.symm, hwx.symm⟩
  have hy_N2zx : y ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show zx ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), fun he => hzx_y he.symm, x, hxzx.symm, hadj⟩
  have hb_N2zx : b ∈ secondNeighbors G zx :=
    mem_secondNeighbors.mpr ⟨hzx_b.symm, fun he => h_nadj_bzx he.symm, x, hxzx.symm, hxb⟩
  have hN2zx_eq : ({w, y, b, q} : Finset α) = secondNeighbors G zx := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hw_N2zx
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact hy_N2zx
        · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
          · exact hb_N2zx
          · rw [Finset.mem_singleton.mp hz''']; exact hq_N2zx
    · have h1 : b ∉ ({q} : Finset α) := by
        simp only [Finset.mem_singleton]
        intro heq
        have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp)
        rw [heq] at this; omega
      have h2 : y ∉ ({b, q} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hyb.ne, fun heq => ?_⟩
        rw [heq] at hdw_y; omega
      have h3 : w ∉ ({y, b, q} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hwy.ne, fun heq => ?_, fun heq => ?_⟩
        · have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
        · rw [← heq, SimpleGraph.dist_self] at hq_dist4; omega
      rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h1, Finset.card_singleton]
      exact hEzx_le4
  have hno_edge_OxOy : ∀ u ∈ Ox, ∀ v ∈ Oy, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hvOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
    have hdv3 := hOw_dist3 v hvOw
    have hv_ne_zx : v ≠ zx := fun heq => by
      have : G.dist w zx = 2 := (hd2_L2 zx).mpr (by simp); rw [← heq] at this; omega
    have hv_N2zx : v ∈ secondNeighbors G zx :=
      mem_secondNeighbors.mpr ⟨hv_ne_zx, (hOy_adj_zy v hv).2.2, u, (hOx_adj_zx u hu).1, huv⟩
    rw [← hN2zx_eq] at hv_N2zx
    rcases Finset.mem_insert.mp hv_N2zx with hv_w | hv'
    · rw [hv_w, SimpleGraph.dist_self] at hdv3; omega
    · rcases Finset.mem_insert.mp hv' with hv_y | hv''
      · rw [hv_y, hdw_y] at hdv3; omega
      · rcases Finset.mem_insert.mp hv'' with hv_b | hv'''
        · have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← hv_b] at this; omega
        · rw [Finset.mem_singleton.mp hv'''] at hdv3; omega
  have hbq_nadj : ¬ G.Adj b q := fun he => by
    have hle : G.dist y q ≤ 2 := by
      simpa using SimpleGraph.dist_le (Walk.cons hyb (Walk.cons he .nil))
    omega
  have hNb_sub : G.neighborFinset b ⊆ {x, y, zy} ∪ Oxy := by
    intro z hz
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hz
    have hdb2 : G.dist w b = 2 := (hd2_L2 b).mpr (by simp)
    have hdz_le4 := hL5_empty z
    have hzw : z ≠ w := fun heq => by
      rw [heq] at hbz; have := SimpleGraph.dist_eq_one_iff_adj.mpr hbz.symm; omega
    have hdz_pos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
    rcases Nat.lt_trichotomy (G.dist w z) 2 with h1 | h2 | hgt2
    · have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
      rcases Finset.mem_insert.mp hm with rfl | hz'
      · simp
      · rw [Finset.mem_singleton.mp hz']; simp
    · have hm : z ∈ ({zx, b, zy} : Finset α) := (hd2_L2 z).mp h2
      rcases Finset.mem_insert.mp hm with rfl | hz'
      · exact absurd hbz h_nadj_bzx
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact absurd hbz (G.loopless.irrefl _)
        · rw [Finset.mem_singleton.mp hz'']; simp
    · rcases eq_or_lt_of_le (by omega : 3 ≤ G.dist w z) with hdz3 | hdz4
      · have hzOw : z ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [← hdz3]; decide⟩
        rw [hOw_eq_un] at hzOw
        by_cases hzOx : z ∈ Ox_all
        · by_cases hzOy : z ∈ Oy_all
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzOx, hzOy⟩)
          · exact absurd hbz (hOx_adj_zx z (Finset.mem_sdiff.mpr ⟨hzOx, hzOy⟩)).2.1
        · have hzOy := (Finset.mem_union.mp hzOw).resolve_left hzOx
          exact absurd hbz (hOy_adj_zy z (Finset.mem_sdiff.mpr ⟨hzOy, hzOx⟩)).2.1
      · have h4 := hL4_uniq z (by omega)
        rw [h4] at hbz
        exact absurd hbz hbq_nadj
  have hbw : b ≠ w := fun heq => by
    have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
  have hdeg_b := hdeg_ge4 b hbw
  have hOxy_ge1 : 1 ≤ Oxy.card := by
    have hc := Finset.card_le_card hNb_sub
    have hu := Finset.card_union_le ({x, y, zy} : Finset α) Oxy
    have h3 : ({x, y, zy} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le x ({y, zy} : Finset α)
      rw [Finset.card_pair hyzy.ne] at this; exact this
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  have hOxy_eq1 : Oxy.card = 1 := by omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hOxy_eq1
  have hc_Oxy : c ∈ Oxy := by rw [hc_eq]; simp
  have hc_nadj_disj : ∀ s : Finset α, s ⊆ ({x, y, zy} : Finset α) → c ∉ s := fun s hs hcs => by
    have hcOw := (Finset.mem_inter.mp (Finset.mem_inter.mp hc_Oxy).1).1
    have hcd3 := hOw_dist3 c hcOw
    rcases Finset.mem_insert.mp (hs hcs) with rfl | hc'
    · rw [hdw_x] at hcd3; omega
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · rw [hdw_y] at hcd3; omega
      · rw [Finset.mem_singleton.mp hc''] at hcd3
        have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp); omega
  have hNb_full : G.neighborFinset b = {x, y, zy, c} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      have hm := hNb_sub hz
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · rcases Finset.mem_insert.mp h1' with rfl | h1''
          · simp
          · rw [Finset.mem_singleton.mp h1'']; simp
      · rw [hc_eq, Finset.mem_singleton] at h2; rw [h2]; simp
    · have h3 : ({x, y, zy} : Finset α).card = 3 := by
        have h1 : y ∉ ({zy} : Finset α) := by simp [hyzy.ne]
        have h2 : x ∉ ({y, zy} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxy, fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])⟩
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
      have hc_n : c ∉ ({x, y, zy} : Finset α) := hc_nadj_disj _ Finset.Subset.rfl
      have h4 : ({x, y, zy, c} : Finset α).card = 4 := by
        have hcomm : ({x, y, zy, c} : Finset α) = insert c ({x, y, zy} : Finset α) := by
          rw [Finset.pair_comm zy c, Finset.insert_comm y c, Finset.insert_comm x c]
        rw [hcomm, Finset.card_insert_of_notMem hc_n, h3]
      rw [G.card_neighborFinset_eq_degree, h4]
      exact hdeg_b
  have hbzy : G.Adj b zy := (G.mem_neighborFinset b zy).mp (by rw [hNb_full]; simp)
  have hbc : G.Adj b c := (G.mem_neighborFinset b c).mp (by rw [hNb_full]; simp)
  have hOx_eq2 : Ox.card = 2 := by omega
  have hOx_adj_c : ∀ u ∈ Ox, G.Adj u c := by
    intro u hu
    have huOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
    have hdu3 := hOw_dist3 u huOw
    have huc_n : u ≠ c := fun heq =>
      (Finset.mem_sdiff.mp hu).2 (heq ▸ (Finset.mem_inter.mp hc_Oxy).2)
    by_contra hnu
    have hsub_u : G.neighborFinset u ⊆ {zx, q} ∪ (Ox.erase u) := by
      intro z hz
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      have hdz_le4 := hL5_empty z
      have hzw : z ≠ w := fun heq => by
        rw [heq] at huz; have := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm; omega
      have hdz_pos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
      rcases Nat.lt_trichotomy (G.dist w z) 2 with h1 | h2 | hgt2
      · have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
        exfalso
        rcases Finset.mem_insert.mp hm with rfl | hz'
        · have : G.dist w u ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons huz.symm .nil))
          omega
        · rw [Finset.mem_singleton.mp hz'] at huz
          have : G.dist w u ≤ 2 := by
            simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons huz.symm .nil))
          omega
      · have hm : z ∈ ({zx, b, zy} : Finset α) := (hd2_L2 z).mp h2
        rcases Finset.mem_insert.mp hm with rfl | hz'
        · simp
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact absurd huz.symm (hOx_adj_zx u hu).2.1
          · rw [Finset.mem_singleton.mp hz''] at huz
            exact absurd huz.symm (hOx_adj_zx u hu).2.2
      · rcases eq_or_lt_of_le (by omega : 3 ≤ G.dist w z) with hdz3 | hdz4
        · have hzOw : z ∈ O_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by rw [← hdz3]; decide⟩
          rw [hOw_eq_un] at hzOw
          by_cases hzOy : z ∈ Oy_all
          · by_cases hzOx : z ∈ Ox_all
            · have hzOxy : z ∈ Oxy := Finset.mem_inter.mpr ⟨hzOx, hzOy⟩
              rw [hc_eq, Finset.mem_singleton] at hzOxy
              exact absurd (hzOxy ▸ huz) hnu
            · exact absurd huz (hno_edge_OxOy u hu z (Finset.mem_sdiff.mpr ⟨hzOy, hzOx⟩))
          · have hzOx := (Finset.mem_union.mp hzOw).resolve_right hzOy
            exact Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_sdiff.mpr ⟨hzOx, hzOy⟩⟩)
        · rw [hL4_uniq z (by omega)]; simp
    have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu3; omega
    have hdeg_u := hdeg_ge4 u huw
    have hc := Finset.card_le_card hsub_u
    have hu1 := Finset.card_union_le ({zx, q} : Finset α) (Ox.erase u)
    have h2 : ({zx, q} : Finset α).card ≤ 2 := Finset.card_le_two
    rw [G.card_neighborFinset_eq_degree] at hc
    rw [Finset.card_erase_of_mem hu] at hu1
    omega
  have hw_N2b : w ∈ secondNeighbors G b := by
    have hnw : ¬ G.Adj b w := fun he => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
    exact mem_secondNeighbors.mpr ⟨hbw.symm, hnw, x, hxb.symm, hwx.symm⟩
  have hOx_N2b : Ox ⊆ secondNeighbors G b := fun u hu => by
    have huOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
    have hdu3 := hOw_dist3 u huOw
    have hub : u ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    exact mem_secondNeighbors.mpr ⟨hub, (hOx_adj_zx u hu).2.1, c, hbc, (hOx_adj_c u hu).symm⟩
  have hOy_N2b : Oy ⊆ secondNeighbors G b := fun v hv => by
    have hvOw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
    have hdv3 := hOw_dist3 v hvOw
    have hvb : v ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    exact mem_secondNeighbors.mpr ⟨hvb, (hOy_adj_zy v hv).2.1, zy, hbzy, (hOy_adj_zy v hv).1⟩
  have hdisj_w : Disjoint ({w} : Finset α) (Ox ∪ Oy) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    rw [Finset.mem_singleton.mp hz1] at hz2
    rcases Finset.mem_union.mp hz2 with h1 | h1
    · have h1' := hOw_dist3 w (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
      rw [SimpleGraph.dist_self] at h1'; omega
    · have h1' := hOw_dist3 w (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
      rw [SimpleGraph.dist_self] at h1'; omega
  have hdisj_OxOy_sdiff : Disjoint Ox Oy := Finset.disjoint_left.mpr fun z h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsub_b : {w} ∪ (Ox ∪ Oy) ⊆ secondNeighbors G b := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · rw [Finset.mem_singleton.mp h1]; exact hw_N2b
    · rcases Finset.mem_union.mp h2 with hu | hv
      · exact hOx_N2b hu
      · exact hOy_N2b hv
  have hc := (Finset.card_le_card hsub_b).trans hEb_le4
  rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_OxOy_sdiff,
    Finset.card_singleton] at hc
  omega

/-- Auxiliary lemma for Case `(2, 1, 1)` when `σ(G) = 4`, `G.Adj x y`, and `G.Adj b z1`. -/
private lemma sigma_four_deg_two_adj_case_211_adj_z1 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    {w x y z1 z2 b zy : α} (hxy : x ≠ y)
    (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (hdeg_ge4 : ∀ v : α, v ≠ w → 4 ≤ G.degree v)
    (hBx_eq : G.neighborFinset x \ {w, y} = {z1, z2, b})
    (hBy_eq : G.neighborFinset y \ {w, x} = {b, zy})
    (hz12 : z1 ≠ z2) (hz1b : z1 ≠ b) (hz2b : z2 ≠ b) (hbzy : b ≠ zy)
    (hz1_zy : z1 ≠ zy) (hz2_zy : z2 ≠ zy)
    (h_adj_bz1 : G.Adj b z1)
    (hcard_ge : 12 ≤ Fintype.card α) : False := by
  classical
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdw_x : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
  have hdw_y : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
  have hxz1 : G.Adj x z1 := (G.mem_neighborFinset x z1).mp (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hxz2 : G.Adj x z2 := (G.mem_neighborFinset x z2).mp (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hz1_ny : ¬ G.Adj y z1 := fun he => by
    have hm : z1 ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z1).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1]), hxz1.ne.symm⟩⟩
    rw [hBy_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hz1b h1
    · exact hz1_zy (Finset.mem_singleton.mp h2)
  have hz2_ny : ¬ G.Adj y z2 := fun he => by
    have hm : z2 ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z2).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1]), hxz2.ne.symm⟩⟩
    rw [hBy_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hz2b h1
    · exact hz2_zy (Finset.mem_singleton.mp h2)
  have hzy_nx : ¬ G.Adj x zy := fun he => by
    have hm : zy ∈ G.neighborFinset x \ {w, y} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x zy).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [h1]), hyzy.ne.symm⟩⟩
    rw [hBx_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | hm'
    · exact hz1_zy h1.symm
    · rcases Finset.mem_insert.mp hm' with h2 | h3
      · exact hz2_zy h2.symm
      · exact hbzy (Finset.mem_singleton.mp h3).symm
  have hN2w_eq : ({z1, z2, b, zy} : Finset α) = secondNeighbors G w := by
    ext z
    constructor
    · intro hz
      have hdist2 : G.dist w z ≤ 2 := by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxz1 .nil))
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxz2 .nil))
          · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
            · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxb .nil))
            · rw [Finset.mem_singleton.mp hz''']
              simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hyzy .nil))
      have hzw : z ≠ w := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]
          exact fun h1 => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]
            exact fun h1 => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]
              exact fun h1 => (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
            · rw [Finset.mem_singleton.mp hz''']
              exact fun h1 => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [h1])
      have hzx : z ≠ x := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact hxz1.ne.symm
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]; exact hxz2.ne.symm
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]; exact hxb.ne.symm
            · rw [Finset.mem_singleton.mp hz''']
              exact fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])
      have hzy : z ≠ y := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]
          exact fun heq => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]
            exact fun heq => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]; exact hyb.ne.symm
            · rw [Finset.mem_singleton.mp hz''']; exact hyzy.ne.symm
      have hnwz : ¬ G.Adj w z := fun he => by
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr he
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hzx h1
        · exact hzy (Finset.mem_singleton.mp h2)
      have hpos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
      have hne1 : G.dist w z ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnwz
      exact mem_secondNeighbors_of_dist_eq_two h (by omega)
    · intro hz
      have hd2 := dist_eq_two_of_mem_secondNeighbors h hz
      have hm := dist_two_split_of_neighborFinset_pair h hxy hnbr hd2
      rw [hBx_eq, hBy_eq] at hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · rcases Finset.mem_insert.mp h1' with rfl | h1''
          · simp
          · rw [Finset.mem_singleton.mp h1'']; simp
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · simp
        · rw [Finset.mem_singleton.mp h2']; simp
  have hN2w_card : (secondNeighbors G w).card = 4 := by
    rw [← hN2w_eq]
    have h1 : b ∉ ({zy} : Finset α) := by simp [hbzy]
    have h2 : z2 ∉ ({b, zy} : Finset α) := by simp [hz2b, hz2_zy]
    have h3 : z1 ∉ ({z2, b, zy} : Finset α) := by simp [hz12, hz1b, hz1_zy]
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hd2_L2 : ∀ z : α, G.dist w z = 2 ↔ z ∈ ({z1, z2, b, zy} : Finset α) := fun z => by
    rw [hN2w_eq]; exact ⟨fun hd => mem_secondNeighbors_of_dist_eq_two h hd,
      fun hz => dist_eq_two_of_mem_secondNeighbors h hz⟩
  have hecc : ∀ v : α, G.dist w v ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2w_card, hσ4])
  let U : Finset α := Finset.univ.filter fun v => G.dist w v = 3
  have hcover_U : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ U) := by
    intro v _
    have hv3 := hecc v
    have hc4 : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
    rcases hc4 with h0 | h1 | h2 | h3
    · have hvw : v = w := ((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm; rw [hvw]; simp
    · have hwv := SimpleGraph.dist_eq_one_iff_adj.mp h1
      have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hm with rfl | h2
      · simp
      · rw [Finset.mem_singleton.mp h2]; simp
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_secondNeighbors_of_dist_eq_two h h2))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hU_ge5 : 5 ≤ U.card := by
    have hc := Finset.card_le_card hcover_U
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ U)
    have hu2 := Finset.card_union_le (secondNeighbors G w) U
    have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le w ({x, y} : Finset α)
      rw [Finset.card_pair hxy] at this; exact this
    rw [Finset.card_univ] at hc
    omega
  have hU_sub : ∀ u ∈ U, u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y := by
    intro u hu
    have hd3 := (Finset.mem_filter.mp hu).2
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
    rw [hd3] at hq
    have hlen1 : 1 ≤ q.length := by omega
    have hq_adj : G.Adj w (q.getVert 1) := by simpa using walk_getVert_adj_succ q 0 (by omega)
    have hm1 : q.getVert 1 ∈ ({x, y} : Finset α) := by
      rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
    rcases Finset.mem_insert.mp hm1 with hx1 | hy1
    · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hq hd3 hx1)
    · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
      exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hq hd3 (Finset.mem_singleton.mp hy1))
  let Ux : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
  let Uy : Finset α := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  let Uxy : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  have hU_sum : Ux.card + Uy.card + Uxy.card = U.card := by
    have hdisj1 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu1 hu2 =>
      (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
    have hdisj2 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h1 | h1
      · exact (Finset.mem_filter.mp h1).2.2 h2.2
      · exact (Finset.mem_filter.mp h1).2.1 h2.1
    have hunion : (Ux ∪ Uy) ∪ Uxy = U := by
      ext u
      constructor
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
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩))
        · by_cases hx_b : u ∈ secondNeighbors G x
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩))
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hEx_le4 : (secondNeighbors G x).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ x
  have hEy_le4 : (secondNeighbors G y).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ y
  have hEzy_le4 : (secondNeighbors G zy).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ zy
  have hEb_le4 : (secondNeighbors G b).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ b
  have hEz1_le4 : (secondNeighbors G z1).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ z1
  have hzy_N2x : zy ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq]), hzy_nx, y, hadj, hyzy⟩
  have hz1_N2y : z1 ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), hz1_ny, x, hadj.symm, hxz1⟩
  have hz2_N2y : z2 ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), hz2_ny, x, hadj.symm, hxz2⟩
  have hUxUxy_le3 : Ux.card + Uxy.card ≤ 3 := by
    have hdisj : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hzyn : zy ∉ Ux ∪ Uxy := fun hz => by
      have hzU : zy ∈ U := by
        rcases Finset.mem_union.mp hz with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have h3 := (Finset.mem_filter.mp hzU).2
      have h2 := (hd2_L2 zy).mpr (by simp)
      omega
    have hsub : insert zy (Ux ∪ Uxy) ⊆ secondNeighbors G x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hzy_N2x
      · rcases Finset.mem_union.mp hz' with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h1).2.1
    have hc := (Finset.card_le_card hsub).trans hEx_le4
    rw [Finset.card_insert_of_notMem hzyn, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hUyUxy_le2 : Uy.card + Uxy.card ≤ 2 := by
    have hdisj1 : Disjoint ({z1, z2} : Finset α) (Uy ∪ Uxy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have h3 := (Finset.mem_filter.mp hzU).2
      rcases Finset.mem_insert.mp hz1 with hzz1 | hz1'
      · rw [hzz1] at h3; have h2 := (hd2_L2 z1).mpr (by simp); omega
      · rw [Finset.mem_singleton.mp hz1'] at h3
        have h2 := (hd2_L2 z2).mpr (by simp); omega
    have hdisj2 : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : {z1, z2} ∪ (Uy ∪ Uxy) ⊆ secondNeighbors G y := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hz1_N2y
        · rw [Finset.mem_singleton.mp h1']; exact hz2_N2y
      · rcases Finset.mem_union.mp h2 with hu | hu
        · exact (Finset.mem_filter.mp hu).2.2
        · exact (Finset.mem_filter.mp hu).2.2
    have hc := (Finset.card_le_card hsub).trans hEy_le4
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hz12] at hc
    omega
  have hUx_eq3 : Ux.card = 3 := by omega
  have hUy_eq2 : Uy.card = 2 := by omega
  have hUxy_eq0 : Uxy.card = 0 := by omega
  have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hUxy_eq0
  have hU_eq_un : U = Ux ∪ Uy := by
    ext u
    constructor
    · intro hu
      rcases hU_sub u hu with hx | hy
      · by_cases hy' : u ∈ secondNeighbors G y
        · have : u ∈ Uxy := Finset.mem_filter.mpr ⟨hu, hx, hy'⟩
          rw [hUxy_empty] at this; simp at this
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hx, hy'⟩)
      · by_cases hx' : u ∈ secondNeighbors G x
        · have : u ∈ Uxy := Finset.mem_filter.mpr ⟨hu, hx', hy⟩
          rw [hUxy_empty] at this; simp at this
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx', hy⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
  have hUx_n_by : ∀ u ∈ Ux, ¬ G.Adj b u ∧ ¬ G.Adj zy u := by
    intro u hu
    obtain ⟨huU, _, hu_nN2y⟩ := Finset.mem_filter.mp hu
    have hdu3 := (Finset.mem_filter.mp huU).2
    have huy : u ≠ y := fun heq => by rw [heq, hdw_y] at hdu3; omega
    have hnyu : ¬ G.Adj y u := fun he => by
      have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he .nil))
      omega
    exact ⟨fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnyu, b, hyb, he⟩),
      fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnyu, zy, hyzy, he⟩)⟩
  have hUy_props : ∀ v ∈ Uy, G.Adj zy v ∧ ¬ G.Adj b v ∧ ¬ G.Adj z1 v ∧ ¬ G.Adj z2 v ∧
      2 ≤ (G.neighborFinset v ∩ Ux).card := by
    intro v hv
    obtain ⟨hvU, hv_nN2x, hvN2y⟩ := Finset.mem_filter.mp hv
    have hdv3 := (Finset.mem_filter.mp hvU).2
    have hvx : v ≠ x := fun heq => by rw [heq, hdw_x] at hdv3; omega
    have hvy : v ≠ y := fun heq => by rw [heq, hdw_y] at hdv3; omega
    have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdv3; omega
    have hnxv : ¬ G.Adj x v := fun he => by
      have : G.dist w v ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he .nil))
      omega
    have hbv : ¬ G.Adj b v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, b, hxb, he⟩)
    have hz1v : ¬ G.Adj z1 v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, z1, hxz1, he⟩)
    have hz2v : ¬ G.Adj z2 v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, z2, hxz2, he⟩)
    obtain ⟨_, _, c, hyc, hcv⟩ := mem_secondNeighbors.mp hvN2y
    have hcw : c ≠ w := fun heq => by
      rw [heq] at hcv; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcv |>.le; omega
    have hcx : c ≠ x := fun heq => by
      rw [heq] at hcv; have : G.dist w v ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hcv .nil))
      omega
    have hcBy : c ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y c).mpr hyc, by simp [hcw, hcx]⟩
    rw [hBy_eq] at hcBy
    have hzy_v : G.Adj zy v := by
      rcases Finset.mem_insert.mp hcBy with rfl | hc'
      · exact absurd hcv hbv
      · rw [Finset.mem_singleton.mp hc'] at hcv; exact hcv
    have hsub_v : G.neighborFinset v ⊆ (insert zy (Uy.erase v)) ∪ (G.neighborFinset v ∩ Ux) := by
      intro z hz
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
      have hdz_le3 := hecc z
      have hzw : z ≠ w := fun heq => by
        rw [heq] at hvz; have := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm; omega
      have hzx' : z ≠ x := fun heq => by
        rw [heq] at hvz; have : G.dist w v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hvz.symm .nil))
        omega
      have hzy' : z ≠ y := fun heq => by
        rw [heq] at hvz; have : G.dist w v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hvz.symm .nil))
        omega
      have hdz_ge2 : 2 ≤ G.dist w z := by
        by_contra hlt2
        have h1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
        have hwz := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hzx' h1
        · exact hzy' (Finset.mem_singleton.mp h2)
      rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz3
      · have hm := (hd2_L2 z).mp hdz2.symm
        rcases Finset.mem_insert.mp hm with rfl | hz'
        · exact absurd hvz.symm hz1v
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact absurd hvz.symm hz2v
          · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
            · exact absurd hvz.symm hbv
            · rw [Finset.mem_singleton.mp hz''']; simp
      · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hU_eq_un] at hzU
        rcases Finset.mem_union.mp hzU with hzUx | hzUy
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzUx⟩)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hvz.ne.symm, hzUy⟩))
    have hdeg_v := hdeg_ge4 v hvw
    have hc := Finset.card_le_card hsub_v
    have hu := Finset.card_union_le (insert zy (Uy.erase v)) (G.neighborFinset v ∩ Ux)
    have h_ins := Finset.card_insert_le zy (Uy.erase v)
    rw [G.card_neighborFinset_eq_degree] at hc
    rw [Finset.card_erase_of_mem hv, hUy_eq2] at h_ins
    have h2_inter : 2 ≤ (G.neighborFinset v ∩ Ux).card := by linarith
    exact ⟨hzy_v, hbv, hz1v, hz2v, h2_inter⟩
  let Uhit : Finset α := Ux.filter fun u => ∃ v ∈ Uy, G.Adj u v
  have hUhit_ge2 : 2 ≤ Uhit.card := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < Uy.card)
    have hsub : G.neighborFinset v₀ ∩ Ux ⊆ Uhit := by
      intro u hu
      obtain ⟨hvu, huUx⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_filter.mpr ⟨huUx, v₀, hv₀, ((G.mem_neighborFinset v₀ u).mp hvu).symm⟩
    have := (hUy_props v₀ hv₀).2.2.2.2
    exact le_trans this (Finset.card_le_card hsub)
  have hUhit_N2zy : Uhit ⊆ secondNeighbors G zy := by
    intro u hu
    obtain ⟨huUx, v, hvUy, huv⟩ := Finset.mem_filter.mp hu
    have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp huUx).1).2
    have hu_zy : u ≠ zy := fun heq => by
      have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp); rw [← heq] at this; omega
    exact mem_secondNeighbors.mpr ⟨hu_zy, (hUx_n_by u huUx).2, v, (hUy_props v hvUy).1, huv.symm⟩
  have hw_N2zy : w ∈ secondNeighbors G zy := by
    have hzw : w ≠ zy := fun heq => by
      have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
    have hnw : ¬ G.Adj zy w := fun he => by
      have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
    exact mem_secondNeighbors.mpr ⟨hzw, hnw, y, hyzy.symm, hwy.symm⟩
  have hx_N2zy : x ∈ secondNeighbors G zy :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq]), fun he => hzy_nx he.symm, y, hyzy.symm, hadj.symm⟩
  have hUhit_eq2 : Uhit.card = 2 := by
    have hdisj : Disjoint ({w, x} : Finset α) Uhit := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzU := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
      have h3 := (Finset.mem_filter.mp hzU).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rw [SimpleGraph.dist_self] at h3; omega
      · rw [Finset.mem_singleton.mp hz1', hdw_x] at h3; omega
    have hsub : {w, x} ∪ Uhit ⊆ secondNeighbors G zy := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hw_N2zy
        · rw [Finset.mem_singleton.mp h1']; exact hx_N2zy
      · exact hUhit_N2zy h2
    have hc := (Finset.card_le_card hsub).trans hEzy_le4
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hwx.ne] at hc
    omega
  have hN2zy_full : {w, x} ∪ Uhit = secondNeighbors G zy := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hw_N2zy
        · rw [Finset.mem_singleton.mp h1']; exact hx_N2zy
      · exact hUhit_N2zy h2
    · have hdisj : Disjoint ({w, x} : Finset α) Uhit := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1).2
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · rw [SimpleGraph.dist_self] at h3; omega
        · rw [Finset.mem_singleton.mp hz1', hdw_x] at h3; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hwx.ne, hUhit_eq2]
      exact hEzy_le4
  have hzy_b : G.Adj zy b := by
    by_contra hnb
    have hb_N2zy : b ∈ secondNeighbors G zy :=
      mem_secondNeighbors.mpr ⟨hbzy, hnb, y, hyzy.symm, hyb⟩
    rw [← hN2zy_full] at hb_N2zy
    have hdb2 := (hd2_L2 b).mpr (by simp)
    rcases Finset.mem_union.mp hb_N2zy with h1 | h2
    · rcases Finset.mem_insert.mp h1 with hbw_eq | h1'
      · rw [hbw_eq, SimpleGraph.dist_self] at hdb2; omega
      · rw [Finset.mem_singleton.mp h1', hdw_x] at hdb2; omega
    · have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
      omega
  have hex_u0 : ∃ u0 ∈ Ux, u0 ∉ Uhit := by
    by_contra hno
    push Not at hno
    have hsub : Ux ⊆ Uhit := hno
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u0, hu0_Ux, hu0_nHit⟩ := hex_u0
  have hu0_nUy : ∀ v ∈ Uy, ¬ G.Adj u0 v := fun v hv hadj =>
    hu0_nHit (Finset.mem_filter.mpr ⟨hu0_Ux, v, hv, hadj⟩)
  have hu0_adj12 : G.Adj u0 z1 ∧ G.Adj u0 z2 := by
    have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
    have hu0w : u0 ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu3; omega
    have hu0x : u0 ≠ x := fun heq => by rw [heq, hdw_x] at hdu3; omega
    have hu0y : u0 ≠ y := fun heq => by rw [heq, hdw_y] at hdu3; omega
    have hsub_u0 : G.neighborFinset u0 ⊆ {z1, z2} ∪ (Ux.erase u0) := by
      intro z hz
      have hu0z : G.Adj u0 z := (G.mem_neighborFinset u0 z).mp hz
      have hdz_le3 := hecc z
      have hzw : z ≠ w := fun heq => by
        rw [heq] at hu0z; have := SimpleGraph.dist_eq_one_iff_adj.mpr hu0z.symm; omega
      have hzx' : z ≠ x := fun heq => by
        rw [heq] at hu0z; have : G.dist w u0 ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hu0z.symm .nil))
        omega
      have hzy' : z ≠ y := fun heq => by
        rw [heq] at hu0z; have : G.dist w u0 ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hu0z.symm .nil))
        omega
      have hdz_ge2 : 2 ≤ G.dist w z := by
        by_contra hlt2
        have h1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
        have hwz := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hzx' h1
        · exact hzy' (Finset.mem_singleton.mp h2)
      rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz3
      · have hm := (hd2_L2 z).mp hdz2.symm
        rcases Finset.mem_insert.mp hm with rfl | hz'
        · simp
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · simp
          · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
            · exact absurd hu0z.symm (hUx_n_by u0 hu0_Ux).1
            · rw [Finset.mem_singleton.mp hz'''] at hu0z
              exact absurd hu0z.symm (hUx_n_by u0 hu0_Ux).2
      · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hU_eq_un] at hzU
        rcases Finset.mem_union.mp hzU with hzUx | hzUy
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hu0z.ne.symm, hzUx⟩)
        · exact absurd hu0z (hu0_nUy z hzUy)
    have hdisj : Disjoint ({z1, z2} : Finset α) (Ux.erase u0) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2).1).2
      rcases Finset.mem_insert.mp hz1 with hzz1 | hz1'
      · rw [hzz1] at h3; have h2 := (hd2_L2 z1).mpr (by simp); omega
      · rw [Finset.mem_singleton.mp hz1'] at h3
        have h2 := (hd2_L2 z2).mpr (by simp); omega
    have hdeg_u0 := hdeg_ge4 u0 hu0w
    have hsub_eq : G.neighborFinset u0 = {z1, z2} ∪ (Ux.erase u0) := by
      refine Finset.eq_of_subset_of_card_le hsub_u0 ?_
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hz12,
        Finset.card_erase_of_mem hu0_Ux, hUx_eq3, G.card_neighborFinset_eq_degree]
      exact hdeg_u0
    refine ⟨(G.mem_neighborFinset u0 z1).mp (by rw [hsub_eq]; simp),
      (G.mem_neighborFinset u0 z2).mp (by rw [hsub_eq]; simp)⟩
  have hw_N2b : w ∈ secondNeighbors G b := by
    have hbw : w ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
    have hnw : ¬ G.Adj b w := fun he => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp)
      have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
    exact mem_secondNeighbors.mpr ⟨hbw, hnw, x, hxb.symm, hwx.symm⟩
  have hu0_N2b : u0 ∈ secondNeighbors G b := by
    have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
    have hu0b : u0 ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    exact mem_secondNeighbors.mpr ⟨hu0b, (hUx_n_by u0 hu0_Ux).1, z1, h_adj_bz1, hu0_adj12.1.symm⟩
  have hUy_N2b : Uy ⊆ secondNeighbors G b := fun v hv => by
    have hdv3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvb : v ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    exact mem_secondNeighbors.mpr ⟨hvb, (hUy_props v hv).2.1, zy, hzy_b.symm, (hUy_props v hv).1⟩
  have hN2b_full : ({w, u0} : Finset α) ∪ Uy = secondNeighbors G b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hw_N2b
        · rw [Finset.mem_singleton.mp h1']; exact hu0_N2b
      · exact hUy_N2b h2
    · have hdisj : Disjoint ({w, u0} : Finset α) Uy := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        rcases Finset.mem_insert.mp hz1 with rfl | hz1'
        · have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
          rw [SimpleGraph.dist_self] at h3; omega
        · rw [Finset.mem_singleton.mp hz1'] at hz2
          exact (Finset.mem_filter.mp hz2).2.1 (Finset.mem_filter.mp hu0_Ux).2.1
      have hne_wu0 : w ≠ u0 := fun heq => by
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
        rw [← heq, SimpleGraph.dist_self] at h3; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_wu0, hUy_eq2]
      exact hEb_le4
  have hz1_nUx_er : ∀ u' ∈ Ux.erase u0, ¬ G.Adj z1 u' := by
    intro u' hu' hadj'
    have hu'_ne_u0 : u' ≠ u0 := (Finset.mem_erase.mp hu').1
    have hu'Ux : u' ∈ Ux := (Finset.mem_erase.mp hu').2
    have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu'Ux).1).2
    have hu'b : u' ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    have hu'_N2b : u' ∈ secondNeighbors G b :=
      mem_secondNeighbors.mpr ⟨hu'b, (hUx_n_by u' hu'Ux).1, z1, h_adj_bz1, hadj'⟩
    rw [← hN2b_full] at hu'_N2b
    rcases Finset.mem_union.mp hu'_N2b with h1 | h2
    · rcases Finset.mem_insert.mp h1 with heq | h1'
      · rw [heq, SimpleGraph.dist_self] at hdu3; omega
      · exact hu'_ne_u0 (Finset.mem_singleton.mp h1')
    · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hu'Ux).2.1
  have hz1_nzy : ¬ G.Adj z1 zy := by
    intro hadj'
    have hu0_N2zy : u0 ∈ secondNeighbors G zy := by
      have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
      have hu0_zy : u0 ≠ zy := fun heq => by
        have : G.dist w zy = 2 := (hd2_L2 zy).mpr (by simp); rw [← heq] at this; omega
      exact mem_secondNeighbors.mpr ⟨hu0_zy, (hUx_n_by u0 hu0_Ux).2, z1, hadj'.symm, hu0_adj12.1.symm⟩
    rw [← hN2zy_full] at hu0_N2zy
    rcases Finset.mem_union.mp hu0_N2zy with h1 | h2
    · have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
      rcases Finset.mem_insert.mp h1 with heq | h1'
      · rw [heq, SimpleGraph.dist_self] at hdu3; omega
      · rw [Finset.mem_singleton.mp h1', hdw_x] at hdu3; omega
    · exact hu0_nHit h2
  have hz1_sub : G.neighborFinset z1 ⊆ {x, b, z2, u0} := by
    intro z hz
    have hz1z : G.Adj z1 z := (G.mem_neighborFinset z1 z).mp hz
    have hdz_le3 := hecc z
    have hdz1 : G.dist w z1 = 2 := (hd2_L2 z1).mpr (by simp)
    have hzw : z ≠ w := fun heq => by
      rw [heq] at hz1z; have := SimpleGraph.dist_eq_one_iff_adj.mpr hz1z.symm; omega
    have hdz_pos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
    rcases Nat.lt_trichotomy (G.dist w z) 2 with h1 | h2 | hgt2
    · have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · simp
      · rw [Finset.mem_singleton.mp hm'] at hz1z
        exact absurd hz1z.symm hz1_ny
    · have hm := (hd2_L2 z).mp h2
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact absurd hz1z (G.loopless.irrefl _)
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · simp
        · rcases Finset.mem_insert.mp hm'' with rfl | hm'''
          · simp
          · rw [Finset.mem_singleton.mp hm'''] at hz1z
            exact absurd hz1z hz1_nzy
    · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hU_eq_un] at hzU
      rcases Finset.mem_union.mp hzU with hzUx | hzUy
      · by_cases hzu0 : z = u0
        · rw [hzu0]; simp
        · exact absurd hz1z (hz1_nUx_er z (Finset.mem_erase.mpr ⟨hzu0, hzUx⟩))
      · exact absurd hz1z (hUy_props z hzUy).2.2.1
  have hz1_w : z1 ≠ w := fun heq => by
    have : G.dist w z1 = 2 := (hd2_L2 z1).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
  have hdeg_z1 := hdeg_ge4 z1 hz1_w
  have hz1_z2 : G.Adj z1 z2 := by
    by_contra hnz2
    have hsub' : G.neighborFinset z1 ⊆ {x, b, u0} := fun z hz => by
      have hm := hz1_sub hz
      rcases Finset.mem_insert.mp hm with rfl | h1
      · simp
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact absurd hz (by simp [G.mem_neighborFinset, hnz2])
          · rw [Finset.mem_singleton.mp h3]; simp
    have hc := Finset.card_le_card hsub'
    have h3 : ({x, b, u0} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le x ({b, u0} : Finset α)
      have h2 : ({b, u0} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  by_cases hbz2 : G.Adj b z2
  · obtain ⟨u1, hu1_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu0_Ux, hUx_eq3]; omega : 0 < (Ux.erase u0).card)
    have hu1_Ux := (Finset.mem_erase.mp hu1_er).2
    have hu1_ne_u0 := (Finset.mem_erase.mp hu1_er).1
    have hu1_N2x := (Finset.mem_filter.mp hu1_Ux).2.1
    obtain ⟨_, _, c, hxc, hcu1⟩ := mem_secondNeighbors.mp hu1_N2x
    have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1_Ux).1).2
    have hcw : c ≠ w := fun heq => by
      rw [heq] at hcu1; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcu1 |>.le; omega
    have hcy : c ≠ y := fun heq => by
      rw [heq] at hcu1; have : G.dist w u1 ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hcu1 .nil))
      omega
    have hcBx : c ∈ G.neighborFinset x \ {w, y} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x c).mpr hxc, by simp [hcw, hcy]⟩
    rw [hBx_eq] at hcBx
    have hz2_u1 : G.Adj z2 u1 := by
      rcases Finset.mem_insert.mp hcBx with hcz1 | hc'
      · rw [hcz1] at hcu1; exact absurd hcu1 (hz1_nUx_er u1 hu1_er)
      · rcases Finset.mem_insert.mp hc' with hcz2 | hc''
        · rw [hcz2] at hcu1; exact hcu1
        · rw [Finset.mem_singleton.mp hc''] at hcu1
          exact absurd hcu1 (hUx_n_by u1 hu1_Ux).1
    have hu1b : u1 ≠ b := fun heq => by
      have : G.dist w b = 2 := (hd2_L2 b).mpr (by simp); rw [← heq] at this; omega
    have hu1_N2b : u1 ∈ secondNeighbors G b :=
      mem_secondNeighbors.mpr ⟨hu1b, (hUx_n_by u1 hu1_Ux).1, z2, hbz2, hz2_u1⟩
    rw [← hN2b_full] at hu1_N2b
    rcases Finset.mem_union.mp hu1_N2b with h1 | h2
    · rcases Finset.mem_insert.mp h1 with heq | h1'
      · rw [heq, SimpleGraph.dist_self] at hdu3; omega
      · exact hu1_ne_u0 (Finset.mem_singleton.mp h1')
    · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hu1_Ux).2.1
  · have hz2_N2b : z2 ∈ secondNeighbors G b :=
      mem_secondNeighbors.mpr ⟨hz2b, hbz2, z1, h_adj_bz1, hz1_z2⟩
    rw [← hN2b_full] at hz2_N2b
    have hdz2 : G.dist w z2 = 2 := (hd2_L2 z2).mpr (by simp)
    rcases Finset.mem_union.mp hz2_N2b with h1 | h2
    · rcases Finset.mem_insert.mp h1 with heq | h1'
      · rw [heq, SimpleGraph.dist_self] at hdz2; omega
      · rw [Finset.mem_singleton.mp h1'] at hdz2
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0_Ux).1).2
        omega
    · have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega

/-- Helper for Case `(2, 1, 1)` when `σ(G) = 4`, `G.Adj x y`. -/
private lemma sigma_four_deg_two_adj_case_211 [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    {w x y z1 z2 b zy : α} (hxy : x ≠ y)
    (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y)
    (hdeg_ge4 : ∀ v : α, v ≠ w → 4 ≤ G.degree v)
    (hBx_eq : G.neighborFinset x \ {w, y} = {z1, z2, b})
    (hBy_eq : G.neighborFinset y \ {w, x} = {b, zy})
    (hz12 : z1 ≠ z2) (hz1b : z1 ≠ b) (hz2b : z2 ≠ b) (hbzy : b ≠ zy)
    (hz1_zy : z1 ≠ zy) (hz2_zy : z2 ≠ zy)
    (hcard_ge : 12 ≤ Fintype.card α) : False := by
  classical
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hdw_x : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
  have hdw_y : G.dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
  have hxz1 : G.Adj x z1 := (G.mem_neighborFinset x z1).mp (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hxz2 : G.Adj x z2 := (G.mem_neighborFinset x z2).mp (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hxb : G.Adj x b := (G.mem_neighborFinset x b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).1
  have hyb : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).1
  have hz1_ny : ¬ G.Adj y z1 := fun he => by
    have hm : z1 ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z1).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1]), hxz1.ne.symm⟩⟩
    rw [hBy_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hz1b h1
    · exact hz1_zy (Finset.mem_singleton.mp h2)
  have hz2_ny : ¬ G.Adj y z2 := fun he => by
    have hm : z2 ∈ G.neighborFinset y \ {w, x} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z2).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1]), hxz2.ne.symm⟩⟩
    rw [hBy_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hz2b h1
    · exact hz2_zy (Finset.mem_singleton.mp h2)
  have hzy_nx : ¬ G.Adj x zy := fun he => by
    have hm : zy ∈ G.neighborFinset x \ {w, y} :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x zy).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [h1]), hyzy.ne.symm⟩⟩
    rw [hBx_eq] at hm
    rcases Finset.mem_insert.mp hm with h1 | hm'
    · exact hz1_zy h1.symm
    · rcases Finset.mem_insert.mp hm' with h2 | h3
      · exact hz2_zy h2.symm
      · exact hbzy (Finset.mem_singleton.mp h3).symm
  have hN2w_eq : ({z1, z2, b, zy} : Finset α) = secondNeighbors G w := by
    ext z
    constructor
    · intro hz
      have hdist2 : G.dist w z ≤ 2 := by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxz1 .nil))
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxz2 .nil))
          · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
            · simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hxb .nil))
            · rw [Finset.mem_singleton.mp hz''']
              simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hyzy .nil))
      have hzw : z ≠ w := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]
          exact fun h1 => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]
            exact fun h1 => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]
              exact fun h1 => (Finset.mem_sdiff.mp (show b ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [h1])
            · rw [Finset.mem_singleton.mp hz''']
              exact fun h1 => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [h1])
      have hzx : z ≠ x := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact hxz1.ne.symm
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]; exact hxz2.ne.symm
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]; exact hxb.ne.symm
            · rw [Finset.mem_singleton.mp hz''']
              exact fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq])
      have hzy : z ≠ y := by
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]
          exact fun heq => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
        · rcases Finset.mem_insert.mp hz' with hz2 | hz''
          · rw [hz2]
            exact fun heq => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq])
          · rcases Finset.mem_insert.mp hz'' with hzb | hz'''
            · rw [hzb]; exact hyb.ne.symm
            · rw [Finset.mem_singleton.mp hz''']; exact hyzy.ne.symm
      have hnwz : ¬ G.Adj w z := fun he => by
        have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr he
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hzx h1
        · exact hzy (Finset.mem_singleton.mp h2)
      have hpos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
      have hne1 : G.dist w z ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnwz
      exact mem_secondNeighbors_of_dist_eq_two h (by omega)
    · intro hz
      have hd2 := dist_eq_two_of_mem_secondNeighbors h hz
      have hm := dist_two_split_of_neighborFinset_pair h hxy hnbr hd2
      rw [hBx_eq, hBy_eq] at hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp
        · rcases Finset.mem_insert.mp h1' with rfl | h1''
          · simp
          · rw [Finset.mem_singleton.mp h1'']; simp
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · simp
        · rw [Finset.mem_singleton.mp h2']; simp
  have hN2w_card : (secondNeighbors G w).card = 4 := by
    rw [← hN2w_eq]
    have h1 : b ∉ ({zy} : Finset α) := by simp [hbzy]
    have h2 : z2 ∉ ({b, zy} : Finset α) := by simp [hz2b, hz2_zy]
    have h3 : z1 ∉ ({z2, b, zy} : Finset α) := by simp [hz12, hz1b, hz1_zy]
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hd2_L2 : ∀ z : α, G.dist w z = 2 ↔ z ∈ ({z1, z2, b, zy} : Finset α) := fun z => by
    rw [hN2w_eq]; exact ⟨fun hd => mem_secondNeighbors_of_dist_eq_two h hd,
      fun hz => dist_eq_two_of_mem_secondNeighbors h hz⟩
  have hecc : ∀ v : α, G.dist w v ≤ 3 :=
    ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2w_card, hσ4])
  let U : Finset α := Finset.univ.filter fun v => G.dist w v = 3
  have hcover_U : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ U) := by
    intro v _
    have hv3 := hecc v
    have hc4 : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
    rcases hc4 with h0 | h1 | h2 | h3
    · have hvw : v = w := ((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm; rw [hvw]; simp
    · have hwv := SimpleGraph.dist_eq_one_iff_adj.mp h1
      have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
      rcases Finset.mem_insert.mp hm with rfl | h2
      · simp
      · rw [Finset.mem_singleton.mp h2]; simp
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_secondNeighbors_of_dist_eq_two h h2))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hU_ge5 : 5 ≤ U.card := by
    have hc := Finset.card_le_card hcover_U
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ U)
    have hu2 := Finset.card_union_le (secondNeighbors G w) U
    have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le w ({x, y} : Finset α)
      rw [Finset.card_pair hxy] at this; exact this
    rw [Finset.card_univ] at hc
    omega
  have hU_sub : ∀ u ∈ U, u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y := by
    intro u hu
    have hd3 := (Finset.mem_filter.mp hu).2
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w u
    rw [hd3] at hq
    have hlen1 : 1 ≤ q.length := by omega
    have hq_adj : G.Adj w (q.getVert 1) := by simpa using walk_getVert_adj_succ q 0 (by omega)
    have hm1 : q.getVert 1 ∈ ({x, y} : Finset α) := by
      rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
    rcases Finset.mem_insert.mp hm1 with hx1 | hy1
    · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hq hd3 hx1)
    · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
      exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hq hd3 (Finset.mem_singleton.mp hy1))
  let Ux : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
  let Uy : Finset α := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  let Uxy : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y
  have hU_sum : Ux.card + Uy.card + Uxy.card = U.card := by
    have hdisj1 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu1 hu2 =>
      (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
    have hdisj2 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h1 | h1
      · exact (Finset.mem_filter.mp h1).2.2 h2.2
      · exact (Finset.mem_filter.mp h1).2.1 h2.1
    have hunion : (Ux ∪ Uy) ∪ Uxy = U := by
      ext u
      constructor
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
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩))
        · by_cases hx_b : u ∈ secondNeighbors G x
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩))
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hEx_le4 : (secondNeighbors G x).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ x
  have hEy_le4 : (secondNeighbors G y).card ≤ 4 := by
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ y
  have hzy_N2x : zy ∈ secondNeighbors G x :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show zy ∈ G.neighborFinset y \ {w, x} from by rw [hBy_eq]; simp)).2 (by simp [heq]), hzy_nx, y, hadj, hyzy⟩
  have hz1_N2y : z1 ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show z1 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), hz1_ny, x, hadj.symm, hxz1⟩
  have hz2_N2y : z2 ∈ secondNeighbors G y :=
    mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp (show z2 ∈ G.neighborFinset x \ {w, y} from by rw [hBx_eq]; simp)).2 (by simp [heq]), hz2_ny, x, hadj.symm, hxz2⟩
  have hUxUxy_le3 : Ux.card + Uxy.card ≤ 3 := by
    have hdisj : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hzyn : zy ∉ Ux ∪ Uxy := fun hz => by
      have hzU : zy ∈ U := by
        rcases Finset.mem_union.mp hz with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have h3 := (Finset.mem_filter.mp hzU).2
      have h2 := (hd2_L2 zy).mpr (by simp)
      omega
    have hsub : insert zy (Ux ∪ Uxy) ⊆ secondNeighbors G x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hzy_N2x
      · rcases Finset.mem_union.mp hz' with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h1).2.1
    have hc := (Finset.card_le_card hsub).trans hEx_le4
    rw [Finset.card_insert_of_notMem hzyn, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hUyUxy_le2 : Uy.card + Uxy.card ≤ 2 := by
    have hdisj1 : Disjoint ({z1, z2} : Finset α) (Uy ∪ Uxy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h1).1
      have h3 := (Finset.mem_filter.mp hzU).2
      rcases Finset.mem_insert.mp hz1 with hzz1 | hz1'
      · rw [hzz1] at h3; have h2 := (hd2_L2 z1).mpr (by simp); omega
      · rw [Finset.mem_singleton.mp hz1'] at h3
        have h2 := (hd2_L2 z2).mpr (by simp); omega
    have hdisj2 : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hsub : {z1, z2} ∪ (Uy ∪ Uxy) ⊆ secondNeighbors G y := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact hz1_N2y
        · rw [Finset.mem_singleton.mp h1']; exact hz2_N2y
      · rcases Finset.mem_union.mp h2 with hu | hu
        · exact (Finset.mem_filter.mp hu).2.2
        · exact (Finset.mem_filter.mp hu).2.2
    have hc := (Finset.card_le_card hsub).trans hEy_le4
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_pair hz12] at hc
    omega
  have hUxy_eq0 : Uxy.card = 0 := by omega
  have hUxy_empty : Uxy = ∅ := Finset.card_eq_zero.mp hUxy_eq0
  have hU_eq_un : U = Ux ∪ Uy := by
    ext u
    constructor
    · intro hu
      rcases hU_sub u hu with hx | hy
      · by_cases hy' : u ∈ secondNeighbors G y
        · have : u ∈ Uxy := Finset.mem_filter.mpr ⟨hu, hx, hy'⟩
          rw [hUxy_empty] at this; simp at this
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hx, hy'⟩)
      · by_cases hx' : u ∈ secondNeighbors G x
        · have : u ∈ Uxy := Finset.mem_filter.mpr ⟨hu, hx', hy⟩
          rw [hUxy_empty] at this; simp at this
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx', hy⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
  have hNb_sub : G.neighborFinset b ⊆ {x, y, zy, z1, z2} := by
    intro z hz
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hz
    have hdb2 := (hd2_L2 b).mpr (by simp)
    have hdz_le3 := hecc z
    have hzw : z ≠ w := fun heq => by
      rw [heq] at hbz; have := SimpleGraph.dist_eq_one_iff_adj.mpr hbz.symm; omega
    have hdz_pos : 0 < G.dist w z := h.pos_dist_of_ne hzw.symm
    rcases Nat.lt_trichotomy (G.dist w z) 2 with h1 | h2 | hgt2
    · have hwz : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · simp
      · rw [Finset.mem_singleton.mp hm']; simp
    · have hm := (hd2_L2 z).mp h2
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · simp
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · simp
        · rcases Finset.mem_insert.mp hm'' with rfl | hm'''
          · exact absurd hbz (G.loopless.irrefl _)
          · rw [Finset.mem_singleton.mp hm''']; simp
    · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hU_eq_un] at hzU
      exfalso
      rcases Finset.mem_union.mp hzU with hzUx | hzUy
      · obtain ⟨hzU', _, hz_nN2y⟩ := Finset.mem_filter.mp hzUx
        have hdz3 := (Finset.mem_filter.mp hzU').2
        have hzy' : z ≠ y := fun heq => by rw [heq, hdw_y] at hdz3; omega
        have hnyz : ¬ G.Adj y z := fun he => by
          have : G.dist w z ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he .nil))
          omega
        exact hz_nN2y (mem_secondNeighbors.mpr ⟨hzy', hnyz, b, hyb, hbz⟩)
      · obtain ⟨hzU', hz_nN2x, _⟩ := Finset.mem_filter.mp hzUy
        have hdz3 := (Finset.mem_filter.mp hzU').2
        have hzx' : z ≠ x := fun heq => by rw [heq, hdw_x] at hdz3; omega
        have hnxz : ¬ G.Adj x z := fun he => by
          have : G.dist w z ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he .nil))
          omega
        exact hz_nN2x (mem_secondNeighbors.mpr ⟨hzx', hnxz, b, hxb, hbz⟩)
  have hbw : b ≠ w := fun heq => by
    have := (hd2_L2 b).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
  have hdeg_b := hdeg_ge4 b hbw
  have h_adj_or : G.Adj b z1 ∨ G.Adj b z2 := by
    by_contra hno
    push Not at hno
    have hsub' : G.neighborFinset b ⊆ {x, y, zy} := fun z hz => by
      have hm := hNb_sub hz
      rcases Finset.mem_insert.mp hm with rfl | h1
      · simp
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · simp
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact absurd ((G.mem_neighborFinset b z).mp hz) hno.1
            · rw [Finset.mem_singleton.mp h4] at hz
              exact absurd ((G.mem_neighborFinset b z2).mp hz) hno.2
    have hc := Finset.card_le_card hsub'
    have h3 : ({x, y, zy} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le x ({y, zy} : Finset α)
      have h2 : ({y, zy} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  rcases h_adj_or with hbz1 | hbz2
  · exact sigma_four_deg_two_adj_case_211_adj_z1 G h hσ hσ4 hxy hnbr hadj hdeg_ge4
      hBx_eq hBy_eq hz12 hz1b hz2b hbzy hz1_zy hz2_zy hbz1 hcard_ge
  · have hBx_eq' : G.neighborFinset x \ {w, y} = {z2, z1, b} := by
      rw [hBx_eq]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact sigma_four_deg_two_adj_case_211_adj_z1 G h hσ hσ4 hxy hnbr hadj hdeg_ge4
      hBx_eq' hBy_eq hz12.symm hz2b hz1b hbzy hz2_zy hz1_zy hbz2 hcard_ge

/-- Handles `σ(G) = 4`, degree-2 vertex `w` with `N(w) = {x, y}` and `G.Adj x y`. -/
private lemma card_le_eleven_of_sigma_eq_four_deg_two_adj [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    {w x y : α} (hxy : x ≠ y) (hnbr : G.neighborFinset w = {x, y}) (hadj : G.Adj x y) :
    Fintype.card α ≤ 11 := by
  classical
  by_contra hlt_card
  have hcard_ge : 12 ≤ Fintype.card α := by omega
  have hdeg_w : G.degree w = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hxy]
  have hdeg_ge4 : ∀ v : α, v ≠ w → 4 ≤ G.degree v := fun v hv => by
    simpa [hσ4] using degree_ge_sigma_of_lt_unique G (by omega) hv
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hnbr]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnbr]; simp)
  have hxw : x ≠ w := hwx.ne.symm
  have hyw : y ≠ w := hwy.ne.symm
  let Bx : Finset α := G.neighborFinset x \ {w, y}
  let By : Finset α := G.neighborFinset y \ {w, x}
  have hBx_ge2 : 2 ≤ Bx.card := by
    have hsub : ({w, y} : Finset α) ⊆ G.neighborFinset x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzw | hz'
      · rw [hzw]; exact (G.mem_neighborFinset x w).mpr hwx.symm
      · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset x y).mpr hadj
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hyw.symm, G.card_neighborFinset_eq_degree] at hc
    have := hdeg_ge4 x hxw
    dsimp only [Bx]; omega
  have hBy_ge2 : 2 ≤ By.card := by
    have hsub : ({w, x} : Finset α) ⊆ G.neighborFinset y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzw | hz'
      · rw [hzw]; exact (G.mem_neighborFinset y w).mpr hwy.symm
      · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset y x).mpr hadj.symm
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxw.symm, G.card_neighborFinset_eq_degree] at hc
    have := hdeg_ge4 y hyw
    dsimp only [By]; omega
  have hN2w_eq : Bx ∪ By = secondNeighbors G w := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with hzx | hzy
      · obtain ⟨hz_nbr, hzw_y⟩ := Finset.mem_sdiff.mp hzx
        have hzw : z ≠ w := fun heq => hzw_y (by simp [heq])
        have hzy : z ≠ y := fun heq => hzw_y (by simp [heq])
        have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hz_nbr
        have hnwz : ¬ G.Adj w z := fun he => by
          have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr he
          rcases Finset.mem_insert.mp hm with rfl | h2
          · exact G.loopless.irrefl _ hxz
          · exact hzy (Finset.mem_singleton.mp h2)
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, x, hwx, hxz⟩
      · obtain ⟨hz_nbr, hzw_x⟩ := Finset.mem_sdiff.mp hzy
        have hzw : z ≠ w := fun heq => hzw_x (by simp [heq])
        have hzx : z ≠ x := fun heq => hzw_x (by simp [heq])
        have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz_nbr
        have hnwz : ¬ G.Adj w z := fun he => by
          have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr he
          rcases Finset.mem_insert.mp hm with rfl | h2
          · exact hzx rfl
          · rw [Finset.mem_singleton.mp h2] at hyz; exact G.loopless.irrefl _ hyz
        exact mem_secondNeighbors.mpr ⟨hzw, hnwz, y, hwy, hyz⟩
    · intro hz
      obtain ⟨hzw, hnwz, u, hwu, huz⟩ := mem_secondNeighbors.mp hz
      have hzx : z ≠ x := fun heq => hnwz (heq ▸ hwx)
      have hzy : z ≠ y := fun heq => hnwz (heq ▸ hwy)
      have hm : u ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w u).mpr hwu
      rcases Finset.mem_insert.mp hm with rfl | hu'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u z).mpr huz,
          by simp [hzw, hzy]⟩)
      · rw [Finset.mem_singleton.mp hu'] at huz
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z).mpr huz,
          by simp [hzw, hzx]⟩)
  have hN2w_le4 : (Bx ∪ By).card ≤ 4 := by
    rw [hN2w_eq]
    simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ w
  have hnot_sub_xy : ¬ (Bx ⊆ By) := fun hsub =>
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy hnbr hsub
    by omega
  have hnot_sub_yx : ¬ (By ⊆ Bx) := fun hsub =>
    have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
    have := card_le_two_sigma_add_three_of_deg_two_nbr_subset G h hσ hxy.symm hnbr' hsub
    by omega
  let Ax : Finset α := Bx \ By
  let Ay : Finset α := By \ Bx
  let M : Finset α := Bx ∩ By
  have hAx_ge1 : 1 ≤ Ax.card := by
    obtain ⟨z, hz1, hz2⟩ := Finset.not_subset.mp hnot_sub_xy
    exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  have hAy_ge1 : 1 ≤ Ay.card := by
    obtain ⟨z, hz1, hz2⟩ := Finset.not_subset.mp hnot_sub_yx
    exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  have hBx_part : Ax.card + M.card = Bx.card := Finset.card_sdiff_add_card_inter Bx By
  have hBy_part : Ay.card + M.card = By.card := by
    have hcard := Finset.card_sdiff_add_card_inter By Bx
    dsimp only [Ay, M]
    rwa [Finset.inter_comm] at hcard
  have hunion_part : (Bx ∪ By).card + M.card = Bx.card + By.card :=
    Finset.card_union_add_card_inter Bx By
  let O_w : Finset α := Finset.univ.filter fun v => 3 ≤ G.dist w v ∧ ¬ Even (G.dist w v)
  have hcover_w : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (posEvenDist G w ∪ O_w) := by
    intro v _
    by_cases hv3 : v ∈ ({w, x, y} : Finset α)
    · exact Finset.mem_union_left _ hv3
    · refine Finset.mem_union_right _ ?_
      have hvw : v ≠ w := fun he => hv3 (by simp [he])
      have hvx : v ≠ x := fun he => hv3 (by simp [he])
      have hvy : v ≠ y := fun he => hv3 (by simp [he])
      have hnw : ¬ G.Adj w v := fun he => by
        have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr he
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hvx h1
        · exact hvy (Finset.mem_singleton.mp h2)
      have hpos : 0 < G.dist w v := h.pos_dist_of_ne hvw.symm
      have hne1 : G.dist w v ≠ 1 := by simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]; exact hnw
      have hge2 : 2 ≤ G.dist w v := by omega
      by_cases hev : Even (G.dist w v)
      · exact Finset.mem_union_left _ (mem_posEvenDist.mpr ⟨hvw, hev⟩)
      · have hge3 : 3 ≤ G.dist w v := by
          rcases eq_or_lt_of_le hge2 with h2 | h3
          · exact absurd (h2 ▸ ⟨1, rfl⟩) hev
          · exact h3
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3, hev⟩)
  have hEw_le4 : (posEvenDist G w).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ w
  have hEx_le4 : (posEvenDist G x).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ x
  have hEy_le4 : (posEvenDist G y).card ≤ 4 := by
    simpa [hσ4] using card_posEvenDist_le_sigma G hσ y
  have hOw_ge5 : 5 ≤ O_w.card := by
    have hc := Finset.card_le_card hcover_w
    have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (posEvenDist G w ∪ O_w)
    have hu2 := Finset.card_union_le (posEvenDist G w) O_w
    have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
      have := Finset.card_insert_le w ({x, y} : Finset α)
      rw [Finset.card_pair hxy] at this; exact this
    rw [Finset.card_univ] at hc
    omega
  have hOw_sub_xy : O_w ⊆ posEvenDist G x ∪ posEvenDist G y := by
    intro v hv
    obtain ⟨hd_ge3, hodd⟩ := (Finset.mem_filter.mp hv).2
    have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hd_ge3; omega
    have hnw : ¬ G.Adj w v := fun he => by
      have : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr he
      omega
    rcases mem_posEvenDist_union_nbrs h hvw hnw with hEw | ⟨u, hu, hvu⟩
    · exact absurd (mem_posEvenDist.mp hEw).2 hodd
    · rw [hnbr] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu_y
      · exact Finset.mem_union_left _ hvu
      · rw [Finset.mem_singleton.mp hu_y] at hvu
        exact Finset.mem_union_right _ hvu
  have hAy_Ex : Ay ⊆ posEvenDist G x := fun z hz => by
    obtain ⟨hzBy, hz_nBx⟩ := Finset.mem_sdiff.mp hz
    have hz_N2w : z ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_right _ hzBy
    obtain ⟨hzw, _, _⟩ := mem_secondNeighbors.mp hz_N2w
    obtain ⟨hz_nbr_y, hzw_x⟩ := Finset.mem_sdiff.mp hzBy
    have hzx : z ≠ x := fun heq => hzw_x (by simp [heq])
    have hyz := (G.mem_neighborFinset y z).mp hz_nbr_y
    have hnxz : ¬ G.Adj x z := fun he =>
      hz_nBx (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr he, by simp [hzw, hyz.ne.symm]⟩)
    exact secondNeighbors_subset_posEvenDist h x
      (mem_secondNeighbors.mpr ⟨hzx, hnxz, y, hadj, hyz⟩)
  have hAx_Ey : Ax ⊆ posEvenDist G y := fun z hz => by
    obtain ⟨hzBx, hz_nBy⟩ := Finset.mem_sdiff.mp hz
    have hz_N2w : z ∈ secondNeighbors G w := by rw [← hN2w_eq]; exact Finset.mem_union_left _ hzBx
    obtain ⟨hzw, _, _⟩ := mem_secondNeighbors.mp hz_N2w
    obtain ⟨hz_nbr_x, hzw_y⟩ := Finset.mem_sdiff.mp hzBx
    have hzy : z ≠ y := fun heq => hzw_y (by simp [heq])
    have hxz := (G.mem_neighborFinset x z).mp hz_nbr_x
    have hnyz : ¬ G.Adj y z := fun he =>
      hz_nBy (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z).mpr he, by simp [hzw, hxz.ne.symm]⟩)
    exact secondNeighbors_subset_posEvenDist h y
      (mem_secondNeighbors.mpr ⟨hzy, hnyz, x, hadj.symm, hxz⟩)
  have hdisj_Ay_Ow : Disjoint Ay O_w := Finset.disjoint_left.mpr fun z hzAy hzOw => by
    have hzN2 : z ∈ secondNeighbors G w := by
      rw [← hN2w_eq]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hzAy).1
    have h2 := dist_eq_two_of_mem_secondNeighbors h hzN2
    have h3 := (Finset.mem_filter.mp hzOw).2.1
    omega
  have hdisj_Ax_Ow : Disjoint Ax O_w := Finset.disjoint_left.mpr fun z hzAx hzOw => by
    have hzN2 : z ∈ secondNeighbors G w := by
      rw [← hN2w_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hzAx).1
    have h2 := dist_eq_two_of_mem_secondNeighbors h hzN2
    have h3 := (Finset.mem_filter.mp hzOw).2.1
    omega
  let Ox_all : Finset α := O_w ∩ posEvenDist G x
  let Oy_all : Finset α := O_w ∩ posEvenDist G y
  have hOx_le : Ox_all.card + Ay.card ≤ 4 := by
    have hdisj : Disjoint Ox_all Ay := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      Finset.disjoint_left.mp hdisj_Ay_Ow hz2 (Finset.mem_inter.mp hz1).1
    have hsub : Ox_all ∪ Ay ⊆ posEvenDist G x :=
      Finset.union_subset Finset.inter_subset_right hAy_Ex
    have hc := (Finset.card_le_card hsub).trans hEx_le4
    rwa [Finset.card_union_of_disjoint hdisj] at hc
  have hOy_le : Oy_all.card + Ax.card ≤ 4 := by
    have hdisj : Disjoint Oy_all Ax := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      Finset.disjoint_left.mp hdisj_Ax_Ow hz2 (Finset.mem_inter.mp hz1).1
    have hsub : Oy_all ∪ Ax ⊆ posEvenDist G y :=
      Finset.union_subset Finset.inter_subset_right hAx_Ey
    have hc := (Finset.card_le_card hsub).trans hEy_le4
    rwa [Finset.card_union_of_disjoint hdisj] at hc
  have hOw_sub_un : O_w ⊆ Ox_all ∪ Oy_all := fun v hv => by
    rcases Finset.mem_union.mp (hOw_sub_xy hv) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h2⟩)
  have hOw_le_sum : O_w.card ≤ Ox_all.card + Oy_all.card :=
    (Finset.card_le_card hOw_sub_un).trans (Finset.card_union_le Ox_all Oy_all)
  have hAxAy_le3 : Ax.card + Ay.card ≤ 3 := by omega
  -- Case split on (Ax.card, M.card, Ay.card):
  -- Since Ax>=1, Ay>=1, Ax+M>=2, Ay+M>=2, Ax+M+Ay <= 4, Ax+Ay <= 3:
  -- Only M=1 or M=2.
  have hM_ge1 : 1 ≤ M.card := by omega
  have hM_le2 : M.card ≤ 2 := by omega
  by_cases hM2 : M.card = 2
  · -- Case (1, 2, 1): Ax = {zx}, Ay = {zy}, M = {b1, b2}
    have hAx1 : Ax.card = 1 := by omega
    have hAy1 : Ay.card = 1 := by omega
    obtain ⟨zx, hzx_eq⟩ := Finset.card_eq_one.mp hAx1
    obtain ⟨zy, hzy_eq⟩ := Finset.card_eq_one.mp hAy1
    obtain ⟨b1, b2, hb12, hM_eq⟩ := Finset.card_eq_two.mp hM2
    have hzx_Bx : zx ∈ Bx := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).1
    have hzx_nBy : zx ∉ By := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).2
    have hzy_By : zy ∈ By := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).1
    have hzy_nBx : zy ∉ Bx := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).2
    have hb1_Bx : b1 ∈ Bx := (Finset.mem_inter.mp (show b1 ∈ M from by rw [hM_eq]; simp)).1
    have hb1_By : b1 ∈ By := (Finset.mem_inter.mp (show b1 ∈ M from by rw [hM_eq]; simp)).2
    have hb2_Bx : b2 ∈ Bx := (Finset.mem_inter.mp (show b2 ∈ M from by rw [hM_eq]; simp)).1
    have hb2_By : b2 ∈ By := (Finset.mem_inter.mp (show b2 ∈ M from by rw [hM_eq]; simp)).2
    have hBx_eq' : Bx = {zx, b1, b2} := by
      have h1 : Bx = Ax ∪ M := (Finset.sdiff_union_inter Bx By).symm
      rw [h1, hzx_eq, hM_eq, Finset.singleton_union]
    have hBy_eq' : By = {b1, b2, zy} := by
      have h1 : By = Ay ∪ M := by have h := (Finset.sdiff_union_inter By Bx).symm; dsimp only [Ay, M]; rwa [Finset.inter_comm] at h
      rw [h1, hzy_eq, hM_eq, Finset.singleton_union, Finset.insert_comm zy b1, Finset.pair_comm zy b2]
    have hzx_b1 : zx ≠ b1 := fun he => hzx_nBy (he ▸ hb1_By)
    have hzx_b2 : zx ≠ b2 := fun he => hzx_nBy (he ▸ hb2_By)
    have hzy_b1 : zy ≠ b1 := fun he => hzy_nBx (he ▸ hb1_Bx)
    have hzy_b2 : zy ≠ b2 := fun he => hzy_nBx (he ▸ hb2_Bx)
    have hzx_zy : zx ≠ zy := fun he => hzx_nBy (he ▸ hzy_By)
    have hN2w_card : (secondNeighbors G w).card = 4 := by
      rw [← hN2w_eq]
      have h_un : Bx ∪ By = ({zx, b1, b2, zy} : Finset α) := by
        rw [hBx_eq', hBy_eq']
        exact union_three_three
      rw [h_un]
      have h1 : b2 ∉ ({zy} : Finset α) := by simp [hzy_b2.symm]
      have h2 : b1 ∉ ({b2, zy} : Finset α) := by simp [hb12, hzy_b1.symm]
      have h3 : zx ∉ ({b1, b2, zy} : Finset α) := by simp [hzx_b1, hzx_b2, hzx_zy]
      rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h1, Finset.card_singleton]
    have hd2_L2 : ∀ z : α, G.dist w z = 2 ↔ z ∈ ({zx, b1, b2, zy} : Finset α) := fun z => by
      have h_un : ({zx, b1, b2, zy} : Finset α) = secondNeighbors G w := by
        rw [← hN2w_eq, hBx_eq', hBy_eq']
        exact union_three_three.symm
      rw [h_un]
      exact ⟨fun hd => mem_secondNeighbors_of_dist_eq_two h hd,
        fun hz => dist_eq_two_of_mem_secondNeighbors h hz⟩
    have hecc : ∀ v : α, G.dist w v ≤ 3 :=
      ecc_le_three_of_card_secondNeighbors_eq_sigma G h hσ (by rw [hN2w_card, hσ4])
    let U : Finset α := Finset.univ.filter fun v => G.dist w v = 3
    have hcover_U : (Finset.univ : Finset α) ⊆ ({w, x, y} : Finset α) ∪ (secondNeighbors G w ∪ U) := by
      intro v _
      have hv3 := hecc v
      have hc4 : G.dist w v = 0 ∨ G.dist w v = 1 ∨ G.dist w v = 2 ∨ G.dist w v = 3 := by omega
      rcases hc4 with h0 | h1 | h2 | h3
      · have hvw : v = w := ((h.dist_eq_zero_iff (u := w) (v := v)).mp h0).symm; rw [hvw]; simp
      · have hwv := SimpleGraph.dist_eq_one_iff_adj.mp h1
        have hm : v ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w v).mpr hwv
        rcases Finset.mem_insert.mp hm with rfl | h2
        · simp
        · rw [Finset.mem_singleton.mp h2]; simp
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_secondNeighbors_of_dist_eq_two h h2))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
    have hU_ge5 : 5 ≤ U.card := by
      have hc := Finset.card_le_card hcover_U
      have hu1 := Finset.card_union_le ({w, x, y} : Finset α) (secondNeighbors G w ∪ U)
      have hu2 := Finset.card_union_le (secondNeighbors G w) U
      have h3 : ({w, x, y} : Finset α).card ≤ 3 := by
        have := Finset.card_insert_le w ({x, y} : Finset α)
        rw [Finset.card_pair hxy] at this; exact this
      rw [Finset.card_univ] at hc
      omega
    have hU_sub : ∀ u ∈ U, u ∈ secondNeighbors G x ∨ u ∈ secondNeighbors G y := by
      intro u hu
      have hd3 := (Finset.mem_filter.mp hu).2
      obtain ⟨walk, hwalk⟩ := h.exists_walk_length_eq_dist w u
      rw [hd3] at hwalk
      have hlen1 : 1 ≤ walk.length := by omega
      have hq_adj : G.Adj w (walk.getVert 1) := by simpa using walk_getVert_adj_succ walk 0 (by omega)
      have hm1 : walk.getVert 1 ∈ ({x, y} : Finset α) := by
        rw [← hnbr]; exact (G.mem_neighborFinset w _).mpr hq_adj
      rcases Finset.mem_insert.mp hm1 with hx1 | hy1
      · exact Or.inl (mem_secondNeighbors_of_dist_three_via_x hnbr hwalk hd3 hx1)
      · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
        exact Or.inr (mem_secondNeighbors_of_dist_three_via_x hnbr' hwalk hd3 (Finset.mem_singleton.mp hy1))
    let Ux : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∉ secondNeighbors G y
    let Uy : Finset α := U.filter fun u => u ∉ secondNeighbors G x ∧ u ∈ secondNeighbors G y
    let Uxy : Finset α := U.filter fun u => u ∈ secondNeighbors G x ∧ u ∈ secondNeighbors G y
    have hU_sum : Ux.card + Uy.card + Uxy.card = U.card := by
      have hdisj1 : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u hu1 hu2 =>
        (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp hu1).2.1
      have hdisj2 : Disjoint (Ux ∪ Uy) Uxy := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have h2 := (Finset.mem_filter.mp hu2).2
        rcases Finset.mem_union.mp hu1 with h1 | h1
        · exact (Finset.mem_filter.mp h1).2.2 h2.2
        · exact (Finset.mem_filter.mp h1).2.1 h2.1
      have hunion : (Ux ∪ Uy) ∪ Uxy = U := by
        ext u
        constructor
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
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hu, hx_m, hy_b⟩))
          · by_cases hx_b : u ∈ secondNeighbors G x
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hu, hx_b, hy_m⟩))
      rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have hEx_N2_le4 : (secondNeighbors G x).card ≤ 4 := by
      simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ x
    have hEy_N2_le4 : (secondNeighbors G y).card ≤ 4 := by
      simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ y
    have hEzx_le4 : (secondNeighbors G zx).card ≤ 4 := by
      simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ zx
    have hEzy_le4 : (secondNeighbors G zy).card ≤ 4 := by
      simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ zy
    have hEb1_le4 : (secondNeighbors G b1).card ≤ 4 := by
      simpa [hσ4] using card_secondNeighbors_le_sigma G h hσ b1
    have hxzx : G.Adj x zx := (G.mem_neighborFinset x zx).mp (Finset.mem_sdiff.mp hzx_Bx).1
    have hxb1 : G.Adj x b1 := (G.mem_neighborFinset x b1).mp (Finset.mem_sdiff.mp hb1_Bx).1
    have hxb2 : G.Adj x b2 := (G.mem_neighborFinset x b2).mp (Finset.mem_sdiff.mp hb2_Bx).1
    have hyb1 : G.Adj y b1 := (G.mem_neighborFinset y b1).mp (Finset.mem_sdiff.mp hb1_By).1
    have hyb2 : G.Adj y b2 := (G.mem_neighborFinset y b2).mp (Finset.mem_sdiff.mp hb2_By).1
    have hyzy : G.Adj y zy := (G.mem_neighborFinset y zy).mp (Finset.mem_sdiff.mp hzy_By).1
    have hzx_ny : ¬ G.Adj y zx := fun he => hzx_nBy (Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset y zx).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp hzx_Bx).2 (by simp [h1]), hxzx.ne.symm⟩⟩)
    have hzy_nx : ¬ G.Adj x zy := fun he => hzy_nBx (Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset x zy).mpr he, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h1 => (Finset.mem_sdiff.mp hzy_By).2 (by simp [h1]), hyzy.ne.symm⟩⟩)
    have hzy_N2x : zy ∈ secondNeighbors G x :=
      mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp hzy_By).2 (by simp [heq]), hzy_nx, y, hadj, hyzy⟩
    have hzx_N2y : zx ∈ secondNeighbors G y :=
      mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp hzx_Bx).2 (by simp [heq]), hzx_ny, x, hadj.symm, hxzx⟩
    have hUxUxy_le3 : Ux.card + Uxy.card ≤ 3 := by
      have hdisj : Disjoint Ux Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hzyn : zy ∉ Ux ∪ Uxy := fun hz => by
        have hzU : zy ∈ U := by
          rcases Finset.mem_union.mp hz with h1 | h1
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h1).1
        have h3 := (Finset.mem_filter.mp hzU).2
        have h2 := (hd2_L2 zy).mpr (by simp)
        omega
      have hsub : insert zy (Ux ∪ Uxy) ⊆ secondNeighbors G x := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hzy_N2x
        · rcases Finset.mem_union.mp hz' with h1 | h1
          · exact (Finset.mem_filter.mp h1).2.1
          · exact (Finset.mem_filter.mp h1).2.1
      have hc := (Finset.card_le_card hsub).trans hEx_N2_le4
      rw [Finset.card_insert_of_notMem hzyn, Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hUyUxy_le3 : Uy.card + Uxy.card ≤ 3 := by
      have hdisj : Disjoint Uy Uxy := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hzxn : zx ∉ Uy ∪ Uxy := fun hz => by
        have hzU : zx ∈ U := by
          rcases Finset.mem_union.mp hz with h1 | h1
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h1).1
        have h3 := (Finset.mem_filter.mp hzU).2
        have h2 := (hd2_L2 zx).mpr (by simp)
        omega
      have hsub : insert zx (Uy ∪ Uxy) ⊆ secondNeighbors G y := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hzx_N2y
        · rcases Finset.mem_union.mp hz' with h1 | h1
          · exact (Finset.mem_filter.mp h1).2.2
          · exact (Finset.mem_filter.mp h1).2.2
      have hc := (Finset.card_le_card hsub).trans hEy_N2_le4
      rw [Finset.card_insert_of_notMem hzxn, Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hUx_ge2 : 2 ≤ Ux.card := by omega
    have hUy_ge2 : 2 ≤ Uy.card := by omega
    have hUx_props : ∀ u ∈ Ux, G.Adj zx u ∧ ¬ G.Adj b1 u ∧ ¬ G.Adj b2 u ∧ ¬ G.Adj zy u ∧
        ∃ v ∈ Uy, G.Adj u v := by
      intro u hu
      obtain ⟨huU, huN2x, hu_nN2y⟩ := Finset.mem_filter.mp hu
      have hdu3 := (Finset.mem_filter.mp huU).2
      have huy : u ≠ y := fun heq => by
        rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at hdu3; omega
      have hnyu : ¬ G.Adj y u := fun he => by
        have : G.dist w u ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons he .nil))
        omega
      have hb1u : ¬ G.Adj b1 u := fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnyu, b1, hyb1, he⟩)
      have hb2u : ¬ G.Adj b2 u := fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnyu, b2, hyb2, he⟩)
      have hzyu : ¬ G.Adj zy u := fun he => hu_nN2y (mem_secondNeighbors.mpr ⟨huy, hnyu, zy, hyzy, he⟩)
      obtain ⟨_, _, c, hxc, hcu⟩ := mem_secondNeighbors.mp huN2x
      have hcw : c ≠ w := fun heq => by
        rw [heq] at hcu; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcu |>.le; omega
      have hcy : c ≠ y := fun heq => by
        rw [heq] at hcu; have : G.dist w u ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hcu .nil))
        omega
      have hcBx : c ∈ Bx := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x c).mpr hxc, by simp [hcw, hcy]⟩
      rw [hBx_eq'] at hcBx
      have hzxu : G.Adj zx u := by
        rcases Finset.mem_insert.mp hcBx with rfl | hc'
        · exact hcu
        · rcases Finset.mem_insert.mp hc' with rfl | hc''
          · exact absurd hcu hb1u
          · rw [Finset.mem_singleton.mp hc''] at hcu; exact absurd hcu hb2u
      have hex_Uy : ∃ v ∈ Uy, G.Adj u v := by
        by_contra hno
        push Not at hno
        have hsub_u : G.neighborFinset u ⊆ insert zx ((Ux.erase u) ∪ Uxy) := by
          intro z hz
          have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
          have hdz_le3 := hecc z
          have hzw : z ≠ w := fun heq => by
            rw [heq] at huz; have := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm; omega
          have hzx' : z ≠ x := fun heq => by
            rw [heq] at huz; have : G.dist w u ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons huz.symm .nil))
            omega
          have hzy' : z ≠ y := fun heq => by
            rw [heq] at huz; have : G.dist w u ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons huz.symm .nil))
            omega
          have hdz_ge2 : 2 ≤ G.dist w z := by
            by_contra hlt2
            have h1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
            have hwz := SimpleGraph.dist_eq_one_iff_adj.mp h1
            have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hzx' h1
            · exact hzy' (Finset.mem_singleton.mp h2)
          rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz3
          · have hm := (hd2_L2 z).mp hdz2.symm
            rcases Finset.mem_insert.mp hm with rfl | hz'
            · simp
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact absurd huz.symm hb1u
              · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
                · exact absurd huz.symm hb2u
                · rw [Finset.mem_singleton.mp hz'''] at huz; exact absurd huz.symm hzyu
          · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            rcases hU_sub z hzU with hzN2x | hzN2y
            · by_cases hzN2y' : z ∈ secondNeighbors G y
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩⟩))
            · by_cases hzN2x' : z ∈ secondNeighbors G x
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
              · exact absurd huz (hno z (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
        have hdisj : Disjoint (Ux.erase u) Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.2 (Finset.mem_filter.mp h2).2.2
        have huw : u ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdu3; omega
        have hdeg_u := hdeg_ge4 u huw
        have hc := Finset.card_le_card hsub_u
        have h_ins := Finset.card_insert_le zx ((Ux.erase u) ∪ Uxy)
        rw [G.card_neighborFinset_eq_degree] at hc
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hu] at h_ins
        omega
      exact ⟨hzxu, hb1u, hb2u, hzyu, hex_Uy⟩
    have hUy_props : ∀ v ∈ Uy, G.Adj zy v ∧ ¬ G.Adj b1 v ∧ ¬ G.Adj b2 v ∧ ¬ G.Adj zx v ∧
        ∃ u ∈ Ux, G.Adj v u := by
      intro v hv
      obtain ⟨hvU, hv_nN2x, hvN2y⟩ := Finset.mem_filter.mp hv
      have hdv3 := (Finset.mem_filter.mp hvU).2
      have hvx : v ≠ x := fun heq => by
        rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at hdv3; omega
      have hnxv : ¬ G.Adj x v := fun he => by
        have : G.dist w v ≤ 2 := by simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons he .nil))
        omega
      have hb1v : ¬ G.Adj b1 v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, b1, hxb1, he⟩)
      have hb2v : ¬ G.Adj b2 v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, b2, hxb2, he⟩)
      have hzxv : ¬ G.Adj zx v := fun he => hv_nN2x (mem_secondNeighbors.mpr ⟨hvx, hnxv, zx, hxzx, he⟩)
      obtain ⟨_, _, c, hyc, hcv⟩ := mem_secondNeighbors.mp hvN2y
      have hcw : c ≠ w := fun heq => by
        rw [heq] at hcv; have := SimpleGraph.dist_eq_one_iff_adj.mpr hcv |>.le; omega
      have hcx : c ≠ x := fun heq => by
        rw [heq] at hcv; have : G.dist w v ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hcv .nil))
        omega
      have hcBy : c ∈ By := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y c).mpr hyc, by simp [hcw, hcx]⟩
      rw [hBy_eq'] at hcBy
      have hzyv : G.Adj zy v := by
        rcases Finset.mem_insert.mp hcBy with rfl | hc'
        · exact absurd hcv hb1v
        · rcases Finset.mem_insert.mp hc' with rfl | hc''
          · exact absurd hcv hb2v
          · rw [Finset.mem_singleton.mp hc''] at hcv; exact hcv
      have hex_Ux : ∃ u ∈ Ux, G.Adj v u := by
        by_contra hno
        push Not at hno
        have hsub_v : G.neighborFinset v ⊆ insert zy ((Uy.erase v) ∪ Uxy) := by
          intro z hz
          have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
          have hdz_le3 := hecc z
          have hzw : z ≠ w := fun heq => by
            rw [heq] at hvz; have := SimpleGraph.dist_eq_one_iff_adj.mpr hvz.symm; omega
          have hzx' : z ≠ x := fun heq => by
            rw [heq] at hvz; have : G.dist w v ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwx (Walk.cons hvz.symm .nil))
            omega
          have hzy' : z ≠ y := fun heq => by
            rw [heq] at hvz; have : G.dist w v ≤ 2 := by
              simpa using SimpleGraph.dist_le (Walk.cons hwy (Walk.cons hvz.symm .nil))
            omega
          have hdz_ge2 : 2 ≤ G.dist w z := by
            by_contra hlt2
            have h1 : G.dist w z = 1 := by have := h.pos_dist_of_ne hzw.symm; omega
            have hwz := SimpleGraph.dist_eq_one_iff_adj.mp h1
            have hm : z ∈ ({x, y} : Finset α) := by rw [← hnbr]; exact (G.mem_neighborFinset w z).mpr hwz
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hzx' h1
            · exact hzy' (Finset.mem_singleton.mp h2)
          rcases eq_or_lt_of_le hdz_ge2 with hdz2 | hdz3
          · have hm := (hd2_L2 z).mp hdz2.symm
            rcases Finset.mem_insert.mp hm with rfl | hz'
            · exact absurd hvz.symm hzxv
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact absurd hvz.symm hb1v
              · rcases Finset.mem_insert.mp hz'' with rfl | hz'''
                · exact absurd hvz.symm hb2v
                · rw [Finset.mem_singleton.mp hz''']; simp
          · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            rcases hU_sub z hzU with hzN2x | hzN2y
            · by_cases hzN2y' : z ∈ secondNeighbors G y
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
              · exact absurd hvz (hno z (Finset.mem_filter.mpr ⟨hzU, hzN2x, hzN2y'⟩))
            · by_cases hzN2x' : z ∈ secondNeighbors G x
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hvz.ne.symm, Finset.mem_filter.mpr ⟨hzU, hzN2x', hzN2y⟩⟩))
        have hdisj : Disjoint (Uy.erase v) Uxy := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.1 (Finset.mem_filter.mp h2).2.1
        have hvw : v ≠ w := fun heq => by rw [heq, SimpleGraph.dist_self] at hdv3; omega
        have hdeg_v := hdeg_ge4 v hvw
        have hc := Finset.card_le_card hsub_v
        have h_ins := Finset.card_insert_le zy ((Uy.erase v) ∪ Uxy)
        rw [G.card_neighborFinset_eq_degree] at hc
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at h_ins
        omega
      exact ⟨hzyv, hb1v, hb2v, hzxv, hex_Ux⟩
    have hw_N2zx : w ∈ secondNeighbors G zx := by
      have hzw : w ≠ zx := fun heq => by
        have := (hd2_L2 zx).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
      have hnw : ¬ G.Adj zx w := fun he => by
        have := (hd2_L2 zx).mpr (by simp)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
      exact mem_secondNeighbors.mpr ⟨hzw, hnw, x, hxzx.symm, hwx.symm⟩
    have hy_N2zx : y ∈ secondNeighbors G zx :=
      mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp hzx_Bx).2 (by simp [heq]), fun he => hzx_ny he.symm, x, hxzx.symm, hadj⟩
    have hUy_N2zx : Uy ⊆ secondNeighbors G zx := fun v hv => by
      have hdv3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hvzx : v ≠ zx := fun heq => by
        have := (hd2_L2 zx).mpr (by simp); rw [← heq] at this; omega
      obtain ⟨_, _, _, hzxv, u, hu, hvu⟩ := hUy_props v hv
      exact mem_secondNeighbors.mpr ⟨hvzx, hzxv, u, (hUx_props u hu).1, hvu.symm⟩
    have hb1_adj_zx : G.Adj zx b1 := by
      by_contra hnb
      have hb1_N2zx : b1 ∈ secondNeighbors G zx :=
        mem_secondNeighbors.mpr ⟨hzx_b1.symm, hnb, x, hxzx.symm, hxb1⟩
      have hdisj : Disjoint ({w, y, b1} : Finset α) Uy := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
        rcases Finset.mem_insert.mp hz1 with rfl | hz'
        · rw [SimpleGraph.dist_self] at h3; omega
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy] at h3; omega
          · rw [Finset.mem_singleton.mp hz''] at h3
            have := (hd2_L2 b1).mpr (by simp); omega
      have hsub : {w, y, b1} ∪ Uy ⊆ secondNeighbors G zx := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hw_N2zx
          · rcases Finset.mem_insert.mp h1' with rfl | h1''
            · exact hy_N2zx
            · rw [Finset.mem_singleton.mp h1'']; exact hb1_N2zx
        · exact hUy_N2zx h2
      have h3 : ({w, y, b1} : Finset α).card = 3 := by
        have hne_yb1 : y ≠ b1 := hyb1.ne
        have hne_wy : w ≠ y := hwy.ne
        have hne_wb1 : w ≠ b1 := fun heq => by
          have := (hd2_L2 b1).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
        have h1 : y ∉ ({b1} : Finset α) := by simp [hne_yb1]
        have h2 : w ∉ ({y, b1} : Finset α) := by simp [hne_wy, hne_wb1]
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
      have hc := (Finset.card_le_card hsub).trans hEzx_le4
      rw [Finset.card_union_of_disjoint hdisj, h3] at hc
      omega
    have hw_N2zy : w ∈ secondNeighbors G zy := by
      have hzw : w ≠ zy := fun heq => by
        have := (hd2_L2 zy).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
      have hnw : ¬ G.Adj zy w := fun he => by
        have := (hd2_L2 zy).mpr (by simp)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
      exact mem_secondNeighbors.mpr ⟨hzw, hnw, y, hyzy.symm, hwy.symm⟩
    have hx_N2zy : x ∈ secondNeighbors G zy :=
      mem_secondNeighbors.mpr ⟨fun heq => (Finset.mem_sdiff.mp hzy_By).2 (by simp [heq]), fun he => hzy_nx he.symm, y, hyzy.symm, hadj.symm⟩
    have hUx_N2zy : Ux ⊆ secondNeighbors G zy := fun u hu => by
      have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have huzy : u ≠ zy := fun heq => by
        have := (hd2_L2 zy).mpr (by simp); rw [← heq] at this; omega
      obtain ⟨_, _, _, hzyu, v, hv, huv⟩ := hUx_props u hu
      exact mem_secondNeighbors.mpr ⟨huzy, hzyu, v, (hUy_props v hv).1, huv.symm⟩
    have hb1_adj_zy : G.Adj zy b1 := by
      by_contra hnb
      have hb1_N2zy : b1 ∈ secondNeighbors G zy :=
        mem_secondNeighbors.mpr ⟨hzy_b1.symm, hnb, y, hyzy.symm, hyb1⟩
      have hdisj : Disjoint ({w, x, b1} : Finset α) Ux := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
        rcases Finset.mem_insert.mp hz1 with rfl | hz'
        · rw [SimpleGraph.dist_self] at h3; omega
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx] at h3; omega
          · rw [Finset.mem_singleton.mp hz''] at h3
            have := (hd2_L2 b1).mpr (by simp); omega
      have hsub : {w, x, b1} ∪ Ux ⊆ secondNeighbors G zy := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hw_N2zy
          · rcases Finset.mem_insert.mp h1' with rfl | h1''
            · exact hx_N2zy
            · rw [Finset.mem_singleton.mp h1'']; exact hb1_N2zy
        · exact hUx_N2zy h2
      have h3 : ({w, x, b1} : Finset α).card = 3 := by
        have hne_xb1 : x ≠ b1 := hxb1.ne
        have hne_wx : w ≠ x := hwx.ne
        have hne_wb1 : w ≠ b1 := fun heq => by
          have := (hd2_L2 b1).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
        have h1 : x ∉ ({b1} : Finset α) := by simp [hne_xb1]
        have h2 : w ∉ ({x, b1} : Finset α) := by simp [hne_wx, hne_wb1]
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
      have hc := (Finset.card_le_card hsub).trans hEzy_le4
      rw [Finset.card_union_of_disjoint hdisj, h3] at hc
      omega
    have hw_N2b1 : w ∈ secondNeighbors G b1 := by
      have hbw : w ≠ b1 := fun heq => by
        have := (hd2_L2 b1).mpr (by simp); rw [← heq, SimpleGraph.dist_self] at this; omega
      have hnw : ¬ G.Adj b1 w := fun he => by
        have := (hd2_L2 b1).mpr (by simp)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr he.symm; omega
      exact mem_secondNeighbors.mpr ⟨hbw, hnw, x, hxb1.symm, hwx.symm⟩
    have hUx_N2b1 : Ux ⊆ secondNeighbors G b1 := fun u hu => by
      have hdu3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hub : u ≠ b1 := fun heq => by
        have := (hd2_L2 b1).mpr (by simp); rw [← heq] at this; omega
      exact mem_secondNeighbors.mpr ⟨hub, (hUx_props u hu).2.1, zx, hb1_adj_zx.symm, (hUx_props u hu).1⟩
    have hUy_N2b1 : Uy ⊆ secondNeighbors G b1 := fun v hv => by
      have hdv3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hvb : v ≠ b1 := fun heq => by
        have := (hd2_L2 b1).mpr (by simp); rw [← heq] at this; omega
      exact mem_secondNeighbors.mpr ⟨hvb, (hUy_props v hv).2.1, zy, hb1_adj_zy.symm, (hUy_props v hv).1⟩
    have hdisj_w : Disjoint ({w} : Finset α) (Ux ∪ Uy) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rw [Finset.mem_singleton.mp hz1] at hz2
      rcases Finset.mem_union.mp hz2 with h1 | h1
      · have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        rw [SimpleGraph.dist_self] at h3; omega
      · have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        rw [SimpleGraph.dist_self] at h3; omega
    have hdisj_xy : Disjoint Ux Uy := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hsub_b1 : {w} ∪ (Ux ∪ Uy) ⊆ secondNeighbors G b1 := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact hw_N2b1
      · rcases Finset.mem_union.mp h2 with hu | hv
        · exact hUx_N2b1 hu
        · exact hUy_N2b1 hv
    have hc := (Finset.card_le_card hsub_b1).trans hEb1_le4
    rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_xy,
      Finset.card_singleton] at hc
    omega
  · have hM1 : M.card = 1 := by omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hM1
    have hb_Bx : b ∈ Bx := (Finset.mem_inter.mp (show b ∈ M from by rw [hb_eq]; simp)).1
    have hb_By : b ∈ By := (Finset.mem_inter.mp (show b ∈ M from by rw [hb_eq]; simp)).2
    have hAxAy_cases : (Ax.card = 1 ∧ Ay.card = 1) ∨ (Ax.card = 2 ∧ Ay.card = 1) ∨
        (Ax.card = 1 ∧ Ay.card = 2) := by omega
    rcases hAxAy_cases with ⟨hAx1, hAy1⟩ | ⟨hAx2, hAy1⟩ | ⟨hAx1, hAy2⟩
    · -- Case (1, 1, 1)
      obtain ⟨zx, hzx_eq⟩ := Finset.card_eq_one.mp hAx1
      obtain ⟨zy, hzy_eq⟩ := Finset.card_eq_one.mp hAy1
      have hzx_Bx : zx ∈ Bx := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).1
      have hzx_nBy : zx ∉ By := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).2
      have hzy_By : zy ∈ By := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).1
      have hzy_nBx : zy ∉ Bx := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).2
      have hzx_b : zx ≠ b := fun he => hzx_nBy (he ▸ hb_By)
      have hb_zy : b ≠ zy := fun he => hzy_nBx (he ▸ hb_Bx)
      have hzx_zy : zx ≠ zy := fun he => hzx_nBy (he ▸ hzy_By)
      have hBx_eq' : Bx = {zx, b} := by
        have h1 : Bx = Ax ∪ M := (Finset.sdiff_union_inter Bx By).symm
        rw [h1, hzx_eq, hb_eq, Finset.singleton_union]
      have hBy_eq' : By = {b, zy} := by
        have h1 : By = Ay ∪ M := by have h := (Finset.sdiff_union_inter By Bx).symm; dsimp only [Ay, M]; rwa [Finset.inter_comm] at h
        rw [h1, hzy_eq, hb_eq, Finset.singleton_union, Finset.pair_comm]
      by_cases hbzx : G.Adj b zx
      · by_cases hbzy : G.Adj b zy
        · exact sigma_four_deg_two_adj_case_111_aux G h hσ hσ4 hxy hnbr hadj hdeg_ge4
            hBx_eq' hBy_eq' hzx_b hb_zy hzx_zy (Or.inr hbzy) hcard_ge
        · have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
          have hBy_eq'' : G.neighborFinset y \ {w, x} = {zy, b} := by
            change G.neighborFinset y \ {w, x} = {b, zy} at hBy_eq'; rw [hBy_eq', Finset.pair_comm]
          have hBx_eq'' : G.neighborFinset x \ {w, y} = {b, zx} := by
            change G.neighborFinset x \ {w, y} = {zx, b} at hBx_eq'; rw [hBx_eq', Finset.pair_comm]
          exact sigma_four_deg_two_adj_case_111_aux G h hσ hσ4 hxy.symm hnbr' hadj.symm hdeg_ge4
            hBy_eq'' hBx_eq'' hb_zy.symm hzx_b.symm hzx_zy.symm (Or.inl hbzy) hcard_ge
      · exact sigma_four_deg_two_adj_case_111_aux G h hσ hσ4 hxy hnbr hadj hdeg_ge4
          hBx_eq' hBy_eq' hzx_b hb_zy hzx_zy (Or.inl hbzx) hcard_ge
    · -- Case (2, 1, 1)
      obtain ⟨z1, z2, hz12, hzx_eq⟩ := Finset.card_eq_two.mp hAx2
      obtain ⟨zy, hzy_eq⟩ := Finset.card_eq_one.mp hAy1
      have hz1_Bx : z1 ∈ Bx := (Finset.mem_sdiff.mp (show z1 ∈ Ax from by rw [hzx_eq]; simp)).1
      have hz1_nBy : z1 ∉ By := (Finset.mem_sdiff.mp (show z1 ∈ Ax from by rw [hzx_eq]; simp)).2
      have hz2_Bx : z2 ∈ Bx := (Finset.mem_sdiff.mp (show z2 ∈ Ax from by rw [hzx_eq]; simp)).1
      have hz2_nBy : z2 ∉ By := (Finset.mem_sdiff.mp (show z2 ∈ Ax from by rw [hzx_eq]; simp)).2
      have hzy_By : zy ∈ By := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).1
      have hzy_nBx : zy ∉ Bx := (Finset.mem_sdiff.mp (show zy ∈ Ay from by rw [hzy_eq]; simp)).2
      have hBx_eq' : Bx = {z1, z2, b} := by
        have h1 : Bx = Ax ∪ M := (Finset.sdiff_union_inter Bx By).symm
        rw [h1, hzx_eq, hb_eq, Finset.union_singleton, Finset.insert_comm b z1, Finset.pair_comm b z2]
      have hBy_eq' : By = {b, zy} := by
        have h1 : By = Ay ∪ M := by have h := (Finset.sdiff_union_inter By Bx).symm; dsimp only [Ay, M]; rwa [Finset.inter_comm] at h
        rw [h1, hzy_eq, hb_eq, Finset.singleton_union, Finset.pair_comm]
      exact sigma_four_deg_two_adj_case_211 G h hσ hσ4 hxy hnbr hadj hdeg_ge4
        hBx_eq' hBy_eq' hz12 (fun he => hz1_nBy (he ▸ hb_By)) (fun he => hz2_nBy (he ▸ hb_By))
        (fun he => hzy_nBx (he ▸ hb_Bx)) (fun he => hz1_nBy (he ▸ hzy_By)) (fun he => hz2_nBy (he ▸ hzy_By))
        hcard_ge
    · -- Case (1, 1, 2): swap x and y!
      obtain ⟨zx, hzx_eq⟩ := Finset.card_eq_one.mp hAx1
      obtain ⟨z1, z2, hz12, hzy_eq⟩ := Finset.card_eq_two.mp hAy2
      have hz1_By : z1 ∈ By := (Finset.mem_sdiff.mp (show z1 ∈ Ay from by rw [hzy_eq]; simp)).1
      have hz1_nBx : z1 ∉ Bx := (Finset.mem_sdiff.mp (show z1 ∈ Ay from by rw [hzy_eq]; simp)).2
      have hz2_By : z2 ∈ By := (Finset.mem_sdiff.mp (show z2 ∈ Ay from by rw [hzy_eq]; simp)).1
      have hz2_nBx : z2 ∉ Bx := (Finset.mem_sdiff.mp (show z2 ∈ Ay from by rw [hzy_eq]; simp)).2
      have hzx_Bx : zx ∈ Bx := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).1
      have hzx_nBy : zx ∉ By := (Finset.mem_sdiff.mp (show zx ∈ Ax from by rw [hzx_eq]; simp)).2
      have hBy_eq' : By = {z1, z2, b} := by
        have h1 : By = Ay ∪ M := by have h := (Finset.sdiff_union_inter By Bx).symm; dsimp only [Ay, M]; rwa [Finset.inter_comm] at h
        rw [h1, hzy_eq, hb_eq, Finset.union_singleton, Finset.insert_comm b z1, Finset.pair_comm b z2]
      have hBx_eq' : Bx = {b, zx} := by
        have h1 : Bx = Ax ∪ M := (Finset.sdiff_union_inter Bx By).symm
        rw [h1, hzx_eq, hb_eq, Finset.singleton_union, Finset.pair_comm]
      have hnbr' : G.neighborFinset w = {y, x} := by rw [hnbr, Finset.pair_comm]
      exact sigma_four_deg_two_adj_case_211 G h hσ hσ4 hxy.symm hnbr' hadj.symm hdeg_ge4
        hBy_eq' hBx_eq' hz12 (fun he => hz1_nBx (he ▸ hb_Bx)) (fun he => hz2_nBx (he ▸ hb_Bx))
        (fun he => hzx_nBy (he ▸ hb_By)) (fun he => hz1_nBx (he ▸ hzx_Bx)) (fun he => hz2_nBx (he ▸ hzx_Bx))
        hcard_ge

/-- Order bound for `σ(G) = 4` when a vertex of degree `2` exists: `|V(G)| ≤ 11`. -/
theorem card_le_eleven_of_sigma_eq_four_of_exists_deg_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (hw : ∃ w : α, G.degree w = 2) :
    Fintype.card α ≤ 11 := by
  classical
  obtain ⟨w, hw2⟩ := hw
  have hcard : (G.neighborFinset w).card = 2 := by rw [G.card_neighborFinset_eq_degree, hw2]
  obtain ⟨x, y, hxy, hnbr⟩ := Finset.card_eq_two.mp hcard
  by_cases hadj : G.Adj x y
  · exact card_le_eleven_of_sigma_eq_four_deg_two_adj G h hσ hσ4 hxy hnbr hadj
  · have hle := card_le_two_sigma_add_three_of_deg_two_nonadj_of_sigma_le_six
      G h hσ (by omega) (by omega) hxy hnbr hadj
    omega

/-- Any connected WOWII 189 graph with `σ(G) = 4` and a vertex of degree `2` is traceable. -/
theorem conjecture189_of_sigma_eq_four_of_exists_deg_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (hw : ∃ w : α, G.degree w = 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have h11 := card_le_eleven_of_sigma_eq_four_of_exists_deg_two G h hσ hσ4 hw
  exact conjecture189_of_card_le_two_sigma_add_three G h hσ (by omega)

/-- Any non-traceable connected WOWII 189 graph with `σ(G) = 4` and `δ(G) ≥ 2` has `δ(G) ≥ 3`. -/
theorem minDeg_ge_three_of_sigma_eq_four_of_not_traceable [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    (hnt : ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∀ v : α, 3 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hv2 : G.degree v = 2 := by have := hmin2 v; omega
  exact hnt (conjecture189_of_sigma_eq_four_of_exists_deg_two G h hσ hσ4 ⟨v, hv2⟩)

/-- At `σ(G) = 4` with `δ(G) ≥ 2`, no longest path in a connected WOWII 189 graph
can miss only a single vertex. -/
theorem not_singleton_compl_of_sigma_eq_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : secondSmallestDegree G = 4)
    (hmin2 : ∀ v : α, 2 ≤ G.degree v)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w) : False := by
  have hN_w : ∀ v : α, G.Adj w v → v ∈ p.support := fun v hv => by
    by_contra hnv
    have hvw := hW_eq v hnv
    rw [hvw] at hv
    exact G.loopless.irrefl _ hv
  have hw_lt : G.degree w < secondSmallestDegree G :=
    degree_lt_sigma_of_neighbors_on_path G h hσ hmax hp hlen hw hN_w
  have hw_ge2 : 2 ≤ G.degree w := hmin2 w
  have hw_cases : G.degree w = 2 ∨ G.degree w = 3 := by omega
  rcases hw_cases with hw2 | hw3
  · obtain ⟨a', b', q, hq_ham⟩ :=
      conjecture189_of_sigma_eq_four_of_exists_deg_two G h hσ hσ4 ⟨w, hw2⟩
    have hq_path : q.IsPath := hq_ham.isPath
    have hq_len : q.length + 1 = Fintype.card α := by
      have := hq_ham.length_support
      rw [Walk.length_support] at this
      omega
    have hp_sub : p.support.toFinset ⊆ (Finset.univ : Finset α).erase w := fun z hz => by
      rw [List.mem_toFinset] at hz
      exact Finset.mem_erase.mpr ⟨fun heq => hw (heq ▸ hz), Finset.mem_univ _⟩
    have hp_card : p.support.toFinset.card ≤ Fintype.card α - 1 := by
      calc
        p.support.toFinset.card ≤ ((Finset.univ : Finset α).erase w).card := Finset.card_le_card hp_sub
        _ = Fintype.card α - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hp_supp_card : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    have hq_le := hmax a' b' q hq_path
    omega
  · have hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v := fun v hv =>
      degree_ge_sigma_of_lt_unique G hw_lt (fun heq => hw (heq ▸ hv))
    exact not_tight_outside_of_sigma_le_five G h hσ (by omega) (by omega) hmax hp hlen hw
      hN_w (by omega) hdeg_P hW_eq

end DegTwoOrder

end Wowii189
