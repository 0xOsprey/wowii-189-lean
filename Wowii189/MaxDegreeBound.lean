module

public import Wowii189.ComponentBounds

/-!
# Universal Maximum-Degree Bound $\Delta(G) \le 3\sigma(G) - 1$

Proves the universal degree upper bound valid across all $\sigma(G) \ge 1$ in any nontrivial
connected graph satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$:

1. `exists_degree_eq_sigma`: every nontrivial finite simple graph has a vertex of degree $\sigma(G)$.
2. `degree_add_one_le_three_sigma`: for every vertex $u$, $\deg(u) + 1 \le 3\sigma(G)$.
3. `degree_le_three_sigma_sub_one`: $\deg(u) \le 3\sigma(G) - 1$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section MaxDegreeBound

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Every nontrivial finite simple graph has a vertex whose degree equals `secondSmallestDegree G`. -/
theorem exists_degree_eq_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ z : α, G.degree z = secondSmallestDegree G := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a rest =>
        cases hrest : rest with
        | nil => simp [h, hrest] at hlen
        | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb : secondSmallestDegree G = b := by
    simp [secondSmallestDegree, ds, hds]
  have hb_mem : b ∈ ds := by simp [hds]
  have hb_map : b ∈ Finset.univ.val.map fun v : α => G.degree v := by
    simpa [ds, degreeSequence] using hb_mem
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp hb_map
  exact ⟨z, hz.trans hb.symm⟩

/-- **Universal Maximum-Degree Bound**: In any nontrivial connected WOWII 189 graph $G$,
every vertex $u$ satisfies $\deg(u) + 1 \le 3\sigma(G)$. -/
theorem degree_add_one_le_three_sigma [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (u : α) :
    G.degree u + 1 ≤ 3 * secondSmallestDegree G := by
  classical
  obtain ⟨z, hz⟩ := exists_degree_eq_sigma G
  have hσ_pos : 0 < secondSmallestDegree G := secondSmallestDegree_pos_of_connected G h
  set σ := secondSmallestDegree G
  set r := G.dist z u
  by_cases hr0 : r = 0
  · have hzu : z = u := h.dist_eq_zero_iff.mp hr0
    subst hzu
    rw [hz]
    omega
  · by_cases hr1 : r = 1
    · have hzu : G.Adj z u := SimpleGraph.dist_eq_one_iff_adj.mp hr1
      have hN2_z : (secondNeighbors G z).card ≤ σ := card_secondNeighbors_le_sigma G h hσ z
      have hu_mem_z : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr hzu
      have hsub : G.neighborFinset u ⊆
          insert z ((G.neighborFinset z).erase u ∪ secondNeighbors G z) := by
        intro v hv
        have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        by_cases hvz : v = z
        · subst hvz; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hadj : G.Adj z v
          · exact Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨huv.ne.symm, (G.mem_neighborFinset z v).mpr hadj⟩)
          · exact Finset.mem_union_right _
              (mem_secondNeighbors.mpr ⟨hvz, hadj, u, hzu, huv⟩)
      have hc := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hc
      have hc_ins : (insert z ((G.neighborFinset z).erase u ∪ secondNeighbors G z)).card ≤
          1 + ((G.neighborFinset z).erase u ∪ secondNeighbors G z).card := by
        have := Finset.card_insert_le z ((G.neighborFinset z).erase u ∪ secondNeighbors G z)
        omega
      have hc_un := Finset.card_union_le ((G.neighborFinset z).erase u) (secondNeighbors G z)
      have hc_er : ((G.neighborFinset z).erase u).card = σ - 1 := by
        rw [Finset.card_erase_of_mem hu_mem_z, G.card_neighborFinset_eq_degree, hz]
      omega
    · by_cases hr2 : r = 2
      · obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist z u
        have hq2 : q.length = 2 := hq.trans hr2
        let p₁ := q.getVert 1
        have hzp₁ : G.Adj z p₁ := by
          have := q.adj_getVert_succ (i := 0) (by omega)
          simpa [Walk.getVert_zero] using this
        have hp₁u : G.Adj p₁ u := by
          have := q.adj_getVert_succ (i := 1) (by omega)
          have hq2_vert : q.getVert 2 = u := by rw [← hq2, Walk.getVert_length]
          simpa [hq2_vert] using this
        have hnzu : ¬ G.Adj z u := by
          intro hadj
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          omega
        let X := G.neighborFinset u ∩ G.neighborFinset p₁
        have hNu_sub : G.neighborFinset u ⊆ insert p₁ (X ∪ secondNeighbors G p₁) := by
          intro v hv
          have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
          by_cases hvp₁ : v = p₁
          · subst hvp₁; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hadj : G.Adj p₁ v
            · exact Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hv, (G.mem_neighborFinset p₁ v).mpr hadj⟩)
            · exact Finset.mem_union_right _
                (mem_secondNeighbors.mpr ⟨hvp₁, hadj, u, hp₁u, huv⟩)
        have hc_Nu : G.degree u ≤ 1 + X.card + σ := by
          have h1 := Finset.card_le_card hNu_sub
          rw [G.card_neighborFinset_eq_degree] at h1
          have h2 := Finset.card_insert_le p₁ (X ∪ secondNeighbors G p₁)
          have h3 := Finset.card_union_le X (secondNeighbors G p₁)
          have h4 := card_secondNeighbors_le_sigma G h hσ p₁
          omega
        have hX_sub : X ⊆ (G.neighborFinset z).erase p₁ ∪ (secondNeighbors G z).erase u := by
          intro v hv
          obtain ⟨hvu_mem, hvp₁_mem⟩ := Finset.mem_inter.mp hv
          have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvu_mem
          have hp₁v : G.Adj p₁ v := (G.mem_neighborFinset p₁ v).mp hvp₁_mem
          have hvz : v ≠ z := fun heq => hnzu (heq ▸ huv).symm
          by_cases hadj : G.Adj z v
          · exact Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hp₁v.ne.symm, (G.mem_neighborFinset z v).mpr hadj⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_erase.mpr
                ⟨huv.ne.symm, mem_secondNeighbors.mpr ⟨hvz, hadj, p₁, hzp₁, hp₁v⟩⟩)
        have hp₁_mem_z : p₁ ∈ G.neighborFinset z := (G.mem_neighborFinset z p₁).mpr hzp₁
        have hu_mem_N2z : u ∈ secondNeighbors G z :=
          mem_secondNeighbors.mpr
            ⟨fun heq => by
              have hz0 : G.dist z u = 0 := heq ▸ SimpleGraph.dist_self
              exact hr0 hz0,
            hnzu, p₁, hzp₁, hp₁u⟩
        have hc_er1 : ((G.neighborFinset z).erase p₁).card = σ - 1 := by
          rw [Finset.card_erase_of_mem hp₁_mem_z, G.card_neighborFinset_eq_degree, hz]
        have hc_er2 : ((secondNeighbors G z).erase u).card ≤ σ - 1 := by
          have h1 := card_secondNeighbors_le_sigma G h hσ z
          rw [Finset.card_erase_of_mem hu_mem_N2z]
          omega
        have hc_X : X.card ≤ (σ - 1) + (σ - 1) := by
          have h1 := Finset.card_le_card hX_sub
          have h2 := Finset.card_union_le ((G.neighborFinset z).erase p₁) ((secondNeighbors G z).erase u)
          omega
        omega
      · have hr3 : 3 ≤ r := by omega
        obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist z u
        have hq_ge : 3 ≤ q.length := by omega
        let p₁ := q.getVert (r - 1)
        let p₂ := q.getVert (r - 2)
        let p₃ := q.getVert (r - 3)
        have hp₃p₂ : G.Adj p₃ p₂ := by
          have := q.adj_getVert_succ (i := r - 3) (by omega)
          rwa [show r - 3 + 1 = r - 2 by omega] at this
        have hp₂p₁ : G.Adj p₂ p₁ := by
          have := q.adj_getVert_succ (i := r - 2) (by omega)
          rwa [show r - 2 + 1 = r - 1 by omega] at this
        have hp₁u : G.Adj p₁ u := by
          have := q.adj_getVert_succ (i := r - 1) (by omega)
          have hqr : q.getVert r = u := by
            rw [show r = q.length by omega, Walk.getVert_length]
          simpa [show r - 1 + 1 = r by omega, hqr] using this
        have hdp₁ : G.dist z p₁ = r - 1 := dist_getVert_of_shortest hq (by omega)
        have hdp₂ : G.dist z p₂ = r - 2 := dist_getVert_of_shortest hq (by omega)
        have hdp₃ : G.dist z p₃ = r - 3 := dist_getVert_of_shortest hq (by omega)
        have hnp₂u : ¬ G.Adj p₂ u := by
          intro hadj
          have htri : G.dist z u ≤ G.dist z p₂ + G.dist p₂ u := h.dist_triangle
          have hd1 : G.dist p₂ u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          omega
        have hup₂_ne : u ≠ p₂ := by
          intro heq
          have : G.dist z u = G.dist z p₂ := congrArg (G.dist z) heq
          omega
        have hu_N2p₂ : u ∈ secondNeighbors G p₂ :=
          mem_secondNeighbors.mpr ⟨hup₂_ne, hnp₂u, p₁, hp₂p₁, hp₁u⟩
        have hnp₃p₁ : ¬ G.Adj p₃ p₁ := by
          intro hadj
          have htri : G.dist z p₁ ≤ G.dist z p₃ + G.dist p₃ p₁ := h.dist_triangle
          have hd1 : G.dist p₃ p₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          omega
        have hp₁p₃_ne : p₁ ≠ p₃ := by
          intro heq
          have : G.dist z p₁ = G.dist z p₃ := congrArg (G.dist z) heq
          omega
        have hp₁_N2p₃ : p₁ ∈ secondNeighbors G p₃ :=
          mem_secondNeighbors.mpr ⟨hp₁p₃_ne, hnp₃p₁, p₂, hp₃p₂, hp₂p₁⟩
        let X := G.neighborFinset u ∩ G.neighborFinset p₁
        have hNu_sub : G.neighborFinset u ⊆ insert p₁ (X ∪ secondNeighbors G p₁) := by
          intro v hv
          have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
          by_cases hvp₁ : v = p₁
          · subst hvp₁; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hadj : G.Adj p₁ v
            · exact Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hv, (G.mem_neighborFinset p₁ v).mpr hadj⟩)
            · exact Finset.mem_union_right _
                (mem_secondNeighbors.mpr ⟨hvp₁, hadj, u, hp₁u, huv⟩)
        have hc_Nu : G.degree u ≤ 1 + X.card + σ := by
          have h1 := Finset.card_le_card hNu_sub
          rw [G.card_neighborFinset_eq_degree] at h1
          have h2 := Finset.card_insert_le p₁ (X ∪ secondNeighbors G p₁)
          have h3 := Finset.card_union_le X (secondNeighbors G p₁)
          have h4 := card_secondNeighbors_le_sigma G h hσ p₁
          omega
        let Y := X ∩ G.neighborFinset p₂
        have hX_sub : X ⊆ Y ∪ (secondNeighbors G p₂).erase u := by
          intro v hv
          obtain ⟨hvu_mem, hvp₁_mem⟩ := Finset.mem_inter.mp hv
          have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvu_mem
          have hp₁v : G.Adj p₁ v := (G.mem_neighborFinset p₁ v).mp hvp₁_mem
          have hvp₂_ne : v ≠ p₂ := fun heq => hnp₂u (heq ▸ huv).symm
          by_cases hadj : G.Adj p₂ v
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hv, (G.mem_neighborFinset p₂ v).mpr hadj⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_erase.mpr
                ⟨huv.ne.symm, mem_secondNeighbors.mpr ⟨hvp₂_ne, hadj, p₁, hp₂p₁, hp₁v⟩⟩)
        have hc_X : X.card ≤ Y.card + (σ - 1) := by
          have h1 := Finset.card_le_card hX_sub
          have h2 := Finset.card_union_le Y ((secondNeighbors G p₂).erase u)
          have h3 := card_secondNeighbors_le_sigma G h hσ p₂
          rw [Finset.card_erase_of_mem hu_N2p₂] at h2
          omega
        have hY_sub : Y ⊆ (secondNeighbors G p₃).erase p₁ := by
          intro v hv
          obtain ⟨hvX, hvp₂_mem⟩ := Finset.mem_inter.mp hv
          obtain ⟨hvu_mem, hvp₁_mem⟩ := Finset.mem_inter.mp hvX
          have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvu_mem
          have hp₁v : G.Adj p₁ v := (G.mem_neighborFinset p₁ v).mp hvp₁_mem
          have hp₂v : G.Adj p₂ v := (G.mem_neighborFinset p₂ v).mp hvp₂_mem
          have hvp₃_ne : v ≠ p₃ := by
            intro heq
            have htri : G.dist z u ≤ G.dist z p₃ + G.dist p₃ u := h.dist_triangle
            have hd1 : G.dist p₃ u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (heq ▸ huv.symm)
            omega
          have hnp₃v : ¬ G.Adj p₃ v := by
            intro hadj
            have htri₁ : G.dist z v ≤ G.dist z p₃ + G.dist p₃ v := h.dist_triangle
            have hd₁ : G.dist p₃ v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            have htri₂ : G.dist z u ≤ G.dist z v + G.dist v u := h.dist_triangle
            have hd₂ : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm
            omega
          exact Finset.mem_erase.mpr
            ⟨hp₁v.ne.symm, mem_secondNeighbors.mpr ⟨hvp₃_ne, hnp₃v, p₂, hp₃p₂, hp₂v⟩⟩
        have hc_Y : Y.card ≤ σ - 1 := by
          have h1 := Finset.card_le_card hY_sub
          have h2 := card_secondNeighbors_le_sigma G h hσ p₃
          rw [Finset.card_erase_of_mem hp₁_N2p₃] at h1
          omega
        omega

/-- Corollary: every vertex $u$ in a nontrivial connected WOWII 189 graph satisfies
$\deg(u) \le 3\sigma(G) - 1$. -/
theorem degree_le_three_sigma_sub_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (u : α) :
    G.degree u ≤ 3 * secondSmallestDegree G - 1 := by
  have := degree_add_one_le_three_sigma G h hσ u
  omega

end MaxDegreeBound

end Wowii189
