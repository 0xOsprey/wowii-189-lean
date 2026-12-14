module

public import Wowii189.Defs

/-!
# Classification and Traceability for $\sigma(G) = 1$

Proves Theorem 2 (`card_le_four_of_sigma_eq_one` and `conjecture189_of_sigma_eq_one`):
every nontrivial connected finite simple graph $G$ satisfying $\sigma(G) = 1$ and
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ has $|V(G)| \le 4$
and admits a Hamiltonian path.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section SigmaOne

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma getVert_dist_of_walk {G : SimpleGraph α} (h : G.Connected) :
    ∀ {u v : α} (p : G.Walk u v), p.length = G.dist u v →
      ∀ k : ℕ, k ≤ p.length → G.dist u (p.getVert k) = k ∧ G.dist (p.getVert k) v = p.length - k
  | u, _, .nil, _, k, hk => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp [SimpleGraph.dist_self]
  | u, v, .cons (v := u') huu' q, hp, k, hk => by
      have hq_le : G.dist u' v ≤ q.length := SimpleGraph.dist_le q
      have htri : G.dist u v ≤ 1 + G.dist u' v := by
        simpa [SimpleGraph.dist_eq_one_iff_adj.mpr huu'] using h.dist_triangle (u := u) (v := u') (w := v)
      have hq_len : q.length = G.dist u' v := by
        simp only [Walk.length_cons] at hp
        omega
      cases k with
      | zero =>
          simp only [Walk.getVert_zero, SimpleGraph.dist_self, Nat.sub_zero, true_and]
          exact hp.symm
      | succ k =>
          have hk' : k ≤ q.length := by
            simp only [Walk.length_cons] at hk
            omega
          obtain ⟨ih1, ih2⟩ := getVert_dist_of_walk h q hq_len k hk'
          have htri1 : G.dist u (q.getVert k) ≤ 1 + k := by
            have h0 := h.dist_triangle (u := u) (v := u') (w := q.getVert k)
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr huu', ih1] at h0
            exact h0
          have htri2 : q.length + 1 ≤ G.dist u (q.getVert k) + (q.length - k) := by
            have h0 := h.dist_triangle (u := u) (v := q.getVert k) (w := v)
            rw [ih2, ← hp, Walk.length_cons] at h0
            exact h0
          simp only [Walk.getVert_cons_succ, Walk.length_cons]
          constructor <;> omega

omit [Fintype α] [DecidableEq α] in
private lemma exists_dist_eq_of_le {G : SimpleGraph α} (h : G.Connected)
    {u v : α} {k : ℕ} (hk : k ≤ G.dist u v) :
    ∃ w : α, G.dist u w = k := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  exact ⟨p.getVert k, (getVert_dist_of_walk h p hp k (hp ▸ hk)).1⟩

private lemma exists_hamiltonian_walk_le_four [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h1 : secondSmallestDegree G = 1) :
    Fintype.card α ≤ 4 ∧ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨x, _, _, hxdeg, _⟩ :=
    exists_distinct_degree_one_of_secondSmallestDegree_eq_one G h h1
  have hcard1 : (G.neighborFinset x).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hxdeg]
  obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hcard1
  have hxx' : G.Adj x x' := (G.mem_neighborFinset x x').mp (hx' ▸ Finset.mem_singleton_self x')
  have hadj_x : ∀ u : α, G.Adj x u → u = x' := fun u hu =>
    Finset.mem_singleton.mp (hx' ▸ (G.mem_neighborFinset x u).mpr hu)
  have hne_xx' : x ≠ x' := G.ne_of_adj hxx'
  have hx_even_card : (Finset.univ.filter fun w => w ≠ x ∧ Even (G.dist x w)).card ≤ 1 := by
    simpa [h1] using card_pos_even_dist_le_sigma G hσ x
  have hdist_le_3 : ∀ w : α, G.dist x w ≤ 3 := by
    intro w
    by_contra hlt
    push Not at hlt
    obtain ⟨u₂, hu₂⟩ := exists_dist_eq_of_le h (show 2 ≤ G.dist x w by omega)
    obtain ⟨u₄, hu₄⟩ := exists_dist_eq_of_le h (show 4 ≤ G.dist x w by omega)
    have hu₂_x : u₂ ≠ x := by rintro rfl; simp [SimpleGraph.dist_self] at hu₂
    have hu₄_x : u₄ ≠ x := by rintro rfl; simp [SimpleGraph.dist_self] at hu₄
    have hu₂₄ : u₂ ≠ u₄ := by rintro rfl; omega
    have hsub : ({u₂, u₄} : Finset α) ⊆ Finset.univ.filter fun u => u ≠ x ∧ Even (G.dist x u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂_x, hu₂ ▸ ⟨1, rfl⟩⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₄_x, hu₄ ▸ ⟨2, rfl⟩⟩
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hu₂₄] at hcard2
    omega
  by_cases hz : ∃ z : α, G.dist x z = 2
  · obtain ⟨z, hxz⟩ := hz
    have hzx : z ≠ x := by rintro rfl; simp [SimpleGraph.dist_self] at hxz
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x z
    have hp2 : p.length = 2 := hp.trans hxz
    have hx'z : G.Adj x' z := by
      cases p with
      | nil => simp at hp2
      | @cons _ u _ hxu q =>
          have hux' : u = x' := hadj_x u hxu
          subst hux'
          cases q with
          | nil => simp at hp2
          | @cons _ v _ huv r =>
              cases r with
              | nil => exact huv
              | cons _ _ => simp at hp2
    have hne_x'z : x' ≠ z := G.ne_of_adj hx'z
    -- z is the unique vertex ≠ x with Even (G.dist x w)
    have huniq_z : ∀ w : α, w ≠ x → Even (G.dist x w) → w = z := by
      intro w hwx hwe
      by_contra hwz
      have hsub : ({w, z} : Finset α) ⊆ Finset.univ.filter fun u => u ≠ x ∧ Even (G.dist x u) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, hwe⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx, hxz ▸ ⟨1, rfl⟩⟩
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hwz] at hcard2
      omega
    -- Any vertex w ∉ {x, x', z} has dist x w = 3, is adjacent to z, and has dist x' w = 2
    have houtside : ∀ w : α, w ≠ x → w ≠ x' → w ≠ z → G.Adj z w ∧ G.dist x' w = 2 := by
      intro w hwx hwx' hwz
      have hdw_ne0 : G.dist x w ≠ 0 := by
        simp only [ne_eq, h.dist_eq_zero_iff]
        exact hwx.symm
      have hdw_ne1 : G.dist x w ≠ 1 := by
        simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        intro hadj
        exact hwx' (hadj_x w hadj)
      have hdw_ne2 : G.dist x w ≠ 2 := by
        intro hd2
        exact hwz (huniq_z w hwx (hd2 ▸ ⟨1, rfl⟩))
      have hdw_le3 : G.dist x w ≤ 3 := hdist_le_3 w
      have hdw3 : G.dist x w = 3 := by omega
      obtain ⟨pw, hpw⟩ := h.exists_walk_length_eq_dist x w
      have hpw3 : pw.length = 3 := hpw.trans hdw3
      have hzw : G.Adj z w := by
        cases pw with
        | nil => simp at hpw3
        | @cons _ u₁ _ hxu₁ q₁ =>
            have hu₁x' : u₁ = x' := hadj_x u₁ hxu₁
            subst hu₁x'
            cases q₁ with
            | nil => simp at hpw3
            | @cons _ u₂ _ hx'u₂ q₂ =>
                have hu₂_le2 : G.dist x u₂ ≤ 2 := by
                  have := SimpleGraph.dist_le (Walk.cons hxx' (Walk.cons hx'u₂ .nil))
                  simpa using this
                have h2_le_u₂ : 2 ≤ G.dist x u₂ := by
                  cases q₂ with
                  | nil => simp at hpw3
                  | @cons _ u₃ _ hu₂u₃ q₃ =>
                      cases q₃ with
                      | nil =>
                          have htri : G.dist x w ≤ G.dist x u₂ + G.dist u₂ w := h.dist_triangle
                          have hd_u₂w : G.dist u₂ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu₂u₃
                          omega
                      | cons _ _ => simp at hpw3
                have hu₂_eq2 : G.dist x u₂ = 2 := by omega
                have hu₂_nex : u₂ ≠ x := by rintro rfl; simp [SimpleGraph.dist_self] at hu₂_eq2
                have hu₂_eqz : u₂ = z := huniq_z u₂ hu₂_nex (hu₂_eq2 ▸ ⟨1, rfl⟩)
                subst hu₂_eqz
                cases q₂ with
                | nil => simp at hpw3
                | @cons _ v _ hzv r =>
                    cases r with
                    | nil => exact hzv
                    | cons _ _ => simp at hpw3
      have hdx'w_le2 : G.dist x' w ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hx'z (Walk.cons hzw .nil))
      have hdx'w_ne0 : G.dist x' w ≠ 0 := by
        simp only [ne_eq, h.dist_eq_zero_iff]
        exact hwx'.symm
      have hdx'w_ne1 : G.dist x' w ≠ 1 := by
        simp only [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        intro hx'w
        have hle2 : G.dist x w ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hxx' (Walk.cons hx'w .nil))
        omega
      exact ⟨hzw, by omega⟩
    have hx'_even_card : (Finset.univ.filter fun w => w ≠ x' ∧ Even (G.dist x' w)).card ≤ 1 := by
      simpa [h1] using card_pos_even_dist_le_sigma G hσ x'
    by_cases hw_ex : ∃ w : α, w ≠ x ∧ w ≠ x' ∧ w ≠ z
    · obtain ⟨w, hwx, hwx', hwz⟩ := hw_ex
      obtain ⟨hzw, hdx'w⟩ := houtside w hwx hwx' hwz
      have hall : ∀ u : α, u ∈ ({x, x', z, w} : Finset α) := by
        intro u
        by_cases hux : u = x
        · simp [hux]
        by_cases hux' : u = x'
        · simp [hux']
        by_cases huz : u = z
        · simp [huz]
        have hu_eq : u = w := by
          by_contra huw
          obtain ⟨_, hdx'u⟩ := houtside u hux hux' huz
          have hsub : ({u, w} : Finset α) ⊆ Finset.univ.filter fun v => v ≠ x' ∧ Even (G.dist x' v) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux', hdx'u ▸ ⟨1, rfl⟩⟩
            · rw [Finset.mem_singleton.mp hv']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx', hdx'w ▸ ⟨1, rfl⟩⟩
          have hcard2 := Finset.card_le_card hsub
          rw [Finset.card_pair huw] at hcard2
          omega
        simp [hu_eq]
      have hcard_le : Fintype.card α ≤ 4 := by
        calc
          Fintype.card α = Finset.univ.card := rfl
          _ ≤ ({x, x', z, w} : Finset α).card := Finset.card_le_card fun u _ => hall u
          _ ≤ 4 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
            refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
            simp
      refine ⟨hcard_le, x, w, Walk.cons hxx' (Walk.cons hx'z (Walk.cons hzw .nil)), ?_⟩
      refine Walk.IsPath.isHamiltonian_of_mem ?_ ?_
      · refine Walk.IsPath.mk' ?_
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_xx', hzx.symm, hwx.symm⟩, ⟨hne_x'z, hwx'.symm⟩, hwz.symm⟩
      · intro u
        have hu := hall u
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hu
    · push Not at hw_ex
      have hall : ∀ u : α, u ∈ ({x, x', z} : Finset α) := by
        intro u
        by_cases hux : u = x
        · simp [hux]
        by_cases hux' : u = x'
        · simp [hux']
        simp [hw_ex u hux hux']
      have hcard_le : Fintype.card α ≤ 4 := by
        calc
          Fintype.card α = Finset.univ.card := rfl
          _ ≤ ({x, x', z} : Finset α).card := Finset.card_le_card fun u _ => hall u
          _ ≤ 3 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
            simp
          _ ≤ 4 := by omega
      refine ⟨hcard_le, x, z, Walk.cons hxx' (Walk.cons hx'z .nil), ?_⟩
      refine Walk.IsPath.isHamiltonian_of_mem ?_ ?_
      · refine Walk.IsPath.mk' ?_
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_xx', hzx.symm⟩, hne_x'z⟩
      · intro u
        have hu := hall u
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        simpa [Finset.mem_insert, Finset.mem_singleton] using hu
  · push Not at hz
    have hall : ∀ u : α, u ∈ ({x, x'} : Finset α) := by
      intro u
      have hle1 : G.dist x u ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        obtain ⟨z, hxz⟩ := exists_dist_eq_of_le h (show 2 ≤ G.dist x u by omega)
        exact hz z hxz
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hd0 | hd1
      · simp [(h.dist_eq_zero_iff).mp hd0]
      · simp [hadj_x u (SimpleGraph.dist_eq_one_iff_adj.mp hd1)]
    have hcard_le : Fintype.card α ≤ 4 := by
      calc
        Fintype.card α = Finset.univ.card := rfl
        _ ≤ ({x, x'} : Finset α).card := Finset.card_le_card fun u _ => hall u
        _ ≤ 2 := Finset.card_le_two
        _ ≤ 4 := by omega
    refine ⟨hcard_le, x, x', Walk.cons hxx' .nil, ?_⟩
    refine Walk.IsPath.isHamiltonian_of_mem ?_ ?_
    · refine Walk.IsPath.mk' ?_
      simp [hne_xx']
    · intro u
      have hu := hall u
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      simpa [Finset.mem_insert, Finset.mem_singleton] using hu

omit [DecidableEq α] in
theorem card_le_four_of_sigma_eq_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h1 : secondSmallestDegree G = 1) :
    Fintype.card α ≤ 4 := by
  classical
  exact (exists_hamiltonian_walk_le_four G h hσ h1).1

theorem conjecture189_of_sigma_eq_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h1 : secondSmallestDegree G = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  (exists_hamiltonian_walk_le_four G h hσ h1).2

end SigmaOne

end Wowii189
