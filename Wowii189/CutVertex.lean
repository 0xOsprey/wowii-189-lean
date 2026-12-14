module

public import Wowii189.Defs

/-!
# Cut-Vertex Obstruction for WOWII Conjecture 189

Proves Theorem 1 (`cut_vertex_at_most_two_components`): under the hypothesis
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ on a nontrivial connected finite
simple graph $G$, deleting any vertex $c$ leaves at most $2$ connected components.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section CutVertex

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma exists_adj_cut_of_walk {G : SimpleGraph α} {c : α} :
    ∀ {u : α} (_p : G.Walk u c) (hu : u ≠ c),
      ∃ x : {v : α // v ≠ c}, (G.induce {v | v ≠ c}).Reachable ⟨u, hu⟩ x ∧ G.Adj c x.1
  | _, .nil, hu => (hu rfl).elim
  | u, .cons (v := v) huv rest, hu => by
      by_cases hv : v = c
      · subst hv
        exact ⟨⟨u, hu⟩, .refl _, huv.symm⟩
      · obtain ⟨x, hx, hadj⟩ := exists_adj_cut_of_walk rest hv
        exact ⟨x, (SimpleGraph.Adj.reachable (by simp [huv])).trans hx, hadj⟩

omit [Fintype α] in
theorem exists_adj_cut_of_component {G : SimpleGraph α} (h : G.Connected)
    (c : α) (C : (G.induce {v : α | v ≠ c}).ConnectedComponent) :
    ∃ x : {v : α // v ≠ c},
      (G.induce {v : α | v ≠ c}).connectedComponentMk x = C ∧ G.Adj c x.1 := by
  obtain ⟨y, rfl⟩ := C.exists_rep
  obtain ⟨p⟩ := h y.1 c
  obtain ⟨x, hreach, hadj⟩ := exists_adj_cut_of_walk p y.2
  exact ⟨x, ConnectedComponent.eq.mpr hreach.symm, hadj⟩

omit [Fintype α] in
theorem dist_eq_add_of_not_reachable_induce_compl {G : SimpleGraph α} (h : G.Connected)
    {c u w : α} (hu : u ≠ c) (hw : w ≠ c)
    (hnr : ¬ (G.induce {v : α | v ≠ c}).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    G.dist u w = G.dist u c + G.dist c w := by
  classical
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u w
  have hc : c ∈ p.support := by
    by_contra hnc
    have hsub : ∀ x ∈ p.support, x ∈ {v : α | v ≠ c} := fun x hx hxc => hnc (hxc ▸ hx)
    exact hnr ⟨p.induce {v : α | v ≠ c} hsub⟩
  have hsplit : (p.takeUntil c hc).length + (p.dropUntil c hc).length = G.dist u w := by
    rw [← Walk.length_append, Walk.take_spec p hc, hp]
  have hle : G.dist u c + G.dist c w ≤ G.dist u w := by
    rw [← hsplit]
    exact Nat.add_le_add (SimpleGraph.dist_le _) (SimpleGraph.dist_le _)
  exact le_antisymm h.dist_triangle hle

noncomputable def compVerts (G : SimpleGraph α) (c : α)
    (C : (G.induce {v : α | v ≠ c}).ConnectedComponent) : Finset α :=
  by
    classical
    exact Finset.univ.filter fun w =>
      ∃ hw : w ≠ c, (G.induce {v : α | v ≠ c}).connectedComponentMk ⟨w, hw⟩ = C

lemma mem_compVerts_iff {G : SimpleGraph α} {c : α}
    {C : (G.induce {v : α | v ≠ c}).ConnectedComponent} {w : α} :
    w ∈ compVerts G c C ↔
      ∃ hw : w ≠ c, (G.induce {v : α | v ≠ c}).connectedComponentMk ⟨w, hw⟩ = C := by
  classical
  simp [compVerts]

lemma compVerts_disjoint {G : SimpleGraph α} {c : α}
    {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts G c C₁) (compVerts G c C₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨h₁, hc₁⟩ := mem_compVerts_iff.mp hw₁
  obtain ⟨h₂, hc₂⟩ := mem_compVerts_iff.mp hw₂
  exact hne (hc₁.symm.trans hc₂)

lemma not_reachable_of_ne_compVerts {G : SimpleGraph α} {c : α}
    {C₁ C₂ : (G.induce {v : α | v ≠ c}).ConnectedComponent} (hne : C₁ ≠ C₂)
    {u w : α} (hu : u ∈ compVerts G c C₁) (hw : w ∈ compVerts G c C₂) :
    ∃ (hu' : u ≠ c) (hw' : w ≠ c),
      ¬ (G.induce {v : α | v ≠ c}).Reachable ⟨u, hu'⟩ ⟨w, hw'⟩ := by
  obtain ⟨hu', hcu⟩ := mem_compVerts_iff.mp hu
  obtain ⟨hw', hcw⟩ := mem_compVerts_iff.mp hw
  refine ⟨hu', hw', fun hr => ?_⟩
  exact hne (hcu.symm.trans ((ConnectedComponent.eq.mpr hr).trans hcw))

lemma card_compVerts_ge_sigma (G : SimpleGraph α) [DecidableRel G.Adj]
    {c : α} {C : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (hdeg : ∀ v ∈ compVerts G c C, secondSmallestDegree G ≤ G.degree v) :
    secondSmallestDegree G ≤ (compVerts G c C).card := by
  classical
  obtain ⟨y, rfl⟩ := C.exists_rep
  have hy_mem : y.1 ∈ compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y) :=
    mem_compVerts_iff.mpr ⟨y.2, rfl⟩
  have hsub : G.neighborFinset y.1 ⊆
      insert c ((compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).erase y.1) := by
    intro w hw
    have hadj : G.Adj y.1 w := (G.mem_neighborFinset y.1 w).mp hw
    by_cases hwc : w = c
    · subst hwc; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, ?_⟩)
      refine mem_compVerts_iff.mpr ⟨hwc, ?_⟩
      exact ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show (G.induce {v : α | v ≠ c}).Adj y ⟨w, hwc⟩ from hadj)).symm
  have hcard_ins :
      (insert c ((compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).erase y.1)).card ≤
        (compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).card := by
    have h1 := Finset.card_insert_le c
      ((compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).erase y.1)
    have h2 : ((compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).erase y.1).card + 1 =
        (compVerts G c ((G.induce {v : α | v ≠ c}).connectedComponentMk y)).card :=
      Finset.card_erase_add_one hy_mem
    omega
  calc
    secondSmallestDegree G ≤ G.degree y.1 := hdeg y.1 hy_mem
    _ = (G.neighborFinset y.1).card := by rw [G.card_neighborFinset_eq_degree]
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hcard_ins

lemma card_compVerts_gt_sigma_of_even (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {c : α} {C : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (hdeg : ∀ v ∈ compVerts G c C, secondSmallestDegree G ≤ G.degree v)
    (heven : ∃ v ∈ compVerts G c C, Even (G.dist c v)) :
    secondSmallestDegree G + 1 ≤ (compVerts G c C).card := by
  classical
  obtain ⟨v, hv_mem, hv_even⟩ := heven
  obtain ⟨hvc, hCv⟩ := mem_compVerts_iff.mp hv_mem
  have hpos : 0 < G.dist c v := h.pos_dist_of_ne hvc.symm
  have hne1 : G.dist c v ≠ 1 := by
    intro hd1
    rw [hd1] at hv_even
    exact Nat.not_even_one hv_even
  have hnadj : ¬ G.Adj c v := by
    rwa [← SimpleGraph.dist_eq_one_iff_adj]
  have hsub : G.neighborFinset v ⊆ (compVerts G c C).erase v := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hwc : w ≠ c := by
      rintro rfl
      exact hnadj hadj.symm
    refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_compVerts_iff.mpr ⟨hwc, ?_⟩⟩
    rw [← hCv]
    exact ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (G.induce {x : α | x ≠ c}).Adj ⟨v, hvc⟩ ⟨w, hwc⟩ from hadj)).symm
  have h2 : ((compVerts G c C).erase v).card + 1 = (compVerts G c C).card :=
    Finset.card_erase_add_one hv_mem
  have hdegv : secondSmallestDegree G ≤ G.degree v := hdeg v hv_mem
  have hcardv : G.degree v ≤ ((compVerts G c C).erase v).card := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  omega

private lemma two_good_components_contradiction [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    {c : α} {C₁ C₂ C₃ : (G.induce {v : α | v ≠ c}).ConnectedComponent}
    (h₁₂ : C₁ ≠ C₂) (h₁₃ : C₁ ≠ C₃) (h₂₃ : C₂ ≠ C₃)
    (hdeg₁ : ∀ v ∈ compVerts G c C₁, secondSmallestDegree G ≤ G.degree v)
    (hdeg₂ : ∀ v ∈ compVerts G c C₂, secondSmallestDegree G ≤ G.degree v) :
    False := by
  classical
  let σ := secondSmallestDegree G
  let S₁ := compVerts G c C₁
  let S₂ := compVerts G c C₂
  let E₁ := S₁.filter fun w => Even (G.dist c w)
  let E₂ := S₂.filter fun w => Even (G.dist c w)
  let O₁ := S₁.filter fun w => ¬ Even (G.dist c w)
  let O₂ := S₂.filter fun w => ¬ Even (G.dist c w)
  have hS_disj : Disjoint S₁ S₂ := compVerts_disjoint h₁₂
  have hE_disj : Disjoint E₁ E₂ := Finset.disjoint_filter_filter hS_disj
  have hO_disj : Disjoint O₁ O₂ := Finset.disjoint_filter_filter hS_disj
  -- Even vertices in S₁ ∪ S₂ are at positive even distance from c
  have hE_sub : E₁ ∪ E₂ ⊆ Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₁).1).1
      · exact (mem_compVerts_iff.mp (Finset.mem_filter.mp hw₂).1).1
    · rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact (Finset.mem_filter.mp hw₁).2
      · exact (Finset.mem_filter.mp hw₂).2
  have hE_card : E₁.card + E₂.card ≤ σ := by
    calc
      E₁.card + E₂.card = (E₁ ∪ E₂).card := (Finset.card_union_of_disjoint hE_disj).symm
      _ ≤ (Finset.univ.filter fun w => w ≠ c ∧ Even (G.dist c w)).card := Finset.card_le_card hE_sub
      _ ≤ σ := card_pos_even_dist_le_sigma G hσ c
  -- Pick neighbor x in C₃ adjacent to c
  obtain ⟨x, hxC, hadj⟩ := exists_adj_cut_of_component h c C₃
  have hdist_xc : G.dist x.1 c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
  have hO_sub : O₁ ∪ O₂ ⊆ Finset.univ.filter fun w => w ≠ x.1 ∧ Even (G.dist x.1 w) := by
    intro w hw
    have hw_S : (w ∈ S₁ ∧ ¬ Even (G.dist c w)) ∨ (w ∈ S₂ ∧ ¬ Even (G.dist c w)) := by
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact Or.inl (Finset.mem_filter.mp hw₁)
      · exact Or.inr (Finset.mem_filter.mp hw₂)
    have hnot_reach : ∃ hw' : w ≠ c,
        ¬ (G.induce {v : α | v ≠ c}).Reachable ⟨x.1, x.2⟩ ⟨w, hw'⟩ := by
      have hxS : x.1 ∈ compVerts G c C₃ := mem_compVerts_iff.mpr ⟨x.2, hxC⟩
      rcases hw_S with ⟨hw₁, _⟩ | ⟨hw₂, _⟩
      · obtain ⟨_, hw', hnr⟩ := not_reachable_of_ne_compVerts h₁₃.symm hxS hw₁
        exact ⟨hw', hnr⟩
      · obtain ⟨_, hw', hnr⟩ := not_reachable_of_ne_compVerts h₂₃.symm hxS hw₂
        exact ⟨hw', hnr⟩
    obtain ⟨hw', hnr⟩ := hnot_reach
    have hwx : w ≠ x.1 := by
      rintro rfl
      exact hnr (.refl _)
    have hdist_xw : G.dist x.1 w = 1 + G.dist c w := by
      rw [dist_eq_add_of_not_reachable_induce_compl h x.2 hw' hnr, hdist_xc]
    have heven_c : ¬ Even (G.dist c w) := by
      rcases hw_S with ⟨_, ho⟩ | ⟨_, ho⟩ <;> exact ho
    have hodd_c : Odd (G.dist c w) := Nat.not_even_iff_odd.mp heven_c
    have heven_xw : Even (G.dist x.1 w) := by
      rw [hdist_xw, add_comm]
      exact hodd_c.add_one
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx, heven_xw⟩
  have hO_card : O₁.card + O₂.card ≤ σ := by
    calc
      O₁.card + O₂.card = (O₁ ∪ O₂).card := (Finset.card_union_of_disjoint hO_disj).symm
      _ ≤ (Finset.univ.filter fun w => w ≠ x.1 ∧ Even (G.dist x.1 w)).card := Finset.card_le_card hO_sub
      _ ≤ σ := card_pos_even_dist_le_sigma G hσ x.1
  have hS₁_split : E₁.card + O₁.card = S₁.card := by
    simpa [E₁, O₁] using Finset.card_filter_add_card_filter_not (s := S₁) (p := fun w => Even (G.dist c w))
  have hS₂_split : E₂.card + O₂.card = S₂.card := by
    simpa [E₂, O₂] using Finset.card_filter_add_card_filter_not (s := S₂) (p := fun w => Even (G.dist c w))
  have hS₁_ge : σ ≤ S₁.card := card_compVerts_ge_sigma G hdeg₁
  have hS₂_ge : σ ≤ S₂.card := card_compVerts_ge_sigma G hdeg₂
  have hE₁_empty : E₁ = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hv_mem := Finset.mem_filter.mp hv
    have hS₁_gt : σ + 1 ≤ S₁.card := card_compVerts_gt_sigma_of_even G h hdeg₁ ⟨v, hv_mem.1, hv_mem.2⟩
    omega
  have hE₂_empty : E₂ = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hv_mem := Finset.mem_filter.mp hv
    have hS₂_gt : σ + 1 ≤ S₂.card := card_compVerts_gt_sigma_of_even G h hdeg₂ ⟨v, hv_mem.1, hv_mem.2⟩
    omega
  have hσ_pos : 0 < σ := secondSmallestDegree_pos_of_connected G h
  simp only [hE₁_empty, hE₂_empty, Finset.card_empty, zero_add] at hS₁_split hS₂_split
  omega

omit [DecidableEq α] in
theorem cut_vertex_at_most_two_components [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (c : α) :
    ∀ (x₁ x₂ x₃ : {v : α // v ≠ c}),
      let H := G.induce {v : α | v ≠ c}
      H.connectedComponentMk x₁ = H.connectedComponentMk x₂ ∨
      H.connectedComponentMk x₁ = H.connectedComponentMk x₃ ∨
      H.connectedComponentMk x₂ = H.connectedComponentMk x₃ := by
  classical
  intro x₁ x₂ x₃
  dsimp only
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h₁₂, h₁₃, h₂₃⟩
  let H := G.induce {v : α | v ≠ c}
  let C₁ := H.connectedComponentMk x₁
  let C₂ := H.connectedComponentMk x₂
  let C₃ := H.connectedComponentMk x₃
  have hlt := card_degree_lt_sigma_le_one G
  -- At most one of C₁, C₂, C₃ can contain a vertex of degree < σ
  by_cases h1 : ∀ v ∈ compVerts G c C₁, secondSmallestDegree G ≤ G.degree v
  · by_cases h2 : ∀ v ∈ compVerts G c C₂, secondSmallestDegree G ≤ G.degree v
    · exact two_good_components_contradiction G h hσ h₁₂ h₁₃ h₂₃ h1 h2
    · by_cases h3 : ∀ v ∈ compVerts G c C₃, secondSmallestDegree G ≤ G.degree v
      · exact two_good_components_contradiction G h hσ h₁₃ h₁₂ h₂₃.symm h1 h3
      · push Not at h2 h3
        obtain ⟨v₂, hv₂, hlt₂⟩ := h2
        obtain ⟨v₃, hv₃, hlt₃⟩ := h3
        have hv23 : v₂ ≠ v₃ := fun he => Finset.disjoint_left.mp (compVerts_disjoint h₂₃) hv₂ (he ▸ hv₃)
        have h2mem : ({v₂, v₃} : Finset α) ⊆ Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₂⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₃⟩
        have hcard2 := Finset.card_le_card h2mem
        rw [Finset.card_pair hv23] at hcard2
        omega
  · by_cases h2 : ∀ v ∈ compVerts G c C₂, secondSmallestDegree G ≤ G.degree v
    · by_cases h3 : ∀ v ∈ compVerts G c C₃, secondSmallestDegree G ≤ G.degree v
      · exact two_good_components_contradiction G h hσ h₂₃ h₁₂.symm h₁₃.symm h2 h3
      · push Not at h1 h3
        obtain ⟨v₁, hv₁, hlt₁⟩ := h1
        obtain ⟨v₃, hv₃, hlt₃⟩ := h3
        have hv13 : v₁ ≠ v₃ := fun he => Finset.disjoint_left.mp (compVerts_disjoint h₁₃) hv₁ (he ▸ hv₃)
        have h2mem : ({v₁, v₃} : Finset α) ⊆ Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₁⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₃⟩
        have hcard2 := Finset.card_le_card h2mem
        rw [Finset.card_pair hv13] at hcard2
        omega
    · push Not at h1 h2
      obtain ⟨v₁, hv₁, hlt₁⟩ := h1
      obtain ⟨v₂, hv₂, hlt₂⟩ := h2
      have hv12 : v₁ ≠ v₂ := fun he => Finset.disjoint_left.mp (compVerts_disjoint h₁₂) hv₁ (he ▸ hv₂)
      have h2mem : ({v₁, v₂} : Finset α) ⊆ Finset.univ.filter fun v => G.degree v < secondSmallestDegree G := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₁⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₂⟩
      have hcard2 := Finset.card_le_card h2mem
      rw [Finset.card_pair hv12] at hcard2
      omega

omit [DecidableEq α] in
theorem card_connectedComponent_induce_compl_le_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (c : α) [Fintype (G.induce {v : α | v ≠ c}).ConnectedComponent] :
    Fintype.card (G.induce {v : α | v ≠ c}).ConnectedComponent ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have hgt' : 2 < (Finset.univ : Finset (G.induce {v : α | v ≠ c}).ConnectedComponent).card := by
    simpa using hgt
  obtain ⟨C₁, -, C₂, -, C₃, -, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.mp hgt'
  obtain ⟨x₁, rfl⟩ := C₁.exists_rep
  obtain ⟨x₂, rfl⟩ := C₂.exists_rep
  obtain ⟨x₃, rfl⟩ := C₃.exists_rep
  rcases cut_vertex_at_most_two_components G h hσ c x₁ x₂ x₃ with h12 | h13 | h23
  · exact h₁₂ h12
  · exact h₁₃ h13
  · exact h₂₃ h23

end CutVertex

end Wowii189
