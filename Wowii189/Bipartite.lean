module

public import Wowii189.CutVertexFull
public import Wowii189.DiamTwo
public import Wowii189.LongestPath

/-!
# Complete Bipartite Resolution of WOWII Conjecture 189

Proves `conjecture189_of_bipartite` unconditionally:
every nontrivial connected finite simple bipartite graph $G$ satisfying
$\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G)$ admits a Hamiltonian path.

## Proof
1. If $G$ has a cut-vertex, apply `conjecture189_of_cutVertex`.
2. Otherwise $G$ is $2$-connected. If $|V(G)| = 2$, the single edge is Hamiltonian; else
   $|V(G)| \ge 3$, so $\delta(G) \ge 2$ and $\sigma(G) \ge 2$.
3. Because $G$ is bipartite with 2-coloring $f : V(G) \to \mathrm{Bool}$,
   $\operatorname{Even}(d(u, v)) \iff f(u) = f(v)$. Hence each color class has size at most
   $1 + \sigma(G)$, giving $|V(G)| \le 2\sigma(G) + 2$.
4. Let $P$ be a longest path of length $L$. If a vertex $w \notin V(P)$ exists, cycle-cross
   sets $A, B \subseteq \operatorname{Fin} L$ are disjoint and satisfy $|A| \ge \deg(b)$,
   $|B| \ge \deg(a)$, with every $k \in B$ even:
   - If $L$ is odd, then $A \subseteq \mathrm{Even}$ as well, so
     $\sigma(G) + 2 \le |A| + |B| \le (L + 1)/2 \le \sigma(G)$, a contradiction.
   - If $L$ is even, then $A \subseteq \mathrm{Odd}$ and $B \subseteq \mathrm{Even}$, forcing
     $L/2 \ge \sigma(G)$, hence $L = 2\sigma(G)$, $|V(G)| = 2\sigma(G) + 2$, and $w$ is the unique
     vertex outside $P$. Theorem B gives $\deg(w) < \sigma(G)$, so $\deg(a), \deg(b) \ge \sigma(G)$
     and $B = \mathrm{Even} \cap \operatorname{Fin} L$. Color-class counting on $P$ forces
     $f(w) \ne f(a)$, and $\deg(w) \ge 2$ gives a neighbor $P(m)$ of $w$ with $0 < m < L$ even,
     so $m \in B$ gives $a \sim P(m + 1)$ and produces a path of length $L + 1$, a contradiction.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section Bipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_at {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k < p.length →
      ∃ p₁ : G.Walk u (p.getVert k), ∃ _ : G.Adj (p.getVert k) (p.getVert (k + 1)),
        ∃ p₂ : G.Walk (p.getVert (k + 1)) v,
          p₁.length = k ∧ p₂.length = p.length - k - 1 ∧
          p.support = p₁.support ++ p₂.support
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h .nil, 0, _ => ⟨.nil, h, .nil, rfl, by simp, rfl⟩
  | _, _, .cons h (.cons h' q'), 0, _ =>
      ⟨.nil, h, .cons h' q', rfl, by rw [Walk.length_cons, Nat.sub_zero, Nat.add_sub_cancel]; rfl, rfl⟩
  | _, _, .cons h q, k + 1, hk => by
      have hk' : k < q.length := by simpa using hk
      obtain ⟨q₁, hxy, q₂, hq₁, hq₂, hsupp⟩ := walk_split_at q k hk'
      refine ⟨Walk.cons h q₁, hxy, q₂, by simp [hq₁], ?_, by exact congrArg (_ :: ·) hsupp⟩
      calc q₂.length = q.length - k - 1 := hq₂
        _ = (Walk.cons h q).length - (k + 1) - 1 := by rw [Walk.length_cons]; omega

omit [Fintype α] [DecidableEq α] in
private lemma walk_take_drop {G : SimpleGraph α} :
    ∀ {u x : α} (q : G.Walk u x) (k : ℕ), k ≤ q.length →
      ∃ (p₁ : G.Walk u (q.getVert k)) (p₂ : G.Walk (q.getVert k) x),
        p₁.length = k ∧ p₂.length = q.length - k
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons h q', 0, _ => ⟨.nil, .cons h q', rfl, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | _, _, .cons h q', k + 1, hk => by
      have hk' : k ≤ q'.length := by simpa using hk
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := walk_take_drop q' k hk'
      exact ⟨.cons h r₁, r₂, by simp [hr₁], by simp [hr₂]⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_cases_cons {G : SimpleGraph α} :
    ∀ {s t : α} (q : G.Walk s t),
      (s = t ∧ q.length = 0) ∨
      (∃ w : α, ∃ _ : G.Adj s w, ∃ q' : G.Walk w t, q.length = q'.length + 1)
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons h q' => Or.inr ⟨_, h, q', by simp⟩

private lemma two_le_degree_of_two_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hcard3 : 3 ≤ Fintype.card α)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (v : α) : 2 ≤ G.degree v := by
  have hpos : 0 < G.degree v := h.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hcard1 : (G.neighborFinset v).card = 1 := by rw [G.card_neighborFinset_eq_degree]; exact hdeg1
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
  have hvc : v ≠ c := by
    have hcmem : c ∈ G.neighborFinset v := by rw [hc_eq]; exact Finset.mem_singleton_self c
    exact G.ne_of_adj ((G.mem_neighborFinset v c).mp hcmem)
  have hex_w : ∃ w : α, w ≠ v ∧ w ≠ c := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset α) ⊆ {v, c} := fun x _ => by
      by_cases hxv : x = v
      · simp [hxv]
      · simp [hnone x hxv]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_pair hvc] at hcard_le
    omega
  obtain ⟨w, hwv, hwc⟩ := hex_w
  obtain ⟨q⟩ := (h2conn c).preconnected ⟨v, hvc⟩ ⟨w, hwc⟩
  rcases walk_cases_cons q with ⟨hvw_eq, _⟩ | ⟨x, hvx, _, _⟩
  · exact hwv (congrArg Subtype.val hvw_eq).symm
  · have hadj : G.Adj v x.1 := hvx
    have hx_mem : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v x.1).mpr hadj
    rw [hc_eq, Finset.mem_singleton] at hx_mem
    exact x.2 hx_mem

omit [DecidableEq α] in
private lemma two_le_sigma_of_min_degree_ge_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hmin2 : ∀ v : α, 2 ≤ G.degree v) :
    2 ≤ secondSmallestDegree G := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨d₀, d₁, tail, hds⟩ : ∃ d₀ d₁ tail, ds = d₀ :: d₁ :: tail := by
    cases h_ds : ds with
    | nil => simp [h_ds] at hlen
    | cons d₀ rest =>
        cases h_rest : rest with
        | nil => simp [h_ds, h_rest] at hlen
        | cons d₁ tail => exact ⟨d₀, d₁, tail, rfl⟩
  have hmem : d₁ ∈ ds := by simp [hds]
  have hmem' : d₁ ∈ Finset.univ.val.map fun v : α => G.degree v := by
    simpa [ds, degreeSequence] using hmem
  obtain ⟨v, -, hv⟩ := Multiset.mem_map.mp hmem'
  have hsig : secondSmallestDegree G = d₁ := by simp [secondSmallestDegree, ds, hds]
  rw [hsig, ← hv]
  exact hmin2 v

omit [Fintype α] [DecidableEq α] in
private lemma even_walk_length_iff_color_eq {G : SimpleGraph α}
    (f : α → Bool) (hf : ∀ u v : α, G.Adj u v → f u ≠ f v) :
    ∀ {u v : α} (q : G.Walk u v), Even q.length ↔ f u = f v
  | u, _, .nil => by simp
  | u, v, .cons (v := y) hadj q' => by
      have ih := even_walk_length_iff_color_eq f hf q'
      have hne : f u ≠ f y := hf u y hadj
      rw [Walk.length_cons, Nat.even_add_one]
      cases hfu : f u <;> cases hfy : f y <;> cases hfv : f v <;> simp_all

private lemma even_card_fin_le (L : ℕ) :
    (Finset.univ.filter fun k : Fin L => Even k.1).card ≤ (L + 1) / 2 := by
  let S : Finset (Fin L) := Finset.univ.filter fun k : Fin L => Even k.1
  let g : Fin L → Fin ((L + 1) / 2) := fun k => ⟨k.1 / 2, by have hk := k.2; omega⟩
  have hinj : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hev₁ : Even k₁.1 := (Finset.mem_filter.mp hk₁).2
    have hev₂ : Even k₂.1 := (Finset.mem_filter.mp hk₂).2
    have hm1 : k₁.1 % 2 = 0 := Nat.even_iff.mp hev₁
    have hm2 : k₂.1 % 2 = 0 := Nat.even_iff.mp hev₂
    have hdiv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  calc
    S.card ≤ (Finset.univ : Finset (Fin ((L + 1) / 2))).card :=
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = (L + 1) / 2 := by simp

private lemma odd_card_fin_le_half {L : ℕ} (hLe : Even L) :
    (Finset.univ.filter fun k : Fin L => ¬ Even k.1).card ≤ L / 2 := by
  let S : Finset (Fin L) := Finset.univ.filter fun k : Fin L => ¬ Even k.1
  have hLm : L % 2 = 0 := Nat.even_iff.mp hLe
  let g : Fin L → Fin (L / 2) := fun k => ⟨k.1 / 2, by
    have hk := k.2
    omega⟩
  have hinj : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hodd₁ : ¬ Even k₁.1 := (Finset.mem_filter.mp hk₁).2
    have hodd₂ : ¬ Even k₂.1 := (Finset.mem_filter.mp hk₂).2
    have hm1 : k₁.1 % 2 = 1 := by
      have hne0 : k₁.1 % 2 ≠ 0 := fun h0 => hodd₁ (Nat.even_iff.mpr h0)
      omega
    have hm2 : k₂.1 % 2 = 1 := by
      have hne0 : k₂.1 % 2 ≠ 0 := fun h0 => hodd₂ (Nat.even_iff.mpr h0)
      omega
    have hdiv : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  calc
    S.card ≤ (Finset.univ : Finset (Fin (L / 2))).card :=
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = L / 2 := by simp

theorem conjecture189_of_bipartite [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hbip : ∃ f : α → Bool, ∀ u v : α, G.Adj u v → f u ≠ f v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases hcut : ∃ c : α, ¬ (G.induce {v : α | v ≠ c}).Connected
  · exact conjecture189_of_cutVertex G h hσ hcut
  · push Not at hcut
    have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card (α := α)
    by_cases hcard2 : Fintype.card α = 2
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
      obtain ⟨v₁, hv₀₁⟩ := h.preconnected.exists_adj_of_nontrivial v₀
      let p : G.Walk v₀ v₁ := Walk.cons hv₀₁ .nil
      have hp_path : p.IsPath := Walk.IsPath.mk' (by simp [p, G.ne_of_adj hv₀₁])
      have hp_card : p.support.toFinset.card = Fintype.card α := by
        rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support]
        simp [p, hcard2]
      have hall : ∀ w : α, w ∈ p.support := fun w => by
        have heq : p.support.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hp_card])
        have hw : w ∈ p.support.toFinset := by rw [heq]; exact Finset.mem_univ w
        exact List.mem_toFinset.mp hw
      exact ⟨v₀, v₁, p, Walk.IsPath.isHamiltonian_of_mem hp_path hall⟩
    · have hcard3 : 3 ≤ Fintype.card α := by omega
      have hmin2 : ∀ v : α, 2 ≤ G.degree v :=
        fun v => two_le_degree_of_two_connected G h hcard3 hcut v
      have h2_le_σ : 2 ≤ secondSmallestDegree G :=
        two_le_sigma_of_min_degree_ge_two G hmin2
      obtain ⟨f, hf⟩ := hbip
      have heven_dist : ∀ u v : α, Even (G.dist u v) ↔ f u = f v := fun u v => by
        obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u v
        rw [← hq]
        exact even_walk_length_iff_color_eq f hf q
      have hcolor_card : ∀ c : Bool,
          (Finset.univ.filter fun v : α => f v = c).card ≤ 1 + secondSmallestDegree G := by
        intro c
        let C := Finset.univ.filter fun v : α => f v = c
        by_cases hne : C.Nonempty
        · obtain ⟨u, hu⟩ := hne
          have hfu : f u = c := (Finset.mem_filter.mp hu).2
          have hsub : C ⊆ insert u (Finset.univ.filter fun w : α => w ≠ u ∧ Even (G.dist u w)) := by
            intro w hw
            have hfw : f w = c := (Finset.mem_filter.mp hw).2
            by_cases hwu : w = u
            · simp [hwu]
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, ?_⟩
              exact (heven_dist u w).mpr (hfu.trans hfw.symm)
          have h1 : (Finset.univ.filter fun v : α => f v = c).card ≤
              (insert u (Finset.univ.filter fun w : α => w ≠ u ∧ Even (G.dist u w))).card :=
            Finset.card_le_card hsub
          have h2 := Finset.card_insert_le u
            (Finset.univ.filter fun w : α => w ≠ u ∧ Even (G.dist u w))
          have h3 := card_pos_even_dist_le_sigma G hσ u
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [C, hne]
      have hcard_le : Fintype.card α ≤ 2 * secondSmallestDegree G + 2 := by
        have huniv : (Finset.univ : Finset α) ⊆
            (Finset.univ.filter fun v : α => f v = true) ∪
            (Finset.univ.filter fun v : α => f v = false) := by
          intro v _
          cases hfv : f v <;> simp [hfv]
        have h1 := Finset.card_le_card huniv
        have h2 := Finset.card_union_le
          (Finset.univ.filter fun v : α => f v = true)
          (Finset.univ.filter fun v : α => f v = false)
        have ht := hcolor_card true
        have hf' := hcolor_card false
        rw [Finset.card_univ] at h1
        omega
      let Good : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
      let L := Nat.findGreatest Good (Fintype.card α)
      obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
      obtain ⟨v₁, hv₀₁⟩ := h.preconnected.exists_adj_of_nontrivial v₀
      have hgood0 : Good 0 := ⟨v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
      have hgood1 : Good 1 :=
        ⟨v₀, v₁, Walk.cons hv₀₁ .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hv₀₁]), rfl⟩
      have h1le_card : 1 ≤ Fintype.card α := Fintype.card_pos
      have h1leL : 1 ≤ L := Nat.le_findGreatest h1le_card hgood1
      have hLgood : Good L := Nat.findGreatest_spec (Nat.zero_le (Fintype.card α)) hgood0
      obtain ⟨a, b, p, hp_path, hp_len⟩ := hLgood
      have hmax_L : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L := by
        intro a' b' q hq_path
        have hq_le : q.length + 1 ≤ Fintype.card α := by
          simpa [Walk.length_support] using hq_path.support_nodup.length_le_card
        exact Nat.le_findGreatest (by omega) ⟨a', b', q, hq_path, rfl⟩
      by_cases hall : ∀ w : α, w ∈ p.support
      · exact ⟨a, b, p, Walk.IsPath.isHamiltonian_of_mem hp_path hall⟩
      · exfalso
        push Not at hall
        obtain ⟨w, hw_nmem⟩ := hall
        have hp_card : p.support.toFinset.card = L + 1 := by
          rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
        have hp_lt_card : L + 1 < Fintype.card α := by
          have hsub : insert w p.support.toFinset ⊆ Finset.univ := Finset.subset_univ _
          have hw_ns : w ∉ p.support.toFinset := by simpa using hw_nmem
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hw_ns, hp_card, Finset.card_univ] at hle
          omega
        have hL_le : L ≤ 2 * secondSmallestDegree G := by omega
        have ha_nbr_supp : ∀ z ∈ G.neighborFinset a, z ∈ p.support := by
          intro z hz
          by_contra hzn
          have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
          have hq_path : (Walk.cons hadj.symm p).IsPath :=
            Walk.IsPath.mk' (by simp [Walk.support_cons, hzn, hp_path.support_nodup])
          have hle := hmax_L z b (Walk.cons hadj.symm p) hq_path
          simp [hp_len] at hle
        have hb_nbr_supp : ∀ z ∈ G.neighborFinset b, z ∈ p.support := by
          intro z hz
          by_contra hzn
          have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
          have hle := hmax_L a z (p.concat hadj) (hp_path.concat hzn hadj)
          simp [hp_len] at hle
        let A : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj b (p.getVert k.1)
        let B : Finset (Fin L) := Finset.univ.filter fun k : Fin L => G.Adj a (p.getVert (k.1 + 1))
        have hb_sub : G.neighborFinset b ⊆ A.image fun k : Fin L => p.getVert k.1 := by
          intro z hz
          have hadj : G.Adj b z := (G.mem_neighborFinset b z).mp hz
          obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hb_nbr_supp z hz)
          have hm_le : m ≤ L := by have := p.length_support; omega
          have hm_ne : m ≠ L := by
            rintro rfl
            have hzb : z = b := by
              rw [← hget, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
            exact (G.ne_of_adj hadj).symm hzb
          refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
          · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
        have ha_sub : G.neighborFinset a ⊆ B.image fun k : Fin L => p.getVert (k.1 + 1) := by
          intro z hz
          have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
          obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ha_nbr_supp z hz)
          have hm_le : m ≤ L := by have := p.length_support; omega
          have hm_ne0 : m ≠ 0 := by
            rintro rfl
            have hza : z = a := by rw [← hget, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
            exact (G.ne_of_adj hadj).symm hza
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
          refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rwa [← hget, Walk.support_getElem_eq_getVert] at hadj
          · exact (Walk.support_getElem_eq_getVert p hm).symm.trans hget
        have hdeg_A : G.degree b ≤ A.card := by
          calc
            G.degree b = (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]
            _ ≤ (A.image fun k : Fin L => p.getVert k.1).card := Finset.card_le_card hb_sub
            _ ≤ A.card := Finset.card_image_le
        have hdeg_B : G.degree a ≤ B.card := by
          calc
            G.degree a = (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]
            _ ≤ (B.image fun k : Fin L => p.getVert (k.1 + 1)).card := Finset.card_le_card ha_sub
            _ ≤ B.card := Finset.card_image_le
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro k hkA hkB
          have h1 : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
          have h2 : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
          obtain ⟨q_wa⟩ := h.preconnected w a
          have hex_edge : ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
            have hwalk : ∀ {s t : α} (q : G.Walk s t),
                s ∉ p.support → t ∈ p.support →
                ∃ u x : α, u ∉ p.support ∧ x ∈ p.support ∧ G.Adj u x := by
              intro s t q hs ht
              induction q with
              | nil => exact (hs ht).elim
              | @cons s y t hsy q' ih =>
                  by_cases hy : y ∈ p.support
                  · exact ⟨s, y, hs, hy, hsy⟩
                  · exact ih hy ht
            exact hwalk q_wa hw_nmem p.start_mem_support
          obtain ⟨u, x, hu_nmem, hx_mem, hux⟩ := hex_edge
          obtain ⟨a', b', q', hq'_path, hq'_len⟩ :=
            exists_longer_path_of_cycle_cross p hp_path hu_nmem hx_mem hux (by omega) h1 h2
          have hle := hmax_L a' b' q' hq'_path
          omega
        have hp_parity : ∀ i : ℕ, i ≤ L → (Even i ↔ f a = f (p.getVert i)) := by
          intro i hi
          obtain ⟨p₁, _, hp₁_len, _⟩ := walk_take_drop p i (by omega)
          have hiff := even_walk_length_iff_color_eq f hf p₁
          rwa [hp₁_len] at hiff
        have hB_even : B ⊆ Finset.univ.filter fun k : Fin L => Even k.1 := by
          intro k hkB
          have hadj : G.Adj a (p.getVert (k.1 + 1)) := (Finset.mem_filter.mp hkB).2
          have hne : f a ≠ f (p.getVert (k.1 + 1)) := hf _ _ hadj
          have hnot : ¬ Even (k.1 + 1) := by
            intro hev
            exact hne ((hp_parity (k.1 + 1) (by omega)).mp hev)
          have hk_even : Even k.1 := by
            rw [Nat.even_add_one] at hnot
            exact not_not.mp hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_even⟩
        have hab_ne : a ≠ b := by
          intro heq
          have h0 := getVert_injOn_of_isPath hp_path (Nat.zero_le _) (by rw [hp_len]) (by
            rw [Walk.getVert_zero, ← hp_len, Walk.getVert_length, heq])
          omega
        have hab_sigma : secondSmallestDegree G ≤ G.degree a ∨
            secondSmallestDegree G ≤ G.degree b := by
          by_cases ha_sig : secondSmallestDegree G ≤ G.degree a
          · exact Or.inl ha_sig
          · right
            by_contra hb_sig
            have hlt1 : (Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G).card ≤ 1 :=
              card_degree_lt_sigma_le_one G
            have ha_mem : a ∈ Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hb_mem : b ∈ Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hsub2 : ({a, b} : Finset α) ⊆
                Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub2
            rw [Finset.card_pair hab_ne] at hc
            omega
        have hfb_eq : Even L ↔ f a = f b := by
          have hb_get : p.getVert L = b := by rw [← hp_len, Walk.getVert_length]
          rw [← hb_get]
          exact hp_parity L (le_refl L)
        by_cases hLe : Even L
        · have hfab : f a = f b := hfb_eq.mp hLe
          have hA_odd : A ⊆ Finset.univ.filter fun k : Fin L => ¬ Even k.1 := by
            intro k hkA
            have hadj : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
            have hne : f b ≠ f (p.getVert k.1) := hf _ _ hadj
            have hne' : f a ≠ f (p.getVert k.1) := by rw [hfab]; exact hne
            have hnot : ¬ Even k.1 := fun hev => hne' ((hp_parity k.1 (by omega)).mp hev)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
          have hA_le_half : A.card ≤ L / 2 :=
            (Finset.card_le_card hA_odd).trans (odd_card_fin_le_half hLe)
          have hB_le_half : B.card ≤ L / 2 := by
            have h1 := (Finset.card_le_card hB_even).trans (even_card_fin_le L)
            have hmL : L % 2 = 0 := Nat.even_iff.mp hLe
            omega
          have hL_ge : 2 * secondSmallestDegree G ≤ L := by
            rcases hab_sigma with ha_sig | hb_sig
            · have : secondSmallestDegree G ≤ L / 2 := le_trans ha_sig (le_trans hdeg_B hB_le_half)
              omega
            · have : secondSmallestDegree G ≤ L / 2 := le_trans hb_sig (le_trans hdeg_A hA_le_half)
              omega
          have hL_eq : L = 2 * secondSmallestDegree G := by omega
          have hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 2 := by omega
          have hw_ns : w ∉ p.support.toFinset := by simpa using hw_nmem
          have huniv_eq : insert w p.support.toFinset = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
              rw [Finset.card_insert_of_notMem hw_ns, hp_card, Finset.card_univ, hL_eq, hcard_eq])
          have hw_deg_lt : G.degree w < secondSmallestDegree G := by
            by_contra hw_ge
            push Not at hw_ge
            have hmax_p : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ p.length := by
              intro a' b' q hq_path
              rw [hp_len]
              exact hmax_L a' b' q hq_path
            obtain ⟨z, hz_nmem, hwz⟩ :=
              exists_adj_outside_of_longestPath_of_degree_ge G h hσ p hp_path hmax_p hw_nmem hw_ge
            have hz_univ : z ∈ insert w p.support.toFinset := by
              rw [huniv_eq]; exact Finset.mem_univ z
            rw [Finset.mem_insert, List.mem_toFinset] at hz_univ
            rcases hz_univ with rfl | hmem
            · exact (G.ne_of_adj hwz) rfl
            · exact hz_nmem hmem
          have haw_ne : a ≠ w := fun heq => hw_nmem (heq ▸ p.start_mem_support)
          have ha_sig : secondSmallestDegree G ≤ G.degree a := by
            by_contra ha_lt
            have hlt1 : (Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G).card ≤ 1 :=
              card_degree_lt_sigma_le_one G
            have ha_mem : a ∈ Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hw_mem : w ∈ Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg_lt⟩
            have hsub2 : ({a, w} : Finset α) ⊆
                Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub2
            rw [Finset.card_pair haw_ne] at hc
            omega
          have hB_eq : B = Finset.univ.filter fun k : Fin L => Even k.1 := by
            refine Finset.eq_of_subset_of_card_le hB_even ?_
            have h1 := even_card_fin_le L
            have h2 : secondSmallestDegree G ≤ B.card := le_trans ha_sig hdeg_B
            omega
          let S_even : Finset α :=
            (Finset.range (secondSmallestDegree G + 1)).image fun t : ℕ => p.getVert (2 * t)
          let C_fa : Finset α := Finset.univ.filter fun v : α => f v = f a
          have hS_inj : Set.InjOn (fun t : ℕ => p.getVert (2 * t))
              (Finset.range (secondSmallestDegree G + 1)) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have h1 : 2 * t₁ ≤ p.length := by
              rw [hp_len, hL_eq]
              have := Finset.mem_range.mp ht₁
              omega
            have h2 : 2 * t₂ ≤ p.length := by
              rw [hp_len, hL_eq]
              have := Finset.mem_range.mp ht₂
              omega
            have hteq := getVert_injOn_of_isPath hp_path h1 h2 heq
            omega
          have hS_card : S_even.card = secondSmallestDegree G + 1 := by
            rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
          have hS_sub_C : S_even ⊆ C_fa := by
            intro v hv
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
            have ht' : 2 * t ≤ L := by
              have := Finset.mem_range.mp ht
              omega
            have hcol : f a = f (p.getVert (2 * t)) :=
              (hp_parity (2 * t) ht').mp ⟨t, by omega⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm⟩
          have hS_eq_C : S_even = C_fa :=
            Finset.eq_of_subset_of_card_le hS_sub_C (by
              have hc : C_fa.card ≤ 1 + secondSmallestDegree G := hcolor_card (f a)
              omega)
          have hfw_ne : f w ≠ f a := by
            intro heq
            have hw_C : w ∈ C_fa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            rw [← hS_eq_C] at hw_C
            obtain ⟨t, -, htw⟩ := Finset.mem_image.mp hw_C
            rw [← htw] at hw_nmem
            exact hw_nmem (p.getVert_mem_support (2 * t))
          have hw_deg_pos : 0 < G.degree w := by have := hmin2 w; omega
          have hw_nbr_ne : (G.neighborFinset w).Nonempty := by
            rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
            exact hw_deg_pos
          obtain ⟨x, hx_nbr⟩ := hw_nbr_ne
          have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx_nbr
          have hx_supp : x ∈ p.support := by
            have hx_univ : x ∈ insert w p.support.toFinset := by
              rw [huniv_eq]; exact Finset.mem_univ x
            rw [Finset.mem_insert, List.mem_toFinset] at hx_univ
            rcases hx_univ with rfl | hmem
            · exact ((G.ne_of_adj hwx) rfl).elim
            · exact hmem
          obtain ⟨m, hm_len, hm_get⟩ := List.mem_iff_getElem.mp hx_supp
          have hm_le : m ≤ L := by have := p.length_support; omega
          have hm_ne0 : m ≠ 0 := by
            rintro rfl
            have hxa : x = a := by rw [← hm_get, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
            have hwa : G.Adj w a := hxa ▸ hwx
            have hq_path : (Walk.cons hwa p).IsPath :=
              Walk.IsPath.mk' (by simp [Walk.support_cons, hw_nmem, hp_path.support_nodup])
            have hle := hmax_L w b (Walk.cons hwa p) hq_path
            simp [hp_len] at hle
          have hm_neL : m ≠ L := by
            rintro rfl
            have hxb : x = b := by
              rw [← hm_get, Walk.support_getElem_eq_getVert, ← hp_len, Walk.getVert_length]
            have hwb : G.Adj w b := hxb ▸ hwx
            have hle := hmax_L a w (p.concat hwb.symm) (hp_path.concat hw_nmem hwb.symm)
            simp [hp_len] at hle
          have hm_lt : m < L := by omega
          have hwm : G.Adj w (p.getVert m) := by
            rwa [← hm_get, Walk.support_getElem_eq_getVert] at hwx
          have hm_col : f a = f (p.getVert m) := by
            have hne := hf _ _ hwm
            cases hfw : f w <;> cases hfa : f a <;> cases hfm : f (p.getVert m) <;> simp_all
          have hm_even : Even m := (hp_parity m hm_le).mpr hm_col
          have hm_B : (⟨m, hm_lt⟩ : Fin L) ∈ B := by
            rw [hB_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_even⟩
          have hadj_a_mp1 : G.Adj a (p.getVert (m + 1)) := (Finset.mem_filter.mp hm_B).2
          obtain ⟨p₁, _, p₂, hp₁_len, hp₂_len, hsupp_split⟩ :=
            walk_split_at p m (by rw [hp_len]; exact hm_lt)
          let r₁ : G.Walk (p.getVert m) a := p₁.reverse
          let r₂ : G.Walk a b := Walk.cons hadj_a_mp1 p₂
          let q : G.Walk w b := Walk.cons hwm (r₁.append r₂)
          have hq_supp : q.support = w :: (p₁.support.reverse ++ p₂.support) := by
            change w :: (r₁.append r₂).support = w :: (p₁.support.reverse ++ p₂.support)
            rw [Walk.support_append]
            have hr1 : r₁.support = p₁.support.reverse := by simp [r₁]
            have hr2 : r₂.support.tail = p₂.support := by simp [r₂, Walk.support_cons]
            rw [hr1, hr2]
          have hperm : (p₁.support.reverse ++ p₂.support).Perm p.support := by
            rw [hsupp_split]
            exact List.Perm.append_right p₂.support p₁.support.reverse_perm
          have hnod_tail : (p₁.support.reverse ++ p₂.support).Nodup :=
            hperm.nodup_iff.mpr hp_path.support_nodup
          have hw_ntail : w ∉ p₁.support.reverse ++ p₂.support := fun hm =>
            hw_nmem (hperm.subset hm)
          have hq_path : q.IsPath :=
            Walk.IsPath.mk' (by rw [hq_supp, List.nodup_cons]; exact ⟨hw_ntail, hnod_tail⟩)
          have hq_len : q.length = L + 1 := by
            simp only [q, Walk.length_cons, Walk.length_append]
            have hr1_len : r₁.length = m := by simp [r₁, hp₁_len]
            have hr2_len : r₂.length = 1 + p₂.length := by simp [r₂, Walk.length_cons, Nat.add_comm]
            rw [hr1_len, hr2_len, hp₂_len, hp_len]
            omega
          have hle := hmax_L w b q hq_path
          omega
        · have hfab_ne : f a ≠ f b := fun heq => hLe (hfb_eq.mpr heq)
          have hA_even : A ⊆ Finset.univ.filter fun k : Fin L => Even k.1 := by
            intro k hkA
            have hadj : G.Adj b (p.getVert k.1) := (Finset.mem_filter.mp hkA).2
            have hne : f b ≠ f (p.getVert k.1) := hf _ _ hadj
            have heq_a : f a = f (p.getVert k.1) := by
              cases hfa : f a <;> cases hfb : f b <;> cases hfk : f (p.getVert k.1) <;> simp_all
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp_parity k.1 (by omega)).mpr heq_a⟩
          have hAB_sub : A ∪ B ⊆ Finset.univ.filter fun k : Fin L => Even k.1 :=
            Finset.union_subset hA_even hB_even
          have hsum_deg : secondSmallestDegree G + 2 ≤ A.card + B.card := by
            have hda := hmin2 a
            have hdb := hmin2 b
            rcases hab_sigma with ha_sig | hb_sig
            · omega
            · omega
          have hL_odd : L % 2 = 1 := by
            have hne0 : L % 2 ≠ 0 := fun h0 => hLe (Nat.even_iff.mpr h0)
            omega
          have hhalf_le : (L + 1) / 2 ≤ secondSmallestDegree G := by omega
          have hAB_le : A.card + B.card ≤ (L + 1) / 2 := by
            calc
              A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hAB_disj).symm
              _ ≤ (Finset.univ.filter fun k : Fin L => Even k.1).card :=
                Finset.card_le_card hAB_sub
              _ ≤ (L + 1) / 2 := even_card_fin_le L
          omega

end Bipartite

end Wowii189
