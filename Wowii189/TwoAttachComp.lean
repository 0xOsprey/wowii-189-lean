module

public import Wowii189.ComponentBounds

/-!
# Elimination of Non-Singleton 2-Attachment Longest-Path Complements

Proves `not_twoAttach_complComp_of_card_ge_two`: in every nontrivial $2$-connected
WOWII Conjecture 189 graph $G$ with $\sigma(G) \ge 4$, every connected component $H$
of $G - V(P)$ for a longest path $P$ with $|H| \ge 2$ has $|N_P(H)| \ge 3$.

1. **Section 1 — Erdős–Gallai Longest $(x, y)$-Path with One Low-Degree Vertex**:
   `exists_xy_path_ge_of_twoConn_one_low` proves that in any finite subset $S$ that is
   $2$-connected after possibly adding the edge $\{x, y\}$, if every $v \in S \setminus \{x, y, w^*\}$
   has $S$-degree at least $d \ge 2$, then there is a simple $(x, y)$-path inside $S$ of length
   at least $d$.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section TwoAttachComp

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Erdős–Gallai Longest (x, y)-Path with One Low-Degree Vertex -/

/-- Addition of a single edge `{x, y}` to a simple graph `G`. -/
def addEdge (G : SimpleGraph α) (x y : α) (hxy : x ≠ y) : SimpleGraph α where
  Adj u v := G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  symm := ⟨fun _ _ huv => by
    rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u huv => by
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl u h
    · exact hxy (h1.symm.trans h2)
    · exact hxy (h2.symm.trans h1)⟩

omit [Fintype α] [DecidableEq α] in
@[simp] private lemma addEdge_adj_iff {G : SimpleGraph α} {x y : α} {hxy : x ≠ y} {u v : α} :
    (addEdge G x y hxy).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := Iff.rfl

/-- Connectedness of `G` restricted to a finite vertex subset `S`. -/
def SubConn (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ S

/-- Connected component of `u` inside `T`. -/
noncomputable def compIn (G : SimpleGraph α) (T : Finset α) (u : α) : Finset α :=
  open scoped Classical in
  T.filter fun v => ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ T

private def IsCompOf (G : SimpleGraph α) (T : Finset α) (bad c : α) (K : Finset α) : Prop :=
  K ⊆ T.erase c ∧ K.Nonempty ∧ SubConn G K ∧
    (∀ u ∈ K, ∀ v ∈ T.erase c \ K, ¬ G.Adj u v) ∧ bad ∉ K

omit [Fintype α] in
private lemma subConn_exists_path {G : SimpleGraph α} {S : Finset α}
    (hS : SubConn G S) {u v : α} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ z ∈ q.support, z ∈ S := by
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact ⟨q.toPath.1, q.toPath.2, fun z hz => hq z (Walk.support_toPath_subset_support q hz)⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_of_addEdge_no_xy_edge {G : SimpleGraph α} {x y : α} {hxy : x ≠ y} :
    ∀ {u v : α} (q : (addEdge G x y hxy).Walk u v),
      (∀ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) →
        ∀ i < q.length, ¬ (q.getVert i = a ∧ q.getVert (i + 1) = b)) →
      ∃ q' : G.Walk u v, q'.length = q.length ∧ q'.support = q.support
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | u, _, .cons h q₀, hno => by
      rename_i m
      have hG : G.Adj u m := by
        rcases addEdge_adj_iff.mp h with hG | ⟨hux, hmy⟩ | ⟨huy, hmx⟩
        · exact hG
        · exact absurd ⟨by simpa using hux, by simp [hmy]⟩
            (hno x y (Or.inl ⟨rfl, rfl⟩) 0 (by simp))
        · exact absurd ⟨by simpa using huy, by simp [hmx]⟩
            (hno y x (Or.inr ⟨rfl, rfl⟩) 0 (by simp))
      have hno₀ : ∀ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) →
          ∀ i < q₀.length, ¬ (q₀.getVert i = a ∧ q₀.getVert (i + 1) = b) := by
        intro a b hab i hi
        have hstep := hno a b hab (i + 1) (by simp [hi])
        simpa [Walk.getVert_cons] using hstep
      obtain ⟨q₀', hlen, hsupp⟩ := walk_of_addEdge_no_xy_edge q₀ hno₀
      exact ⟨.cons hG q₀', by simp [hlen], by simp [Walk.support_cons, hsupp]⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_of_addEdge_isPath_ge_two {G : SimpleGraph α} {x y : α} {hxy : x ≠ y}
    (q : (addEdge G x y hxy).Walk x y) (hq : q.IsPath) (hlen : 2 ≤ q.length) :
    ∃ q' : G.Walk x y, q'.IsPath ∧ q'.length = q.length ∧ ∀ z ∈ q'.support, z ∈ q.support := by
  have hno : ∀ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) →
      ∀ i < q.length, ¬ (q.getVert i = a ∧ q.getVert (i + 1) = b) := by
    intro a b hab i hi ⟨hqi, hqi1⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi0 : i = 0 :=
        getVert_inj_of_isPath hq (by omega) (Nat.zero_le _) (hqi.trans (Walk.getVert_zero q).symm)
      have hi1L : i + 1 = q.length :=
        getVert_inj_of_isPath hq (by omega) le_rfl (hqi1.trans (Walk.getVert_length q).symm)
      omega
    · have hiL : i = q.length :=
        getVert_inj_of_isPath hq (by omega) le_rfl (hqi.trans (Walk.getVert_length q).symm)
      omega
  obtain ⟨q', hlen', hsupp⟩ := walk_of_addEdge_no_xy_edge q hno
  have hnd : q'.support.Nodup := hsupp ▸ hq.support_nodup
  exact ⟨q', Walk.IsPath.mk' hnd, hlen', fun z hz => hsupp ▸ hz⟩

omit [Fintype α] [DecidableEq α] in
private lemma mem_compIn {G : SimpleGraph α} {T : Finset α} {u v : α} :
    v ∈ compIn G T u ↔ v ∈ T ∧ ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ T := by
  classical
  simp [compIn]

omit [Fintype α] [DecidableEq α] in
private lemma self_mem_compIn {G : SimpleGraph α} {T : Finset α} {u : α} (hu : u ∈ T) :
    u ∈ compIn G T u :=
  mem_compIn.mpr ⟨hu, .nil, fun z hz => by simpa [List.mem_singleton.mp (by simpa using hz)] using hu⟩

omit [Fintype α] [DecidableEq α] in
private lemma compIn_sub {G : SimpleGraph α} {T : Finset α} {u : α} :
    compIn G T u ⊆ T := fun _ hv => (mem_compIn.mp hv).1

omit [Fintype α] in
private lemma compIn_subConn {G : SimpleGraph α} {T : Finset α} {u : α} (_hu : u ∈ T) :
    SubConn G (compIn G T u) := by
  intro a ha b hb
  obtain ⟨_, q₁, hq₁⟩ := mem_compIn.mp ha
  obtain ⟨_, q₂, hq₂⟩ := mem_compIn.mp hb
  refine ⟨q₁.reverse.append q₂, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz1 | hz2
  · have hz1' : z ∈ q₁.support := by simpa using hz1
    exact mem_compIn.mpr ⟨hq₁ z hz1', q₁.takeUntil z hz1',
      fun w hw => hq₁ w (Walk.support_takeUntil_subset_support q₁ hz1' hw)⟩
  · have hz2' : z ∈ q₂.support := hz2
    exact mem_compIn.mpr ⟨hq₂ z hz2', q₂.takeUntil z hz2',
      fun w hw => hq₂ w (Walk.support_takeUntil_subset_support q₂ hz2' hw)⟩

omit [Fintype α] [DecidableEq α] in
private lemma compIn_no_adj_outside {G : SimpleGraph α} {T : Finset α} {u x y : α}
    (hx : x ∈ compIn G T u) (hyT : y ∈ T) (hy : y ∉ compIn G T u) :
    ¬ G.Adj x y := by
  intro hxy
  obtain ⟨_, q, hq⟩ := mem_compIn.mp hx
  apply hy
  refine mem_compIn.mpr ⟨hyT, q.concat hxy, fun z hz => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hzq | rfl
  · exact hq z hzq
  · exact hyT

omit [Fintype α] [DecidableEq α] in
private lemma walk_first_exit {G : SimpleGraph α} {K : Finset α} :
    ∀ {m b : α} (q : G.Walk m b), m ∈ K → b ∉ K →
      ∃ (p_last z : α) (q₁ : G.Walk z b),
        p_last ∈ K ∧ z ∉ K ∧ G.Adj p_last z ∧
        q₁.length ≤ q.length ∧ (∀ w ∈ q₁.support, w ∈ q.support)
  | m, _, .nil, hm, hb => absurd hm hb
  | m, b, .cons (v := nxt) hmn q₀, hm, hb => by
      by_cases hnxt : nxt ∈ K
      · obtain ⟨p, z, q₁, hpK, hzK, hpz, hlen, hsub⟩ := walk_first_exit q₀ hnxt hb
        exact ⟨p, z, q₁, hpK, hzK, hpz, by simp; omega,
          fun w hw => List.mem_cons_of_mem _ (hsub w hw)⟩
      · exact ⟨m, nxt, q₀, hm, hnxt, hmn, by simp,
          fun w hw => List.mem_cons_of_mem _ hw⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_first_enter {G : SimpleGraph α} {K : Finset α} :
    ∀ {a b : α} (q : G.Walk a b), a ∉ K → b ∈ K →
      ∃ (p z : α), p ∈ q.support ∧ p ∉ K ∧ z ∈ K ∧ G.Adj p z
  | a, _, .nil, ha, hb => absurd hb ha
  | a, _, .cons (v := m) ham q₀, ha, hb => by
      by_cases hm : m ∈ K
      · exact ⟨a, m, Walk.start_mem_support _, ha, hm, ham⟩
      · obtain ⟨p, z, hp_supp, hpK, hzK, hpz⟩ := walk_first_enter q₀ hm hb
        exact ⟨p, z, List.mem_cons_of_mem _ hp_supp, hpK, hzK, hpz⟩

omit [Fintype α] in
private lemma walk_splice_comp {G : SimpleGraph α} {S' K : Finset α} {c : α}
    (hc : c ∈ S')
    (hcomp : ∀ x ∈ K, ∀ y ∈ S'.erase c \ K, ¬ G.Adj x y)
    (hKS' : K ⊆ S'.erase c) :
    ∀ (k : ℕ) {a b : α} (q : G.Walk a b), q.length ≤ k →
      a ∈ S' \ K → b ∈ S' \ K → (∀ w ∈ q.support, w ∈ S') →
      ∃ q' : G.Walk a b, ∀ w ∈ q'.support, w ∈ S' \ K
  | _, a, _, .nil, _, ha, _, _ =>
      ⟨.nil, fun w hw => by
        simp only [Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ ha⟩
  | 0, _, _, .cons _ _, hk, _, _, _ => by simp at hk
  | k + 1, a, b, .cons (v := m) ham q₀, hk, ha, hb, hq => by
      have hmS' : m ∈ S' := hq m (by simp)
      have hq₀S' : ∀ w ∈ q₀.support, w ∈ S' := fun w hw => hq w (List.mem_cons_of_mem _ hw)
      by_cases hmK : m ∈ K
      · have hac : a = c := by
          by_contra hne
          have ha_mem : a ∈ S'.erase c \ K :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp ha).1⟩,
              (Finset.mem_sdiff.mp ha).2⟩
          exact hcomp m hmK a ha_mem ham.symm
        obtain ⟨p_last, z, q₁, hpK, hzK, hpz, hlen₁, hsub₁⟩ :=
          walk_first_exit q₀ hmK (Finset.mem_sdiff.mp hb).2
        have hzS' : z ∈ S' := hq₀S' z (hsub₁ z (Walk.start_mem_support _))
        have hzc : z = c := by
          by_contra hne
          have hz_mem : z ∈ S'.erase c \ K :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hzS'⟩, hzK⟩
          exact hcomp p_last hpK z hz_mem hpz
        have hq₀len : q₀.length ≤ k := by simp at hk; omega
        have hq₁len : q₁.length ≤ k := hlen₁.trans hq₀len
        have hq₁S' : ∀ w ∈ q₁.support, w ∈ S' := fun w hw => hq₀S' w (hsub₁ w hw)
        let q₁' : G.Walk a b := q₁.copy (hzc.trans hac.symm) rfl
        have hlen₁' : q₁'.length ≤ k := by simpa [q₁'] using hq₁len
        have hq₁'S' : ∀ w ∈ q₁'.support, w ∈ S' := by
          intro w hw
          have : w ∈ q₁.support := by simpa [q₁'] using hw
          exact hq₁S' w this
        exact walk_splice_comp hc hcomp hKS' k q₁' hlen₁' ha hb hq₁'S'
      · have hm_mem : m ∈ S' \ K := Finset.mem_sdiff.mpr ⟨hmS', hmK⟩
        have hq₀len : q₀.length ≤ k := by simp at hk; omega
        obtain ⟨q₀', hq₀'⟩ := walk_splice_comp hc hcomp hKS' k q₀ hq₀len hm_mem hb hq₀S'
        exact ⟨.cons ham q₀', fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ha
          · exact hq₀' w hw'⟩

omit [Fintype α] in
private lemma subConn_sdiff_comp {G : SimpleGraph α} {S' K : Finset α} {c : α}
    (hS' : SubConn G S') (hc : c ∈ S')
    (hKS' : K ⊆ S'.erase c)
    (hcomp : ∀ x ∈ K, ∀ y ∈ S'.erase c \ K, ¬ G.Adj x y) :
    SubConn G (S' \ K) := by
  intro a ha b hb
  obtain ⟨q, hq⟩ := hS' a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
  exact walk_splice_comp hc hcomp hKS' q.length q le_rfl ha hb hq

omit [Fintype α] in
private lemma walk_addEdge_erase_pair {G : SimpleGraph α} {S : Finset α} {x y w c : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hpair : ∀ u ∈ S, G.Adj w u → u = x ∨ u = y) :
    ∀ (k : ℕ) {a b : α} (q : G.Walk a b), q.length ≤ k →
      a ∈ (S.erase w).erase c → b ∈ (S.erase w).erase c → (∀ z ∈ q.support, z ∈ S.erase c) →
      ∃ q' : (addEdge G x y hxy).Walk a b, ∀ z ∈ q'.support, z ∈ (S.erase w).erase c
  | _, a, _, .nil, _, ha, _, _ =>
      ⟨.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ ha⟩
  | 0, _, _, .cons _ _, hk, _, _, _ => by simp at hk
  | k + 1, a, b, .cons (v := m) ham q₀, hk, ha, hb, hq => by
      have hm_sc : m ∈ S.erase c := hq m (by simp)
      have hq₀_sc : ∀ z ∈ q₀.support, z ∈ S.erase c :=
        fun z hz => hq z (List.mem_cons_of_mem _ hz)
      by_cases hmw : m = w
      · have haS : a ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
        have hwa : G.Adj w a := hmw ▸ ham.symm
        have hax_or : a = x ∨ a = y := hpair a haS hwa
        cases q₀ with
        | nil => exact absurd hmw (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        | cons hmz q₁ =>
            rename_i z
            have hz_sc : z ∈ S.erase c := hq z (by simp)
            have hzS : z ∈ S := (Finset.mem_erase.mp hz_sc).2
            have hwz : G.Adj w z := hmw ▸ hmz
            have hzx_or : z = x ∨ z = y := hpair z hzS hwz
            have hq₁_sc : ∀ t ∈ q₁.support, t ∈ S.erase c :=
              fun t ht => hq t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
            have hq₁_len : q₁.length ≤ k := by simp at hk; omega
            by_cases haz : a = z
            · let q₁' : G.Walk a b := q₁.copy haz.symm rfl
              have hq₁'_sc : ∀ t ∈ q₁'.support, t ∈ S.erase c := by
                intro t ht
                exact hq₁_sc t (by simpa [q₁'] using ht)
              exact walk_addEdge_erase_pair hxy hxw hyw hpair k q₁'
                (by simpa [q₁'] using hq₁_len) ha hb hq₁'_sc
            · have hzw : z ≠ w := by
                rcases hzx_or with rfl | rfl <;> assumption
              have hz_mem : z ∈ (S.erase w).erase c :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_sc).1,
                  Finset.mem_erase.mpr ⟨hzw, hzS⟩⟩
              have hadj_az : (addEdge G x y hxy).Adj a z := addEdge_adj_iff.mpr (by
                rcases hax_or with rfl | rfl <;> rcases hzx_or with rfl | rfl
                · exact absurd rfl haz
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact absurd rfl haz)
              obtain ⟨q₁', hq₁'⟩ :=
                walk_addEdge_erase_pair hxy hxw hyw hpair k q₁ hq₁_len hz_mem hb hq₁_sc
              exact ⟨.cons hadj_az q₁', fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ha
                · exact hq₁' t ht'⟩
      · have hm_mem : m ∈ (S.erase w).erase c :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm_sc).1,
            Finset.mem_erase.mpr ⟨hmw, (Finset.mem_erase.mp hm_sc).2⟩⟩
        have hq₀len : q₀.length ≤ k := by simp at hk; omega
        obtain ⟨q₀', hq₀'⟩ :=
          walk_addEdge_erase_pair hxy hxw hyw hpair k q₀ hq₀len hm_mem hb hq₀_sc
        exact ⟨.cons (addEdge_adj_iff.mpr (Or.inl ham)) q₀', fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hq₀' z hz'⟩

omit [Fintype α] in
private lemma exists_min_comp {G : SimpleGraph α} {T : Finset α} {bad : α}
    (_hconn : SubConn G T) (_hbad : bad ∈ T)
    (hnot2 : ¬ ∀ c ∈ T, SubConn G (T.erase c)) :
    ∃ c ∈ T, ∃ K : Finset α, IsCompOf G T bad c K ∧
      ∀ c' ∈ T, ∀ K' : Finset α, IsCompOf G T bad c' K' → K.card ≤ K'.card := by
  classical
  let 𝒞 : Finset (Finset α) := T.powerset.filter fun K => ∃ c ∈ T, IsCompOf G T bad c K
  have h𝒞_ne : 𝒞.Nonempty := by
    have h1 : ∃ c₀ ∈ T, ¬ SubConn G (T.erase c₀) := by
      by_contra hall
      push Not at hall
      exact hnot2 hall
    obtain ⟨c₀, hc₀, hnc₀⟩ := h1
    have h2 : ∃ u ∈ T.erase c₀, ∃ v ∈ T.erase c₀,
        ¬ ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ T.erase c₀ := by
      by_contra hall
      push Not at hall
      exact hnc₀ hall
    obtain ⟨u, hu, v, hv, hno⟩ := h2
    let K₁ := compIn G (T.erase c₀) u
    let K₂ := compIn G (T.erase c₀) v
    have hdisj : Disjoint K₁ K₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, q₁, hq₁⟩ := mem_compIn.mp hz1
      obtain ⟨_, q₂, hq₂⟩ := mem_compIn.mp hz2
      refine hno ⟨q₁.append q₂.reverse, fun w hw => ?_⟩
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with h | h
      · exact hq₁ w h
      · exact hq₂ w (by simpa using h)
    have hk_bad : bad ∉ K₁ ∨ bad ∉ K₂ := by
      by_contra hboth
      push Not at hboth
      exact Finset.disjoint_left.mp hdisj hboth.1 hboth.2
    rcases hk_bad with hnb | hnb
    · refine ⟨K₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (compIn_sub.trans (Finset.erase_subset _ _)),
        c₀, hc₀, compIn_sub, ⟨u, self_mem_compIn hu⟩, compIn_subConn hu,
        fun a ha b hb => compIn_no_adj_outside ha (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2,
        hnb⟩⟩
    · refine ⟨K₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (compIn_sub.trans (Finset.erase_subset _ _)),
        c₀, hc₀, compIn_sub, ⟨v, self_mem_compIn hv⟩, compIn_subConn hv,
        fun a ha b hb => compIn_no_adj_outside ha (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2,
        hnb⟩⟩
  obtain ⟨K, hK_mem, hK_min⟩ := 𝒞.exists_min_image Finset.card h𝒞_ne
  obtain ⟨_, c, hc, hK_iso⟩ := Finset.mem_filter.mp hK_mem
  refine ⟨c, hc, K, hK_iso, fun c' hc' K' hK' => ?_⟩
  apply hK_min
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK'.1.trans (Finset.erase_subset _ _)),
    c', hc', hK'⟩

omit [Fintype α] in
private lemma twoConn_insert_min_comp {G : SimpleGraph α} {T : Finset α} {bad c : α} {K : Finset α}
    (hc : c ∈ T) (hcomp : IsCompOf G T bad c K)
    (hmin : ∀ c' ∈ T, ∀ K' : Finset α, IsCompOf G T bad c' K' → K.card ≤ K'.card) :
    ∀ c₁ ∈ insert c K, SubConn G ((insert c K).erase c₁) := by
  classical
  obtain ⟨hKS, _, hK_conn, hK_sep, hbad_K⟩ := hcomp
  have hc_nK : c ∉ K := fun hm => (Finset.mem_erase.mp (hKS hm)).1 rfl
  intro c₁ hc₁
  rcases Finset.mem_insert.mp hc₁ with rfl | hc₁K
  · rw [Finset.erase_insert hc_nK]
    exact hK_conn
  · have hc₁T : c₁ ∈ T := (Finset.mem_erase.mp (hKS hc₁K)).2
    have hcc₁ : c ≠ c₁ := fun heq => hc_nK (heq ▸ hc₁K)
    let U := (insert c K).erase c₁
    have hcU : c ∈ U := Finset.mem_erase.mpr ⟨hcc₁, Finset.mem_insert_self _ _⟩
    have hsub_conn_c : ∀ u ∈ U, ∃ q : G.Walk c u, ∀ z ∈ q.support, z ∈ U := by
      intro u hu
      by_cases huc : u = c
      · subst huc
        exact ⟨.nil, fun z hz => by simpa [List.mem_singleton.mp (by simpa using hz)] using hcU⟩
      · have huK : u ∈ K.erase c₁ := by
          have := Finset.mem_erase.mp hu
          exact Finset.mem_erase.mpr ⟨this.1, (Finset.mem_insert.mp this.2).resolve_left huc⟩
        let K₁ := compIn G (K.erase c₁) u
        by_contra hno
        have hK₁_noc : ∀ z ∈ K₁, ¬ G.Adj z c := by
          intro z hz hzc
          obtain ⟨_, qz, hqz⟩ := mem_compIn.mp hz
          refine hno ⟨Walk.cons hzc.symm qz.reverse, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hcU
          · have hw_qz : w ∈ qz.support := by simpa using hw'
            have hw_er := hqz w hw_qz
            have hw_mem := Finset.mem_erase.mp hw_er
            exact Finset.mem_erase.mpr ⟨hw_mem.1, Finset.mem_insert_of_mem hw_mem.2⟩
        have hK₁_sub : K₁ ⊆ T.erase c₁ := by
          intro z hz
          have hz_er := compIn_sub hz
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hz_er).1, (Finset.mem_erase.mp (hKS (Finset.mem_erase.mp hz_er).2)).2⟩
        have hK₁_sep : ∀ a ∈ K₁, ∀ b ∈ T.erase c₁ \ K₁, ¬ G.Adj a b := by
          intro a ha b hb hab
          have ha_er := compIn_sub ha
          have haK : a ∈ K := (Finset.mem_erase.mp ha_er).2
          have hb_sdiff := Finset.mem_sdiff.mp hb
          have hbT : b ∈ T := (Finset.mem_erase.mp hb_sdiff.1).2
          have hbc₁ : b ≠ c₁ := (Finset.mem_erase.mp hb_sdiff.1).1
          by_cases hbc : b = c
          · exact hK₁_noc a ha (hbc ▸ hab)
          · by_cases hbK : b ∈ K
            · exact compIn_no_adj_outside ha (Finset.mem_erase.mpr ⟨hbc₁, hbK⟩) hb_sdiff.2 hab
            · exact hK_sep a haK b (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbc, hbT⟩, hbK⟩) hab
        have hK₁_bad : bad ∉ K₁ := fun h => hbad_K (Finset.mem_erase.mp (compIn_sub h)).2
        have hK₁_comp : IsCompOf G T bad c₁ K₁ :=
          ⟨hK₁_sub, ⟨u, self_mem_compIn huK⟩, compIn_subConn huK, hK₁_sep, hK₁_bad⟩
        have hle := hmin c₁ hc₁T K₁ hK₁_comp
        have hss : K₁ ⊂ K := by
          rw [Finset.ssubset_iff_of_subset (compIn_sub.trans (Finset.erase_subset _ _))]
          exact ⟨c₁, hc₁K, fun hm => (Finset.mem_erase.mp (compIn_sub hm)).1 rfl⟩
        have hlt := Finset.card_lt_card hss
        omega
    intro a ha b hb
    obtain ⟨q₁, hq₁⟩ := hsub_conn_c a ha
    obtain ⟨q₂, hq₂⟩ := hsub_conn_c b hb
    refine ⟨q₁.reverse.append q₂, fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · exact hq₁ z (by simpa using h1)
    · exact hq₂ z h2

omit [Fintype α] in
private lemma step_from_x_aux
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} {x y w : α} {d : ℕ}
    (IH : ∀ S₁ : Finset α, S₁.card < S.card →
      ∀ (G₁ : SimpleGraph α) [DecidableRel G₁.Adj] (x₁ y₁ w₁ : α) (d₁ : ℕ),
        x₁ ∈ S₁ → y₁ ∈ S₁ → x₁ ≠ y₁ →
        (∀ c ∈ S₁, SubConn G₁ (S₁.erase c)) →
        2 ≤ d₁ →
        (∀ v ∈ S₁, v ≠ x₁ → v ≠ y₁ → v ≠ w₁ → d₁ ≤ (S₁.filter (G₁.Adj v)).card) →
        ((d₁ = 2 ∧ 3 ≤ S₁.card) ∨ ∃ v ∈ S₁, v ≠ x₁ ∧ v ≠ y₁ ∧ v ≠ w₁) →
        ∃ q : G₁.Walk x₁ y₁, q.IsPath ∧ d₁ ≤ q.length ∧ ∀ z ∈ q.support, z ∈ S₁)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (h2c : ∀ c ∈ S, SubConn G (S.erase c))
    (hd3 : 3 ≤ d)
    (hv₀ : ∃ v₀ ∈ S, v₀ ≠ x ∧ v₀ ≠ y ∧ v₀ ≠ w)
    (hdeg : ∀ v ∈ S, v ≠ x → v ≠ y → v ≠ w → d ≤ (S.filter (G.Adj v)).card)
    (hw_nondeg : w ∈ S → w ≠ x → w ≠ y → ∃ u ∈ S, u ≠ x ∧ u ≠ y ∧ G.Adj w u) :
    (∃ q : G.Walk x y, q.IsPath ∧ d ≤ q.length ∧ ∀ z ∈ q.support, z ∈ S) ∨
    (w ∈ S ∧ w ≠ x ∧ w ≠ y ∧ G.Adj w x ∧
      ∃ c ∈ S, c ≠ x ∧ c ≠ y ∧ G.Adj w c ∧ ∀ u ∈ S, G.Adj w u → u = x ∨ u = c) := by
  classical
  let S' := S.erase x
  have hS'_conn : SubConn G S' := h2c x hx
  have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  obtain ⟨v₀, hv₀S, hv₀x, hv₀y, hv₀w⟩ := hv₀
  have hv₀_deg := hdeg v₀ hv₀S hv₀x hv₀y hv₀w
  have hS_card4 : 4 ≤ S.card := by
    have hsub : insert v₀ (S.filter (G.Adj v₀)) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv₀S
      · exact (Finset.mem_filter.mp hz').1
    have hnot : v₀ ∉ S.filter (G.Adj v₀) := fun hm =>
      G.loopless.irrefl v₀ (Finset.mem_filter.mp hm).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    omega
  have hS'_card3 : 3 ≤ S'.card := by
    rw [Finset.card_erase_of_mem hx]; omega
  have hS'_lt : S'.card < S.card := by
    rw [Finset.card_erase_of_mem hx]; omega
  by_cases h2c' : ∀ c ∈ S', SubConn G (S'.erase c)
  · -- Subcase A: S' is 2-connected
    have hex_z : ∃ z ∈ S', z ≠ y ∧ G.Adj x z := by
      have hv₀S_er : v₀ ∈ S.erase y := Finset.mem_erase.mpr ⟨hv₀y, hv₀S⟩
      have hxS_er : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
      obtain ⟨q, _, hq⟩ := subConn_exists_path (h2c y hy) hxS_er hv₀S_er
      cases q with
      | nil => exact absurd rfl hv₀x
      | @cons _ m _ hxm _ =>
        have hm_er := hq m (by simp)
        have hmy : m ≠ y := (Finset.mem_erase.mp hm_er).1
        have hmS : m ∈ S := (Finset.mem_erase.mp hm_er).2
        exact ⟨m, Finset.mem_erase.mpr ⟨hxm.ne.symm, hmS⟩, hmy, hxm⟩
    obtain ⟨z, hzS', hzy, hxz⟩ := hex_z
    have hzS : z ∈ S := (Finset.mem_erase.mp hzS').2
    have hzx : z ≠ x := (Finset.mem_erase.mp hzS').1
    have hdeg' : ∀ v ∈ S', v ≠ z → v ≠ y → v ≠ w → d - 1 ≤ (S'.filter (G.Adj v)).card := by
      intro v hv hvz hvy hvw
      have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
      have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
      have hdv := hdeg v hvS hvx hvy hvw
      have hsub : S.filter (G.Adj v) ⊆ insert x (S'.filter (G.Adj v)) := by
        intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have hvu := (Finset.mem_filter.mp hu).2
        by_cases hux : u = x
        · subst hux; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hux, huS⟩, hvu⟩)
      have hc := Finset.card_le_card hsub
      have hc2 := (Finset.card_insert_le x (S'.filter (G.Adj v)))
      omega
    have hnondeg' : (d - 1 = 2 ∧ 3 ≤ S'.card) ∨ ∃ v ∈ S', v ≠ z ∧ v ≠ y ∧ v ≠ w := by
      by_cases hd3_eq : d = 3
      · exact Or.inl ⟨by omega, hS'_card3⟩
      · have hd4 : 4 ≤ d := by omega
        have hS5 : 5 ≤ S.card := by
          have hsub : insert v₀ (S.filter (G.Adj v₀)) ⊆ S := by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact hv₀S
            · exact (Finset.mem_filter.mp ht').1
          have hnot : v₀ ∉ S.filter (G.Adj v₀) := fun hm =>
            G.loopless.irrefl v₀ (Finset.mem_filter.mp hm).2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hc
          omega
        have hS'4 : 4 ≤ S'.card := by rw [Finset.card_erase_of_mem hx]; omega
        obtain ⟨u, huS', hu_ne⟩ : ∃ u ∈ S', u ∉ ({z, y, w} : Finset α) := by
          by_contra hno
          push Not at hno
          have hc := Finset.card_le_card hno
          have h3 : ({z, y, w} : Finset α).card ≤ 3 := by
            have := Finset.card_insert_le z ({y, w} : Finset α)
            have := Finset.card_insert_le y ({w} : Finset α)
            simp at *
            omega
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_ne
        exact Or.inr ⟨u, huS', hu_ne.1, hu_ne.2.1, hu_ne.2.2⟩
    obtain ⟨q', hq'_path, hq'_len, hq'_sub⟩ :=
      IH S' hS'_lt G z y w (d - 1) hzS' hyS' hzy h2c' (by omega) hdeg' hnondeg'
    have hx_nmem : x ∉ q'.support := fun hm =>
      (Finset.mem_erase.mp (hq'_sub x hm)).1 rfl
    refine Or.inl ⟨Walk.cons hxz q', ?_, by simp; omega, fun t ht => ?_⟩
    · rw [Walk.cons_isPath_iff]; exact ⟨hq'_path, hx_nmem⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact hx
      · exact (Finset.mem_erase.mp (hq'_sub t ht')).2
  · -- Subcase B: S' is NOT 2-connected
    obtain ⟨c, hcS', K, hK_comp, hK_min⟩ := exists_min_comp hS'_conn hyS' h2c'
    have ⟨hKS', hK_ne, hK_conn, hK_sep, hy_nK⟩ := hK_comp
    have hcS : c ∈ S := (Finset.mem_erase.mp hcS').2
    have hcx : c ≠ x := (Finset.mem_erase.mp hcS').1
    have hex_z : ∃ z ∈ K, G.Adj x z := by
      obtain ⟨u, huK⟩ := hK_ne
      have hu_er : u ∈ S.erase c := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (hKS' huK)).1, (Finset.mem_erase.mp (Finset.mem_erase.mp (hKS' huK)).2).2⟩
      have hx_er : x ∈ S.erase c := Finset.mem_erase.mpr ⟨hcx.symm, hx⟩
      obtain ⟨q, hq⟩ := h2c c hcS x hx_er u hu_er
      have hx_nK : x ∉ K := fun hm =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hKS' hm)).2).1 rfl
      obtain ⟨p, z, hp_supp, hpK, hzK, hpz⟩ := walk_first_enter q hx_nK huK
      have hp_er : p ∈ S.erase c := hq p hp_supp
      have hpx : p = x := by
        by_contra hpne
        have hp_mem : p ∈ S'.erase c \ K :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hp_er).1, Finset.mem_erase.mpr ⟨hpne, (Finset.mem_erase.mp hp_er).2⟩⟩, hpK⟩
        exact hK_sep z hzK p hp_mem hpz.symm
      exact ⟨z, hzK, hpx ▸ hpz⟩
    obtain ⟨z, hzK, hxz⟩ := hex_z
    by_cases hK_card1 : K.card = 1
    · -- K = {u₀} forces u₀ = w and w has N_S(w) = {x, c} with c ≠ y!
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hK_card1
      have hu₀K : u₀ ∈ K := hu₀_eq ▸ Finset.mem_singleton_self _
      have hu₀S' : u₀ ∈ S'.erase c := hKS' hu₀K
      have hu₀S : u₀ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀S').2).2
      have hu₀x : u₀ ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀S').2).1
      have hu₀y : u₀ ≠ y := fun heq => hy_nK (heq ▸ hu₀K)
      have hNu₀ : ∀ u ∈ S, G.Adj u₀ u → u = x ∨ u = c := by
        intro u huS hu₀u
        by_cases hux : u = x
        · exact Or.inl hux
        · by_cases huc : u = c
          · exact Or.inr huc
          · have hu_er : u ∈ S'.erase c :=
              Finset.mem_erase.mpr ⟨huc, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
            by_cases huK : u ∈ K
            · rw [hu₀_eq, Finset.mem_singleton] at huK
              exact absurd (huK ▸ hu₀u) (G.loopless.irrefl u₀)
            · exact absurd hu₀u (hK_sep u₀ hu₀K u (Finset.mem_sdiff.mpr ⟨hu_er, huK⟩))
      have hdeg_u₀_le2 : (S.filter (G.Adj u₀)).card ≤ 2 := by
        have hsub : S.filter (G.Adj u₀) ⊆ {x, c} := by
          intro u hu
          rcases hNu₀ u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
        calc (S.filter (G.Adj u₀)).card ≤ ({x, c} : Finset α).card := Finset.card_le_card hsub
          _ ≤ 2 := by rw [Finset.card_pair hcx.symm]
      have hu₀w : u₀ = w := by
        by_contra hne
        have := hdeg u₀ hu₀S hu₀x hu₀y hne
        omega
      have hwx : G.Adj w x := by
        rw [← hu₀w]
        rw [hu₀_eq, Finset.mem_singleton] at hzK
        exact (hzK ▸ hxz).symm
      have hwS : w ∈ S := hu₀w ▸ hu₀S
      have hwx_ne : w ≠ x := hu₀w ▸ hu₀x
      have hwy : w ≠ y := hu₀w ▸ hu₀y
      obtain ⟨u₁, hu₁S, hu₁x, hu₁y, hwu₁⟩ := hw_nondeg hwS hwx_ne hwy
      have hu₀u₁ : G.Adj u₀ u₁ := hu₀w ▸ hwu₁
      have huc₁ : u₁ = c := (hNu₀ u₁ hu₁S hu₀u₁).resolve_left hu₁x
      have hcy : c ≠ y := huc₁ ▸ hu₁y
      have hwc : G.Adj w c := huc₁ ▸ hwu₁
      have hNw : ∀ u ∈ S, G.Adj w u → u = x ∨ u = c := fun u hu hwu =>
        hNu₀ u hu (hu₀w ▸ hwu)
      exact Or.inr ⟨hwS, hwx_ne, hwy, hwx, c, hcS, hcx, hcy, hwc, hNw⟩
    · -- 2 ≤ K.card: B := insert c K is 2-connected!
      have hK_ge2 : 2 ≤ K.card := by
        have := Finset.card_pos.mpr hK_ne
        omega
      let B := insert c K
      have hc_nK : c ∉ K := fun hm => (Finset.mem_erase.mp (hKS' hm)).1 rfl
      have hBS' : B ⊆ S' := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htK
        · exact hcS'
        · exact (Finset.mem_erase.mp (hKS' htK)).2
      have hB_lt : B.card < S.card :=
        lt_of_le_of_lt (Finset.card_le_card hBS') hS'_lt
      have hB_card3 : 3 ≤ B.card := by
        rw [Finset.card_insert_of_notMem hc_nK]; omega
      have hB_2c : ∀ c₁ ∈ B, SubConn G (B.erase c₁) :=
        twoConn_insert_min_comp hcS' hK_comp hK_min
      have hzB : z ∈ B := Finset.mem_insert_of_mem hzK
      have hcB : c ∈ B := Finset.mem_insert_self _ _
      have hzc : z ≠ c := (Finset.mem_erase.mp (hKS' hzK)).1
      have hdegB : ∀ v ∈ B, v ≠ z → v ≠ c → v ≠ w → d - 1 ≤ (B.filter (G.Adj v)).card := by
        intro v hvB hvz hvc hvw
        have hvK : v ∈ K := (Finset.mem_insert.mp hvB).resolve_left hvc
        have hv_er := hKS' hvK
        have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_er).2).1
        have hvy : v ≠ y := fun heq => hy_nK (heq ▸ hvK)
        have hvS : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_er).2).2
        have hdv := hdeg v hvS hvx hvy hvw
        have hsub : S.filter (G.Adj v) ⊆ insert x (B.filter (G.Adj v)) := by
          intro u hu
          have huS := (Finset.mem_filter.mp hu).1
          have hvu := (Finset.mem_filter.mp hu).2
          by_cases hux : u = x
          · subst hux; exact Finset.mem_insert_self _ _
          · by_cases huc : u = c
            · subst huc
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcB, hvu⟩)
            · have hu_er : u ∈ S'.erase c :=
                Finset.mem_erase.mpr ⟨huc, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
              have huK : u ∈ K := by
                by_contra hu_nK
                exact hK_sep v hvK u (Finset.mem_sdiff.mpr ⟨hu_er, hu_nK⟩) hvu
              exact Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huK, hvu⟩)
        have hc_le := Finset.card_le_card hsub
        have hc_ins := Finset.card_insert_le x (B.filter (G.Adj v))
        omega
      have hnondegB : (d - 1 = 2 ∧ 3 ≤ B.card) ∨ ∃ v ∈ B, v ≠ z ∧ v ≠ c ∧ v ≠ w := by
        by_cases hd3_eq : d = 3
        · exact Or.inl ⟨by omega, hB_card3⟩
        · have hd4 : 4 ≤ d := by omega
          -- Check 3 ≤ K.card: pick a vertex v₁ ∈ K with v₁ ≠ w (exists since 2 ≤ K.card)
          obtain ⟨v₁, hv₁K, hv₁w⟩ : ∃ v₁ ∈ K, v₁ ≠ w := by
            by_cases hzw : z = w
            · have hKz_pos : 0 < (K.erase z).card := by
                rw [Finset.card_erase_of_mem hzK]; omega
              obtain ⟨u, huK⟩ := Finset.card_pos.mp hKz_pos
              exact ⟨u, (Finset.mem_erase.mp huK).2, fun h => (Finset.mem_erase.mp huK).1 (h.trans hzw.symm)⟩
            · exact ⟨z, hzK, hzw⟩
          have hv₁_er := hKS' hv₁K
          have hv₁x : v₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₁_er).2).1
          have hv₁y : v₁ ≠ y := fun heq => hy_nK (heq ▸ hv₁K)
          have hv₁S : v₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₁_er).2).2
          have hdv₁ := hdeg v₁ hv₁S hv₁x hv₁y hv₁w
          have hsub_v₁ : S.filter (G.Adj v₁) ⊆ insert x (B.erase v₁) := by
            intro u hu
            have huS := (Finset.mem_filter.mp hu).1
            have hvu := (Finset.mem_filter.mp hu).2
            have huv₁ : u ≠ v₁ := fun heq => G.loopless.irrefl v₁ (heq ▸ hvu)
            by_cases hux : u = x
            · subst hux; exact Finset.mem_insert_self _ _
            · by_cases huc : u = c
              · subst huc
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv₁, hcB⟩)
              · have hu_er : u ∈ S'.erase c :=
                  Finset.mem_erase.mpr ⟨huc, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
                have huK : u ∈ K := by
                  by_contra hu_nK
                  exact hK_sep v₁ hv₁K u (Finset.mem_sdiff.mpr ⟨hu_er, hu_nK⟩) hvu
                exact Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨huv₁, Finset.mem_insert_of_mem huK⟩)
          have hc_le := Finset.card_le_card hsub_v₁
          have hc_ins := Finset.card_insert_le x (B.erase v₁)
          have hv₁B : v₁ ∈ B := Finset.mem_insert_of_mem hv₁K
          rw [Finset.card_erase_of_mem hv₁B] at hc_ins
          have hB4 : 4 ≤ B.card := by omega
          have hK3 : 3 ≤ K.card := by
            rw [Finset.card_insert_of_notMem hc_nK] at hB4; omega
          obtain ⟨v, hvK, hv_ne⟩ : ∃ v ∈ K, v ∉ ({z, w} : Finset α) := by
            by_contra hno
            push Not at hno
            have hc2 := Finset.card_le_card hno
            have h2 := Finset.card_insert_le z ({w} : Finset α)
            simp at h2
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_ne
          have hvc : v ≠ c := (Finset.mem_erase.mp (hKS' hvK)).1
          exact Or.inr ⟨v, Finset.mem_insert_of_mem hvK, hv_ne.1, hvc, hv_ne.2⟩
      obtain ⟨q₁, hq₁_path, hq₁_len, hq₁_sub⟩ :=
        IH B hB_lt G z c w (d - 1) hzB hcB hzc hB_2c (by omega) hdegB hnondegB
      have hS'diff_conn : SubConn G (S' \ K) :=
        subConn_sdiff_comp hS'_conn hcS' hKS' hK_sep
      have hc_diff : c ∈ S' \ K := Finset.mem_sdiff.mpr ⟨hcS', hc_nK⟩
      have hy_diff : y ∈ S' \ K := Finset.mem_sdiff.mpr ⟨hyS', hy_nK⟩
      obtain ⟨q₂, hq₂_path, hq₂_sub⟩ := subConn_exists_path hS'diff_conn hc_diff hy_diff
      -- Concatenate x ~ z -> q₁ (in B) -> c -> q₂ (in S' \ K) -> y
      have hmid_path : (q₁.append q₂).IsPath := by
        have hnd₁ := hq₁_path.support_nodup
        have hnd₂ := hq₂_path.support_nodup
        rw [Walk.isPath_def, Walk.support_append]
        have htail_nd : q₂.support.tail.Nodup := hnd₂.sublist (List.tail_sublist _)
        refine List.nodup_append.mpr ⟨hnd₁, htail_nd, fun t ht₁ t' ht₂ heq => ?_⟩
        subst heq
        have htB := hq₁_sub t ht₁
        have ht_diff := hq₂_sub t (List.mem_of_mem_tail ht₂)
        have htc : t = c := by
          rcases Finset.mem_insert.mp htB with rfl | htK
          · rfl
          · exact absurd htK (Finset.mem_sdiff.mp ht_diff).2
        have h_c_head : q₂.support = c :: q₂.support.tail := by
          cases q₂ <;> simp [Walk.support_cons, Walk.support_nil]
        rw [h_c_head, List.nodup_cons] at hnd₂
        exact hnd₂.1 (htc ▸ ht₂)
      have hx_nmem_mid : x ∉ (q₁.append q₂).support := by
        intro hx_m
        rw [Walk.mem_support_append_iff] at hx_m
        rcases hx_m with hx1 | hx2
        · exact (Finset.mem_erase.mp (hBS' (hq₁_sub x hx1))).1 rfl
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hq₂_sub x hx2)).1).1 rfl
      refine Or.inl ⟨Walk.cons hxz (q₁.append q₂), ?_, ?_, fun t ht => ?_⟩
      · rw [Walk.cons_isPath_iff]; exact ⟨hmid_path, hx_nmem_mid⟩
      · simp only [Walk.length_cons, Walk.length_append]; omega
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact hx
        · rw [Walk.mem_support_append_iff] at ht'
          rcases ht' with h1 | h2
          · exact (Finset.mem_erase.mp (hBS' (hq₁_sub t h1))).2
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hq₂_sub t h2)).1).2

private theorem exists_xy_path_ge_of_twoConn_aux :
    ∀ (n : ℕ) (G : SimpleGraph α) [DecidableRel G.Adj]
      (S : Finset α) (x y w : α) (d : ℕ),
      S.card = n →
      x ∈ S → y ∈ S → x ≠ y →
      (∀ c ∈ S, SubConn G (S.erase c)) →
      2 ≤ d →
      (∀ v ∈ S, v ≠ x → v ≠ y → v ≠ w → d ≤ (S.filter (G.Adj v)).card) →
      ((d = 2 ∧ 3 ≤ S.card) ∨ ∃ v ∈ S, v ≠ x ∧ v ≠ y ∧ v ≠ w) →
      ∃ q : G.Walk x y, q.IsPath ∧ d ≤ q.length ∧ ∀ z ∈ q.support, z ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    intro G _ S x y w d hcard hx hy hxy h2c hd2 hdeg hnondeg
    classical
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      have hS3 : 3 ≤ S.card := by
        rcases hnondeg with ⟨_, h3⟩ | ⟨v, hvS, hvx, hvy, _⟩
        · exact h3
        · have hsub : insert v ({x, y} : Finset α) ⊆ S := by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact hvS
            · rcases Finset.mem_insert.mp ht' with rfl | ht''
              · exact hx
              · rw [Finset.mem_singleton.mp ht'']; exact hy
          have hvn : v ∉ ({x, y} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hvx, hvy⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hvn, Finset.card_pair hxy] at hc
          exact hc
      have hex_z : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
        by_contra hno; push Not at hno
        have hsub : S ⊆ ({x, y} : Finset α) := fun z hz => by
          by_cases hzx : z = x <;> [simp [hzx]; simp [hno z hz hzx]]
        have hc := Finset.card_le_card hsub
        have := Finset.card_pair hxy
        omega
      obtain ⟨z, hzS, hzx, hzy⟩ := hex_z
      obtain ⟨q₁, hq₁⟩ := h2c y hy x (Finset.mem_erase.mpr ⟨hxy, hx⟩) z (Finset.mem_erase.mpr ⟨hzy, hzS⟩)
      obtain ⟨q₂, hq₂⟩ := h2c x hx z (Finset.mem_erase.mpr ⟨hzx, hzS⟩) y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      let p := (q₁.append q₂).toPath
      refine ⟨p.1, p.2, ?_, fun t ht => ?_⟩
      · have hp_ne0 : p.1.length ≠ 0 := by
          intro hlen0
          exact hxy (Walk.eq_of_length_eq_zero hlen0)
        have hp_ne1 : p.1.length ≠ 1 := by
          intro hlen1
          have hedge : s(x, y) ∈ p.1.edges := by
            rcases hpw : p.1 with _ | ⟨hadj, qrest⟩
            · simp [hpw] at hlen1
            · rcases qrest with _ | _
              · simp
              · simp [hpw] at hlen1
          have hedges_sub := Walk.edges_toPath_subset_edges (q₁.append q₂) hedge
          rw [Walk.edges_append, List.mem_append] at hedges_sub
          rcases hedges_sub with h1 | h2
          · have hy_supp := Walk.snd_mem_support_of_mem_edges _ h1
            exact (Finset.mem_erase.mp (hq₁ y hy_supp)).1 rfl
          · have hx_supp := Walk.fst_mem_support_of_mem_edges _ h2
            exact (Finset.mem_erase.mp (hq₂ x hx_supp)).1 rfl
        omega
      · have hsub := Walk.support_toPath_subset_support (q₁.append q₂) ht
        rw [Walk.mem_support_append_iff] at hsub
        rcases hsub with h1 | h2
        · exact (Finset.mem_erase.mp (hq₁ t h1)).2
        · exact (Finset.mem_erase.mp (hq₂ t h2)).2
    · have hd3 : 3 ≤ d := by omega
      have hv₀ : ∃ v₀ ∈ S, v₀ ≠ x ∧ v₀ ≠ y ∧ v₀ ≠ w := by
        rcases hnondeg with ⟨h2, _⟩ | hex
        · omega
        · exact hex
      -- Check degenerate w case!
      by_cases hw_deg : w ∈ S ∧ w ≠ x ∧ w ≠ y ∧ ∀ u ∈ S, G.Adj w u → u = x ∨ u = y
      · obtain ⟨hwS, hwx, hwy, hpair⟩ := hw_deg
        let S' := S.erase w
        let G' := addEdge G x y hxy
        have hS'_lt : S'.card < n := by
          rw [← hcard, Finset.card_erase_of_mem hwS]
          have := Finset.card_pos.mpr ⟨w, hwS⟩
          omega
        have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hwx.symm, hx⟩
        have hy' : y ∈ S' := Finset.mem_erase.mpr ⟨hwy.symm, hy⟩
        have h2c' : ∀ c ∈ S', SubConn G' (S'.erase c) := by
          intro c hc u hu v hv
          have hcS : c ∈ S := (Finset.mem_erase.mp hc).2
          have hu_sc : u ∈ S.erase c :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2⟩
          have hv_sc : v ∈ S.erase c :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2⟩
          obtain ⟨q, hq⟩ := h2c c hcS u hu_sc v hv_sc
          exact walk_addEdge_erase_pair hxy hwx.symm hwy.symm hpair q.length q le_rfl hu hv hq
        have hdeg' : ∀ v ∈ S', v ≠ x → v ≠ y → v ≠ x → d ≤ (S'.filter (G'.Adj v)).card := by
          intro v hv hvx hvy _
          have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
          have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
          have hdv := hdeg v hvS hvx hvy hvw
          have hsub : S.filter (G.Adj v) ⊆ S'.filter (G'.Adj v) := by
            intro u hu
            have huS := (Finset.mem_filter.mp hu).1
            have hvu := (Finset.mem_filter.mp hu).2
            have huw : u ≠ w := by
              intro heq; subst heq
              rcases hpair v hvS hvu.symm with rfl | rfl <;> contradiction
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huw, huS⟩, addEdge_adj_iff.mpr (Or.inl hvu)⟩
          exact hdv.trans (Finset.card_le_card hsub)
        obtain ⟨v₀, hv₀S, hv₀x, hv₀y, hv₀w⟩ := hv₀
        have hv₀' : v₀ ∈ S' := Finset.mem_erase.mpr ⟨hv₀w, hv₀S⟩
        obtain ⟨q', hq'_path, hq'_len, hq'_sub⟩ :=
          IH S'.card hS'_lt G' S' x y x d rfl hx' hy' hxy h2c' hd2 hdeg'
            (Or.inr ⟨v₀, hv₀', hv₀x, hv₀y, hv₀x⟩)
        obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
          walk_of_addEdge_isPath_ge_two q' hq'_path (by omega)
        exact ⟨q, hq_path, by omega, fun z hz => (Finset.mem_erase.mp (hq'_sub z (hq_sub z hz))).2⟩
      · have hw_nondeg : w ∈ S → w ≠ x → w ≠ y → ∃ u ∈ S, u ≠ x ∧ u ≠ y ∧ G.Adj w u := by
          intro hwS hwx hwy
          by_contra hno; push Not at hno
          exact hw_deg ⟨hwS, hwx, hwy, fun u hu hwu => by
            by_cases hux : u = x
            · exact Or.inl hux
            · by_cases huy : u = y
              · exact Or.inr huy
              · exact absurd hwu (hno u hu hux huy)⟩
        have IH_sub : ∀ S₁ : Finset α, S₁.card < S.card →
            ∀ (G₁ : SimpleGraph α) [DecidableRel G₁.Adj] (x₁ y₁ w₁ : α) (d₁ : ℕ),
              x₁ ∈ S₁ → y₁ ∈ S₁ → x₁ ≠ y₁ →
              (∀ c ∈ S₁, SubConn G₁ (S₁.erase c)) →
              2 ≤ d₁ →
              (∀ v ∈ S₁, v ≠ x₁ → v ≠ y₁ → v ≠ w₁ → d₁ ≤ (S₁.filter (G₁.Adj v)).card) →
              ((d₁ = 2 ∧ 3 ≤ S₁.card) ∨ ∃ v ∈ S₁, v ≠ x₁ ∧ v ≠ y₁ ∧ v ≠ w₁) →
              ∃ q : G₁.Walk x₁ y₁, q.IsPath ∧ d₁ ≤ q.length ∧ ∀ z ∈ q.support, z ∈ S₁ := by
          intro S₁ hlt G₁ _ x₁ y₁ w₁ d₁
          exact IH S₁.card (hcard ▸ hlt) G₁ S₁ x₁ y₁ w₁ d₁ rfl
        rcases step_from_x_aux G IH_sub hx hy hxy h2c hd3 hv₀ hdeg hw_nondeg with
          hres | ⟨hwS, hwx, hwy, _, c, hcS, hcx, hcy, hwc, hNw⟩
        · exact hres
        · have hw_nondeg' : w ∈ S → w ≠ y → w ≠ x → ∃ u ∈ S, u ≠ y ∧ u ≠ x ∧ G.Adj w u :=
            fun a b c => let ⟨u, hu1, hu2, hu3, hu4⟩ := hw_nondeg a c b; ⟨u, hu1, hu3, hu2, hu4⟩
          have hv₀' : ∃ v₀ ∈ S, v₀ ≠ y ∧ v₀ ≠ x ∧ v₀ ≠ w :=
            let ⟨v₀, h1, h2, h3, h4⟩ := hv₀; ⟨v₀, h1, h3, h2, h4⟩
          have hdeg' : ∀ v ∈ S, v ≠ y → v ≠ x → v ≠ w → d ≤ (S.filter (G.Adj v)).card :=
            fun v h1 h2 h3 h4 => hdeg v h1 h3 h2 h4
          rcases step_from_x_aux G IH_sub hy hx hxy.symm h2c hd3 hv₀' hdeg' hw_nondeg' with
            ⟨q, hq_path, hq_len, hq_sub⟩ | ⟨_, _, _, hwy_adj, _⟩
          · exact ⟨q.reverse, hq_path.reverse, by simpa using hq_len, fun z hz => hq_sub z (by simpa using hz)⟩
          · rcases hNw y hy hwy_adj with heq | heq
            · exact absurd heq.symm hxy
            · exact absurd heq.symm hcy

/-- **Erdős–Gallai Longest $(x, y)$-Path with One Low-Degree Vertex**:
if `addEdge G x y hxy` restricted to `S` is $2$-connected and every $v \in S \setminus \{x, y, w\}$
has $S$-degree at least $d \ge 2$, then `G` contains a simple $(x, y)$-path inside `S` of length
at least `d`. -/
theorem exists_xy_path_ge_of_twoConn_one_low
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} {x y w : α} {d : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (h2c : ∀ c ∈ S, SubConn (addEdge G x y hxy) (S.erase c))
    (hd2 : 2 ≤ d)
    (hdeg : ∀ v ∈ S, v ≠ x → v ≠ y → v ≠ w → d ≤ (S.filter (G.Adj v)).card)
    (hnondeg : (d = 2 ∧ 3 ≤ S.card) ∨ ∃ v ∈ S, v ≠ x ∧ v ≠ y ∧ v ≠ w) :
    ∃ q : G.Walk x y, q.IsPath ∧ d ≤ q.length ∧ ∀ z ∈ q.support, z ∈ S := by
  classical
  let G' := addEdge G x y hxy
  have hdeg' : ∀ v ∈ S, v ≠ x → v ≠ y → v ≠ w → d ≤ (S.filter (G'.Adj v)).card := by
    intro v hv hvx hvy hvw
    refine (hdeg v hv hvx hvy hvw).trans (Finset.card_le_card fun u hu => ?_)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, addEdge_adj_iff.mpr (Or.inl (Finset.mem_filter.mp hu).2)⟩
  obtain ⟨q', hq'_path, hq'_len, hq'_sub⟩ :=
    exists_xy_path_ge_of_twoConn_aux S.card G' S x y w d rfl hx hy hxy h2c hd2 hdeg' hnondeg
  obtain ⟨q, hq_path, hq_len, hq_supp⟩ :=
    walk_of_addEdge_isPath_ge_two q' hq'_path (by omega)
  exact ⟨q, hq_path, by omega, fun z hz => hq'_sub z (hq_supp z hz)⟩

/-! ## Section 2: Longest-Path Attachment Bounds, Greedy Paths in H, and H-N₂ Witness -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_at_index {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b), p.IsPath → ∀ {i : ℕ}, i ≤ p.length →
      ∃ (q₁ : G.Walk a (p.getVert i)) (q₂ : G.Walk (p.getVert i) b),
        q₁.IsPath ∧ q₂.IsPath ∧ q₁.length = i ∧ q₂.length = p.length - i ∧
        (∀ z ∈ q₁.support, z ∈ p.support) ∧ (∀ z ∈ q₂.support, z ∈ p.support) ∧
        (∀ z ∈ q₁.support, ∃ j ≤ i, z = p.getVert j) ∧
        (∀ z ∈ q₂.support, ∃ j, i ≤ j ∧ j ≤ p.length ∧ z = p.getVert j)
  | a, _, .nil, _, i, hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      refine ⟨.nil, .nil, Walk.IsPath.nil, Walk.IsPath.nil, rfl, rfl,
        fun z hz => by simpa using hz, fun z hz => by simpa using hz,
        fun z hz => ⟨0, le_rfl, by simpa using hz⟩,
        fun z hz => ⟨0, le_rfl, le_rfl, by simpa using hz⟩⟩
  | a, b, .cons (v := x) hax p', hp, i, hi => by
      cases i with
      | zero =>
        refine ⟨.nil, .cons hax p', Walk.IsPath.nil, hp, rfl, (Nat.sub_zero _).symm,
          fun z hz => by
            have hz' : z = a := List.mem_singleton.mp hz
            rw [hz']
            exact Walk.start_mem_support _,
          fun z hz => hz,
          fun z hz => ⟨0, le_rfl, List.mem_singleton.mp hz⟩,
          fun z hz => by
            obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
            exact ⟨j, Nat.zero_le _, hj, rfl⟩⟩
      | succ i' =>
        have hi' : i' ≤ p'.length := by simp at hi; omega
        have hp' : p'.IsPath := hp.of_cons
        obtain ⟨q₁', q₂, hq₁', hq₂, hlen₁, hlen₂, hsub₁, hsub₂, hidx₁, hidx₂⟩ :=
          walk_split_at_index p' hp' hi'
        have ha_nmem : a ∉ p'.support := by
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hq₁_path : (Walk.cons hax q₁').IsPath := by
          rw [Walk.cons_isPath_iff]
          exact ⟨hq₁', fun ha => ha_nmem (hsub₁ a ha)⟩
        refine ⟨Walk.cons hax q₁', q₂, hq₁_path, hq₂, by simp [hlen₁],
          by simp [hlen₂],
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (hsub₁ z hz'),
          fun z hz => List.mem_cons_of_mem _ (hsub₂ z hz),
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨0, Nat.zero_le _, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := hidx₁ z hz'
              exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩,
          fun z hz => by
            obtain ⟨j, hj1, hj2, rfl⟩ := hidx₂ z hz
            exact ⟨j + 1, Nat.succ_le_succ hj1, by simp [hj2], rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_append_isPath {G : SimpleGraph α} :
    ∀ {x y z : α} (q₁ : G.Walk x y) (q₂ : G.Walk y z),
      q₁.IsPath → q₂.IsPath → (∀ w ∈ q₁.support, w ∈ q₂.support → w = y) →
      (q₁.append q₂).IsPath
  | _, _, _, .nil, q₂, _, hq₂, _ => by simpa using hq₂
  | x, y, _, .cons (v := m) hxm q₁', q₂, hq₁, hq₂, hinter => by
      have hnd := hq₁.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hsub : (q₁'.append q₂).IsPath :=
        walk_append_isPath q₁' q₂ hq₁.of_cons hq₂ fun w hw₁ hw₂ =>
          hinter w (List.mem_cons_of_mem _ hw₁) hw₂
      rw [Walk.cons_append, Walk.cons_isPath_iff]
      refine ⟨hsub, fun hx_app => ?_⟩
      rw [Walk.mem_support_append_iff] at hx_app
      rcases hx_app with hx₁ | hx₂
      · exact hnd.1 hx₁
      · have hxy : x = y := hinter x (Walk.start_mem_support _) hx₂
        exact hnd.1 (hxy ▸ q₁'.end_mem_support)

omit [Fintype α] [DecidableEq α] in
private lemma longestPath_index_ge_pathLen_add_one {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u₁ u₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u₁ u₂} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (hadj : G.Adj u₁ (p.getVert i)) :
    q.length + 1 ≤ i := by
  obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, _⟩ := walk_split_at_index p hp hi
  have htail_path : (Walk.cons hadj q₂).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq₂, fun hm => hq_disj _ q.start_mem_support (hsub₂ _ hm)⟩
  have hfull_path : (q.reverse.append (Walk.cons hadj q₂)).IsPath := by
    refine walk_append_isPath q.reverse (Walk.cons hadj q₂) hq.reverse htail_path ?_
    intro w hw1 hw2
    have hwq : w ∈ q.support := by simpa using hw1
    rw [Walk.support_cons, List.mem_cons] at hw2
    rcases hw2 with rfl | hw2'
    · rfl
    · exact absurd (hsub₂ w hw2') (hq_disj w hwq)
  have hle := hmax u₂ b _ hfull_path
  have hlen_full : (q.reverse.append (Walk.cons hadj q₂)).length = q.length + 1 + (p.length - i) := by
    simp [Walk.length_append, Walk.length_reverse, hlen₂]; omega
  omega

omit [Fintype α] [DecidableEq α] in
private lemma longestPath_index_add_pathLen_add_one_le {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u₁ u₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u₁ u₂} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (hadj : G.Adj u₁ (p.getVert i)) :
    i + q.length + 1 ≤ p.length := by
  have hp_rev : p.reverse.IsPath := hp.reverse
  have hlen_rev : p.reverse.length = L := by simp [hlen]
  have hdisj_rev : ∀ z ∈ q.support, z ∉ p.reverse.support := fun z hz hzp =>
    hq_disj z hz (by simpa using hzp)
  have hget : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [Walk.getVert_reverse]; congr 1; omega
  have hge := longestPath_index_ge_pathLen_add_one hmax hp_rev hlen_rev hq hdisj_rev
    (by simp : p.length - i ≤ p.reverse.length) (hget ▸ hadj)
  omega

omit [Fintype α] [DecidableEq α] in
private lemma longestPath_gap_ge_pathLen_add_two {G : SimpleGraph α} {L : ℕ}
    (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b u₁ u₂ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    {q : G.Walk u₁ u₂} (hq : q.IsPath) (hq_disj : ∀ z ∈ q.support, z ∉ p.support)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ ≤ p.length)
    (h₁ : G.Adj u₁ (p.getVert i₁)) (h₂ : G.Adj u₂ (p.getVert i₂)) :
    i₁ + q.length + 2 ≤ i₂ := by
  have hi₁ : i₁ ≤ p.length := by omega
  obtain ⟨q₁, _, hq₁, _, hlen₁, _, hsub₁, _, hidx₁, _⟩ := walk_split_at_index p hp hi₁
  obtain ⟨_, q₂, _, hq₂, _, hlen₂, _, hsub₂, _, hidx₂⟩ := walk_split_at_index p hp hi₂
  have htail_isPath : (Walk.cons h₂ q₂).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq₂, fun hmem => hq_disj _ q.end_mem_support (hsub₂ _ hmem)⟩
  have hmid_isPath : (q.append (Walk.cons h₂ q₂)).IsPath := by
    refine walk_append_isPath q (Walk.cons h₂ q₂) hq htail_isPath ?_
    intro w hwq hwt
    rw [Walk.support_cons, List.mem_cons] at hwt
    rcases hwt with rfl | hw₂
    · rfl
    · exact False.elim (hq_disj w hwq (hsub₂ w hw₂))
  have hbridge_isPath : (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂))).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hmid_isPath, fun hmem => ?_⟩
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with hp_q | hp_t
    · exact hq_disj _ hp_q (Walk.getVert_mem_support p i₁)
    · rw [Walk.support_cons, List.mem_cons] at hp_t
      rcases hp_t with hp_u2 | hp_q2
      · exact hq_disj _ q.end_mem_support (hp_u2 ▸ Walk.getVert_mem_support p i₁)
      · obtain ⟨j, hj1, hj2, heq⟩ := hidx₂ _ hp_q2
        have h_inj := getVert_inj_of_isPath hp hi₁ hj2 heq
        omega
  have hfull_isPath : (q₁.append (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂)))).IsPath := by
    refine walk_append_isPath q₁ _ hq₁ hbridge_isPath ?_
    intro w hw₁ hwb
    rw [Walk.support_cons, List.mem_cons] at hwb
    rcases hwb with rfl | hwb'
    · rfl
    · rw [Walk.mem_support_append_iff] at hwb'
      rcases hwb' with hwq | hwt
      · exact False.elim (hq_disj w hwq (hsub₁ w hw₁))
      · rw [Walk.support_cons, List.mem_cons] at hwt
        rcases hwt with hwu2 | hw₂
        · exact False.elim (hq_disj w (hwu2 ▸ q.end_mem_support) (hsub₁ w hw₁))
        · obtain ⟨j₁, hj₁, heq₁⟩ := hidx₁ w hw₁
          obtain ⟨j₂, hj₂a, hj₂b, heq₂⟩ := hidx₂ w hw₂
          have heq' : p.getVert j₁ = p.getVert j₂ := heq₁.symm.trans heq₂
          have hj_eq := getVert_inj_of_isPath hp (by omega) hj₂b heq'
          omega
  have hle := hmax a b _ hfull_isPath
  have hlen_full :
      (q₁.append (Walk.cons h₁.symm (q.append (Walk.cons h₂ q₂)))).length =
      i₁ + 1 + q.length + 1 + (p.length - i₂) := by
    simp [Walk.length_append, hlen₁, hlen₂]; omega
  omega

omit [Fintype α] in
private lemma extend_path_avoid_w {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : Finset α} {w : α} {d₀ : ℕ}
    (hdegH : ∀ v ∈ H, v ≠ w → d₀ ≤ (H.filter (G.Adj v)).card) :
    ∀ k ≤ d₀ - 1, ∀ u₁ ∈ H, u₁ ≠ w →
      ∃ v ∈ H, v ≠ w ∧ ∃ q : G.Walk u₁ v, q.IsPath ∧ q.length = k ∧
        ∀ z ∈ q.support, z ∈ H ∧ z ≠ w
  | 0, _, u₁, hu₁, huw => ⟨u₁, hu₁, huw, .nil, Walk.IsPath.nil, rfl, fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ⟨hu₁, huw⟩⟩
  | k + 1, hk, u₁, hu₁, huw => by
      obtain ⟨v, hvH, hvw, q, hq_path, hq_len, hq_sub⟩ :=
        extend_path_avoid_w hdegH k (by omega) u₁ hu₁ huw
      have hdv := hdegH v hvH hvw
      let S_bad : Finset α := insert w (q.support.toFinset.erase v)
      have hS_bad_card : S_bad.card ≤ k + 1 := by
        have hv_mem : v ∈ q.support.toFinset := List.mem_toFinset.mpr q.end_mem_support
        have hlen_supp : q.support.toFinset.card = k + 1 := by
          rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support, hq_len]
        have h_er : (q.support.toFinset.erase v).card = k := by
          rw [Finset.card_erase_of_mem hv_mem, hlen_supp]; omega
        have hc_ins := Finset.card_insert_le w (q.support.toFinset.erase v)
        dsimp only [S_bad]
        omega
      have hdiff_pos : 0 < ((H.filter (G.Adj v)) \ S_bad).card := by
        have h_sdiff := Finset.card_sdiff_add_card_inter (H.filter (G.Adj v)) S_bad
        have h_inter := Finset.card_le_card (Finset.inter_subset_right : (H.filter (G.Adj v)) ∩ S_bad ⊆ S_bad)
        omega
      obtain ⟨v', hv'_mem⟩ := Finset.card_pos.mp hdiff_pos
      have hv'_filt := (Finset.mem_sdiff.mp hv'_mem).1
      have hv'_nbad := (Finset.mem_sdiff.mp hv'_mem).2
      have hv'H := (Finset.mem_filter.mp hv'_filt).1
      have hvv' := (Finset.mem_filter.mp hv'_filt).2
      have hv'w : v' ≠ w := fun heq => hv'_nbad (heq ▸ Finset.mem_insert_self _ _)
      have hv'_nsupp : v' ∉ q.support := by
        intro hm
        by_cases heqv : v' = v
        · exact G.loopless.irrefl v (heqv ▸ hvv')
        · exact hv'_nbad (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heqv, List.mem_toFinset.mpr hm⟩))
      refine ⟨v', hv'H, hv'w, q.concat hvv', hq_path.concat hv'_nsupp hvv', by simp [hq_len], fun z hz => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzq | rfl
      · exact hq_sub z hzq
      · exact ⟨hv'H, hv'w⟩

omit [Fintype α] in
/-- **Greedy Path Extension in `H`**: if `2 ≤ |H|`, `H` is connected, and every `v ∈ H \ {w}`
has `H`-degree at least `d₀ ≥ 1`, then every vertex of `H` starts a simple path inside `H`
of length at least `d₀`. -/
private lemma exists_path_in_H_from_ge {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : Finset α} (hconn : SubConn G H) (hH2 : 2 ≤ H.card)
    {w : α} {d₀ : ℕ} (hd0 : 1 ≤ d₀)
    (hdegH : ∀ v ∈ H, v ≠ w → d₀ ≤ (H.filter (G.Adj v)).card)
    {u : α} (hu : u ∈ H) :
    ∃ v ∈ H, ∃ q : G.Walk u v, q.IsPath ∧ d₀ ≤ q.length ∧ ∀ z ∈ q.support, z ∈ H := by
  classical
  by_cases huw : u = w
  · subst huw
    have hex_y : ∃ y ∈ H, y ≠ u := by
      have hpos : 0 < (H.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
    obtain ⟨y, hyH, hyu⟩ := hex_y
    obtain ⟨q₀, _, hq₀⟩ := subConn_exists_path hconn hu hyH
    cases q₀ with
    | nil => exact absurd rfl hyu
    | @cons _ u₁ _ huu₁ _ =>
        have hu₁H : u₁ ∈ H := hq₀ u₁ (by simp)
        have hu₁u : u₁ ≠ u := huu₁.ne.symm
        obtain ⟨v, hvH, _, q', hq'_path, hq'_len, hq'_sub⟩ :=
          extend_path_avoid_w hdegH (d₀ - 1) le_rfl u₁ hu₁H hu₁u
        have hu_nq' : u ∉ q'.support := fun hm => (hq'_sub u hm).2 rfl
        refine ⟨v, hvH, Walk.cons huu₁ q', ?_, by simp [hq'_len]; omega, fun z hz => ?_⟩
        · rw [Walk.cons_isPath_iff]; exact ⟨hq'_path, hu_nq'⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact hu
          · exact (hq'_sub z hz').1
  · obtain ⟨v, hvH, hvw, q, hq_path, hq_len, hq_sub⟩ :=
      extend_path_avoid_w hdegH (d₀ - 1) le_rfl u hu huw
    have hdv := hdegH v hvH hvw
    let S_bad : Finset α := q.support.toFinset.erase v
    have hS_bad_card : S_bad.card ≤ d₀ - 1 := by
      have hv_mem : v ∈ q.support.toFinset := List.mem_toFinset.mpr q.end_mem_support
      have hlen_supp : q.support.toFinset.card = (d₀ - 1) + 1 := by
        rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support, hq_len]
      rw [Finset.card_erase_of_mem hv_mem, hlen_supp]; omega
    have hdiff_pos : 0 < ((H.filter (G.Adj v)) \ S_bad).card := by
      have h_sdiff := Finset.card_sdiff_add_card_inter (H.filter (G.Adj v)) S_bad
      have h_inter := Finset.card_le_card (Finset.inter_subset_right : (H.filter (G.Adj v)) ∩ S_bad ⊆ S_bad)
      omega
    obtain ⟨v', hv'_mem⟩ := Finset.card_pos.mp hdiff_pos
    have hv'_filt := (Finset.mem_sdiff.mp hv'_mem).1
    have hv'_nbad := (Finset.mem_sdiff.mp hv'_mem).2
    have hv'H := (Finset.mem_filter.mp hv'_filt).1
    have hvv' := (Finset.mem_filter.mp hv'_filt).2
    have hv'_nsupp : v' ∉ q.support := by
      intro hm
      by_cases heqv : v' = v
      · exact G.loopless.irrefl v (heqv ▸ hvv')
      · exact hv'_nbad (Finset.mem_erase.mpr ⟨heqv, List.mem_toFinset.mpr hm⟩)
    refine ⟨v', hv'H, q.concat hvv', hq_path.concat hv'_nsupp hvv', by simp [hq_len]; omega, fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzq | rfl
    · exact (hq_sub z hzq).1
    · exact hv'H

/-- Every attachment vertex `x` of `H = complComp G p w₀` satisfies `|N_H(x)| ≤ σ(G) - 2`. -/
theorem card_attach_H_le_sigma_sub_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (h2conn : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    {x : α} (hx : x ∈ attachSet G p (complComp G p w₀)) :
    ((complComp G p w₀).filter fun w => G.Adj w x).card ≤ secondSmallestDegree G - 2 := by
  obtain ⟨hx_supp, u, hu_comp, hux⟩ := mem_attachSet.mp hx
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_supp
  have hu_nmem := complComp_disjoint_support hu_comp
  have hi0 : 0 < i := by
    by_contra h0
    have hi0' : i = 0 := by omega
    have hux' : G.Adj u a := by rwa [← hi_eq, hi0', Walk.getVert_zero] at hux
    exact longestPath_not_adj_start_of_not_mem hmax hp hlen hu_nmem hux'
  have hiL : i < p.length := by
    by_contra hL
    have hiL' : i = p.length := by omega
    have hux' : G.Adj u b := by rwa [← hi_eq, hiL', Walk.getVert_length] at hux
    exact longestPath_not_adj_end_of_not_mem hmax hp hlen hu_nmem hux'
  have hcard := card_comp_neighbors_of_attach_le_sigma_sub_two G h hσ h2conn hmax hp hlen
    (by omega) hw₀ hi0 hiL ⟨u, hu_comp, hi_eq ▸ hux⟩
  rw [hi_eq] at hcard
  omega

/-- Every attachment vertex `x` has a distance-2 neighbor inside `H`. -/
private lemma exists_H_dist_two_of_attach [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {H : Finset α} (hH2 : 2 ≤ H.card) (hconn : SubConn G H)
    {w_low : α} {σ : ℕ}
    (hdegH : ∀ v ∈ H, v ≠ w_low → σ - 2 ≤ (H.filter (G.Adj v)).card)
    {x : α} (hx_nH : x ∉ H) (hHx_ne : (H.filter (G.Adj x)).Nonempty)
    (hHx_le : (H.filter (G.Adj x)).card ≤ σ - 2) :
    1 ≤ (posEvenDist G x ∩ H).card := by
  classical
  let Hx := H.filter (G.Adj x)
  by_cases hex : ∃ u ∈ Hx, u ≠ w_low
  · obtain ⟨u, huHx, hu_ne⟩ := hex
    have huH : u ∈ H := (Finset.mem_filter.mp huHx).1
    have hxu : G.Adj x u := (Finset.mem_filter.mp huHx).2
    have hdu := hdegH u huH hu_ne
    have hu_nmem : u ∉ H.filter (G.Adj u) := fun hm =>
      G.loopless.irrefl u (Finset.mem_filter.mp hm).2
    have hc_ins : σ - 1 ≤ (insert u (H.filter (G.Adj u))).card := by
      rw [Finset.card_insert_of_notMem hu_nmem]; omega
    have hdiff_pos : 0 < ((insert u (H.filter (G.Adj u))) \ Hx).card := by
      have h1 := Finset.card_sdiff_add_card_inter (insert u (H.filter (G.Adj u))) Hx
      rw [Finset.card_insert_of_notMem hu_nmem] at h1
      have h2 := Finset.card_le_card (Finset.inter_subset_right : (insert u (H.filter (G.Adj u)) ∩ Hx) ⊆ Hx)
      dsimp only [Hx] at h1 h2 ⊢
      omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hdiff_pos
    have hz_ins := (Finset.mem_sdiff.mp hz_mem).1
    have hz_nHx := (Finset.mem_sdiff.mp hz_mem).2
    have hzu : z ≠ u := fun heq => hz_nHx (heq ▸ huHx)
    have hz_filt := (Finset.mem_insert.mp hz_ins).resolve_left hzu
    have hzH := (Finset.mem_filter.mp hz_filt).1
    have huz := (Finset.mem_filter.mp hz_filt).2
    have hzx : z ≠ x := fun heq => hx_nH (heq ▸ hzH)
    have hnxz : ¬ G.Adj x z := fun hadj => hz_nHx (Finset.mem_filter.mpr ⟨hzH, hadj⟩)
    have hzN2 : z ∈ secondNeighbors G x := mem_secondNeighbors.mpr ⟨hzx, hnxz, u, hxu, huz⟩
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨secondNeighbors_subset_posEvenDist h x hzN2, hzH⟩⟩
  · push Not at hex
    obtain ⟨u, huHx⟩ := hHx_ne
    have huw : u = w_low := hex u huHx
    have huH : u ∈ H := (Finset.mem_filter.mp huHx).1
    have hxu : G.Adj x u := (Finset.mem_filter.mp huHx).2
    have h_er_pos : 0 < (H.erase u).card := by rw [Finset.card_erase_of_mem huH]; omega
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp h_er_pos
    have hyu : y ≠ u := (Finset.mem_erase.mp hy_er).1
    have hyH : y ∈ H := (Finset.mem_erase.mp hy_er).2
    obtain ⟨q, _, hq⟩ := subConn_exists_path hconn huH hyH
    cases q with
    | nil => exact absurd rfl hyu
    | @cons _ z _ huz _ =>
        have hzH : z ∈ H := hq z (by simp)
        have hzu : z ≠ u := huz.ne.symm
        have hz_nHx : z ∉ Hx := fun hm => hzu ((hex z hm).trans huw.symm)
        have hzx : z ≠ x := fun heq => hx_nH (heq ▸ hzH)
        have hnxz : ¬ G.Adj x z := fun hadj => hz_nHx (Finset.mem_filter.mpr ⟨hzH, hadj⟩)
        have hzN2 : z ∈ secondNeighbors G x := mem_secondNeighbors.mpr ⟨hzx, hnxz, u, hxu, huz⟩
        exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨secondNeighbors_subset_posEvenDist h x hzN2, hzH⟩⟩

/-! ## Section 3: Separator-Parity Upper Bounds for 2-Attachment Components -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_sep_pair_bound {G : SimpleGraph α} (h : G.Connected) {H : Finset α} {a₁ a₂ : α}
    (hsep : ∀ u ∈ H, ∀ v ∉ H, G.Adj u v → v = a₁ ∨ v = a₂) :
    ∀ {u v : α} (q : G.Walk u v), u ∈ H → v ∉ H →
      min (G.dist u a₁ + G.dist a₁ v) (G.dist u a₂ + G.dist a₂ v) ≤ q.length
  | _, _, .nil, hu, hv => absurd hu hv
  | u, v, .cons (v := m) hum q₀, hu, hv => by
      by_cases hm : m ∈ H
      · have ih := walk_sep_pair_bound h hsep q₀ hm hv
        have htri1 : G.dist u a₁ ≤ 1 + G.dist m a₁ := by
          have := SimpleGraph.dist_le (Walk.cons hum .nil)
          calc G.dist u a₁ ≤ G.dist u m + G.dist m a₁ := h.dist_triangle
            _ ≤ 1 + G.dist m a₁ := by simp at this; omega
        have htri2 : G.dist u a₂ ≤ 1 + G.dist m a₂ := by
          have := SimpleGraph.dist_le (Walk.cons hum .nil)
          calc G.dist u a₂ ≤ G.dist u m + G.dist m a₂ := h.dist_triangle
            _ ≤ 1 + G.dist m a₂ := by simp at this; omega
        simp only [Walk.length_cons]
        omega
      · rcases hsep u hu m hm hum with hma₁ | hma₂
        · have h1 : G.dist u a₁ ≤ 1 := by
            simpa [hma₁] using SimpleGraph.dist_le (Walk.cons hum .nil)
          have h2 : G.dist a₁ v ≤ q₀.length := by
            simpa [hma₁] using SimpleGraph.dist_le q₀
          simp only [Walk.length_cons]
          exact le_trans (min_le_left _ _) (by omega)
        · have h1 : G.dist u a₂ ≤ 1 := by
            simpa [hma₂] using SimpleGraph.dist_le (Walk.cons hum .nil)
          have h2 : G.dist a₂ v ≤ q₀.length := by
            simpa [hma₂] using SimpleGraph.dist_le q₀
          simp only [Walk.length_cons]
          exact le_trans (min_le_right _ _) (by omega)

omit [Fintype α] [DecidableEq α] in
private lemma dist_sep_pair {G : SimpleGraph α} (h : G.Connected)
    {H : Finset α} {a₁ a₂ : α}
    (hsep : ∀ u ∈ H, ∀ v ∉ H, G.Adj u v → v = a₁ ∨ v = a₂)
    {u v : α} (hu : u ∈ H) (hvH : v ∉ H) :
    G.dist u v = min (G.dist u a₁ + G.dist a₁ v) (G.dist u a₂ + G.dist a₂ v) := by
  have hle : G.dist u v ≤ min (G.dist u a₁ + G.dist a₁ v) (G.dist u a₂ + G.dist a₂ v) :=
    le_min h.dist_triangle h.dist_triangle
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u v
  have hge := walk_sep_pair_bound h hsep q hu hvH
  omega

omit [Fintype α] [DecidableEq α] in
private lemma dist_getVert_pred_of_shortest {G : SimpleGraph α}
    {a v : α} {q : G.Walk a v} (hq : q.length = G.dist a v) (hpos : 1 ≤ q.length) :
    G.dist a (q.getVert (q.length - 1)) = q.length - 1 ∧ G.Adj (q.getVert (q.length - 1)) v := by
  have hlen1 : q.length - 1 < q.length := by omega
  have hadj : G.Adj (q.getVert (q.length - 1)) v := by
    have hstep := q.adj_getVert_succ hlen1
    have hsucc : q.length - 1 + 1 = q.length := by omega
    rwa [hsucc, Walk.getVert_length] at hstep
  exact ⟨dist_getVert_of_shortest hq (by omega), hadj⟩

/-- **Subcase A Upper Bound**: if `a₁, a₂` share a common neighbor `u ∈ H`,
then `|(H ∪ {a₁, a₂})ᶜ| ≤ 3σ(G) - 4`. -/
private lemma card_W_le_of_common_attach [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    {H : Finset α} {a₁ a₂ u : α}
    (ha₁₂ : a₁ ≠ a₂) (ha₁H : a₁ ∉ H) (ha₂H : a₂ ∉ H)
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    (huH : u ∈ H) (hua₁ : G.Adj u a₁) (hua₂ : G.Adj u a₂)
    (hE1_H : 1 ≤ (posEvenDist G a₁ ∩ H).card)
    (hE2_H : 1 ≤ (posEvenDist G a₂ ∩ H).card) :
    (Finset.univ \ (H ∪ {a₁, a₂})).card ≤ 3 * secondSmallestDegree G - 4 := by
  classical
  let W : Finset α := Finset.univ \ (H ∪ {a₁, a₂})
  have hdu1 : G.dist u a₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hua₁
  have hdu2 : G.dist u a₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hua₂
  have hdist_u : ∀ v ∈ W, G.dist u v = 1 + min (G.dist a₁ v) (G.dist a₂ v) := by
    intro v hv
    have hv_not : v ∉ H ∪ {a₁, a₂} := (Finset.mem_sdiff.mp hv).2
    have hvH : v ∉ H := fun hm => hv_not (Finset.mem_union_left _ hm)
    rw [dist_sep_pair h hsep huH hvH, hdu1, hdu2]
    omega
  have hW_disj_H : Disjoint W H := Finset.disjoint_left.mpr fun v hv hvH =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvH)
  have hW_ne1 : ∀ v ∈ W, v ≠ a₁ := fun v hv heq =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (by simp [heq]))
  have hW_ne2 : ∀ v ∈ W, v ≠ a₂ := fun v hv heq =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (by simp [heq]))
  have hW_sub : W ⊆ (posEvenDist G u ∩ W) ∪ (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₂ ∩ W) := by
    intro v hv
    by_cases h1 : Even (G.dist a₁ v)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne1 v hv, h1⟩, hv⟩))
    · by_cases h2 : Even (G.dist a₂ v)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne2 v hv, h2⟩, hv⟩)
      · have hdu : Even (G.dist u v) := by
          rw [hdist_u v hv]
          rcases le_total (G.dist a₁ v) (G.dist a₂ v) with hle | hle
          · rw [min_eq_left hle, add_comm 1, Nat.even_add_one]; exact h1
          · rw [min_eq_right hle, add_comm 1, Nat.even_add_one]; exact h2
        have hvu : v ≠ u := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ huH)
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩))
  let σ := secondSmallestDegree G
  have hσ4' : 4 ≤ σ := hσ4
  have hEu_le : (posEvenDist G u ∩ W).card ≤ σ :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_posEvenDist_le_sigma G hσ u)
  have hE1_le : (posEvenDist G a₁ ∩ W).card ≤ σ - 1 := by
    have hdisj : Disjoint (posEvenDist G a₁ ∩ W) (posEvenDist G a₁ ∩ H) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 =>
        Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
    have hsub : (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₁ ∩ H) ⊆ posEvenDist G a₁ :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ a₁)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hE2_le : (posEvenDist G a₂ ∩ W).card ≤ σ - 1 := by
    have hdisj : Disjoint (posEvenDist G a₂ ∩ W) (posEvenDist G a₂ ∩ H) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 =>
        Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
    have hsub : (posEvenDist G a₂ ∩ W) ∪ (posEvenDist G a₂ ∩ H) ⊆ posEvenDist G a₂ :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ a₂)
    rw [Finset.card_union_of_disjoint hdisj] at hc
    omega
  by_cases ha₁₂_adj : G.Adj a₁ a₂
  · let W₁ := W.filter fun v => Even (G.dist a₁ v) ∧ G.dist a₂ v = G.dist a₁ v + 1
    let W₂ := W.filter fun v => Even (G.dist a₂ v) ∧ G.dist a₁ v = G.dist a₂ v + 1
    by_cases hW1 : W₁.Nonempty
    · by_cases hW2 : W₂.Nonempty
      · -- Both W₁ and W₂ nonempty: construct p₁ ∈ E_u ∩ E_a2 ∩ W and p₂ ∈ E_u ∩ E_a1 ∩ W
        obtain ⟨v₁, hv₁⟩ := hW1
        have hv₁W : v₁ ∈ W := (Finset.mem_filter.mp hv₁).1
        have hv₁_ev := (Finset.mem_filter.mp hv₁).2.1
        have hv₁_eq := (Finset.mem_filter.mp hv₁).2.2
        have hv₁_pos : 1 ≤ G.dist a₁ v₁ := h.pos_dist_of_ne (hW_ne1 v₁ hv₁W).symm
        have hv₁_ge2 : 2 ≤ G.dist a₁ v₁ := by
          obtain ⟨k, hk⟩ := hv₁_ev
          omega
        obtain ⟨q₁, hq₁_len⟩ := h.exists_walk_length_eq_dist a₁ v₁
        obtain ⟨hd_p₁, hp₁_adj⟩ := dist_getVert_pred_of_shortest hq₁_len (by omega)
        let p₁ := q₁.getVert (q₁.length - 1)
        have hp₁_d1 : G.dist a₁ p₁ = G.dist a₁ v₁ - 1 := by rw [hd_p₁, hq₁_len]
        have hp₁_d2 : G.dist a₂ p₁ = G.dist a₁ v₁ := by
          have hle1 : G.dist a₂ p₁ ≤ G.dist a₁ v₁ := by
            calc G.dist a₂ p₁ ≤ G.dist a₂ a₁ + G.dist a₁ p₁ := h.dist_triangle
              _ = 1 + (G.dist a₁ v₁ - 1) := by
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁₂_adj.symm, hp₁_d1]
              _ = G.dist a₁ v₁ := by omega
          have hge1 : G.dist a₁ v₁ ≤ G.dist a₂ p₁ := by
            have htri : G.dist a₂ v₁ ≤ G.dist a₂ p₁ + G.dist p₁ v₁ := h.dist_triangle
            rw [hv₁_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hp₁_adj] at htri
            omega
          omega
        have hp₁_ne1 : p₁ ≠ a₁ := fun heq => by
          rw [heq, SimpleGraph.dist_self] at hp₁_d1; omega
        have hp₁_ne2 : p₁ ≠ a₂ := fun heq => by
          rw [heq, SimpleGraph.dist_self] at hp₁_d2; omega
        have hp₁_nH : p₁ ∉ H := fun hp₁H => by
          have hv₁_not := (Finset.mem_sdiff.mp hv₁W).2
          rcases hsep p₁ hp₁H v₁ (fun hm => hv₁_not (Finset.mem_union_left _ hm)) hp₁_adj with rfl | rfl
          · exact hv₁_not (Finset.mem_union_right _ (by simp))
          · exact hv₁_not (Finset.mem_union_right _ (by simp))
        have hp₁W : p₁ ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp₁_nH, hp₁_ne1, hp₁_ne2⟩⟩
        have hp₁_Eu : p₁ ∈ posEvenDist G u ∩ W := by
          refine Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨?_, ?_⟩, hp₁W⟩
          · exact fun heq => hp₁_nH (heq ▸ huH)
          · rw [hdist_u p₁ hp₁W, hp₁_d1, hp₁_d2, min_eq_left (by omega)]
            have : 1 + (G.dist a₁ v₁ - 1) = G.dist a₁ v₁ := by omega
            rwa [this]
        have hp₁_E2 : p₁ ∈ posEvenDist G a₂ ∩ W :=
          Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hp₁_ne2, hp₁_d2 ▸ hv₁_ev⟩, hp₁W⟩
        -- Symmetrically for v₂ ∈ W₂
        obtain ⟨v₂, hv₂⟩ := hW2
        have hv₂W : v₂ ∈ W := (Finset.mem_filter.mp hv₂).1
        have hv₂_ev := (Finset.mem_filter.mp hv₂).2.1
        have hv₂_eq := (Finset.mem_filter.mp hv₂).2.2
        have hv₂_pos : 1 ≤ G.dist a₂ v₂ := h.pos_dist_of_ne (hW_ne2 v₂ hv₂W).symm
        have hv₂_ge2 : 2 ≤ G.dist a₂ v₂ := by
          obtain ⟨k, hk⟩ := hv₂_ev
          omega
        obtain ⟨q₂, hq₂_len⟩ := h.exists_walk_length_eq_dist a₂ v₂
        obtain ⟨hd_p₂, hp₂_adj⟩ := dist_getVert_pred_of_shortest hq₂_len (by omega)
        let p₂ := q₂.getVert (q₂.length - 1)
        have hp₂_d2 : G.dist a₂ p₂ = G.dist a₂ v₂ - 1 := by rw [hd_p₂, hq₂_len]
        have hp₂_d1 : G.dist a₁ p₂ = G.dist a₂ v₂ := by
          have hle1 : G.dist a₁ p₂ ≤ G.dist a₂ v₂ := by
            calc G.dist a₁ p₂ ≤ G.dist a₁ a₂ + G.dist a₂ p₂ := h.dist_triangle
              _ = 1 + (G.dist a₂ v₂ - 1) := by
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁₂_adj, hp₂_d2]
              _ = G.dist a₂ v₂ := by omega
          have hge1 : G.dist a₂ v₂ ≤ G.dist a₁ p₂ := by
            have htri : G.dist a₁ v₂ ≤ G.dist a₁ p₂ + G.dist p₂ v₂ := h.dist_triangle
            rw [hv₂_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hp₂_adj] at htri
            omega
          omega
        have hp₂_ne1 : p₂ ≠ a₁ := fun heq => by
          rw [heq, SimpleGraph.dist_self] at hp₂_d1; omega
        have hp₂_ne2 : p₂ ≠ a₂ := fun heq => by
          rw [heq, SimpleGraph.dist_self] at hp₂_d2; omega
        have hp₂_nH : p₂ ∉ H := fun hp₂H => by
          have hv₂_not := (Finset.mem_sdiff.mp hv₂W).2
          rcases hsep p₂ hp₂H v₂ (fun hm => hv₂_not (Finset.mem_union_left _ hm)) hp₂_adj with rfl | rfl
          · exact hv₂_not (Finset.mem_union_right _ (by simp))
          · exact hv₂_not (Finset.mem_union_right _ (by simp))
        have hp₂W : p₂ ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp₂_nH, hp₂_ne1, hp₂_ne2⟩⟩
        have hp₂_Eu : p₂ ∈ posEvenDist G u ∩ W := by
          refine Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨?_, ?_⟩, hp₂W⟩
          · exact fun heq => hp₂_nH (heq ▸ huH)
          · rw [hdist_u p₂ hp₂W, hp₂_d1, hp₂_d2, min_eq_right (by omega)]
            have : 1 + (G.dist a₂ v₂ - 1) = G.dist a₂ v₂ := by omega
            rwa [this]
        have hp₂_E1 : p₂ ∈ posEvenDist G a₁ ∩ W :=
          Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hp₂_ne1, hp₂_d1 ▸ hv₂_ev⟩, hp₂W⟩
        -- Count using inclusion-exclusion
        have hu1 := Finset.card_union_add_card_inter (posEvenDist G u ∩ W) (posEvenDist G a₂ ∩ W)
        have hi1 : 1 ≤ ((posEvenDist G u ∩ W) ∩ (posEvenDist G a₂ ∩ W)).card :=
          Finset.card_pos.mpr ⟨p₁, Finset.mem_inter.mpr ⟨hp₁_Eu, hp₁_E2⟩⟩
        have hu2 := Finset.card_union_add_card_inter
          ((posEvenDist G u ∩ W) ∪ (posEvenDist G a₂ ∩ W)) (posEvenDist G a₁ ∩ W)
        have hi2 : 1 ≤ (((posEvenDist G u ∩ W) ∪ (posEvenDist G a₂ ∩ W)) ∩
            (posEvenDist G a₁ ∩ W)).card :=
          Finset.card_pos.mpr ⟨p₂, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hp₂_Eu, hp₂_E1⟩⟩
        have hW_sub' : W ⊆ ((posEvenDist G u ∩ W) ∪ (posEvenDist G a₂ ∩ W)) ∪ (posEvenDist G a₁ ∩ W) := by
          intro v hv
          have hm := hW_sub hv
          simp only [Finset.mem_union] at hm ⊢
          tauto
        have hcW := Finset.card_le_card hW_sub'
        dsimp only [W, σ] at hcW hu1 hu2 hi1 hi2 hEu_le hE1_le hE2_le hσ4'
        omega
      · -- W₂ = ∅: W ⊆ (posEvenDist G u ∩ W) ∪ (posEvenDist G a₁ ∩ W)
        have hW_sub2 : W ⊆ (posEvenDist G u ∩ W) ∪ (posEvenDist G a₁ ∩ W) := by
          intro v hv
          by_cases h1 : Even (G.dist a₁ v)
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne1 v hv, h1⟩, hv⟩)
          · have h_not_even_min : ¬ Even (min (G.dist a₁ v) (G.dist a₂ v)) := by
              rcases le_total (G.dist a₁ v) (G.dist a₂ v) with hle | hle
              · rw [min_eq_left hle]; exact h1
              · rw [min_eq_right hle]
                intro h2
                have hdiff : G.dist a₁ v ≤ G.dist a₂ v + 1 := by
                  have := h.dist_triangle (u := a₁) (v := a₂) (w := v)
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁₂_adj] at this
                  omega
                have hne : G.dist a₁ v ≠ G.dist a₂ v := by
                  intro heq
                  exact h1 (heq ▸ h2)
                have hgt : G.dist a₁ v = G.dist a₂ v + 1 := by omega
                exact hW2 ⟨v, Finset.mem_filter.mpr ⟨hv, h2, hgt⟩⟩
            have hdu : Even (G.dist u v) := by
              rw [hdist_u v hv, add_comm 1, Nat.even_add_one]
              exact h_not_even_min
            have hvu : v ≠ u := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ huH)
            exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩)
        have hc := (Finset.card_le_card hW_sub2).trans (Finset.card_union_le _ _)
        dsimp only [W, σ] at hc hEu_le hE1_le hσ4'
        omega
    · -- W₁ = ∅: W ⊆ (posEvenDist G u ∩ W) ∪ (posEvenDist G a₂ ∩ W)
      have hW_sub1 : W ⊆ (posEvenDist G u ∩ W) ∪ (posEvenDist G a₂ ∩ W) := by
        intro v hv
        by_cases h2 : Even (G.dist a₂ v)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne2 v hv, h2⟩, hv⟩)
        · have h_not_even_min : ¬ Even (min (G.dist a₁ v) (G.dist a₂ v)) := by
            rcases le_total (G.dist a₂ v) (G.dist a₁ v) with hle | hle
            · rw [min_eq_right hle]; exact h2
            · rw [min_eq_left hle]
              intro h1
              have hdiff : G.dist a₂ v ≤ G.dist a₁ v + 1 := by
                have := h.dist_triangle (u := a₂) (v := a₁) (w := v)
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁₂_adj.symm] at this
                omega
              have hne : G.dist a₂ v ≠ G.dist a₁ v := by
                intro heq
                exact h2 (heq ▸ h1)
              have hgt : G.dist a₂ v = G.dist a₁ v + 1 := by omega
              exact hW1 ⟨v, Finset.mem_filter.mpr ⟨hv, h1, hgt⟩⟩
          have hdu : Even (G.dist u v) := by
            rw [hdist_u v hv, add_comm 1, Nat.even_add_one]
            exact h_not_even_min
          have hvu : v ≠ u := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ huH)
          exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩)
      have hc := (Finset.card_le_card hW_sub1).trans (Finset.card_union_le _ _)
      dsimp only [W, σ] at hc hEu_le hE2_le hσ4'
      omega
  · -- ¬ G.Adj a₁ a₂: a₂ ∈ E⁺(a₁) \ (W ∪ H), a₁ ∈ E⁺(a₂) \ (W ∪ H)
    have ha₂_E1 : a₂ ∈ posEvenDist G a₁ := by
      refine secondNeighbors_subset_posEvenDist h a₁
        (mem_secondNeighbors.mpr ⟨ha₁₂.symm, ha₁₂_adj, u, hua₁.symm, hua₂⟩)
    have ha₁_E2 : a₁ ∈ posEvenDist G a₂ := by
      refine secondNeighbors_subset_posEvenDist h a₂
        (mem_secondNeighbors.mpr ⟨ha₁₂, fun hadj => ha₁₂_adj hadj.symm, u, hua₂.symm, hua₁⟩)
    have ha₂_nWH : a₂ ∉ W ∪ H := by
      intro hm
      rcases Finset.mem_union.mp hm with hW | hH
      · exact hW_ne2 a₂ hW rfl
      · exact ha₂H hH
    have ha₁_nWH : a₁ ∉ W ∪ H := by
      intro hm
      rcases Finset.mem_union.mp hm with hW | hH
      · exact hW_ne1 a₁ hW rfl
      · exact ha₁H hH
    have hE1_le2 : (posEvenDist G a₁ ∩ W).card ≤ σ - 2 := by
      have hdisj : Disjoint (posEvenDist G a₁ ∩ W) (posEvenDist G a₁ ∩ H) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 =>
          Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
      have ha₂_nU : a₂ ∉ (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₁ ∩ H) := fun hm =>
        ha₂_nWH (by rcases Finset.mem_union.mp hm with h1 | h2
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
      have hsub : insert a₂ ((posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₁ ∩ H)) ⊆ posEvenDist G a₁ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ha₂_E1
        · rcases Finset.mem_union.mp hv' with h1 | h2
          · exact (Finset.mem_inter.mp h1).1
          · exact (Finset.mem_inter.mp h2).1
      have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ a₁)
      rw [Finset.card_insert_of_notMem ha₂_nU, Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hE2_le2 : (posEvenDist G a₂ ∩ W).card ≤ σ - 2 := by
      have hdisj : Disjoint (posEvenDist G a₂ ∩ W) (posEvenDist G a₂ ∩ H) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 =>
          Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
      have ha₁_nU : a₁ ∉ (posEvenDist G a₂ ∩ W) ∪ (posEvenDist G a₂ ∩ H) := fun hm =>
        ha₁_nWH (by rcases Finset.mem_union.mp hm with h1 | h2
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
      have hsub : insert a₁ ((posEvenDist G a₂ ∩ W) ∪ (posEvenDist G a₂ ∩ H)) ⊆ posEvenDist G a₂ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ha₁_E2
        · rcases Finset.mem_union.mp hv' with h1 | h2
          · exact (Finset.mem_inter.mp h1).1
          · exact (Finset.mem_inter.mp h2).1
      have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ a₂)
      rw [Finset.card_insert_of_notMem ha₁_nU, Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hc := (Finset.card_le_card hW_sub).trans
      ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
    dsimp only [W, σ] at hc hEu_le hE1_le2 hE2_le2 hσ4'
    omega

-- Subcase B helpers: induced distance in H, minimality, and odd-min-dist union cover
omit [Fintype α] [DecidableEq α] in
private lemma walk_induce_to_G {G : SimpleGraph α} {H : Finset α} :
    ∀ {u v : {x : α // x ∈ H}} (q' : (G.induce {x : α | x ∈ H}).Walk u v),
      ∃ q : G.Walk u.1 v.1, q.length = q'.length ∧ ∀ z ∈ q.support, z ∈ H
  | u, _, .nil => ⟨.nil, rfl, fun z hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ u.2⟩
  | u, _, .cons (v := m) h q₀ => by
      obtain ⟨q₀', hlen, hsub⟩ := walk_induce_to_G q₀
      have hadj : G.Adj u.1 m.1 := h
      exact ⟨.cons hadj q₀', by simp only [Walk.length_cons, hlen], fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact u.2
        · exact hsub z hz'⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_G_to_induce {G : SimpleGraph α} {H : Finset α} :
    ∀ {u v : α} (q : G.Walk u v) (hu : u ∈ H) (hv : v ∈ H),
      (∀ z ∈ q.support, z ∈ H) →
      ∃ q' : (G.induce {x : α | x ∈ H}).Walk ⟨u, hu⟩ ⟨v, hv⟩, q'.length = q.length
  | _, _, .nil, _, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons h q₀, hu, hv, hsub => by
      rename_i m
      have hm : m ∈ H := hsub m (by simp)
      obtain ⟨q₀', hlen⟩ := walk_G_to_induce q₀ hm hv (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
      exact ⟨.cons (show (G.induce {x : α | x ∈ H}).Adj ⟨_, hu⟩ ⟨m, hm⟩ from h) q₀', by simp [hlen]⟩

omit [Fintype α] [DecidableEq α] in
private lemma subConn_induce_connected {G : SimpleGraph α} {H : Finset α}
    (hconn : SubConn G H) (hH_ne : H.Nonempty) :
    (G.induce {x : α | x ∈ H}).Connected := by
  have : Nonempty {x : α // x ∈ H} := ⟨⟨hH_ne.choose, hH_ne.choose_spec⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨q, hq⟩ := hconn u.1 u.2 v.1 v.2
  obtain ⟨q', _⟩ := walk_G_to_induce q u.2 v.2 hq
  exact ⟨q'⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_first_exit_split {G : SimpleGraph α} {H : Finset α} :
    ∀ {u v : α} (q : G.Walk u v), u ∈ H → v ∉ H →
      ∃ (p_last z : α) (q_H : G.Walk u p_last) (q_rest : G.Walk z v),
        p_last ∈ H ∧ z ∉ H ∧ G.Adj p_last z ∧
        (∀ t ∈ q_H.support, t ∈ H) ∧
        (∀ t ∈ q_rest.support, t ∈ q.support) ∧
        q_H.length + 1 + q_rest.length = q.length
  | u, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := m) hum q₀, hu, hv => by
      by_cases hm : m ∈ H
      · obtain ⟨p_last, z, q_H, q_rest, hpH, hzH, hpz, hsub, hrest, hlen⟩ :=
          walk_first_exit_split q₀ hm hv
        refine ⟨p_last, z, .cons hum q_H, q_rest, hpH, hzH, hpz, fun t ht => ?_,
          fun t ht => List.mem_cons_of_mem _ (hrest t ht), by simp; omega⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hu
        · exact hsub t ht'
      · exact ⟨u, m, .nil, q₀, hu, hm, hum, fun t ht => by
          simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ hu,
          fun t ht => List.mem_cons_of_mem _ ht, by simp [add_comm]⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_split_at_not_mem {G : SimpleGraph α} {H : Finset α} :
    ∀ {u v : α} (q : G.Walk u v), u ∈ H → (∃ t ∈ q.support, t ∉ H) →
      ∃ (p_last w : α) (q₁ : G.Walk u p_last) (q₂ : G.Walk w v),
        p_last ∈ H ∧ w ∉ H ∧ G.Adj p_last w ∧
        q₁.length + 1 + q₂.length = q.length
  | _, _, .nil, hu, ⟨t, ht, htH⟩ => by
      simp only [Walk.support_nil, List.mem_singleton] at ht
      exact absurd (ht ▸ hu) htH
  | u, _, .cons hum q₀, hu, hnot => by
      rename_i m
      by_cases hm : m ∈ H
      · have hnot₀ : ∃ t ∈ q₀.support, t ∉ H := by
          obtain ⟨t, ht, htH⟩ := hnot
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact absurd hu htH
          · exact ⟨t, ht', htH⟩
        obtain ⟨p_last, w, q₁, q₂, hpH, hwH, hpw, hlen⟩ := walk_split_at_not_mem q₀ hm hnot₀
        exact ⟨p_last, w, .cons hum q₁, q₂, hpH, hwH, hpw, by simp; omega⟩
      · exact ⟨u, m, .nil, q₀, hu, hm, hum, by simp [add_comm]⟩

omit [Fintype α] [DecidableEq α] in
private lemma dist_u_other_attach_ge {G : SimpleGraph α} (h : G.Connected)
    {H : Finset α} {a₁ a₂ : α}
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    {u : α} (hu : u ∈ H) (ha₂H : a₂ ∉ H)
    (d : ℕ)
    (hmin_H : ∀ x (hx : x ∈ H), G.Adj x a₂ →
      d ≤ (G.induce {v : α | v ∈ H}).dist ⟨u, hu⟩ ⟨x, hx⟩) :
    min (1 + G.dist a₁ a₂) (d + 1) ≤ G.dist u a₂ := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u a₂
  obtain ⟨p_last, z, q_H, q_rest, hpH, hzH, hpz, hsub, _, hlen⟩ :=
    walk_first_exit_split q hu ha₂H
  rcases hsep p_last hpH z hzH hpz with hza1 | hza2
  · have h1 : 1 ≤ q_H.length + 1 := by omega
    have h2 : G.dist a₁ a₂ ≤ q_rest.length := by simpa [hza1] using SimpleGraph.dist_le q_rest
    exact le_trans (min_le_left _ _) (by omega)
  · obtain ⟨q_H', hlen'⟩ := walk_G_to_induce q_H hu hpH hsub
    have hdist_H : (G.induce {v : α | v ∈ H}).dist ⟨u, hu⟩ ⟨p_last, hpH⟩ ≤ q_H.length := by
      rw [← hlen']; exact SimpleGraph.dist_le q_H'
    have hd_le := hmin_H p_last hpH (by simpa [hza2] using hpz)
    exact le_trans (min_le_right _ _) (by omega)

omit [Fintype α] [DecidableEq α] in
private lemma dist_attach_to_H_ge {G : SimpleGraph α} (h : G.Connected)
    {H : Finset α} {a₁ a₂ : α} (ha₁H : a₁ ∉ H)
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    {z : α} (hzH : z ∈ H) (d : ℕ)
    (hda : d ≤ G.dist a₁ a₂)
    (hmin_H : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ →
      d ≤ (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨z, hzH⟩) :
    d + 1 ≤ G.dist a₁ z := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist a₁ z
  obtain ⟨p_first, y, q_H, q_pref, hpH, hyH, hpy, hsub, _, hlen⟩ :=
    walk_first_exit_split q.reverse hzH ha₁H
  have hq_rev : q.reverse.length = G.dist a₁ z := by simp [hq]
  rcases hsep p_first hpH y hyH hpy with hya1 | hya2
  · obtain ⟨q_H', hlen'⟩ := walk_G_to_induce q_H hzH hpH hsub
    have h_symm : (G.induce {v : α | v ∈ H}).dist ⟨p_first, hpH⟩ ⟨z, hzH⟩ ≤ q_H.length := by
      rw [SimpleGraph.dist_comm, ← hlen']; exact SimpleGraph.dist_le q_H'
    have hd_le := hmin_H p_first hpH (by simpa [hya1] using hpy)
    omega
  · have ha12 : G.dist a₁ a₂ ≤ q_pref.length := by
      rw [SimpleGraph.dist_comm]
      simpa [hya2] using SimpleGraph.dist_le q_pref
    omega

omit [Fintype α] [DecidableEq α] in
private lemma dist_u1_z_ge {G : SimpleGraph α} (h : G.Connected)
    {H : Finset α} {a₁ a₂ : α} (ha₁H : a₁ ∉ H) (_ha₂H : a₂ ∉ H)
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    {u₁ z : α} (hu₁ : u₁ ∈ H) (hz : z ∈ H) (d : ℕ)
    (hda : d + 1 ≤ G.dist a₁ a₂)
    (hdu1a2 : d + 1 ≤ G.dist u₁ a₂)
    (hmin_H : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ →
      d + 1 ≤ (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨z, hz⟩)
    (hu₁z : d + 1 ≤ (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁⟩ ⟨z, hz⟩) :
    d + 1 ≤ G.dist u₁ z := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist u₁ z
  by_cases h_in : ∀ t ∈ q.support, t ∈ H
  · obtain ⟨q', hlen'⟩ := walk_G_to_induce q hu₁ hz h_in
    have hle : (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁⟩ ⟨z, hz⟩ ≤ q.length := by
      rw [← hlen']; exact SimpleGraph.dist_le q'
    omega
  · push Not at h_in
    obtain ⟨p_last, w, q₁, q₂, hpH, hwH, hpw, hlen⟩ := walk_split_at_not_mem q hu₁ h_in
    rcases hsep p_last hpH w hwH hpw with hwa1 | hwa2
    · have ha1z := dist_attach_to_H_ge h ha₁H hsep hz (d + 1) hda hmin_H
      have hq2_ge : G.dist a₁ z ≤ q₂.length := by simpa [hwa1] using SimpleGraph.dist_le q₂
      omega
    · have h12 : d + 1 ≤ q₁.length + 1 := by
        have : G.dist u₁ a₂ ≤ q₁.length + 1 := by
          calc G.dist u₁ a₂ ≤ G.dist u₁ p_last + G.dist p_last a₂ := h.dist_triangle
            _ ≤ q₁.length + 1 := by
                have hq1 := SimpleGraph.dist_le q₁
                have hp_a2 : G.Adj p_last a₂ := hwa2 ▸ hpw
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp_a2]
                omega
        omega
      have hq2_pos : 1 ≤ q₂.length := by
        cases q₂ with
        | nil => exact absurd hz hwH
        | cons _ _ => simp
      omega

private lemma card_H_union_ge_sigma_of_odd_min_dist [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {H : Finset α} (hconn : SubConn G H)
    {a₁ a₂ u₁ u₂ w_low : α} {d σ : ℕ}
    (ha₁H : a₁ ∉ H) (ha₂H : a₂ ∉ H)
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    (hdisj_att : ∀ u ∈ H, ¬ (G.Adj u a₁ ∧ G.Adj u a₂))
    (hu₁H : u₁ ∈ H) (hu₂H : u₂ ∈ H)
    (hu₁a₁ : G.Adj u₁ a₁) (hu₂a₂ : G.Adj u₂ a₂)
    (hu₂_ne : u₂ ≠ w_low)
    (hdeg_H : ∀ v ∈ H, v ≠ w_low → σ - 1 ≤ (H.filter (G.Adj v)).card)
    (hd1 : 1 ≤ d) (hd_odd : ¬ Even d)
    (hd_eq : (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩ = d)
    (hmin_H : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ → ∀ x₂ (hx₂ : x₂ ∈ H), G.Adj x₂ a₂ →
      d ≤ (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
    (hda : d ≤ G.dist a₁ a₂)
    (hdu1a2 : d + 1 ≤ G.dist u₁ a₂)
    (hdu2a1 : G.dist u₂ a₁ = d + 1) :
    σ ≤ ((posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H).card := by
  classical
  let E_H := (posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H
  have hσ_u2 : σ - 1 ≤ (H.filter (G.Adj u₂)).card := hdeg_H u₂ hu₂H hu₂_ne
  have hu₂_a₁_E : u₂ ∈ posEvenDist G a₁ := by
    refine mem_posEvenDist.mpr ⟨fun heq => ha₁H (heq ▸ hu₂H), ?_⟩
    rw [SimpleGraph.dist_comm, hdu2a1, Nat.even_add_one]
    exact hd_odd
  by_cases hd_eq1 : d = 1
  · have hu₁u₂ : G.Adj u₁ u₂ := by
      have hd1' : (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩ = 1 := hd_eq.trans hd_eq1
      exact show (G.induce {v : α | v ∈ H}).Adj ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩ from
        SimpleGraph.dist_eq_one_iff_adj.mp hd1'
    have hu₁₂ : u₁ ≠ u₂ := hu₁u₂.ne
    have hu₁_E2 : u₁ ∈ posEvenDist G a₂ := by
      have hna : ¬ G.Adj a₂ u₁ := fun hadj => hdisj_att u₁ hu₁H ⟨hu₁a₁, hadj.symm⟩
      exact secondNeighbors_subset_posEvenDist h a₂
        (mem_secondNeighbors.mpr ⟨fun heq => ha₂H (heq ▸ hu₁H), hna, u₂, hu₂a₂.symm, hu₁u₂.symm⟩)
    let T := {u₁, u₂} ∪ ((H.filter (G.Adj u₂)).erase u₁)
    have hT_sub : T ⊆ E_H := by
      intro x hx
      rcases Finset.mem_union.mp hx with hpair | hnbr
      · rcases Finset.mem_insert.mp hpair with rfl | h_u2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hu₁_E2)), hu₁H⟩
        · rw [Finset.mem_singleton.mp h_u2]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hu₂_a₁_E)), hu₂H⟩
      · have hxu₁ : x ≠ u₁ := (Finset.mem_erase.mp hnbr).1
        have hx_filt := (Finset.mem_erase.mp hnbr).2
        have hxH : x ∈ H := (Finset.mem_filter.mp hx_filt).1
        have hu₂x : G.Adj u₂ x := (Finset.mem_filter.mp hx_filt).2
        by_cases hxa₂ : G.Adj x a₂
        · by_cases hxu₁_adj : G.Adj u₁ x
          · have hna₁ : ¬ G.Adj a₁ x := fun hadj => hdisj_att x hxH ⟨hadj.symm, hxa₂⟩
            have hxE1 : x ∈ posEvenDist G a₁ := secondNeighbors_subset_posEvenDist h a₁
              (mem_secondNeighbors.mpr ⟨fun heq => ha₁H (heq ▸ hxH), hna₁, u₁, hu₁a₁.symm, hxu₁_adj⟩)
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hxE1)), hxH⟩
          · have hxEu1 : x ∈ posEvenDist G u₁ := secondNeighbors_subset_posEvenDist h u₁
              (mem_secondNeighbors.mpr ⟨hxu₁, hxu₁_adj, u₂, hu₁u₂, hu₂x⟩)
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
              (Finset.mem_union_right _ hxEu1), hxH⟩
        · have hxE2 : x ∈ posEvenDist G a₂ := secondNeighbors_subset_posEvenDist h a₂
            (mem_secondNeighbors.mpr ⟨fun heq => ha₂H (heq ▸ hxH), fun hadj => hxa₂ hadj.symm,
              u₂, hu₂a₂.symm, hu₂x⟩)
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hxE2)), hxH⟩
    have hdisj_pair : Disjoint ({u₁, u₂} : Finset α) ((H.filter (G.Adj u₂)).erase u₁) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_insert.mp hx1 with rfl | hx2'
      · exact (Finset.mem_erase.mp hx2).1 rfl
      · rw [Finset.mem_singleton.mp hx2'] at hx2
        exact G.loopless.irrefl u₂ (Finset.mem_filter.mp (Finset.mem_erase.mp hx2).2).2
    have hT_card : σ ≤ T.card := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hu₁₂]
      have h_er : (H.filter (G.Adj u₂)).card - 1 ≤ ((H.filter (G.Adj u₂)).erase u₁).card := by
        by_cases hm : u₁ ∈ H.filter (G.Adj u₂)
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    exact hT_card.trans (Finset.card_le_card hT_sub)
  · have hd2 : d ≠ 2 := fun h2 => hd_odd (h2 ▸ ⟨1, rfl⟩)
    have hd3 : 3 ≤ d := by omega
    have hGH_conn : (G.induce {v : α | v ∈ H}).Connected :=
      subConn_induce_connected hconn ⟨u₁, hu₁H⟩
    have hT_sub : insert u₂ (H.filter (G.Adj u₂)) ⊆ E_H := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz_filt
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hu₂_a₁_E)), hu₂H⟩
      · have hzH : z ∈ H := (Finset.mem_filter.mp hz_filt).1
        have hu₂z : G.Adj u₂ z := (Finset.mem_filter.mp hz_filt).2
        by_cases hza₂ : G.Adj z a₂
        · have hGH_le : (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨z, hzH⟩ ≤ d + 1 := by
            calc (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨z, hzH⟩
                ≤ (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩ +
                  (G.induce {v : α | v ∈ H}).dist ⟨u₂, hu₂H⟩ ⟨z, hzH⟩ :=
                    hGH_conn.dist_triangle
              _ = d + 1 := by
                  rw [hd_eq, SimpleGraph.dist_eq_one_iff_adj.mpr
                    (show (G.induce {v : α | v ∈ H}).Adj ⟨u₂, hu₂H⟩ ⟨z, hzH⟩ from hu₂z)]
          have hGH_ge_all : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ →
              d ≤ (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨z, hzH⟩ :=
            fun x₁ hx₁ hx₁a₁ => hmin_H x₁ hx₁ hx₁a₁ z hzH hza₂
          by_cases h_exists_d : ∃ x₁, ∃ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ ∧
              (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨z, hzH⟩ = d
          · obtain ⟨x₁, hx₁H, hx₁a₁, hdx₁⟩ := h_exists_d
            have ha1z_le : G.dist a₁ z ≤ d + 1 := by
              obtain ⟨qH', hqH'⟩ := hGH_conn.exists_walk_length_eq_dist ⟨x₁, hx₁H⟩ ⟨z, hzH⟩
              obtain ⟨qH, hqH_len, _⟩ := walk_induce_to_G qH'
              have := SimpleGraph.dist_le (Walk.cons hx₁a₁.symm qH)
              rw [Walk.length_cons, hqH_len, hqH', hdx₁] at this
              omega
            have ha1z_ge : d + 1 ≤ G.dist a₁ z :=
              dist_attach_to_H_ge h ha₁H hsep hzH d hda (fun x₁' hx₁' hx₁'a₁ => hGH_ge_all x₁' hx₁' hx₁'a₁)
            have ha1z_eq : G.dist a₁ z = d + 1 := by omega
            have hzE1 : z ∈ posEvenDist G a₁ := by
              refine mem_posEvenDist.mpr ⟨fun heq => ha₁H (heq ▸ hzH), ?_⟩
              rw [ha1z_eq, Nat.even_add_one]
              exact hd_odd
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ hzE1)), hzH⟩
          · push Not at h_exists_d
            have hGH_ge_d1 : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ →
                d + 1 ≤ (G.induce {v : α | v ∈ H}).dist ⟨x₁, hx₁⟩ ⟨z, hzH⟩ := by
              intro x₁ hx₁ hx₁a₁
              have h1 := hGH_ge_all x₁ hx₁ hx₁a₁
              have h2 := h_exists_d x₁ hx₁ hx₁a₁
              omega
            by_cases hda_eq : G.dist a₁ a₂ = d
            · have ha1z_le : G.dist a₁ z ≤ d + 1 := by
                have := h.dist_triangle (u := a₁) (v := a₂) (w := z)
                rw [hda_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hza₂.symm] at this
                exact this
              have ha1z_ge : d + 1 ≤ G.dist a₁ z :=
                dist_attach_to_H_ge h ha₁H hsep hzH d hda (fun x₁' hx₁' hx₁'a₁ => hGH_ge_all x₁' hx₁' hx₁'a₁)
              have hzE1 : z ∈ posEvenDist G a₁ := by
                refine mem_posEvenDist.mpr ⟨fun heq => ha₁H (heq ▸ hzH), ?_⟩
                rw [show G.dist a₁ z = d + 1 by omega, Nat.even_add_one]
                exact hd_odd
              exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ hzE1)), hzH⟩
            · have hda_d1 : d + 1 ≤ G.dist a₁ a₂ := by omega
              have hu₁z_H_ge : d + 1 ≤ (G.induce {v : α | v ∈ H}).dist ⟨u₁, hu₁H⟩ ⟨z, hzH⟩ :=
                hGH_ge_d1 u₁ hu₁H hu₁a₁
              have hu₁z_le : G.dist u₁ z ≤ d + 1 := by
                obtain ⟨qH', hqH'⟩ := hGH_conn.exists_walk_length_eq_dist ⟨u₁, hu₁H⟩ ⟨z, hzH⟩
                obtain ⟨qH, hqH_len, _⟩ := walk_induce_to_G qH'
                exact (SimpleGraph.dist_le qH).trans (by rw [hqH_len, hqH']; exact hGH_le)
              have hu₁z_ge : d + 1 ≤ G.dist u₁ z :=
                dist_u1_z_ge h ha₁H ha₂H hsep hu₁H hzH d hda_d1 hdu1a2
                  (fun x₁ hx₁ hx₁a₁ => hGH_ge_d1 x₁ hx₁ hx₁a₁) hu₁z_H_ge
              have hz_ne_u₁ : z ≠ u₁ := by
                intro heq
                rw [heq, SimpleGraph.dist_self] at hu₁z_ge
                omega
              have hzEu1 : z ∈ posEvenDist G u₁ := by
                refine mem_posEvenDist.mpr ⟨hz_ne_u₁, ?_⟩
                rw [show G.dist u₁ z = d + 1 by omega, Nat.even_add_one]
                exact hd_odd
              exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
                (Finset.mem_union_right _ hzEu1), hzH⟩
        · have hzE2 : z ∈ posEvenDist G a₂ := secondNeighbors_subset_posEvenDist h a₂
            (mem_secondNeighbors.mpr ⟨fun heq => ha₂H (heq ▸ hzH), fun hadj => hza₂ hadj.symm,
              u₂, hu₂a₂.symm, hu₂z⟩)
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hzE2)), hzH⟩
    have hu₂_nmem : u₂ ∉ H.filter (G.Adj u₂) := fun hm =>
      G.loopless.irrefl u₂ (Finset.mem_filter.mp hm).2
    have hcard_ins : σ ≤ (insert u₂ (H.filter (G.Adj u₂))).card := by
      rw [Finset.card_insert_of_notMem hu₂_nmem]; omega
    exact hcard_ins.trans (Finset.card_le_card hT_sub)

/-- **Subcase B Upper Bound**: if `N_H(a₁)` and `N_H(a₂)` are disjoint, then
`|(H ∪ {a₁, a₂})ᶜ| ≤ 3σ(G) - 2`. -/
private lemma card_W_le_of_disjoint_attach [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ2 : 2 ≤ secondSmallestDegree G)
    {H : Finset α} (hconn : SubConn G H)
    {a₁ a₂ w_low : α} (_ha₁₂ : a₁ ≠ a₂) (ha₁H : a₁ ∉ H) (ha₂H : a₂ ∉ H)
    (hsep : ∀ x ∈ H, ∀ y ∉ H, G.Adj x y → y = a₁ ∨ y = a₂)
    (hdisj_att : ∀ u ∈ H, ¬ (G.Adj u a₁ ∧ G.Adj u a₂))
    (hH1_ne : (H.filter (G.Adj a₁)).Nonempty)
    (hH2_ne : (H.filter (G.Adj a₂)).Nonempty)
    (hdeg_H : ∀ v ∈ H, v ≠ w_low → secondSmallestDegree G - 1 ≤ (H.filter (G.Adj v)).card)
    (hE1_H : 1 ≤ (posEvenDist G a₁ ∩ H).card)
    (hE2_H : 1 ≤ (posEvenDist G a₂ ∩ H).card) :
    (Finset.univ \ (H ∪ {a₁, a₂})).card ≤ 3 * secondSmallestDegree G - 2 := by
  classical
  let W : Finset α := Finset.univ \ (H ∪ {a₁, a₂})
  let H₁ := H.filter (G.Adj a₁)
  let H₂ := H.filter (G.Adj a₂)
  let pairs := H₁ ×ˢ H₂
  have hpairs_ne : pairs.Nonempty := hH1_ne.product hH2_ne
  let GH := G.induce {v : α | v ∈ H}
  have hGH_conn : GH.Connected :=
    subConn_induce_connected hconn ⟨hH1_ne.choose, (Finset.mem_filter.mp hH1_ne.choose_spec).1⟩
  let distP : α × α → ℕ := fun p =>
    if h1 : p.1 ∈ H then if h2 : p.2 ∈ H then GH.dist ⟨p.1, h1⟩ ⟨p.2, h2⟩ else 0 else 0
  obtain ⟨⟨u₁, u₂⟩, hu_mem, hu_min⟩ := pairs.exists_min_image distP hpairs_ne
  have hu₁H₁ : u₁ ∈ H₁ := (Finset.mem_product.mp hu_mem).1
  have hu₂H₂ : u₂ ∈ H₂ := (Finset.mem_product.mp hu_mem).2
  have hu₁H : u₁ ∈ H := (Finset.mem_filter.mp hu₁H₁).1
  have hu₁a₁ : G.Adj u₁ a₁ := ((Finset.mem_filter.mp hu₁H₁).2).symm
  have hu₂H : u₂ ∈ H := (Finset.mem_filter.mp hu₂H₂).1
  have hu₂a₂ : G.Adj u₂ a₂ := ((Finset.mem_filter.mp hu₂H₂).2).symm
  let d := GH.dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩
  have hmin_H : ∀ x₁ (hx₁ : x₁ ∈ H), G.Adj x₁ a₁ → ∀ x₂ (hx₂ : x₂ ∈ H), G.Adj x₂ a₂ →
      d ≤ GH.dist ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := by
    intro x₁ hx₁ hx₁a₁ x₂ hx₂ hx₂a₂
    have hmem : (x₁, x₂) ∈ pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx₁, hx₁a₁.symm⟩,
        Finset.mem_filter.mpr ⟨hx₂, hx₂a₂.symm⟩⟩
    have hle := hu_min (x₁, x₂) hmem
    dsimp only [distP] at hle
    rw [dite_eq_left hu₁H, dite_eq_left hu₂H, dite_eq_left hx₁, dite_eq_left hx₂] at hle
    exact hle
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have heq : (⟨u₁, hu₁H⟩ : {v : α // v ∈ H}) = ⟨u₂, hu₂H⟩ := hGH_conn.dist_eq_zero_iff.mp hd0
    have heqv : u₁ = u₂ := congrArg Subtype.val heq
    exact hdisj_att u₁ hu₁H ⟨hu₁a₁, heqv ▸ hu₂a₂⟩
  have hdu1a1 : G.dist u₁ a₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu₁a₁
  have hdu2a2 : G.dist u₂ a₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu₂a₂
  have hW_disj_H : Disjoint W H := Finset.disjoint_left.mpr fun v hv hvH =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvH)
  have hW_ne1 : ∀ v ∈ W, v ≠ a₁ := fun v hv heq =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (by simp [heq]))
  have hW_ne2 : ∀ v ∈ W, v ≠ a₂ := fun v hv heq =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (by simp [heq]))
  have hdu1a2_le1 : G.dist u₁ a₂ ≤ 1 + G.dist a₁ a₂ := by
    calc G.dist u₁ a₂ ≤ G.dist u₁ a₁ + G.dist a₁ a₂ := h.dist_triangle
      _ = 1 + G.dist a₁ a₂ := by rw [hdu1a1]
  have hdu1a2_le2 : G.dist u₁ a₂ ≤ d + 1 := by
    obtain ⟨qH', hqH'⟩ := hGH_conn.exists_walk_length_eq_dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩
    obtain ⟨qH, hqH_len, _⟩ := walk_induce_to_G qH'
    have := SimpleGraph.dist_le (qH.concat hu₂a₂)
    simp only [Walk.length_concat] at this
    omega
  have hdu1a2_ge : min (1 + G.dist a₁ a₂) (d + 1) ≤ G.dist u₁ a₂ :=
    dist_u_other_attach_ge h hsep hu₁H ha₂H d (fun x hx hxa => hmin_H u₁ hu₁H hu₁a₁ x hx hxa)
  have hdu2a1_le1 : G.dist u₂ a₁ ≤ 1 + G.dist a₁ a₂ := by
    calc G.dist u₂ a₁ ≤ G.dist u₂ a₂ + G.dist a₂ a₁ := h.dist_triangle
      _ = 1 + G.dist a₁ a₂ := by rw [hdu2a2, SimpleGraph.dist_comm (u := a₂) (v := a₁)]
  have hdu2a1_le2 : G.dist u₂ a₁ ≤ d + 1 := by
    obtain ⟨qH', hqH'⟩ := hGH_conn.exists_walk_length_eq_dist ⟨u₁, hu₁H⟩ ⟨u₂, hu₂H⟩
    obtain ⟨qH, hqH_len, _⟩ := walk_induce_to_G qH'
    have := SimpleGraph.dist_le (qH.reverse.concat hu₁a₁)
    simp only [Walk.length_concat, Walk.length_reverse] at this
    omega
  have hdu2a1_ge : min (1 + G.dist a₁ a₂) (d + 1) ≤ G.dist u₂ a₁ := by
    have := dist_u_other_attach_ge h (fun x hx y hy hxy => (hsep x hx y hy hxy).symm)
      hu₂H ha₁H d (fun x hx hxa => by rw [SimpleGraph.dist_comm]; exact hmin_H x hx hxa u₂ hu₂H hu₂a₂)
    rwa [SimpleGraph.dist_comm (u := a₂) (v := a₁)] at this
  by_cases hda_lt : G.dist a₁ a₂ < d
  · have hdu1a2_eq : G.dist u₁ a₂ = 1 + G.dist a₁ a₂ := by omega
    have hW_sub : W ⊆ posEvenDist G a₁ ∪ posEvenDist G u₁ := by
      intro v hv
      have hv_not := (Finset.mem_sdiff.mp hv).2
      have hvH : v ∉ H := fun hm => hv_not (Finset.mem_union_left _ hm)
      have hdv := dist_sep_pair h hsep hu₁H hvH
      have htri : G.dist a₁ v ≤ G.dist a₁ a₂ + G.dist a₂ v := h.dist_triangle
      have hmin_eq : G.dist u₁ v = 1 + G.dist a₁ v := by
        rw [hdv, hdu1a1, hdu1a2_eq]; omega
      by_cases h1 : Even (G.dist a₁ v)
      · exact Finset.mem_union_left _ (mem_posEvenDist.mpr ⟨hW_ne1 v hv, h1⟩)
      · have hdu : Even (G.dist u₁ v) := by
          rw [hmin_eq, add_comm 1, Nat.even_add_one]; exact h1
        have hvu : v ≠ u₁ := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ hu₁H)
        exact Finset.mem_union_right _ (mem_posEvenDist.mpr ⟨hvu, hdu⟩)
    have hc := (Finset.card_le_card hW_sub).trans (Finset.card_union_le _ _)
    have hE1 := card_posEvenDist_le_sigma G hσ a₁
    have hEu := card_posEvenDist_le_sigma G hσ u₁
    dsimp only [W] at hc
    omega
  · have hda_ge : d ≤ G.dist a₁ a₂ := by omega
    have hdu1a2_eq : G.dist u₁ a₂ = d + 1 := by omega
    have hdu2a1_eq : G.dist u₂ a₁ = d + 1 := by omega
    have hE1_W : (posEvenDist G a₁ ∩ W).card ≤ secondSmallestDegree G - 1 := by
      have hdisj : Disjoint (posEvenDist G a₁ ∩ W) (posEvenDist G a₁ ∩ H) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 =>
          Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
      have hc := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
        (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₁ ∩ H) ⊆ posEvenDist G a₁)).trans
        (card_posEvenDist_le_sigma G hσ a₁)
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hE2_W : (posEvenDist G a₂ ∩ W).card ≤ secondSmallestDegree G - 1 := by
      have hdisj : Disjoint (posEvenDist G a₂ ∩ W) (posEvenDist G a₂ ∩ H) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 =>
          Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
      have hc := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
        (posEvenDist G a₂ ∩ W) ∪ (posEvenDist G a₂ ∩ H) ⊆ posEvenDist G a₂)).trans
        (card_posEvenDist_le_sigma G hσ a₂)
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    by_cases hd_ev : Even d
    · have hW_sub : W ⊆ (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₂ ∩ W) ∪ (posEvenDist G u₁ ∩ W) := by
        intro v hv
        by_cases h1 : Even (G.dist a₁ v)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne1 v hv, h1⟩, hv⟩))
        · by_cases h2 : Even (G.dist a₂ v)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne2 v hv, h2⟩, hv⟩))
          · have hv_not := (Finset.mem_sdiff.mp hv).2
            have hvH : v ∉ H := fun hm => hv_not (Finset.mem_union_left _ hm)
            have hdv := dist_sep_pair h hsep hu₁H hvH
            rw [hdu1a1, hdu1a2_eq] at hdv
            have hdu : Even (G.dist u₁ v) := by
              rw [hdv]
              rcases le_total (1 + G.dist a₁ v) (d + 1 + G.dist a₂ v) with hle | hle
              · rw [min_eq_left hle, add_comm 1, Nat.even_add_one]; exact h1
              · rw [min_eq_right hle]
                have hd1_odd : ¬ Even (d + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hd_ev
                -- odd + odd = even!
                exact Nat.even_add.mpr (by tauto)
            have hvu : v ≠ u₁ := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ hu₁H)
            exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩)
      have hEu := (Finset.card_le_card (Finset.inter_subset_left :
        posEvenDist G u₁ ∩ W ⊆ posEvenDist G u₁)).trans (card_posEvenDist_le_sigma G hσ u₁)
      have hc := (Finset.card_le_card hW_sub).trans
        ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
      dsimp only [W] at hc hE1_W hE2_W hEu
      omega
    · -- d is odd!
      have ha₂_Eu1 : a₂ ∈ posEvenDist G u₁ := by
        refine mem_posEvenDist.mpr ⟨fun heq => ha₂H (heq ▸ hu₁H), ?_⟩
        rw [hdu1a2_eq, Nat.even_add_one]; exact hd_ev
      have ha₁_Eu2 : a₁ ∈ posEvenDist G u₂ := by
        refine mem_posEvenDist.mpr ⟨fun heq => ha₁H (heq ▸ hu₂H), ?_⟩
        rw [hdu2a1_eq, Nat.even_add_one]; exact hd_ev
      have hW_sub : W ⊆ (posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₂ ∩ W) ∪
          (posEvenDist G u₁ ∩ W) ∪ (posEvenDist G u₂ ∩ W) := by
        intro v hv
        by_cases h1 : Even (G.dist a₁ v)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne1 v hv, h1⟩, hv⟩)))
        · by_cases h2 : Even (G.dist a₂ v)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hW_ne2 v hv, h2⟩, hv⟩)))
          · have hv_not := (Finset.mem_sdiff.mp hv).2
            have hvH : v ∉ H := fun hm => hv_not (Finset.mem_union_left _ hm)
            by_cases hcmp : G.dist a₁ v ≤ d + G.dist a₂ v
            · have hdv := dist_sep_pair h hsep hu₁H hvH
              rw [hdu1a1, hdu1a2_eq, min_eq_left (by omega)] at hdv
              have hdu : Even (G.dist u₁ v) := by rw [hdv, add_comm 1, Nat.even_add_one]; exact h1
              have hvu : v ≠ u₁ := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ hu₁H)
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩))
            · have hdv := dist_sep_pair h hsep hu₂H hvH
              rw [hdu2a2, hdu2a1_eq, min_eq_right (by omega)] at hdv
              have hdu : Even (G.dist u₂ v) := by rw [hdv, add_comm 1, Nat.even_add_one]; exact h2
              have hvu : v ≠ u₂ := fun heq => Finset.disjoint_left.mp hW_disj_H hv (heq ▸ hu₂H)
              exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨mem_posEvenDist.mpr ⟨hvu, hdu⟩, hv⟩)
      have hWH_bnd : ∀ (u x : α), x ∉ W → x ∉ H → x ∈ posEvenDist G u →
          (posEvenDist G u ∩ W).card + (posEvenDist G u ∩ H).card + 1 ≤ secondSmallestDegree G := by
        intro u x hxW hxH hxE
        have hdisj : Disjoint (posEvenDist G u ∩ W) (posEvenDist G u ∩ H) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 =>
            Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
        have hxn : x ∉ (posEvenDist G u ∩ W) ∪ (posEvenDist G u ∩ H) := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hxW (Finset.mem_inter.mp h1).2
          · exact hxH (Finset.mem_inter.mp h2).2
        have hsub : insert x ((posEvenDist G u ∩ W) ∪ (posEvenDist G u ∩ H)) ⊆ posEvenDist G u := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hxE
          · rcases Finset.mem_union.mp hv' with h1 | h2
            · exact (Finset.mem_inter.mp h1).1
            · exact (Finset.mem_inter.mp h2).1
        have hc := (Finset.card_le_card hsub).trans (card_posEvenDist_le_sigma G hσ u)
        rw [Finset.card_insert_of_notMem hxn, Finset.card_union_of_disjoint hdisj] at hc
        exact hc
      have hWH_bnd0 : ∀ u : α,
          (posEvenDist G u ∩ W).card + (posEvenDist G u ∩ H).card ≤ secondSmallestDegree G := by
        intro u
        have hdisj : Disjoint (posEvenDist G u ∩ W) (posEvenDist G u ∩ H) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 =>
            Finset.disjoint_left.mp hW_disj_H (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
        have hc := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
          (posEvenDist G u ∩ W) ∪ (posEvenDist G u ∩ H) ⊆ posEvenDist G u)).trans
          (card_posEvenDist_le_sigma G hσ u)
        rwa [Finset.card_union_of_disjoint hdisj] at hc
      have hb1 := hWH_bnd0 a₁
      have hb2 := hWH_bnd0 a₂
      have hb3 := hWH_bnd u₁ a₂ (fun hm => hW_ne2 a₂ hm rfl) ha₂H ha₂_Eu1
      have hb4 := hWH_bnd u₂ a₁ (fun hm => hW_ne1 a₁ hm rfl) ha₁H ha₁_Eu2
      have hEH_ge : secondSmallestDegree G ≤
          ((posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H).card := by
        by_cases hu₂_ne : u₂ = w_low
        · have hu₁_ne : u₁ ≠ w_low := by
            intro heq
            have h0 : (⟨u₁, hu₁H⟩ : {v : α // v ∈ H}) = ⟨u₂, hu₂H⟩ :=
              Subtype.ext (heq.trans hu₂_ne.symm)
            dsimp only [d] at hd1
            rw [h0, SimpleGraph.dist_self] at hd1
            omega
          have h_eq_set :
              ((posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H) =
              ((posEvenDist G a₂ ∪ posEvenDist G a₁ ∪ posEvenDist G u₂ ∪ posEvenDist G u₁) ∩ H) := by
            ext v
            simp only [Finset.mem_inter, Finset.mem_union]
            tauto
          rw [h_eq_set]
          exact card_H_union_ge_sigma_of_odd_min_dist G h hconn ha₂H ha₁H
            (fun x hx y hy hxy => (hsep x hx y hy hxy).symm)
            (fun u hu ⟨h1, h2⟩ => hdisj_att u hu ⟨h2, h1⟩)
            hu₂H hu₁H hu₂a₂ hu₁a₁ hu₁_ne hdeg_H hd1 hd_ev
            (by rw [SimpleGraph.dist_comm])
            (fun x₁ hx₁ hx₁a₂ x₂ hx₂ hx₂a₁ => by
              rw [SimpleGraph.dist_comm]; exact hmin_H x₂ hx₂ hx₂a₁ x₁ hx₁ hx₁a₂)
            (by rw [SimpleGraph.dist_comm]; exact hda_ge)
            (by omega) hdu1a2_eq
        · exact card_H_union_ge_sigma_of_odd_min_dist G h hconn ha₁H ha₂H hsep hdisj_att
            hu₁H hu₂H hu₁a₁ hu₂a₂ hu₂_ne hdeg_H hd1 hd_ev rfl hmin_H hda_ge
            (by omega) hdu2a1_eq
      have hEH_le_sum : ((posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H).card ≤
          (posEvenDist G a₁ ∩ H).card + (posEvenDist G a₂ ∩ H).card +
          (posEvenDist G u₁ ∩ H).card + (posEvenDist G u₂ ∩ H).card := by
        have hsub : ((posEvenDist G a₁ ∪ posEvenDist G a₂ ∪ posEvenDist G u₁ ∪ posEvenDist G u₂) ∩ H) ⊆
            (posEvenDist G a₁ ∩ H) ∪ (posEvenDist G a₂ ∩ H) ∪ (posEvenDist G u₁ ∩ H) ∪ (posEvenDist G u₂ ∩ H) := by
          intro v hv
          simp only [Finset.mem_inter, Finset.mem_union] at hv ⊢
          tauto
        exact (Finset.card_le_card hsub).trans (by
          have u1 := Finset.card_union_le
            ((posEvenDist G a₁ ∩ H) ∪ (posEvenDist G a₂ ∩ H) ∪ (posEvenDist G u₁ ∩ H)) (posEvenDist G u₂ ∩ H)
          have u2 := Finset.card_union_le
            ((posEvenDist G a₁ ∩ H) ∪ (posEvenDist G a₂ ∩ H)) (posEvenDist G u₁ ∩ H)
          have u3 := Finset.card_union_le (posEvenDist G a₁ ∩ H) (posEvenDist G a₂ ∩ H)
          omega)
      have hW_le_sum : W.card ≤ (posEvenDist G a₁ ∩ W).card + (posEvenDist G a₂ ∩ W).card +
          (posEvenDist G u₁ ∩ W).card + (posEvenDist G u₂ ∩ W).card := (Finset.card_le_card hW_sub).trans (by
        have u1 := Finset.card_union_le
          ((posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₂ ∩ W) ∪ (posEvenDist G u₁ ∩ W)) (posEvenDist G u₂ ∩ W)
        have u2 := Finset.card_union_le
          ((posEvenDist G a₁ ∩ W) ∪ (posEvenDist G a₂ ∩ W)) (posEvenDist G u₁ ∩ W)
        have u3 := Finset.card_union_le (posEvenDist G a₁ ∩ W) (posEvenDist G a₂ ∩ W)
        omega)
      dsimp only [W] at hb1 hb2 hb3 hb4 hW_le_sum
      omega

/-! ## Section 4: Elimination of Non-Singleton 2-Attachment Components -/

private lemma walk_addEdge_splice_outside {G : SimpleGraph α} {S : Finset α} {a₁ a₂ : α}
    (ha₁₂ : a₁ ≠ a₂) (ha₁S : a₁ ∈ S) (ha₂S : a₂ ∈ S)
    (hexit : ∀ u ∈ S, ∀ m ∉ S, G.Adj u m → u = a₁ ∨ u = a₂)
    (henter : ∀ p ∉ S, ∀ z ∈ S, G.Adj p z → z = a₁ ∨ z = a₂) :
    ∀ (k : ℕ) {u v : α} (q : G.Walk u v), q.length ≤ k →
      u ∈ S → v ∈ S →
      ∃ q' : (addEdge G a₁ a₂ ha₁₂).Walk u v,
        (∀ t ∈ q'.support, t ∈ S) ∧ (∀ t ∈ q'.support, t ∈ q.support)
  | _, u, _, .nil, _, hu, _ =>
      ⟨.nil,
        fun t ht => by
          simp only [Walk.support_nil, List.mem_singleton] at ht
          exact ht ▸ hu,
        fun t ht => by simpa using ht⟩
  | 0, _, _, .cons _ _, hk, _, _ => by simp at hk
  | k + 1, u, v, .cons (v := m) hum q₀, hk, hu, hv => by
      by_cases hmS : m ∈ S
      · have hq₀len : q₀.length ≤ k := by simp at hk; omega
        obtain ⟨q₀', hq₀', hq₀_sub⟩ :=
          walk_addEdge_splice_outside ha₁₂ ha₁S ha₂S hexit henter k q₀ hq₀len hmS hv
        exact ⟨.cons (addEdge_adj_iff.mpr (Or.inl hum)) q₀',
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hu
            · exact hq₀' t ht',
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (hq₀_sub t ht')⟩
      · have hu_att : u = a₁ ∨ u = a₂ := hexit u hu m hmS hum
        obtain ⟨p_last, z, q_out, q₁, hp_out, hzS, hpz, _, hq₁_supp_q₀, hlen_split⟩ :=
          walk_first_exit_split (H := Finset.univ \ S) q₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmS⟩)
            (fun hm => (Finset.mem_sdiff.mp hm).2 hv)
        have hp_nS : p_last ∉ S := (Finset.mem_sdiff.mp hp_out).2
        have hz_n_nS : z ∈ S := by
          by_contra hz_nS
          exact hzS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_nS⟩)
        have hz_att : z = a₁ ∨ z = a₂ := henter p_last hp_nS z hz_n_nS hpz
        have hq₀len : q₀.length ≤ k := by simp at hk; omega
        have hq₁len : q₁.length ≤ k := by omega
        obtain ⟨q₁', hq₁', hq₁_sub⟩ :=
          walk_addEdge_splice_outside ha₁₂ ha₁S ha₂S hexit henter k q₁ hq₁len hz_n_nS hv
        by_cases huz : u = z
        · let q₁'' : (addEdge G a₁ a₂ ha₁₂).Walk u v := q₁'.copy huz.symm rfl
          exact ⟨q₁'',
            fun t ht => hq₁' t (by simpa [q₁''] using ht),
            fun t ht => List.mem_cons_of_mem _ (hq₁_supp_q₀ t (hq₁_sub t (by simpa [q₁''] using ht)))⟩
        · have hadj : (addEdge G a₁ a₂ ha₁₂).Adj u z := addEdge_adj_iff.mpr (by
            rcases hu_att with rfl | rfl <;> rcases hz_att with rfl | rfl
            · exact absurd rfl huz
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd rfl huz)
          exact ⟨.cons hadj q₁',
            fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hu
              · exact hq₁' t ht',
            fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Walk.start_mem_support _
              · exact List.mem_cons_of_mem _ (hq₁_supp_q₀ t (hq₁_sub t ht'))⟩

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
private lemma path_in_H_plus_pair_interior {G : SimpleGraph α} {H : Finset α} {a₁ a₂ : α}
    (ha₁H : a₁ ∉ H) (ha₂H : a₂ ∉ H)
    (hsep : ∀ u ∈ H, ∀ v ∉ H, G.Adj u v → v = a₁ ∨ v = a₂) :
    ∀ {u : α} (q : G.Walk u a₂), q.IsPath → 2 ≤ q.length → u = a₁ →
      (∀ z ∈ q.support, z ∈ insert a₁ (insert a₂ H)) →
      ∃ (w₁ w₂ : α) (qH : G.Walk w₁ w₂),
        w₁ ∈ H ∧ w₂ ∈ H ∧ G.Adj w₁ a₁ ∧ G.Adj w₂ a₂ ∧
        qH.IsPath ∧ qH.length + 2 = q.length ∧ ∀ z ∈ qH.support, z ∈ H
  | _, .nil, _, hlen, _, _ => by simp at hlen
  | _, .cons h₁ q_mid, hq_path, hlen, rfl, hsub => by
      rename_i w₁
      have hw₁_mem : w₁ ∈ insert a₁ (insert a₂ H) := hsub w₁ (by simp)
      have hw₁_a₁ : w₁ ≠ a₁ := h₁.ne.symm
      have hw₁_a₂ : w₁ ≠ a₂ := by
        intro heq
        subst heq
        have hnd := hq_path.support_nodup
        cases q_mid with
        | nil => simp at hlen
        | cons _ p_tail =>
            have hnd := hq_path.of_cons.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 p_tail.end_mem_support
      have hw₁H : w₁ ∈ H := by
        rcases Finset.mem_insert.mp hw₁_mem with h | h
        · exact absurd h hw₁_a₁
        · exact (Finset.mem_insert.mp h).resolve_left hw₁_a₂
      -- Reverse q_mid? Actually strip last step from q_mid by reversing q_mid!
      have hmid_rev_sub : ∀ z ∈ q_mid.reverse.support, z ∈ insert a₁ (insert a₂ H) := fun z hz =>
        hsub z (List.mem_cons_of_mem _ (by simpa using hz))
      have hmid_len : 1 ≤ q_mid.reverse.length := by simp at hlen ⊢; omega
      rcases hrev : q_mid.reverse with _ | ⟨h₂, qH_rev⟩
      · simp [hrev] at hmid_len
      · rename_i w₂
        have hw₂_mem : w₂ ∈ insert a₁ (insert a₂ H) := hmid_rev_sub w₂ (by rw [hrev]; simp)
        have ha₁_nq : a₁ ∉ q_mid.support := by
          have hnd := hq_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hw₂_a₁ : w₂ ≠ a₁ := fun heq => ha₁_nq (by
          have : w₂ ∈ q_mid.reverse.support := by rw [hrev]; simp
          simpa [heq] using this)
        have hw₂_a₂ : w₂ ≠ a₂ := h₂.ne.symm
        have hw₂H : w₂ ∈ H := by
          rcases Finset.mem_insert.mp hw₂_mem with h | h
          · exact absurd h hw₂_a₁
          · exact (Finset.mem_insert.mp h).resolve_left hw₂_a₂
        have hqH_rev_path : qH_rev.IsPath := by
          have h1 : (Walk.cons h₂ qH_rev).IsPath := by rw [← hrev]; exact hq_path.of_cons.reverse
          exact h1.of_cons
        refine ⟨w₁, w₂, qH_rev.reverse, hw₁H, hw₂H, h₁.symm, h₂.symm, hqH_rev_path.reverse, ?_, ?_⟩
        · have : q_mid.reverse.length = qH_rev.length + 1 := by rw [hrev]; simp
          have hl1 : (Walk.cons h₁ q_mid).length = q_mid.length + 1 := Walk.length_cons _ _
          have hl2 : q_mid.reverse.length = q_mid.length := Walk.length_reverse _
          have hl3 : qH_rev.reverse.length = qH_rev.length := Walk.length_reverse _
          omega
        · intro z hz
          have hz_rev : z ∈ qH_rev.support := by simpa using hz
          have hz_mid : z ∈ q_mid.support := by
            have : z ∈ q_mid.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz_rev
            simpa using this
          have hz_S := hsub z (List.mem_cons_of_mem _ hz_mid)
          rcases Finset.mem_insert.mp hz_S with rfl | hz'
          · exact absurd hz_mid ha₁_nq
          · rcases Finset.mem_insert.mp hz' with rfl | hzH
            · have hnd := (hq_path.of_cons.reverse).support_nodup
              rw [hrev, Walk.support_cons, List.nodup_cons] at hnd
              exact absurd hz_rev hnd.1
            · exact hzH

/-- **Universal Non-Singleton 2-Attachment Obstruction (`σ(G) ≥ 4`)**:
In every nontrivial $2$-connected WOWII Conjecture 189 graph with $\sigma(G) \ge 4$,
every connected component $H$ of $G - V(P)$ for a longest path $P$ with $|H| \ge 2$
has at least $3$ attachment vertices on $P$. -/
theorem not_twoAttach_complComp_of_card_ge_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (h2c : ∀ c : α, (G.induce {v : α | v ≠ c}).Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ4 : 4 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q' : G.Walk a' b', q'.IsPath → q'.length ≤ L)
    {a b w₀ : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw₀ : w₀ ∉ p.support)
    (hH2 : 2 ≤ (complComp G p w₀).card) :
    3 ≤ (attachSet G p (complComp G p w₀)).card := by
  classical
  let H := complComp G p w₀
  let A := attachSet G p H
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hp0 : p.length = 0 := by omega
    obtain ⟨y, hy⟩ := exists_ne a
    obtain ⟨q₀⟩ := h.preconnected a y
    cases q₀ with
    | nil => exact absurd rfl hy
    | cons hadj _ =>
        have hle := hmax a _ (Walk.cons hadj .nil)
          (by rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩)
        simp at hle
        omega
  obtain ⟨i₁, i₂, hi₁_0, hi₁₂, hi₂_L, ⟨w₁_att, hw₁_comp, hw₁_adj⟩, ⟨w₂_att, hw₂_comp, hw₂_adj⟩⟩ :=
    two_attachments_of_two_connected G h h2c hmax hp hlen hp_pos hw₀
  let a₁ := p.getVert i₁
  let a₂ := p.getVert i₂
  have ha₁A : a₁ ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w₁_att, hw₁_comp, hw₁_adj⟩
  have ha₂A : a₂ ∈ A := mem_attachSet.mpr ⟨Walk.getVert_mem_support p _, w₂_att, hw₂_comp, hw₂_adj⟩
  have ha₁₂ : a₁ ≠ a₂ := fun heq => by
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  by_contra hlt3
  have hA_card2 : A.card = 2 := by
    have hsub : {a₁, a₂} ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha₁A
      · rw [Finset.mem_singleton.mp hx']; exact ha₂A
    have := Finset.card_le_card hsub
    rw [Finset.card_pair ha₁₂] at this
    dsimp only [A, H] at this ⊢
    omega
  have hA_eq : A = {a₁, a₂} := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_pair ha₁₂, hA_card2])
    by_contra hnx
    have hsub : insert x ({a₁, a₂} : Finset α) ⊆ A := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx
      · rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact ha₁A
        · rw [Finset.mem_singleton.mp hy'']; exact ha₂A
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnx, Finset.card_pair ha₁₂] at this
    omega
  have ha₁H : a₁ ∉ H := fun hm => complComp_disjoint_support hm (Walk.getVert_mem_support p i₁)
  have ha₂H : a₂ ∉ H := fun hm => complComp_disjoint_support hm (Walk.getVert_mem_support p i₂)
  have hsep : ∀ u ∈ H, ∀ v ∉ H, G.Adj u v → v = a₁ ∨ v = a₂ := by
    intro u hu v hvH huv
    have hv_supp : v ∈ p.support := by
      by_contra hv_nsupp
      exact hvH (complComp_adj_mem hu hv_nsupp huv)
    have hvA : v ∈ A := mem_attachSet.mpr ⟨hv_supp, u, hu, huv⟩
    rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hvA
    exact hvA
  have hconnH : SubConn G H := by
    intro u hu v hv
    obtain ⟨q, _, hq_disj⟩ := exists_disjoint_path_of_mem_complComp hu hv
    refine ⟨q, fun z hz => ?_⟩
    obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₀.append (q.takeUntil z hz), fun w hw => ?_⟩
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with h1 | h2
    · exact hq₀ w h1
    · exact hq_disj w (Walk.support_takeUntil_subset_support q hz h2)
  have hH_nbr_sub : ∀ v ∈ H, G.neighborFinset v ⊆ insert a₁ (insert a₂ H) := by
    intro v hv u hu
    have hvu := (G.mem_neighborFinset v u).mp hu
    by_cases huH : u ∈ H
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huH)
    · rcases hsep v hv u huH hvu with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let σ := secondSmallestDegree G
  let lowSet := Finset.univ.filter fun u : α => G.degree u < σ
  obtain ⟨w_low, hw_low_spec⟩ : ∃ w_low : α, ∀ v : α, v ≠ w_low → σ ≤ G.degree v := by
    by_cases hne : lowSet.Nonempty
    · obtain ⟨w, hw⟩ := hne
      refine ⟨w, fun v hvw => ?_⟩
      by_contra hlt
      have hv_in : v ∈ lowSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
      have hsub : ({w, v} : Finset α) ⊆ lowSet := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hw
        · rw [Finset.mem_singleton.mp ht']; exact hv_in
      have hc := (Finset.card_le_card hsub).trans (card_degree_lt_sigma_le_one G)
      rw [Finset.card_pair hvw.symm] at hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨a₁, fun v _ => ?_⟩
      by_contra hlt
      have : v ∈ lowSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
      rw [hne] at this
      simp at this
  let S := insert a₁ (insert a₂ H)
  have ha₁S : a₁ ∈ S := Finset.mem_insert_self _ _
  have ha₂S : a₂ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hH_sub_S : H ⊆ S := fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have hex_H1 : (H.filter (G.Adj a₁)).Nonempty := ⟨w₁_att, Finset.mem_filter.mpr ⟨hw₁_comp, hw₁_adj.symm⟩⟩
  have hex_H2 : (H.filter (G.Adj a₂)).Nonempty := ⟨w₂_att, Finset.mem_filter.mpr ⟨hw₂_comp, hw₂_adj.symm⟩⟩
  have h2c_S : ∀ c ∈ S, SubConn (addEdge G a₁ a₂ ha₁₂) (S.erase c) := by
    intro c hcS
    rcases Finset.mem_insert.mp hcS with rfl | hcS'
    · -- c = a₁: S.erase a₁ = insert a₂ H
      intro u hu v hv
      have hu_mem : u = a₂ ∨ u ∈ H := by
        have := (Finset.mem_erase.mp hu).2
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact absurd h1 (Finset.mem_erase.mp hu).1
        · exact Finset.mem_insert.mp h2
      have hv_mem : v = a₂ ∨ v ∈ H := by
        have := (Finset.mem_erase.mp hv).2
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact absurd h1 (Finset.mem_erase.mp hv).1
        · exact Finset.mem_insert.mp h2
      obtain ⟨u₂, hu₂⟩ := hex_H2
      have hu₂H : u₂ ∈ H := (Finset.mem_filter.mp hu₂).1
      have ha₂u₂ : G.Adj a₂ u₂ := (Finset.mem_filter.mp hu₂).2
      have h_to_u₂ : ∀ x ∈ S.erase a₁, ∃ q : G.Walk x u₂, ∀ z ∈ q.support, z ∈ S.erase a₁ := by
        intro x hx
        have hx' : x = a₂ ∨ x ∈ H := by
          rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx).2 with h1 | h2
          · exact absurd h1 (Finset.mem_erase.mp hx).1
          · exact Finset.mem_insert.mp h2
        rcases hx' with rfl | hxH
        · refine ⟨Walk.cons ha₂u₂ .nil, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · simp only [Walk.support_nil, List.mem_singleton] at hz'
            rw [hz']
            exact Finset.mem_erase.mpr ⟨fun heq => ha₁H (heq ▸ hu₂H), hH_sub_S hu₂H⟩
        · obtain ⟨q, hq⟩ := hconnH x hxH u₂ hu₂H
          exact ⟨q, fun z hz => Finset.mem_erase.mpr ⟨fun heq => ha₁H (heq ▸ hq z hz), hH_sub_S (hq z hz)⟩⟩
      obtain ⟨q₁, hq₁⟩ := h_to_u₂ u hu
      obtain ⟨q₂, hq₂⟩ := h_to_u₂ v hv
      have hwalk : ∀ {p q' : α} (w : G.Walk p q'), (∀ z ∈ w.support, z ∈ S.erase a₁) →
          ∃ w' : (addEdge G a₁ a₂ ha₁₂).Walk p q', ∀ z ∈ w'.support, z ∈ S.erase a₁ := by
        intro p' q'' w hw
        induction w with
        | nil => exact ⟨.nil, hw⟩
        | cons hadj w₀ ih =>
            obtain ⟨w₀', hw₀'⟩ := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
            exact ⟨.cons (addEdge_adj_iff.mpr (Or.inl hadj)) w₀', fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hw _ (by simp)
              · exact hw₀' z hz'⟩
      obtain ⟨q₁', hq₁'⟩ := hwalk q₁ hq₁
      obtain ⟨q₂', hq₂'⟩ := hwalk q₂ hq₂
      refine ⟨q₁'.append q₂'.reverse, fun z hz => ?_⟩
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with h1 | h2
      · exact hq₁' z h1
      · exact hq₂' z (by simpa using h2)
    · rcases Finset.mem_insert.mp hcS' with rfl | hcH
      · -- c = a₂: S.erase a₂ = insert a₁ H
        intro u hu v hv
        obtain ⟨u₁, hu₁⟩ := hex_H1
        have hu₁H : u₁ ∈ H := (Finset.mem_filter.mp hu₁).1
        have ha₁u₁ : G.Adj a₁ u₁ := (Finset.mem_filter.mp hu₁).2
        have h_to_u₁ : ∀ x ∈ S.erase a₂, ∃ q : G.Walk x u₁, ∀ z ∈ q.support, z ∈ S.erase a₂ := by
          intro x hx
          have hx' : x = a₁ ∨ x ∈ H := by
            rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx).2 with rfl | h2
            · exact Or.inl rfl
            · rcases Finset.mem_insert.mp h2 with h2a | h2b
              · exact absurd h2a (Finset.mem_erase.mp hx).1
              · exact Or.inr h2b
          rcases hx' with rfl | hxH
          · refine ⟨Walk.cons ha₁u₁ .nil, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx
            · simp only [Walk.support_nil, List.mem_singleton] at hz'
              rw [hz']
              exact Finset.mem_erase.mpr ⟨fun heq => ha₂H (heq ▸ hu₁H), hH_sub_S hu₁H⟩
          · obtain ⟨q, hq⟩ := hconnH x hxH u₁ hu₁H
            exact ⟨q, fun z hz => Finset.mem_erase.mpr ⟨fun heq => ha₂H (heq ▸ hq z hz), hH_sub_S (hq z hz)⟩⟩
        obtain ⟨q₁, hq₁⟩ := h_to_u₁ u hu
        obtain ⟨q₂, hq₂⟩ := h_to_u₁ v hv
        have hwalk : ∀ {p q' : α} (w : G.Walk p q'), (∀ z ∈ w.support, z ∈ S.erase a₂) →
            ∃ w' : (addEdge G a₁ a₂ ha₁₂).Walk p q', ∀ z ∈ w'.support, z ∈ S.erase a₂ := by
          intro p' q'' w hw
          induction w with
          | nil => exact ⟨.nil, hw⟩
          | cons hadj w₀ ih =>
              obtain ⟨w₀', hw₀'⟩ := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
              exact ⟨.cons (addEdge_adj_iff.mpr (Or.inl hadj)) w₀', fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hw _ (by simp)
                · exact hw₀' z hz'⟩
        obtain ⟨q₁', hq₁'⟩ := hwalk q₁ hq₁
        obtain ⟨q₂', hq₂'⟩ := hwalk q₂ hq₂
        refine ⟨q₁'.append q₂'.reverse, fun z hz => ?_⟩
        rw [Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · exact hq₁' z h1
        · exact hq₂' z (by simpa using h2)
      · -- c ∈ H: use h2c c and walk_addEdge_splice_outside!
        intro u hu v hv
        have huc : u ≠ c := (Finset.mem_erase.mp hu).1
        have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
        have huS : u ∈ S := (Finset.mem_erase.mp hu).2
        have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
        obtain ⟨q_ind⟩ := (h2c c).preconnected ⟨u, huc⟩ ⟨v, hvc⟩
        obtain ⟨q, hq_nc⟩ := walk_induce_ne_to_G q_ind
        have hexit_S : ∀ x ∈ S, ∀ m ∉ S, G.Adj x m → x = a₁ ∨ x = a₂ := by
          intro x hxS m hmS hxm
          rcases Finset.mem_insert.mp hxS with rfl | hxS'
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hxS' with rfl | hxH
            · exact Or.inr rfl
            · exact absurd (hH_nbr_sub x hxH ((G.mem_neighborFinset x m).mpr hxm)) hmS
        have henter_S : ∀ p_v ∉ S, ∀ z ∈ S, G.Adj p_v z → z = a₁ ∨ z = a₂ :=
          fun p_v hpS z hzS hpz => hexit_S z hzS p_v hpS hpz.symm
        obtain ⟨q', hq'S, hq'_supp⟩ :=
          walk_addEdge_splice_outside ha₁₂ ha₁S ha₂S hexit_S henter_S q.length q le_rfl huS hvS
        exact ⟨q', fun t ht => Finset.mem_erase.mpr ⟨fun heq => hq_nc (heq ▸ hq'_supp t ht), hq'S t ht⟩⟩
  have hdeg_S : ∀ v ∈ S, v ≠ a₁ → v ≠ a₂ → v ≠ w_low → σ ≤ (S.filter (G.Adj v)).card := by
    intro v hv hva₁ hva₂ hvw
    have hvH : v ∈ H := (Finset.mem_insert.mp ((Finset.mem_insert.mp hv).resolve_left hva₁)).resolve_left hva₂
    have hdv := hw_low_spec v hvw
    have hsub : G.neighborFinset v ⊆ S.filter (G.Adj v) := fun u hu =>
      Finset.mem_filter.mpr ⟨hH_nbr_sub v hvH hu, (G.mem_neighborFinset v u).mp hu⟩
    calc σ ≤ G.degree v := hdv
      _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ (S.filter (G.Adj v)).card := Finset.card_le_card hsub
  have hex_v0 : ∃ v ∈ H, v ≠ w_low := by
    have hpos : 0 < (H.erase w_low).card := by
      have hH2' : 2 ≤ H.card := hH2
      by_cases hm : w_low ∈ H
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
  obtain ⟨v₀, hv₀H, hv₀w⟩ := hex_v0
  have hv₀₁ : v₀ ≠ a₁ := fun heq => ha₁H (heq ▸ hv₀H)
  have hv₀₂ : v₀ ≠ a₂ := fun heq => ha₂H (heq ▸ hv₀H)
  obtain ⟨q_S, hqS_path, hqS_len, hqS_sub⟩ :=
    exists_xy_path_ge_of_twoConn_one_low G ha₁S ha₂S ha₁₂ h2c_S (by omega : 2 ≤ σ) hdeg_S
      (Or.inr ⟨v₀, hH_sub_S hv₀H, hv₀₁, hv₀₂, hv₀w⟩)
  obtain ⟨w₁_g, w₂_g, qH_g, hw₁_gH, hw₂_gH, hw₁_ga1, hw₂_ga2, hqHg_path, hqHg_len, hqHg_sub⟩ :=
    path_in_H_plus_pair_interior ha₁H ha₂H hsep q_S hqS_path (by omega) rfl hqS_sub
  have hgap : i₁ + σ ≤ i₂ := by
    have hgap0 := longestPath_gap_ge_pathLen_add_two hmax hp hlen hqHg_path
      (fun z hz => complComp_disjoint_support (hqHg_sub z hz)) hi₁₂ (by omega : i₂ ≤ p.length)
      hw₁_ga1 hw₂_ga2
    omega
  have hdegH2 : ∀ v ∈ H, v ≠ w_low → σ - 2 ≤ (H.filter (G.Adj v)).card := by
    intro v hv hvw
    have hvS := hH_sub_S hv
    have hv1 : v ≠ a₁ := fun heq => ha₁H (heq ▸ hv)
    have hv2 : v ≠ a₂ := fun heq => ha₂H (heq ▸ hv)
    have hdv := hdeg_S v hvS hv1 hv2 hvw
    have hsub : S.filter (G.Adj v) ⊆ insert a₁ (insert a₂ (H.filter (G.Adj v))) := by
      intro u hu
      have huS := (Finset.mem_filter.mp hu).1
      have hvu := (Finset.mem_filter.mp hu).2
      rcases Finset.mem_insert.mp huS with rfl | huS'
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp huS' with rfl | huH
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huH, hvu⟩))
    have hc := Finset.card_le_card hsub
    have hc1 := Finset.card_insert_le a₁ (insert a₂ (H.filter (G.Adj v)))
    have hc2 := Finset.card_insert_le a₂ (H.filter (G.Adj v))
    omega
  have ha₁_att_le : (H.filter (G.Adj a₁)).card ≤ σ - 2 := by
    have := card_attach_H_le_sigma_sub_two G h hσ h2c hmax hp hlen hw₀ ha₁A
    simpa [H, a₁, adj_comm] using this
  have ha₂_att_le : (H.filter (G.Adj a₂)).card ≤ σ - 2 := by
    have := card_attach_H_le_sigma_sub_two G h hσ h2c hmax hp hlen hw₀ ha₂A
    simpa [H, a₂, adj_comm] using this
  have hE1_H : 1 ≤ (posEvenDist G a₁ ∩ H).card :=
    exists_H_dist_two_of_attach G h hH2 hconnH hdegH2 ha₁H hex_H1 ha₁_att_le
  have hE2_H : 1 ≤ (posEvenDist G a₂ ∩ H).card :=
    exists_H_dist_two_of_attach G h hH2 hconnH hdegH2 ha₂H hex_H2 ha₂_att_le
  let W : Finset α := Finset.univ \ (H ∪ {a₁, a₂})
  have hW_lower : p.length ≤ W.card + 1 := by
    have hsub : p.support.toFinset \ {a₁, a₂} ⊆ W := by
      intro x hx
      have hx_p := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
      have hx_np := (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with hxH | hpair
      · exact complComp_disjoint_support hxH hx_p
      · exact hx_np hpair
    have hc := Finset.card_le_card hsub
    have hcard_p : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    have hsdiff := Finset.card_sdiff_add_card_inter p.support.toFinset ({a₁, a₂} : Finset α)
    have hinter := Finset.card_le_card (Finset.inter_subset_right :
      p.support.toFinset ∩ {a₁, a₂} ⊆ ({a₁, a₂} : Finset α))
    have hpair_card := Finset.card_pair ha₁₂
    omega
  by_cases hcomm : ∃ u ∈ H, G.Adj u a₁ ∧ G.Adj u a₂
  · obtain ⟨u, huH, hua₁, hua₂⟩ := hcomm
    obtain ⟨u₁, hu₁⟩ := hex_H1
    have hu₁H : u₁ ∈ H := (Finset.mem_filter.mp hu₁).1
    have hu₁a₁ : G.Adj u₁ a₁ := ((Finset.mem_filter.mp hu₁).2).symm
    obtain ⟨u₂, hu₂⟩ := hex_H2
    have hu₂H : u₂ ∈ H := (Finset.mem_filter.mp hu₂).1
    have hu₂a₂ : G.Adj u₂ a₂ := ((Finset.mem_filter.mp hu₂).2).symm
    obtain ⟨_, _, q₁, hq₁_path, hq₁_len, hq₁_sub⟩ :=
      exists_path_in_H_from_ge hconnH hH2 (by omega : 1 ≤ σ - 2) hdegH2 hu₁H
    obtain ⟨_, _, q₂, hq₂_path, hq₂_len, hq₂_sub⟩ :=
      exists_path_in_H_from_ge hconnH hH2 (by omega : 1 ≤ σ - 2) hdegH2 hu₂H
    have hi₁_ge : (σ - 2) + 1 ≤ i₁ :=
      longestPath_index_ge_pathLen_add_one hmax hp hlen hq₁_path
        (fun z hz => complComp_disjoint_support (hq₁_sub z hz)) (by omega) hu₁a₁ |> fun hh => by omega
    have hi₂_le : i₂ + (σ - 2) + 1 ≤ p.length :=
      longestPath_index_add_pathLen_add_one_le hmax hp hlen hq₂_path
        (fun z hz => complComp_disjoint_support (hq₂_sub z hz)) (by omega) hu₂a₂ |> fun hh => by omega
    have hW_le := card_W_le_of_common_attach G h hσ hσ4 ha₁₂ ha₁H ha₂H hsep huH hua₁ hua₂ hE1_H hE2_H
    dsimp only [W, σ] at hW_lower hW_le
    omega
  · push Not at hcomm
    have hdegH1 : ∀ v ∈ H, v ≠ w_low → σ - 1 ≤ (H.filter (G.Adj v)).card := by
      intro v hv hvw
      have hvS := hH_sub_S hv
      have hv1 : v ≠ a₁ := fun heq => ha₁H (heq ▸ hv)
      have hv2 : v ≠ a₂ := fun heq => ha₂H (heq ▸ hv)
      have hdv := hdeg_S v hvS hv1 hv2 hvw
      have hnot_both := hcomm v hv
      have hsub : S.filter (G.Adj v) ⊆
          (if G.Adj v a₁ then insert a₁ (H.filter (G.Adj v)) else insert a₂ (H.filter (G.Adj v))) := by
        intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have hvu := (Finset.mem_filter.mp hu).2
        split_ifs with h1
        · rcases Finset.mem_insert.mp huS with rfl | huS'
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp huS' with rfl | huH
            · exact absurd hvu (hnot_both h1)
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huH, hvu⟩)
        · rcases Finset.mem_insert.mp huS with rfl | huS'
          · exact absurd hvu h1
          · rcases Finset.mem_insert.mp huS' with rfl | huH
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huH, hvu⟩)
      have hc := Finset.card_le_card hsub
      split_ifs at hc
      · have := Finset.card_insert_le a₁ (H.filter (G.Adj v)); omega
      · have := Finset.card_insert_le a₂ (H.filter (G.Adj v)); omega
    obtain ⟨u₁, hu₁⟩ := hex_H1
    have hu₁H : u₁ ∈ H := (Finset.mem_filter.mp hu₁).1
    have hu₁a₁ : G.Adj u₁ a₁ := ((Finset.mem_filter.mp hu₁).2).symm
    obtain ⟨u₂, hu₂⟩ := hex_H2
    have hu₂H : u₂ ∈ H := (Finset.mem_filter.mp hu₂).1
    have hu₂a₂ : G.Adj u₂ a₂ := ((Finset.mem_filter.mp hu₂).2).symm
    obtain ⟨_, _, q₁, hq₁_path, hq₁_len, hq₁_sub⟩ :=
      exists_path_in_H_from_ge hconnH hH2 (by omega : 1 ≤ σ - 1) hdegH1 hu₁H
    obtain ⟨_, _, q₂, hq₂_path, hq₂_len, hq₂_sub⟩ :=
      exists_path_in_H_from_ge hconnH hH2 (by omega : 1 ≤ σ - 1) hdegH1 hu₂H
    have hi₁_ge : (σ - 1) + 1 ≤ i₁ :=
      longestPath_index_ge_pathLen_add_one hmax hp hlen hq₁_path
        (fun z hz => complComp_disjoint_support (hq₁_sub z hz)) (by omega) hu₁a₁ |> fun hh => by omega
    have hi₂_le : i₂ + (σ - 1) + 1 ≤ p.length :=
      longestPath_index_add_pathLen_add_one_le hmax hp hlen hq₂_path
        (fun z hz => complComp_disjoint_support (hq₂_sub z hz)) (by omega) hu₂a₂ |> fun hh => by omega
    have hW_le := card_W_le_of_disjoint_attach G h hσ (by omega) hconnH ha₁₂ ha₁H ha₂H hsep
      (fun u hu ⟨h1, h2⟩ => hcomm u hu h1 h2)
      ⟨u₁, Finset.mem_filter.mpr ⟨hu₁H, hu₁a₁.symm⟩⟩
      ⟨u₂, Finset.mem_filter.mpr ⟨hu₂H, hu₂a₂.symm⟩⟩
      hdegH1 hE1_H hE2_H
    dsimp only [W, σ] at hW_lower hW_le
    omega

end TwoAttachComp

end Wowii189
