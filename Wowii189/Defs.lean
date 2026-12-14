module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Tactic

/-!
# Core Definitions and Basic Lemmas for Written on the Wall II — Conjecture 189

Exact formalization of DeLaVina's invariants `secondSmallestDegree` ($\sigma(G)$) and
`distEven` ($\operatorname{dist}_{\mathrm{even}}(v)$), matching `FormalConjecturesForMathlib`,
together with foundational counting bounds used across the repository.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a finite simple graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The second-smallest degree `σ(G)` of `G`'s nondecreasing degree sequence
(`0` conventionally if `|V| ≤ 1`). -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- The number of vertices at even shortest-path distance from `v` in `G`
(distance `0` is even, so `v` itself is always counted). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end Definitions

section BasicLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem distEven_le_of_hyp (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (v : α) :
    distEven G v ≤ 1 + secondSmallestDegree G :=
  le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) hσ

theorem card_pos_even_dist_le_sigma (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G) (v : α) :
    (Finset.univ.filter fun w => w ≠ v ∧ Even (G.dist v w)).card ≤ secondSmallestDegree G := by
  classical
  have hde := distEven_le_of_hyp G hσ v
  unfold distEven at hde
  have hv_mem : v ∈ Finset.univ.filter (fun w => Even (G.dist v w)) := by
    simp [SimpleGraph.dist_self]
  have hsub : insert v (Finset.univ.filter fun w => w ≠ v ∧ Even (G.dist v w)) ⊆
      Finset.univ.filter fun w => Even (G.dist v w) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv_mem
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw').2.2⟩
  have hv_nmem : v ∉ Finset.univ.filter (fun w => w ≠ v ∧ Even (G.dist v w)) := by
    simp
  have hcard : 1 + (Finset.univ.filter fun w => w ≠ v ∧ Even (G.dist v w)).card ≤
      1 + secondSmallestDegree G := by
    calc
      1 + (Finset.univ.filter fun w => w ≠ v ∧ Even (G.dist v w)).card
          = (insert v (Finset.univ.filter fun w => w ≠ v ∧ Even (G.dist v w))).card := by
            rw [Finset.card_insert_of_notMem hv_nmem, add_comm]
      _ ≤ (Finset.univ.filter fun w => Even (G.dist v w)).card := Finset.card_le_card hsub
      _ ≤ 1 + secondSmallestDegree G := by simpa using hde
  omega

omit [DecidableEq α] in
theorem card_degree_lt_sigma_le_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : α => G.degree v < secondSmallestDegree G).card ≤ 1 := by
  classical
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
  rw [hb]
  have hsorted : ds.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  rw [hds, List.pairwise_cons] at hsorted
  have hb_tail : (b :: tail).Pairwise (· ≤ ·) := hsorted.2
  rw [List.pairwise_cons] at hb_tail
  have hge_b : ∀ x ∈ b :: tail, b ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · exact le_rfl
    · exact hb_tail.1 x hx_tail
  have hfilt_tail : (b :: tail).filter (fun d => decide (d < b)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [hge_b x hx]
  have hfilt_ds : (ds.filter (fun d => decide (d < b))).length ≤ 1 := by
    rw [hds, List.filter_cons, hfilt_tail]
    by_cases hab : a < b <;> simp [hab]
  have hmult : ((Finset.univ.val.map fun v : α => G.degree v).filter (fun d => d < b)).card =
      (ds.filter (fun d => decide (d < b))).length := by
    have hsort_eq : (ds : Multiset ℕ) = Finset.univ.val.map fun v : α => G.degree v :=
      Multiset.sort_eq _ _
    rw [← hsort_eq, Multiset.filter_coe]
    simp
  have hfin : (Finset.univ.filter fun v : α => G.degree v < b).card =
      ((Finset.univ.val.map fun v : α => G.degree v).filter (fun d => d < b)).card := by
    change (Finset.univ.val.filter fun v : α => G.degree v < b).card = _
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  omega

omit [DecidableEq α] in
theorem secondSmallestDegree_pos_of_connected [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) :
    0 < secondSmallestDegree G := by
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
  rw [hb]
  have hb_mem : b ∈ ds := by simp [hds]
  have hb_map : b ∈ Finset.univ.val.map fun v : α => G.degree v := by
    simpa [ds, degreeSequence] using hb_mem
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hb_map
  exact hG.preconnected.degree_pos_of_nontrivial v

omit [DecidableEq α] in
theorem exists_distinct_degree_one_of_secondSmallestDegree_eq_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : secondSmallestDegree G = 1) :
    ∃ x y : α, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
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
  have hb : b = 1 := by simpa [secondSmallestDegree, ds, hds] using hσ
  have hsorted : ds.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hab : a ≤ b := by
    rw [hds, List.pairwise_cons] at hsorted
    exact hsorted.1 b (by simp)
  have ha_mem : a ∈ ds := by simp [hds]
  have ha_pos : 0 < a := by
    have ha_map : a ∈ Finset.univ.val.map fun v : α => G.degree v := by
      simpa [ds, degreeSequence] using ha_mem
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha_map
    exact hG.preconnected.degree_pos_of_nontrivial v
  have ha : a = 1 := by omega
  have hcount : 2 ≤ ds.count 1 := by
    simp [hds, ha, hb]
  have hmcount : 2 ≤ (Finset.univ.val.map fun v : α => G.degree v).count 1 := by
    have hsort_eq : (ds : Multiset ℕ) = Finset.univ.val.map fun v : α => G.degree v :=
      Multiset.sort_eq _ _
    simpa [← hsort_eq] using hcount
  have hcard : 2 ≤ (Finset.univ.filter fun v : α => G.degree v = 1).card := by
    have hfilt : ((Finset.univ.val.map fun v : α => G.degree v).filter (· = 1)).card =
        (Finset.univ.val.map fun v : α => G.degree v).count 1 := by
      simpa [eq_comm] using
        (Multiset.count_eq_card_filter_eq (Finset.univ.val.map fun v : α => G.degree v) 1).symm
    have hcard_eq : (Finset.univ.filter fun v : α => G.degree v = 1).card =
        ((Finset.univ.val.map fun v : α => G.degree v).filter (· = 1)).card := by
      change (Finset.univ.val.filter fun v : α => G.degree v = 1).card = _
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  exact ⟨x, y, hxy, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩

omit [DecidableEq α] in
theorem secondSmallestDegree_eq_of_counts [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {d : ℕ}
    (hlt : (Finset.univ.filter fun v : α => G.degree v < d).card ≤ 1)
    (hle : 2 ≤ (Finset.univ.filter fun v : α => G.degree v ≤ d).card) :
    secondSmallestDegree G = d := by
  classical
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
  have hb : secondSmallestDegree G = b := by simp [secondSmallestDegree, ds, hds]
  have hsorted : ds.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hab : a ≤ b := by
    rw [hds, List.pairwise_cons] at hsorted
    exact hsorted.1 b (by simp)
  have hsort_eq : (ds : Multiset ℕ) = Finset.univ.val.map fun v : α => G.degree v :=
    Multiset.sort_eq _ _
  have hmult_lt : (ds.filter (fun x => decide (x < d))).length =
      (Finset.univ.filter fun v : α => G.degree v < d).card := by
    have h1 : (Finset.univ.filter fun v : α => G.degree v < d).card =
        ((Finset.univ.val.map fun v : α => G.degree v).filter (fun x => x < d)).card := by
      change (Finset.univ.val.filter fun v : α => G.degree v < d).card = _
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, ← hsort_eq, Multiset.filter_coe]
    simp
  have hmult_le : (ds.filter (fun x => decide (x ≤ d))).length =
      (Finset.univ.filter fun v : α => G.degree v ≤ d).card := by
    have h1 : (Finset.univ.filter fun v : α => G.degree v ≤ d).card =
        ((Finset.univ.val.map fun v : α => G.degree v).filter (fun x => x ≤ d)).card := by
      change (Finset.univ.val.filter fun v : α => G.degree v ≤ d).card = _
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, ← hsort_eq, Multiset.filter_coe]
    simp
  have hd_le_b : d ≤ b := by
    by_contra hblt
    push Not at hblt
    have hlt2 : 2 ≤ (ds.filter (fun x => decide (x < d))).length := by
      rw [hds, List.filter_cons, List.filter_cons]
      have ha_lt : a < d := by omega
      simp [ha_lt, hblt]
    omega
  have hb_le_d : b ≤ d := by
    by_contra hdlt
    push Not at hdlt
    rw [hds, List.pairwise_cons] at hsorted
    have hb_tail := hsorted.2
    rw [List.pairwise_cons] at hb_tail
    have hgt_tail : (b :: tail).filter (fun x => decide (x ≤ d)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · simp [hdlt]
      · have hbx := hb_tail.1 x hxt
        simp [show d < x by omega]
    have hle1 : (ds.filter (fun x => decide (x ≤ d))).length ≤ 1 := by
      rw [hds, List.filter_cons, hgt_tail]
      by_cases had : a ≤ d <;> simp [had]
    omega
  rw [hb]
  omega

end BasicLemmas

end Wowii189
