module

public import Wowii189.ComponentBounds

/-!
# Tight Outside Vertex Elimination (`deg(w) = σ(G) - 1`)

Formalizes the universal structural reduction when a longest path `P` misses a unique
outside vertex `w` of degree `σ(G) - 1` (all neighbors on `P`), and rules out `σ(G) ∈ {3, 4, 5}`:

1. `TightABSystem d`: the pure finite `(A, B)`-system (`|A| = d`, `|B| = d + 1`) extracted
   from `w`'s contiguous path neighbors `A` and second neighbors `B = N_2(w)`.
2. Universal bounds on `TightABSystem d`: `card_NB_ge_card_add_one`, `card_S_lt_d`,
   and `card_S_ne_d_sub_one` (`|S(b)| ≠ d - 1` for `d ≥ 3`).
3. Exact elimination for `d ∈ {2, 3, 4}`:
   `TightABSystem.not_exists_d_eq_two`, `TightABSystem.not_exists_d_eq_three`,
   `TightABSystem.not_exists_d_eq_four`.
4. Graph reduction & main theorem:
   `tight_outside_construct_ABSystem` and `not_tight_outside_of_sigma_le_five`.
-/

@[expose] public section

namespace Wowii189

open SimpleGraph

section TightABSystem

open scoped Classical

/-- Abstract combinatorial core of a tight outside vertex `w` (`deg(w) = σ - 1 = d`)
whose `d` neighbors on a longest path `P` force an alternating `B_0 - A_0 - B_1 - ... - B_d`
block of `d + 1` vertices in `B = N_2(w)`. -/
structure TightABSystem (d : ℕ) where
  adjA : Fin d → Fin d → Prop
  adjA_symm : ∀ i j, adjA i j → adjA j i
  adjA_irrefl : ∀ i, ¬ adjA i i
  adjB : Fin d → Fin (d + 1) → Prop
  path_left : ∀ i : Fin d, adjB i i.castSucc
  path_right : ∀ i : Fin d, adjB i i.succ
  deg_ge : ∀ i : Fin d,
    (Finset.univ.filter fun j => adjA i j).card +
    (Finset.univ.filter fun b => adjB i b).card ≥ d
  n2_le : ∀ b : Fin (d + 1), 1 ≤ b.val → b.val < d →
    (Finset.univ.filter fun b' => ∃ i : Fin d, adjB i b ∧ adjB i b').card +
    (Finset.univ.filter fun j : Fin d => ¬ adjB j b ∧ ∃ i : Fin d, adjB i b ∧ adjA i j).card ≤ d

namespace TightABSystem

variable {d : ℕ} (T : TightABSystem d)

/-- `T.S b` is the set of `A`-neighbors of `b ∈ B`. -/
noncomputable def S (b : Fin (d + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun i => T.adjB i b

/-- `T.NB X` is the `B`-neighborhood of `X ⊆ A`. -/
noncomputable def NB (X : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun b => ∃ i ∈ X, T.adjB i b

/-- `T.NA_out X` is the set of vertices in `A \ X` adjacent to `X`. -/
noncomputable def NA_out (X : Finset (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter fun j => j ∉ X ∧ ∃ i ∈ X, T.adjA i j

lemma mem_S {b : Fin (d + 1)} {i : Fin d} : i ∈ T.S b ↔ T.adjB i b := by
  simp [S]

lemma mem_NB {X : Finset (Fin d)} {b : Fin (d + 1)} :
    b ∈ T.NB X ↔ ∃ i ∈ X, T.adjB i b := by
  simp [NB]

lemma mem_NA_out {X : Finset (Fin d)} {j : Fin d} :
    j ∈ T.NA_out X ↔ j ∉ X ∧ ∃ i ∈ X, T.adjA i j := by
  simp [NA_out]

lemma n2_bound {b : Fin (d + 1)} (hb1 : 1 ≤ b.val) (hbd : b.val < d) :
    (T.NB (T.S b)).card + (T.NA_out (T.S b)).card ≤ d := by
  have h1 : T.NB (T.S b) = Finset.univ.filter fun b' => ∃ i : Fin d, T.adjB i b ∧ T.adjB i b' := by
    ext b'
    simp only [mem_NB, mem_S, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : T.NA_out (T.S b) =
      Finset.univ.filter fun j : Fin d => ¬ T.adjB j b ∧ ∃ i : Fin d, T.adjB i b ∧ T.adjA i j := by
    ext j
    simp only [mem_NA_out, mem_S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2]
  exact T.n2_le b hb1 hbd

lemma card_NB_ge_card_add_one {X : Finset (Fin d)} (hX : X.Nonempty) :
    X.card + 1 ≤ (T.NB X).card := by
  let imax := X.max' hX
  have himax_mem : imax ∈ X := Finset.max'_mem X hX
  have hsub : insert imax.succ (X.image Fin.castSucc) ⊆ T.NB X := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (T.mem_NB).mpr ⟨imax, himax_mem, T.path_right imax⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb'
      exact (T.mem_NB).mpr ⟨i, hi, T.path_left i⟩
  have hnot : imax.succ ∉ X.image Fin.castSucc := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hle : i.val ≤ imax.val := Finset.le_max' X i hi
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castSucc, Fin.val_succ] at hval
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective X (Fin.castSucc_injective (n := d))] at hc
  exact hc

lemma card_S_ge_two {b : Fin (d + 1)} (hb1 : 1 ≤ b.val) (hbd : b.val < d) :
    2 ≤ (T.S b).card := by
  let aL : Fin d := ⟨b.val - 1, by omega⟩
  let aR : Fin d := ⟨b.val, by omega⟩
  have hne : aL ≠ aR := fun heq => by
    have hval := congrArg Fin.val heq
    simp only [aL, aR] at hval
    omega
  have haL : aL ∈ T.S b := by
    rw [mem_S]
    have hstep : aL.succ = b := Fin.ext (by simp [aL]; omega)
    exact hstep ▸ T.path_right aL
  have haR : aR ∈ T.S b := by
    rw [mem_S]
    have hstep : aR.castSucc = b := Fin.ext (by simp [aR])
    exact hstep ▸ T.path_left aR
  have hsub : ({aL, aR} : Finset (Fin d)) ⊆ T.S b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact haL
    · rw [Finset.mem_singleton.mp hx']; exact haR
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at hc

lemma card_S_lt_d {b : Fin (d + 1)} (hb1 : 1 ≤ b.val) (hbd : b.val < d) :
    (T.S b).card < d := by
  by_contra hge
  have hS_ne : (T.S b).Nonempty := Finset.card_pos.mp (by have := T.card_S_ge_two hb1 hbd; omega)
  have h1 := T.card_NB_ge_card_add_one hS_ne
  have h2 := T.n2_bound hb1 hbd
  omega

theorem not_exists_d_eq_two : IsEmpty (TightABSystem 2) := by
  refine ⟨fun T => ?_⟩
  let b : Fin 3 := ⟨1, by omega⟩
  have h1 := T.card_S_ge_two (b := b) (by decide) (by decide)
  have h2 := T.card_S_lt_d (b := b) (by decide) (by decide)
  omega

theorem card_S_ne_d_sub_one (hd3 : 3 ≤ d) {b : Fin (d + 1)}
    (hb1 : 1 ≤ b.val) (hbd : b.val < d) :
    (T.S b).card ≠ d - 1 := by
  intro hcard
  have hS_ne : (T.S b).Nonempty := Finset.card_pos.mp (by omega)
  have hNB_ge := T.card_NB_ge_card_add_one hS_ne
  have hn2 := T.n2_bound hb1 hbd
  have hNA_zero : (T.NA_out (T.S b)).card = 0 := by omega
  have hNA_empty : T.NA_out (T.S b) = ∅ := Finset.card_eq_zero.mp hNA_zero
  have hex_miss : ∃ astar : Fin d, astar ∉ T.S b := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ T.S b := fun x _ => hall x
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨astar, hastar_nmem⟩ := hex_miss
  have hS_eq : T.S b = Finset.univ.erase astar := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun heq => hastar_nmem (heq ▸ hx), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  have hadjA_none : ∀ j : Fin d, ¬ T.adjA astar j := by
    intro j hadj
    have hj_ne : j ≠ astar := fun heq => T.adjA_irrefl astar (heq ▸ hadj)
    have hj_S : j ∈ T.S b := by
      rw [hS_eq]
      exact Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
    have hastar_mem : astar ∈ T.NA_out (T.S b) :=
      (T.mem_NA_out).mpr ⟨hastar_nmem, j, hj_S, T.adjA_symm _ _ hadj⟩
    rw [hNA_empty] at hastar_mem
    simp at hastar_mem
  have hdegA_0 : (Finset.univ.filter fun j => T.adjA astar j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    exact hadjA_none j
  have hdegB_ge : d ≤ (Finset.univ.filter fun b' => T.adjB astar b').card := by
    have := T.deg_ge astar
    omega
  have hastar_nb : ¬ T.adjB astar b := fun h => hastar_nmem ((T.mem_S).mpr h)
  have hNB_astar : Finset.univ.filter (fun b' => T.adjB astar b') = Finset.univ.erase b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b' hb'
      exact Finset.mem_erase.mpr
        ⟨fun heq => hastar_nb (heq ▸ (Finset.mem_filter.mp hb').2), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  have hadjB_all : ∀ b' : Fin (d + 1), b' ≠ b → T.adjB astar b' := by
    intro b' hne
    have hmem : b' ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← hNB_astar] at hmem
    exact (Finset.mem_filter.mp hmem).2
  let b' : Fin (d + 1) := if b.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hb'_bounds : 1 ≤ b'.val ∧ b'.val < d := by
    by_cases hb1eq : b.val = 1
    · simp only [b', hb1eq, ↓reduceIte]; omega
    · simp only [b', hb1eq, ↓reduceIte]; omega
  have hb'_ne : b' ≠ b := by
    by_cases hb1eq : b.val = 1
    · simp only [b', hb1eq, ↓reduceIte]
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    · simp only [b', hb1eq, ↓reduceIte]
      intro heq
      exact hb1eq (congrArg Fin.val heq).symm
  have hastar_S' : astar ∈ T.S b' := (T.mem_S).mpr (hadjB_all b' hb'_ne)
  have hS'_card := T.card_S_ge_two hb'_bounds.1 hb'_bounds.2
  obtain ⟨a', ha'_S', ha'_ne⟩ : ∃ a' ∈ T.S b', a' ≠ astar := by
    by_contra hnone
    push Not at hnone
    have hsub : T.S b' ⊆ {astar} := fun x hx => Finset.mem_singleton.mpr (hnone x hx)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  have ha'_S : a' ∈ T.S b := by
    rw [hS_eq]
    exact Finset.mem_erase.mpr ⟨ha'_ne, Finset.mem_univ _⟩
  have hNB'_univ : T.NB (T.S b') = Finset.univ := by
    ext x
    simp only [mem_NB, Finset.mem_univ, iff_true]
    by_cases hxb : x = b
    · exact ⟨a', ha'_S', hxb ▸ (T.mem_S).mp ha'_S⟩
    · exact ⟨astar, hastar_S', hadjB_all x hxb⟩
  have hn2' := T.n2_bound hb'_bounds.1 hb'_bounds.2
  rw [hNB'_univ, Finset.card_univ, Fintype.card_fin] at hn2'
  omega

theorem not_exists_d_eq_three : IsEmpty (TightABSystem 3) := by
  refine ⟨fun T => ?_⟩
  let b : Fin 4 := ⟨1, by omega⟩
  have h1 := T.card_S_ge_two (b := b) (by decide) (by decide)
  have h2 := T.card_S_lt_d (b := b) (by decide) (by decide)
  have h3 := T.card_S_ne_d_sub_one (by omega) (b := b) (by decide) (by decide)
  omega

theorem not_exists_d_eq_four : IsEmpty (TightABSystem 4) := by
  refine ⟨fun T => ?_⟩
  have hS_pair : ∀ b : Fin 5, 1 ≤ b.val → b.val < 4 → (T.S b).card = 2 := fun b hb1 hb4 => by
    have hge := T.card_S_ge_two hb1 hb4
    have hlt := T.card_S_lt_d hb1 hb4
    have hne := T.card_S_ne_d_sub_one (by omega) hb1 hb4
    omega
  have hS1 : T.S 1 = {0, 1} := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [hS_pair 1 (by decide) (by decide)]; decide)
    by_contra hnot
    have hpair_sub : ({0, 1} : Finset (Fin 4)) ⊆ T.S 1 := by
      intro x hx
      fin_cases hx
      · simpa [mem_S] using T.path_right 0
      · simpa [mem_S] using T.path_left 1
    have hsub3 : insert i {0, 1} ⊆ T.S 1 := Finset.insert_subset_iff.mpr ⟨hi, hpair_sub⟩
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (by decide)] at hc
    have h2 := hS_pair 1 (by decide) (by decide)
    omega
  have hS2 : T.S 2 = {1, 2} := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [hS_pair 2 (by decide) (by decide)]; decide)
    by_contra hnot
    have hpair_sub : ({1, 2} : Finset (Fin 4)) ⊆ T.S 2 := by
      intro x hx
      fin_cases hx
      · simpa [mem_S] using T.path_right 1
      · simpa [mem_S] using T.path_left 2
    have hsub3 : insert i {1, 2} ⊆ T.S 2 := Finset.insert_subset_iff.mpr ⟨hi, hpair_sub⟩
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (by decide)] at hc
    have h2 := hS_pair 2 (by decide) (by decide)
    omega
  have hS3 : T.S 3 = {2, 3} := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [hS_pair 3 (by decide) (by decide)]; decide)
    by_contra hnot
    have hpair_sub : ({2, 3} : Finset (Fin 4)) ⊆ T.S 3 := by
      intro x hx
      fin_cases hx
      · simpa [mem_S] using T.path_right 2
      · simpa [mem_S] using T.path_left 3
    have hsub3 : insert i {2, 3} ⊆ T.S 3 := Finset.insert_subset_iff.mpr ⟨hi, hpair_sub⟩
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (by decide)] at hc
    have h2 := hS_pair 3 (by decide) (by decide)
    omega
  have hnot13 : ¬ T.adjB 1 3 := fun h => by
    have hm : (1 : Fin 4) ∈ T.S 3 := (T.mem_S).mpr h
    rw [hS3] at hm; simp at hm
  have hnot21 : ¬ T.adjB 2 1 := fun h => by
    have hm : (2 : Fin 4) ∈ T.S 1 := (T.mem_S).mpr h
    rw [hS1] at hm; simp at hm
  have hn14 : ¬ T.adjB 1 4 := by
    intro h14
    have hNB1_sub : ({0, 1, 2, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 1) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨0, by rw [hS1]; simp, T.path_left 0⟩
      · exact ⟨0, by rw [hS1]; simp, T.path_right 0⟩
      · exact ⟨1, by rw [hS1]; simp, T.path_right 1⟩
      · exact ⟨1, by rw [hS1]; simp, h14⟩
    have hn2_1 := T.n2_bound (b := 1) (by decide) (by decide)
    have hc1 : 4 ≤ (T.NB (T.S 1)).card := by
      simpa using Finset.card_le_card hNB1_sub
    have hNA1_empty : T.NA_out (T.S 1) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn12 : ¬ T.adjA 1 2 := fun h => by
      have hm : (2 : Fin 4) ∈ T.NA_out (T.S 1) :=
        (T.mem_NA_out).mpr ⟨by rw [hS1]; simp, 1, by rw [hS1]; simp, h⟩
      rw [hNA1_empty] at hm; simp at hm
    have hn13 : ¬ T.adjA 1 3 := fun h => by
      have hm : (3 : Fin 4) ∈ T.NA_out (T.S 1) :=
        (T.mem_NA_out).mpr ⟨by rw [hS1]; simp, 1, by rw [hS1]; simp, h⟩
      rw [hNA1_empty] at hm; simp at hm
    have hNB2_sub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 2) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨1, by rw [hS2]; simp, T.path_left 1⟩
      · exact ⟨1, by rw [hS2]; simp, T.path_right 1⟩
      · exact ⟨2, by rw [hS2]; simp, T.path_right 2⟩
      · exact ⟨1, by rw [hS2]; simp, h14⟩
    have hn2_2 := T.n2_bound (b := 2) (by decide) (by decide)
    have hc2 : 4 ≤ (T.NB (T.S 2)).card := by
      simpa using Finset.card_le_card hNB2_sub
    have hNA2_empty : T.NA_out (T.S 2) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn10 : ¬ T.adjA 1 0 := fun h => by
      have hm : (0 : Fin 4) ∈ T.NA_out (T.S 2) :=
        (T.mem_NA_out).mpr ⟨by rw [hS2]; simp, 1, by rw [hS2]; simp, h⟩
      rw [hNA2_empty] at hm; simp at hm
    have hnB10 : ¬ T.adjB 1 0 := fun h => by
      have hm : (0 : Fin 5) ∈ T.NB (T.S 2) := (T.mem_NB).mpr ⟨1, by rw [hS2]; simp, h⟩
      have h5 : insert (0 : Fin 5) {1, 2, 3, 4} ⊆ T.NB (T.S 2) :=
        Finset.insert_subset_iff.mpr ⟨hm, hNB2_sub⟩
      have hc5 : 5 ≤ (T.NB (T.S 2)).card := by
        have hc := Finset.card_le_card h5
        rw [Finset.card_insert_of_notMem (by decide),
            (by decide : ({1, 2, 3, 4} : Finset (Fin 5)).card = 4)] at hc
        exact hc
      omega
    have hA1_0 : (Finset.univ.filter fun j => T.adjA 1 j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; fin_cases j <;> simp [hn10, T.adjA_irrefl 1, hn12, hn13]
    have hB1_sub : (Finset.univ.filter fun b => T.adjB 1 b) ⊆ {1, 2, 4} := by
      intro b hb
      have hadj := (Finset.mem_filter.mp hb).2
      fin_cases b <;> simp_all
    have hdeg1 := T.deg_ge 1
    have hB1_le : (Finset.univ.filter fun b => T.adjB 1 b).card ≤ 3 :=
      (Finset.card_le_card hB1_sub).trans (by decide)
    omega
  have hn20 : ¬ T.adjB 2 0 := by
    intro h20
    have hNB3_sub : ({0, 2, 3, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 3) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨2, by rw [hS3]; simp, h20⟩
      · exact ⟨2, by rw [hS3]; simp, T.path_left 2⟩
      · exact ⟨2, by rw [hS3]; simp, T.path_right 2⟩
      · exact ⟨3, by rw [hS3]; simp, T.path_right 3⟩
    have hn2_3 := T.n2_bound (b := 3) (by decide) (by decide)
    have hc3 : 4 ≤ (T.NB (T.S 3)).card := by
      simpa using Finset.card_le_card hNB3_sub
    have hNA3_empty : T.NA_out (T.S 3) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn2_0 : ¬ T.adjA 2 0 := fun h => by
      have hm : (0 : Fin 4) ∈ T.NA_out (T.S 3) :=
        (T.mem_NA_out).mpr ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h⟩
      rw [hNA3_empty] at hm; simp at hm
    have hn2_1 : ¬ T.adjA 2 1 := fun h => by
      have hm : (1 : Fin 4) ∈ T.NA_out (T.S 3) :=
        (T.mem_NA_out).mpr ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h⟩
      rw [hNA3_empty] at hm; simp at hm
    have hNB2_sub : ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ T.NB (T.S 2) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨2, by rw [hS2]; simp, h20⟩
      · exact ⟨1, by rw [hS2]; simp, T.path_left 1⟩
      · exact ⟨1, by rw [hS2]; simp, T.path_right 1⟩
      · exact ⟨2, by rw [hS2]; simp, T.path_right 2⟩
    have hn2_2 := T.n2_bound (b := 2) (by decide) (by decide)
    have hc2 : 4 ≤ (T.NB (T.S 2)).card := by
      simpa using Finset.card_le_card hNB2_sub
    have hNA2_empty : T.NA_out (T.S 2) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn2_3a : ¬ T.adjA 2 3 := fun h => by
      have hm : (3 : Fin 4) ∈ T.NA_out (T.S 2) :=
        (T.mem_NA_out).mpr ⟨by rw [hS2]; simp, 2, by rw [hS2]; simp, h⟩
      rw [hNA2_empty] at hm; simp at hm
    have hnB24 : ¬ T.adjB 2 4 := fun h => by
      have hm : (4 : Fin 5) ∈ T.NB (T.S 2) := (T.mem_NB).mpr ⟨2, by rw [hS2]; simp, h⟩
      have h5 : insert (4 : Fin 5) {0, 1, 2, 3} ⊆ T.NB (T.S 2) :=
        Finset.insert_subset_iff.mpr ⟨hm, hNB2_sub⟩
      have hc5 : 5 ≤ (T.NB (T.S 2)).card := by
        have hc := Finset.card_le_card h5
        rw [Finset.card_insert_of_notMem (by decide),
            (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4)] at hc
        exact hc
      omega
    have hA2_0 : (Finset.univ.filter fun j => T.adjA 2 j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; fin_cases j <;> simp [hn2_0, hn2_1, T.adjA_irrefl 2, hn2_3a]
    have hB2_sub : (Finset.univ.filter fun b => T.adjB 2 b) ⊆ {0, 2, 3} := by
      intro b hb
      have hadj := (Finset.mem_filter.mp hb).2
      fin_cases b <;> simp_all
    have hdeg2 := T.deg_ge 2
    have hB2_le : (Finset.univ.filter fun b => T.adjB 2 b).card ≤ 3 :=
      (Finset.card_le_card hB2_sub).trans (by decide)
    omega
  have hNB2_base : ({1, 2, 3} : Finset (Fin 5)) ⊆ T.NB (T.S 2) := by
    intro b hb; rw [mem_NB]
    fin_cases hb
    · exact ⟨1, by rw [hS2]; simp, T.path_left 1⟩
    · exact ⟨1, by rw [hS2]; simp, T.path_right 1⟩
    · exact ⟨2, by rw [hS2]; simp, T.path_right 2⟩
  have hn_both : ¬ (T.adjB 1 0 ∧ T.adjB 2 4) := by
    rintro ⟨h10, h24⟩
    have hNB2_all : ({0, 1, 2, 3, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 2) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨1, by rw [hS2]; simp, h10⟩
      · exact ⟨1, by rw [hS2]; simp, T.path_left 1⟩
      · exact ⟨1, by rw [hS2]; simp, T.path_right 1⟩
      · exact ⟨2, by rw [hS2]; simp, T.path_right 2⟩
      · exact ⟨2, by rw [hS2]; simp, h24⟩
    have hc5 : 5 ≤ (T.NB (T.S 2)).card := by
      simpa using Finset.card_le_card hNB2_all
    have hn2_2 := T.n2_bound (b := 2) (by decide) (by decide)
    omega
  have h10 : T.adjB 1 0 := by
    by_contra hn10
    have hB1_sub : (Finset.univ.filter fun b => T.adjB 1 b) ⊆ {1, 2} := by
      intro b hb
      have hadj := (Finset.mem_filter.mp hb).2
      fin_cases b <;> simp_all
    have hB1_le : (Finset.univ.filter fun b => T.adjB 1 b).card ≤ 2 :=
      (Finset.card_le_card hB1_sub).trans (by decide)
    have hdeg1 := T.deg_ge 1
    have hA1_ge2 : 2 ≤ (Finset.univ.filter fun j => T.adjA 1 j).card := by omega
    have h10a : T.adjA 1 0 := by
      by_contra hn10a
      have hA1_sub : (Finset.univ.filter fun j => T.adjA 1 j) ⊆ {2, 3} := by
        intro j hj
        have hadj := (Finset.mem_filter.mp hj).2
        fin_cases j
        · exact absurd hadj hn10a
        · exact absurd hadj (T.adjA_irrefl 1)
        · simp
        · simp
      have hA1_eq : Finset.univ.filter (fun j => T.adjA 1 j) = {2, 3} :=
        Finset.eq_of_subset_of_card_le hA1_sub (by simpa using hA1_ge2)
      have h2_mem : T.adjA 1 2 := by
        have : (2 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 1 j) := by rw [hA1_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have h3_mem : T.adjA 1 3 := by
        have : (3 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 1 j) := by rw [hA1_eq]; simp
        exact (Finset.mem_filter.mp this).2
      have hNB1_sub : ({0, 1, 2} : Finset (Fin 5)) ⊆ T.NB (T.S 1) := by
        intro b hb; rw [mem_NB]
        fin_cases hb
        · exact ⟨0, by rw [hS1]; simp, T.path_left 0⟩
        · exact ⟨0, by rw [hS1]; simp, T.path_right 0⟩
        · exact ⟨1, by rw [hS1]; simp, T.path_right 1⟩
      have hNA1_sub : ({2, 3} : Finset (Fin 4)) ⊆ T.NA_out (T.S 1) := by
        intro j hj; rw [mem_NA_out]
        fin_cases hj
        · exact ⟨by rw [hS1]; simp, 1, by rw [hS1]; simp, h2_mem⟩
        · exact ⟨by rw [hS1]; simp, 1, by rw [hS1]; simp, h3_mem⟩
      have hn2_1 := T.n2_bound (b := 1) (by decide) (by decide)
      have hcB : 3 ≤ (T.NB (T.S 1)).card := by simpa using Finset.card_le_card hNB1_sub
      have hcA : 2 ≤ (T.NA_out (T.S 1)).card := by simpa using Finset.card_le_card hNA1_sub
      omega
    have h0_NA2 : (0 : Fin 4) ∈ T.NA_out (T.S 2) :=
      (T.mem_NA_out).mpr ⟨by rw [hS2]; simp, 1, by rw [hS2]; simp, h10a⟩
    have hn2_2 := T.n2_bound (b := 2) (by decide) (by decide)
    have hcNB2 : 3 ≤ (T.NB (T.S 2)).card := by simpa using Finset.card_le_card hNB2_base
    have hcNA2 : 1 ≤ (T.NA_out (T.S 2)).card := Finset.card_pos.mpr ⟨0, h0_NA2⟩
    have hn24 : ¬ T.adjB 2 4 := fun h24 => by
      have hm4 : (4 : Fin 5) ∈ T.NB (T.S 2) := (T.mem_NB).mpr ⟨2, by rw [hS2]; simp, h24⟩
      have h4 : insert (4 : Fin 5) {1, 2, 3} ⊆ T.NB (T.S 2) :=
        Finset.insert_subset_iff.mpr ⟨hm4, hNB2_base⟩
      have hc4 := Finset.card_le_card h4
      rw [Finset.card_insert_of_notMem (by decide),
          (by decide : ({1, 2, 3} : Finset (Fin 5)).card = 3)] at hc4
      omega
    have hn23a : ¬ T.adjA 2 3 := fun h23 => by
      have h3_NA2 : (3 : Fin 4) ∈ T.NA_out (T.S 2) :=
        (T.mem_NA_out).mpr ⟨by rw [hS2]; simp, 2, by rw [hS2]; simp, h23⟩
      have h2_NA : ({0, 3} : Finset (Fin 4)) ⊆ T.NA_out (T.S 2) := by
        intro j hj
        fin_cases hj <;> assumption
      have hc2_NA : 2 ≤ (T.NA_out (T.S 2)).card := by simpa using Finset.card_le_card h2_NA
      omega
    have hB2_sub : (Finset.univ.filter fun b => T.adjB 2 b) ⊆ {2, 3} := by
      intro b hb
      have hadj := (Finset.mem_filter.mp hb).2
      fin_cases b <;> simp_all
    have hB2_le : (Finset.univ.filter fun b => T.adjB 2 b).card ≤ 2 :=
      (Finset.card_le_card hB2_sub).trans (by decide)
    have hdeg2 := T.deg_ge 2
    have hA2_ge2 : 2 ≤ (Finset.univ.filter fun j => T.adjA 2 j).card := by omega
    have hA2_sub : (Finset.univ.filter fun j => T.adjA 2 j) ⊆ {0, 1} := by
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp
      · simp
      · exact absurd hadj (T.adjA_irrefl 2)
      · exact absurd hadj hn23a
    have hA2_eq : Finset.univ.filter (fun j => T.adjA 2 j) = {0, 1} :=
      Finset.eq_of_subset_of_card_le hA2_sub (by simpa using hA2_ge2)
    have h20a : T.adjA 2 0 := by
      have : (0 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 2 j) := by rw [hA2_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have h21a : T.adjA 2 1 := by
      have : (1 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 2 j) := by rw [hA2_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hNB3_sub : ({2, 3, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 3) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨2, by rw [hS3]; simp, T.path_left 2⟩
      · exact ⟨2, by rw [hS3]; simp, T.path_right 2⟩
      · exact ⟨3, by rw [hS3]; simp, T.path_right 3⟩
    have hNA3_sub : ({0, 1} : Finset (Fin 4)) ⊆ T.NA_out (T.S 3) := by
      intro j hj; rw [mem_NA_out]
      fin_cases hj
      · exact ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h20a⟩
      · exact ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h21a⟩
    have hn2_3 := T.n2_bound (b := 3) (by decide) (by decide)
    have hcNB3 : 3 ≤ (T.NB (T.S 3)).card := by simpa using Finset.card_le_card hNB3_sub
    have hcNA3 : 2 ≤ (T.NA_out (T.S 3)).card := by simpa using Finset.card_le_card hNA3_sub
    omega
  have hn24 : ¬ T.adjB 2 4 := fun h24 => hn_both ⟨h10, h24⟩
  have hB2_sub : (Finset.univ.filter fun b => T.adjB 2 b) ⊆ {2, 3} := by
    intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    fin_cases b <;> simp_all
  have hB2_le : (Finset.univ.filter fun b => T.adjB 2 b).card ≤ 2 :=
    (Finset.card_le_card hB2_sub).trans (by decide)
  have hdeg2 := T.deg_ge 2
  have hA2_ge2 : 2 ≤ (Finset.univ.filter fun j => T.adjA 2 j).card := by omega
  have h23a : T.adjA 2 3 := by
    by_contra hn23a
    have hA2_sub : (Finset.univ.filter fun j => T.adjA 2 j) ⊆ {0, 1} := by
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp
      · simp
      · exact absurd hadj (T.adjA_irrefl 2)
      · exact absurd hadj hn23a
    have hA2_eq : Finset.univ.filter (fun j => T.adjA 2 j) = {0, 1} :=
      Finset.eq_of_subset_of_card_le hA2_sub (by simpa using hA2_ge2)
    have h20a : T.adjA 2 0 := by
      have : (0 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 2 j) := by rw [hA2_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have h21a : T.adjA 2 1 := by
      have : (1 : Fin 4) ∈ Finset.univ.filter (fun j => T.adjA 2 j) := by rw [hA2_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hNB3_sub : ({2, 3, 4} : Finset (Fin 5)) ⊆ T.NB (T.S 3) := by
      intro b hb; rw [mem_NB]
      fin_cases hb
      · exact ⟨2, by rw [hS3]; simp, T.path_left 2⟩
      · exact ⟨2, by rw [hS3]; simp, T.path_right 2⟩
      · exact ⟨3, by rw [hS3]; simp, T.path_right 3⟩
    have hNA3_sub : ({0, 1} : Finset (Fin 4)) ⊆ T.NA_out (T.S 3) := by
      intro j hj; rw [mem_NA_out]
      fin_cases hj
      · exact ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h20a⟩
      · exact ⟨by rw [hS3]; simp, 2, by rw [hS3]; simp, h21a⟩
    have hn2_3 := T.n2_bound (b := 3) (by decide) (by decide)
    have hcNB3 : 3 ≤ (T.NB (T.S 3)).card := by simpa using Finset.card_le_card hNB3_sub
    have hcNA3 : 2 ≤ (T.NA_out (T.S 3)).card := by simpa using Finset.card_le_card hNA3_sub
    omega
  have hm0 : (0 : Fin 5) ∈ T.NB (T.S 2) := (T.mem_NB).mpr ⟨1, by rw [hS2]; simp, h10⟩
  have h4_NB2 : insert (0 : Fin 5) {1, 2, 3} ⊆ T.NB (T.S 2) :=
    Finset.insert_subset_iff.mpr ⟨hm0, hNB2_base⟩
  have hcNB2 : 4 ≤ (T.NB (T.S 2)).card := by
    have hc := Finset.card_le_card h4_NB2
    rw [Finset.card_insert_of_notMem (by decide),
        (by decide : ({1, 2, 3} : Finset (Fin 5)).card = 3)] at hc
    exact hc
  have h3_NA2 : (3 : Fin 4) ∈ T.NA_out (T.S 2) :=
    (T.mem_NA_out).mpr ⟨by rw [hS2]; simp, 2, by rw [hS2]; simp, h23a⟩
  have hcNA2 : 1 ≤ (T.NA_out (T.S 2)).card := Finset.card_pos.mpr ⟨3, h3_NA2⟩
  have hn2_2 := T.n2_bound (b := 2) (by decide) (by decide)
  omega

end TightABSystem

end TightABSystem

/-! ## Section 3: Reduction from Tight Outside Vertex to `TightABSystem` -/

section TightOutsideReduction

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma tight_outside_block [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) (hN_w : ∀ v : α, G.Adj w v → v ∈ p.support)
    (hdeg_w : G.degree w = secondSmallestDegree G - 1) :
    ∃ s : ℕ, 1 ≤ s ∧ s - 1 + 2 * (secondSmallestDegree G - 1) ≤ p.length ∧
      ((Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)) =
        (Finset.range (secondSmallestDegree G - 1)).image (fun r => s + 2 * r) ∧
      secondNeighbors G w =
        (Finset.range (secondSmallestDegree G)).image (fun r => p.getVert (s - 1 + 2 * r)) := by
  classical
  let σ := secondSmallestDegree G
  let d := σ - 1
  have hd2 : 2 ≤ d := by omega
  let I := (Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)
  have hP_eq : pathNbrs G p w = G.neighborFinset w := by
    ext v
    simp only [mem_pathNbrs, G.mem_neighborFinset, and_iff_left_iff_imp]
    exact hN_w v
  have hI_card : I.card = d := by
    rw [card_pathNbrs_eq_filter_index hp w, hP_eq, G.card_neighborFinset_eq_degree, hdeg_w]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hI_bounds : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have h0 : i ≠ 0 := fun h0 =>
      longestPath_not_adj_start_of_not_mem hmax hp hlen hw ((h0 ▸ Walk.getVert_zero p) ▸ hm.2)
    have hL : i ≠ p.length := fun hL =>
      longestPath_not_adj_end_of_not_mem hmax hp hlen hw ((hL ▸ Walk.getVert_length p) ▸ hm.2)
    omega
  have hI_no_consec : ∀ i ∈ I, i + 1 ∉ I := fun i hi hm => by
    have hib := hI_bounds i hi
    exact longestPath_not_adj_consec_of_not_mem hmax hp hlen hw hib.2
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hm).2
  let predImg := I.image fun i => i - 1
  let succImg := I.image fun i => i + 1
  have hpred_card : predImg.card = d := by
    rw [← hI_card]
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hib := hI_bounds i hi
    have hjb := hI_bounds j hj
    omega
  have hUS_bounds : ∀ k ∈ predImg ∪ succImg, k ≤ p.length := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hib := hI_bounds i hi; omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hib := hI_bounds i hi; omega
  have hUS_sub_N2 : (predImg ∪ succImg).image p.getVert ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hk_le := hUS_bounds k hk
    have hv_supp := Walk.getVert_mem_support p k
    have hvw : p.getVert k ≠ w := fun heq => hw (heq ▸ hv_supp)
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hib := hI_bounds i hi
      have hwi := (Finset.mem_filter.mp hi).2
      have hnadj : ¬ G.Adj w (p.getVert (i - 1)) := fun hadj => by
        have hbad := longestPath_not_adj_consec_of_not_mem hmax hp hlen hw (by omega) hadj
        have hstep : i - 1 + 1 = i := by omega
        exact hbad (hstep ▸ hwi)
      have hpe : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        have hstep : i - 1 + 1 = i := by omega
        exact (hstep ▸ h1).symm
      exact mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert i, hwi, hpe⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hib := hI_bounds i hi
      have hwi := (Finset.mem_filter.mp hi).2
      have hnadj : ¬ G.Adj w (p.getVert (i + 1)) :=
        longestPath_not_adj_consec_of_not_mem hmax hp hlen hw hib.2 hwi
      exact mem_secondNeighbors.mpr ⟨hvw, hnadj, p.getVert i, hwi, p.adj_getVert_succ hib.2⟩
  have hUS_card_le : (predImg ∪ succImg).card ≤ σ := by
    have hinj : ((predImg ∪ succImg : Finset ℕ) : Set ℕ).InjOn p.getVert :=
      fun x hx y hy heq => getVert_inj_of_isPath hp (hUS_bounds x hx) (hUS_bounds y hy) heq
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hUS_sub_N2).trans (card_secondNeighbors_le_sigma G h hσ w)
  let imax := I.max' hI_ne
  have himax_mem : imax ∈ I := Finset.max'_mem I hI_ne
  have himax_npred : imax + 1 ∉ predImg := by
    intro hmem
    obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hmem
    have := Finset.le_max' I j hjI
    omega
  have hUS_sup : insert (imax + 1) predImg ⊆ predImg ∪ succImg :=
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨imax, himax_mem, rfl⟩), Finset.subset_union_left⟩
  have hUS_eq : predImg ∪ succImg = insert (imax + 1) predImg := by
    refine (Finset.eq_of_subset_of_card_le hUS_sup ?_).symm
    rw [Finset.card_insert_of_notMem himax_npred, hpred_card]
    exact hUS_card_le.trans (by dsimp only [σ, d]; omega)
  have hstep_I : ∀ i ∈ I, i < imax → i + 2 ∈ I := by
    intro i hi hlt
    have hm_succ : i + 1 ∈ predImg ∪ succImg :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [hUS_eq, Finset.mem_insert] at hm_succ
    rcases hm_succ with heq | hpred
    · omega
    · obtain ⟨j, hjI, heq⟩ := Finset.mem_image.mp hpred
      have hjb := hI_bounds j hjI
      have hj_eq : j = i + 2 := by omega
      exact hj_eq ▸ hjI
  let s := I.min' hI_ne
  have hs_mem : s ∈ I := Finset.min'_mem I hI_ne
  have hs_bounds := hI_bounds s hs_mem
  have hblock : ∀ r : ℕ, r < d →
      s + 2 * r ∈ I ∧ ∀ x ∈ I, x < s + 2 * r → ∃ t < r, x = s + 2 * t := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨by simpa using hs_mem, fun x hx hlt => ?_⟩
        have hle := Finset.min'_le I x hx
        simp only [mul_zero, add_zero] at hlt
        omega
    | succ r ih =>
        intro hr1
        obtain ⟨hm_r, hlt_r⟩ := ih (by omega)
        have hnot_max : s + 2 * r < imax := by
          by_contra hge
          have hle_max : s + 2 * r ≤ imax := Finset.le_max' I _ hm_r
          have heq_max : imax = s + 2 * r := by omega
          have hsub_rng : I ⊆ (Finset.range (r + 1)).image (fun t => s + 2 * t) := by
            intro x hx
            have hxmax : x ≤ s + 2 * r := heq_max ▸ Finset.le_max' I x hx
            rcases eq_or_lt_of_le hxmax with rfl | hlt
            · exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
            · obtain ⟨t, ht, rfl⟩ := hlt_r x hx hlt
              exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
          have hc := Finset.card_le_card hsub_rng
          have hc2 := Finset.card_image_le (s := Finset.range (r + 1)) (f := fun t => s + 2 * t)
          rw [Finset.card_range] at hc2
          omega
        have hm_next : s + 2 * (r + 1) ∈ I := by
          have := hstep_I _ hm_r hnot_max
          rwa [show s + 2 * r + 2 = s + 2 * (r + 1) by omega] at this
        refine ⟨hm_next, fun x hx hx_lt => ?_⟩
        by_cases hxr : x < s + 2 * r
        · obtain ⟨t, ht, rfl⟩ := hlt_r x hx hxr
          exact ⟨t, by omega, rfl⟩
        · have hx_ne1 : x ≠ s + 2 * r + 1 := fun heq =>
            hI_no_consec (s + 2 * r) hm_r (heq ▸ hx)
          have hxeq : x = s + 2 * r := by omega
          exact ⟨r, by omega, hxeq⟩
  have hI_eq : I = (Finset.range d).image (fun r => s + 2 * r) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact (hblock r (Finset.mem_range.mp hr)).1
    · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range, hI_card]
  have himax_in_range : s + 2 * (d - 1) ∈ I := (hblock (d - 1) (by omega)).1
  have himax_b := hI_bounds _ himax_in_range
  have hbound_R : s - 1 + 2 * d ≤ p.length := by omega
  have hB_sub_US : (Finset.range σ).image (fun r => s - 1 + 2 * r) ⊆ predImg ∪ succImg := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hr_lt : r < σ := Finset.mem_range.mp hr
    by_cases hrd : r < d
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s + 2 * r, ?_, by omega⟩)
      rw [hI_eq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrd, rfl⟩
    · have hreq : r = d := by omega
      subst hreq
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s + 2 * (d - 1), ?_, by omega⟩)
      exact himax_in_range
  have hB_img_sub : (Finset.range σ).image (fun r => p.getVert (s - 1 + 2 * r)) ⊆ secondNeighbors G w := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    exact hUS_sub_N2 (Finset.mem_image.mpr ⟨s - 1 + 2 * r, hB_sub_US (Finset.mem_image.mpr ⟨r, hr, rfl⟩), rfl⟩)
  have hB_card : ((Finset.range σ).image fun r => p.getVert (s - 1 + 2 * r)).card = σ := by
    have hinj : ((Finset.range σ : Finset ℕ) : Set ℕ).InjOn (fun r => p.getVert (s - 1 + 2 * r)) := by
      intro x hx y hy heq
      have hxb := Finset.mem_range.mp hx
      have hyb := Finset.mem_range.mp hy
      have hinj_v := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hN2_eq : secondNeighbors G w = (Finset.range σ).image (fun r => p.getVert (s - 1 + 2 * r)) := by
    refine (Finset.eq_of_subset_of_card_le hB_img_sub ?_).symm
    rw [hB_card]
    exact card_secondNeighbors_le_sigma G h hσ w
  exact ⟨s, hs_bounds.1, hbound_R, hI_eq, hN2_eq⟩

/-- Construct an explicit `TightABSystem (σ(G) - 1)` from a longest path missing a single
vertex `w` of degree `σ(G) - 1`. -/
noncomputable def tight_outside_construct_ABSystem [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) (hN_w : ∀ v : α, G.Adj w v → v ∈ p.support)
    (hdeg_w : G.degree w = secondSmallestDegree G - 1)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w) :
    TightABSystem (secondSmallestDegree G - 1) := by
  classical
  let σ := secondSmallestDegree G
  let d := σ - 1
  have hd2 : 2 ≤ d := by omega
  have hblock := tight_outside_block G h hσ hσ3 hmax hp hlen hw hN_w hdeg_w
  let s : ℕ := Classical.choose hblock
  have hs_spec := Classical.choose_spec hblock
  have hs1 : 1 ≤ s := hs_spec.1
  have hbound_R : s - 1 + 2 * d ≤ p.length := hs_spec.2.1
  have hI_eq : ((Finset.range (p.length + 1)).filter fun i => G.Adj w (p.getVert i)) =
      (Finset.range d).image (fun r => s + 2 * r) := hs_spec.2.2.1
  have hN2_eq : secondNeighbors G w =
      (Finset.range σ).image (fun r => p.getVert (s - 1 + 2 * r)) := hs_spec.2.2.2
  let A_vert : Fin d → α := fun i => p.getVert (s + 2 * i.val)
  let B_vert : Fin (d + 1) → α := fun r => p.getVert (s - 1 + 2 * r.val)
  have hA_inj : Function.Injective A_vert := fun i j heq => Fin.ext (by
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega)
  have hB_inj : Function.Injective B_vert := fun i j heq => Fin.ext (by
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega)
  have hAB_disj : ∀ i : Fin d, ∀ r : Fin (d + 1), A_vert i ≠ B_vert r := fun i r heq => by
    have := getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  have hw_adj_A : ∀ i : Fin d, G.Adj w (A_vert i) := fun i => by
    have hm : s + 2 * i.val ∈ (Finset.range (p.length + 1)).filter fun k => G.Adj w (p.getVert k) := by
      rw [hI_eq]; exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    exact (Finset.mem_filter.mp hm).2
  have hA_supp : ∀ i : Fin d, A_vert i ∈ p.support := fun i => Walk.getVert_mem_support p _
  have hB_in_N2w : ∀ r : Fin (d + 1), B_vert r ∈ secondNeighbors G w := fun r => by
    rw [hN2_eq]
    exact Finset.mem_image.mpr ⟨r.val, Finset.mem_range.mpr (by omega), rfl⟩
  have hB_supp : ∀ r : Fin (d + 1), B_vert r ∈ p.support := fun r => Walk.getVert_mem_support p _
  have hq_nil_disj : ∀ z ∈ (Walk.nil : G.Walk w w).support, z ∉ p.support := fun z hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hw
  refine
    { adjA := fun i j => G.Adj (A_vert i) (A_vert j)
      adjA_symm := fun _ _ h => h.symm
      adjA_irrefl := fun i h => h.ne rfl
      adjB := fun i r => G.Adj (A_vert i) (B_vert r)
      path_left := fun i => by
        dsimp only [A_vert, B_vert]
        rw [show s + 2 * i.val = s - 1 + 2 * i.castSucc.val + 1 by
          simp only [Fin.val_castSucc]; omega]
        exact (p.adj_getVert_succ (i := s - 1 + 2 * i.castSucc.val) (by
          simp only [Fin.val_castSucc]; omega)).symm
      path_right := fun i => by
        dsimp only [A_vert, B_vert]
        rw [show s - 1 + 2 * i.succ.val = s + 2 * i.val + 1 by
          simp only [Fin.val_succ]; omega]
        exact p.adj_getVert_succ (i := s + 2 * i.val) (by omega)
      deg_ge := fun i => by
        have hdeg_Ai : σ ≤ G.degree (A_vert i) := hdeg_P (A_vert i) (hA_supp i)
        have hsub : G.neighborFinset (A_vert i) ⊆
            insert w (Finset.univ.image A_vert ∪ Finset.univ.image B_vert) := by
          intro z hz
          have hAz : G.Adj (A_vert i) z := (G.mem_neighborFinset _ z).mp hz
          by_cases hzw : z = w
          · subst hzw; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hwz : G.Adj w z
            · obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hN_w z hwz)
              have hkI : k ∈ (Finset.range (p.length + 1)).filter fun m => G.Adj w (p.getVert m) :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_eq ▸ hwz⟩
              rw [hI_eq] at hkI
              obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hkI
              have hr_lt : r < d := Finset.mem_range.mp hr
              exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, Finset.mem_univ _, by simp [A_vert, hr_eq, hk_eq]⟩)
            · have hz_N2 : z ∈ secondNeighbors G w :=
                mem_secondNeighbors.mpr ⟨hzw, hwz, A_vert i, hw_adj_A i, hAz⟩
              rw [hN2_eq] at hz_N2
              obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hz_N2
              have hr_lt : r < d + 1 := by have := Finset.mem_range.mp hr; omega
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, Finset.mem_univ _, by simp [B_vert, hr_eq]⟩)
        let SA := (Finset.univ.filter fun j => G.Adj (A_vert i) (A_vert j)).image A_vert
        let SB := (Finset.univ.filter fun r => G.Adj (A_vert i) (B_vert r)).image B_vert
        have hsub2 : G.neighborFinset (A_vert i) ⊆ insert w (SA ∪ SB) := by
          intro z hz
          have h1 := hsub hz
          rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            have hAz : G.Adj (A_vert i) z := (G.mem_neighborFinset _ z).mp hz
            rcases Finset.mem_union.mp h2 with hA | hB
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAz⟩, rfl⟩)
            · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAz⟩, rfl⟩)
        have hc := Finset.card_le_card hsub2
        rw [G.card_neighborFinset_eq_degree] at hc
        have hle1 : (insert w (SA ∪ SB)).card ≤ 1 + SA.card + SB.card := by
          calc (insert w (SA ∪ SB)).card
              ≤ (SA ∪ SB).card + 1 := Finset.card_insert_le _ _
            _ ≤ SA.card + SB.card + 1 := by have := Finset.card_union_le SA SB; omega
            _ = 1 + SA.card + SB.card := by omega
        have hSA_eq : SA.card = (Finset.univ.filter fun j => G.Adj (A_vert i) (A_vert j)).card :=
          Finset.card_image_of_injective _ hA_inj
        have hSB_eq : SB.card = (Finset.univ.filter fun r => G.Adj (A_vert i) (B_vert r)).card :=
          Finset.card_image_of_injective _ hB_inj
        have hgoal : secondSmallestDegree G - 1 ≤ SA.card + SB.card := by
          dsimp only [σ] at hdeg_Ai
          omega
        rw [hSA_eq, hSB_eq] at hgoal
        convert hgoal
      n2_le := fun r hr1 hrd => by
        let v := B_vert r
        have hv_N2w : v ∈ secondNeighbors G w := hB_in_N2w r
        have hv_w_ne : v ≠ w := (mem_secondNeighbors.mp hv_N2w).1
        have hnv_w : ¬ G.Adj v w := fun h => (mem_secondNeighbors.mp hv_N2w).2.1 h.symm
        have hB_nadj : ∀ r' : Fin (d + 1), ¬ G.Adj v (B_vert r') := fun r' hadj => by
          by_cases hrr' : r' = r
          · subst hrr'; exact hadj.ne rfl
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrr') with hlt | hgt
            · have hiA : (⟨r'.val, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
              have hjA : (⟨r.val, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
              have hbad := longestPath_not_adj_pred_of_disjoint_path hmax hp hlen
                Walk.IsPath.nil hq_nil_disj (i := s + 2 * r'.val) (j := s + 2 * r.val)
                (by omega) (by omega) (by omega)
                (hw_adj_A ⟨r'.val, by omega⟩) (hw_adj_A ⟨r.val, by omega⟩)
              have h1 : p.getVert (s + 2 * r'.val - 1) = B_vert r' := by
                simp only [B_vert]; congr 1; omega
              have h2 : p.getVert (s + 2 * r.val - 1) = B_vert r := by
                simp only [B_vert]; congr 1; omega
              rw [h1, h2] at hbad
              exact hbad hadj.symm
            · have hbad := longestPath_not_adj_succ_of_disjoint_path hmax hp hlen
                Walk.IsPath.nil hq_nil_disj (i := s + 2 * (r.val - 1)) (j := s + 2 * (r'.val - 1))
                (by omega) (by omega)
                (hw_adj_A ⟨r.val - 1, by omega⟩) (hw_adj_A ⟨r'.val - 1, by omega⟩)
              have h1 : p.getVert (s + 2 * (r.val - 1) + 1) = B_vert r := by
                simp only [B_vert]; congr 1; omega
              have h2 : p.getVert (s + 2 * (r'.val - 1) + 1) = B_vert r' := by
                simp only [B_vert]; congr 1; omega
              rw [h1, h2] at hbad
              exact hbad hadj
        have hn_start : ¬ G.Adj v a := fun hadj => by
          have hbad := longestPath_not_adj_start_succ_of_not_mem hmax hp hlen hw
            (i := s + 2 * (r.val - 1)) (by omega) (hw_adj_A ⟨r.val - 1, by omega⟩)
          have h1 : p.getVert (s + 2 * (r.val - 1) + 1) = v := by
            simp only [v, B_vert]; congr 1; omega
          exact hbad (h1 ▸ hadj.symm)
        have hn_end : ¬ G.Adj v b := fun hadj => by
          have hbad := longestPath_not_adj_end_pred_of_not_mem hmax hp hlen hw
            (i := s + 2 * r.val) (by omega) (by omega) (hw_adj_A ⟨r.val, by omega⟩)
          have h1 : p.getVert (s + 2 * r.val - 1) = v := by
            simp only [v, B_vert]; congr 1; omega
          exact hbad (h1 ▸ hadj.symm)
        have hex_ext : ∃ k ≤ p.length, (k < s - 1 ∨ s - 1 + 2 * d < k) ∧ G.Adj v (p.getVert k) := by
          by_contra hnone
          push Not at hnone
          have hsub_A : G.neighborFinset v ⊆ Finset.univ.image A_vert := by
            intro z hz
            have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
            have hz_supp : z ∈ p.support := by
              by_contra hns
              exact hnv_w ((hW_eq z hns) ▸ hvz)
            obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
            have hvk : G.Adj v (p.getVert k) := hk_eq ▸ hvz
            have hk_rng : s - 1 ≤ k ∧ k ≤ s - 1 + 2 * d := by
              by_contra hbad
              exact hnone k hk_le (by omega) hvk
            have hne_parity : ¬ ∃ t : ℕ, t ≤ d ∧ k = s - 1 + 2 * t := by
              rintro ⟨t, ht, rfl⟩
              exact hB_nadj ⟨t, by omega⟩ (by simpa [B_vert] using hvk)
            have hex_t : ∃ t < d, k = s + 2 * t := by
              have hmod : (k - (s - 1)) % 2 = 1 := by
                by_contra hm
                have : (k - (s - 1)) % 2 = 0 := by omega
                exact hne_parity ⟨(k - (s - 1)) / 2, by omega, by omega⟩
              exact ⟨(k - (s - 1)) / 2, by omega, by omega⟩
            obtain ⟨t, ht, rfl⟩ := hex_t
            exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, by simp [A_vert, hk_eq]⟩
          have hc := (Finset.card_le_card hsub_A).trans Finset.card_image_le
          rw [G.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at hc
          have hdv := hdeg_P v (hB_supp r)
          omega
        have hex_rvert : ∃ z ∈ secondNeighbors G v,
            z ≠ w ∧ (∀ i : Fin d, z ≠ A_vert i) ∧ (∀ r' : Fin (d + 1), z ≠ B_vert r') := by
          obtain ⟨k, hk_le, hk_out, hvk⟩ := hex_ext
          rcases hk_out with hkl | hkr
          · have hk_pos : 0 < k := by
              by_contra hk0
              have : k = 0 := by omega
              subst this
              rw [Walk.getVert_zero] at hvk
              exact hn_start hvk
            let Lset := (Finset.range k).filter fun x => ¬ G.Adj v (p.getVert x)
            have h0L : 0 ∈ Lset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk_pos, by rw [Walk.getVert_zero]; exact hn_start⟩
            let l := Lset.max' ⟨0, h0L⟩
            have hl_mem : l ∈ Lset := Finset.max'_mem Lset ⟨0, h0L⟩
            have hl_lt : l < k := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
            have hl_nadj : ¬ G.Adj v (p.getVert l) := (Finset.mem_filter.mp hl_mem).2
            have hl1_adj : G.Adj v (p.getVert (l + 1)) := by
              by_cases heq : l + 1 = k
              · exact heq ▸ hvk
              · by_contra hnl1
                have hm : l + 1 ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnl1⟩
                have := Finset.le_max' Lset (l + 1) hm
                omega
            have hl_N2 : p.getVert l ∈ secondNeighbors G v := by
              have hl_ne : p.getVert l ≠ v := fun heq => by
                have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
              exact mem_secondNeighbors.mpr
                ⟨hl_ne, hl_nadj, p.getVert (l + 1), hl1_adj, (p.adj_getVert_succ (by omega)).symm⟩
            refine ⟨p.getVert l, hl_N2, fun heq => hw (heq ▸ Walk.getVert_mem_support p l), ?_, ?_⟩
            · intro i heq
              have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
            · intro r' heq
              have := getVert_inj_of_isPath hp (by omega) (by omega) heq; omega
          · have hk_lt : k < p.length := by
              by_contra hkL
              have : k = p.length := by omega
              subst this
              rw [Walk.getVert_length] at hvk
              exact hn_end hvk
            let Rset := (Finset.range (p.length + 1)).filter fun x => k < x ∧ ¬ G.Adj v (p.getVert x)
            have hLR : p.length ∈ Rset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hk_lt, by rw [Walk.getVert_length]; exact hn_end⟩
            let r' := Rset.min' ⟨p.length, hLR⟩
            have hr'_mem : r' ∈ Rset := Finset.min'_mem Rset ⟨p.length, hLR⟩
            have hr'_le : r' ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr'_mem).1)
            have hr'_gt : k < r' := (Finset.mem_filter.mp hr'_mem).2.1
            have hr'_nadj : ¬ G.Adj v (p.getVert r') := (Finset.mem_filter.mp hr'_mem).2.2
            have hr'1_adj : G.Adj v (p.getVert (r' - 1)) := by
              by_cases heq : r' - 1 = k
              · exact heq ▸ hvk
              · by_contra hnr1
                have hm : r' - 1 ∈ Rset :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnr1⟩
                have := Finset.min'_le Rset (r' - 1) hm
                omega
            have hr'_N2 : p.getVert r' ∈ secondNeighbors G v := by
              have hr'_ne : p.getVert r' ≠ v := fun heq => by
                have := getVert_inj_of_isPath hp hr'_le (by omega) heq; omega
              have hpe : G.Adj (p.getVert (r' - 1)) (p.getVert r') := by
                have h1 := p.adj_getVert_succ (i := r' - 1) (by omega)
                have hstep : r' - 1 + 1 = r' := by omega
                exact hstep ▸ h1
              exact mem_secondNeighbors.mpr
                ⟨hr'_ne, hr'_nadj, p.getVert (r' - 1), hr'1_adj, hpe⟩
            refine ⟨p.getVert r', hr'_N2, fun heq => hw (heq ▸ Walk.getVert_mem_support p r'), ?_, ?_⟩
            · intro i heq
              have := getVert_inj_of_isPath hp hr'_le (by omega) heq; omega
            · intro r'' heq
              have := getVert_inj_of_isPath hp hr'_le (by omega) heq; omega
        obtain ⟨z_ext, hz_N2, hz_w, hz_A, hz_B⟩ := hex_rvert
        let S_r := Finset.univ.filter fun i : Fin d => G.Adj (A_vert i) v
        let NB_er := (Finset.univ.filter fun r' : Fin (d + 1) =>
          ∃ i ∈ S_r, G.Adj (A_vert i) (B_vert r')).erase r
        let NA_set := Finset.univ.filter fun j : Fin d =>
          ¬ G.Adj (A_vert j) v ∧ ∃ i ∈ S_r, G.Adj (A_vert i) (A_vert j)
        let B_img := NB_er.image B_vert
        let A_img := NA_set.image A_vert
        let WZ : Finset α := {w, z_ext}
        have hr_in_S_A : (⟨r.val, by omega⟩ : Fin d) ∈ S_r := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hstep : s + 2 * r.val - 1 = s - 1 + 2 * r.val := by omega
          have hpe := p.adj_getVert_succ (i := s - 1 + 2 * r.val) (by omega)
          have hstep2 : s - 1 + 2 * r.val + 1 = s + 2 * r.val := by omega
          exact (hstep2 ▸ hpe).symm
        have hr_in_NB : r ∈ Finset.univ.filter fun r' : Fin (d + 1) =>
            ∃ i ∈ S_r, G.Adj (A_vert i) (B_vert r') := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.val, by omega⟩, hr_in_S_A, ?_⟩
          exact (Finset.mem_filter.mp hr_in_S_A).2
        have hw_N2v : w ∈ secondNeighbors G v := by
          have hadj_vA : G.Adj v (A_vert ⟨r.val, by omega⟩) := (Finset.mem_filter.mp hr_in_S_A).2.symm
          exact mem_secondNeighbors.mpr
            ⟨hv_w_ne.symm, hnv_w, A_vert ⟨r.val, by omega⟩, hadj_vA, (hw_adj_A ⟨r.val, by omega⟩).symm⟩
        have hWZ_sub : WZ ⊆ secondNeighbors G v := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hw_N2v
          · rw [Finset.mem_singleton.mp hz']; exact hz_N2
        have hBimg_sub : B_img ⊆ secondNeighbors G v := by
          intro z hz
          obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨i, hiS, hir'⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hr').2).2
          have hne : B_vert r' ≠ v := fun heq => (Finset.mem_erase.mp hr').1 (hB_inj heq)
          have hiA_v : G.Adj v (A_vert i) := (Finset.mem_filter.mp hiS).2.symm
          exact mem_secondNeighbors.mpr ⟨hne, hB_nadj r', A_vert i, hiA_v, hir'⟩
        have hAimg_sub : A_img ⊆ secondNeighbors G v := by
          intro z hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hnvj, i, hiS, hij⟩ := (Finset.mem_filter.mp hj).2
          have hne : A_vert j ≠ v := (hAB_disj j r)
          have hiA_v : G.Adj v (A_vert i) := (Finset.mem_filter.mp hiS).2.symm
          exact mem_secondNeighbors.mpr ⟨hne, fun hadj => hnvj hadj.symm, A_vert i, hiA_v, hij⟩
        have hdisj_WB : Disjoint WZ B_img := by
          rw [Finset.disjoint_left]
          intro z hzW hzB
          obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hzB
          rcases Finset.mem_insert.mp hzW with heq | heq'
          · exact hw (heq ▸ hB_supp r')
          · exact hz_B r' (Finset.mem_singleton.mp heq').symm
        have hdisj_WA : Disjoint WZ A_img := by
          rw [Finset.disjoint_left]
          intro z hzW hzA
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzA
          rcases Finset.mem_insert.mp hzW with heq | heq'
          · exact hw (heq ▸ hA_supp j)
          · exact hz_A j (Finset.mem_singleton.mp heq').symm
        have hdisj_BA : Disjoint B_img A_img := by
          rw [Finset.disjoint_left]
          intro z hzB hzA
          obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hzB
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hzA
          exact hAB_disj j r' heq
        have hsub_tot : WZ ∪ (B_img ∪ A_img) ⊆ secondNeighbors G v :=
          Finset.union_subset hWZ_sub (Finset.union_subset hBimg_sub hAimg_sub)
        have hc_tot := (Finset.card_le_card hsub_tot).trans (card_secondNeighbors_le_sigma G h hσ v)
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_WB, hdisj_WA⟩),
            Finset.card_union_of_disjoint hdisj_BA,
            Finset.card_pair hz_w.symm,
            Finset.card_image_of_injective _ hB_inj,
            Finset.card_image_of_injective _ hA_inj] at hc_tot
        have hNB_erase_card : NB_er.card + 1 =
            (Finset.univ.filter fun r' : Fin (d + 1) =>
              ∃ i : Fin d, G.Adj (A_vert i) (B_vert r) ∧ G.Adj (A_vert i) (B_vert r')).card := by
          have hfilter_eq : (Finset.univ.filter fun r' : Fin (d + 1) =>
              ∃ i ∈ S_r, G.Adj (A_vert i) (B_vert r')) =
              Finset.univ.filter fun r' : Fin (d + 1) =>
                ∃ i : Fin d, G.Adj (A_vert i) (B_vert r) ∧ G.Adj (A_vert i) (B_vert r') := by
            ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r, v]
          rw [← hfilter_eq]
          have h1 : NB_er.card = (Finset.univ.filter fun r' : Fin (d + 1) =>
              ∃ i ∈ S_r, G.Adj (A_vert i) (B_vert r')).card - 1 :=
            Finset.card_erase_of_mem hr_in_NB
          have hpos : 1 ≤ (Finset.univ.filter fun r' : Fin (d + 1) =>
              ∃ i ∈ S_r, G.Adj (A_vert i) (B_vert r')).card := Finset.card_pos.mpr ⟨r, hr_in_NB⟩
          omega
        have hNA_eq : NA_set = Finset.univ.filter fun j : Fin d =>
            ¬ G.Adj (A_vert j) (B_vert r) ∧ ∃ i : Fin d, G.Adj (A_vert i) (B_vert r) ∧ G.Adj (A_vert i) (A_vert j) := by
          ext j; simp only [NA_set, S_r, Finset.mem_filter, Finset.mem_univ, true_and, v]
        have hgoal : NB_er.card + 1 + NA_set.card ≤ secondSmallestDegree G - 1 := by
          dsimp only [σ, d] at hc_tot
          omega
        rw [hNB_erase_card, hNA_eq] at hgoal
        convert hgoal }

/-- Main Theorem of this module: for `σ(G) ∈ {3, 4, 5}`, no connected WOWII 189 graph
can have a longest path `P` missing only a single vertex `w` of degree `σ(G) - 1`. -/
theorem not_tight_outside_of_sigma_le_five [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (Finset.Nonempty.image Finset.univ_nonempty _) ≤
      1 + secondSmallestDegree G)
    (hσ3 : 3 ≤ secondSmallestDegree G) (hσ5 : secondSmallestDegree G ≤ 5)
    {L : ℕ} (hmax : ∀ a' b' : α, ∀ q : G.Walk a' b', q.IsPath → q.length ≤ L)
    {a b w : α} {p : G.Walk a b} (hp : p.IsPath) (hlen : p.length = L)
    (hw : w ∉ p.support) (hN_w : ∀ v : α, G.Adj w v → v ∈ p.support)
    (hdeg_w : G.degree w = secondSmallestDegree G - 1)
    (hdeg_P : ∀ v ∈ p.support, secondSmallestDegree G ≤ G.degree v)
    (hW_eq : ∀ z : α, z ∉ p.support → z = w) : False := by
  let T := tight_outside_construct_ABSystem G h hσ hσ3 hmax hp hlen hw hN_w hdeg_w hdeg_P hW_eq
  have hd_cases : secondSmallestDegree G - 1 = 2 ∨
      secondSmallestDegree G - 1 = 3 ∨ secondSmallestDegree G - 1 = 4 := by omega
  rcases hd_cases with hd | hd | hd
  · exact TightABSystem.not_exists_d_eq_two.false (hd ▸ T)
  · exact TightABSystem.not_exists_d_eq_three.false (hd ▸ T)
  · exact TightABSystem.not_exists_d_eq_four.false (hd ▸ T)

end TightOutsideReduction

end Wowii189
