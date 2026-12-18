import Mathlib
import Target

def de9eWA (x : List ℕ) : Prop :=
  x.getD 0 0 = 0 ∧
    ∀ i : ℕ, 0 < i → i < x.length →
      x.getD i 0 ≤
        ((Finset.range (i - 1)).filter
          (fun j => x.getD j 0 ≤ x.getD (j + 1) 0)).card + 1

def de9eAV (x : List ℕ) : Prop :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < x.length ∧
    x.getD j 0 < x.getD i 0 ∧ x.getD j 0 = x.getD k 0

def de9eGood (x : List ℕ) : Prop := de9eWA x ∧ de9eAV x

def de9eWasc (p : List ℕ) : ℕ :=
  ((Finset.range (p.length - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0)).card

def de9eDeadAt (p : List ℕ) (j : ℕ) : Prop :=
  ∃ i, i < j ∧ p.getD j 0 < p.getD i 0

def de9eDead (p : List ℕ) : Finset ℕ :=
  ((Finset.range p.length).filter
    (fun j => ((Finset.range j).filter (fun i => p.getD j 0 < p.getD i 0)).Nonempty)).image
    (fun j => p.getD j 0)

def de9eMx (p : List ℕ) : ℕ := p.foldr max 0

def de9eRk (D : Finset ℕ) (x : ℕ) : ℕ := x - (D.filter (fun d => d < x)).card

def de9eLst (p : List ℕ) : ℕ := p.getD (p.length - 1) 0

def de9eU (p : List ℕ) : ℕ := de9eRk (de9eDead p) (de9eMx p)
def de9eH (p : List ℕ) : ℕ := de9eWasc p + 1 - de9eMx p
def de9eD (p : List ℕ) : ℕ := de9eRk (de9eDead p) (de9eLst p)

open Classical in
noncomputable def de9eCnt : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | t + 1, p =>
    ∑ v ∈ (Finset.range (p.length + 2)).filter (fun v => de9eGood (p ++ [v])),
      de9eCnt t (p ++ [v])

def de9eF : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ => 1)
    (fun _ previous u d h =>
      (Finset.range u).sum (fun r =>
        previous (u - 1) r (h + (if d ≤ r then 1 else 0))) +
      (Finset.range (h + 1)).sum (fun j =>
        previous (u + j) (u + j) (h + 1 - j)))


theorem de9e_getD_concat_lt (p : List ℕ) (v i : ℕ) (h : i < p.length) :
    (p ++ [v]).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simpa using h)

theorem de9e_getD_concat_eq (p : List ℕ) (v : ℕ) :
    (p ++ [v]).getD p.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem de9e_length_concat (p : List ℕ) (v : ℕ) : (p ++ [v]).length = p.length + 1 := by
  simp

theorem de9e_getD_mem (p : List ℕ) (i : ℕ) (h : i < p.length) : p.getD i 0 ∈ p := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem de9e_mx_le_iff (p : List ℕ) (b : ℕ) : de9eMx p ≤ b ↔ ∀ x ∈ p, x ≤ b := by
  induction p generalizing b with
  | nil => simp [de9eMx]
  | cons a t ih =>
    simp only [de9eMx, List.foldr_cons] at *
    rw [max_le_iff, ih]
    simp

theorem de9e_mx_concat (p : List ℕ) (v : ℕ) : de9eMx (p ++ [v]) = max (de9eMx p) v := by
  induction p with
  | nil => simp [de9eMx]
  | cons a t ih =>
    show max a (List.foldr max 0 (t ++ [v])) = max (max a (List.foldr max 0 t)) v
    simp only [de9eMx] at ih; rw [ih, max_assoc]

theorem de9e_dead_iff (p : List ℕ) (w : ℕ) :
    w ∈ de9eDead p ↔ ∃ j, j < p.length ∧ p.getD j 0 = w ∧ de9eDeadAt p j := by
  unfold de9eDead
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    refine ⟨j, Finset.mem_range.mp hj.1, rfl, ?_⟩
    obtain ⟨i, hi⟩ := hj.2
    rw [Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_range.mp hi.1, hi.2⟩
  · rintro ⟨j, hj, rfl, hd⟩
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_filter]
    obtain ⟨i, hi, hlt⟩ := hd
    exact ⟨Finset.mem_range.mpr hj, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩⟩⟩

theorem de9e_filter_card_le (D : Finset ℕ) (x : ℕ) : (D.filter (fun d => d < x)).card ≤ x := by
  have hsub : D.filter (fun d => d < x) ⊆ Finset.range x := by
    intro d hd
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
  simpa using Finset.card_le_card hsub

theorem de9e_filter_card_mono (D : Finset ℕ) {x y : ℕ} (h : x ≤ y) :
    (D.filter (fun d => d < x)).card ≤ (D.filter (fun d => d < y)).card := by
  apply Finset.card_le_card
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, lt_of_lt_of_le hd.2 h⟩


theorem de9e_rk_eq (D : Finset ℕ) (x : ℕ) :
    de9eRk D x = ((Finset.range x).filter (fun k => k ∉ D)).card := by
  unfold de9eRk
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range x) (fun k => k ∈ D)
  rw [Finset.card_range] at h
  have he : (Finset.range x).filter (fun k => k ∈ D) = D.filter (fun d => d < x) := by
    ext k
    simp [and_comm]
  rw [he] at h
  omega

theorem de9e_rk_mono (D : Finset ℕ) {x y : ℕ} (h : x ≤ y) : de9eRk D x ≤ de9eRk D y := by
  rw [de9e_rk_eq, de9e_rk_eq]
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩

theorem de9e_rk_lt_of_not_mem (D : Finset ℕ) {x y : ℕ} (hxy : x < y) (hx : x ∉ D) :
    de9eRk D x < de9eRk D y := by
  rw [de9e_rk_eq, de9e_rk_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxy, hx⟩,
      fun hm => by rw [Finset.mem_filter, Finset.mem_range] at hm; omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨lt_trans hk.1 hxy, hk.2⟩

theorem de9e_rk_insert_lt (D : Finset ℕ) {v x : ℕ} (h : v < x) (hv : v ∉ D) :
    de9eRk (insert v D) x = de9eRk D x - 1 := by
  rw [de9e_rk_eq, de9e_rk_eq]
  have hset : (Finset.range x).filter (fun k => k ∉ insert v D) =
      ((Finset.range x).filter (fun k => k ∉ D)).erase v := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_insert, not_or]
    tauto
  rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hv⟩)]

theorem de9e_rk_insert_ge (D : Finset ℕ) {v x : ℕ} (h : x ≤ v) :
    de9eRk (insert v D) x = de9eRk D x := by
  rw [de9e_rk_eq, de9e_rk_eq]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hk, _, hd⟩; exact ⟨hk, hd⟩
  · rintro ⟨hk, hd⟩; exact ⟨hk, by omega, hd⟩

theorem de9e_wasc_concat (p : List ℕ) (v : ℕ) (hp : p ≠ []) :
    de9eWasc (p ++ [v]) = de9eWasc p + (if de9eLst p ≤ v then 1 else 0) := by
  unfold de9eWasc
  have hlen : (p ++ [v]).length = p.length + 1 := by simp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp
  rw [hlen]
  have h1 : p.length + 1 - 1 = (p.length - 1) + 1 := by omega
  rw [h1, Finset.range_add_one, Finset.filter_insert]
  have hnot : p.length - 1 ∉ (Finset.range (p.length - 1)).filter
      (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) := by
    simp
  have hcongr : (Finset.range (p.length - 1)).filter
      (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) =
      (Finset.range (p.length - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0) := by
    apply Finset.filter_congr
    intro j hj
    rw [Finset.mem_range] at hj
    rw [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v (j + 1) (by omega)]
  rw [hcongr]
  have hlast : (p ++ [v]).getD (p.length - 1) 0 = de9eLst p := by
    rw [de9e_getD_concat_lt p v _ (by omega)]; rfl
  have hnext : (p ++ [v]).getD (p.length - 1 + 1) 0 = v := by
    rw [show p.length - 1 + 1 = p.length by omega, de9e_getD_concat_eq]
  rw [hlast, hnext]
  by_cases hc : de9eLst p ≤ v
  · rw [if_pos hc, if_pos hc]
    rw [Finset.card_insert_of_notMem (by simpa [hcongr] using hnot)]
  · rw [if_neg hc, if_neg hc, add_zero]

theorem de9e_mx_concat_ge (p : List ℕ) (v : ℕ) : de9eMx p ≤ de9eMx (p ++ [v]) := by
  rw [de9e_mx_concat]; exact le_max_left _ _

theorem de9e_le_mx (p : List ℕ) {x : ℕ} (hx : x ∈ p) : x ≤ de9eMx p :=
  (de9e_mx_le_iff p _).mp le_rfl x hx

theorem de9e_zero_mem (p : List ℕ) (hp : de9eWA p) (hne : p ≠ []) : 0 ∈ p := by
  have h := hp.1
  have h0 : 0 < p.length := List.length_pos_iff.mpr hne
  rw [← h]
  exact de9e_getD_mem p 0 h0

theorem de9e_getD_le_mx (p : List ℕ) {i : ℕ} (h : i < p.length) : p.getD i 0 ≤ de9eMx p :=
  de9e_le_mx p (de9e_getD_mem p i h)

-- prefix bound
theorem de9e_prefix_wasc_le (p : List ℕ) {m : ℕ} (hm : m ≤ p.length) :
    ((Finset.range (m - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0)).card ≤ de9eWasc p := by
  unfold de9eWasc
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

theorem de9e_entry_le_bound (p : List ℕ) (hp : de9eWA p) {i : ℕ} (hi : i < p.length) :
    p.getD i 0 ≤ de9eWasc p + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [hp.1]; omega
  · have := hp.2 i hipos hi
    have := de9e_prefix_wasc_le p (m := i) (by omega)
    omega

theorem de9e_mx_le_bound (p : List ℕ) (hp : de9eWA p) : de9eMx p ≤ de9eWasc p + 1 := by
  rw [de9e_mx_le_iff]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have := de9e_entry_le_bound p hp hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this

theorem de9e_dead_lt_mx (p : List ℕ) {w : ℕ} (hw : w ∈ de9eDead p) : w < de9eMx p := by
  rw [de9e_dead_iff] at hw
  obtain ⟨j, hj, rfl, i, hi, hlt⟩ := hw
  have := de9e_getD_le_mx p (i := i) (by omega)
  omega

theorem de9e_dead_concat_of (p : List ℕ) (v : ℕ) {w : ℕ} (hw : w ∈ de9eDead p) :
    w ∈ de9eDead (p ++ [v]) := by
  rw [de9e_dead_iff] at hw ⊢
  obtain ⟨j, hj, rfl, i, hi, hlt⟩ := hw
  refine ⟨j, by simp; omega, by rw [de9e_getD_concat_lt p v j hj], i, hi, ?_⟩
  rwa [de9e_getD_concat_lt p v j hj, de9e_getD_concat_lt p v i (by omega)]

theorem de9e_dead_concat_new (p : List ℕ) (v : ℕ) (hlt : v < de9eMx p) :
    v ∈ de9eDead (p ++ [v]) := by
  rw [de9e_dead_iff]
  have hm : de9eMx p ∈ p := by
    -- maximum is attained
    by_contra hnm
    have : de9eMx p ≤ de9eMx p - 1 := by
      rw [de9e_mx_le_iff]
      intro x hx
      have := de9e_le_mx p hx
      have hne : x ≠ de9eMx p := fun e => hnm (e ▸ hx)
      omega
    have hpos : 0 < de9eMx p := by omega
    omega
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
  refine ⟨p.length, by simp, de9e_getD_concat_eq p v, i, hi, ?_⟩
  rw [de9e_getD_concat_eq, de9e_getD_concat_lt p v i hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  omega

theorem de9e_dead_concat_rev (p : List ℕ) (v : ℕ) {w : ℕ} (hw : w ∈ de9eDead (p ++ [v])) :
    w ∈ de9eDead p ∨ (w = v ∧ v < de9eMx p) := by
  rw [de9e_dead_iff] at hw
  obtain ⟨j, hj, hjw, i, hi, hlt⟩ := hw
  simp at hj
  rcases Nat.lt_or_ge j p.length with hjl | hjl
  · left
    rw [de9e_dead_iff]
    refine ⟨j, hjl, by rwa [de9e_getD_concat_lt p v j hjl] at hjw, i, hi, ?_⟩
    rwa [de9e_getD_concat_lt p v j hjl, de9e_getD_concat_lt p v i (by omega)] at hlt
  · right
    have hje : j = p.length := by omega
    subst hje
    rw [de9e_getD_concat_eq] at hjw hlt
    subst hjw
    have hip : i < p.length := by omega
    rw [de9e_getD_concat_lt p v i hip] at hlt
    have := de9e_getD_le_mx p hip
    exact ⟨rfl, by omega⟩

theorem de9e_mx_mem (p : List ℕ) (hne : p ≠ []) : de9eMx p ∈ p := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    show max a (de9eMx t) ∈ a :: t
    by_cases ht : t = []
    · subst ht; simp [de9eMx]
    · have hm := ih ht
      rcases le_total a (de9eMx t) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem a hm
      · rw [max_eq_left h]; exact List.mem_cons_self

theorem de9e_WA_concat (p : List ℕ) (v : ℕ) (hne : p ≠ []) :
    de9eWA (p ++ [v]) ↔ de9eWA p ∧ v ≤ de9eWasc p + 1 := by
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  constructor
  · rintro ⟨h0, hall⟩
    constructor
    · constructor
      · rw [← de9e_getD_concat_lt p v 0 hpos]; exact h0
      · intro i hi hil
        have := hall i hi (by simp; omega)
        rw [de9e_getD_concat_lt p v i hil] at this
        have hcongr : (Finset.range (i - 1)).filter
            (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) =
            (Finset.range (i - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0) := by
          apply Finset.filter_congr
          intro j hj
          rw [Finset.mem_range] at hj
          rw [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v (j + 1) (by omega)]
        rwa [hcongr] at this
    · have := hall p.length (by omega) (by simp)
      rw [de9e_getD_concat_eq] at this
      have hcongr : (Finset.range (p.length - 1)).filter
          (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) =
          (Finset.range (p.length - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0) := by
        apply Finset.filter_congr
        intro j hj
        rw [Finset.mem_range] at hj
        rw [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v (j + 1) (by omega)]
      rw [hcongr] at this
      exact this
  · rintro ⟨⟨h0, hall⟩, hv⟩
    constructor
    · rw [de9e_getD_concat_lt p v 0 hpos]; exact h0
    · intro i hi hil
      simp at hil
      rcases Nat.lt_or_ge i p.length with hlt | hge
      · rw [de9e_getD_concat_lt p v i hlt]
        have := hall i hi hlt
        have hcongr : (Finset.range (i - 1)).filter
            (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) =
            (Finset.range (i - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0) := by
          apply Finset.filter_congr
          intro j hj
          rw [Finset.mem_range] at hj
          rw [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v (j + 1) (by omega)]
        rw [hcongr]
        exact this
      · have hie : i = p.length := by omega
        subst hie
        rw [de9e_getD_concat_eq]
        have hcongr : (Finset.range (p.length - 1)).filter
            (fun j => (p ++ [v]).getD j 0 ≤ (p ++ [v]).getD (j + 1) 0) =
            (Finset.range (p.length - 1)).filter (fun j => p.getD j 0 ≤ p.getD (j + 1) 0) := by
          apply Finset.filter_congr
          intro j hj
          rw [Finset.mem_range] at hj
          rw [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v (j + 1) (by omega)]
        rw [hcongr]
        exact hv

theorem de9e_AV_concat (p : List ℕ) (v : ℕ) :
    de9eAV (p ++ [v]) ↔ de9eAV p ∧ v ∉ de9eDead p := by
  constructor
  · intro hav
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, hlt, heq⟩
      apply hav
      refine ⟨i, j, k, hij, hjk, by simp; omega, ?_, ?_⟩
      · rwa [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v i (by omega)]
      · rwa [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v k (by omega)]
    · intro hvd
      rw [de9e_dead_iff] at hvd
      obtain ⟨j, hj, hjv, i, hi, hlt⟩ := hvd
      apply hav
      refine ⟨i, j, p.length, hi, hj, by simp, ?_, ?_⟩
      · rwa [de9e_getD_concat_lt p v j hj, de9e_getD_concat_lt p v i (by omega)]
      · rw [de9e_getD_concat_lt p v j hj, de9e_getD_concat_eq]; exact hjv
  · rintro ⟨hav, hvd⟩ ⟨i, j, k, hij, hjk, hk, hlt, heq⟩
    simp at hk
    rcases Nat.lt_or_ge k p.length with hkl | hkl
    · apply hav
      refine ⟨i, j, k, hij, hjk, hkl, ?_, ?_⟩
      · rwa [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v i (by omega)] at hlt
      · rwa [de9e_getD_concat_lt p v j (by omega), de9e_getD_concat_lt p v k hkl] at heq
    · have hke : k = p.length := by omega
      subst hke
      apply hvd
      rw [de9e_dead_iff]
      have hjp : j < p.length := by omega
      have hip : i < p.length := by omega
      rw [de9e_getD_concat_eq] at heq
      rw [de9e_getD_concat_lt p v j hjp, de9e_getD_concat_lt p v i hip] at hlt
      rw [de9e_getD_concat_lt p v j hjp] at heq
      exact ⟨j, hjp, heq, i, hij, hlt⟩

theorem de9e_good_concat (p : List ℕ) (v : ℕ) (hne : p ≠ []) (hg : de9eGood p) :
    de9eGood (p ++ [v]) ↔ v ≤ de9eWasc p + 1 ∧ v ∉ de9eDead p := by
  unfold de9eGood
  rw [de9e_WA_concat p v hne, de9e_AV_concat]
  constructor
  · rintro ⟨⟨_, hv⟩, _, hnd⟩; exact ⟨hv, hnd⟩
  · rintro ⟨hv, hnd⟩; exact ⟨⟨hg.1, hv⟩, hg.2, hnd⟩

theorem de9e_wasc_le_length (p : List ℕ) : de9eWasc p ≤ p.length := by
  unfold de9eWasc
  have := Finset.card_filter_le (Finset.range (p.length - 1))
    (fun j => p.getD j 0 ≤ p.getD (j + 1) 0)
  rw [Finset.card_range] at this
  omega

open Classical in
theorem de9e_good_concat_iff (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p) (v : ℕ) :
    (v ∈ (Finset.range (p.length + 2)).filter (fun v => de9eGood (p ++ [v]))) ↔
      v ≤ de9eWasc p + 1 ∧ v ∉ de9eDead p := by
  rw [Finset.mem_filter, Finset.mem_range, de9e_good_concat p v hne hg]
  have := de9e_wasc_le_length p
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by omega, h⟩

-- the rank map on admissible values below the maximum
theorem de9e_dead_concat_eq_of_lt (p : List ℕ) (v : ℕ) (hv : v < de9eMx p) :
    de9eDead (p ++ [v]) = insert v (de9eDead p) := by
  ext w
  constructor
  · intro hw
    rcases de9e_dead_concat_rev p v hw with h | ⟨rfl, _⟩
    · exact Finset.mem_insert_of_mem h
    · exact Finset.mem_insert_self _ _
  · intro hw
    rw [Finset.mem_insert] at hw
    rcases hw with heq | hw
    · rw [heq]; exact de9e_dead_concat_new p v hv
    · exact de9e_dead_concat_of p v hw

theorem de9e_dead_concat_eq_of_ge (p : List ℕ) (v : ℕ) (hv : de9eMx p ≤ v) :
    de9eDead (p ++ [v]) = de9eDead p := by
  ext w
  constructor
  · intro hw
    rcases de9e_dead_concat_rev p v hw with h | ⟨_, h⟩
    · exact h
    · omega
  · exact de9e_dead_concat_of p _

theorem de9e_rk_eq_card_filter (D : Finset ℕ) (x : ℕ) :
    de9eRk D x = ((Finset.range x).filter (fun k => k ∉ D)).card := de9e_rk_eq D x

theorem de9e_rk_lt_rk_mx (p : List ℕ) {v : ℕ} (hv : v < de9eMx p) (hnd : v ∉ de9eDead p) :
    de9eRk (de9eDead p) v < de9eU p :=
  de9e_rk_lt_of_not_mem _ hv hnd

theorem de9e_U_eq (p : List ℕ) :
    de9eU p = ((Finset.range (de9eMx p)).filter (fun k => k ∉ de9eDead p)).card :=
  de9e_rk_eq _ _

-- count of admissible values at least the maximum
theorem de9e_B_card (p : List ℕ) (hg : de9eGood p) :
    ((Finset.range (de9eWasc p + 2)).filter
      (fun v => de9eMx p ≤ v ∧ v ≤ de9eWasc p + 1 ∧ v ∉ de9eDead p)).card = de9eH p + 1 := by
  have hb := de9e_mx_le_bound p hg.1
  have hset : (Finset.range (de9eWasc p + 2)).filter
      (fun v => de9eMx p ≤ v ∧ v ≤ de9eWasc p + 1 ∧ v ∉ de9eDead p) =
      Finset.Icc (de9eMx p) (de9eWasc p + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, h1, h2, ?_⟩
      intro hd
      have := de9e_dead_lt_mx p hd
      omega
  rw [hset, Nat.card_Icc]
  unfold de9eH
  omega

theorem de9e_A_card (p : List ℕ) :
    ((Finset.range (de9eMx p)).filter (fun v => v ∉ de9eDead p)).card = de9eU p :=
  (de9e_U_eq p).symm

theorem de9e_lst_concat (p : List ℕ) (v : ℕ) : de9eLst (p ++ [v]) = v := by
  unfold de9eLst
  rw [de9e_length_concat, Nat.add_sub_cancel, de9e_getD_concat_eq]

theorem de9e_lst_le_mx (p : List ℕ) (hne : p ≠ []) : de9eLst p ≤ de9eMx p := by
  unfold de9eLst
  have := List.length_pos_iff.mpr hne
  exact de9e_getD_le_mx p (by omega)

-- A-type transition: adding v below the maximum
theorem de9e_A_params (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p) {v : ℕ}
    (hv : v < de9eMx p) (hnd : v ∉ de9eDead p) :
    de9eU (p ++ [v]) = de9eU p - 1 ∧
    de9eD (p ++ [v]) = de9eRk (de9eDead p) v ∧
    de9eH (p ++ [v]) = de9eH p + (if de9eD p ≤ de9eRk (de9eDead p) v then 1 else 0) := by
  have hD := de9e_dead_concat_eq_of_lt p v hv
  have hM : de9eMx (p ++ [v]) = de9eMx p := by rw [de9e_mx_concat]; exact max_eq_left (le_of_lt hv)
  have hb := de9e_mx_le_bound p hg.1
  refine ⟨?_, ?_, ?_⟩
  · unfold de9eU
    rw [hD, hM, de9e_rk_insert_lt _ hv hnd]
  · unfold de9eD
    rw [hD, de9e_lst_concat, de9e_rk_insert_ge _ le_rfl]
  · have hw := de9e_wasc_concat p v hne
    have hiff : (de9eLst p ≤ v) ↔ (de9eD p ≤ de9eRk (de9eDead p) v) := by
      unfold de9eD
      constructor
      · intro h; exact de9e_rk_mono _ h
      · intro h
        by_contra hlt
        have hlt' : v < de9eLst p := by omega
        have := de9e_rk_lt_of_not_mem (de9eDead p) hlt' hnd
        omega
    unfold de9eH
    rw [hM, hw]
    by_cases hc : de9eLst p ≤ v
    · rw [if_pos hc, if_pos (hiff.mp hc)]; omega
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; omega

-- B-type transition: adding v at least the maximum
theorem de9e_B_params (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p) {v : ℕ}
    (hv : de9eMx p ≤ v) :
    de9eU (p ++ [v]) = de9eU p + (v - de9eMx p) ∧
    de9eD (p ++ [v]) = de9eU p + (v - de9eMx p) ∧
    de9eH (p ++ [v]) = de9eH p + 1 - (v - de9eMx p) := by
  have hD := de9e_dead_concat_eq_of_ge p v hv
  have hM : de9eMx (p ++ [v]) = v := by rw [de9e_mx_concat]; exact max_eq_right hv
  have hlst := de9e_lst_le_mx p hne
  have hdeadcard : ((de9eDead p).filter (fun d => d < v)).card =
      ((de9eDead p).filter (fun d => d < de9eMx p)).card := by
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, _⟩
      have := de9e_dead_lt_mx p hd
      exact ⟨hd, this⟩
    · rintro ⟨hd, _⟩
      have := de9e_dead_lt_mx p hd
      exact ⟨hd, by omega⟩
  have hrank : de9eRk (de9eDead p) v = de9eU p + (v - de9eMx p) := by
    unfold de9eRk de9eU de9eRk
    rw [hdeadcard]
    have := de9e_filter_card_le (de9eDead p) (de9eMx p)
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold de9eU; rw [hD, hM]; exact hrank
  · unfold de9eD; rw [hD, de9e_lst_concat]; exact hrank
  · have hw := de9e_wasc_concat p v hne
    have hle : de9eLst p ≤ v := by omega
    unfold de9eH
    rw [hM, hw, if_pos hle]
    have hb := de9e_mx_le_bound p hg.1
    omega

-- decomposition of the extension count
open Classical in
theorem de9e_cnt_split (t : ℕ) (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p) :
    de9eCnt (t + 1) p =
      ∑ v ∈ (Finset.range (de9eMx p)).filter (fun v => v ∉ de9eDead p), de9eCnt t (p ++ [v]) +
      ∑ v ∈ Finset.Icc (de9eMx p) (de9eWasc p + 1), de9eCnt t (p ++ [v]) := by
  have hb := de9e_mx_le_bound p hg.1
  have hwl := de9e_wasc_le_length p
  simp only [de9eCnt]
  have hset : (Finset.range (p.length + 2)).filter (fun v => de9eGood (p ++ [v])) =
      (Finset.range (de9eMx p)).filter (fun v => v ∉ de9eDead p) ∪
      Finset.Icc (de9eMx p) (de9eWasc p + 1) := by
    ext v
    rw [de9e_good_concat_iff p hne hg v]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hvb, hnd⟩
      by_cases h : v < de9eMx p
      · exact Or.inl ⟨h, hnd⟩
      · exact Or.inr ⟨by omega, hvb⟩
    · rintro (⟨h, hnd⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, hnd⟩
      · refine ⟨h2, ?_⟩
        intro hd
        have := de9e_dead_lt_mx p hd
        omega
  rw [hset, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Finset.mem_filter, Finset.mem_range] at ha
  rw [Finset.mem_Icc] at hb
  omega

theorem de9e_F_succ (t u d h : ℕ) :
    de9eF (t + 1) u d h =
      (Finset.range u).sum (fun r => de9eF t (u - 1) r (h + (if d ≤ r then 1 else 0))) +
      (Finset.range (h + 1)).sum (fun j => de9eF t (u + j) (u + j) (h + 1 - j)) := rfl

theorem de9e_F_zero (u d h : ℕ) : de9eF 0 u d h = 1 := rfl

theorem de9e_rk_inj (D : Finset ℕ) {x y : ℕ} (hx : x ∉ D) (hy : y ∉ D)
    (h : de9eRk D x = de9eRk D y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := de9e_rk_lt_of_not_mem D hlt hx; omega
  · exact heq
  · have := de9e_rk_lt_of_not_mem D hgt hy; omega


theorem de9e_rk_image_A (p : List ℕ) :
    ((Finset.range (de9eMx p)).filter (fun v => v ∉ de9eDead p)).image
      (fun v => de9eRk (de9eDead p) v) = Finset.range (de9eU p) := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    rw [Finset.mem_filter, Finset.mem_range] at hv
    exact Finset.mem_range.mpr (de9e_rk_lt_rk_mx p hv.1 hv.2)
  · rw [Finset.card_range, ← de9e_A_card]
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact de9e_rk_inj _ ha.2 hb.2 hab

theorem de9e_sum_A (t : ℕ) (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p)
    (ih : ∀ q : List ℕ, q ≠ [] → de9eGood q →
      de9eCnt t q = de9eF t (de9eU q) (de9eD q) (de9eH q)) :
    ∑ v ∈ (Finset.range (de9eMx p)).filter (fun v => v ∉ de9eDead p), de9eCnt t (p ++ [v]) =
      ∑ r ∈ Finset.range (de9eU p),
        de9eF t (de9eU p - 1) r (de9eH p + (if de9eD p ≤ r then 1 else 0)) := by
  rw [← de9e_rk_image_A p]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter, Finset.mem_range] at hv
    have hb := de9e_mx_le_bound p hg.1
    have hgv : de9eGood (p ++ [v]) := (de9e_good_concat p v hne hg).mpr ⟨by omega, hv.2⟩
    rw [ih _ (by simp) hgv]
    obtain ⟨h1, h2, h3⟩ := de9e_A_params p hne hg hv.1 hv.2
    rw [h1, h2, h3]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact de9e_rk_inj _ ha.2 hb.2 hab

theorem de9e_sum_B (t : ℕ) (p : List ℕ) (hne : p ≠ []) (hg : de9eGood p)
    (ih : ∀ q : List ℕ, q ≠ [] → de9eGood q →
      de9eCnt t q = de9eF t (de9eU q) (de9eD q) (de9eH q)) :
    ∑ v ∈ Finset.Icc (de9eMx p) (de9eWasc p + 1), de9eCnt t (p ++ [v]) =
      ∑ j ∈ Finset.range (de9eH p + 1),
        de9eF t (de9eU p + j) (de9eU p + j) (de9eH p + 1 - j) := by
  have hb := de9e_mx_le_bound p hg.1
  symm
  apply Finset.sum_nbij (fun j => de9eMx p + j)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    unfold de9eH at hj
    omega
  · intro a ha b hb' hab
    simp only at hab
    omega
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_Icc] at hv
    refine ⟨v - de9eMx p, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      unfold de9eH
      omega
    · simp only
      omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hv : de9eMx p ≤ de9eMx p + j := by omega
    have hnd : de9eMx p + j ∉ de9eDead p := by
      intro hd
      have := de9e_dead_lt_mx p hd
      omega
    have hgv : de9eGood (p ++ [de9eMx p + j]) := by
      apply (de9e_good_concat p _ hne hg).mpr
      unfold de9eH at hj
      exact ⟨by omega, hnd⟩
    rw [ih _ (by simp) hgv]
    obtain ⟨h1, h2, h3⟩ := de9e_B_params p hne hg hv
    rw [h1, h2, h3]
    have hj' : de9eMx p + j - de9eMx p = j := by omega
    rw [hj']

theorem de9e_cnt_eq_F (t : ℕ) :
    ∀ p : List ℕ, p ≠ [] → de9eGood p →
      de9eCnt t p = de9eF t (de9eU p) (de9eD p) (de9eH p) := by
  induction t with
  | zero => intro p _ _; rfl
  | succ t ih =>
    intro p hne hg
    rw [de9e_cnt_split t p hne hg, de9e_F_succ, de9e_sum_A t p hne hg ih, de9e_sum_B t p hne hg ih]

theorem de9e_take_of_take (x q : List ℕ) (h : x.take q.length = q) {m : ℕ} (hm : m ≤ q.length) :
    x.take m = q.take m := by
  rw [← h, List.take_take, Nat.min_eq_left hm]

theorem de9e_take_succ (x : List ℕ) {m : ℕ} (hm : m < x.length) :
    x.take (m + 1) = x.take m ++ [x.getD m 0] := by
  rw [List.take_add_one]
  congr 1
  rw [List.getElem?_eq_getElem hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rfl

-- counting via prefixes
open Classical in
noncomputable def de9ePref (p : List ℕ) : ℕ → Finset (List ℕ)
  | 0 => {p}
  | t + 1 => ((Finset.range (p.length + 2)).filter (fun v => de9eGood (p ++ [v]))).biUnion
      (fun v => de9ePref (p ++ [v]) t)

open Classical in
theorem de9e_Pref_prop (t : ℕ) : ∀ p : List ℕ, p ≠ [] → de9eGood p → ∀ x ∈ de9ePref p t,
    x.length = p.length + t ∧ de9eGood x ∧ x.take p.length = p := by
  induction t with
  | zero =>
    intro p hne hg x hx
    simp only [de9ePref, Finset.mem_singleton] at hx
    subst hx
    exact ⟨by omega, hg, List.take_length⟩
  | succ t ih =>
    intro p hne hg x hx
    simp only [de9ePref, Finset.mem_biUnion] at hx
    obtain ⟨v, hv, hx⟩ := hx
    rw [Finset.mem_filter] at hv
    obtain ⟨h1, h2, h3⟩ := ih (p ++ [v]) (by simp) hv.2 x hx
    refine ⟨by simp at h1; omega, h2, ?_⟩
    have := de9e_take_of_take x (p ++ [v]) h3 (m := p.length) (by simp)
    rw [this]
    simp

theorem de9e_length_le_of_good (x : List ℕ) (hx : de9eGood x) {i : ℕ} (hi : i < x.length) :
    x.getD i 0 ≤ x.length + 1 := by
  have h1 := de9e_entry_le_bound x hx.1 hi
  have h2 := de9e_wasc_le_length x
  omega

theorem de9e_good_of_concat (x : List ℕ) (v : ℕ) (hne : x ≠ []) (h : de9eGood (x ++ [v])) :
    de9eGood x :=
  ⟨((de9e_WA_concat x v hne).mp h.1).1, ((de9e_AV_concat x v).mp h.2).1⟩

theorem de9e_good_take (x : List ℕ) (hx : de9eGood x) :
    ∀ m, 1 ≤ m → m ≤ x.length → de9eGood (x.take m) := by
  have key : ∀ d m, x.length = m + d → 1 ≤ m → de9eGood (x.take m) := by
    intro d
    induction d with
    | zero =>
      intro m hm hlen
      have hme : m = x.length := by omega
      subst hme
      simpa using hx
    | succ d ih =>
      intro m hm hlen
      have hnext : de9eGood (x.take (m + 1)) := ih (m + 1) (by omega) (by omega)
      have hlen' : m < x.length := by omega
      rw [de9e_take_succ x hlen'] at hnext
      have hne : x.take m ≠ [] := by
        intro h
        have hlen0 := congrArg List.length h
        rw [List.length_take] at hlen0
        simp only [List.length_nil] at hlen0
        omega
      exact de9e_good_of_concat (x.take m) _ hne hnext
  intro m hm hml
  exact key (x.length - m) m (by omega) hm

open Classical in
theorem de9e_mem_Pref_of (t : ℕ) : ∀ p : List ℕ, p ≠ [] → de9eGood p → ∀ x : List ℕ,
    x.length = p.length + t → de9eGood x → x.take p.length = p →
    x ∈ de9ePref p t := by
  induction t with
  | zero =>
    intro p hne hg x hlen hgx hpre
    simp only [de9ePref, Finset.mem_singleton]
    rw [← hpre]
    have hl : p.length = x.length := by omega
    rw [hl, List.take_length]
  | succ t ih =>
    intro p hne hg x hlen hgx hpre
    simp only [de9ePref, Finset.mem_biUnion]
    have hp0 : 0 < p.length := List.length_pos_iff.mpr hne
    have hpl : p.length < x.length := by omega
    have htk : de9eGood (p ++ [x.getD p.length 0]) := by
      have h := de9e_good_take x hgx (p.length + 1) (by omega) (by omega)
      rwa [de9e_take_succ x hpl, de9e_take_of_take x p hpre le_rfl, List.take_length] at h
    refine ⟨x.getD p.length 0, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hgood := (de9e_good_concat p (x.getD p.length 0) hne hg).mp htk
      have hwl : de9eWasc p ≤ p.length := de9e_wasc_le_length p
      exact ⟨by omega, htk⟩
    · apply ih (p ++ [x.getD p.length 0]) (by simp) htk
      · simp; omega
      · exact hgx
      · show List.take (p ++ [x.getD p.length 0]).length x = p ++ [x.getD p.length 0]
        rw [de9e_length_concat, de9e_take_succ x hpl, de9e_take_of_take x p hpre le_rfl,
          List.take_length]

open Classical in
theorem de9e_Pref_take (t : ℕ) : ∀ p : List ℕ, ∀ x ∈ de9ePref p t,
    x.length = p.length + t ∧ x.take p.length = p := by
  induction t with
  | zero =>
    intro p x hx
    simp only [de9ePref, Finset.mem_singleton] at hx
    subst hx
    exact ⟨by omega, List.take_length⟩
  | succ t ih =>
    intro p x hx
    simp only [de9ePref, Finset.mem_biUnion] at hx
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨h1, h3⟩ := ih (p ++ [v]) x hx
    refine ⟨by simp at h1; omega, ?_⟩
    have := de9e_take_of_take x (p ++ [v]) h3 (m := p.length) (by simp)
    rw [this]
    simp

theorem de9e_getD_of_take (x q : List ℕ) (h : x.take q.length = q) {i : ℕ} (hi : i < q.length) :
    x.getD i 0 = q.getD i 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem de9e_Pref_disj (t : ℕ) (p : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (de9ePref (p ++ [a]) t) (de9ePref (p ++ [b]) t) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := (de9e_Pref_take t (p ++ [a]) x hx1).2
  have h2 := (de9e_Pref_take t (p ++ [b]) x hx2).2
  apply hab
  have e1 : x.getD p.length 0 = a := by
    rw [de9e_getD_of_take x (p ++ [a]) h1 (by simp), de9e_getD_concat_eq]
  have e2 : x.getD p.length 0 = b := by
    rw [de9e_getD_of_take x (p ++ [b]) h2 (by simp), de9e_getD_concat_eq]
  omega

open Classical in
theorem de9e_Pref_card (t : ℕ) : ∀ p : List ℕ, p ≠ [] → de9eGood p →
    (de9ePref p t).card = de9eCnt t p := by
  induction t with
  | zero => intro p _ _; simp [de9ePref, de9eCnt]
  | succ t ih =>
    intro p hne hg
    simp only [de9ePref, de9eCnt]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mem_filter] at hv
      exact ih _ (by simp) hv.2
    · intro a ha b hb hab
      exact de9e_Pref_disj t p hab

theorem de9e_good_singleton : de9eGood [0] := by
  constructor
  · constructor
    · rfl
    · intro i hi hil
      simp at hil
      omega
  · rintro ⟨i, j, k, hij, hjk, hk, -⟩
    simp at hk
    omega

theorem de9e_params_singleton : de9eU [0] = 0 ∧ de9eD [0] = 0 ∧ de9eH [0] = 1 := by
  have hdead : de9eDead [0] = ∅ := by
    ext w
    rw [de9e_dead_iff]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨j, hj, -, i, hi, -⟩
    simp at hj
    omega
  have hmx : de9eMx [0] = 0 := rfl
  have hw : de9eWasc [0] = 0 := by
    unfold de9eWasc
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold de9eU de9eRk
    rw [hdead, hmx]
    simp
  · unfold de9eD de9eRk de9eLst
    rw [hdead]
    simp
  · unfold de9eH
    rw [hmx, hw]

open Classical in
theorem de9e_card_eq (t : ℕ) :
    Nat.card {x : List ℕ // x.length = t + 1 ∧ de9eGood x} = (de9ePref [0] t).card := by
  have hset : {x : List ℕ | x.length = t + 1 ∧ de9eGood x} = ↑(de9ePref [0] t) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hlen, hg⟩
      apply de9e_mem_Pref_of t [0] (by simp) de9e_good_singleton x (by simp; omega) hg
      have hx0 : x.getD 0 0 = 0 := hg.1.1
      have hpos : 0 < x.length := by omega
      cases x with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.getD_cons_zero] at hx0
        simp [hx0]
    · intro hx
      obtain ⟨h1, h2, h3⟩ := de9e_Pref_prop t [0] (by simp) de9e_good_singleton x hx
      exact ⟨by simp at h1; omega, h2⟩
  have e : {x : List ℕ // x.length = t + 1 ∧ de9eGood x} ≃ {x // x ∈ de9ePref [0] t} := Equiv.subtypeEquivRight (fun x => by rw [← Finset.mem_coe, ← hset]; rfl)
  rw [Nat.card_congr e, Nat.card_eq_finsetCard]

theorem de9e_empty_good : de9eGood ([] : List ℕ) := by
  constructor
  · constructor
    · rfl
    · intro i hi hil
      simp at hil
  · rintro ⟨i, j, k, hij, hjk, hk, -⟩
    simp at hk

theorem de9e_card_zero : Nat.card {x : List ℕ // x.length = 0 ∧ de9eGood x} = 1 := by
  have h : {x : List ℕ // x.length = 0 ∧ de9eGood x} ≃ Unit := by
    refine ⟨fun _ => (), fun _ => ⟨[], rfl, de9e_empty_good⟩, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      have := x.2.1
      exact (List.length_eq_zero_iff.mp this).symm ▸ rfl
    · intro u
      rfl
  rw [Nat.card_congr h]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  cases n with
  | zero => exact de9e_card_zero
  | succ t =>
    show Nat.card {x : List ℕ // x.length = t + 1 ∧ de9eGood x} = de9eF t 0 0 1
    rw [de9e_card_eq t, de9e_Pref_card t [0] (by simp) de9e_good_singleton,
      de9e_cnt_eq_F t [0] (by simp) de9e_good_singleton]
    obtain ⟨h1, h2, h3⟩ := de9e_params_singleton
    rw [h1, h2, h3]
