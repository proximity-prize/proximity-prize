import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate Core for KoalaBear 70.29 Bits (`Anchor25QCertCore.lean`)

Provides the multi-bank certificate verification kernel for KoalaBear `70.29`
(`T = 178,953`, `H = 35,309`, `aMax = 800`) across both ranges:
The two ranges use the caps in `tierBankLo` and `tierBankHi`.
-/

namespace Koala7000.Anchor25QCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

/-! ### 1. Equivalence of Pure-`Nat` Support Stats to `TriNodeRank24T` -/

private lemma ble_eq_ite {α : Type*} (a b : ℕ) (x y : α) :
    (if Nat.ble a b then x else y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos rfl, if_pos h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact (h (Nat.ble_eq.mp hb)).elim
    rw [hf, if_neg Bool.false_ne_true, if_neg h]

private lemma beq_zero_ite {α : Type*} (z : ℕ) (x y : α) :
    (if (z == 0) then x else y) = if z = 0 then x else y := by
  by_cases h : z = 0
  · subst h; simp
  · have hf : (z == 0) = false := beq_false_of_ne h
    rw [hf, if_neg Bool.false_ne_true, if_neg h]

private lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; rw [ble_eq_ite]; split_ifs <;> omega

private lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; rw [ble_eq_ite]; split_ifs <;> omega

theorem statsWU_eq (D w u : ℕ) :
    statsWU D w u = (triCount D w w u, triDegreeSum D w w u, triIndexSum D w w u, triDegSqSum D w w u) := by
  have hI : ∀ e w m ac ai,
      statsWU.loopI e w m ac ai =
      (ac + ∑ i ∈ Finset.range m, (min (e - i) (w - 2 * i) + 1),
       ai + ∑ i ∈ Finset.range m,
         (min (e - i) (w - 2 * i) * (min (e - i) (w - 2 * i) + 1) / 2 +
           2 * i * (min (e - i) (w - 2 * i) + 1))) := by
    intro e w m
    induction m with
    | zero => intros; simp [statsWU.loopI]
    | succ m ih =>
      intro ac ai; unfold statsWU.loopI; dsimp only
      rw [nmin_eq, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      apply Prod.ext <;> ring
  have hQ : ∀ m ac ad ai aj,
      statsWU.loopQ w u m ac ad ai aj =
      (ac + ∑ q ∈ Finset.range m, triLayerCount q w w u,
       ad + ∑ q ∈ Finset.range m, q * triLayerCount q w w u,
       ai + ∑ q ∈ Finset.range m, triLayerIndex q w w u,
       aj + ∑ q ∈ Finset.range m, q * q * triLayerCount q w w u) := by
    intro m
    induction m with
    | zero => intros; simp [statsWU.loopQ]
    | succ m ih =>
      intro ac ad ai aj; unfold statsWU.loopQ; dsimp only
      rw [nmin_eq, nmin_eq, nmin_eq, hI, zero_add, zero_add]
      change statsWU.loopQ w u m (ac + triLayerCount m w w u)
        (ad + m * triLayerCount m w w u) (ai + triLayerIndex m w w u)
        (aj + m * m * triLayerCount m w w u) = _
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  unfold statsWU triCount triDegreeSum triIndexSum triDegSqSum
  simpa using hQ (D + 1) 0 0 0 0

/-! ### 2. `BTree` Correctness Lemmas -/

private lemma shiftLeft_one (d : ℕ) : (1 : ℕ) <<< d = 2 ^ d := by
  simp [Nat.shiftLeft_eq]

private lemma BTree.get_mkConst {α : Type} (v defVal : α) (d idx : ℕ) (h : idx < 2 ^ d) :
    (BTree.mkConst v d).get defVal d idx = v := by
  induction d generalizing idx with
  | zero => simp [BTree.mkConst, BTree.get]
  | succ d ih =>
    simp only [BTree.mkConst, BTree.get, shiftLeft_one, ble_eq_ite]
    split_ifs with hge
    · exact ih (idx - 2 ^ d) (by rw [pow_succ'] at h; omega)
    · exact ih idx (by omega)

private def BTree.Balanced {α : Type} : ℕ → BTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.Balanced d ∧ r.Balanced d
  | _, _ => False

private lemma BTree.balanced_mkConst {α : Type} (v : α) (d : ℕ) : (BTree.mkConst v d).Balanced d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma BTree.balanced_addAt {d : ℕ} {t : BTree ℤ} (ht : t.Balanced d) (idx : ℕ) (δ : ℤ) :
    (t.addAt d idx δ).Balanced d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf v => cases idx <;> trivial
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp only [BTree.addAt, shiftLeft_one, ble_eq_ite]
      split_ifs
      · exact ⟨ht.1, ih ht.2 _⟩
      · exact ⟨ih ht.1 _, ht.2⟩

private lemma BTree.get_addAt {d : ℕ} {t : BTree ℤ} (ht : t.Balanced d) (idx j : ℕ) (δ : ℤ)
    (hidx : idx < 2 ^ d) (hj : j < 2 ^ d) :
    (t.addAt d idx δ).get 0 d j = t.get 0 d j + if j = idx then δ else 0 := by
  induction d generalizing t idx j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : idx = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp [BTree.addAt, BTree.get]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp only [BTree.addAt, BTree.get, shiftLeft_one, ble_eq_ite]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      by_cases hi : 2 ^ d ≤ idx <;> by_cases hjb : 2 ^ d ≤ j
      · simp only [hi, hjb, ↓reduceIte, BTree.get, shiftLeft_one, ble_eq_ite]
        rw [ih ht.2 (idx - 2 ^ d) (j - 2 ^ d) (by omega) (by omega)]
        congr 1; split_ifs <;> omega
      · simp only [hi, hjb, ↓reduceIte, BTree.get, shiftLeft_one, ble_eq_ite]
        rw [if_neg (by omega), add_zero]
      · simp only [hi, hjb, ↓reduceIte, BTree.get, shiftLeft_one, ble_eq_ite]
        rw [if_neg (by omega), add_zero]
      · simp only [hi, hjb, ↓reduceIte, BTree.get, shiftLeft_one, ble_eq_ite]
        rw [ih ht.1 idx j (by omega) (by omega)]

private lemma BTree.get_ofList {α : Type} (defVal : α) (d : ℕ) (xs : List α) (j : ℕ)
    (hj : j < 2 ^ d) (hlen : j < xs.length) :
    (BTree.ofList defVal d xs).get defVal d j = xs[j] := by
  induction d generalizing xs j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    cases xs with
    | nil => simp at hlen
    | cons x rest => rfl
  | succ d ih =>
    simp only [BTree.ofList, BTree.get, shiftLeft_one, ble_eq_ite]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    by_cases hjb : 2 ^ d ≤ j
    · rw [if_pos hjb, ih (xs.drop (2 ^ d)) (j - 2 ^ d) (by omega) (by simp; omega)]
      simp [List.getElem_drop, show 2 ^ d + (j - 2 ^ d) = j by omega]
    · rw [if_neg hjb, ih (xs.take (2 ^ d)) j (by omega) (by simp; omega)]
      simp [List.getElem_take]

private lemma BTree.toList_length {α : Type} {d : ℕ} {t : BTree α} (ht : t.Balanced d) :
    t.toList.length = 2 ^ d := by
  induction d generalizing t with
  | zero => cases t <;> [simp [BTree.toList]; cases ht]
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp [BTree.toList, ih ht.1, ih ht.2, pow_succ']; omega

private lemma BTree.getElem_toList {α : Type} (defVal : α) {d : ℕ} {t : BTree α} (ht : t.Balanced d)
    (j : ℕ) (hj : j < 2 ^ d) :
    t.toList[j]'(by rw [BTree.toList_length ht]; exact hj) = t.get defVal d j := by
  induction d generalizing t j with
  | zero =>
    cases t with
    | leaf v =>
      have hj0 : j = 0 := by omega
      subst hj0; simp [BTree.toList, BTree.get]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp only [BTree.toList, BTree.get, shiftLeft_one, ble_eq_ite]
      have hl := BTree.toList_length ht.1
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      by_cases hjb : 2 ^ d ≤ j
      · rw [if_pos hjb, List.getElem_append_right (by omega)]
        simpa [hl] using ih ht.2 (j - 2 ^ d) (by omega)
      · rw [if_neg hjb, List.getElem_append_left (by omega)]
        exact ih ht.1 j (by omega)

/-! ### 3. Exact Equivalence of `rankFromTables` to `triRank` -/

private lemma addDiff_balanced {t : BTree ℤ} (ht : t.Balanced TDEPTH) (idx : ℕ) (δ : ℤ) :
    (addDiff t idx δ).Balanced TDEPTH := by
  unfold addDiff; rw [ble_eq_ite]; split_ifs
  · exact ht
  · exact BTree.balanced_addAt ht idx δ

private lemma get_addDiff {t : BTree ℤ} (ht : t.Balanced TDEPTH) (idx j : ℕ) (δ : ℤ)
    (hj : j < 1024) :
    (addDiff t idx δ).get 0 TDEPTH j = t.get 0 TDEPTH j + if j = idx then δ else 0 := by
  unfold addDiff; rw [ble_eq_ite]
  by_cases hge : 1024 ≤ idx
  · rw [if_pos hge, if_neg (by omega), add_zero]
  · rw [if_neg hge]
    exact BTree.get_addAt ht idx j δ (by change idx < 2 ^ 10; omega) (by change j < 2 ^ 10; omega)

private lemma stride2List_length (xs : List ℤ) : (stride2List xs).length = xs.length := by
  unfold stride2List
  suffices ∀ (ys : List ℤ) (a b : ℤ), (stride2List.go ys a b).length = ys.length from this xs 0 0
  intro ys; induction ys with
  | nil => intros; rfl
  | cons x rest ih => intro a b; simp [stride2List.go, ih]

private lemma stride3List_length (xs : List ℤ) : (stride3List xs).length = xs.length := by
  unfold stride3List
  suffices ∀ (ys : List ℤ) (a b c : ℤ), (stride3List.go ys a b c).length = ys.length from this xs 0 0 0
  intro ys; induction ys with
  | nil => intros; rfl
  | cons x rest ih => intro a b c; simp [stride3List.go, ih]

private lemma zipAdd_length (xs ys : List ℤ) (h : xs.length = ys.length) :
    (zipAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [zipAdd] at h ⊢
  | cons x xr ih => cases ys with
    | nil => simp at h
    | cons y yr => simp [zipAdd, ih yr (by simpa using h)]

private lemma prefSumZ_length (xs : List ℤ) : (prefSumZ xs).length = xs.length := by
  unfold prefSumZ
  suffices ∀ (ys : List ℤ) (acc : ℤ), (prefSumZ.go ys acc).length = ys.length from this xs 0
  intro ys; induction ys with
  | nil => intros; rfl
  | cons x rest ih => intro acc; simp [prefSumZ.go, ih]

private lemma getElem_stride2List (xs : List ℤ) (k : ℕ) (hk : k < xs.length) :
    (stride2List xs)[k]'(by rw [stride2List_length]; exact hk) =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 2 = k % 2), xs.getD j 0 := by
  unfold stride2List
  suffices ∀ (ys : List ℤ) (a b : ℤ) (k : ℕ) (hk : k < ys.length),
      (stride2List.go ys a b)[k]'(by
        have hlen : ∀ (zs : List ℤ) (u v : ℤ), (stride2List.go zs u v).length = zs.length := by
          intro zs; induction zs with | nil => intros; rfl | cons _ _ ih => intro u v; simp [stride2List.go, ih]
        rw [hlen]; exact hk) =
      (if k % 2 = 0 then a else b) +
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 2 = k % 2), ys.getD j 0 by
    simpa using this xs 0 0 k hk
  intro ys
  induction ys with
  | nil => intro _ _ _ hk; simp at hk
  | cons x rest ih =>
    intro a b k hk
    cases k with
    | zero => simp [stride2List.go, Finset.sum_filter]
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      simp only [stride2List.go, List.getElem_cons_succ]
      rw [ih b (a + x) k hk']
      have hfilt : (Finset.range (k + 1 + 1)).filter (fun j => j % 2 = (k + 1) % 2) =
          (if (k + 1) % 2 = 0 then {0} else ∅) ∪
            ((Finset.range (k + 1)).filter (fun j => j % 2 = k % 2)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases j with
        | zero => split_ifs <;> simp <;> omega
        | succ j => split_ifs <;> simp <;> omega
      by_cases hpar : k % 2 = 0
      · have hpar1 : (k + 1) % 2 = 1 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 2 = (k + 1) % 2) =
            ((Finset.range (k + 1)).filter (fun j => j % 2 = k % 2)).image (· + 1) := by
          rw [hfilt, if_neg (by omega), Finset.empty_union]
        rw [hf, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [hpar, hpar1, ↓reduceIte, one_ne_zero]; rfl
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 2 = (k + 1) % 2) =
            insert 0 (((Finset.range (k + 1)).filter (fun j => j % 2 = k % 2)).image (· + 1)) := by
          rw [hfilt, if_pos hpar1]; ext j; simp
        have hdisj : (0 : ℕ) ∉ ((Finset.range (k + 1)).filter (fun j => j % 2 = k % 2)).image (· + 1) := by simp
        rw [hf, Finset.sum_insert hdisj, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [hpar, hpar1, ↓reduceIte]
        change a + x + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 2 = k % 2), rest.getD j 0 =
          a + (x + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 2 = k % 2), rest.getD j 0)
        ring

private lemma getElem_stride3List (xs : List ℤ) (k : ℕ) (hk : k < xs.length) :
    (stride3List xs)[k]'(by rw [stride3List_length]; exact hk) =
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 3 = k % 3), xs.getD j 0 := by
  unfold stride3List
  suffices ∀ (ys : List ℤ) (a b c : ℤ) (k : ℕ) (hk : k < ys.length),
      (stride3List.go ys a b c)[k]'(by
        have hlen : ∀ (zs : List ℤ) (u v w0 : ℤ), (stride3List.go zs u v w0).length = zs.length := by
          intro zs; induction zs with | nil => intros; rfl | cons _ _ ih => intro u v w0; simp [stride3List.go, ih]
        rw [hlen]; exact hk) =
      (if k % 3 = 0 then a else if k % 3 = 1 then b else c) +
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % 3 = k % 3), ys.getD j 0 by
    simpa using this xs 0 0 0 k hk
  intro ys
  induction ys with
  | nil => intro _ _ _ _ hk; simp at hk
  | cons x rest ih =>
    intro a b c k hk
    cases k with
    | zero => simp [stride3List.go, Finset.sum_filter]
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      simp only [stride3List.go, List.getElem_cons_succ]
      rw [ih b c (a + x) k hk']
      have hfilt : (Finset.range (k + 1 + 1)).filter (fun j => j % 3 = (k + 1) % 3) =
          (if (k + 1) % 3 = 0 then {0} else ∅) ∪
            ((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases j with
        | zero => split_ifs <;> simp <;> omega
        | succ j => split_ifs <;> simp <;> omega
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hne : (k + 1) % 3 = 1 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 3 = (k + 1) % 3) =
            ((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1) := by
          rw [hfilt, if_neg (by omega), Finset.empty_union]
        rw [hf, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [h0, hne, ↓reduceIte, one_ne_zero]; rfl
      · have hne : (k + 1) % 3 = 2 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 3 = (k + 1) % 3) =
            ((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1) := by
          rw [hfilt, if_neg (by omega), Finset.empty_union]
        rw [hf, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [h1, hne, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; rfl
      · have heq0 : (k + 1) % 3 = 0 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 3 = (k + 1) % 3) =
            insert 0 (((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1)) := by
          rw [hfilt, if_pos heq0]; ext j; simp
        have hdisj : (0 : ℕ) ∉ ((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1) := by simp
        rw [hf, Finset.sum_insert hdisj, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [h2, heq0, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          List.getD_cons_zero, List.getD_cons_succ]
        ring

private lemma getElem_zipAdd (xs ys : List ℤ) (h : xs.length = ys.length) (k : ℕ) (hk : k < xs.length) :
    (zipAdd xs ys)[k]'(by rw [zipAdd_length xs ys h]; exact hk) = xs[k] + ys[k]'(by omega) := by
  induction xs generalizing ys k with
  | nil => simp at hk
  | cons x xr ih =>
    cases ys with
    | nil => simp at h
    | cons y yr =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [zipAdd, List.getElem_cons_succ]
        exact ih yr (by simpa using h) k (by simpa using hk)

private lemma getElem_prefSumZ (xs : List ℤ) (k : ℕ) (hk : k < xs.length) :
    (prefSumZ xs)[k]'(by rw [prefSumZ_length]; exact hk) =
      ∑ j ∈ Finset.range (k + 1), xs.getD j 0 := by
  unfold prefSumZ
  suffices ∀ (ys : List ℤ) (acc : ℤ) (k : ℕ) (hk : k < ys.length),
      (prefSumZ.go ys acc)[k]'(by
        have hlen : ∀ (zs : List ℤ) (u : ℤ), (prefSumZ.go zs u).length = zs.length := by
          intro zs; induction zs with | nil => intros; rfl | cons _ _ ih => intro u; simp [prefSumZ.go, ih]
        rw [hlen]; exact hk) =
      acc + ∑ j ∈ Finset.range (k + 1), ys.getD j 0 by
    simpa using this xs 0 k hk
  intro ys
  induction ys with
  | nil => intro _ _ hk; simp at hk
  | cons x rest ih =>
    intro acc k hk
    cases k with
    | zero => simp [prefSumZ.go]
    | succ k =>
      simp only [prefSumZ.go, List.getElem_cons_succ]
      rw [ih (acc + x) k (by simpa using hk)]
      conv_rhs => rw [Finset.sum_range_succ']
      change acc + x + ∑ j ∈ Finset.range (k + 1), rest.getD j 0 =
        acc + ((∑ j ∈ Finset.range (k + 1), rest.getD j 0) + x)
      ring

private lemma double_pref_eq (f : ℕ → ℤ) (S : ℕ) :
    ∑ k ∈ Finset.range (S + 1), ∑ j ∈ Finset.range (k + 1), f j =
      ∑ j ∈ Finset.range (S + 1), ((S + 1 - j : ℕ) : ℤ) * f j := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun j => ((S + 1 + 1 - j : ℕ) : ℤ) * f j)]
    rw [Finset.sum_range_succ (f := f)]
    have h1 : ∑ j ∈ Finset.range (S + 1), ((S + 1 + 1 - j : ℕ) : ℤ) * f j =
        (∑ j ∈ Finset.range (S + 1), ((S + 1 - j : ℕ) : ℤ) * f j) + ∑ j ∈ Finset.range (S + 1), f j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : ((S + 1 + 1 - j : ℕ) : ℤ) = ((S + 1 - j : ℕ) : ℤ) + 1 := by omega
      rw [this]; ring
    rw [h1, show S + 1 + 1 - (S + 1) = 1 by omega]; push_cast; ring

private lemma stride2_indicator (t z j : ℕ) :
    (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2),
      ((if m = t then (1 : ℤ) else 0) + (if m = t + 2 * z then (-1 : ℤ) else 0))) =
    (if t ≤ j ∧ j < t + 2 * z ∧ (j - t) % 2 = 0 then (1 : ℤ) else 0) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2), if m = t then (1 : ℤ) else 0) =
      if t ≤ j ∧ t % 2 = j % 2 then 1 else 0 := by
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
  have h2 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2), if m = t + 2 * z then (-1 : ℤ) else 0) =
      if t + 2 * z ≤ j ∧ (t + 2 * z) % 2 = j % 2 then -1 else 0 := by
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
  rw [h1, h2]; split_ifs <;> omega

private lemma stride3_indicator (t z r1 j : ℕ) (hz : z ≤ r1) :
    (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3),
      ((if m = t + 3 * z then (1 : ℤ) else 0) + (if m = t + 3 * r1 then (-1 : ℤ) else 0))) =
    (if t + 3 * z ≤ j ∧ j < t + 3 * r1 ∧ (j - t) % 3 = 0 then (1 : ℤ) else 0) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3), if m = t + 3 * z then (1 : ℤ) else 0) =
      if t + 3 * z ≤ j ∧ (t + 3 * z) % 3 = j % 3 then 1 else 0 := by
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
  have h2 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3), if m = t + 3 * r1 then (-1 : ℤ) else 0) =
      if t + 3 * r1 ≤ j ∧ (t + 3 * r1) % 3 = j % 3 then -1 else 0 := by
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
  rw [h1, h2]; split_ifs <;> omega

private lemma sum_pos_eq_weighted_ind (S t step cnt : ℕ) (hstep : 0 < step) (ht : 0 < t) :
    (∑ j ∈ Finset.range (S + 1),
      ((S + 1 - j : ℕ) : ℤ) * (if t ≤ j ∧ j < t + step * cnt ∧ (j - t) % step = 0 then (1 : ℤ) else 0)) =
    ∑ i ∈ Finset.range cnt, (((S : ℤ) - ((t - 1 + step * i : ℕ) : ℤ)).toNat : ℤ) := by
  have hmul_sum :
      ∑ j ∈ Finset.range (S + 1),
        ((S + 1 - j : ℕ) : ℤ) * (if t ≤ j ∧ j < t + step * cnt ∧ (j - t) % step = 0 then (1 : ℤ) else 0) =
      ∑ j ∈ (Finset.range (S + 1)).filter (fun j => t ≤ j ∧ j < t + step * cnt ∧ (j - t) % step = 0),
        ((S + 1 - j : ℕ) : ℤ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hmul_sum]
  have hbij :
      ∑ j ∈ (Finset.range (S + 1)).filter (fun j => t ≤ j ∧ j < t + step * cnt ∧ (j - t) % step = 0),
        ((S + 1 - j : ℕ) : ℤ) =
      ∑ i ∈ (Finset.range cnt).filter (fun i => t + step * i ≤ S),
        ((S + 1 - (t + step * i) : ℕ) : ℤ) := by
    refine (Finset.sum_nbij (fun i => t + step * i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, by omega, by nlinarith, ?_⟩
      rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_right step i
    · intro i1 _ i2 _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left hstep (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨(j - t) / step, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        have hdiv := Nat.div_add_mod (j - t) step
        rw [hj.2.2.2, add_zero] at hdiv
        refine ⟨?_, by omega⟩
        by_contra hge; push Not at hge
        have : step * cnt ≤ step * ((j - t) / step) := Nat.mul_le_mul_left step hge
        omega
      · dsimp only
        have hdiv := Nat.div_add_mod (j - t) step
        rw [hj.2.2.2, add_zero] at hdiv; omega
    · intro _ _; rfl
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hle <;> omega

private lemma triLayerRank_shift {S q w u : ℕ} (hq : w ≤ q) :
    triLayerRank S q w w u = triLayerRank (S - (q - w)) w w w u := by
  unfold triLayerRank
  have hq0 : min q w = w := Nat.min_eq_right hq
  rw [hq0, min_self]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hsq : q - w ≤ S
  · congr 1; omega
  · have h1 : ((S : ℤ) - q + w - 2 * a + min a (min (w - a) u) - 2 * i -
        max 0 ((w : ℤ) - w - min a (min (w - a) u) + i)).toNat = 0 := by omega
    have h2 : (((S - (q - w) : ℕ) : ℤ) - w + w - 2 * a + min a (min (w - a) u) - 2 * i -
        max 0 ((w : ℤ) - w - min a (min (w - a) u) + i)).toNat = 0 := by omega
    rw [h1, h2]

private lemma triLayerRank_zero_layer (w u : ℕ) : triLayerRank 0 w w w u = 0 := by
  unfold triLayerRank
  apply Finset.sum_eq_zero; intro a ha
  apply Finset.sum_eq_zero; intro i hi
  rw [Finset.mem_range] at ha hi; omega


/-! We compute the same difference tables by columns. For fixed a, the
contributing indices form an interval followed by an arithmetic progression.
Their differences at stride three require just ten tree updates per column. -/

private theorem loop_spec (w u : ℕ) :
    ∀ m h2 h3, h2.Balanced TDEPTH → h3.Balanced TDEPTH → m ≤ w →
      (quadraticTables.loopQ w u m h2 h3).1.Balanced TDEPTH ∧
      (quadraticTables.loopQ w u m h2 h3).2.Balanced TDEPTH ∧
      (∀ j < 1024, (quadraticTables.loopQ w u m h2 h3).1.get 0 TDEPTH j = h2.get 0 TDEPTH j +
        ∑ q ∈ Finset.range m, ∑ a ∈ Finset.range (q + 1),
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z = 0 then 0 else
            let t2 := q + 2 * a + 1 - w - r
            (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * z then (-1 : ℤ) else 0)) ∧
      (∀ j < 1024, (quadraticTables.loopQ w u m h2 h3).2.get 0 TDEPTH j = h3.get 0 TDEPTH j +
        ∑ q ∈ Finset.range m, ∑ a ∈ Finset.range (q + 1),
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z ≤ r then
            let t3 := 2 * (a - r) + 1
            (if j = t3 + 3 * z then (1 : ℤ) else 0) + (if j = t3 + 3 * (r + 1) then (-1 : ℤ) else 0)
          else 0) := by
  have hA_spec : ∀ q m h2 h3, h2.Balanced TDEPTH → h3.Balanced TDEPTH → q < w → m ≤ q + 1 →
      (quadraticTables.loopA w u q m h2 h3).1.Balanced TDEPTH ∧
      (quadraticTables.loopA w u q m h2 h3).2.Balanced TDEPTH ∧
      (∀ j < 1024, (quadraticTables.loopA w u q m h2 h3).1.get 0 TDEPTH j = h2.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z = 0 then 0 else
            let t2 := q + 2 * a + 1 - w - r
            (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * z then (-1 : ℤ) else 0)) ∧
      (∀ j < 1024, (quadraticTables.loopA w u q m h2 h3).2.get 0 TDEPTH j = h3.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z ≤ r then
            let t3 := 2 * (a - r) + 1
            (if j = t3 + 3 * z then (1 : ℤ) else 0) + (if j = t3 + 3 * (r + 1) then (-1 : ℤ) else 0)
          else 0) := by
    intro q m
    induction m with
    | zero => intro h2 h3 hb2 hb3 _ _; exact ⟨hb2, hb3, fun _ _ => by simp [quadraticTables.loopA], fun _ _ => by simp [quadraticTables.loopA]⟩
    | succ m ih =>
      intro h2 h3 hb2 hb3 hqw hmq
      unfold quadraticTables.loopA; dsimp only
      simp only [nmin_eq, ble_eq_ite, beq_zero_ite]
      set r := min m (min (w - m) u)
      set z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
      set h2' := if z = 0 then h2 else addDiff (addDiff h2 (q + 2 * m + 1 - w - r) 1) (q + 2 * m + 1 - w - r + 2 * z) (-1)
      set h3' := if z ≤ r then addDiff (addDiff h3 (2 * (m - r) + 1 + 3 * z) 1) (2 * (m - r) + 1 + 3 * (r + 1)) (-1) else h3
      have hb2' : h2'.Balanced TDEPTH := by
        dsimp only [h2']
        split_ifs
        · exact hb2
        · exact addDiff_balanced (addDiff_balanced hb2 _ _) _ _
      have hb3' : h3'.Balanced TDEPTH := by
        dsimp only [h3']
        split_ifs
        · exact addDiff_balanced (addDiff_balanced hb3 _ _) _ _
        · exact hb3
      obtain ⟨hB1, hB2, hG1, hG2⟩ := ih h2' h3' hb2' hb3' hqw (by omega)
      refine ⟨hB1, hB2, ?_, ?_⟩
      · intro j hj
        change (quadraticTables.loopA w u q m h2' h3').1.get 0 TDEPTH j = _
        rw [hG1 j hj, Finset.sum_range_succ]
        have hstep : h2'.get 0 TDEPTH j =
            h2.get 0 TDEPTH j + if z = 0 then 0 else
              (if j = q + 2 * m + 1 - w - r then (1 : ℤ) else 0) + (if j = q + 2 * m + 1 - w - r + 2 * z then (-1 : ℤ) else 0) := by
          dsimp only [h2']
          by_cases hz : z = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            rw [get_addDiff (addDiff_balanced hb2 _ _) _ _ _ hj, get_addDiff hb2 _ _ _ hj]
            ring
        rw [hstep]; dsimp only [r, z]; ring
      · intro j hj
        change (quadraticTables.loopA w u q m h2' h3').2.get 0 TDEPTH j = _
        rw [hG2 j hj, Finset.sum_range_succ]
        have hstep : h3'.get 0 TDEPTH j =
            h3.get 0 TDEPTH j + if z ≤ r then
              (if j = 2 * (m - r) + 1 + 3 * z then (1 : ℤ) else 0) + (if j = 2 * (m - r) + 1 + 3 * (r + 1) then (-1 : ℤ) else 0)
            else 0 := by
          dsimp only [h3']
          by_cases hzr : z ≤ r
          · simp only [hzr, ↓reduceIte]
            rw [get_addDiff (addDiff_balanced hb3 _ _) _ _ _ hj, get_addDiff hb3 _ _ _ hj]; ring
          · simp only [hzr, ↓reduceIte, add_zero]
        rw [hstep]; dsimp only [r, z]; ring
  intro m
  induction m with
  | zero => intro h2 h3 hb2 hb3 _; exact ⟨hb2, hb3, fun _ _ => by simp [quadraticTables.loopQ], fun _ _ => by simp [quadraticTables.loopQ]⟩
  | succ m ih =>
    intro h2 h3 hb2 hb3 hmw
    unfold quadraticTables.loopQ; dsimp only
    obtain ⟨hbA1, hbA2, hgA1, hgA2⟩ := hA_spec m (m + 1) h2 h3 hb2 hb3 (by omega) le_rfl
    obtain ⟨hB1, hB2, hG1, hG2⟩ := ih _ _ hbA1 hbA2 (by omega)
    refine ⟨hB1, hB2, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Finset.sum_range_succ, hG1 j hj, hgA1 j hj]; ring
    · rw [Finset.sum_range_succ, hG2 j hj, hgA2 j hj]; ring


private def hit (k j : ℕ) : ℤ := if j = k then 1 else 0
private def turn (k j : ℕ) : ℤ := if k ≤ j ∧ k % 3 = j % 3 then 1 else 0

private lemma turn_step (k j : ℕ) : turn k j = hit k j + turn (k+3) j := by
  unfold hit turn
  split_ifs <;> omega

private lemma sum_three (k r j : ℕ) :
    ∑ i ∈ range r, hit (k + 3*i) j = turn k j - turn (k + 3*r) j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, ← Nat.add_assoc, turn_step (k+3*r)]
    ring

private lemma sum_one (k r j : ℕ) :
    ∑ i ∈ range r, hit (k+i) j =
      turn k j + turn (k+1) j + turn (k+2) j
        - turn (k+r) j - turn (k+r+1) j - turn (k+r+2) j := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [sum_range_succ, ih, turn_step (k+r), ← Nat.add_assoc]
    ring

private lemma triangle (f : ℕ → ℕ → ℤ) (w : ℕ) :
    (∑ q ∈ range w, ∑ a ∈ range (q+1), f q a) =
      ∑ a ∈ range w, ∑ i ∈ range (w-a), f (a+i) a := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih, sum_range_succ _ w, sum_range_succ _ w,
        ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      rw [show w+1-a=w-a+1 by omega, sum_range_succ, Nat.add_sub_of_le (by omega)]
    · simp

private def hTwo (w u j q a : ℕ) : ℤ :=
  let r := min a (min (w - a) u)
  let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
  if z = 0 then 0 else
    let t := q + 2 * a + 1 - w - r
    (if j = t then (1 : ℤ) else 0) + (if j = t + 2 * z then (-1 : ℤ) else 0)

private def hThree (w u j q a : ℕ) : ℤ :=
  let r := min a (min (w - a) u)
  let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
  if z ≤ r then
    let t := 2 * (a - r) + 1
    (if j = t + 3 * z then (1 : ℤ) else 0) + (if j = t + 3 * (r + 1) then (-1 : ℤ) else 0)
  else 0

private lemma minus_hit (k j : ℕ) : (if j = k then (-1 : ℤ) else 0) = -hit k j := by
  unfold hit
  split <;> simp

private lemma two_column (w u j a : ℕ) (ha : a < w) :
    (∑ i ∈ range (w-a), hTwo w u j (a+i) a) =
      let r := min a (min (w-a) u)
      let t := 2*(a-r)+1
      turn t j + turn (t+1) j - turn (t+r) j - turn (t+r+1) j -
        turn (t+r+2) j + turn (t+2+3*r) j := by
  let r := min a (min (w-a) u)
  let t := 2*(a-r)+1
  let b := w-a-r
  have eq : w-a=b+r := by omega
  have h0 : ∑ i ∈ range b, hTwo w u j (a+i) a = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    simp [hTwo, show ¬w ≤ a+i+min a (min (w-a) u) by omega]
  have h1 : (∑ i ∈ range r, hTwo w u j (a+(b+i)) a) =
      ∑ i ∈ range r, (hit (t+i) j - hit (t+2+3*i) j) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold hTwo
    have hz : (if w ≤ a+(b+i)+r then min (a+(b+i)+r-w+1) (r+1) else 0) = i+1 := by
      split <;> omega
    dsimp only
    rw [hz, ite_eq_right (by omega), show a+(b+i)+2*a+1-w-r = t+i by omega,
        show t+i+2*(i+1)=t+2+3*i by omega, minus_hit]
    rfl
  rw [show (∑ i ∈ range (w-a), hTwo w u j (a+i) a) =
        (∑ i ∈ range (b+r), hTwo w u j (a+i) a) from congrArg
          (fun n => ∑ i ∈ range n, hTwo w u j (a+i) a) eq,
      sum_range_add, h0, h1, sum_sub_distrib, sum_one, sum_three]
  dsimp only [t, r]
  ring


private lemma three_column (w u j a : ℕ) (ha : a < w) :
    (∑ i ∈ range (w-a), hThree w u j (a+i) a) =
      let r := min a (min (w-a) u)
      let t := 2*(a-r)+1
      let b : ℤ := ↑(w-a-r : ℕ)
      let m : ℤ := ↑(w-a : ℕ)
      b * turn t j + (1-b) * turn (t+3) j -
        (m+1) * turn (t+3*(r+1)) j + m * turn (t+3*(r+2)) j := by
  let r := min a (min (w-a) u)
  let t := 2*(a-r)+1
  let b := w-a-r
  have eq : w-a=b+r := by omega
  have h0 : (∑ i ∈ range b, hThree w u j (a+i) a) =
      (b : ℤ) * (hit t j - hit (t+3*(r+1)) j) := by
    rw [← nsmul_eq_mul, ← card_range b, ← sum_const, card_range]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [hThree, show ¬w ≤ a+i+min a (min (w-a) u) by omega, ↓reduceIte,
      zero_le, mul_zero, add_zero, minus_hit]
    rfl
  have h1 : (∑ i ∈ range r, hThree w u j (a+(b+i)) a) =
      ∑ i ∈ range r, (hit (t+3+3*i) j - hit (t+3*(r+1)) j) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold hThree
    have hz : (if w ≤ a+(b+i)+r then min (a+(b+i)+r-w+1) (r+1) else 0) = i+1 := by
      split <;> omega
    dsimp only
    rw [hz, ite_eq_left (by omega), show t+3*(i+1)=t+3+3*i by omega, minus_hit]
    rfl
  rw [show (∑ i ∈ range (w-a), hThree w u j (a+i) a) =
        (∑ i ∈ range (b+r), hThree w u j (a+i) a) from congrArg
          (fun n => ∑ i ∈ range n, hThree w u j (a+i) a) eq,
      sum_range_add, h0, h1, sum_sub_distrib, sum_three, sum_const, card_range,
      nsmul_eq_mul, show t+3+3*r=t+3*(r+1) by omega]
  have hd (k : ℕ) : hit k j = turn k j - turn (k+3) j := by
    rw [turn_step k]; ring
  rw [hd t, hd (t+3*(r+1)), show t+3*(r+1)+3=t+3*(r+2) by omega]
  change _ = (b : ℤ)*turn t j + (1-(b : ℤ))*turn (t+3) j -
      ((↑(w-a : ℕ) : ℤ)+1)*turn (t+3*(r+1)) j +
      (↑(w-a : ℕ) : ℤ)*turn (t+3*(r+2)) j
  rw [eq, Nat.cast_add]
  ring

private def scan (t : BTree ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ (range (j+1)).filter (fun k => k%3=j%3), t.get 0 TDEPTH k

private lemma scan_diff {t : BTree ℤ} (ht : t.Balanced TDEPTH) (idx : ℕ) (v : ℤ)
    {j : ℕ} (hj : j < 1024) :
    scan (addDiff t idx v) j = scan t j + v * turn idx j := by
  let s := (range (j+1)).filter (fun k => k%3=j%3)
  unfold scan
  rw [sum_congr (s₂:=s) (g:=fun k => t.get 0 TDEPTH k + if k=idx then v else 0)
    rfl (fun k hk => get_addDiff ht idx k v (by
      have := mem_range.mp (mem_filter.mp hk).1
      omega)), sum_add_distrib, sum_ite_eq']
  simp only [s, mem_filter, mem_range, Nat.lt_succ_iff, turn]
  split <;> simp


private theorem columns_spec (w u : ℕ) :
    ∀ n h g, h.Balanced TDEPTH → g.Balanced TDEPTH → n ≤ w →
      (columns w u n h g).1.Balanced TDEPTH ∧
      (columns w u n h g).2.Balanced TDEPTH ∧
      (∀ j < 1024, scan (columns w u n h g).1 j =
        scan h j + ∑ a ∈ range n, ∑ i ∈ range (w-a), hTwo w u j (a+i) a) ∧
      (∀ j < 1024, scan (columns w u n h g).2 j =
        scan g j + ∑ a ∈ range n, ∑ i ∈ range (w-a), hThree w u j (a+i) a) := by
  intro n
  induction n with
  | zero =>
    intro h g hh hg _
    exact ⟨hh, hg, fun j _ => by simp [columns], fun j _ => by simp [columns]⟩
  | succ a ih =>
    intro h g hh hg ha
    let r := min a (min (w-a) u)
    let t := 2*(a-r)+1
    have hh' : (pushTwo t r h).Balanced TDEPTH := by
      unfold pushTwo
      repeat' apply addDiff_balanced
      exact hh
    have hg' : (pushThree t r (w-a) g).Balanced TDEPTH := by
      unfold pushThree
      repeat' apply addDiff_balanced
      exact hg
    obtain ⟨h1,h2,h3,h4⟩ := ih _ _ hh' hg' (by omega)
    rw [columns, nmin_eq, nmin_eq]
    refine ⟨h1,h2,fun j hj => ?_,fun j hj => ?_⟩
    · rw [h3 j hj, sum_range_succ, two_column w u j a ha]
      dsimp only [t,r,pushTwo]
      rw [scan_diff (addDiff_balanced (addDiff_balanced (addDiff_balanced (addDiff_balanced (addDiff_balanced hh _ _) _ _) _ _) _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced (addDiff_balanced (addDiff_balanced (addDiff_balanced hh _ _) _ _) _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced (addDiff_balanced (addDiff_balanced hh _ _) _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced (addDiff_balanced hh _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced hh _ _) _ _ hj,
          scan_diff hh _ _ hj]
      ring
    · rw [h4 j hj, sum_range_succ, three_column w u j a ha]
      dsimp only [t,r,pushThree]
      rw [scan_diff (addDiff_balanced (addDiff_balanced (addDiff_balanced hg _ _) _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced (addDiff_balanced hg _ _) _ _) _ _ hj,
          scan_diff (addDiff_balanced hg _ _) _ _ hj,
          scan_diff hg _ _ hj]
      ring

private lemma scan_list {h g : BTree ℤ} (hh : h.Balanced TDEPTH)
    (hg : g.Balanced TDEPTH) (he : ∀ j < 1024, scan h j = g.get 0 TDEPTH j) :
    stride3List h.toList = g.toList := by
  have l1 : h.toList.length = 1024 := BTree.toList_length hh
  have l2 : g.toList.length = 1024 := BTree.toList_length hg
  apply List.ext_getElem
  · rw [stride3List_length,l1,l2]
  intro j _ hj
  rw [l2] at hj
  rw [getElem_stride3List h.toList j (by omega), BTree.getElem_toList 0 hg j hj, ← he j hj]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hk : i < h.toList.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact BTree.getElem_toList 0 hh i (by change i < 1024; omega)


private theorem lists_eq (w u : ℕ) : oldLists w u = newLists w u := by
  have hb : blank.Balanced TDEPTH := BTree.balanced_mkConst _ _
  have zero (j : ℕ) (hj : j < 1024) : blank.get 0 TDEPTH j = 0 :=
    BTree.get_mkConst 0 0 TDEPTH j hj
  have sz (j : ℕ) (hj : j < 1024) : scan blank j = 0 := by
    refine sum_eq_zero fun k hk => zero k ?_
    have := mem_range.mp (mem_filter.mp hk).1
    omega
  obtain ⟨a,b,c,d⟩ := loop_spec w u w _ _ hb hb le_rfl
  obtain ⟨e,f,g,h⟩ := columns_spec w u w _ _ hb hb le_rfl
  symm
  refine Prod.ext (scan_list e a ?_) (scan_list f b ?_)
  · intro j hj
    rw [g j hj, c j hj, sz j hj, zero j hj, ← triangle (hTwo w u j)]
    rfl
  · intro j hj
    rw [h j hj, d j hj, sz j hj, zero j hj, ← triangle (hThree w u j)]
    rfl

theorem columns_eq_quadratic (w u : ℕ) : quadraticTables w u = buildWUTables w u := by
  change finishTables w u (oldLists w u) = finishTables w u (newLists w u)
  rw [lists_eq]


/-- Master equivalence: for ANY `w ≤ D` and `S < 1024`, `rankFromTables` equals `triRank`. -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hwD : w ≤ D) (hS : S < 1024) :
    rankFromTables (buildWUTables w u).1 (buildWUTables w u).2 D w S = triRank S D w w u := by
  rw [← columns_eq_quadratic]
  have hQ_spec := loop_spec w u
  have hTail_spec : ∀ m th2, th2.Balanced TDEPTH → m ≤ w + 1 →
      (quadraticTables.loopTail w u m th2).Balanced TDEPTH ∧
      (∀ j < 1024, (quadraticTables.loopTail w u m th2).get 0 TDEPTH j = th2.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let t2 := 2 * a + 1 - r
          (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * (r + 1) then (-1 : ℤ) else 0)) := by
    intro m
    induction m with
    | zero => intro th2 hb _; exact ⟨hb, fun _ _ => by simp [quadraticTables.loopTail]⟩
    | succ m ih =>
      intro th2 hb hmw
      unfold quadraticTables.loopTail; dsimp only; simp only [nmin_eq]
      set r := min m (min (w - m) u)
      have hb' := addDiff_balanced (addDiff_balanced hb (2 * m + 1 - r) 1) (2 * m + 1 - r + 2 * (r + 1)) (-1)
      obtain ⟨hB, hG⟩ := ih _ hb' (by omega)
      refine ⟨hB, fun j hj => ?_⟩
      rw [hG j hj, get_addDiff (addDiff_balanced hb _ _) _ _ _ hj, get_addDiff hb _ _ _ hj, Finset.sum_range_succ]
      ring
  unfold quadraticTables rankFromTables
  dsimp only
  set emptyT := BTree.mkConst (0 : ℤ) TDEPTH
  have hempty_bal : emptyT.Balanced TDEPTH := BTree.balanced_mkConst 0 TDEPTH
  obtain ⟨hbh2_bal, hbh3_bal, hbh2_get, hbh3_get⟩ := hQ_spec w emptyT emptyT hempty_bal hempty_bal le_rfl
  obtain ⟨hth2_bal, hth2_get⟩ := hTail_spec (w + 1) emptyT hempty_bal le_rfl
  set bh2 := (quadraticTables.loopQ w u w emptyT emptyT).1
  set bh3 := (quadraticTables.loopQ w u w emptyT emptyT).2
  set th2 := quadraticTables.loopTail w u (w + 1) emptyT
  have hlen_bh2 : bh2.toList.length = 1024 := by simpa [TDEPTH] using BTree.toList_length hbh2_bal
  have hlen_bh3 : bh3.toList.length = 1024 := by simpa [TDEPTH] using BTree.toList_length hbh3_bal
  have hlen_th2 : th2.toList.length = 1024 := by simpa [TDEPTH] using BTree.toList_length hth2_bal
  have hlen_baseRaw : (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)).length = 1024 := by
    rw [zipAdd_length _ _ (by rw [stride2List_length, stride3List_length, hlen_bh2, hlen_bh3]),
      stride2List_length, hlen_bh2]
  have hlen_baseN : ((prefSumZ (prefSumZ (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)))).map Int.toNat).length = 1024 := by
    rw [List.length_map, prefSumZ_length, prefSumZ_length, hlen_baseRaw]
  have hlen_tailN : ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat).length = 1024 := by
    rw [List.length_map, prefSumZ_length, prefSumZ_length, prefSumZ_length, stride2List_length, hlen_th2]
  have hBase_val : ∀ k < 1024,
      (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)))).map Int.toNat)).get 0 TDEPTH k =
      ∑ q ∈ Finset.range w, triLayerRank k q w w u := by
    intro k hk
    rw [BTree.get_ofList 0 TDEPTH _ k (by change k < 2 ^ 10; omega) (by rw [hlen_baseN]; exact hk)]
    rw [List.getElem_map]
    set baseRaw := zipAdd (stride2List bh2.toList) (stride3List bh3.toList)
    have hpref2 : (prefSumZ (prefSumZ baseRaw))[k]'(by rw [prefSumZ_length, prefSumZ_length, hlen_baseRaw]; exact hk) =
        ∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) * baseRaw.getD j 0 := by
      rw [getElem_prefSumZ (prefSumZ baseRaw) k (by rw [prefSumZ_length, hlen_baseRaw]; exact hk)]
      have h1 : ∀ m ∈ Finset.range (k + 1),
          (prefSumZ baseRaw).getD m 0 = ∑ j ∈ Finset.range (m + 1), baseRaw.getD j 0 := by
        intro m hm
        have hm1024 : m < (prefSumZ baseRaw).length := by
          rw [prefSumZ_length, hlen_baseRaw]; rw [Finset.mem_range] at hm; omega
        rw [List.getD_eq_getElem _ _ hm1024, getElem_prefSumZ baseRaw m (by rw [hlen_baseRaw]; rw [Finset.mem_range] at hm; omega)]
      rw [Finset.sum_congr rfl h1, double_pref_eq]
    rw [hpref2]
    have hraw_j : ∀ j ∈ Finset.range (k + 1),
        baseRaw.getD j 0 =
        ∑ q ∈ Finset.range w, ∑ a ∈ Finset.range (q + 1),
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          (if z = 0 then (0 : ℤ) else
            let t2 := q + 2 * a + 1 - w - r
            if t2 ≤ j ∧ j < t2 + 2 * z ∧ (j - t2) % 2 = 0 then 1 else 0) +
          (if z ≤ r then
            let t3 := 2 * (a - r) + 1
            if t3 + 3 * z ≤ j ∧ j < t3 + 3 * (r + 1) ∧ (j - t3) % 3 = 0 then 1 else 0
          else 0) := by
      intro j hj
      have hj1024 : j < 1024 := by rw [Finset.mem_range] at hj; omega
      rw [List.getD_eq_getElem _ _ (by rw [hlen_baseRaw]; exact hj1024)]
      rw [getElem_zipAdd _ _ (by rw [stride2List_length, stride3List_length, hlen_bh2, hlen_bh3]) j (by rw [stride2List_length, hlen_bh2]; exact hj1024)]
      rw [getElem_stride2List bh2.toList j (by rw [hlen_bh2]; exact hj1024),
        getElem_stride3List bh3.toList j (by rw [hlen_bh3]; exact hj1024)]
      have h2_eq :
          ∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2), bh2.toList.getD m 0 =
          ∑ q ∈ Finset.range w, ∑ a ∈ Finset.range (q + 1),
            let r := min a (min (w - a) u)
            let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
            if z = 0 then (0 : ℤ) else
              let t2 := q + 2 * a + 1 - w - r
              if t2 ≤ j ∧ j < t2 + 2 * z ∧ (j - t2) % 2 = 0 then 1 else 0 := by
        have hm_val : ∀ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2),
            bh2.toList.getD m 0 =
            ∑ q ∈ Finset.range w, ∑ a ∈ Finset.range (q + 1),
              let r := min a (min (w - a) u)
              let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
              if z = 0 then (0 : ℤ) else
                let t2 := q + 2 * a + 1 - w - r
                (if m = t2 then (1 : ℤ) else 0) + (if m = t2 + 2 * z then (-1 : ℤ) else 0) := by
          intro m hm
          have hm1024 : m < 1024 := by rw [Finset.mem_filter, Finset.mem_range] at hm; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bh2]; exact hm1024),
            BTree.getElem_toList 0 hbh2_bal m (by change m < 2 ^ 10; omega), hbh2_get m hm1024,
            BTree.get_mkConst 0 0 TDEPTH m (by change m < 2 ^ 10; omega), zero_add]
        rw [Finset.sum_congr rfl hm_val, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        set r := min a (min (w - a) u)
        set z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
        by_cases hz : z = 0
        · simp only [hz, ↓reduceIte, Finset.sum_const_zero]
        · simp only [hz, ↓reduceIte]; exact stride2_indicator _ _ j
      have h3_eq :
          ∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3), bh3.toList.getD m 0 =
          ∑ q ∈ Finset.range w, ∑ a ∈ Finset.range (q + 1),
            let r := min a (min (w - a) u)
            let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
            if z ≤ r then
              let t3 := 2 * (a - r) + 1
              if t3 + 3 * z ≤ j ∧ j < t3 + 3 * (r + 1) ∧ (j - t3) % 3 = 0 then 1 else 0
            else 0 := by
        have hm_val : ∀ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3),
            bh3.toList.getD m 0 =
            ∑ q ∈ Finset.range w, ∑ a ∈ Finset.range (q + 1),
              let r := min a (min (w - a) u)
              let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
              if z ≤ r then
                let t3 := 2 * (a - r) + 1
                (if m = t3 + 3 * z then (1 : ℤ) else 0) + (if m = t3 + 3 * (r + 1) then (-1 : ℤ) else 0)
              else 0 := by
          intro m hm
          have hm1024 : m < 1024 := by rw [Finset.mem_filter, Finset.mem_range] at hm; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bh3]; exact hm1024),
            BTree.getElem_toList 0 hbh3_bal m (by change m < 2 ^ 10; omega), hbh3_get m hm1024,
            BTree.get_mkConst 0 0 TDEPTH m (by change m < 2 ^ 10; omega), zero_add]
        rw [Finset.sum_congr rfl hm_val, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        set r := min a (min (w - a) u)
        set z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
        by_cases hzr : z ≤ r
        · simp only [hzr, ↓reduceIte]; exact stride3_indicator _ _ _ j (by omega)
        · simp only [hzr, ↓reduceIte, Finset.sum_const_zero]
      rw [h2_eq, h3_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_add_distrib]
    have hZ_eq :
        (∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) * baseRaw.getD j 0) =
        ((∑ q ∈ Finset.range w, triLayerRank k q w w u : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [hraw_j j hj, Finset.mul_sum]), Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      unfold triLayerRank
      have hqw : min q w = q := Nat.min_eq_left (by omega)
      simp only [hqw]
      push_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      set r := min a (min (w - a) u)
      set z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
      have hz_le : z ≤ r + 1 := by dsimp only [z]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun j _ => mul_add _ _ _), Finset.sum_add_distrib]
      have hpart1 :
          (∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) *
            if z = 0 then (0 : ℤ) else
              if q + 2 * a + 1 - w - r ≤ j ∧ j < q + 2 * a + 1 - w - r + 2 * z ∧
                (j - (q + 2 * a + 1 - w - r)) % 2 = 0 then 1 else 0) =
          ∑ i ∈ Finset.range z,
            ((((k : ℤ) - q + w - 2 * a + r - 2 * i - max 0 ((w : ℤ) - q - r + i)).toNat : ℕ) : ℤ) := by
        by_cases hz0 : z = 0
        · simp [hz0]
        · simp only [hz0, ↓reduceIte]
          have hpos_t : 0 < q + 2 * a + 1 - w - r := by
            have : w ≤ q + r := by dsimp only [z] at hz0; split_ifs at hz0 <;> omega
            omega
          rw [sum_pos_eq_weighted_ind k (q + 2 * a + 1 - w - r) 2 z (by decide) hpos_t]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hcond : w ≤ q + r := by dsimp only [z] at hz0; split_ifs at hz0 <;> omega
          have hi_lt : i ≤ q + r - w := by dsimp only [z] at hi; rw [if_pos hcond] at hi; omega
          congr 1; omega
      have hpart2 :
          (∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) *
            if z ≤ r then
              if 2 * (a - r) + 1 + 3 * z ≤ j ∧ j < 2 * (a - r) + 1 + 3 * (r + 1) ∧
                (j - (2 * (a - r) + 1)) % 3 = 0 then 1 else 0
            else 0) =
          ∑ i ∈ Finset.Ico z (r + 1),
            ((((k : ℤ) - q + w - 2 * a + r - 2 * i - max 0 ((w : ℤ) - q - r + i)).toNat : ℕ) : ℤ) := by
        by_cases hzr : z ≤ r
        · simp only [hzr, ↓reduceIte]
          have hshift :
              (∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) *
                if 2 * (a - r) + 1 + 3 * z ≤ j ∧ j < 2 * (a - r) + 1 + 3 * (r + 1) ∧
                  (j - (2 * (a - r) + 1)) % 3 = 0 then 1 else 0) =
              ∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) *
                if 2 * (a - r) + 1 + 3 * z ≤ j ∧ j < 2 * (a - r) + 1 + 3 * z + 3 * (r + 1 - z) ∧
                  (j - (2 * (a - r) + 1 + 3 * z)) % 3 = 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; split_ifs <;> try rfl
            all_goals omega
          rw [hshift, sum_pos_eq_weighted_ind k (2 * (a - r) + 1 + 3 * z) 3 (r + 1 - z) (by decide) (by omega)]
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hge_w : (w : ℤ) - q - r + (z + i) ≥ 0 := by
            dsimp only [z] at hzr ⊢; split_ifs at hzr ⊢ <;> omega
          congr 1; omega
        · have hemp : Finset.Ico z (r + 1) = ∅ := by ext x; simp; omega
          simp [hzr, hemp]
      rw [hpart1, hpart2, show Finset.range z = Finset.Ico 0 z by ext x; simp,
        Finset.sum_Ico_consecutive _ (Nat.zero_le z) hz_le,
        show Finset.Ico 0 (r + 1) = Finset.range (r + 1) by ext x; simp]
      have hr_cast : min (a : ℤ) (min ((w - a : ℕ) : ℤ) (u : ℤ)) = (r : ℤ) := by
        dsimp only [r]; push_cast; rfl
      simp only [hr_cast]
    rw [hZ_eq, Int.toNat_natCast]
  have hTail_val : ∀ k < 1024,
      (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat)).get 0 TDEPTH k =
      ∑ m ∈ Finset.range (k + 1), triLayerRank m w w w u := by
    intro k hk
    rw [BTree.get_ofList 0 TDEPTH _ k (by change k < 2 ^ 10; omega) (by rw [hlen_tailN]; exact hk)]
    rw [List.getElem_map]
    set tailRaw := stride2List th2.toList
    have hlen_tailRaw : tailRaw.length = 1024 := by rw [stride2List_length, hlen_th2]
    have hlayer_val : ∀ m (hm : m < 1024),
        (prefSumZ (prefSumZ tailRaw))[m]'(by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hm) =
        (triLayerRank m w w w u : ℤ) := by
      intro m hm
      rw [getElem_prefSumZ (prefSumZ tailRaw) m (by rw [prefSumZ_length, hlen_tailRaw]; exact hm)]
      have h1 : ∀ p ∈ Finset.range (m + 1),
          (prefSumZ tailRaw).getD p 0 = ∑ j ∈ Finset.range (p + 1), tailRaw.getD j 0 := by
        intro p hp
        have hp1024 : p < (prefSumZ tailRaw).length := by
          rw [prefSumZ_length, hlen_tailRaw]; rw [Finset.mem_range] at hp; omega
        rw [List.getD_eq_getElem _ _ hp1024, getElem_prefSumZ tailRaw p (by rw [hlen_tailRaw]; rw [Finset.mem_range] at hp; omega)]
      rw [Finset.sum_congr rfl h1, double_pref_eq]
      have hraw_j : ∀ j ∈ Finset.range (m + 1),
          tailRaw.getD j 0 =
          ∑ a ∈ Finset.range (w + 1),
            let r := min a (min (w - a) u)
            let t2 := 2 * a + 1 - r
            if t2 ≤ j ∧ j < t2 + 2 * (r + 1) ∧ (j - t2) % 2 = 0 then (1 : ℤ) else 0 := by
        intro j hj
        have hj1024 : j < 1024 := by rw [Finset.mem_range] at hj; omega
        rw [List.getD_eq_getElem _ _ (by rw [hlen_tailRaw]; exact hj1024)]
        rw [getElem_stride2List th2.toList j (by rw [hlen_th2]; exact hj1024)]
        have hm_val : ∀ p ∈ (Finset.range (j + 1)).filter (fun p => p % 2 = j % 2),
            th2.toList.getD p 0 =
            ∑ a ∈ Finset.range (w + 1),
              let r := min a (min (w - a) u)
              let t2 := 2 * a + 1 - r
              (if p = t2 then (1 : ℤ) else 0) + (if p = t2 + 2 * (r + 1) then (-1 : ℤ) else 0) := by
          intro p hp
          have hp1024 : p < 1024 := by rw [Finset.mem_filter, Finset.mem_range] at hp; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_th2]; exact hp1024),
            BTree.getElem_toList 0 hth2_bal p (by change p < 2 ^ 10; omega), hth2_get p hp1024,
            BTree.get_mkConst 0 0 TDEPTH p (by change p < 2 ^ 10; omega), zero_add]
        rw [Finset.sum_congr rfl hm_val, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => stride2_indicator _ _ j
      rw [Finset.sum_congr rfl (fun j hj => by rw [hraw_j j hj, Finset.mul_sum]), Finset.sum_comm]
      unfold triLayerRank; simp only [min_self]; push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      set r := min a (min (w - a) u)
      rw [sum_pos_eq_weighted_ind m (2 * a + 1 - r) 2 (r + 1) (by decide) (by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; congr 1; omega
    rw [getElem_prefSumZ (prefSumZ (prefSumZ tailRaw)) k (by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hk)]
    have hsum : (∑ m ∈ Finset.range (k + 1), (prefSumZ (prefSumZ tailRaw)).getD m 0) =
        ((∑ m ∈ Finset.range (k + 1), triLayerRank m w w w u : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1024 : m < 1024 := by rw [Finset.mem_range] at hm; omega
      rw [List.getD_eq_getElem _ _ (by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hm1024)]
      exact hlayer_val m hm1024
    rw [hsum, Int.toNat_natCast]
  rw [hBase_val S hS, hTail_val S hS, ble_eq_ite]
  unfold triRank
  rw [show Finset.range (D + 1) = Finset.Ico 0 (D + 1) by ext x; simp,
    ← Finset.sum_Ico_consecutive (fun q => triLayerRank S q w w u) (Nat.zero_le w) (by omega : w ≤ D + 1),
    show Finset.Ico 0 w = Finset.range w by ext x; simp]
  have htail_eq :
      (∑ q ∈ Finset.Ico w (D + 1), triLayerRank S q w w u) =
      (∑ m ∈ Finset.range (S + 1), triLayerRank m w w w u) -
        (if D + 1 - w ≤ S then (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat)).get 0 TDEPTH (S - (D + 1 - w)) else 0) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ d ∈ Finset.range (D + 1 - w), triLayerRank S (w + d) w w u =
        ∑ d ∈ Finset.range (D + 1 - w), triLayerRank (S - d) w w w u := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [triLayerRank_shift (by omega : w ≤ w + d), Nat.add_sub_cancel_left]
    rw [hshift]
    by_cases hspan : D + 1 - w ≤ S
    · rw [if_pos hspan, hTail_val (S - (D + 1 - w)) (by omega)]
      have hbij : ∑ d ∈ Finset.range (D + 1 - w), triLayerRank (S - d) w w w u =
          ∑ m ∈ Finset.Ico (S - (D + 1 - w) + 1) (S + 1), triLayerRank m w w w u := by
        refine Finset.sum_nbij (fun d => S - d) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Ico]; omega
        · intro d1 hd1 d2 hd2 heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2; omega
        · intro m hm; rw [Finset.mem_coe, Finset.mem_Ico] at hm
          exact ⟨S - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hcon := Finset.sum_Ico_consecutive (fun m => triLayerRank m w w w u)
        (Nat.zero_le (S - (D + 1 - w) + 1)) (by omega : S - (D + 1 - w) + 1 ≤ S + 1)
      rw [show Finset.Ico 0 (S + 1) = Finset.range (S + 1) by ext x; simp,
          show Finset.Ico 0 (S - (D + 1 - w) + 1) = Finset.range (S - (D + 1 - w) + 1) by ext x; simp] at hcon
      omega
    · rw [if_neg hspan, Nat.sub_zero]
      have hsplit := Finset.sum_Ico_consecutive (fun d => triLayerRank (S - d) w w w u)
        (Nat.zero_le (S + 1)) (by omega : S + 1 ≤ D + 1 - w)
      have hzero : ∑ d ∈ Finset.Ico (S + 1) (D + 1 - w), triLayerRank (S - d) w w w u = 0 := by
        apply Finset.sum_eq_zero; intro d hd; rw [Finset.mem_Ico] at hd
        rw [Nat.sub_eq_zero_of_le (by omega), triLayerRank_zero_layer]
      rw [show Finset.Ico 0 (D + 1 - w) = Finset.range (D + 1 - w) by ext x; simp,
          show Finset.Ico 0 (S + 1) = Finset.range (S + 1) by ext x; simp, hzero, add_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_nbij (fun d => S - d) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_range] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2; omega
      · intro m hm; rw [Finset.mem_coe, Finset.mem_range] at hm
        exact ⟨S - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro _ _; rfl
  have hsub_le : (if D + 1 - w ≤ S then (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat)).get 0 TDEPTH (S - (D + 1 - w)) else 0) ≤
      ∑ m ∈ Finset.range (S + 1), triLayerRank m w w w u := by
    split_ifs with hspan
    · rw [hTail_val (S - (D + 1 - w)) (by omega)]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    · exact Nat.zero_le _
  omega

/-! ### 4. Direct `Finset.sum` Cofactor Loss Equivalence -/

/-- Direct `Finset.sum` definition of cofactor deficit (used in `Anchor25Q.lean`). -/
def cofactorLossDirect (L_bk mLo D2 w2 u2 d r W x : ℕ) : ℤ :=
  let z := min u2 (w2 / 2)
  (((w2 + 1 - z) * (z + 1) : ℕ) : ℤ) *
    ∑ q ∈ Finset.range (D2 + 1),
      max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + x - W + ((d + r : ℤ) - L_bk) * mLo)

theorem cofactorLossDirect_eq_sum (L_bk mLo D2 w2 u2 d r W x : ℕ) :
    cofactorLossDirect L_bk mLo D2 w2 u2 d r W x = cofactorLossSum L_bk mLo D2 w2 u2 d r W x := by
  unfold cofactorLossDirect cofactorLossSum
  dsimp only
  rw [nmin_eq]
  set step : ℤ := (b7014 : ℤ) + (mLo : ℤ)
  set delta : ℤ := step * (D2 : ℤ) + (x : ℤ) - (W : ℤ) + ((d + r : ℤ) - L_bk) * mLo
  have hrev : ∑ q ∈ Finset.range (D2 + 1),
      max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + x - W + ((d + r : ℤ) - L_bk) * mLo) =
      ∑ j ∈ Finset.range (D2 + 1), max (0 : ℤ) (delta - step * j) := by
    refine Finset.sum_nbij (fun q => D2 - q) ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
    · intro q1 h1 q2 h2 heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at h1 h2; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨D2 - j, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro q hq
      rw [Finset.mem_range] at hq
      have hqZ : ((D2 - q : ℕ) : ℤ) = (D2 : ℤ) - q := by omega
      dsimp only [delta, step]; rw [hqZ]; push_cast; congr 1; ring
  rw [hrev]
  by_cases hdel : delta ≤ 0
  · rw [if_pos hdel]
    have hz : ∑ j ∈ Finset.range (D2 + 1), max (0 : ℤ) (delta - step * j) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have : (0 : ℤ) ≤ step * j := by positivity
      exact max_eq_left (by linarith)
    rw [hz, mul_zero]
  · rw [if_neg hdel]
    have hstep_pos : (0 : ℤ) < step := by dsimp only [step]; unfold b7014; omega
    set tZ : ℤ := min ((D2 : ℤ) + 1) ((delta + step - 1) / step)
    have htZ_nn : 0 ≤ tZ := by
      dsimp only [tZ]; apply le_min (by omega)
      exact Int.ediv_nonneg (by omega) hstep_pos.le
    set tN : ℕ := tZ.toNat
    have htN_eq : (tN : ℤ) = tZ := Int.toNat_of_nonneg htZ_nn
    have htN_le : tN ≤ D2 + 1 := by
      have : tZ ≤ (D2 : ℤ) + 1 := min_le_left _ _
      omega
    have hpos_j : ∀ j < tN, (0 : ℤ) ≤ delta - step * j := by
      intro j hj
      have hj1 : (j : ℤ) + 1 ≤ (delta + step - 1) / step := by
        have : tZ ≤ (delta + step - 1) / step := min_le_right _ _
        omega
      have hmul := (Int.le_ediv_iff_mul_le hstep_pos).mp hj1
      nlinarith
    have hneg_j : ∀ j, tN ≤ j → j < D2 + 1 → delta - step * j ≤ 0 := by
      intro j hj1 hj2
      have htZ_eq : tZ = (delta + step - 1) / step := min_eq_right (by omega)
      have hj_ge : (delta + step - 1) / step ≤ (j : ℤ) := by omega
      have hlt : delta + step - 1 < step * ((j : ℤ) + 1) := by
        have h1 := Int.lt_ediv_add_one_mul_self (delta + step - 1) hstep_pos
        nlinarith
      nlinarith
    have hsplit : ∑ j ∈ Finset.range (D2 + 1), max (0 : ℤ) (delta - step * j) =
        ∑ j ∈ Finset.range tN, (delta - step * j) := by
      rw [show Finset.range (D2 + 1) = Finset.Ico 0 (D2 + 1) by ext u; simp,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le tN) htN_le,
        show Finset.Ico 0 tN = Finset.range tN by ext u; simp]
      have hzero : ∑ j ∈ Finset.Ico tN (D2 + 1), max (0 : ℤ) (delta - step * j) = 0 := by
        apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_Ico] at hj
        exact max_eq_left (hneg_j j hj.1 hj.2)
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun j hj => max_eq_right (hpos_j j (Finset.mem_range.mp hj))
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsum_j : (∑ j ∈ Finset.range tN, (j : ℤ)) = (tN : ℤ) * ((tN : ℤ) - 1) / 2 := by
      have h2Z : ((∑ j ∈ Finset.range tN, j : ℕ) : ℤ) * 2 = (tN : ℤ) * ((tN : ℤ) - 1) := by
        cases tN with
        | zero => simp
        | succ m =>
          have h2m := Finset.sum_range_id_mul_two (m + 1)
          have h2mZ := congrArg (Nat.cast (R := ℤ)) h2m
          push_cast at h2mZ ⊢; linarith
      have hsum_cast : (∑ j ∈ Finset.range tN, (j : ℤ)) = ((∑ j ∈ Finset.range tN, j : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hsum_cast, ← h2Z, Int.mul_ediv_cancel _ (by decide)]
    have hdiv_step : step * ((tN : ℤ) * ((tN : ℤ) - 1) / 2) = step * tZ * (tZ - 1) / 2 := by
      rw [← htN_eq]
      have hev : (2 : ℤ) ∣ (tN : ℤ) * ((tN : ℤ) - 1) := by
        rcases Nat.even_or_odd tN with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨(k : ℤ) * ((tN : ℤ) - 1), ?_⟩
          have ht2 : (tN : ℤ) = 2 * k := by omega
          rw [ht2]; ring
        · refine ⟨(tN : ℤ) * (k : ℤ), ?_⟩
          have ht2 : (tN : ℤ) - 1 = 2 * k := by omega
          rw [ht2]; ring
      rcases hev with ⟨c, hc⟩
      rw [hc, Int.mul_ediv_cancel_left _ (by decide), show step * (tN : ℤ) * ((tN : ℤ) - 1) = 2 * (step * c) by
        rw [mul_assoc, hc]; ring, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hsum_j, hdiv_step, htN_eq]
    push_cast; ring

end Koala7000.Anchor25QCert
