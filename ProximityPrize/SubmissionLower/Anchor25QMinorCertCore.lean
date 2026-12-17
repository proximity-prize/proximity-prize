import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate for KoalaBear (`Anchor25QMinorCert.lean`)

Adapted from RKursatV's 70.11 proof. These kernel checks use the bank
`(D=305, w=96, u=40, A=4000000)` at agreement 179322, `1609 ≤ m ≤ 3375`.
Intervals begin at `max(0, 131071*d - r*(1+3375))` and end at 3400000.
-/

namespace Koala7000.Anchor25QMinorCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

/-! ### 1. Exact Constants and Pure-`Nat` Support Stats -/

def D_BIG : ℕ := 305
def W_BIG : ℕ := 96
def U_BIG : ℕ := 40
/-- Extra pole depth increases the weight available for cofactors. The
corresponding pole cost is included in each interval check. -/
def L_BIG : ℕ := 801
def A_BIG : ℕ := 4000000
def T7000 : ℕ := 179322
def n7000 : ℕ := 262144
def b7000 : ℕ := 131071
def p7000 : ℕ := 2130706433
def mLo : ℕ := 1609
def mHi : ℕ := 3375
def aMax : ℕ := 3650
def hMax : ℕ := 3400000
def SMAX : ℕ := 512

private def nmin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b
private def nmax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a

private lemma ble_eq_ite {α : Type*} (a b : ℕ) (x y : α) :
    (match Nat.ble a b with | true => x | false => y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact (h (Nat.ble_eq.mp hb)).elim
    rw [hf, if_neg h]

private lemma ble_eq_ite' {α : Type*} (a b : ℕ) (x y : α) :
    (match Nat.ble a b with | false => y | true => x) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, if_pos h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact (h (Nat.ble_eq.mp hb)).elim
    rw [hf, if_neg h]

private lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; rw [ble_eq_ite]; split_ifs <;> omega

private lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; rw [ble_eq_ite]; split_ifs <;> omega

/-- Pure-`Nat` stats `(triCount, triDegreeSum, triIndexSum, triDegSqSum)` for `t = w`. -/
def statsWU (D w u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let rec loopI (e w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, ac, ai => (ac, ai)
    | i + 1, ac, ai =>
      let m := nmin (e - i) (w - 2 * i)
      loopI e w i (ac + (m + 1)) (ai + (m * (m + 1) / 2 + 2 * i * (m + 1)))
  let rec loopQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
    | 0, ac, ad, ai, aj => (ac, ad, ai, aj)
    | q + 1, ac, ad, ai, aj =>
      let e := nmin q w
      let iMax := nmin e (nmin (w / 2) u)
      let (lc, li) := loopI e w (iMax + 1) 0 0
      loopQ q (ac + lc) (ad + q * lc) (ai + li) (aj + q * q * lc)
  loopQ (D + 1) 0 0 0 0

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

/-! ### 2. Balanced Binary Tree (`IntTree` / `NatTree`, Depth 9 = 512 Leaves) -/

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α
  deriving DecidableEq

def BTree.mkConst {α : Type} (v : α) : ℕ → BTree α
  | 0 => .leaf v
  | d + 1 => let t := BTree.mkConst v d; .node t t

def BTree.get {α : Type} (defVal : α) : ℕ → BTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    let half := 1 <<< d
    match Nat.ble half idx with
    | true => r.get defVal d (idx - half)
    | false => l.get defVal d idx
  | _, _, _ => defVal

def BTree.addAt : ℕ → BTree ℤ → ℕ → ℤ → BTree ℤ
  | 0, .leaf v, 0, δ => .leaf (v + δ)
  | d + 1, .node l r, idx, δ =>
    let half := 1 <<< d
    match Nat.ble half idx with
    | true => .node l (r.addAt d (idx - half) δ)
    | false => .node (l.addAt d idx δ) r
  | _, t, _, _ => t

def BTree.ofList {α : Type} (defVal : α) : ℕ → List α → BTree α
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf defVal
  | d + 1, xs =>
    let half := 1 <<< d
    let l := xs.take half
    let r := xs.drop half
    .node (BTree.ofList defVal d l) (BTree.ofList defVal d r)

def BTree.toList {α : Type} : BTree α → List α
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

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

/-! ### 3. Exact 13-Shape Difference-Array Rank Tables (`buildWUTables`) -/

def TDEPTH : ℕ := 9 -- 2^9 = 512 = SMAX

private def addDiff (t : BTree ℤ) (idx : ℕ) (δ : ℤ) : BTree ℤ :=
  match Nat.ble 512 idx with
  | true => t
  | false => t.addAt TDEPTH idx δ

private def stride2List (xs : List ℤ) : List ℤ :=
  let rec go : List ℤ → ℤ → ℤ → List ℤ
    | [], _, _ => []
    | x :: rest, a, b =>
      let cur := a + x
      cur :: go rest b cur
  go xs 0 0

private def stride3List (xs : List ℤ) : List ℤ :=
  let rec go : List ℤ → ℤ → ℤ → ℤ → List ℤ
    | [], _, _, _ => []
    | x :: rest, a, b, c =>
      let cur := a + x
      cur :: go rest b c cur
  go xs 0 0 0

private def zipAdd (xs ys : List ℤ) : List ℤ :=
  match xs, ys with
  | x :: xr, y :: yr => (x + y) :: zipAdd xr yr
  | _, _ => []

private def prefSumZ (xs : List ℤ) : List ℤ :=
  let rec go : List ℤ → ℤ → List ℤ
    | [], _ => []
    | x :: rest, acc =>
      let acc' := acc + x
      acc' :: go rest acc'
  go xs 0

/-- Builds `(baseTree, tailTree)` of depth 9 (`Nat` trees):
- `baseTree.get 0 9 S = ∑_{q < w} triLayerRank S q w w u` for `S < SMAX`,
- `tailTree.get 0 9 S = ∑_{m ≤ S} triLayerRank m w w w u` for `S < SMAX`. -/
def buildWUTables (w u : ℕ) : BTree ℕ × BTree ℕ :=
  let rec loopA (q : ℕ) : ℕ → BTree ℤ → BTree ℤ → BTree ℤ × BTree ℤ
    | 0, h2, h3 => (h2, h3)
    | a + 1, h2, h3 =>
      let r := nmin a (nmin (w - a) u)
      let z := match Nat.ble w (q + r) with | true => nmin (q + r - w + 1) (r + 1) | false => 0
      let h2' :=
        match z with
        | 0 => h2
        | _ =>
          let t2 := q + 2 * a + 1 - w - r
          addDiff (addDiff h2 t2 1) (t2 + 2 * z) (-1)
      let h3' :=
        match Nat.ble z r with
        | false => h3
        | true =>
          let t3 := 2 * (a - r) + 1
          addDiff (addDiff h3 (t3 + 3 * z) 1) (t3 + 3 * (r + 1)) (-1)
      loopA q a h2' h3'
  let rec loopQ : ℕ → BTree ℤ → BTree ℤ → BTree ℤ × BTree ℤ
    | 0, h2, h3 => (h2, h3)
    | q + 1, h2, h3 =>
      let (h2', h3') := loopA q (q + 1) h2 h3
      loopQ q h2' h3'
  let emptyT := BTree.mkConst (0 : ℤ) TDEPTH
  let (bh2, bh3) := loopQ w emptyT emptyT
  let baseRaw := zipAdd (stride2List bh2.toList) (stride3List bh3.toList)
  let baseN := (prefSumZ (prefSumZ baseRaw)).map Int.toNat
  let rec loopTail : ℕ → BTree ℤ → BTree ℤ
    | 0, th2 => th2
    | a + 1, th2 =>
      let r := nmin a (nmin (w - a) u)
      let t2 := 2 * a + 1 - r
      loopTail a (addDiff (addDiff th2 t2 1) (t2 + 2 * (r + 1)) (-1))
  let th2 := loopTail (w + 1) emptyT
  let tailRaw := stride2List th2.toList
  let tailN := (prefSumZ (prefSumZ (prefSumZ tailRaw))).map Int.toNat
  (BTree.ofList 0 TDEPTH baseN, BTree.ofList 0 TDEPTH tailN)

def rankFromTables (baseT tailT : BTree ℕ) (D w S : ℕ) : ℕ :=
  let span := D + 1 - w
  let bVal := baseT.get 0 TDEPTH S
  let tVal := tailT.get 0 TDEPTH S
  let subVal := match Nat.ble span S with | true => tailT.get 0 TDEPTH (S - span) | false => 0
  bVal + tVal - subVal

/-! #### Exact Equivalence Proof `rankFromTables = triRank` for `S < SMAX`, `w ≤ 96`, `w ≤ D` -/

private lemma addDiff_balanced {t : BTree ℤ} (ht : t.Balanced TDEPTH) (idx : ℕ) (δ : ℤ) :
    (addDiff t idx δ).Balanced TDEPTH := by
  unfold addDiff; rw [ble_eq_ite]; split_ifs
  · exact ht
  · exact BTree.balanced_addAt ht idx δ

private lemma get_addDiff {t : BTree ℤ} (ht : t.Balanced TDEPTH) (idx j : ℕ) (δ : ℤ)
    (hj : j < 512) :
    (addDiff t idx δ).get 0 TDEPTH j = t.get 0 TDEPTH j + if j = idx then δ else 0 := by
  unfold addDiff; rw [ble_eq_ite]
  by_cases hge : 512 ≤ idx
  · rw [if_pos hge, if_neg (by omega), add_zero]
  · rw [if_neg hge]
    exact BTree.get_addAt ht idx j δ (by change idx < 2 ^ 9; omega) (by change j < 2 ^ 9; omega)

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
    | zero =>
      simp [stride2List.go, Finset.sum_filter]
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
        simp only [hpar, hpar1, ↓reduceIte, one_ne_zero]
        rfl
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
        simp only [h0, hne, ↓reduceIte, one_ne_zero]
        rfl
      · have hne : (k + 1) % 3 = 2 := by omega
        have hf : (Finset.range (k + 1 + 1)).filter (fun j => j % 3 = (k + 1) % 3) =
            ((Finset.range (k + 1)).filter (fun j => j % 3 = k % 3)).image (· + 1) := by
          rw [hfilt, if_neg (by omega), Finset.empty_union]
        rw [hf, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [h1, hne, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        rfl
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
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
  have h2 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 2 = j % 2), if m = t + 2 * z then (-1 : ℤ) else 0) =
      if t + 2 * z ≤ j ∧ (t + 2 * z) % 2 = j % 2 then -1 else 0 := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
  rw [h1, h2]; split_ifs <;> omega

private lemma stride3_indicator (t z r1 j : ℕ) (hz : z ≤ r1) :
    (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3),
      ((if m = t + 3 * z then (1 : ℤ) else 0) + (if m = t + 3 * r1 then (-1 : ℤ) else 0))) =
    (if t + 3 * z ≤ j ∧ j < t + 3 * r1 ∧ (j - t) % 3 = 0 then (1 : ℤ) else 0) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3), if m = t + 3 * z then (1 : ℤ) else 0) =
      if t + 3 * z ≤ j ∧ (t + 3 * z) % 3 = j % 3 then 1 else 0 := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
  have h2 : (∑ m ∈ (Finset.range (j + 1)).filter (fun m => m % 3 = j % 3), if m = t + 3 * r1 then (-1 : ℤ) else 0) =
      if t + 3 * r1 ≤ j ∧ (t + 3 * r1) % 3 = j % 3 then -1 else 0 := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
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
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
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
    · intro i1 _ i2 _ heq
      dsimp only at heq
      have : step * i1 = step * i2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hstep this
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
        rw [hj.2.2.2, add_zero] at hdiv
        omega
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

/-- Master equivalence: for `w ≤ 96`, `w ≤ D`, and `S < SMAX`, `rankFromTables` equals `triRank`! -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hw : w ≤ 96) (hwD : w ≤ D) (hS : S < SMAX) :
    rankFromTables (buildWUTables w u).1 (buildWUTables w u).2 D w S = triRank S D w w u := by
  -- Step 1: Characterize `(bh2, bh3)` leaf values for `j < 512`
  have hA_spec : ∀ q m h2 h3, h2.Balanced TDEPTH → h3.Balanced TDEPTH → q < w → m ≤ q + 1 →
      (buildWUTables.loopA w u q m h2 h3).1.Balanced TDEPTH ∧
      (buildWUTables.loopA w u q m h2 h3).2.Balanced TDEPTH ∧
      (∀ j < 512, (buildWUTables.loopA w u q m h2 h3).1.get 0 TDEPTH j = h2.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z = 0 then 0 else
            let t2 := q + 2 * a + 1 - w - r
            (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * z then (-1 : ℤ) else 0)) ∧
      (∀ j < 512, (buildWUTables.loopA w u q m h2 h3).2.get 0 TDEPTH j = h3.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z ≤ r then
            let t3 := 2 * (a - r) + 1
            (if j = t3 + 3 * z then (1 : ℤ) else 0) + (if j = t3 + 3 * (r + 1) then (-1 : ℤ) else 0)
          else 0) := by
    intro q m
    induction m with
    | zero => intro h2 h3 hb2 hb3 _ _; exact ⟨hb2, hb3, fun _ _ => by simp [buildWUTables.loopA], fun _ _ => by simp [buildWUTables.loopA]⟩
    | succ m ih =>
      intro h2 h3 hb2 hb3 hqw hmq
      unfold buildWUTables.loopA; dsimp only
      simp only [nmin_eq, ble_eq_ite, ble_eq_ite']
      set r := min m (min (w - m) u)
      set z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
      set h2' := match z with | 0 => h2 | _ => addDiff (addDiff h2 (q + 2 * m + 1 - w - r) 1) (q + 2 * m + 1 - w - r + 2 * z) (-1)
      set h3' := if z ≤ r then addDiff (addDiff h3 (2 * (m - r) + 1 + 3 * z) 1) (2 * (m - r) + 1 + 3 * (r + 1)) (-1) else h3
      have hb2' : h2'.Balanced TDEPTH := by
        dsimp only [h2']
        cases z with
        | zero => exact hb2
        | succ _ => exact addDiff_balanced (addDiff_balanced hb2 _ _) _ _
      have hb3' : h3'.Balanced TDEPTH := by
        dsimp only [h3']
        split_ifs
        · exact addDiff_balanced (addDiff_balanced hb3 _ _) _ _
        · exact hb3
      obtain ⟨hB1, hB2, hG1, hG2⟩ := ih h2' h3' hb2' hb3' hqw (by omega)
      refine ⟨hB1, hB2, ?_, ?_⟩
      · intro j hj
        change (buildWUTables.loopA w u q m h2' h3').1.get 0 TDEPTH j = _
        rw [hG1 j hj, Finset.sum_range_succ]
        have hstep : h2'.get 0 TDEPTH j =
            h2.get 0 TDEPTH j + if z = 0 then 0 else
              (if j = q + 2 * m + 1 - w - r then (1 : ℤ) else 0) + (if j = q + 2 * m + 1 - w - r + 2 * z then (-1 : ℤ) else 0) := by
          dsimp only [h2']
          cases hz : z with
          | zero => simp
          | succ z0 =>
            change (addDiff (addDiff h2 (q + 2 * m + 1 - w - r) 1) (q + 2 * m + 1 - w - r + 2 * (z0 + 1)) (-1)).get 0 TDEPTH j = _
            rw [if_neg (Nat.succ_ne_zero z0), get_addDiff (addDiff_balanced hb2 _ _) _ _ _ hj, get_addDiff hb2 _ _ _ hj]
            ring
        rw [hstep]; dsimp only [r, z]; ring
      · intro j hj
        change (buildWUTables.loopA w u q m h2' h3').2.get 0 TDEPTH j = _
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
  have hQ_spec : ∀ m h2 h3, h2.Balanced TDEPTH → h3.Balanced TDEPTH → m ≤ w →
      (buildWUTables.loopQ w u m h2 h3).1.Balanced TDEPTH ∧
      (buildWUTables.loopQ w u m h2 h3).2.Balanced TDEPTH ∧
      (∀ j < 512, (buildWUTables.loopQ w u m h2 h3).1.get 0 TDEPTH j = h2.get 0 TDEPTH j +
        ∑ q ∈ Finset.range m, ∑ a ∈ Finset.range (q + 1),
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z = 0 then 0 else
            let t2 := q + 2 * a + 1 - w - r
            (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * z then (-1 : ℤ) else 0)) ∧
      (∀ j < 512, (buildWUTables.loopQ w u m h2 h3).2.get 0 TDEPTH j = h3.get 0 TDEPTH j +
        ∑ q ∈ Finset.range m, ∑ a ∈ Finset.range (q + 1),
          let r := min a (min (w - a) u)
          let z := if w ≤ q + r then min (q + r - w + 1) (r + 1) else 0
          if z ≤ r then
            let t3 := 2 * (a - r) + 1
            (if j = t3 + 3 * z then (1 : ℤ) else 0) + (if j = t3 + 3 * (r + 1) then (-1 : ℤ) else 0)
          else 0) := by
    intro m
    induction m with
    | zero => intro h2 h3 hb2 hb3 _; exact ⟨hb2, hb3, fun _ _ => by simp [buildWUTables.loopQ], fun _ _ => by simp [buildWUTables.loopQ]⟩
    | succ m ih =>
      intro h2 h3 hb2 hb3 hmw
      unfold buildWUTables.loopQ; dsimp only
      obtain ⟨hbA1, hbA2, hgA1, hgA2⟩ := hA_spec m (m + 1) h2 h3 hb2 hb3 (by omega) le_rfl
      obtain ⟨hB1, hB2, hG1, hG2⟩ := ih _ _ hbA1 hbA2 (by omega)
      refine ⟨hB1, hB2, fun j hj => ?_, fun j hj => ?_⟩
      · rw [Finset.sum_range_succ, hG1 j hj, hgA1 j hj]; ring
      · rw [Finset.sum_range_succ, hG2 j hj, hgA2 j hj]; ring
  have hTail_spec : ∀ m th2, th2.Balanced TDEPTH → m ≤ w + 1 →
      (buildWUTables.loopTail w u m th2).Balanced TDEPTH ∧
      (∀ j < 512, (buildWUTables.loopTail w u m th2).get 0 TDEPTH j = th2.get 0 TDEPTH j +
        ∑ a ∈ Finset.range m,
          let r := min a (min (w - a) u)
          let t2 := 2 * a + 1 - r
          (if j = t2 then (1 : ℤ) else 0) + (if j = t2 + 2 * (r + 1) then (-1 : ℤ) else 0)) := by
    intro m
    induction m with
    | zero => intro th2 hb _; exact ⟨hb, fun _ _ => by simp [buildWUTables.loopTail]⟩
    | succ m ih =>
      intro th2 hb hmw
      unfold buildWUTables.loopTail; dsimp only; simp only [nmin_eq]
      set r := min m (min (w - m) u)
      have hb' := addDiff_balanced (addDiff_balanced hb (2 * m + 1 - r) 1) (2 * m + 1 - r + 2 * (r + 1)) (-1)
      obtain ⟨hB, hG⟩ := ih _ hb' (by omega)
      refine ⟨hB, fun j hj => ?_⟩
      rw [hG j hj, get_addDiff (addDiff_balanced hb _ _) _ _ _ hj, get_addDiff hb _ _ _ hj, Finset.sum_range_succ]
      ring
  -- Step 2: Evaluate `baseT.get 0 TDEPTH S` and `tailT.get 0 TDEPTH m` for any `m < SMAX`
  unfold buildWUTables rankFromTables
  dsimp only
  set emptyT := BTree.mkConst (0 : ℤ) TDEPTH
  have hempty_bal : emptyT.Balanced TDEPTH := BTree.balanced_mkConst 0 TDEPTH
  obtain ⟨hbh2_bal, hbh3_bal, hbh2_get, hbh3_get⟩ := hQ_spec w emptyT emptyT hempty_bal hempty_bal le_rfl
  obtain ⟨hth2_bal, hth2_get⟩ := hTail_spec (w + 1) emptyT hempty_bal le_rfl
  set bh2 := (buildWUTables.loopQ w u w emptyT emptyT).1
  set bh3 := (buildWUTables.loopQ w u w emptyT emptyT).2
  set th2 := buildWUTables.loopTail w u (w + 1) emptyT
  have hlen_bh2 : bh2.toList.length = 512 := by simpa [TDEPTH] using BTree.toList_length hbh2_bal
  have hlen_bh3 : bh3.toList.length = 512 := by simpa [TDEPTH] using BTree.toList_length hbh3_bal
  have hlen_th2 : th2.toList.length = 512 := by simpa [TDEPTH] using BTree.toList_length hth2_bal
  have hlen_baseRaw : (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)).length = 512 := by
    rw [zipAdd_length _ _ (by rw [stride2List_length, stride3List_length, hlen_bh2, hlen_bh3]),
      stride2List_length, hlen_bh2]
  have hlen_baseN : ((prefSumZ (prefSumZ (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)))).map Int.toNat).length = 512 := by
    rw [List.length_map, prefSumZ_length, prefSumZ_length, hlen_baseRaw]
  have hlen_tailN : ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat).length = 512 := by
    rw [List.length_map, prefSumZ_length, prefSumZ_length, prefSumZ_length, stride2List_length, hlen_th2]
  have hBase_val : ∀ k < 512,
      (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (zipAdd (stride2List bh2.toList) (stride3List bh3.toList)))).map Int.toNat)).get 0 TDEPTH k =
      ∑ q ∈ Finset.range w, triLayerRank k q w w u := by
    intro k hk
    rw [BTree.get_ofList 0 TDEPTH _ k (by change k < 2 ^ 9; omega) (by rw [hlen_baseN]; exact hk)]
    rw [List.getElem_map]
    set baseRaw := zipAdd (stride2List bh2.toList) (stride3List bh3.toList)
    have hpref2 : (prefSumZ (prefSumZ baseRaw))[k]'(by rw [prefSumZ_length, prefSumZ_length, hlen_baseRaw]; exact hk) =
        ∑ j ∈ Finset.range (k + 1), ((k + 1 - j : ℕ) : ℤ) * baseRaw.getD j 0 := by
      rw [getElem_prefSumZ (prefSumZ baseRaw) k (by rw [prefSumZ_length, hlen_baseRaw]; exact hk)]
      have h1 : ∀ m ∈ Finset.range (k + 1),
          (prefSumZ baseRaw).getD m 0 = ∑ j ∈ Finset.range (m + 1), baseRaw.getD j 0 := by
        intro m hm
        have hm512 : m < (prefSumZ baseRaw).length := by
          rw [prefSumZ_length, hlen_baseRaw]; rw [Finset.mem_range] at hm; omega
        rw [List.getD_eq_getElem _ _ hm512, getElem_prefSumZ baseRaw m (by rw [hlen_baseRaw]; rw [Finset.mem_range] at hm; omega)]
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
      have hj512 : j < 512 := by rw [Finset.mem_range] at hj; omega
      rw [List.getD_eq_getElem _ _ (by rw [hlen_baseRaw]; exact hj512)]
      rw [getElem_zipAdd _ _ (by rw [stride2List_length, stride3List_length, hlen_bh2, hlen_bh3]) j (by rw [stride2List_length, hlen_bh2]; exact hj512)]
      rw [getElem_stride2List bh2.toList j (by rw [hlen_bh2]; exact hj512),
        getElem_stride3List bh3.toList j (by rw [hlen_bh3]; exact hj512)]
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
          have hm512 : m < 512 := by rw [Finset.mem_filter, Finset.mem_range] at hm; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bh2]; exact hm512),
            BTree.getElem_toList 0 hbh2_bal m (by change m < 2 ^ 9; omega), hbh2_get m hm512,
            BTree.get_mkConst 0 0 TDEPTH m (by change m < 2 ^ 9; omega), zero_add]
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
          have hm512 : m < 512 := by rw [Finset.mem_filter, Finset.mem_range] at hm; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_bh3]; exact hm512),
            BTree.getElem_toList 0 hbh3_bal m (by change m < 2 ^ 9; omega), hbh3_get m hm512,
            BTree.get_mkConst 0 0 TDEPTH m (by change m < 2 ^ 9; omega), zero_add]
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
            congr 1
            split_ifs <;> try rfl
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
  -- Step 3: Evaluate `tailT.get 0 TDEPTH k = ∑ m ∈ range (k + 1), triLayerRank m w w w u`
  have hTail_val : ∀ k < 512,
      (BTree.ofList 0 TDEPTH ((prefSumZ (prefSumZ (prefSumZ (stride2List th2.toList)))).map Int.toNat)).get 0 TDEPTH k =
      ∑ m ∈ Finset.range (k + 1), triLayerRank m w w w u := by
    intro k hk
    rw [BTree.get_ofList 0 TDEPTH _ k (by change k < 2 ^ 9; omega) (by rw [hlen_tailN]; exact hk)]
    rw [List.getElem_map]
    set tailRaw := stride2List th2.toList
    have hlen_tailRaw : tailRaw.length = 512 := by rw [stride2List_length, hlen_th2]
    have hlayer_val : ∀ m (hm : m < 512),
        (prefSumZ (prefSumZ tailRaw))[m]'(by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hm) =
        (triLayerRank m w w w u : ℤ) := by
      intro m hm
      rw [getElem_prefSumZ (prefSumZ tailRaw) m (by rw [prefSumZ_length, hlen_tailRaw]; exact hm)]
      have h1 : ∀ p ∈ Finset.range (m + 1),
          (prefSumZ tailRaw).getD p 0 = ∑ j ∈ Finset.range (p + 1), tailRaw.getD j 0 := by
        intro p hp
        have hp512 : p < (prefSumZ tailRaw).length := by
          rw [prefSumZ_length, hlen_tailRaw]; rw [Finset.mem_range] at hp; omega
        rw [List.getD_eq_getElem _ _ hp512, getElem_prefSumZ tailRaw p (by rw [hlen_tailRaw]; rw [Finset.mem_range] at hp; omega)]
      rw [Finset.sum_congr rfl h1, double_pref_eq]
      have hraw_j : ∀ j ∈ Finset.range (m + 1),
          tailRaw.getD j 0 =
          ∑ a ∈ Finset.range (w + 1),
            let r := min a (min (w - a) u)
            let t2 := 2 * a + 1 - r
            if t2 ≤ j ∧ j < t2 + 2 * (r + 1) ∧ (j - t2) % 2 = 0 then (1 : ℤ) else 0 := by
        intro j hj
        have hj512 : j < 512 := by rw [Finset.mem_range] at hj; omega
        rw [List.getD_eq_getElem _ _ (by rw [hlen_tailRaw]; exact hj512)]
        rw [getElem_stride2List th2.toList j (by rw [hlen_th2]; exact hj512)]
        have hm_val : ∀ p ∈ (Finset.range (j + 1)).filter (fun p => p % 2 = j % 2),
            th2.toList.getD p 0 =
            ∑ a ∈ Finset.range (w + 1),
              let r := min a (min (w - a) u)
              let t2 := 2 * a + 1 - r
              (if p = t2 then (1 : ℤ) else 0) + (if p = t2 + 2 * (r + 1) then (-1 : ℤ) else 0) := by
          intro p hp
          have hp512 : p < 512 := by rw [Finset.mem_filter, Finset.mem_range] at hp; omega
          rw [List.getD_eq_getElem _ _ (by rw [hlen_th2]; exact hp512),
            BTree.getElem_toList 0 hth2_bal p (by change p < 2 ^ 9; omega), hth2_get p hp512,
            BTree.get_mkConst 0 0 TDEPTH p (by change p < 2 ^ 9; omega), zero_add]
        rw [Finset.sum_congr rfl hm_val, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => stride2_indicator _ _ j
      rw [Finset.sum_congr rfl (fun j hj => by rw [hraw_j j hj, Finset.mul_sum]), Finset.sum_comm]
      unfold triLayerRank
      simp only [min_self]
      push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      set r := min a (min (w - a) u)
      rw [sum_pos_eq_weighted_ind m (2 * a + 1 - r) 2 (r + 1) (by decide) (by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      congr 1; omega
    rw [getElem_prefSumZ (prefSumZ (prefSumZ tailRaw)) k (by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hk)]
    have hsum : (∑ m ∈ Finset.range (k + 1), (prefSumZ (prefSumZ tailRaw)).getD m 0) =
        ((∑ m ∈ Finset.range (k + 1), triLayerRank m w w w u : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm512 : m < 512 := by rw [Finset.mem_range] at hm; omega
      rw [List.getD_eq_getElem _ _ (by rw [prefSumZ_length, prefSumZ_length, hlen_tailRaw]; exact hm512)]
      exact hlayer_val m hm512
    rw [hsum, Int.toNat_natCast]
  -- Step 4: Combine `baseT` and `tailT`!
  have hS512 : S < 512 := by unfold SMAX at hS; omega
  rw [hBase_val S hS512, hTail_val S hS512, ble_eq_ite]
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

/-! ### 4. Supporting-Line Interval Checker & Certificate Data -/

structure AQInterval where
  s : ℕ
  c : ℕ
  lo : ℕ
  hi : ℕ
  b0 : ℕ
  b1 : ℕ

/-- Exact cofactor negative-length deficit sum `∑_{q=0}^{D2} [(b + mLo)*q + x - W + (d + r - L)*mLo]_+`. -/
def cofactorLossSum (D2 w2 u2 d r : ℕ) (W x : ℕ) : ℤ :=
  let step : ℤ := b7000 + mLo
  let delta : ℤ := step * (D2 : ℤ) + (x : ℤ) - (W : ℤ) + ((d + r : ℤ) - L_BIG) * mLo
  if delta ≤ 0 then 0
  else
    let t : ℤ := min ((D2 : ℤ) + 1) ((delta + step - 1) / step)
    let z : ℕ := nmin u2 (w2 / 2)
    (delta * t - step * t * (t - 1) / 2) * ((w2 + 1 - z : ℕ) : ℤ) * ((z + 1 : ℕ) : ℤ)

/-- Direct `Finset.sum` definition of cofactor deficit (used in `Anchor25Q.lean`). -/
def cofactorLossDirect (D2 w2 u2 d r : ℕ) (W x : ℕ) : ℤ :=
  let z := min u2 (w2 / 2)
  (((w2 + 1 - z) * (z + 1) : ℕ) : ℤ) *
    ∑ q ∈ Finset.range (D2 + 1),
      max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + x - W + ((d + r : ℤ) - L_BIG) * mLo)

theorem cofactorLossDirect_eq_sum (D2 w2 u2 d r W x : ℕ) :
    cofactorLossDirect D2 w2 u2 d r W x = cofactorLossSum D2 w2 u2 d r W x := by
  unfold cofactorLossDirect cofactorLossSum
  dsimp only
  rw [nmin_eq]
  set step : ℤ := (b7000 : ℤ) + (mLo : ℤ)
  set delta : ℤ := step * (D2 : ℤ) + (x : ℤ) - (W : ℤ) + ((d + r : ℤ) - L_BIG) * mLo
  have hrev : ∑ q ∈ Finset.range (D2 + 1),
      max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + x - W + ((d + r : ℤ) - L_BIG) * mLo) =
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
    have hstep_pos : (0 : ℤ) < step := by unfold step b7000 mLo; decide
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
      have hnot : ¬((D2 : ℤ) + 1 ≤ (delta + step - 1) / step) := by omega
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
          push_cast at h2mZ ⊢
          linarith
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

/-- Precomputed bank tables and statistics. -/
def yTables : BTree ℕ × BTree ℕ := buildWUTables W_BIG U_BIG
def yStats : ℕ × ℕ × ℕ × ℕ := statsWU D_BIG W_BIG U_BIG

def evalMaxPair (yB yT pB pT : BTree ℕ) (D2 w2 d r s c a beta : ℕ) : ℤ × ℤ :=
  let pc : ℤ := (A_BIG + 1 : ℕ) - a
  let rec loopV : ℕ → ℤ → ℤ → ℤ × ℤ
    | 0, mc, top => (mc, top)
    | v + 1, mc, top =>
      let dep := s - c * v
      let cy : ℤ := rankFromTables yB yT D_BIG W_BIG dep
      let cp : ℤ := rankFromTables pB pT D2 w2 (dep - v)
      let fv : ℤ := (A_BIG + 1 : ℤ) * cy - pc * cp
      let mc' := if mc < fv then fv else mc
      let tv := fv - (beta : ℤ) * (v : ℤ)
      let top' := if top < tv then tv else top
      loopV v mc' top'
  loopV (d + r + 1) 0 0

def evalEndpointDelta (yR yN yI0 pR pN pI0 fee : ℤ) (D2 w2 u2 d r s c a beta : ℕ)
    (mc top : ℤ) (x : ℕ) : ℤ :=
  let W : ℕ := s * T7000 - c * x
  let pc : ℤ := (A_BIG + 1 : ℕ) - a
  let loss : ℤ := cofactorLossSum D2 w2 u2 d r W x
  let mcost : ℤ := ((n7000 - T7000 : ℕ) : ℤ) * mc + (T7000 : ℤ) * top + (x : ℤ) * (beta : ℤ)
  (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + yI0) -
    pc * (pR * ((W : ℤ) - x + 3 * mHi) - b7000 * pN + pI0 + loss) - mcost - mHi * fee

def checkInterval (yB yT pB pT : BTree ℕ) (yR yN yI0 pR pN pI0 fee : ℤ)
    (D2 w2 u2 d r expectedLo : ℕ) (iv : AQInterval) : Bool :=
  let wOk :=
    Nat.ble iv.s (SMAX - 1) &&
    (iv.lo == expectedLo) &&
    Nat.ble iv.lo iv.hi &&
    Nat.ble (iv.c * iv.hi + 1) (iv.s * T7000) &&
    Nat.ble ((iv.s * T7000 - iv.c * iv.lo) + L_BIG * mHi + hMax + 1) p7000
  if !wOk then false
  else
    let (mc1, top1) := evalMaxPair yB yT pB pT D2 w2 d r iv.s iv.c 1 iv.b0
    let (mc2, top2) := evalMaxPair yB yT pB pT D2 w2 d r iv.s iv.c aMax iv.b1
    let d1Lo := evalEndpointDelta yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.b0 mc1 top1 iv.lo
    let d1Hi := evalEndpointDelta yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.b0 mc1 top1 iv.hi
    let d2Lo := evalEndpointDelta yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax iv.b1 mc2 top2 iv.lo
    let d2Hi := evalEndpointDelta yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax iv.b1 mc2 top2 iv.hi
    decide (0 < d1Lo) && decide (0 < d1Hi) && decide (0 < d2Lo) && decide (0 < d2Hi)

def checkIntervalList (yB yT pB pT : BTree ℕ) (yR yN yI0 pR pN pI0 fee : ℤ)
    (D2 w2 u2 d r : ℕ) : ℕ → List AQInterval → Bool
  | expectedLo, [] => expectedLo == hMax + 1
  | expectedLo, iv :: rest =>
    checkInterval yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r expectedLo iv &&
    checkIntervalList yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r (iv.hi + 1) rest

def lamStart (d r : ℕ) : ℕ :=
  b7000 * d - (r + r * mHi)

def checkProfile (yB yT pB pT : BTree ℕ) (d r h : ℕ) (ivs : List AQInterval) : Bool :=
  let (yR, yN, yI0, yJ) := yStats
  let D2 := D_BIG - d
  let w2 := W_BIG - r
  let u2 := U_BIG - h
  let (pR, pN, pI0, _) := statsWU D2 w2 u2
  let fee1 : ℤ := (D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN)
  let fee2 : ℤ := (yJ : ℤ) - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR
  let fee : ℤ := max 0 (max fee1 fee2)
  checkIntervalList yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r (lamStart d r) ivs

def checkGroup (r h : ℕ) (grp : List (ℕ × List AQInterval)) : Bool :=
  let (yB, yT) := yTables
  let (pB, pT) := buildWUTables (W_BIG - r) (U_BIG - h)
  let rec go : ℕ → List (ℕ × List AQInterval) → Bool
    | curD, [] => curD == 25
    | curD, (d, ivs) :: rest =>
      (d == curD) && checkProfile yB yT pB pT d r h ivs && go (curD + 1) rest
  go (if r = 2 then 6 else r - h) grp

/-! ### 4b. Precomputed Tables & Compositional Profile Helpers -/

def checkProfileWithStats (yB yT pB pT : BTree ℕ) (yR yN yI0 yJ pR pN pI0 d r h : ℕ)
    (ivs : List AQInterval) : Bool :=
  let D2 := D_BIG - d
  let w2 := W_BIG - r
  let u2 := U_BIG - h
  let fee1 : ℤ := (D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN)
  let fee2 : ℤ := (yJ : ℤ) - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR
  let fee : ℤ := max 0 (max fee1 fee2)
  checkIntervalList yB yT pB pT yR yN yI0 pR pN pI0 fee D2 w2 u2 d r (lamStart d r) ivs

theorem checkProfile_of_stats {yB yT pB pT : BTree ℕ} {yR yN yI0 yJ pR pN pI0 pJ d r h : ℕ}
    {ivs : List AQInterval}
    (hy : yStats = (yR, yN, yI0, yJ))
    (hp : statsWU (D_BIG - d) (W_BIG - r) (U_BIG - h) = (pR, pN, pI0, pJ))
    (hok : checkProfileWithStats yB yT pB pT yR yN yI0 yJ pR pN pI0 d r h ivs = true) :
    checkProfile yB yT pB pT d r h ivs = true := by
  unfold checkProfile
  rw [hy]
  dsimp only
  rw [hp]
  exact hok

theorem checkGroup_go_nil {yB yT pB pT : BTree ℕ} {r h : ℕ} :
    checkGroup.go r h yB yT pB pT 25 [] = true := by
  rfl

theorem checkGroup_go_cons {yB yT pB pT : BTree ℕ} {r h curD d : ℕ} {ivs : List AQInterval}
    {rest : List (ℕ × List AQInterval)}
    (hd : d = curD)
    (hp : checkProfile yB yT pB pT d r h ivs = true)
    (hrest : checkGroup.go r h yB yT pB pT (curD + 1) rest = true) :
    checkGroup.go r h yB yT pB pT curD ((d, ivs) :: rest) = true := by
  unfold checkGroup.go
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨hd, hp⟩, hrest⟩

theorem checkGroup_of_tables {r h : ℕ} {grp : List (ℕ × List AQInterval)} {yB yT pB pT : BTree ℕ}
    (hy : yTables = (yB, yT))
    (hp : buildWUTables (W_BIG - r) (U_BIG - h) = (pB, pT))
    (hgo : checkGroup.go r h yB yT pB pT (if r = 2 then 6 else r - h) grp = true) :
    checkGroup r h grp = true := by
  unfold checkGroup
  rw [hy, hp]
  exact hgo

def join8 (a b c d e f g h : BTree ℕ) : BTree ℕ :=
  .node (.node (.node a b) (.node c d)) (.node (.node e f) (.node g h))

def rank8 (a b c d e f g h : ℕ) : BTree ℕ :=
  join8 (.leaf a) (.leaf b) (.leaf c) (.leaf d) (.leaf e) (.leaf f) (.leaf g) (.leaf h)

def yB_lit : BTree ℕ := (join8 (join8 (rank8 0 2336 4711 7140 11886 16722 21649 28885) (rank8 36246 43745 53530 63484 73609 86005 98601 111408) (rank8 126459 141747 157275 175025 193039 211326 231804 252576) (rank8 273646 296878 320427 344300 370300 396640 423325 452101) (rank8 481236 510735 542286 574212 606518 640834 675538 710635) (rank8 747697 785157 823021 862803 902993 943596 986071 1028961) (rank8 1072275 1117411 1162972 1208963 1256730 1304926 1353563 1403923) (rank8 1454722 1505965 1558885 1612245 1666060 1721496 1777382 1833723)) (join8 (rank8 1891639 1950003 2008833 2069179 2129983 2191250 2253987 2317177) (rank8 2380841 2445913 2511448 2577452 2644818 2712641 2780944 2850547) (rank8 2920617 2991162 3062961 3135221 3207967 3281905 3356314 3431204) (rank8 3507240 3583741 3660734 3738811 3817363 3896402 3976479 4057025) (rank8 4138069 4220089 4302588 4385580 4469502 4553897 4638796 4724563) (rank8 4810813 4897562 4985133 5073181 5161739 5251057 5340862 5431172) (rank8 5522196 5613701 5705722 5798395 5891559 5985234 6079515 6174281) (rank8 6269569 6365401 6461728 6558572 6655914 6753746 6852049 6950846)) (join8 (rank8 7050087 7149795 7249952 7350549 7451568 7553033 7654893 7757172) (rank8 7859853 7962926 8066374 8170222 8274418 8378987 8483913 8589185) (rank8 8694787 8800745 8907006 9013596 9120500 9227706 9335199 9443006) (rank8 9551073 9659427 9768054 9876941 9986075 10095443 10205033 10314833) (rank8 10424831 10535016 10645377 10755903 10866584 10977410 11088371 11199458) (rank8 11310662 11421974 11533386 11644890 11756478 11868143 11979878 12091676) (rank8 12203531 12315437 12427388 12539379 12651405 12763461 12875543 12987647) (rank8 13099769 13211906 13324055 13436213 13548378 13660548 13772721 13884896)) (join8 (rank8 13997072 14109248 14221424 14333600 14445776 14557952 14670128 14782304) (rank8 14894480 15006656 15118832 15231008 15343184 15455360 15567536 15679712) (rank8 15791888 15904064 16016240 16128416 16240592 16352768 16464944 16577120) (rank8 16689296 16801472 16913648 17025824 17138000 17250176 17362352 17474528) (rank8 17586704 17698880 17811056 17923232 18035408 18147584 18259760 18371936) (rank8 18484112 18596288 18708464 18820640 18932816 19044992 19157168 19269344) (rank8 19381520 19493696 19605872 19718048 19830224 19942400 20054576 20166752) (rank8 20278928 20391104 20503280 20615456 20727632 20839808 20951984 21064160)) (join8 (rank8 21176336 21288512 21400688 21512864 21625040 21737216 21849392 21961568) (rank8 22073744 22185920 22298096 22410272 22522448 22634624 22746800 22858976) (rank8 22971152 23083328 23195504 23307680 23419856 23532032 23644208 23756384) (rank8 23868560 23980736 24092912 24205088 24317264 24429440 24541616 24653792) (rank8 24765968 24878144 24990320 25102496 25214672 25326848 25439024 25551200) (rank8 25663376 25775552 25887728 25999904 26112080 26224256 26336432 26448608) (rank8 26560784 26672960 26785136 26897312 27009488 27121664 27233840 27346016) (rank8 27458192 27570368 27682544 27794720 27906896 28019072 28131248 28243424)) (join8 (rank8 28355600 28467776 28579952 28692128 28804304 28916480 29028656 29140832) (rank8 29253008 29365184 29477360 29589536 29701712 29813888 29926064 30038240) (rank8 30150416 30262592 30374768 30486944 30599120 30711296 30823472 30935648) (rank8 31047824 31160000 31272176 31384352 31496528 31608704 31720880 31833056) (rank8 31945232 32057408 32169584 32281760 32393936 32506112 32618288 32730464) (rank8 32842640 32954816 33066992 33179168 33291344 33403520 33515696 33627872) (rank8 33740048 33852224 33964400 34076576 34188752 34300928 34413104 34525280) (rank8 34637456 34749632 34861808 34973984 35086160 35198336 35310512 35422688)) (join8 (rank8 35534864 35647040 35759216 35871392 35983568 36095744 36207920 36320096) (rank8 36432272 36544448 36656624 36768800 36880976 36993152 37105328 37217504) (rank8 37329680 37441856 37554032 37666208 37778384 37890560 38002736 38114912) (rank8 38227088 38339264 38451440 38563616 38675792 38787968 38900144 39012320) (rank8 39124496 39236672 39348848 39461024 39573200 39685376 39797552 39909728) (rank8 40021904 40134080 40246256 40358432 40470608 40582784 40694960 40807136) (rank8 40919312 41031488 41143664 41255840 41368016 41480192 41592368 41704544) (rank8 41816720 41928896 42041072 42153248 42265424 42377600 42489776 42601952)) (join8 (rank8 42714128 42826304 42938480 43050656 43162832 43275008 43387184 43499360) (rank8 43611536 43723712 43835888 43948064 44060240 44172416 44284592 44396768) (rank8 44508944 44621120 44733296 44845472 44957648 45069824 45182000 45294176) (rank8 45406352 45518528 45630704 45742880 45855056 45967232 46079408 46191584) (rank8 46303760 46415936 46528112 46640288 46752464 46864640 46976816 47088992) (rank8 47201168 47313344 47425520 47537696 47649872 47762048 47874224 47986400) (rank8 48098576 48210752 48322928 48435104 48547280 48659456 48771632 48883808) (rank8 48995984 49108160 49220336 49332512 49444688 49556864 49669040 49781216)))
def yT_lit : BTree ℕ := (join8 (join8 (rank8 0 1 4 10 21 39 66 105) (rank8 159 231 325 445 595 780 1005 1275) (rank8 1596 1974 2415 2926 3514 4186 4950 5814) (rank8 6786 7875 9090 10440 11935 13585 15400 17391) (rank8 19569 21945 24531 27339 30381 33670 37219 41041) (rank8 45150 49560 54284 59337 64732 70484 76606 83114) (rank8 90020 97341 105089 113281 121929 131051 140658 150769) (rank8 161395 172555 184260 196530 209375 222816 236863 251537)) (join8 (rank8 266848 282818 299456 316785 334814 353566 373050 393290) (rank8 414294 436087 458677 482088 506329 531424 557381 584225) (rank8 611964 640622 670208 700746 732244 764727 798203 832696) (rank8 868215 904784 942411 981121 1020922 1061838 1103878 1147066) (rank8 1191410 1236935 1283649 1331576 1380725 1431120 1482769 1535697) (rank8 1589912 1645438 1702284 1760474 1820016 1880935 1943239 2006952) (rank8 2072083 2138656 2206679 2276177 2347158 2419646 2493650 2569194) (rank8 2646286 2724951 2805197 2887048 2970513 3055615 3142363 3230780)) (join8 (rank8 3320875 3412670 3506175 3601411 3698388 3797127 3897638 3999941) (rank8 4104047 4209975 4317736 4427349 4538825 4652182 4767432 4884592) (rank8 5003674 5124695 5247667 5372606 5499525 5628439 5759361 5892306) (rank8 6027287 6164318 6303413 6444585 6587847 6733212 6880692 7030299) (rank8 7182045 7335941 7491998 7650227 7810638 7973241 8138046 8305062) (rank8 8474298 8645763 8819465 8995412 9173612 9354072 9536799 9721800) (rank8 9909081 10098648 10290507 10484663 10681121 10879886 11080962 11284353) (rank8 11490063 11698095 11908452 12121137 12336152 12553499 12773180 12995196)) (join8 (rank8 13219548 13446237 13675263 13906626 14140326 14376363 14614737 14855448) (rank8 15098496 15343881 15591603 15841662 16094058 16348791 16605861 16865268) (rank8 17127012 17391093 17657511 17926266 18197358 18470787 18746553 19024656) (rank8 19305096 19587873 19872987 20160438 20450226 20742351 21036813 21333612) (rank8 21632748 21934221 22238031 22544178 22852662 23163483 23476641 23792136) (rank8 24109968 24430137 24752643 25077486 25404666 25734183 26066037 26400228) (rank8 26736756 27075621 27416823 27760362 28106238 28454451 28805001 29157888) (rank8 29513112 29870673 30230571 30592806 30957378 31324287 31693533 32065116)) (join8 (rank8 32439036 32815293 33193887 33574818 33958086 34343691 34731633 35121912) (rank8 35514528 35909481 36306771 36706398 37108362 37512663 37919301 38328276) (rank8 38739588 39153237 39569223 39987546 40408206 40831203 41256537 41684208) (rank8 42114216 42546561 42981243 43418262 43857618 44299311 44743341 45189708) (rank8 45638412 46089453 46542831 46998546 47456598 47916987 48379713 48844776) (rank8 49312176 49781913 50253987 50728398 51205146 51684231 52165653 52649412) (rank8 53135508 53623941 54114711 54607818 55103262 55601043 56101161 56603616) (rank8 57108408 57615537 58125003 58636806 59150946 59667423 60186237 60707388)) (join8 (rank8 61230876 61756701 62284863 62815362 63348198 63883371 64420881 64960728) (rank8 65502912 66047433 66594291 67143486 67695018 68248887 68805093 69363636) (rank8 69924516 70487733 71053287 71621178 72191406 72763971 73338873 73916112) (rank8 74495688 75077601 75661851 76248438 76837362 77428623 78022221 78618156) (rank8 79216428 79817037 80419983 81025266 81632886 82242843 82855137 83469768) (rank8 84086736 84706041 85327683 85951662 86577978 87206631 87837621 88470948) (rank8 89106612 89744613 90384951 91027626 91672638 92319987 92969673 93621696) (rank8 94276056 94932753 95591787 96253158 96916866 97582911 98251293 98922012)) (join8 (rank8 99595068 100270461 100948191 101628258 102310662 102995403 103682481 104371896) (rank8 105063648 105757737 106454163 107152926 107854026 108557463 109263237 109971348) (rank8 110681796 111394581 112109703 112827162 113546958 114269091 114993561 115720368) (rank8 116449512 117180993 117914811 118650966 119389458 120130287 120873453 121618956) (rank8 122366796 123116973 123869487 124624338 125381526 126141051 126902913 127667112) (rank8 128433648 129202521 129973731 130747278 131523162 132301383 133081941 133864836) (rank8 134650068 135437637 136227543 137019786 137814366 138611283 139410537 140212128) (rank8 141016056 141822321 142630923 143441862 144255138 145070751 145888701 146708988)) (join8 (rank8 147531612 148356573 149183871 150013506 150845478 151679787 152516433 153355416) (rank8 154196736 155040393 155886387 156734718 157585386 158438391 159293733 160151412) (rank8 161011428 161873781 162738471 163605498 164474862 165346563 166220601 167096976) (rank8 167975688 168856737 169740123 170625846 171513906 172404303 173297037 174192108) (rank8 175089516 175989261 176891343 177795762 178702518 179611611 180523041 181436808) (rank8 182352912 183271353 184192131 185115246 186040698 186968487 187898613 188831076) (rank8 189765876 190703013 191642487 192584298 193528446 194474931 195423753 196374912) (rank8 197328408 198284241 199242411 200202918 201165762 202130943 203098461 204068316)))

theorem yTables_eq_lit : yTables = (yB_lit, yT_lit) := by decide +kernel
theorem yStats_eq_lit : yStats = (602946, 105940105, 37078760, 22082028665) := by decide +kernel

end Koala7000.Anchor25QMinorCert
