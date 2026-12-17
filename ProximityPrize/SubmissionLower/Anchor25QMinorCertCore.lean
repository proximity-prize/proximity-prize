import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate for KoalaBear (`Anchor25QMinorCert.lean`)

Verifies by `decide +kernel` the single-bank `(D=303, w=95, u=38, A=4000000)` supporting-line
certificate covering the reduced family (`1 ≤ h ≤ 3`, `2*h ≤ r ≤ 7`, `r - h ≤ d ≤ 24`)
over `1 ≤ a ≤ 3650`, `1641 ≤ m ≤ 3353`, and `max(0, 131071*d - r - (d+r)*3353) ≤ λ ≤ 3400000`.

1. Balanced binary tree `IntTree` of depth 9 (512 leaves) implementing O(w²) difference-array
   rank tables `buildWUTables w u`, proved exactly equal to `triRank S D w w u` for all `S < 351`.
2. Twelve per-`(r, h)` group certificates (`group0_ok`..`group11_ok`) verifying all 258 profiles
   and 1,155 intervals in seconds.
3. Pure-`ℤ` bilinear/convex interpolation theorem `cert_covers_profile` eliminating all rationals.
-/

namespace Koala7000.Anchor25QMinorCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

/-! ### 1. Exact Constants and Pure-`Nat` Support Stats -/

def D_BIG : ℕ := 303
def W_BIG : ℕ := 95
def U_BIG : ℕ := 38
def L_BIG : ℕ := 398
def A_BIG : ℕ := 4000000
def T7000 : ℕ := 179332
def n7000 : ℕ := 262144
def b7000 : ℕ := 131071
def p7000 : ℕ := 2130706433
def mLo : ℕ := 1641
def mHi : ℕ := 3353
def aMax : ℕ := 3650
def hMax : ℕ := 3400000
def SMAX : ℕ := 351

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

def TDEPTH : ℕ := 9 -- 2^9 = 512 > SMAX + 20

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

/-! #### Exact Equivalence Proof `rankFromTables = triRank` for `S < SMAX`, `w ≤ 95`, `w ≤ D` -/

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

/-- Master equivalence: for `w ≤ 95`, `w ≤ D`, and `S < SMAX`, `rankFromTables` equals `triRank`! -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hw : w ≤ 95) (hwD : w ≤ D) (hS : S < SMAX) :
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

/-! ### 4. Supporting-Line Interval Checker & 258-Profile Certificate Data -/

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

/-- Precomputed big-bank `(303, 95, 38)` tables and stats. -/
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

def group0 : List (ℕ × List AQInterval) := [
  (6, [⟨294, 15, 779718, 883920, 35701917115, 13472895127⟩, ⟨296, 15, 883921, 896705, 41285851550, 18812488873⟩, ⟨291, 14, 896706, 906961, 0, 0⟩, ⟨292, 14, 906962, 925095, 0, 0⟩, ⟨294, 14, 925096, 954614, 0, 0⟩, ⟨297, 14, 954615, 994442, 0, 0⟩, ⟨295, 13, 994443, 1049288, 104586813868, 85567204148⟩, ⟨299, 13, 1049289, 1096636, 120234699497, 100783475110⟩, ⟨302, 13, 1096637, 1146804, 0, 0⟩, ⟨299, 12, 1146805, 1208600, 89315279293, 72007937280⟩, ⟨304, 12, 1208601, 1276867, 111911146593, 94098969079⟩, ⟨301, 11, 1276868, 1359379, 88299733991, 72652511826⟩, ⟨299, 10, 1359380, 1460200, 239491999449, 224675508624⟩, ⟨214, 0, 1460201, 3400000, 0, 0⟩]),
  (7, [⟨295, 14, 910789, 961647, 0, 0⟩, ⟨300, 14, 961648, 1024226, 0, 0⟩, ⟨297, 13, 1024227, 1069658, 109238756518, 90005632861⟩, ⟨300, 13, 1069659, 1101598, 119890671121, 100336216524⟩, ⟨302, 13, 1101599, 1141944, 0, 0⟩, ⟨299, 12, 1141945, 1205089, 87847279293, 70541276463⟩, ⟨304, 12, 1205090, 1273687, 109143146593, 91333494187⟩, ⟨308, 12, 1273688, 1339225, 0, 0⟩, ⟨305, 11, 1339226, 1422117, 106751635976, 90729924239⟩, ⟨311, 11, 1422118, 1503999, 136067490787, 119489240868⟩, ⟨307, 10, 1504000, 1610867, 133424043756, 118865989707⟩, ⟨218, 0, 1610868, 3400000, 1416456000000, 1415163838014⟩]),
  (8, [⟨300, 13, 1041860, 1092675, 115230671121, 95680467609⟩, ⟨302, 13, 1092676, 1136716, 0, 0⟩, ⟨306, 13, 1136717, 1187863, 0, 0⟩, ⟨303, 12, 1187864, 1257516, 102111172993, 84404269129⟩, ⟨307, 12, 1257517, 1320525, 0, 0⟩, ⟨304, 11, 1320526, 1403120, 100483660401, 84556793472⟩, ⟨309, 11, 1403121, 1476024, 123559538900, 107168263741⟩, ⟨314, 11, 1476025, 1571548, 0, 0⟩, ⟨311, 10, 1571549, 1671126, 152999955375, 138101540851⟩, ⟨307, 9, 1671127, 1798145, 175676449344, 162559841520⟩, ⟨216, 0, 1798146, 3400000, 0, 0⟩]),
  (9, [⟨305, 12, 1172931, 1277327, 106243120271, 88340064412⟩, ⟨309, 12, 1277328, 1344860, 0, 0⟩, ⟨306, 11, 1344861, 1430739, 107575611610, 91464236645⟩, ⟨311, 11, 1430740, 1496829, 129163490787, 112591539042⟩, ⟨316, 11, 1496830, 1599369, 1127635976, 0⟩, ⟨313, 10, 1599370, 1694855, 160607911561, 145542679353⟩, ⟨319, 10, 1694856, 1824815, 47275999449, 32634857670⟩, ⟨315, 9, 1824816, 1965930, 83388469378, 70429155348⟩, ⟨217, 0, 1965931, 3400000, 1390500000000, 1389231516375⟩]),
  (10, [⟨316, 12, 1304002, 1424274, 0, 0⟩, ⟨311, 11, 1424275, 1493043, 125203490787, 108635151552⟩, ⟨316, 11, 1493044, 1595187, 0, 0⟩, ⟨312, 10, 1595188, 1678657, 152795933434, 137817642300⟩, ⟨318, 10, 1678658, 1807202, 40476021575, 25921820870⟩, ⟨314, 9, 1807203, 1943695, 77052489454, 64172212764⟩, ⟨322, 9, 1943696, 2080602, 121232330190, 107730595959⟩, ⟨280, 5, 2080603, 2414841, 639642016246, 631819782661⟩, ⟨200, 0, 2414842, 3400000, 0, 0⟩]),
  (11, [⟨316, 11, 1435073, 1590855, 0, 0⟩, ⟨312, 10, 1590856, 1675039, 149647933434, 134672514063⟩, ⟨318, 10, 1675040, 1804530, 38648021575, 24095488463⟩, ⟨314, 9, 1804531, 1940706, 76196489454, 63316993650⟩, ⟨322, 9, 1940707, 2077713, 118776330190, 105276836445⟩, ⟨329, 9, 2077714, 2230640, 23488369688, 10219930623⟩, ⟨297, 6, 2230641, 2466144, 417773626171, 408730407994⟩, ⟨205, 0, 2466145, 3400000, 0, 0⟩]),
  (12, [⟨314, 10, 1566144, 1695020, 154207889760, 139068944103⟩, ⟨320, 10, 1695021, 1830717, 45527977381, 30807904083⟩, ⟨315, 9, 1830718, 1957104, 80348469378, 67391928588⟩, ⟨322, 9, 1957105, 2074801, 116060330190, 102563314116⟩, ⟨329, 9, 2074802, 2228054, 21512369688, 8245733229⟩, ⟨324, 8, 2228055, 2415948, 95720799489, 83954810631⟩, ⟨290, 5, 2415949, 2766437, 535674016246, 527946627469⟩, ⟨200, 0, 2766438, 3400000, 0, 0⟩]),
  (13, [⟨324, 10, 1697215, 1877287, 58903889760, 43851885177⟩, ⟨319, 9, 1877288, 2025287, 98648389524, 85383767313⟩, ⟨327, 9, 2025288, 2192707, 9112409414, 0⟩, ⟨322, 8, 2192708, 2375438, 82880834943, 71255931021⟩, ⟨331, 8, 2375439, 2580194, 11884817194, 259913272⟩, ⟨278, 4, 2580195, 2997369, 649374435245, 643072250994⟩, ⟨198, 0, 2997370, 3400000, 0, 0⟩]),
  (14, [⟨318, 9, 1828286, 2005199, 91568409414, 78382824543⟩, ⟨326, 9, 2005200, 2170257, 2236429355, 0⟩, ⟨321, 8, 2170258, 2352788, 76064852733, 64511082417⟩, ⟨330, 8, 2352789, 2555838, 4904834943, 0⟩, ⟨324, 7, 2555839, 2785590, 114989222782, 104750252848⟩, ⟨265, 3, 2785591, 3400000, 786386836487, 781423795097⟩]),
  (15, [⟨327, 9, 1959357, 2118121, 126216232600, 112353845805⟩, ⟨333, 9, 2118122, 2271078, 31988290944, 18424760898⟩, ⟨326, 8, 2271079, 2443228, 101184764222, 89285101547⟩, ⟨319, 7, 2443229, 2627950, 193737191796, 183313316085⟩, ⟨327, 7, 2627951, 2843193, 132013176365, 121589300654⟩, ⟨319, 6, 2843194, 3083966, 261197573121, 252103611950⟩, ⟨211, 0, 3083967, 3400000, 0, 0⟩]),
  (16, [⟨335, 9, 2090428, 2281451, 35708251974, 21999126828⟩, ⟨328, 8, 2281452, 2473138, 108464729163, 96430495017⟩, ⟨336, 8, 2473139, 2652897, 33560729163, 21594826191⟩, ⟨328, 7, 2652898, 2859102, 136077160978, 125593430720⟩, ⟨337, 7, 2859103, 3076624, 80709130347, 70164137028⟩, ⟨288, 4, 3076625, 3400000, 504870453132, 498765362318⟩]),
  (17, [⟨328, 8, 2221499, 2469963, 105116729163, 93085549230⟩, ⟨336, 8, 2469964, 2650254, 30488729163, 18525628623⟩, ⟨328, 7, 2650255, 2856567, 133921160978, 123439397531⟩, ⟨337, 7, 2856568, 3074185, 78333130347, 67790304534⟩, ⟨328, 6, 3074186, 3392581, 120317612857, 111497166130⟩, ⟨214, 0, 3392582, 3400000, 1295256000000, 1294074402714⟩]),
  (18, [⟨335, 8, 2352570, 2632665, 22520746665, 10628779731⟩, ⟨328, 7, 2632666, 2854039, 131545160978, 121065565037⟩, ⟨337, 7, 2854040, 3071736, 75729130347, 65188680033⟩, ⟨328, 6, 3071737, 3389903, 119321612857, 110502074731⟩, ⟨293, 4, 3389904, 3400000, 468514444180, 462409853279⟩]),
  (19, [⟨323, 7, 2483641, 2692779, 205057130347, 194398700565⟩, ⟨331, 7, 2692780, 2957538, 40433222782, 30262266559⟩, ⟨323, 6, 2957539, 3217047, 183629599576, 174702934108⟩, ⟨329, 6, 3217048, 3400000, 124425599576, 115552942957⟩]),
  (20, [⟨331, 7, 2614712, 2899308, 140469115107, 129813994968⟩, ⟨321, 6, 2899309, 3163744, 170157626171, 161340295690⟩, ⟨329, 6, 3163745, 3400000, 122981599576, 114110260246⟩]),
  (21, [⟨338, 7, 2745783, 3078911, 71157115107, 60565224840⟩, ⟨328, 6, 3078912, 3381765, 115457612857, 106641599665⟩, ⟨311, 5, 3381766, 3400000, 246134060825, 238833473684⟩]),
  (22, [⟨344, 7, 2876854, 3224405, 0, 0⟩, ⟨329, 6, 3224406, 3400000, 119581599576, 110713361896⟩]),
  (23, [⟨328, 6, 3007925, 3311560, 201837533736, 192654007860⟩, ⟨311, 5, 3311561, 3400000, 244658060825, 237358820165⟩]),
  (24, [⟨330, 6, 3138996, 3400000, 120721586330, 111803974031⟩])
]

def group1 : List (ℕ × List AQInterval) := [
  (2, [⟨252, 15, 252080, 367362, 95693818930, 73051792175⟩, ⟨254, 15, 367363, 395842, 0, 0⟩, ⟨253, 14, 395843, 427608, 47930586364, 28132498984⟩, ⟨257, 14, 427609, 483370, 54626461548, 34366812158⟩, ⟨262, 14, 483371, 541015, 64094307190, 43262768275⟩, ⟨261, 13, 541016, 577225, 24019045869, 5919505956⟩, ⟨265, 13, 577226, 639951, 32690929418, 14158548774⟩, ⟨270, 13, 639952, 705505, 45018785154, 25948738956⟩, ⟨270, 12, 705506, 752278, 167435094031, 149380466010⟩, ⟨274, 12, 752279, 835699, 33227306023, 16068668058⟩, ⟨275, 11, 835700, 921509, 170799563068, 154453382251⟩, ⟨214, 0, 921510, 3400000, 0, 0⟩]),
  (3, [⟨265, 14, 383151, 560868, 65918215686, 44751114731⟩, ⟨264, 13, 560869, 622169, 29678958457, 11255288821⟩, ⟨269, 13, 622170, 690149, 40706813868, 21745478678⟩, ⟨274, 13, 690150, 745894, 52802671121, 33309417552⟩, ⟨273, 12, 745895, 817481, 29707332807, 12649640778⟩, ⟨279, 12, 817482, 901374, 47263172993, 29606304217⟩, ⟨278, 11, 901375, 979097, 40503758614, 24989987677⟩, ⟨284, 11, 979098, 1075152, 61215611610, 45146528555⟩, ⟨219, 0, 1075153, 3400000, 1429944000000, 1428639533586⟩]),
  (4, [⟨269, 14, 514222, 557196, 66246095238, 44639180313⟩, ⟨268, 13, 557197, 674244, 36690842656, 17838218474⟩, ⟨274, 13, 674245, 741979, 49290671121, 29800621374⟩, ⟨273, 12, 741980, 814403, 28967332807, 11910315843⟩, ⟨279, 12, 814404, 898494, 45327172993, 27672070333⟩, ⟨278, 11, 898495, 975255, 40127758614, 24614330683⟩, ⟨284, 11, 975256, 1072282, 59975611610, 43907659745⟩, ⟨289, 11, 1072283, 1137248, 77883490787, 61358319222⟩, ⟨287, 10, 1137249, 1243358, 89356043756, 74838190740⟩, ⟨220, 0, 1243359, 3400000, 1429908000000, 1428603566427⟩]),
  (5, [⟨275, 13, 645293, 743457, 47198642840, 27607304151⟩, ⟨275, 12, 743458, 841164, 32999279293, 15743311551⟩, ⟨281, 12, 841165, 918835, 48315120271, 30464909230⟩, ⟨279, 11, 918836, 989428, 42699733991, 27094110426⟩, ⟨285, 11, 989429, 1083732, 61807587306, 45649278903⟩, ⟨283, 10, 1083733, 1165776, 73464132964, 59286297417⟩, ⟨289, 10, 1165777, 1273406, 96267999449, 81582164718⟩, ⟨295, 10, 1273407, 1386140, 0, 0⟩, ⟨269, 6, 1386141, 1621461, 584309599576, 575017413778⟩, ⟨203, 0, 1621462, 3400000, 0, 0⟩]),
  (6, [⟨284, 12, 776364, 939628, 52087041813, 33947096523⟩, ⟨282, 11, 939629, 1035806, 50851660401, 34970070264⟩, ⟨288, 11, 1035807, 1119099, 69131514805, 52701968934⟩, ⟨285, 10, 1119100, 1201043, 80148088270, 65801066838⟩, ⟨291, 10, 1201044, 1300716, 102395955375, 87543704350⟩, ⟨297, 10, 1300717, 1416784, 0, 0⟩, ⟨295, 9, 1416785, 1523457, 163416330190, 149876113605⟩, ⟨292, 8, 1523458, 1681827, 217448799489, 205571764263⟩, ⟨210, 0, 1681828, 3400000, 0, 0⟩]),
  (7, [⟨285, 11, 907435, 1076643, 57783587306, 41628949797⟩, ⟨290, 11, 1076644, 1149562, 0, 0⟩, ⟨288, 10, 1149563, 1250502, 89736021575, 75136883435⟩, ⟨294, 10, 1250503, 1337507, 111023889760, 95924338707⟩, ⟨299, 10, 1337508, 1445977, 1231999449, 0⟩, ⟨296, 9, 1445978, 1573030, 43396489454, 30546915450⟩, ⟨303, 9, 1573031, 1693631, 73808349909, 60421832853⟩, ⟨289, 7, 1693632, 1862962, 294909222782, 284506120828⟩, ⟨210, 0, 1862963, 3400000, 0, 0⟩]),
  (8, [⟨291, 11, 1038506, 1129343, 70171442997, 53478920994⟩, ⟨288, 10, 1129344, 1246802, 88128021575, 73530350333⟩, ⟨294, 10, 1246803, 1333381, 107875889760, 92779210470⟩, ⟨299, 10, 1333382, 1441476, 0, 0⟩, ⟨296, 9, 1441477, 1569779, 42808489454, 29959451853⟩, ⟨303, 9, 1569780, 1690835, 72052349909, 58667434764⟩, ⟨299, 8, 1690836, 1835727, 135052817194, 123315553264⟩, ⟨295, 7, 1835728, 2019048, 221473238332, 211193870319⟩, ⟨211, 0, 2019049, 3400000, 0, 0⟩]),
  (9, [⟨296, 10, 1169577, 1346200, 110291846386, 95034691374⟩, ⟨301, 10, 1346201, 1467183, 4387955375, 0⟩, ⟨298, 9, 1467184, 1604583, 50028449344, 37026463908⟩, ⟨305, 9, 1604584, 1715654, 78152310534, 64618151289⟩, ⟨300, 8, 1715655, 1851787, 138740799489, 126935565636⟩, ⟨307, 8, 1851788, 2022477, 58444817194, 46777438912⟩, ⟨290, 6, 2022478, 2228812, 328577639516, 319664486295⟩, ⟨209, 0, 2228813, 3400000, 0, 0⟩]),
  (10, [⟨306, 10, 1300648, 1510384, 16659846386, 1488107166⟩, ⟨301, 9, 1510385, 1653668, 60272389524, 47042775819⟩, ⟨297, 8, 1653669, 1787542, 123992852733, 112395360099⟩, ⟨304, 8, 1787543, 1917864, 155468729163, 143391615618⟩, ⟨310, 8, 1917865, 2073330, 71508764222, 59636173478⟩, ⟨305, 7, 2073331, 2257603, 168581191796, 158180264646⟩, ⟨273, 4, 2257604, 2769503, 655094408553, 648689607124⟩, ⟨195, 0, 2769504, 3400000, 0, 0⟩]),
  (11, [⟨298, 9, 1431719, 1530291, 160624271423, 146872161057⟩, ⟨304, 9, 1530292, 1695389, 68940330190, 55486299336⟩, ⟨299, 8, 1695390, 1825647, 131656817194, 119922651265⟩, ⟨306, 8, 1825648, 1997556, 51860834943, 40264229016⟩, ⟨314, 8, 1997557, 2163590, 0, 0⟩, ⟨309, 7, 2163591, 2384003, 84725238332, 74570618682⟩, ⟨289, 5, 2384004, 2690895, 407402027355, 399832191451⟩, ⟨203, 0, 2690896, 3400000, 0, 0⟩]),
  (12, [⟨308, 9, 1562790, 1727223, 78612251974, 64863987654⟩, ⟨301, 8, 1727224, 1859989, 138404781831, 126535420452⟩, ⟨308, 8, 1859990, 2032463, 59360799489, 47627980041⟩, ⟨316, 8, 2032464, 2197523, 0, 0⟩, ⟨310, 7, 2197524, 2403483, 89161222782, 78945814441⟩, ⟨319, 7, 2403484, 2628309, 32389191796, 22112505798⟩, ⟨235, 1, 2628310, 3400000, 1162859607693, 1160367260415⟩]),
  (13, [⟨303, 8, 1693861, 1891187, 143996746665, 131993963250⟩, ⟨310, 8, 1891188, 2064065, 65880764222, 54013307621⟩, ⟨304, 7, 2064066, 2225195, 160085207269, 149748491572⟩, ⟨312, 7, 2225196, 2443265, 98193191796, 87856476099⟩, ⟨321, 7, 2443266, 2662536, 41629160978, 31231590908⟩, ⟨314, 6, 2662537, 2910593, 183733559951, 174662207984⟩, ⟨211, 0, 2910594, 3400000, 0, 0⟩]),
  (14, [⟨312, 8, 1824932, 2092093, 71180729163, 59180507346⟩, ⟨305, 7, 2092094, 2243380, 163337191796, 152941048485⟩, ⟨313, 7, 2243381, 2460221, 101613176365, 91217033054⟩, ⟨321, 7, 2460222, 2659642, 40065160978, 29669017667⟩, ⟨314, 6, 2659643, 2907611, 182449559951, 173379379313⟩, ⟨288, 4, 2907612, 3400000, 478174417430, 471963403444⟩]),
  (15, [⟨316, 8, 1956003, 2126988, 81736659754, 69473534785⟩, ⟨307, 7, 2126989, 2280925, 170401160978, 159886118651⟩, ⟨314, 7, 2280926, 2476597, 104461160978, 94006272416⟩, ⟨322, 7, 2476598, 2673656, 43101145638, 32646257076⟩, ⟨314, 6, 2673657, 2904670, 181005559951, 171936696602⟩, ⟨323, 6, 2904671, 3213273, 47309599576, 38507292028⟩, ⟨215, 0, 3213274, 3400000, 1293820000000, 1292639712705⟩]),
  (16, [⟨308, 7, 2087074, 2295467, 172157145638, 161584525740⟩, ⟨316, 7, 2295468, 2507963, 110993130347, 100420510449⟩, ⟨323, 7, 2507964, 2686649, 45501130347, 34988255526⟩, ⟨314, 6, 2686650, 2901762, 179393559951, 170326167149⟩, ⟨323, 6, 2901763, 3210646, 46445599576, 37644080212⟩, ⟨291, 4, 3210647, 3400000, 428646426328, 422513063062⟩]),
  (17, [⟨317, 7, 2218145, 2520301, 112189115107, 101559793398⟩, ⟨325, 7, 2520302, 2736613, 0, 0⟩, ⟨317, 6, 2736614, 3024260, 103897599576, 95043669625⟩, ⟨327, 6, 3024261, 3290047, 67293546822, 58280509524⟩, ⟨309, 5, 3290048, 3400000, 121178083241, 114073283195⟩]),
  (18, [⟨323, 7, 2349216, 2680025, 40053130347, 29545225464⟩, ⟨314, 6, 2680026, 2895284, 175629559951, 166565600858⟩, ⟨322, 6, 2895285, 3182571, 38989612857, 30243357598⟩, ⟨311, 5, 3182572, 3400000, 213534005164, 206060050384⟩]),
  (19, [⟨327, 7, 2480287, 2713640, 51729069719, 40989281833⟩, ⟨316, 6, 2713641, 2995087, 96153612857, 87355209739⟩, ⟨326, 6, 2995088, 3265475, 58437559951, 49480509260⟩, ⟨309, 5, 3265476, 3400000, 120822083241, 113717607956⟩]),
  (20, [⟨315, 6, 2611358, 2909450, 175557546822, 166445745690⟩, ⟨324, 6, 2909451, 3221399, 46573586330, 37723615544⟩, ⟨311, 5, 3221400, 3400000, 211594005164, 204121820149⟩]),
  (21, [⟨321, 6, 2742429, 3097285, 115973546822, 106916101194⟩, ⟨331, 6, 3097286, 3400000, 0, 0⟩]),
  (22, [⟨327, 6, 2873500, 3275591, 56389546822, 47386456698⟩, ⟨310, 5, 3275592, 3400000, 125530072024, 118380371033⟩]),
  (23, [⟨332, 6, 3004571, 3340139, 73889481862, 64633388323⟩, ⟨310, 5, 3340140, 3400000, 124946072024, 117796903787⟩]),
  (24, [⟨311, 5, 3135642, 3400000, 206066005164, 198598863067⟩])
]

def group2 : List (ℕ × List AQInterval) := [
  (3, [⟨261, 11, 379797, 637537, 110779371981, 93790667946⟩, ⟨266, 11, 637538, 750910, 3075514805, 0⟩, ⟨267, 10, 750911, 878412, 35016043756, 20547762405⟩, ⟨274, 10, 878413, 980030, 52723889760, 37677522882⟩, ⟨274, 9, 980031, 1117926, 100556389524, 87290026740⟩, ⟨281, 9, 1117927, 1266981, 11240429355, 0⟩, ⟨216, 0, 1266982, 3400000, 0, 0⟩]),
  (4, [⟨260, 11, 510868, 628336, 104771395559, 87874208444⟩, ⟨269, 11, 628337, 767793, 5459442997, 0⟩, ⟨269, 10, 767794, 907820, 38583999449, 23950786947⟩, ⟨269, 9, 907821, 1018241, 84912489454, 72025042479⟩, ⟨276, 9, 1018242, 1148411, 105756349909, 92340688290⟩, ⟨283, 9, 1148412, 1298181, 16956389524, 3766290840⟩, ⟨282, 8, 1298182, 1455294, 91652834943, 80019928764⟩, ⟨214, 0, 1455295, 3400000, 0, 0⟩]),
  (5, [⟨267, 10, 641939, 817441, 142675824820, 127310433170⟩, ⟨274, 10, 817442, 973395, 47835889760, 32793981960⟩, ⟨274, 9, 973396, 1111874, 98372389524, 85108019094⟩, ⟨281, 9, 1111875, 1260670, 9936429355, 0⟩, ⟨280, 8, 1260671, 1408502, 84020870562, 72524900406⟩, ⟨288, 8, 1408503, 1563461, 114008729163, 101969437503⟩, ⟨248, 3, 1563462, 2423655, 889754809737, 884599860139⟩, ⟨187, 0, 2423656, 3400000, 0, 0⟩]),
  (6, [⟨277, 10, 773010, 991901, 50715824820, 35434323680⟩, ⟨276, 9, 991902, 1142224, 102452349909, 89039702364⟩, ⟨283, 9, 1142225, 1292800, 14772389524, 1584283194⟩, ⟨282, 8, 1292801, 1448961, 90608834943, 78976881153⟩, ⟨289, 8, 1448962, 1615890, 12332852733, 837221934⟩, ⟨287, 7, 1615891, 1806407, 117109253917, 106981961628⟩, ⟨215, 0, 1806408, 3400000, 0, 0⟩]),
  (7, [⟨279, 9, 904081, 1183118, 108036290944, 94403386110⟩, ⟨286, 9, 1183119, 1334200, 21600330190, 8189485251⟩, ⟨284, 8, 1334201, 1486372, 96776799489, 85009847295⟩, ⟨291, 8, 1486373, 1651989, 18916817194, 7285498330⟩, ⟨288, 7, 1651990, 1822718, 121001238332, 110813525901⟩, ⟨296, 7, 1822719, 2036859, 58801222782, 48613510351⟩, ⟨210, 0, 2036860, 3400000, 0, 0⟩]),
  (8, [⟨282, 9, 1035152, 1204785, 111732232600, 97883058834⟩, ⟨289, 9, 1204786, 1364445, 26964271423, 13334092392⟩, ⟨286, 8, 1364446, 1520747, 102288764222, 90388094423⟩, ⟨293, 8, 1520748, 1684601, 25016781831, 13250858655⟩, ⟨290, 7, 1684602, 1865218, 128829207269, 118521004858⟩, ⟨298, 7, 1865219, 2075714, 66937191796, 56628989385⟩, ⟨256, 3, 2075715, 2838144, 782830816403, 777797732458⟩, ⟨189, 0, 2838145, 3400000, 0, 0⟩]),
  (9, [⟨290, 9, 1166223, 1362095, 25916251974, 12216059580⟩, ⟨287, 8, 1362096, 1534746, 103760746665, 91794668541⟩, ⟨294, 8, 1534747, 1698550, 27048764222, 15216732113⟩, ⟨290, 7, 1698551, 1861665, 128037207269, 117729727360⟩, ⟨298, 7, 1861666, 2072763, 66145191796, 55837711887⟩, ⟨293, 6, 2072764, 2275212, 198177599576, 189237662695⟩, ⟨244, 2, 2275213, 3400000, 938683222086, 934988299421⟩]),
  (10, [⟨291, 8, 1297294, 1587060, 113264677011, 101035761417⟩, ⟨297, 8, 1587061, 1739675, 34808711718, 22778013453⟩, ⟨292, 7, 1739676, 1900870, 134965176365, 124538607692⟩, ⟨299, 7, 1900871, 2089773, 69309176365, 58942502378⟩, ⟨307, 7, 2089774, 2285550, 7761160978, 0⟩, ⟨301, 6, 2285551, 2513919, 149501573121, 140509506626⟩, ⟨215, 0, 2513920, 3400000, 0, 0⟩]),
  (11, [⟨292, 8, 1428365, 1588138, 112492659754, 100201477624⟩, ⟨299, 8, 1588139, 1755704, 38024677011, 25864399107⟩, ⟨293, 7, 1755705, 1917454, 137345160978, 126860273987⟩, ⟨300, 7, 1917455, 2105744, 72029160978, 61603858508⟩, ⟨308, 7, 2105745, 2301586, 10669145638, 243843168⟩, ⟨302, 6, 2301587, 2532267, 153481559951, 144437805371⟩, ⟨295, 5, 2532268, 2879188, 240178016246, 232720193695⟩, ⟨203, 0, 2879189, 3400000, 0, 0⟩]),
  (12, [⟨299, 8, 1559436, 1749952, 34676677011, 22519453320⟩, ⟨294, 7, 1749953, 1932326, 139165145638, 128622622692⟩, ⟨301, 7, 1932327, 2120509, 74233145638, 63749856909⟩, ⟨308, 7, 2120510, 2297008, 9105145638, 0⟩, ⟨302, 6, 2297009, 2528963, 152345559951, 143302841687⟩, ⟨310, 6, 2528964, 2811348, 17749612857, 9022733788⟩, ⟨220, 0, 2811349, 3400000, 1333376000000, 1332159627744⟩]),
  (13, [⟨296, 7, 1690507, 1961893, 143665115107, 133007079417⟩, ⟨303, 7, 1961894, 2149505, 79389115107, 68789715198⟩, ⟨309, 7, 2149506, 2310699, 11121130347, 639618681⟩, ⟨302, 6, 2310700, 2525700, 151061559951, 142020013016⟩, ⟨310, 6, 2525701, 2808449, 17221612857, 8495215456⟩, ⟨303, 5, 2808450, 3119686, 206041983086, 198494300261⟩, ⟨209, 0, 3119687, 3400000, 0, 0⟩]),
  (14, [⟨304, 7, 1821578, 2159271, 80077099921, 69421658670⟩, ⟨296, 6, 2159272, 2374454, 123225639516, 114499818657⟩, ⟨305, 6, 2374455, 2646258, 78897599576, 70066475875⟩, ⟨314, 6, 2646259, 2890051, 35305559951, 26369611427⟩, ⟨305, 5, 2890052, 3221632, 139526016246, 132160013482⟩, ⟨215, 0, 3221633, 3400000, 1274900000000, 1273736972475⟩]),
  (15, [⟨306, 7, 1952649, 2167659, 82949069719, 72180801388⟩, ⟨296, 6, 2167660, 2370496, 122481639516, 113756497371⟩, ⟨305, 6, 2370497, 2643124, 77901599576, 69071384476⟩, ⟨314, 6, 2643125, 2887166, 34021559951, 25086782756⟩, ⟨305, 5, 2887167, 3218122, 139118016246, 131752385680⟩, ⟨291, 4, 3218123, 3400000, 330014426328, 323971040104⟩]),
  (16, [⟨312, 7, 2083720, 2324993, 13105084791, 2455529377⟩, ⟨303, 6, 2324994, 2536195, 150245546822, 141156836562⟩, ⟨311, 6, 2536196, 2822543, 19381599576, 10604769346⟩, ⟨303, 5, 2822544, 3096226, 203657983086, 196112475065⟩, ⟨310, 5, 3096227, 3400000, 88958016246, 81638144140⟩]),
  (17, [⟨303, 6, 2214791, 2532571, 148073546822, 138986817969⟩, ⟨311, 6, 2532572, 2819415, 18245599576, 9469805662⟩, ⟨302, 5, 2819416, 3064854, 197593994110, 190094244549⟩, ⟨310, 5, 3064855, 3400000, 88466016246, 81146592967⟩]),
  (18, [⟨310, 6, 2345862, 2737848, 93353533736, 84268972389⟩, ⟨318, 6, 2737849, 2972999, 0, 0⟩, ⟨308, 5, 2973000, 3292014, 152465983086, 144967174967⟩, ⟨309, 5, 3292015, 3400000, 7178083241, 177279695⟩]),
  (19, [⟨314, 6, 2476933, 2777010, 104645481862, 95361331162⟩, ⟨301, 5, 2777011, 3027279, 190618005164, 183164955505⟩, ⟨310, 5, 3027280, 3336234, 161061961135, 153475212116⟩, ⟨310, 5, 3336235, 3400000, 12114072024, 5067834779⟩]),
  (20, [⟨319, 6, 2608004, 2939089, 42725494756, 33544880782⟩, ⟨307, 5, 2939090, 3258842, 145237994110, 137786006310⟩, ⟨310, 5, 3258843, 3400000, 11850072024, 4804075613⟩]),
  (21, [⟨322, 6, 2739075, 3002555, 0, 0⟩, ⟨310, 5, 3002556, 3330311, 157681961135, 150098295521⟩, ⟨310, 5, 3330312, 3400000, 11518072024, 4472378480⟩]),
  (22, [⟨307, 5, 2870146, 3251872, 142481994110, 135032520471⟩, ⟨310, 5, 3251873, 3400000, 11110072024, 4064750678⟩]),
  (23, [⟨313, 5, 3001217, 3383264, 165921928475, 158211569581⟩, ⟨310, 5, 3383265, 3400000, 10618072024, 3573199505⟩]),
  (24, [⟨311, 5, 3132288, 3400000, 86378005164, 79020048445⟩])
]

def group3 : List (ℕ × List AQInterval) := [
  (2, [⟨249, 10, 248726, 500147, 186403781946, 170842052202⟩, ⟨256, 10, 500148, 657125, 93991846386, 78749561049⟩, ⟨258, 9, 657126, 791638, 144796349909, 131345074050⟩, ⟨265, 9, 791639, 945370, 58156389524, 44928706140⟩, ⟨267, 8, 945371, 1121712, 134128817194, 122392396183⟩, ⟨212, 0, 1121713, 3400000, 0, 0⟩]),
  (3, [⟨260, 10, 379797, 690780, 96731760645, 81174106834⟩, ⟨260, 9, 690781, 821397, 147776310534, 134178636795⟩, ⟨267, 9, 821398, 975811, 61916349909, 48540681330⟩, ⟨268, 8, 975812, 1132615, 136628799489, 124825492308⟩, ⟨276, 8, 1132616, 1321728, 62732799489, 50996903934⟩, ⟨210, 0, 1321729, 3400000, 0, 0⟩]),
  (4, [⟨260, 10, 510868, 683213, 91895760645, 76342518475⟩, ⟨263, 9, 683214, 861344, 151808251974, 137993214603⟩, ⟨270, 9, 861345, 1017852, 67208290944, 53612631453⟩, ⟨270, 8, 1017853, 1168365, 141816764222, 129880035005⟩, ⟨278, 8, 1168366, 1355563, 68352764222, 56483052539⟩, ⟨252, 4, 1355564, 1807405, 693202417430, 686795244151⟩, ⟨197, 0, 1807406, 3400000, 0, 0⟩]),
  (5, [⟨266, 9, 641939, 881649, 153952194089, 139923978489⟩, ⟨273, 9, 881650, 1050333, 71036232600, 57224183760⟩, ⟨272, 8, 1050334, 1201524, 146324729163, 134255957232⟩, ⟨279, 8, 1201525, 1370421, 70292746665, 58357199724⟩, ⟨278, 7, 1370422, 1551943, 172293176365, 161832555224⟩, ⟨248, 3, 1551944, 2402264, 841082809737, 835972261171⟩, ⟨187, 0, 2402265, 3400000, 0, 0⟩]),
  (6, [⟨274, 9, 773010, 1053557, 69268213304, 55387366218⟩, ⟨273, 8, 1053558, 1215076, 147176711718, 135043505745⟩, ⟨280, 8, 1215077, 1384186, 71732729163, 59732003784⟩, ⟨278, 7, 1384187, 1548641, 171369176365, 160909398143⟩, ⟨286, 7, 1548642, 1761413, 109821160978, 99361382756⟩, ⟨219, 0, 1761414, 3400000, 1363352000000, 1362108282138⟩]),
  (7, [⟨272, 8, 904081, 1195237, 142364729163, 130299569742⟩, ⟨281, 8, 1195238, 1397147, 72584711718, 60519552297⟩, ⟨279, 7, 1397148, 1566382, 173833160978, 163314987809⟩, ⟨287, 7, 1566383, 1777301, 112473145638, 101954972469⟩, ⟨284, 6, 1777302, 1992487, 243097559951, 233972053175⟩, ⟨214, 0, 1992488, 3400000, 0, 0⟩]),
  (8, [⟨278, 8, 1035152, 1263948, 153380625447, 140926956996⟩, ⟨285, 8, 1263949, 1489739, 0, 0⟩, ⟨283, 7, 1489740, 1694171, 96997207269, 86718043600⟩, ⟨292, 7, 1694172, 1917398, 38761176365, 28422369791⟩, ⟨289, 6, 1917399, 2155154, 180609573121, 171589128353⟩, ⟨215, 0, 2155155, 3400000, 0, 0⟩]),
  (9, [⟨286, 8, 1166223, 1439925, 78788625447, 66403003548⟩, ⟨282, 7, 1439926, 1668823, 92745222782, 82526544937⟩, ⟨291, 7, 1668824, 1895091, 34181191796, 23902871046⟩, ⟨288, 6, 1895092, 2125487, 175429586330, 166462066658⟩, ⟨297, 6, 2125488, 2384022, 131569546822, 122497873743⟩, ⟨210, 0, 2384023, 3400000, 0, 0⟩]),
  (10, [⟨279, 7, 1297294, 1556271, 169129160978, 158615279033⟩, ⟨288, 7, 1556272, 1786962, 110961130347, 100388539641⟩, ⟨296, 7, 1786963, 1981315, 50001115107, 39428524401⟩, ⟨291, 6, 1981316, 2242484, 104633626171, 95876069959⟩, ⟨301, 6, 2242485, 2522916, 64577573121, 55662978545⟩, ⟨214, 0, 2522917, 3400000, 0, 0⟩]),
  (11, [⟨285, 7, 1428365, 1647867, 183537069719, 172677039985⟩, ⟨293, 7, 1647868, 1927805, 38273160978, 27878652419⟩, ⟨289, 6, 1927806, 2141970, 177613573121, 168595861454⟩, ⟨297, 6, 2141971, 2378278, 129149546822, 120080081388⟩, ⟨306, 6, 2378279, 2671931, 2125586330, 0⟩, ⟨216, 0, 2671932, 3400000, 1297072000000, 1295888746068⟩]),
  (12, [⟨293, 7, 1559436, 1844607, 119865054708, 109008334617⟩, ⟨300, 7, 1844608, 2064482, 0, 0⟩, ⟨295, 6, 2064483, 2333015, 119597573121, 110632786550⟩, ⟨304, 6, 2333016, 2618752, 0, 0⟩, ⟨298, 5, 2618753, 2945042, 184489983086, 176961961073⟩, ⟨208, 0, 2945043, 3400000, 0, 0⟩]),
  (13, [⟨300, 7, 1690507, 2006878, 53561054708, 42764820441⟩, ⟨293, 6, 2006879, 2283514, 110521599576, 101661626881⟩, ⟨303, 6, 2283515, 2555492, 69689546822, 60674323773⟩, ⟨295, 5, 2555493, 2848712, 169022016246, 161629105756⟩, ⟨287, 4, 2848713, 3241188, 378382390866, 372165480096⟩, ⟨203, 0, 3241189, 3400000, 0, 0⟩]),
  (14, [⟨287, 6, 1821578, 2082550, 166117599576, 157206909430⟩, ⟨297, 6, 2082551, 2369900, 124305546822, 115240500327⟩, ⟨306, 6, 2369901, 2661125, 0, 0⟩, ⟨299, 5, 2661126, 2956601, 187865972094, 180294760517⟩, ⟨289, 4, 2956602, 3340327, 325626408553, 319522164307⟩, ⟨206, 0, 3340328, 3400000, 0, 0⟩]),
  (15, [⟨296, 6, 1952649, 2242985, 194289481862, 184923553423⟩, ⟨303, 6, 2242986, 2549762, 66289546822, 57277425423⟩, ⟨295, 5, 2549763, 2841533, 167946016246, 160554087337⟩, ⟨305, 5, 2841534, 3172752, 142997961135, 135427691000⟩, ⟨291, 4, 3172753, 3400000, 272954426328, 266963093089⟩]),
  (16, [⟨303, 6, 2083720, 2446286, 139381469021, 130018773596⟩, ⟨310, 6, 2446287, 2739622, 11969533736, 2959214943⟩, ⟨302, 5, 2739623, 3094059, 127653994110, 120218047314⟩, ⟨310, 5, 3094060, 3400000, 19838016246, 12581198860⟩]),
  (17, [⟨309, 6, 2214791, 2621414, 81365469021, 72055698692⟩, ⟨298, 5, 2621415, 2920299, 179909983086, 172386139178⟩, ⟨308, 5, 2920300, 3305184, 82649983086, 75214864613⟩, ⟨291, 4, 3305185, 3400000, 209278462099, 203475745670⟩]),
  (18, [⟨314, 6, 2345862, 2772606, 20241481862, 11034328711⟩, ⟨303, 5, 2772607, 3114591, 130181983086, 122703503546⟩, ⟨310, 5, 3114592, 3400000, 18762016246, 11506180441⟩]),
  (19, [⟨314, 6, 2476933, 2765935, 16697481862, 7493561725⟩, ⟨304, 5, 2765936, 3137083, 133185972094, 125664642347⟩, ⟨310, 5, 3137084, 3400000, 18078016246, 10822804420⟩]),
  (20, [⟨301, 5, 2608004, 2984469, 187389950211, 179739321798⟩, ⟨311, 5, 2984470, 3365587, 92001950211, 84438339501⟩, ⟨292, 4, 3365588, 3400000, 214166453132, 208326557042⟩]),
  (21, [⟨307, 5, 2739075, 3200386, 141529939324, 133881420033⟩, ⟨311, 5, 3200387, 3400000, 20746005164, 13447921237⟩]),
  (22, [⟨312, 5, 2870146, 3380374, 91801939324, 84198784401⟩, ⟨292, 4, 3380375, 3400000, 213490453132, 207651173723⟩]),
  (23, [⟨314, 5, 3001217, 3400000, 96481917666, 88795463371⟩]),
  (24, [⟨311, 5, 3132288, 3400000, 16826005164, 9531497257⟩])
]

def group4 : List (ℕ × List AQInterval) := [
  (4, [⟨257, 9, 507514, 700884, 132488194089, 118479559023⟩, ⟨265, 9, 700885, 867847, 52652213304, 38786524164⟩, ⟨265, 8, 867848, 1030891, 133424711718, 121304051007⟩, ⟨272, 8, 1030892, 1197053, 58604729163, 46615979802⟩, ⟨271, 7, 1197054, 1359715, 160861176365, 150410984066⟩, ⟨278, 7, 1359716, 1552522, 95865176365, 85474276667⟩, ⟨249, 3, 1552523, 2431629, 809822803087, 804716505606⟩, ⟨187, 0, 2431630, 3400000, 0, 0⟩]),
  (5, [⟨265, 9, 638585, 862475, 49076213304, 35213786370⟩, ⟨266, 8, 862476, 1043080, 133796694333, 121612256400⟩, ⟨273, 8, 1043081, 1209619, 59552711718, 47499440739⟩, ⟨272, 7, 1209620, 1377366, 163261160978, 152752632116⟩, ⟨279, 7, 1377367, 1569330, 98521160978, 88071691181⟩, ⟨287, 7, 1569331, 1765860, 37161145638, 26711675841⟩, ⟨219, 0, 1765861, 3400000, 1354316000000, 1353080525229⟩]),
  (6, [⟨270, 8, 769656, 1078922, 139640625447, 127199491311⟩, ⟨276, 8, 1078923, 1276356, 0, 0⟩, ⟨275, 7, 1276357, 1481982, 85097222782, 74885521825⟩, ⟨283, 7, 1481983, 1686575, 23045207269, 12833506312⟩, ⟨281, 6, 1686576, 1910854, 164561599576, 155652328891⟩, ⟨242, 2, 1910855, 3400000, 940139213159, 936410387635⟩]),
  (7, [⟨277, 8, 900727, 1247384, 63716642565, 51407233680⟩, ⟨274, 7, 1247385, 1410462, 166821130347, 156197581356⟩, ⟨281, 7, 1410463, 1600457, 102721130347, 92156056581⟩, ⟨288, 7, 1600458, 1776770, 38445130347, 27938692362⟩, ⟨284, 6, 1776771, 1976544, 176089559951, 167025181223⟩, ⟨279, 5, 1976545, 2286750, 259698027355, 252262934425⟩, ⟨206, 0, 2286751, 3400000, 0, 0⟩]),
  (8, [⟨277, 8, 1031798, 1241476, 60368642565, 48062287893⟩, ⟨275, 7, 1241477, 1424346, 167825115107, 157145039457⟩, ⟨282, 7, 1424347, 1613739, 104109115107, 93487164378⟩, ⟨289, 7, 1613740, 1788891, 40197115107, 29633468100⟩, ⟨284, 6, 1788892, 1972813, 175225559951, 166161969407⟩, ⟨291, 6, 1972814, 2234791, 41745626171, 33045439537⟩, ⟨260, 3, 2234792, 3011157, 672394809737, 667438146799⟩, ⟨190, 0, 3011158, 3400000, 0, 0⟩]),
  (9, [⟨278, 7, 1162869, 1457231, 173285069719, 162434392372⟩, ⟨284, 7, 1457232, 1698450, 23877191796, 13608270870⟩, ⟨281, 6, 1698451, 1897932, 162965599576, 154057784842⟩, ⟨289, 6, 1897933, 2141099, 113857573121, 104898022865⟩, ⟨298, 6, 2141100, 2383618, 69369533736, 60306851793⟩, ⟨277, 4, 2383619, 2851005, 405406408553, 399229385002⟩, ⟨198, 0, 2851006, 3400000, 0, 0⟩]),
  (10, [⟨286, 7, 1293940, 1648129, 110145054708, 99297201687⟩, ⟨291, 7, 1648130, 1830440, 0, 0⟩, ⟨286, 6, 1830441, 2066350, 101809612857, 93006050053⟩, ⟨295, 6, 2066351, 2321810, 56401573121, 47494437101⟩, ⟨304, 6, 2321811, 2553815, 11913533736, 2903266029⟩, ⟨281, 4, 2553816, 3023188, 364366408553, 358226823742⟩, ⟨198, 0, 3023189, 3400000, 0, 0⟩]),
  (11, [⟨285, 7, 1425011, 1640686, 104525069719, 93737118682⟩, ⟨293, 7, 1640687, 1852580, 0, 0⟩, ⟨287, 6, 1852581, 2087867, 104765599576, 95910877792⟩, ⟨296, 6, 2087868, 2339411, 59317559951, 50359706480⟩, ⟨289, 5, 2339412, 2612889, 160846027355, 153501112162⟩, ⟨298, 5, 2612890, 2928741, 130509983086, 123031204328⟩, ⟨210, 0, 2928742, 3400000, 0, 0⟩]),
  (12, [⟨292, 7, 1556082, 1798411, 38861069719, 28133020666⟩, ⟨286, 6, 1798412, 2059409, 100433612857, 91631305309⟩, ⟨295, 6, 2059410, 2315665, 54541573121, 45636133886⟩, ⟨303, 6, 2315666, 2526851, 5665546822, 0⟩, ⟨295, 5, 2526852, 2841391, 116146016246, 108801341887⟩, ⟨287, 4, 2841392, 3212080, 333918390866, 327742042380⟩, ⟨204, 0, 3212081, 3400000, 0, 0⟩]),
  (13, [⟨286, 6, 1687153, 1994123, 175041533736, 165882452511⟩, ⟨294, 6, 1994124, 2290791, 49921586330, 41068561331⟩, ⟨303, 6, 2290792, 2521945, 4381546822, 0⟩, ⟨295, 5, 2521946, 2838018, 115814016246, 108469644754⟩, ⟨305, 5, 2838019, 3156234, 90193961135, 82671861449⟩, ⟨220, 0, 3156235, 3400000, 1296852000000, 1295668946763⟩]),
  (14, [⟨294, 6, 1818224, 2219036, 123809507701, 114602161153⟩, ⟨301, 6, 2219037, 2473558, 0, 0⟩, ⟨293, 5, 2473559, 2719812, 177205983086, 169684605902⟩, ⟨302, 5, 2719813, 3080901, 75617994110, 68229517155⟩, ⟨291, 4, 3080902, 3400000, 230410426328, 224457903853⟩]),
  (15, [⟨296, 6, 1949295, 2231407, 126909481862, 117605020828⟩, ⟨303, 6, 2231408, 2510667, 1325546822, 0⟩, ⟨294, 5, 2510668, 2799834, 110594027355, 103294954549⟩, ⟨304, 5, 2799835, 3127717, 83989972094, 76513521398⟩, ⟨292, 4, 3127718, 3400000, 235522417430, 229532762731⟩]),
  (16, [⟨302, 6, 2080366, 2402886, 69453481862, 60201435064⟩, ⟨291, 5, 2402887, 2654723, 167022005164, 159590480956⟩, ⟨300, 5, 2654724, 2961718, 135545961135, 127982489087⟩, ⟨309, 5, 2961719, 3302117, 34741972094, 27310447886⟩, ⟨292, 4, 3302118, 3400000, 173642453132, 167839525061⟩]),
  (17, [⟨307, 6, 2211437, 2554368, 9165494756, 15495892⟩, ⟨297, 5, 2554369, 2881525, 121897994110, 114467298225⟩, ⟨307, 5, 2881526, 3251095, 25101994110, 17759600376⟩, ⟨292, 4, 3251096, 3400000, 173570453132, 167767590743⟩]),
  (18, [⟨289, 5, 2342508, 2580487, 157290027355, 149948356123⟩, ⟨298, 5, 2580488, 2905477, 124853983086, 117380364014⟩, ⟨308, 5, 2905478, 3272727, 28553983086, 21168213689⟩, ⟨292, 4, 3272728, 3400000, 173466453132, 167663685617⟩]),
  (19, [⟨298, 5, 2473579, 2812214, 189381928475, 181650168196⟩, ⟨306, 5, 2812215, 3159183, 87485950211, 79926459222⟩, ⟨313, 5, 3159184, 3400000, 0, 0⟩]),
  (20, [⟨305, 5, 2604650, 3033746, 147105906899, 139333982077⟩, ⟨312, 5, 3033747, 3350203, 42165939324, 34608064842⟩, ⟨292, 4, 3350204, 3400000, 173130453132, 167327992133⟩]),
  (21, [⟨310, 5, 2735721, 3213303, 97857906899, 90130908565⟩, ⟨293, 4, 3213304, 3400000, 237850408553, 231826237963⟩]),
  (22, [⟨310, 5, 2866792, 3208699, 94933906899, 87209575984⟩, ⟨293, 4, 3208700, 3400000, 237046408553, 231022971412⟩]),
  (23, [⟨315, 5, 2997863, 3372719, 45685906899, 38006502472⟩, ⟨292, 4, 3372720, 3400000, 172210453132, 166408831403⟩]),
  (24, [⟨314, 5, 3128934, 3400000, 0, 0⟩])
]

def group5 : List (ℕ × List AQInterval) := [
  (3, [⟨254, 8, 376443, 751534, 176288625447, 163814059173⟩, ⟨262, 8, 751535, 990025, 19068764222, 7244011868⟩, ⟨264, 7, 990026, 1192142, 131053176365, 120630176414⟩, ⟨273, 7, 1192143, 1417716, 72473145638, 61991462469⟩, ⟨218, 0, 1417717, 3400000, 1351240000000, 1350007331310⟩]),
  (4, [⟨255, 8, 507514, 757243, 174384608402, 161849581847⟩, ⟨265, 8, 757244, 1036427, 23264711718, 11244544467⟩, ⟨266, 7, 1036428, 1230914, 135601145638, 125061873951⟩, ⟨274, 7, 1230915, 1433384, 74437130347, 63897858660⟩, ⟨273, 6, 1433385, 1653361, 212165546822, 203020350042⟩, ⟨212, 0, 1653362, 3400000, 0, 0⟩]),
  (5, [⟨264, 8, 638585, 937440, 102572591433, 90041155494⟩, ⟨263, 7, 937441, 1164467, 126865191796, 116502320067⟩, ⟨272, 7, 1164468, 1393238, 67789160978, 57367726448⟩, ⟨281, 7, 1393239, 1603758, 9317130347, 0⟩, ⟨279, 6, 1603759, 1836055, 155185546822, 146092330047⟩, ⟨212, 0, 1836056, 3400000, 0, 0⟩]),
  (6, [⟨270, 8, 769656, 1084861, 26420625447, 14082776256⟩, ⟨270, 7, 1084862, 1349882, 61745191796, 51441725787⟩, ⟨280, 7, 1349883, 1580618, 5361145638, 0⟩, ⟨278, 6, 1580619, 1810893, 150721559951, 141680323181⟩, ⟨275, 5, 1810894, 2147192, 245266016246, 237803552167⟩, ⟨204, 0, 2147193, 3400000, 0, 0⟩]),
  (7, [⟨271, 7, 900727, 1308028, 142513069719, 131690464129⟩, ⟨279, 7, 1308029, 1557200, 1601160978, 0⟩, ⟨277, 6, 1557201, 1784636, 146421573121, 137432316356⟩, ⟨286, 6, 1784637, 2035009, 100981533736, 91890013746⟩, ⟨256, 3, 2035010, 2759203, 654138816403, 649223131735⟩, ⟨191, 0, 2759204, 3400000, 0, 0⟩]),
  (8, [⟨273, 7, 1031798, 1323741, 143621039760, 132688103006⟩, ⟨281, 7, 1323742, 1590564, 5141130347, 0⟩, ⟨279, 6, 1590565, 1826538, 152189546822, 143099063148⟩, ⟨287, 6, 1826539, 2104254, 26225599576, 17442525907⟩, ⟨284, 5, 2104255, 2415132, 213477972094, 205883395970⟩, ⟨208, 0, 2415133, 3400000, 0, 0⟩]),
  (9, [⟨280, 7, 1162869, 1494374, 78501039760, 67627508726⟩, ⟨276, 6, 1494375, 1753721, 141413586330, 132477097754⟩, ⟨285, 6, 1753722, 2009810, 95209546822, 86171043153⟩, ⟨294, 6, 2009811, 2268909, 0, 0⟩, ⟨289, 5, 2268910, 2597338, 164637972094, 157087950260⟩, ⟨208, 0, 2597339, 3400000, 0, 0⟩]),
  (10, [⟨286, 7, 1293940, 1637551, 11409054708, 651273603⟩, ⟨282, 6, 1637552, 1941591, 84433586330, 75549077759⟩, ⟨292, 6, 1941592, 2201608, 41581533736, 32544201396⟩, ⟨286, 5, 2201609, 2506402, 151298005164, 143880825175⟩, ⟨280, 4, 2506403, 2897707, 364318382059, 358082164430⟩, ⟨202, 0, 2897708, 3400000, 0, 0⟩]),
  (11, [⟨278, 6, 1425011, 1682880, 216169481862, 206783593393⟩, ⟨285, 6, 1682881, 2004182, 92481546822, 83445531771⟩, ⟨294, 6, 2004183, 2261065, 0, 0⟩, ⟨288, 5, 2261066, 2558937, 159181983086, 151677048296⟩, ⟨298, 5, 2558938, 2934867, 62577983086, 55161175295⟩, ⟨209, 0, 2934868, 3400000, 0, 0⟩]),
  (12, [⟨285, 6, 1556082, 1900674, 161757469021, 152374361090⟩, ⟨292, 6, 1900675, 2195531, 38525533736, 29490989232⟩, ⟨286, 5, 2195532, 2499173, 150398005164, 142981646200⟩, ⟨296, 5, 2499174, 2820086, 122977950211, 115386081645⟩, ⟨288, 4, 2820087, 3254032, 282918382059, 276756421580⟩, ⟨202, 0, 3254033, 3400000, 0, 0⟩]),
  (13, [⟨291, 6, 1687153, 2082459, 104777469021, 95446341095⟩, ⟨297, 6, 2082460, 2307241, 0, 0⟩, ⟨290, 5, 2307242, 2603220, 165641961135, 158051034011⟩, ⟨299, 5, 2603221, 2953685, 65689972094, 58230215573⟩, ⟨291, 4, 2953686, 3398510, 237118390866, 231030348180⟩, ⟨204, 0, 3398511, 3400000, 0, 0⟩]),
  (14, [⟨296, 6, 1818224, 2238939, 45229481862, 35999533408⟩, ⟨288, 5, 2238940, 2548529, 156797983086, 149295223100⟩, ⟨297, 5, 2548530, 2900294, 56757994110, 49386722190⟩, ⟨288, 4, 2900295, 3250997, 221822417430, 215845260556⟩, ⟨257, 2, 3250998, 3400000, 704371217618, 700873742343⟩]),
  (15, [⟨296, 6, 1949295, 2233689, 42181481862, 32954313946⟩, ⟨288, 5, 2233690, 2545159, 155765983086, 148264164542⟩, ⟨298, 5, 2545160, 2923105, 60025983086, 52611503357⟩, ⟨288, 4, 2923106, 3232470, 221578417430, 215601483145⟩, ⟨290, 4, 3232471, 3400000, 111414471080, 105733802754⟩]),
  (16, [⟨285, 5, 2080366, 2387017, 208953961135, 201323522639⟩, ⟨294, 5, 2387018, 2761450, 110633972094, 103133215409⟩, ⟨304, 5, 2761451, 3120774, 15149972094, 7736320688⟩, ⟨291, 4, 3120775, 3400000, 176014426328, 170111526604⟩]),
  (17, [⟨292, 5, 2211437, 2635141, 166833939324, 159162336459⟩, ⟨301, 5, 2635142, 2987506, 69185950211, 61643153397⟩, ⟨290, 4, 2987507, 3299440, 230406399698, 224356708002⟩, ⟨291, 4, 3299441, 3400000, 116110462099, 110392738178⟩]),
  (18, [⟨298, 5, 2342508, 2843096, 121313928475, 113644263229⟩, ⟨307, 5, 2843097, 3175867, 24029939324, 16488609408⟩, ⟨291, 4, 3175868, 3400000, 175466426328, 169564026517⟩]),
  (19, [⟨301, 5, 2473579, 2880559, 128177896175, 120384106545⟩, ⟨309, 5, 2880560, 3229279, 0, 0⟩, ⟨291, 4, 3229280, 3400000, 115934462099, 110216898734⟩]),
  (20, [⟨306, 5, 2604650, 3050969, 79337896175, 71588660835⟩, ⟨291, 4, 3050970, 3391499, 174650426328, 168748770913⟩, ⟨291, 4, 3391500, 3400000, 115790462099, 110073030098⟩]),
  (21, [⟨310, 5, 2735721, 3202865, 27477906899, 19815112720⟩, ⟨292, 4, 3202866, 3400000, 178622417430, 172684669756⟩]),
  (22, [⟨310, 5, 2866792, 3198005, 24553906899, 16893780139⟩, ⟨292, 4, 3198006, 3400000, 177918417430, 171981311980⟩]),
  (23, [⟨290, 4, 2997863, 3267870, 225206399698, 219161451702⟩, ⟨291, 4, 3267871, 3400000, 115050462099, 109333705163⟩]),
  (24, [⟨292, 4, 3128934, 3400000, 176202417430, 170266877401⟩])
]

def group6 : List (ℕ × List AQInterval) := [
  (5, [⟨259, 7, 635231, 958037, 187209039760, 176236339853⟩, ⟨267, 7, 958038, 1240825, 50605130347, 40087599402⟩, ⟨266, 6, 1240826, 1423173, 189389559951, 180313048298⟩, ⟨273, 6, 1423174, 1644254, 136873546822, 127797035169⟩, ⟨281, 6, 1644255, 1917801, 12505599576, 3735041977⟩, ⟨221, 0, 1917802, 3400000, 1341320000000, 1340096380830⟩]),
  (6, [⟨267, 7, 766302, 1148441, 124581024877, 113611149296⟩, ⟨274, 7, 1148442, 1382515, 0, 0⟩, ⟨272, 6, 1382516, 1619032, 132997559951, 123972491900⟩, ⟨280, 6, 1619033, 1891584, 9237612857, 518498860⟩, ⟨278, 5, 1891585, 2194073, 196913983086, 189374627279⟩, ⟨212, 0, 2194074, 3400000, 0, 0⟩]),
  (7, [⟨273, 7, 897373, 1307171, 58313039760, 47457925229⟩, ⟨270, 6, 1307172, 1568263, 126473586330, 117550726769⟩, ⟨279, 6, 1568264, 1822705, 79617546822, 70593266955⟩, ⟨287, 6, 1822706, 2045440, 0, 0⟩, ⟨282, 5, 2045441, 2349009, 144601994110, 137150586501⟩, ⟨214, 0, 2349010, 3400000, 0, 0⟩]),
  (8, [⟨272, 7, 1028444, 1299979, 53657054708, 42860732865⟩, ⟨271, 6, 1299980, 1589419, 128421573121, 119448736856⟩, ⟨280, 6, 1589420, 1839808, 81533533736, 72459755184⟩, ⟨275, 5, 1839809, 2074227, 184810016246, 177402703153⟩, ⟨283, 5, 2074228, 2370610, 148245983086, 140751024662⟩, ⟨262, 3, 2370611, 3050079, 550306816403, 545485852477⟩, ⟨193, 0, 3050080, 3400000, 0, 0⟩]),
  (9, [⟨272, 6, 1159515, 1512315, 199737481862, 190366583485⟩, ⟨279, 6, 1512316, 1817098, 77485546822, 68463211872⟩, ⟨287, 6, 1817099, 2038109, 0, 0⟩, ⟨282, 5, 2038110, 2339432, 144005994110, 136555130202⟩, ⟨291, 5, 2339433, 2686542, 44014005164, 36694695004⟩, ⟨216, 0, 2686543, 3400000, 1268820000000, 1267662518955⟩]),
  (10, [⟨279, 6, 1290586, 1721719, 145781469021, 136412935196⟩, ⟨286, 6, 1721720, 2004760, 23857533736, 14836370115⟩, ⟨280, 5, 2004761, 2276104, 136210016246, 128847038503⟩, ⟨290, 5, 2276105, 2603542, 107293961135, 99756261974⟩, ⟨282, 4, 2603543, 2975818, 264726399698, 258645399582⟩, ⟨207, 0, 2975819, 3400000, 0, 0⟩]),
  (11, [⟨279, 6, 1421657, 1716422, 142965469021, 133599504092⟩, ⟨287, 6, 1716423, 2017952, 25029520695, 15959701308⟩, ⟨281, 5, 2017953, 2302747, 139478005164, 132071607970⟩, ⟨290, 5, 2302748, 2600510, 106609961135, 99072885953⟩, ⟨299, 5, 2600511, 2932641, 7197972094, 0⟩, ⟨252, 2, 2932642, 3400000, 718971222086, 715476731693⟩]),
  (12, [⟨285, 6, 1552728, 1887428, 86573469021, 77258947694⟩, ⟨276, 5, 1887429, 2088565, 186738005164, 179288495035⟩, ⟨284, 5, 2088566, 2382459, 149653972094, 142117619414⟩, ⟨293, 5, 2382460, 2729877, 50673983086, 43268034719⟩, ⟨284, 4, 2729878, 3043674, 214958417430, 208987522240⟩, ⟨271, 3, 3043675, 3400000, 453590816403, 448858081648⟩]),
  (13, [⟨290, 6, 1683799, 2035678, 27969481862, 18755278843⟩, ⟨282, 5, 2035679, 2324532, 141837994110, 134389107960⟩, ⟨291, 5, 2324533, 2616382, 108517950211, 100939272780⟩, ⟨300, 5, 2616383, 2948166, 9937961135, 2489074985⟩, ⟨290, 4, 2948167, 3320648, 183974399698, 177967065594⟩, ⟨237, 1, 3320649, 3400000, 962115612161, 959822697329⟩]),
  (14, [⟨291, 6, 1814870, 2058244, 0, 0⟩, ⟨284, 5, 2058245, 2375628, 147713972094, 140179389179⟩, ⟨293, 5, 2375629, 2723551, 49405983086, 42001191452⟩, ⟨302, 5, 2723552, 2991130, 0, 0⟩, ⟨291, 4, 2991131, 3346903, 188378390866, 182334811245⟩, ⟨274, 3, 3346904, 3400000, 372886836487, 368301010472⟩]),
  (15, [⟨284, 5, 1945941, 2264389, 208649917666, 200861138113⟩, ⟨291, 5, 2264390, 2610317, 106049950211, 98473524213⟩, ⟨300, 5, 2610318, 2942086, 8237961135, 790625810⟩, ⟨290, 4, 2942087, 3309561, 183426399698, 177419565507⟩, ⟨291, 4, 3309562, 3400000, 71650462099, 65973296813⟩]),
  (16, [⟨291, 5, 2077012, 2484933, 166201896175, 158373419151⟩, ⟨297, 5, 2484934, 2806764, 61049939324, 53474837913⟩, ⟨285, 4, 2806765, 3046634, 218474408553, 212467913719⟩, ⟨293, 4, 3046635, 3399039, 196634373278, 190519083509⟩, ⟨291, 4, 3399040, 3400000, 71638462099, 65961307760⟩]),
  (17, [⟨296, 5, 2208083, 2676432, 117865896175, 110081513667⟩, ⟨302, 5, 2676433, 2972558, 12713939324, 5182932429⟩, ⟨291, 4, 2972559, 3334294, 187038390866, 180996033660⟩, ⟨291, 4, 3334295, 3400000, 71614462099, 65937329654⟩]),
  (18, [⟨301, 5, 2339154, 2844733, 69529896175, 61789608183⟩, ⟨286, 4, 2844734, 3073732, 221754399698, 215712600789⟩, ⟨292, 4, 3073733, 3400000, 133514417430, 127617819529⟩]),
  (19, [⟨301, 5, 2470225, 2838529, 66817896175, 59080082205⟩, ⟨286, 4, 2838530, 3067389, 221050399698, 215009243013⟩, ⟨292, 4, 3067390, 3400000, 133142417430, 127246158886⟩]),
  (20, [⟨305, 5, 2601296, 2985969, 15753906899, 8101807939⟩, ⟨291, 4, 2985970, 3321562, 184918390866, 178877967630⟩, ⟨291, 4, 3321563, 3400000, 71394462099, 65717530349⟩]),
  (21, [⟨305, 5, 2732367, 2990316, 0, 0⟩, ⟨291, 4, 2990317, 3317434, 184006390866, 177966799602⟩, ⟨291, 4, 3317435, 3400000, 71250462099, 65573661713⟩]),
  (22, [⟨288, 4, 2863438, 3120807, 225898382059, 219788438075⟩, ⟨292, 4, 3120808, 3400000, 131562417430, 125667600241⟩]),
  (23, [⟨295, 4, 2994509, 3400000, 196778355799, 190599153795⟩]),
  (24, [⟨292, 4, 3125580, 3400000, 130054417430, 124160975914⟩])
]

def group7 : List (ℕ × List AQInterval) := [
  (4, [⟨254, 7, 504160, 830009, 158029010062, 146974561608⟩, ⟨264, 7, 830010, 1128511, 29473069719, 18753584869⟩, ⟨264, 6, 1128512, 1404369, 105849586330, 96945541013⟩, ⟨274, 6, 1404370, 1673101, 61401533736, 52346120601⟩, ⟨251, 3, 1673102, 2445396, 641454809737, 636526371814⟩, ⟨191, 0, 2445397, 3400000, 0, 0⟩]),
  (5, [⟨261, 7, 635231, 998519, 94093010062, 83096887224⟩, ⟨260, 6, 998520, 1256943, 165397559951, 156342935000⟩, ⟨269, 6, 1256944, 1561126, 47381599576, 38579226346⟩, ⟨279, 6, 1561127, 1816402, 2601546822, 0⟩, ⟨265, 4, 1816403, 2294388, 367314408553, 361172134429⟩, ⟨199, 0, 2294389, 3400000, 0, 0⟩]),
  (6, [⟨266, 7, 766302, 1140381, 27529039760, 16702007933⟩, ⟨266, 6, 1140382, 1446232, 109453559951, 100449969914⟩, ⟨276, 6, 1446233, 1745686, 0, 0⟩, ⟨274, 5, 1745687, 2034600, 182445972094, 174879704912⟩, ⟨258, 3, 2034601, 2837109, 582818803087, 577919590005⟩, ⟨190, 0, 2837110, 3400000, 0, 0⟩]),
  (7, [⟨265, 6, 897373, 1353927, 174101494756, 164801033026⟩, ⟨274, 6, 1353928, 1664980, 58405533736, 49352853702⟩, ⟨271, 5, 1664981, 1942391, 171610005164, 164174295553⟩, ⟨280, 5, 1942392, 2251990, 138117961135, 130552142780⟩, ⟨232, 1, 2251991, 3400000, 1045091609925, 1042714841073⟩]),
  (8, [⟨268, 6, 1028444, 1384223, 177893456235, 168448972124⟩, ⟨276, 6, 1384224, 1698173, 61813507701, 52662717004⟩, ⟨272, 5, 1698174, 1969387, 174605994110, 167127215352⟩, ⟨281, 5, 1969388, 2272448, 141105950211, 133497544377⟩, ⟨275, 4, 2272449, 2660734, 296126390866, 289984518132⟩, ⟨205, 0, 2660735, 3400000, 0, 0⟩]),
  (9, [⟨274, 6, 1159515, 1570227, 121949456235, 112556007038⟩, ⟨282, 6, 1570228, 1856284, 5869507701, 0⟩, ⟨278, 5, 1856285, 2194384, 130017983086, 122539653155⟩, ⟨288, 5, 2194385, 2559113, 35013983086, 27622320554⟩, ⟨267, 3, 2559114, 3328362, 486914803087, 482103078429⟩, ⟨191, 0, 3328363, 3400000, 0, 0⟩]),
  (10, [⟨280, 6, 1290586, 1730044, 66005456235, 56663041952⟩, ⟨273, 5, 1730045, 1991334, 176701983086, 169181065676⟩, ⟨282, 5, 1991335, 2351011, 78701994110, 71310703776⟩, ⟨292, 5, 2351012, 2682851, 0, 0⟩, ⟨268, 3, 2682852, 3276401, 492122796454, 487282116981⟩, ⟨196, 0, 3276402, 3400000, 0, 0⟩]),
  (11, [⟨279, 6, 1421657, 1724664, 61205469021, 51914089652⟩, ⟨274, 5, 1724665, 2016081, 178985972094, 171422861297⟩, ⟨283, 5, 2016082, 2374776, 81481983086, 74047930121⟩, ⟨293, 5, 2374777, 2705068, 0, 0⟩, ⟨286, 4, 2705069, 3165970, 171806399698, 165810165852⟩, ⟨206, 0, 3165971, 3400000, 0, 0⟩]),
  (12, [⟨284, 6, 1552728, 1849778, 3497481862, 0⟩, ⟨279, 5, 1849779, 2211211, 131033972094, 123514605509⟩, ⟨289, 5, 2211212, 2574675, 36829972094, 29396543108⟩, ⟨281, 4, 2574676, 2897790, 207034408553, 201038349859⟩, ⟨291, 4, 2897791, 3381017, 136286390866, 130290332172⟩, ⟨205, 0, 3381018, 3400000, 0, 0⟩]),
  (13, [⟨279, 5, 1683799, 2123042, 190757917666, 182985460090⟩, ⟨287, 5, 2123043, 2462537, 92357939324, 84754277190⟩, ⟨296, 5, 2462538, 2769358, 0, 0⟩, ⟨287, 4, 2769359, 3176595, 175698390866, 169666378575⟩, ⟨272, 3, 3176596, 3400000, 370042829779, 365435120711⟩]),
  (14, [⟨285, 5, 1814870, 2329744, 145565906899, 137795386942⟩, ⟨293, 5, 2329745, 2651838, 47509928475, 39907590928⟩, ⟨283, 4, 2651839, 2961739, 214842390866, 208774669461⟩, ⟨292, 4, 2961740, 3400000, 140098382059, 134066709125⟩]),
  (15, [⟨287, 5, 1945941, 2338182, 148325885496, 140474748182⟩, ⟨294, 5, 2338183, 2713375, 0, 0⟩, ⟨285, 4, 2713376, 3100169, 166526408553, 160567303282⟩, ⟨291, 4, 3100170, 3400000, 78670426328, 72856328668⟩]),
  (16, [⟨292, 5, 2077012, 2513915, 100373885496, 92566492394⟩, ⟨298, 5, 2513916, 2791999, 0, 0⟩, ⟨287, 4, 2792000, 3164943, 174358390866, 168327600990⟩, ⟨291, 4, 3164944, 3400000, 78526426328, 72712460032⟩]),
  (17, [⟨296, 5, 2208083, 2673951, 49897896175, 42175517475⟩, ⟨283, 4, 2673952, 2947923, 213002390866, 206936348001⟩, ⟨292, 4, 2947924, 3389881, 138518382059, 132488150480⟩, ⟨290, 4, 3389882, 3400000, 18162471080, 12566871891⟩]),
  (18, [⟨300, 5, 2339154, 2789425, 0, 0⟩, ⟨287, 4, 2789426, 3157122, 173042390866, 167012801511⟩, ⟨291, 4, 3157123, 3400000, 78090426328, 72276857773⟩]),
  (19, [⟨299, 5, 2470225, 2770725, 0, 0⟩, ⟨287, 4, 2770726, 3153306, 172238390866, 166209534960⟩, ⟨291, 4, 3153307, 3400000, 77786426328, 71973135097⟩]),
  (20, [⟨283, 4, 2601296, 2932234, 210262390866, 204198847566⟩, ⟨292, 4, 2932235, 3380107, 136098382059, 130070358125⟩, ⟨291, 4, 3380108, 3400000, 21954462099, 16322631989⟩]),
  (21, [⟨290, 4, 2732367, 3236082, 180994364524, 174861398999⟩, ⟨291, 4, 3236083, 3400000, 21810462099, 16178763353⟩]),
  (22, [⟨295, 4, 2863438, 3326493, 195946321212, 189641670237⟩, ⟨291, 4, 3326494, 3400000, 21618462099, 15986938505⟩]),
  (23, [⟨294, 4, 2994509, 3400000, 139490364524, 133395261023⟩]),
  (24, [⟨292, 4, 3125580, 3400000, 78694417430, 72847829074⟩])
]

def group8 : List (ℕ × List AQInterval) := [
  (3, [⟨255, 7, 373089, 838222, 52968995317, 41956583343⟩, ⟨256, 6, 838223, 1144415, 136401533736, 127277701851⟩, ⟨266, 6, 1144416, 1457224, 22737559951, 13813076585⟩, ⟨257, 4, 1457225, 1946961, 385854408553, 379695221314⟩, ⟨199, 0, 1946962, 3400000, 0, 0⟩]),
  (4, [⟨255, 7, 504160, 834081, 49340995317, 38331892986⟩, ⟨258, 6, 834082, 1183527, 139277507701, 130056050470⟩, ⟨268, 6, 1183528, 1495362, 26517533736, 17493943530⟩, ⟨268, 5, 1495363, 1852432, 152417983086, 144919218755⟩, ⟨210, 0, 1852433, 3400000, 0, 0⟩]),
  (5, [⟨257, 6, 635231, 1067226, 199805443506, 190294522052⟩, ⟨266, 6, 1067227, 1393376, 87961481862, 78692551141⟩, ⟨264, 5, 1393377, 1670689, 202257972094, 194673631415⟩, ⟨273, 5, 1670690, 2033731, 104897983086, 97442568875⟩, ⟨210, 0, 2033732, 3400000, 0, 0⟩]),
  (6, [⟨264, 6, 766302, 1257090, 146077430836, 136569289920⟩, ⟨271, 6, 1257091, 1559383, 0, 0⟩, ⟨270, 5, 1559384, 1894161, 157837961135, 150254153210⟩, ⟨267, 4, 1894162, 2310048, 314666390866, 308507605017⟩, ⟨205, 0, 2310049, 3400000, 0, 0⟩]),
  (7, [⟨269, 6, 897373, 1420368, 88925443506, 79515672332⟩, ⟨265, 5, 1420369, 1690546, 203881961135, 196256149571⟩, ⟨274, 5, 1690547, 2054516, 107217972094, 99720331655⟩, ⟨271, 4, 2054517, 2488614, 275066390866, 268943730117⟩, ⟨205, 0, 2488615, 3400000, 0, 0⟩]),
  (8, [⟨269, 6, 1028444, 1417415, 85877443506, 76470452870⟩, ⟨265, 5, 1417416, 1686913, 202973961135, 195348977894⟩, ⟨274, 5, 1686914, 2051566, 106633972094, 99136864409⟩, ⟨285, 5, 2051567, 2430214, 15861961135, 8407670816⟩, ⟨221, 0, 2430215, 3400000, 1294916000000, 1293734712879⟩]),
  (9, [⟨274, 6, 1159515, 1561112, 28961456235, 19652835341⟩, ⟨271, 5, 1561113, 1909968, 158245950211, 150621908412⟩, ⟨281, 5, 1909969, 2277813, 65145950211, 57606838887⟩, ⟨275, 4, 2277814, 2630796, 235222390866, 229136077806⟩, ⟨218, 0, 2630797, 3400000, 1263240000000, 1262087609310⟩]),
  (10, [⟨266, 5, 1290586, 1706427, 203297950211, 195632809725⟩, ⟨276, 5, 1706428, 2095876, 110725950211, 103145258532⟩, ⟨286, 5, 2095877, 2445908, 17625950211, 10130189007⟩, ⟨280, 4, 2445909, 2856387, 199690382059, 193604346323⟩, ⟨215, 0, 2856388, 3400000, 1231560000000, 1230436509390⟩]),
  (11, [⟨272, 5, 1421657, 1805610, 215837885496, 207925160360⟩, ⟨280, 5, 1805611, 2249011, 60413961135, 52919028254⟩, ⟨290, 5, 2249012, 2538079, 0, 0⟩, ⟨282, 4, 2538080, 2979039, 151994399698, 146016239349⟩, ⟨218, 0, 2979040, 3400000, 1247400000000, 1246262059350⟩]),
  (12, [⟨278, 5, 1552728, 2017382, 170597874864, 162687623750⟩, ⟨286, 5, 2017383, 2440424, 15685950211, 8191958772⟩, ⟨279, 4, 2440425, 2806293, 194946390866, 188896819587⟩, ⟨289, 4, 2806294, 3261905, 124594373278, 118544801999⟩, ⟨211, 0, 3261906, 3400000, 0, 0⟩]),
  (13, [⟨283, 5, 1683799, 2199656, 123077874864, 115210973870⟩, ⟨290, 5, 2199657, 2528036, 0, 0⟩, ⟨282, 4, 2528037, 2971904, 151446399698, 145468739262⟩, ⟨292, 4, 2971905, 3400000, 80890382059, 74912721623⟩]),
  (14, [⟨287, 5, 1814870, 2359989, 73277885496, 65495210720⟩, ⟨276, 4, 2359990, 2685306, 182774417430, 176832882094⟩, ⟨286, 4, 2685307, 3093697, 166494364524, 160374626624⟩, ⟨291, 4, 3093698, 3400000, 21354426328, 15592615189⟩]),
  (15, [⟨287, 5, 1945941, 2356823, 70565885496, 62785684742⟩, ⟨276, 4, 2356824, 2680713, 182402417430, 176461221451⟩, ⟨286, 4, 2680714, 3090518, 165690364524, 159571360073⟩, ⟨291, 4, 3090519, 3400000, 21250426328, 15488710063⟩]),
  (16, [⟨291, 5, 2077012, 2501226, 20953896175, 13257921639⟩, ⟨281, 4, 2501227, 2855488, 199794373278, 193676200799⟩, ⟨291, 4, 2855489, 3302773, 129878355799, 123760183320⟩, ⟨291, 4, 3302774, 3400000, 0, 0⟩]),
  (17, [⟨292, 5, 2208083, 2523549, 0, 0⟩, ⟨282, 4, 2523550, 2957575, 149494399698, 143518519974⟩, ⟨292, 4, 2957576, 3400000, 78938382059, 72962502335⟩]),
  (18, [⟨278, 4, 2339154, 2745678, 187586399698, 181575770547⟩, ⟨289, 4, 2745679, 3243651, 120594373278, 114548450999⟩, ⟨291, 4, 3243652, 3400000, 0, 0⟩]),
  (19, [⟨286, 4, 2470225, 2968079, 211990329809, 205702413148⟩, ⟨293, 4, 2968080, 3400000, 80994373278, 74984576099⟩]),
  (20, [⟨291, 4, 2601296, 3182252, 175430321212, 169144385958⟩, ⟨291, 4, 3182253, 3400000, 19994426328, 14233855849⟩]),
  (21, [⟨295, 4, 2732367, 3369158, 135830321212, 129580511058⟩, ⟨291, 4, 3369159, 3400000, 0, 0⟩]),
  (22, [⟨297, 4, 2863438, 3376534, 139102304125, 132787158626⟩, ⟨291, 4, 3376535, 3400000, 0, 0⟩]),
  (23, [⟨293, 4, 2994509, 3400000, 76150373278, 70144995038⟩]),
  (24, [⟨292, 4, 3125580, 3400000, 20914417430, 15120538879⟩])
]

def group9 : List (ℕ × List AQInterval) := [
  (6, [⟨263, 6, 762948, 1229787, 153845443506, 144376449062⟩, ⟨271, 6, 1229788, 1528989, 39393494756, 30215920399⟩, ⟨268, 5, 1528990, 1818768, 159189983086, 151685040998⟩, ⟨277, 5, 1818769, 2170134, 61813994110, 54438109854⟩, ⟨259, 3, 2170135, 2832224, 498054816403, 493281519364⟩, ⟨194, 0, 2832225, 3400000, 0, 0⟩]),
  (7, [⟨263, 6, 894019, 1225961, 151029443506, 141563017958⟩, ⟨273, 6, 1225962, 1548361, 41733469021, 32459852984⟩, ⟨269, 5, 1548362, 1843513, 161745972094, 154198588487⟩, ⟨278, 5, 1843514, 2193858, 64673983086, 57255263219⟩, ⟨273, 4, 2193859, 2566647, 233966408553, 227945781142⟩, ⟨210, 0, 2566648, 3400000, 0, 0⟩]),
  (8, [⟨269, 6, 1025090, 1393395, 95701443506, 86285490926⟩, ⟨276, 6, 1393396, 1615646, 0, 0⟩, ⟨271, 5, 1615647, 1948980, 105562005164, 98186547841⟩, ⟨281, 5, 1948981, 2263661, 73629950211, 66083099358⟩, ⟨274, 4, 2263662, 2563532, 237890399698, 231833880723⟩, ⟨248, 2, 2563533, 3400000, 705975222086, 702492587294⟩]),
  (9, [⟨273, 6, 1156161, 1540053, 37185469021, 27916001897⟩, ⟨270, 5, 1540054, 1863094, 163273961135, 155685194219⟩, ⟨279, 5, 1863095, 2213584, 66897972094, 59437113575⟩, ⟨289, 5, 2213585, 2516687, 0, 0⟩, ⟨282, 4, 2516688, 2970561, 158954399698, 152969890089⟩, ⟨208, 0, 2970562, 3400000, 0, 0⟩]),
  (10, [⟨263, 5, 1287232, 1591238, 203653983086, 196108478714⟩, ⟨272, 5, 1591239, 1908969, 167773939324, 160101478944⟩, ⟨281, 5, 1908970, 2257612, 72153950211, 64608445839⟩, ⟨290, 5, 2257613, 2533985, 0, 0⟩, ⟨282, 4, 2533986, 2954100, 158850399698, 152865984963⟩, ⟨236, 1, 2954101, 3400000, 961075609925, 958775484669⟩]),
  (11, [⟨270, 5, 1418303, 1745787, 219689906899, 211851767323⟩, ⟨278, 5, 1745788, 2117845, 123073928475, 115402657669⟩, ⟨287, 5, 2117846, 2445363, 27697939324, 20153263275⟩, ⟨279, 4, 2445364, 2775747, 201982390866, 195926400996⟩, ⟨288, 4, 2775748, 3209764, 127478382059, 121458221720⟩, ⟨215, 0, 3209765, 3400000, 1217216000000, 1216105594704⟩]),
  (12, [⟨277, 5, 1549374, 1974939, 177065885496, 169188530117⟩, ⟨284, 5, 1974940, 2378496, 18205972094, 10789532852⟩, ⟨276, 4, 2378497, 2654819, 190114417430, 184166186179⟩, ⟨285, 4, 2654820, 3042128, 170474373278, 164382947969⟩, ⟨293, 4, 3042129, 3400000, 92110373278, 86090435528⟩]),
  (13, [⟨282, 5, 1680445, 2162702, 129641885496, 121807792661⟩, ⟨289, 5, 2162703, 2499229, 0, 0⟩, ⟨280, 4, 2499230, 2799926, 205154382059, 199063361789⟩, ⟨289, 4, 2799927, 3231364, 130954373278, 124899000089⟩, ⟨273, 3, 3231365, 3400000, 289114843207, 284629959479⟩]),
  (14, [⟨286, 5, 1811516, 2326215, 79821896175, 72072219306⟩, ⟨292, 5, 2326216, 2544122, 0, 0⟩, ⟨281, 4, 2544123, 2901785, 154170408553, 148222575043⟩, ⟨291, 4, 2901786, 3355119, 83422390866, 77474557356⟩, ⟨275, 3, 3355120, 3400000, 298630829779, 294088266308⟩]),
  (15, [⟨286, 5, 1942587, 2322122, 77509896175, 69762328428⟩, ⟨293, 5, 2322123, 2540504, 0, 0⟩, ⟨281, 4, 2540505, 2897392, 153866408553, 147918852367⟩, ⟨291, 4, 2897393, 3351763, 83118390866, 77170834680⟩, ⟨291, 4, 3351764, 3400000, 0, 0⟩]),
  (16, [⟨290, 5, 2073658, 2469160, 27869906899, 20206755118⟩, ⟨279, 4, 2469161, 2751765, 199726390866, 193672459032⟩, ⟨287, 4, 2751766, 3160827, 121822390866, 115839526956⟩, ⟨292, 4, 3160828, 3400000, 32034417430, 26230394659⟩]),
  (17, [⟨292, 5, 2204729, 2512977, 0, 0⟩, ⟨281, 4, 2512978, 2888794, 153050408553, 147103596763⟩, ⟨291, 4, 2888795, 3345252, 82302390866, 76355579076⟩, ⟨291, 4, 3345253, 3400000, 0, 0⟩]),
  (18, [⟨293, 5, 2335800, 2499665, 0, 0⟩, ⟨281, 4, 2499666, 2808223, 204970373278, 198847478993⟩, ⟨290, 4, 2808224, 3241646, 131458364524, 125370588215⟩, ⟨291, 4, 3241647, 3400000, 0, 0⟩]),
  (19, [⟨284, 4, 2466871, 2881937, 213470347104, 207244189768⟩, ⟨292, 4, 2881938, 3368703, 84754382059, 78773196689⟩, ⟨292, 4, 3368704, 3400000, 0, 0⟩]),
  (20, [⟨290, 4, 2597942, 3123204, 180274329809, 174015346069⟩, ⟨292, 4, 3123205, 3400000, 30922417430, 25119409081⟩]),
  (21, [⟨295, 4, 2729013, 3327958, 143882321212, 137625165621⟩, ⟨292, 4, 3327959, 3400000, 0, 0⟩]),
  (22, [⟨295, 4, 2860084, 3324348, 141710321212, 135455147028⟩, ⟨292, 4, 3324349, 3400000, 0, 0⟩]),
  (23, [⟨294, 4, 2991155, 3400000, 87094364524, 81047059274⟩]),
  (24, [⟨292, 4, 3122226, 3400000, 28638417430, 22837492660⟩])
]

def group10 : List (ℕ × List AQInterval) := [
  (5, [⟨258, 6, 631877, 1084982, 131205430836, 121710856902⟩, ⟨267, 6, 1084983, 1394154, 0, 0⟩, ⟨265, 5, 1394155, 1705314, 149217961135, 141642016805⟩, ⟨275, 5, 1705315, 2071150, 55989961135, 48499064048⟩, ⟨231, 1, 2071151, 3400000, 1020375609925, 1018021388244⟩]),
  (6, [⟨263, 6, 762948, 1240238, 74885443506, 65488480322⟩, ⟨261, 5, 1240239, 1529816, 197589950211, 189930016848⟩, ⟨270, 5, 1529817, 1889837, 102153961135, 94620950939⟩, ⟨280, 5, 1889838, 2240249, 8925961135, 1477998182⟩, ⟨232, 1, 2240250, 3400000, 1004687609925, 1002347699622⟩]),
  (7, [⟨263, 6, 894019, 1237817, 72069443506, 62675049218⟩, ⟨261, 5, 1237818, 1526204, 196681950211, 189022845171⟩, ⟨270, 5, 1526205, 1886899, 101569961135, 94037483693⟩, ⟨280, 5, 1886900, 2237457, 8517961135, 1070370380⟩, ⟨276, 4, 2237458, 2685774, 195230382059, 189148414958⟩, ⟨204, 0, 2685775, 3400000, 0, 0⟩]),
  (8, [⟨268, 6, 1025090, 1374715, 15985456235, 6688672697⟩, ⟨267, 5, 1374716, 1745683, 152101939324, 144443775726⟩, ⟨277, 5, 1745684, 2107805, 59913939324, 52339874229⟩, ⟨271, 4, 2107806, 2405252, 230266390866, 224184598917⟩, ⟨280, 4, 2405253, 2863149, 156010382059, 149964193403⟩, ⟨204, 0, 2863150, 3400000, 0, 0⟩]),
  (9, [⟨267, 5, 1156161, 1629515, 207805885496, 199900487552⟩, ⟨275, 5, 1629516, 2059851, 53821961135, 46333041806⟩, ⟨285, 5, 2059852, 2337486, 0, 0⟩, ⟨278, 4, 2337487, 2781570, 148270399698, 142295636568⟩, ⟨234, 1, 2781571, 3400000, 950879612161, 948596947370⟩]),
  (10, [⟨273, 5, 1287232, 1833586, 162965874864, 155062586042⟩, ⟨280, 5, 1833587, 2227634, 6757961135, 0⟩, ⟨274, 4, 2227635, 2572432, 187154399698, 181144164639⟩, ⟨284, 4, 2572433, 3036139, 116598382059, 110588147000⟩, ⟨215, 0, 3036140, 3400000, 1215820000000, 1214710868205⟩]),
  (11, [⟨273, 5, 1418303, 1829869, 160457874864, 152556873965⟩, ⟨281, 5, 1829870, 2247272, 8425950211, 938581707⟩, ⟨275, 4, 2247273, 2603743, 190498390866, 184452877275⟩, ⟨285, 4, 2603744, 3061736, 120146373278, 114100859687⟩, ⟨253, 2, 3061737, 3400000, 600771226562, 597400897043⟩]),
  (12, [⟨278, 5, 1549374, 2007031, 113393874864, 105535808099⟩, ⟨285, 5, 2007032, 2322113, 0, 0⟩, ⟨277, 4, 2322114, 2665276, 197246373278, 191130525212⟩, ⟨286, 4, 2665277, 3086179, 123534364524, 117453816884⟩, ⟨272, 3, 3086180, 3400000, 292210829779, 287674122953⟩]),
  (13, [⟨282, 5, 1680445, 2166293, 64301885496, 56527399076⟩, ⟨272, 4, 2166294, 2479381, 179398417430, 173459961850⟩, ⟨281, 4, 2479382, 2864754, 158026373278, 151946303657⟩, ⟨291, 4, 2864755, 3289505, 88110355799, 82030286178⟩, ⟨272, 3, 3289506, 3400000, 247342849938, 242920634136⟩]),
  (14, [⟨286, 5, 1811516, 2307111, 15201896175, 7511168901⟩, ⟨276, 4, 2307112, 2625002, 192538382059, 186458870735⟩, ⟨285, 4, 2625003, 3051892, 118806373278, 112762082102⟩, ⟨292, 4, 3051893, 3400000, 0, 0⟩]),
  (15, [⟨286, 5, 1942587, 2302368, 12889896175, 5201278023⟩, ⟨277, 4, 2302369, 2653487, 195126373278, 189012459182⟩, ⟨286, 4, 2653488, 3076344, 121694364524, 115615495424⟩, ⟨292, 4, 3076345, 3400000, 0, 0⟩]),
  (16, [⟨286, 5, 2073658, 2302702, 0, 0⟩, ⟨278, 4, 2302703, 2679116, 197394364524, 191246438099⟩, ⟨287, 4, 2679117, 3098972, 124298355799, 118185273675⟩, ⟨292, 4, 3098973, 3400000, 0, 0⟩]),
  (17, [⟨278, 4, 2204729, 2675055, 196250364524, 190103481713⟩, ⟨288, 4, 2675056, 3119693, 126570347104, 120423464293⟩, ⟨292, 4, 3119694, 3400000, 0, 0⟩]),
  (18, [⟨284, 4, 2335800, 2927507, 163114347104, 156934127029⟩, ⟨294, 4, 2927508, 3400000, 42450364524, 36443785763⟩]),
  (19, [⟨288, 4, 2466871, 2979470, 172922312650, 166607422581⟩, ⟨294, 4, 2979471, 3400000, 41538364524, 35532617735⟩]),
  (20, [⟨292, 4, 2597942, 3170330, 133702312650, 127423201026⟩, ⟨293, 4, 3170331, 3400000, 0, 0⟩]),
  (21, [⟨296, 4, 2729013, 3342966, 94482312650, 88238979471⟩, ⟨293, 4, 3342967, 3400000, 0, 0⟩]),
  (22, [⟨296, 4, 2860084, 3338892, 92138312650, 85897117785⟩, ⟨293, 4, 3338893, 3400000, 0, 0⟩]),
  (23, [⟨294, 4, 2991155, 3400000, 36694364524, 30693036674⟩]),
  (24, [⟨293, 4, 3122226, 3400000, 0, 0⟩])
]

def group11 : List (ℕ × List AQInterval) := [
  (4, [⟨253, 6, 500806, 930802, 96145418227, 86636817537⟩, ⟨253, 5, 930803, 1292093, 165501983086, 157991282876⟩, ⟨264, 5, 1292094, 1696340, 75285972094, 67817461622⟩, ⟨263, 4, 1696341, 2122830, 250562390866, 244462083891⟩, ⟨205, 0, 2122831, 3400000, 0, 0⟩]),
  (5, [⟨258, 6, 631877, 1073377, 40765430836, 31353360792⟩, ⟨258, 5, 1073378, 1422783, 175845928475, 168126516412⟩, ⟨268, 5, 1422784, 1788082, 84473928475, 76837870519⟩, ⟨265, 4, 1788083, 2154084, 257390373278, 251219658848⟩, ⟨215, 0, 2154085, 3400000, 0, 0⟩]),
  (6, [⟨256, 5, 762948, 1281277, 225969896175, 218086895793⟩, ⟨265, 5, 1281278, 1716402, 76621961135, 69112242506⟩, ⟨276, 5, 1716403, 2053525, 0, 0⟩, ⟨272, 4, 2053526, 2512756, 176310382059, 170245674728⟩, ⟨204, 0, 2512757, 3400000, 0, 0⟩]),
  (7, [⟨258, 5, 894019, 1298637, 227657874864, 219695570765⟩, ⟨267, 5, 1298638, 1761353, 80305939324, 72713271627⟩, ⟨277, 5, 1761354, 2070194, 0, 0⟩, ⟨272, 4, 2070195, 2492450, 176118382059, 170053849880⟩, ⟨216, 0, 2492451, 3400000, 1236384000000, 1235256108696⟩]),
  (8, [⟨264, 5, 1025090, 1507456, 182813864280, 174853848104⟩, ⟨273, 5, 1507457, 1949644, 35877928475, 28286202220⟩, ⟨268, 4, 1949645, 2276139, 214450382059, 208350881513⟩, ⟨278, 4, 2276140, 2739191, 144310364524, 138210863978⟩, ⟨211, 0, 2739192, 3400000, 0, 0⟩]),
  (9, [⟨269, 5, 1156161, 1690562, 136157864280, 128240410040⟩, ⟨277, 5, 1690563, 2061078, 0, 0⟩, ⟨272, 4, 2061079, 2479612, 175570382059, 169506349793⟩, ⟨283, 4, 2479613, 2948415, 109038355799, 102939194610⟩, ⟨209, 0, 2948416, 3400000, 0, 0⟩]),
  (10, [⟨273, 5, 1287232, 1851610, 87689874864, 79855256573⟩, ⟨265, 4, 1851611, 2153997, 204090408553, 198097035523⟩, ⟨274, 4, 2153998, 2605906, 130034399698, 124076272359⟩, ⟨286, 4, 2605907, 3096420, 66550364524, 60521800538⟩, ⟨210, 0, 3096421, 3400000, 0, 0⟩]),
  (11, [⟨273, 5, 1418303, 1849122, 85181874864, 77349544496⟩, ⟨265, 4, 1849123, 2149102, 203786408553, 197793312847⟩, ⟨274, 4, 2149103, 2534083, 181238364524, 175105176410⟩, ⟨284, 4, 2534084, 3038577, 59234382059, 53276477309⟩, ⟨253, 2, 3038578, 3400000, 602951217618, 599546262738⟩]),
  (12, [⟨277, 5, 1549374, 1994628, 36905885496, 29156391077⟩, ⟨270, 4, 1994629, 2399018, 167994399698, 162001643349⟩, ⟨281, 4, 2399019, 2884008, 100750373278, 94722553688⟩, ⟨292, 4, 2884009, 3345458, 0, 0⟩, ⟨217, 0, 3345459, 3400000, 1205280000000, 1204180483320⟩]),
  (13, [⟨280, 5, 1680445, 2066302, 0, 0⟩, ⟨273, 4, 2066303, 2496912, 176670373278, 170573295668⟩, ⟨283, 4, 2496913, 2935907, 106754355799, 100657278189⟩, ⟨293, 4, 2935908, 3370165, 0, 0⟩, ⟨256, 2, 3370166, 3400000, 550839222086, 547498110110⟩]),
  (14, [⟨266, 4, 1811516, 2174686, 205294399698, 199267616424⟩, ⟨276, 4, 2174687, 2659199, 134738382059, 128711598785⟩, ⟨287, 4, 2659200, 3109383, 67874355799, 61812746469⟩, ⟨273, 3, 3109384, 3400000, 253382823084, 248857107046⟩]),
  (15, [⟨274, 4, 1942587, 2406807, 226278329809, 219977378920⟩, ⟨283, 4, 2406808, 2930194, 105038355799, 98942843610⟩, ⟨293, 4, 2930195, 3362238, 0, 0⟩, ⟨273, 3, 3362239, 3400000, 209498843207, 205086589175⟩]),
  (16, [⟨280, 4, 2073658, 2644033, 192674312650, 186341403819⟩, ⟨288, 4, 2644034, 3127124, 69234347104, 63139769059⟩, ⟨295, 4, 3127125, 3400000, 0, 0⟩]),
  (17, [⟨285, 4, 2204729, 2841046, 156402304125, 150071376701⟩, ⟨292, 4, 2841047, 3292587, 30354347104, 24295237339⟩, ⟨274, 3, 3292588, 3400000, 213682836487, 209242244321⟩]),
  (18, [⟨289, 4, 2335800, 3018070, 117522304125, 111226844981⟩, ⟨296, 4, 3018071, 3400000, 0, 0⟩]),
  (19, [⟨289, 4, 2466871, 3014731, 115178304125, 108884983295⟩, ⟨296, 4, 3014732, 3400000, 0, 0⟩]),
  (20, [⟨292, 4, 2597942, 3176608, 73862312650, 67637790066⟩, ⟨296, 4, 3176609, 3400000, 0, 0⟩]),
  (21, [⟨296, 4, 2729013, 3328218, 34982312650, 28793258346⟩, ⟨275, 3, 3328219, 3400000, 217442829779, 212974330061⟩]),
  (22, [⟨296, 4, 2860084, 3322632, 32638312650, 26451396660⟩, ⟨275, 3, 3322633, 3400000, 217226829779, 212758527107⟩]),
  (23, [⟨298, 4, 2991155, 3400000, 0, 0⟩]),
  (24, [⟨297, 4, 3122226, 3382884, 0, 0⟩, ⟨275, 3, 3382885, 3400000, 216634829779, 212167067159⟩])
]

def lookupGroup (r h : ℕ) : List (ℕ × List AQInterval) :=
  match r, h with
  | 2, 1 => group0
  | 3, 1 => group1
  | 4, 1 => group2
  | 4, 2 => group3
  | 5, 1 => group4
  | 5, 2 => group5
  | 6, 1 => group6
  | 6, 2 => group7
  | 6, 3 => group8
  | 7, 1 => group9
  | 7, 2 => group10
  | 7, 3 => group11
  | _, _ => []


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

def yB_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 2261)) (.node (.leaf 4559) (.leaf 6912))) (.node (.node (.leaf 11504) (.leaf 16185)) (.node (.leaf 20956) (.leaf 27958)))) (.node (.node (.node (.leaf 35082) (.leaf 42344)) (.node (.leaf 51811) (.leaf 61445))) (.node (.node (.leaf 71248) (.leaf 83241)) (.node (.leaf 95430) (.leaf 107829))))) (.node (.node (.node (.node (.leaf 122388) (.leaf 137181)) (.node (.leaf 152211) (.leaf 169379))) (.node (.node (.leaf 186806) (.leaf 204504)) (.node (.leaf 224306) (.leaf 244398)))) (.node (.node (.node (.leaf 264784) (.leaf 287245)) (.node (.leaf 310017) (.leaf 333110))) (.node (.node (.leaf 358240) (.leaf 383705)) (.node (.leaf 409510) (.leaf 437316)))))) (.node (.node (.node (.node (.node (.leaf 465474) (.leaf 493992)) (.node (.leaf 524469) (.leaf 555315))) (.node (.node (.leaf 586536) (.leaf 619673)) (.node (.leaf 653192) (.leaf 687099)))) (.node (.node (.node (.leaf 722877) (.leaf 759048)) (.node (.leaf 795620) (.leaf 834016))) (.node (.node (.leaf 872817) (.leaf 912029)) (.node (.leaf 953020) (.leaf 994424))))) (.node (.node (.node (.node (.leaf 1036252) (.leaf 1079809)) (.node (.leaf 1123791) (.leaf 1168204))) (.node (.node (.leaf 1214301) (.leaf 1260828)) (.node (.leaf 1307799) (.leaf 1356401)))) (.node (.node (.node (.leaf 1405445) (.leaf 1454937)) (.node (.leaf 1506015) (.leaf 1557537))) (.node (.node (.leaf 1609520) (.leaf 1663033)) (.node (.leaf 1717002) (.leaf 1771433))))))) (.node (.node (.node (.node (.node (.node (.leaf 1827349) (.leaf 1883720)) (.node (.leaf 1940566) (.leaf 1998838))) (.node (.node (.leaf 2057577) (.leaf 2116789)) (.node (.leaf 2177382) (.leaf 2238438)))) (.node (.node (.node (.leaf 2299980) (.leaf 2362841)) (.node (.leaf 2426177) (.leaf 2489994))) (.node (.node (.leaf 2555085) (.leaf 2620644)) (.node (.leaf 2686697) (.leaf 2753960))))) (.node (.node (.node (.node (.leaf 2821703) (.leaf 2889934)) (.node (.leaf 2959330) (.leaf 3029199))) (.node (.node (.leaf 3099569) (.leaf 3171040)) (.node (.leaf 3242996) (.leaf 3315447)))) (.node (.node (.node (.leaf 3388954) (.leaf 3462939)) (.node (.leaf 3537432) (.leaf 3612917))) (.node (.node (.leaf 3688892) (.leaf 3765369)) (.node (.leaf 3842793) (.leaf 3920700)))))) (.node (.node (.node (.node (.node (.leaf 3999122) (.leaf 4078427)) (.node (.leaf 4158227) (.leaf 4238536))) (.node (.node (.leaf 4319683) (.leaf 4401318)) (.node (.leaf 4483475) (.leaf 4566406)))) (.node (.node (.node (.leaf 4649837) (.leaf 4733784)) (.node (.leaf 4818460) (.leaf 4903629))) (.node (.node (.leaf 4989327) (.leaf 5075690)) (.node (.leaf 5162558) (.leaf 5249949))))) (.node (.node (.node (.node (.leaf 5337960) (.leaf 5426469)) (.node (.leaf 5515514) (.leaf 5605115))) (.node (.node (.leaf 5695226) (.leaf 5785867)) (.node (.leaf 5877019) (.leaf 5968675)))) (.node (.node (.node (.leaf 6060816) (.leaf 6153463)) (.node (.leaf 6246569) (.leaf 6340155))) (.node (.node (.leaf 6434203) (.leaf 6528705)) (.node (.leaf 6623643) (.leaf 6719039)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 6814845) (.leaf 6911083)) (.node (.leaf 7007736) (.leaf 7104795))) (.node (.node (.leaf 7202243) (.leaf 7300103)) (.node (.leaf 7398326) (.leaf 7496935)))) (.node (.node (.node (.leaf 7595914) (.leaf 7695253)) (.node (.leaf 7794936) (.leaf 7894987))) (.node (.node (.leaf 7995356) (.leaf 8096067)) (.node (.leaf 8197105) (.leaf 8298459))))) (.node (.node (.node (.node (.leaf 8400114) (.leaf 8502095)) (.node (.leaf 8604351) (.leaf 8706907))) (.node (.node (.leaf 8809749) (.leaf 8912865)) (.node (.leaf 9016241) (.leaf 9119903)))) (.node (.node (.node (.leaf 9223799) (.leaf 9327955)) (.node (.leaf 9432358) (.leaf 9536995))) (.node (.node (.leaf 9641854) (.leaf 9746923)) (.node (.leaf 9852190) (.leaf 9957644)))))) (.node (.node (.node (.node (.node (.leaf 10063274) (.leaf 10169069)) (.node (.leaf 10275019) (.leaf 10381114))) (.node (.node (.leaf 10487344) (.leaf 10593700)) (.node (.leaf 10700173) (.leaf 10806754)))) (.node (.node (.node (.leaf 10913435) (.leaf 11020208)) (.node (.leaf 11127065) (.leaf 11233999))) (.node (.node (.leaf 11341003) (.leaf 11448070)) (.node (.leaf 11555194) (.leaf 11662369))))) (.node (.node (.node (.node (.leaf 11769589) (.leaf 11876849)) (.node (.leaf 11984144) (.leaf 12091469))) (.node (.node (.leaf 12198820) (.leaf 12306193)) (.node (.leaf 12413584) (.leaf 12520990)))) (.node (.node (.node (.leaf 12628408) (.leaf 12735835)) (.node (.leaf 12843269) (.leaf 12950708))) (.node (.node (.leaf 13058150) (.leaf 13165594)) (.node (.leaf 13273039) (.leaf 13380484))))))) (.node (.node (.node (.node (.node (.node (.leaf 13487929) (.leaf 13595374)) (.node (.leaf 13702819) (.leaf 13810264))) (.node (.node (.leaf 13917709) (.leaf 14025154)) (.node (.leaf 14132599) (.leaf 14240044)))) (.node (.node (.node (.leaf 14347489) (.leaf 14454934)) (.node (.leaf 14562379) (.leaf 14669824))) (.node (.node (.leaf 14777269) (.leaf 14884714)) (.node (.leaf 14992159) (.leaf 15099604))))) (.node (.node (.node (.node (.leaf 15207049) (.leaf 15314494)) (.node (.leaf 15421939) (.leaf 15529384))) (.node (.node (.leaf 15636829) (.leaf 15744274)) (.node (.leaf 15851719) (.leaf 15959164)))) (.node (.node (.node (.leaf 16066609) (.leaf 16174054)) (.node (.leaf 16281499) (.leaf 16388944))) (.node (.node (.leaf 16496389) (.leaf 16603834)) (.node (.leaf 16711279) (.leaf 16818724)))))) (.node (.node (.node (.node (.node (.leaf 16926169) (.leaf 17033614)) (.node (.leaf 17141059) (.leaf 17248504))) (.node (.node (.leaf 17355949) (.leaf 17463394)) (.node (.leaf 17570839) (.leaf 17678284)))) (.node (.node (.node (.leaf 17785729) (.leaf 17893174)) (.node (.leaf 18000619) (.leaf 18108064))) (.node (.node (.leaf 18215509) (.leaf 18322954)) (.node (.leaf 18430399) (.leaf 18537844))))) (.node (.node (.node (.node (.leaf 18645289) (.leaf 18752734)) (.node (.leaf 18860179) (.leaf 18967624))) (.node (.node (.leaf 19075069) (.leaf 19182514)) (.node (.leaf 19289959) (.leaf 19397404)))) (.node (.node (.node (.leaf 19504849) (.leaf 19612294)) (.node (.leaf 19719739) (.leaf 19827184))) (.node (.node (.leaf 19934629) (.leaf 20042074)) (.node (.leaf 20149519) (.leaf 20256964))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20364409) (.leaf 20471854)) (.node (.leaf 20579299) (.leaf 20686744))) (.node (.node (.leaf 20794189) (.leaf 20901634)) (.node (.leaf 21009079) (.leaf 21116524)))) (.node (.node (.node (.leaf 21223969) (.leaf 21331414)) (.node (.leaf 21438859) (.leaf 21546304))) (.node (.node (.leaf 21653749) (.leaf 21761194)) (.node (.leaf 21868639) (.leaf 21976084))))) (.node (.node (.node (.node (.leaf 22083529) (.leaf 22190974)) (.node (.leaf 22298419) (.leaf 22405864))) (.node (.node (.leaf 22513309) (.leaf 22620754)) (.node (.leaf 22728199) (.leaf 22835644)))) (.node (.node (.node (.leaf 22943089) (.leaf 23050534)) (.node (.leaf 23157979) (.leaf 23265424))) (.node (.node (.leaf 23372869) (.leaf 23480314)) (.node (.leaf 23587759) (.leaf 23695204)))))) (.node (.node (.node (.node (.node (.leaf 23802649) (.leaf 23910094)) (.node (.leaf 24017539) (.leaf 24124984))) (.node (.node (.leaf 24232429) (.leaf 24339874)) (.node (.leaf 24447319) (.leaf 24554764)))) (.node (.node (.node (.leaf 24662209) (.leaf 24769654)) (.node (.leaf 24877099) (.leaf 24984544))) (.node (.node (.leaf 25091989) (.leaf 25199434)) (.node (.leaf 25306879) (.leaf 25414324))))) (.node (.node (.node (.node (.leaf 25521769) (.leaf 25629214)) (.node (.leaf 25736659) (.leaf 25844104))) (.node (.node (.leaf 25951549) (.leaf 26058994)) (.node (.leaf 26166439) (.leaf 26273884)))) (.node (.node (.node (.leaf 26381329) (.leaf 26488774)) (.node (.leaf 26596219) (.leaf 26703664))) (.node (.node (.leaf 26811109) (.leaf 26918554)) (.node (.leaf 27025999) (.leaf 27133444))))))) (.node (.node (.node (.node (.node (.node (.leaf 27240889) (.leaf 27348334)) (.node (.leaf 27455779) (.leaf 27563224))) (.node (.node (.leaf 27670669) (.leaf 27778114)) (.node (.leaf 27885559) (.leaf 27993004)))) (.node (.node (.node (.leaf 28100449) (.leaf 28207894)) (.node (.leaf 28315339) (.leaf 28422784))) (.node (.node (.leaf 28530229) (.leaf 28637674)) (.node (.leaf 28745119) (.leaf 28852564))))) (.node (.node (.node (.node (.leaf 28960009) (.leaf 29067454)) (.node (.leaf 29174899) (.leaf 29282344))) (.node (.node (.leaf 29389789) (.leaf 29497234)) (.node (.leaf 29604679) (.leaf 29712124)))) (.node (.node (.node (.leaf 29819569) (.leaf 29927014)) (.node (.leaf 30034459) (.leaf 30141904))) (.node (.node (.leaf 30249349) (.leaf 30356794)) (.node (.leaf 30464239) (.leaf 30571684)))))) (.node (.node (.node (.node (.node (.leaf 30679129) (.leaf 30786574)) (.node (.leaf 30894019) (.leaf 31001464))) (.node (.node (.leaf 31108909) (.leaf 31216354)) (.node (.leaf 31323799) (.leaf 31431244)))) (.node (.node (.node (.leaf 31538689) (.leaf 31646134)) (.node (.leaf 31753579) (.leaf 31861024))) (.node (.node (.leaf 31968469) (.leaf 32075914)) (.node (.leaf 32183359) (.leaf 32290804))))) (.node (.node (.node (.node (.leaf 32398249) (.leaf 32505694)) (.node (.leaf 32613139) (.leaf 32720584))) (.node (.node (.leaf 32828029) (.leaf 32935474)) (.node (.leaf 33042919) (.leaf 33150364)))) (.node (.node (.node (.leaf 33257809) (.leaf 33365254)) (.node (.leaf 33472699) (.leaf 33580144))) (.node (.node (.leaf 33687589) (.leaf 33795034)) (.node (.leaf 33902479) (.leaf 34009924)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 34117369) (.leaf 34224814)) (.node (.leaf 34332259) (.leaf 34439704))) (.node (.node (.leaf 34547149) (.leaf 34654594)) (.node (.leaf 34762039) (.leaf 34869484)))) (.node (.node (.node (.leaf 34976929) (.leaf 35084374)) (.node (.leaf 35191819) (.leaf 35299264))) (.node (.node (.leaf 35406709) (.leaf 35514154)) (.node (.leaf 35621599) (.leaf 35729044))))) (.node (.node (.node (.node (.leaf 35836489) (.leaf 35943934)) (.node (.leaf 36051379) (.leaf 36158824))) (.node (.node (.leaf 36266269) (.leaf 36373714)) (.node (.leaf 36481159) (.leaf 36588604)))) (.node (.node (.node (.leaf 36696049) (.leaf 36803494)) (.node (.leaf 36910939) (.leaf 37018384))) (.node (.node (.leaf 37125829) (.leaf 37233274)) (.node (.leaf 37340719) (.leaf 37448164)))))) (.node (.node (.node (.node (.node (.leaf 37555609) (.leaf 37663054)) (.node (.leaf 37770499) (.leaf 37877944))) (.node (.node (.leaf 37985389) (.leaf 38092834)) (.node (.leaf 38200279) (.leaf 38307724)))) (.node (.node (.node (.leaf 38415169) (.leaf 38522614)) (.node (.leaf 38630059) (.leaf 38737504))) (.node (.node (.leaf 38844949) (.leaf 38952394)) (.node (.leaf 39059839) (.leaf 39167284))))) (.node (.node (.node (.node (.leaf 39274729) (.leaf 39382174)) (.node (.leaf 39489619) (.leaf 39597064))) (.node (.node (.leaf 39704509) (.leaf 39811954)) (.node (.leaf 39919399) (.leaf 40026844)))) (.node (.node (.node (.leaf 40134289) (.leaf 40241734)) (.node (.leaf 40349179) (.leaf 40456624))) (.node (.node (.leaf 40564069) (.leaf 40671514)) (.node (.leaf 40778959) (.leaf 40886404))))))) (.node (.node (.node (.node (.node (.node (.leaf 40993849) (.leaf 41101294)) (.node (.leaf 41208739) (.leaf 41316184))) (.node (.node (.leaf 41423629) (.leaf 41531074)) (.node (.leaf 41638519) (.leaf 41745964)))) (.node (.node (.node (.leaf 41853409) (.leaf 41960854)) (.node (.leaf 42068299) (.leaf 42175744))) (.node (.node (.leaf 42283189) (.leaf 42390634)) (.node (.leaf 42498079) (.leaf 42605524))))) (.node (.node (.node (.node (.leaf 42712969) (.leaf 42820414)) (.node (.leaf 42927859) (.leaf 43035304))) (.node (.node (.leaf 43142749) (.leaf 43250194)) (.node (.leaf 43357639) (.leaf 43465084)))) (.node (.node (.node (.leaf 43572529) (.leaf 43679974)) (.node (.leaf 43787419) (.leaf 43894864))) (.node (.node (.leaf 44002309) (.leaf 44109754)) (.node (.leaf 44217199) (.leaf 44324644)))))) (.node (.node (.node (.node (.node (.leaf 44432089) (.leaf 44539534)) (.node (.leaf 44646979) (.leaf 44754424))) (.node (.node (.leaf 44861869) (.leaf 44969314)) (.node (.leaf 45076759) (.leaf 45184204)))) (.node (.node (.node (.leaf 45291649) (.leaf 45399094)) (.node (.leaf 45506539) (.leaf 45613984))) (.node (.node (.leaf 45721429) (.leaf 45828874)) (.node (.leaf 45936319) (.leaf 46043764))))) (.node (.node (.node (.node (.leaf 46151209) (.leaf 46258654)) (.node (.leaf 46366099) (.leaf 46473544))) (.node (.node (.leaf 46580989) (.leaf 46688434)) (.node (.leaf 46795879) (.leaf 46903324)))) (.node (.node (.node (.leaf 47010769) (.leaf 47118214)) (.node (.leaf 47225659) (.leaf 47333104))) (.node (.node (.leaf 47440549) (.leaf 47547994)) (.node (.leaf 47655439) (.leaf 47762884))))))))))
def yT_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45149) (.leaf 49557)) (.node (.leaf 54277) (.leaf 59324))) (.node (.node (.leaf 64710) (.leaf 70450)) (.node (.leaf 76556) (.leaf 83044))))) (.node (.node (.node (.node (.leaf 89925) (.leaf 97216)) (.node (.leaf 104928) (.leaf 113078))) (.node (.node (.leaf 121677) (.leaf 130743)) (.node (.leaf 140286) (.leaf 150325)))) (.node (.node (.node (.leaf 160870) (.leaf 171940)) (.node (.leaf 183545) (.leaf 195705))) (.node (.node (.leaf 208429) (.leaf 221738)) (.node (.leaf 235641) (.leaf 250159))))))) (.node (.node (.node (.node (.node (.node (.leaf 265301) (.leaf 281089)) (.node (.leaf 297531) (.leaf 314650))) (.node (.node (.leaf 332454) (.leaf 350966)) (.node (.leaf 370194) (.leaf 390162)))) (.node (.node (.node (.leaf 410877) (.leaf 432364)) (.node (.leaf 454630) (.leaf 477700))) (.node (.node (.leaf 501581) (.leaf 526299)) (.node (.leaf 551860) (.leaf 578290))))) (.node (.node (.node (.node (.leaf 605596) (.leaf 633803)) (.node (.leaf 662918) (.leaf 692967))) (.node (.node (.leaf 723956) (.leaf 755911)) (.node (.leaf 788839) (.leaf 822765)))) (.node (.node (.node (.leaf 857696) (.leaf 893658)) (.node (.leaf 930657) (.leaf 968719))) (.node (.node (.leaf 1007851) (.leaf 1048078)) (.node (.leaf 1089407) (.leaf 1131864)))))) (.node (.node (.node (.node (.node (.leaf 1175455) (.leaf 1220206)) (.node (.leaf 1266124) (.leaf 1313234))) (.node (.node (.leaf 1361543) (.leaf 1411077)) (.node (.leaf 1461842) (.leaf 1513864)))) (.node (.node (.node (.leaf 1567150) (.leaf 1621725)) (.node (.leaf 1677596) (.leaf 1734789))) (.node (.node (.leaf 1793310) (.leaf 1853185)) (.node (.leaf 1914421) (.leaf 1977043))))) (.node (.node (.node (.node (.leaf 2041058) (.leaf 2106492)) (.node (.leaf 2173351) (.leaf 2241661))) (.node (.node (.leaf 2311429) (.leaf 2382680)) (.node (.leaf 2455421) (.leaf 2529677)))) (.node (.node (.node (.leaf 2605455) (.leaf 2682779)) (.node (.leaf 2761657) (.leaf 2842112))) (.node (.node (.leaf 2924152) (.leaf 3007800)) (.node (.leaf 3093064) (.leaf 3179966)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3268515) (.leaf 3358732)) (.node (.leaf 3450626) (.leaf 3544218))) (.node (.node (.leaf 3639517) (.leaf 3736543)) (.node (.leaf 3835306) (.leaf 3935825)))) (.node (.node (.node (.leaf 4038110) (.leaf 4142180)) (.node (.leaf 4248045) (.leaf 4355723))) (.node (.node (.leaf 4465225) (.leaf 4576568)) (.node (.leaf 4689763) (.leaf 4804827))))) (.node (.node (.node (.node (.leaf 4921771) (.leaf 5040611)) (.node (.leaf 5161359) (.leaf 5284030))) (.node (.node (.leaf 5408636) (.leaf 5535192)) (.node (.leaf 5663710) (.leaf 5794204)))) (.node (.node (.node (.leaf 5926687) (.leaf 6061172)) (.node (.leaf 6197672) (.leaf 6336200))) (.node (.node (.leaf 6476768) (.leaf 6619388)) (.node (.leaf 6764072) (.leaf 6910831)))))) (.node (.node (.node (.node (.node (.leaf 7059676) (.leaf 7210618)) (.node (.leaf 7363667) (.leaf 7518833))) (.node (.node (.leaf 7676126) (.leaf 7835555)) (.node (.leaf 7997129) (.leaf 8160857)))) (.node (.node (.node (.leaf 8326747) (.leaf 8494807)) (.node (.leaf 8665045) (.leaf 8837468))) (.node (.node (.leaf 9012083) (.leaf 9188897)) (.node (.leaf 9367916) (.leaf 9549146))))) (.node (.node (.node (.node (.leaf 9732593) (.leaf 9918262)) (.node (.leaf 10106158) (.leaf 10296286))) (.node (.node (.leaf 10488650) (.leaf 10683254)) (.node (.leaf 10880102) (.leaf 11079197)))) (.node (.node (.node (.leaf 11280542) (.leaf 11484140)) (.node (.leaf 11689993) (.leaf 11898103))) (.node (.node (.leaf 12108472) (.leaf 12321101)) (.node (.leaf 12535991) (.leaf 12753143))))))) (.node (.node (.node (.node (.node (.node (.leaf 12972557) (.leaf 13194233)) (.node (.leaf 13418171) (.leaf 13644371))) (.node (.node (.leaf 13872833) (.leaf 14103557)) (.node (.leaf 14336543) (.leaf 14571791)))) (.node (.node (.node (.leaf 14809301) (.leaf 15049073)) (.node (.leaf 15291107) (.leaf 15535403))) (.node (.node (.leaf 15781961) (.leaf 16030781)) (.node (.leaf 16281863) (.leaf 16535207))))) (.node (.node (.node (.node (.leaf 16790813) (.leaf 17048681)) (.node (.leaf 17308811) (.leaf 17571203))) (.node (.node (.leaf 17835857) (.leaf 18102773)) (.node (.leaf 18371951) (.leaf 18643391)))) (.node (.node (.node (.leaf 18917093) (.leaf 19193057)) (.node (.leaf 19471283) (.leaf 19751771))) (.node (.node (.leaf 20034521) (.leaf 20319533)) (.node (.leaf 20606807) (.leaf 20896343)))))) (.node (.node (.node (.node (.node (.leaf 21188141) (.leaf 21482201)) (.node (.leaf 21778523) (.leaf 22077107))) (.node (.node (.leaf 22377953) (.leaf 22681061)) (.node (.leaf 22986431) (.leaf 23294063)))) (.node (.node (.node (.leaf 23603957) (.leaf 23916113)) (.node (.leaf 24230531) (.leaf 24547211))) (.node (.node (.leaf 24866153) (.leaf 25187357)) (.node (.leaf 25510823) (.leaf 25836551))))) (.node (.node (.node (.node (.leaf 26164541) (.leaf 26494793)) (.node (.leaf 26827307) (.leaf 27162083))) (.node (.node (.leaf 27499121) (.leaf 27838421)) (.node (.leaf 28179983) (.leaf 28523807)))) (.node (.node (.node (.leaf 28869893) (.leaf 29218241)) (.node (.leaf 29568851) (.leaf 29921723))) (.node (.node (.leaf 30276857) (.leaf 30634253)) (.node (.leaf 30993911) (.leaf 31355831))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 31720013) (.leaf 32086457)) (.node (.leaf 32455163) (.leaf 32826131))) (.node (.node (.leaf 33199361) (.leaf 33574853)) (.node (.leaf 33952607) (.leaf 34332623)))) (.node (.node (.node (.leaf 34714901) (.leaf 35099441)) (.node (.leaf 35486243) (.leaf 35875307))) (.node (.node (.leaf 36266633) (.leaf 36660221)) (.node (.leaf 37056071) (.leaf 37454183))))) (.node (.node (.node (.node (.leaf 37854557) (.leaf 38257193)) (.node (.leaf 38662091) (.leaf 39069251))) (.node (.node (.leaf 39478673) (.leaf 39890357)) (.node (.leaf 40304303) (.leaf 40720511)))) (.node (.node (.node (.leaf 41138981) (.leaf 41559713)) (.node (.leaf 41982707) (.leaf 42407963))) (.node (.node (.leaf 42835481) (.leaf 43265261)) (.node (.leaf 43697303) (.leaf 44131607)))))) (.node (.node (.node (.node (.node (.leaf 44568173) (.leaf 45007001)) (.node (.leaf 45448091) (.leaf 45891443))) (.node (.node (.leaf 46337057) (.leaf 46784933)) (.node (.leaf 47235071) (.leaf 47687471)))) (.node (.node (.node (.leaf 48142133) (.leaf 48599057)) (.node (.leaf 49058243) (.leaf 49519691))) (.node (.node (.leaf 49983401) (.leaf 50449373)) (.node (.leaf 50917607) (.leaf 51388103))))) (.node (.node (.node (.node (.leaf 51860861) (.leaf 52335881)) (.node (.leaf 52813163) (.leaf 53292707))) (.node (.node (.leaf 53774513) (.leaf 54258581)) (.node (.leaf 54744911) (.leaf 55233503)))) (.node (.node (.node (.leaf 55724357) (.leaf 56217473)) (.node (.leaf 56712851) (.leaf 57210491))) (.node (.node (.leaf 57710393) (.leaf 58212557)) (.node (.leaf 58716983) (.leaf 59223671))))))) (.node (.node (.node (.node (.node (.node (.leaf 59732621) (.leaf 60243833)) (.node (.leaf 60757307) (.leaf 61273043))) (.node (.node (.leaf 61791041) (.leaf 62311301)) (.node (.leaf 62833823) (.leaf 63358607)))) (.node (.node (.node (.leaf 63885653) (.leaf 64414961)) (.node (.leaf 64946531) (.leaf 65480363))) (.node (.node (.leaf 66016457) (.leaf 66554813)) (.node (.leaf 67095431) (.leaf 67638311))))) (.node (.node (.node (.node (.leaf 68183453) (.leaf 68730857)) (.node (.leaf 69280523) (.leaf 69832451))) (.node (.node (.leaf 70386641) (.leaf 70943093)) (.node (.leaf 71501807) (.leaf 72062783)))) (.node (.node (.node (.leaf 72626021) (.leaf 73191521)) (.node (.leaf 73759283) (.leaf 74329307))) (.node (.node (.leaf 74901593) (.leaf 75476141)) (.node (.leaf 76052951) (.leaf 76632023)))))) (.node (.node (.node (.node (.node (.leaf 77213357) (.leaf 77796953)) (.node (.leaf 78382811) (.leaf 78970931))) (.node (.node (.leaf 79561313) (.leaf 80153957)) (.node (.leaf 80748863) (.leaf 81346031)))) (.node (.node (.node (.leaf 81945461) (.leaf 82547153)) (.node (.leaf 83151107) (.leaf 83757323))) (.node (.node (.leaf 84365801) (.leaf 84976541)) (.node (.leaf 85589543) (.leaf 86204807))))) (.node (.node (.node (.node (.leaf 86822333) (.leaf 87442121)) (.node (.leaf 88064171) (.leaf 88688483))) (.node (.node (.leaf 89315057) (.leaf 89943893)) (.node (.leaf 90574991) (.leaf 91208351)))) (.node (.node (.node (.leaf 91843973) (.leaf 92481857)) (.node (.leaf 93122003) (.leaf 93764411))) (.node (.node (.leaf 94409081) (.leaf 95056013)) (.node (.leaf 95705207) (.leaf 96356663)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 97010381) (.leaf 97666361)) (.node (.leaf 98324603) (.leaf 98985107))) (.node (.node (.leaf 99647873) (.leaf 100312901)) (.node (.leaf 100980191) (.leaf 101649743)))) (.node (.node (.node (.leaf 102321557) (.leaf 102995633)) (.node (.leaf 103671971) (.leaf 104350571))) (.node (.node (.leaf 105031433) (.leaf 105714557)) (.node (.leaf 106399943) (.leaf 107087591))))) (.node (.node (.node (.node (.leaf 107777501) (.leaf 108469673)) (.node (.leaf 109164107) (.leaf 109860803))) (.node (.node (.leaf 110559761) (.leaf 111260981)) (.node (.leaf 111964463) (.leaf 112670207)))) (.node (.node (.node (.leaf 113378213) (.leaf 114088481)) (.node (.leaf 114801011) (.leaf 115515803))) (.node (.node (.leaf 116232857) (.leaf 116952173)) (.node (.leaf 117673751) (.leaf 118397591)))))) (.node (.node (.node (.node (.node (.leaf 119123693) (.leaf 119852057)) (.node (.leaf 120582683) (.leaf 121315571))) (.node (.node (.leaf 122050721) (.leaf 122788133)) (.node (.leaf 123527807) (.leaf 124269743)))) (.node (.node (.node (.leaf 125013941) (.leaf 125760401)) (.node (.leaf 126509123) (.leaf 127260107))) (.node (.node (.leaf 128013353) (.leaf 128768861)) (.node (.leaf 129526631) (.leaf 130286663))))) (.node (.node (.node (.node (.leaf 131048957) (.leaf 131813513)) (.node (.leaf 132580331) (.leaf 133349411))) (.node (.node (.leaf 134120753) (.leaf 134894357)) (.node (.leaf 135670223) (.leaf 136448351)))) (.node (.node (.node (.leaf 137228741) (.leaf 138011393)) (.node (.leaf 138796307) (.leaf 139583483))) (.node (.node (.leaf 140372921) (.leaf 141164621)) (.node (.leaf 141958583) (.leaf 142754807))))))) (.node (.node (.node (.node (.node (.node (.leaf 143553293) (.leaf 144354041)) (.node (.leaf 145157051) (.leaf 145962323))) (.node (.node (.leaf 146769857) (.leaf 147579653)) (.node (.leaf 148391711) (.leaf 149206031)))) (.node (.node (.node (.leaf 150022613) (.leaf 150841457)) (.node (.leaf 151662563) (.leaf 152485931))) (.node (.node (.leaf 153311561) (.leaf 154139453)) (.node (.leaf 154969607) (.leaf 155802023))))) (.node (.node (.node (.node (.leaf 156636701) (.leaf 157473641)) (.node (.leaf 158312843) (.leaf 159154307))) (.node (.node (.leaf 159998033) (.leaf 160844021)) (.node (.leaf 161692271) (.leaf 162542783)))) (.node (.node (.node (.leaf 163395557) (.leaf 164250593)) (.node (.leaf 165107891) (.leaf 165967451))) (.node (.node (.leaf 166829273) (.leaf 167693357)) (.node (.leaf 168559703) (.leaf 169428311)))))) (.node (.node (.node (.node (.node (.leaf 170299181) (.leaf 171172313)) (.node (.leaf 172047707) (.leaf 172925363))) (.node (.node (.leaf 173805281) (.leaf 174687461)) (.node (.leaf 175571903) (.leaf 176458607)))) (.node (.node (.node (.leaf 177347573) (.leaf 178238801)) (.node (.leaf 179132291) (.leaf 180028043))) (.node (.node (.leaf 180926057) (.leaf 181826333)) (.node (.leaf 182728871) (.leaf 183633671))))) (.node (.node (.node (.node (.leaf 184540733) (.leaf 185450057)) (.node (.leaf 186361643) (.leaf 187275491))) (.node (.node (.leaf 188191601) (.leaf 189109973)) (.node (.leaf 190030607) (.leaf 190953503)))) (.node (.node (.node (.leaf 191878661) (.leaf 192806081)) (.node (.leaf 193735763) (.leaf 194667707))) (.node (.node (.leaf 195601913) (.leaf 196538381)) (.node (.leaf 197477111) (.leaf 198418103))))))))))

theorem yTables_eq_lit : yTables = (yB_lit, yT_lit) := by decide +kernel
theorem yStats_eq_lit : yStats = (580203, 101220353, 35128834, 20957283347) := by decide +kernel

end Koala7000.Anchor25QMinorCert
