import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate for KoalaBear 70.00 Bits (`Anchor25QCert.lean`)

Verifies by `decide +kernel` the single-bank `(D=260, w=78, u=32, A=4000000)` supporting-line
certificate covering all 258 active residual profiles (`1 ≤ h ≤ 3`, `2*h ≤ r ≤ 7`, `r - h ≤ d ≤ 24`)
over `1 ≤ a ≤ 3000`, `1641 ≤ m ≤ 3215`, and `max(0, 131071*d - r - (d+r)*3215) ≤ λ ≤ 3350000`.

1. Balanced binary tree `IntTree` of depth 9 (512 leaves) implementing O(w²) difference-array
   rank tables `buildWUTables w u`, proved exactly equal to `triRank S D w w u` for all `S < 292`.
2. Twelve per-`(r, h)` group certificates (`group0_ok`..`group11_ok`) verifying all 258 profiles
   and 1,155 intervals in seconds.
3. Pure-`ℤ` bilinear/convex interpolation theorem `cert_covers_profile` eliminating all rationals.
-/

namespace Koala7000.Anchor25QCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

/-! ### 1. Exact Constants and Pure-`Nat` Support Stats -/

def D_BIG : ℕ := 260
def W_BIG : ℕ := 78
def U_BIG : ℕ := 32
def L_BIG : ℕ := 338
def A_BIG : ℕ := 4000000
def T7000 : ℕ := 179438
def n7000 : ℕ := 262144
def b7000 : ℕ := 131071
def p7000 : ℕ := 2130706433
def mLo : ℕ := 1641
def mHi : ℕ := 3215
def aMax : ℕ := 3000
def hMax : ℕ := 3350000
def SMAX : ℕ := 292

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

/-! #### Exact Equivalence Proof `rankFromTables = triRank` for `S < SMAX`, `w ≤ 78`, `w ≤ D` -/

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

/-- Master equivalence: for `w ≤ 78`, `w ≤ D`, and `S < SMAX`, `rankFromTables` equals `triRank`! -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hw : w ≤ 78) (hwD : w ≤ D) (hS : S < SMAX) :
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

/-- Precomputed big-bank `(260, 78, 32)` tables and stats. -/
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
  b7000 * d - (r + (d + r) * mHi)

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
  go (r - h) grp

def group0 : List (ℕ × List AQInterval) := [
  (1, [⟨209, 18, 121424, 189203, 92719500174, 79155002181⟩, ⟨213, 18, 189204, 241595, 0, 0⟩, ⟨217, 17, 241596, 309761, 28747967823, 16633912188⟩, ⟨222, 17, 309762, 355446, 34135838925, 21631178535⟩, ⟨223, 16, 355447, 380116, 90348023659, 78355235588⟩, ⟨225, 16, 380117, 412979, 0, 0⟩, ⟨226, 15, 412980, 463051, 32704511030, 22216567177⟩, ⟨231, 15, 463052, 519343, 41144396330, 30306139287⟩, ⟨216, 9, 519344, 586348, 385969837564, 379195309493⟩, ⟨223, 7, 586349, 1481119, 0, 0⟩, ⟨264, 7, 1481120, 2728853, 0, 0⟩, ⟨287, 7, 2728854, 3350000, 0, 0⟩]),
  (2, [⟨223, 16, 249280, 374252, 87000023659, 75009745751⟩, ⟨225, 16, 374253, 409692, 0, 0⟩, ⟨226, 15, 409693, 460376, 32224511030, 21736927057⟩, ⟨231, 15, 460377, 516874, 39860396330, 29023101966⟩, ⟨235, 15, 516875, 554008, 46624305710, 35510170657⟩, ⟨235, 14, 554009, 611422, 0, 0⟩, ⟨240, 14, 611423, 676121, 5172689889, 0⟩, ⟨245, 14, 676122, 730417, 15688583493, 5430713923⟩, ⟨222, 7, 730418, 1325672, 0, 0⟩, ⟨258, 7, 1325673, 2469802, 0, 0⟩, ⟨290, 7, 2469803, 3350000, 0, 0⟩]),
  (3, [⟨230, 15, 377136, 503517, 36972419160, 26205757244⟩, ⟨235, 15, 503518, 549942, 44008305710, 32896132003⟩, ⟨234, 14, 549943, 594509, 0, 0⟩, ⟨239, 14, 594510, 660761, 2632711334, 0⟩, ⟨244, 14, 660762, 718508, 11980604646, 1788952996⟩, ⟨243, 13, 718509, 763501, 0, 0⟩, ⟨242, 12, 763502, 820764, 46589217951, 38210920648⟩, ⟨246, 12, 820765, 878773, 56509144323, 47902599128⟩, ⟨219, 6, 878774, 1049602, 469722572058, 465087998431⟩, ⟨242, 6, 1049603, 2411253, 0, 0⟩, ⟨270, 6, 2411254, 3350000, 0, 0⟩]),
  (4, [⟨233, 14, 504992, 552313, 100808541408, 90360640203⟩, ⟨239, 14, 552314, 657802, 1892711334, 0⟩, ⟨245, 14, 657803, 724588, 11948583493, 1693517988⟩, ⟨243, 13, 724589, 759687, 0, 0⟩, ⟨241, 12, 759688, 800439, 44013236443, 35692328004⟩, ⟨245, 12, 800440, 862359, 53357162671, 44808006340⟩, ⟨249, 12, 862360, 913448, 63169089571, 54393349793⟩, ⟨252, 12, 913449, 961099, 0, 0⟩, ⟨250, 11, 961100, 1030153, 47709424383, 39949376928⟩, ⟨249, 10, 1030154, 1108588, 135761589725, 128431385941⟩, ⟨227, 5, 1108589, 2357836, 0, 0⟩, ⟨249, 5, 2357837, 3350000, 0, 0⟩]),
  (5, [⟨243, 13, 632848, 739049, 76720798110, 67060806181⟩, ⟨246, 13, 739050, 796055, 0, 0⟩, ⟨245, 12, 796056, 859062, 52617162671, 44068561155⟩, ⟨249, 12, 859063, 910075, 61701089571, 52926450426⟩, ⟨252, 12, 910076, 957849, 0, 0⟩, ⟨250, 11, 957850, 1026781, 47333424383, 39573658834⟩, ⟨255, 11, 1026782, 1098389, 60889340392, 52867522223⟩, ⟨252, 10, 1098390, 1170071, 49541696996, 42597842386⟩, ⟨257, 10, 1170072, 1258435, 64677620199, 57492103170⟩, ⟨227, 5, 1258436, 2214845, 0, 0⟩, ⟨252, 5, 2214846, 3350000, 0, 0⟩]),
  (6, [⟨246, 12, 760704, 869168, 53805144323, 45200626452⟩, ⟨251, 12, 869169, 925546, 64093053353, 55208003024⟩, ⟨247, 11, 925547, 970254, 39309475203, 31708134828⟩, ⟨251, 11, 970255, 1039122, 49393407504, 41581477349⟩, ⟨255, 11, 1039123, 1095309, 59649340392, 51628451913⟩, ⟨258, 11, 1095310, 1147921, 0, 0⟩, ⟨255, 10, 1147922, 1222214, 58129650826, 51040893533⟩, ⟨260, 10, 1222215, 1299243, 73165574554, 65836804292⟩, ⟨264, 10, 1299244, 1385028, 0, 0⟩, ⟨253, 8, 1385029, 1494102, 176662083903, 170783255166⟩, ⟨231, 4, 1494103, 3350000, 0, 0⟩]),
  (7, [⟨252, 12, 888560, 917678, 63349035341, 54410524838⟩, ⟨256, 12, 917679, 993744, 0, 0⟩, ⟨254, 11, 993745, 1079077, 55833357102, 47865442959⟩, ⟨257, 11, 1079078, 1128453, 0, 0⟩, ⟨254, 10, 1128454, 1201181, 54813666189, 47773468704⟩, ⟨258, 10, 1201182, 1267627, 66213604941, 58981177554⟩, ⟨262, 10, 1267628, 1346788, 0, 0⟩, ⟨259, 9, 1346789, 1440370, 84269865032, 77803913068⟩, ⟨264, 9, 1440371, 1556058, 12613920340, 6367561154⟩, ⟨242, 6, 1556059, 1704303, 300650581241, 296170309163⟩, ⟨233, 4, 1704304, 3350000, 0, 0⟩]),
  (8, [⟨258, 11, 1016416, 1108410, 62865290584, 54692616717⟩, ⟨261, 11, 1108411, 1181526, 0, 0⟩, ⟨258, 10, 1181527, 1264204, 65177604941, 57945954295⟩, ⟨262, 10, 1264205, 1343577, 0, 0⟩, ⟨267, 10, 1343578, 1428018, 0, 0⟩, ⟨263, 9, 1428019, 1499158, 96325810252, 89686534082⟩, ⟨267, 9, 1499159, 1607910, 22125878817, 15747860532⟩, ⟨273, 9, 1607911, 1694432, 41965796662, 35326520492⟩, ⟨257, 7, 1694433, 1824658, 159426350160, 154358948857⟩, ⟨236, 4, 1824659, 3350000, 0, 0⟩]),
  (9, [⟨260, 10, 1144272, 1288043, 68941574554, 61615971236⟩, ⟨264, 10, 1288044, 1374709, 0, 0⟩, ⟨269, 10, 1374710, 1454675, 3101589725, 0⟩, ⟨264, 9, 1454676, 1549954, 12241920340, 5995840061⟩, ⟨270, 9, 1549955, 1652506, 31117837564, 24609359780⟩, ⟨265, 8, 1652507, 1770928, 55894132917, 50252842974⟩, ⟨271, 8, 1770929, 1883425, 77290059585, 71412805323⟩, ⟨265, 7, 1883426, 2032702, 116242339435, 111175151061⟩, ⟨216, 3, 2032703, 3350000, 0, 0⟩]),
  (10, [⟨270, 10, 1272128, 1462857, 4173574554, 0⟩, ⟨265, 9, 1462858, 1565782, 14993906474, 8704178749⟩, ⟨271, 9, 1565783, 1663568, 33105823887, 26554838277⟩, ⟨265, 8, 1663569, 1767309, 55606132917, 49965058902⟩, ⟨271, 8, 1767310, 1880444, 76318059585, 70441534080⟩, ⟨276, 8, 1880445, 2013499, 13534096113, 7814190384⟩, ⟨270, 7, 2013500, 2169172, 61322360908, 56360746331⟩, ⟨221, 3, 2169173, 3350000, 0, 0⟩]),
  (11, [⟨264, 9, 1399984, 1493908, 94209796662, 87531350553⟩, ⟨269, 9, 1493909, 1631281, 26093851280, 19630274524⟩, ⟨263, 8, 1631282, 1716653, 48526157571, 42964329132⟩, ⟨268, 8, 1716654, 1825083, 65254096113, 59495413314⟩, ⟨273, 8, 1825084, 1953371, 2614132917, 0⟩, ⟨279, 8, 1953372, 2057046, 23326059585, 17489264832⟩, ⟨272, 7, 2057047, 2210769, 68774339435, 63742740194⟩, ⟨279, 7, 2210770, 2395452, 22034339435, 17037783509⟩, ⟨221, 3, 2395453, 3350000, 0, 0⟩]),
  (12, [⟨274, 9, 1527840, 1679705, 37833783120, 31156992459⟩, ⟨267, 8, 1679706, 1802210, 61226108354, 55507156307⟩, ⟨272, 8, 1802211, 1927751, 0, 0⟩, ⟨278, 8, 1927752, 2039535, 18898071726, 13101007725⟩, ⟨271, 7, 2039536, 2185721, 64570350160, 59574067143⟩, ⟨278, 7, 2185722, 2372568, 17830350160, 12869110458⟩, ⟨271, 6, 2372569, 2577971, 90382590445, 86087569596⟩, ⟨224, 3, 2577972, 3350000, 0, 0⟩]),
  (13, [⟨268, 8, 1655696, 1818271, 63454096113, 57696762864⟩, ⟨274, 8, 1818272, 1968864, 5014120623, 0⟩, ⟨280, 8, 1968865, 2062675, 24010047483, 18136446003⟩, ⟨272, 7, 2062676, 2204604, 67762339435, 62731498941⟩, ⟨278, 7, 2204605, 2369826, 17466350160, 12505383367⟩, ⟨270, 6, 2369827, 2539127, 86058599668, 81794480515⟩, ⟨261, 5, 2539128, 2762792, 169710836899, 166095455428⟩, ⟨211, 2, 2762793, 3350000, 0, 0⟩]),
  (14, [⟨274, 8, 1783552, 1894202, 78730023405, 72743185683⟩, ⟨279, 8, 1894203, 2046690, 19426059585, 13592188857⟩, ⟨272, 7, 2046691, 2201405, 67094339435, 62063999774⟩, ⟨278, 7, 2201406, 2366678, 17010350160, 12049725253⟩, ⟨270, 6, 2366679, 2535001, 85846599668, 81582639462⟩, ⟨277, 6, 2535002, 2758105, 48954590445, 44690630239⟩, ⟨252, 4, 2758106, 3126523, 274163060286, 271139303541⟩, ⟨209, 2, 3126524, 3350000, 0, 0⟩]),
  (15, [⟨281, 8, 1911408, 2061500, 23130035422, 17220922783⟩, ⟨273, 7, 2061501, 2218670, 69686328736, 64621959422⟩, ⟨279, 7, 2218671, 2383603, 19990339435, 14995315998⟩, ⟨271, 6, 2383604, 2558022, 89542590445, 85248199386⟩, ⟨278, 6, 2558023, 2779250, 52726581241, 48432190182⟩, ⟨286, 6, 2779251, 3005999, 20134562898, 15809597034⟩, ⟨219, 2, 3006000, 3350000, 501531542472, 499783392383⟩]),
  (16, [⟨275, 7, 2039264, 2252487, 74966307424, 69834064742⟩, ⟨281, 7, 2252488, 2417706, 25934318065, 20870749484⟩, ⟨272, 6, 2417707, 2579844, 92978581241, 88654011245⟩, ⟨279, 6, 2579845, 2799504, 56246572058, 51922002062⟩, ⟨287, 6, 2799505, 3022321, 23650553763, 19295555913⟩, ⟨277, 5, 3022322, 3282860, 125442790994, 121722930361⟩, ⟨217, 2, 3282861, 3350000, 0, 0⟩]),
  (17, [⟨281, 7, 2167120, 2414218, 24710318065, 19647667178⟩, ⟨272, 6, 2414219, 2576098, 92346581241, 88022485087⟩, ⟨279, 6, 2576099, 2796481, 55614572058, 51290475904⟩, ⟨287, 6, 2796482, 3019488, 22906553763, 18552113727⟩, ⟨276, 5, 3019489, 3252381, 120522798596, 116829425131⟩, ⟨259, 4, 3252382, 3350000, 162295091135, 159447723574⟩]),
  (18, [⟨285, 7, 2294976, 2461843, 34886275707, 29688963722⟩, ⟨274, 6, 2461844, 2619451, 98802562898, 94418615701⟩, ⟨281, 6, 2619452, 2836896, 62262553763, 57878606566⟩, ⟨288, 6, 2836897, 3034466, 25830544655, 21446597458⟩, ⟨277, 5, 3034467, 3271092, 124174790994, 120455881044⟩, ⟨261, 4, 3271093, 3350000, 171627078768, 168735625907⟩]),
  (19, [⟨274, 6, 2422832, 2615225, 97666562898, 93283467417⟩, ⟨281, 6, 2615226, 2833619, 61126553763, 56743458282⟩, ⟨288, 6, 2833620, 3031314, 24694544655, 20311449174⟩, ⟨276, 5, 3031315, 3244972, 119254798596, 115562375814⟩, ⟨277, 5, 3244973, 3350000, 10770867791, 7367296693⟩]),
  (20, [⟨282, 6, 2550688, 2850280, 63182544655, 58770592796⟩, ⟨289, 6, 2850281, 3044444, 26866535576, 22454583717⟩, ⟨277, 5, 3044445, 3264259, 122474790994, 118757155619⟩, ⟨277, 5, 3264260, 3350000, 10726867791, 7323329682⟩]),
  (21, [⟨286, 6, 2678544, 2888329, 73634508533, 69106390409⟩, ⟨291, 6, 2888330, 3100983, 0, 0⟩, ⟨278, 5, 3100984, 3350000, 70930821526, 67343396733⟩]),
  (22, [⟨291, 6, 2806400, 3058471, 29498517513, 25030421375⟩, ⟨277, 5, 3058472, 3324584, 66318829205, 62757891580⟩, ⟨277, 5, 3324585, 3350000, 10546867791, 7143464637⟩]),
  (23, [⟨274, 5, 2934256, 3178217, 107970813864, 104332639993⟩, ⟨279, 5, 3178218, 3350000, 73550813864, 69938446388⟩]),
  (24, [⟨279, 5, 3062112, 3350000, 72642813864, 69031127161⟩])
]

def group1 : List (ℕ × List AQInterval) := [
  (2, [⟨221, 12, 246064, 460174, 78036946411, 68820722510⟩, ⟨223, 11, 460175, 582092, 72589323733, 64508773148⟩, ⟨230, 11, 582093, 701711, 0, 0⟩, ⟨232, 10, 701712, 797395, 88261544360, 80830904066⟩, ⟨238, 10, 797396, 921373, 17501604941, 10305699376⟩, ⟨217, 4, 921374, 2740478, 0, 0⟩, ⟨232, 4, 2740479, 3350000, 0, 0⟩]),
  (3, [⟨227, 11, 373920, 627657, 76513257684, 68231684129⟩, ⟨234, 11, 627658, 753733, 3469323733, 0⟩, ⟨235, 10, 753734, 872675, 11625650826, 4571759907⟩, ⟨242, 10, 872676, 972042, 24901544360, 17518408226⟩, ⟨242, 9, 972043, 1107309, 44193851280, 37716704049⟩, ⟨221, 4, 1107310, 2845957, 0, 0⟩, ⟨234, 4, 2845958, 3350000, 0, 0⟩]),
  (4, [⟨229, 11, 501776, 640406, 76213225063, 67834046054⟩, ⟨238, 11, 640407, 793271, 7393257684, 0⟩, ⟨238, 10, 793272, 916996, 16425604941, 9230506107⟩, ⟨238, 9, 916997, 1032061, 35229906474, 28925006808⟩, ⟨245, 9, 1032062, 1151554, 50725810252, 44120722682⟩, ⟨244, 8, 1151555, 1296414, 82054096113, 76282817514⟩, ⟨226, 4, 1296415, 3012089, 0, 0⟩, ⟨238, 4, 3012090, 3350000, 0, 0⟩]),
  (5, [⟨236, 10, 629632, 825781, 89893484659, 82282577474⟩, ⟨242, 10, 825782, 967001, 22285544360, 14904369572⟩, ⟨242, 9, 967002, 1102176, 43341851280, 36865342836⟩, ⟨241, 8, 1102177, 1227625, 74122132917, 68467176531⟩, ⟨247, 8, 1227626, 1344189, 89758059585, 83871457440⟩, ⟨236, 6, 1344190, 1520307, 231578581241, 227150095895⟩, ⟨211, 3, 1520308, 3350000, 0, 0⟩]),
  (6, [⟨245, 10, 757488, 984720, 25073499490, 17555669269⟩, ⟨244, 9, 984721, 1131534, 46809823887, 40248563703⟩, ⟨242, 8, 1131535, 1246194, 76414120623, 70720576104⟩, ⟨248, 8, 1246195, 1356869, 91666047483, 85741720917⟩, ⟨253, 8, 1356870, 1491348, 32554083903, 26783300139⟩, ⟨250, 7, 1491349, 1647389, 81974350160, 76965018494⟩, ⟨213, 3, 1647390, 3350000, 0, 0⟩]),
  (7, [⟨239, 9, 885344, 990032, 108957769629, 102187194240⟩, ⟨247, 9, 990033, 1170017, 51453783120, 44766780864⟩, ⟨245, 8, 1170018, 1303047, 83350083903, 77541215838⟩, ⟨251, 8, 1303048, 1452095, 27050108354, 21356779763⟩, ⟨248, 7, 1452096, 1589259, 75990371677, 71050055998⟩, ⟨254, 7, 1589260, 1722087, 93874307424, 88727888469⟩, ⟨228, 4, 1722088, 2051201, 373859060286, 370760556465⟩, ⟨215, 3, 2051202, 3350000, 0, 0⟩]),
  (8, [⟨249, 9, 1013200, 1182988, 53001756192, 46232836251⟩, ⟨246, 8, 1182989, 1317606, 84958071726, 79111479240⟩, ⟨252, 8, 1317607, 1467902, 29086096113, 23354530272⟩, ⟨249, 7, 1467903, 1610752, 78730360908, 73755694683⟩, ⟨255, 7, 1610753, 1736950, 96298296816, 91118247075⟩, ⟨261, 7, 1736951, 1906071, 47794307424, 42682436949⟩, ⟨233, 4, 1906072, 2278295, 349239054149, 346140604310⟩, ⟨217, 3, 2278296, 3350000, 0, 0⟩]),
  (9, [⟨250, 8, 1141056, 1373340, 92494023405, 86496866124⟩, ⟨256, 8, 1373341, 1530288, 37726047483, 31842162432⟩, ⟨252, 7, 1530289, 1675707, 86962328736, 81885006741⟩, ⟨258, 7, 1675708, 1844537, 38418339435, 33409499605⟩, ⟨265, 7, 1844538, 2013415, 0, 0⟩, ⟨247, 5, 2013416, 2243882, 189694829205, 186041390424⟩, ⟨204, 2, 2243883, 3350000, 0, 0⟩]),
  (10, [⟨258, 8, 1268912, 1550795, 40654023405, 34695733164⟩, ⟨253, 7, 1550796, 1693004, 89134318065, 84023365284⟩, ⟨259, 7, 1693005, 1862337, 40882328736, 35839555221⟩, ⟨266, 7, 1862338, 2031066, 0, 0⟩, ⟨260, 6, 2031067, 2228682, 70142581241, 65835132536⟩, ⟨240, 4, 2228683, 2566973, 287459060286, 284425334865⟩, ⟨203, 2, 2566974, 3350000, 0, 0⟩]),
  (11, [⟨259, 8, 1396768, 1550688, 40654011435, 34659823164⟩, ⟨254, 7, 1550689, 1708198, 90934307424, 85790092734⟩, ⟨260, 7, 1708199, 1878568, 43054318065, 37977913764⟩, ⟨266, 7, 1878569, 2027264, 0, 0⟩, ⟨260, 6, 2027265, 2225134, 69930581241, 65623291483⟩, ⟨267, 6, 2225135, 2434702, 33198572058, 28891282300⟩, ⟨231, 3, 2434703, 3064111, 397151292909, 394732962288⟩, ⟨205, 2, 3064112, 3350000, 0, 0⟩]),
  (12, [⟨257, 7, 1524624, 1751414, 97062275707, 91818347266⟩, ⟨263, 7, 1751415, 1926273, 49998286243, 44821241500⟩, ⟨269, 7, 1926274, 2082434, 2422296816, 0⟩, ⟨262, 6, 2082435, 2268471, 76134562898, 71767611034⟩, ⟨269, 6, 2268472, 2474543, 39594553763, 35227601899⟩, ⟨261, 5, 2474544, 2697094, 135578798596, 131874136895⟩, ⟨214, 2, 2697095, 3350000, 0, 0⟩]),
  (13, [⟨265, 7, 1652480, 1946023, 53326265211, 48083650332⟩, ⟨270, 7, 1946024, 2094283, 3918286243, 0⟩, ⟨262, 6, 2094284, 2265256, 75606562898, 71240006902⟩, ⟨269, 6, 2265257, 2471404, 39066553763, 34699997767⟩, ⟨276, 6, 2471405, 2664118, 2634544655, 0⟩, ⟨267, 5, 2664119, 2909229, 104838790994, 101134378210⟩, ⟨214, 2, 2909230, 3350000, 0, 0⟩]),
  (14, [⟨265, 7, 1780336, 1939758, 51378265211, 46137110845⟩, ⟨272, 7, 1939759, 2103610, 7246265211, 2038198812⟩, ⟨263, 6, 2103611, 2283552, 78010553763, 73614799503⟩, ⟨270, 6, 2283553, 2487809, 41578544655, 37182790395⟩, ⟨276, 6, 2487810, 2659951, 2002544655, 0⟩, ⟨267, 5, 2659952, 2905723, 104430790994, 100726684108⟩, ⟨257, 4, 2905724, 3309973, 176439054149, 173470161110⟩, ⟨211, 2, 3309974, 3350000, 0, 0⟩]),
  (15, [⟨272, 7, 1908192, 2090320, 5298265211, 91659325⟩, ⟨264, 6, 2090321, 2299813, 80038544655, 75613955010⟩, ⟨270, 6, 2299814, 2484874, 40714544655, 36319438179⟩, ⟨276, 6, 2484875, 2655400, 1258544655, 0⟩, ⟨266, 5, 2655401, 2877663, 100278798596, 96600603070⟩, ⟨273, 5, 2877664, 3174747, 20558821526, 17009163140⟩, ⟨204, 1, 3174748, 3350000, 602491770463, 601351670623⟩]),
  (16, [⟨266, 6, 2036048, 2329950, 84306526528, 79824374077⟩, ⟨272, 6, 2329951, 2514522, 45430526528, 40977521358⟩, ⟨261, 5, 2514523, 2725638, 81898836899, 78349292475⟩, ⟨269, 5, 2725639, 3015342, 58410813864, 54809797603⟩, ⟨278, 5, 3015343, 3290303, 39062783415, 35384956766⟩, ⟨241, 3, 3290304, 3350000, 259315316029, 257069664829⟩]),
  (17, [⟨272, 6, 2163904, 2510472, 43986526528, 39534603997⟩, ⟨278, 6, 2510473, 2682176, 5110526528, 687751278⟩, ⟨267, 5, 2682177, 2895609, 102670790994, 98968003668⟩, ⟨274, 5, 2895610, 3195382, 23850813864, 20275708963⟩, ⟨260, 4, 3195383, 3350000, 143283060286, 140357430821⟩]),
  (18, [⟨274, 6, 2291760, 2519989, 47270508533, 42762156818⟩, ⟨261, 5, 2519990, 2717284, 81430836899, 77881643358⟩, ⟨268, 5, 2717285, 2981487, 54166821526, 50591965542⟩, ⟨277, 5, 2981488, 3263515, 34234790994, 30583313559⟩, ⟨259, 4, 3263516, 3350000, 94135091135, 91338826534⟩]),
  (19, [⟨279, 6, 2419616, 2678662, 4526517513, 77144132⟩, ⟨267, 5, 2678663, 2888027, 100970790994, 97269278243⟩, ⟨274, 5, 2888028, 3189125, 23110813864, 19536263778⟩, ⟨261, 4, 3189126, 3350000, 146955054149, 144008266739⟩]),
  (20, [⟨265, 5, 2547472, 2833245, 93662806220, 90012435416⟩, ⟨273, 5, 2833246, 3097271, 69622783415, 65922044406⟩, ⟨280, 5, 3097272, 3350000, 0, 0⟩]),
  (21, [⟨271, 5, 2675328, 2941231, 110242760835, 106443849561⟩, ⟨277, 5, 2941232, 3254100, 31850790994, 28201100963⟩, ⟨260, 4, 3254101, 3350000, 98035084948, 95217341509⟩]),
  (22, [⟨277, 5, 2803184, 3136386, 78422753366, 74625299606⟩, ⟨280, 5, 3136387, 3350000, 0, 0⟩]),
  (23, [⟨282, 5, 2931040, 3311505, 43862753366, 40091210966⟩, ⟨260, 4, 3311506, 3350000, 97787084948, 94969527447⟩]),
  (24, [⟨280, 5, 3058896, 3350000, 0, 0⟩])
]

def group2 : List (ℕ × List AQInterval) := [
  (3, [⟨225, 9, 370704, 711906, 58293716235, 51400997574⟩, ⟨226, 8, 711907, 862443, 97486023405, 91485123372⟩, ⟨233, 8, 862444, 1027632, 45978035422, 40051792495⟩, ⟨233, 7, 1027633, 1190404, 99814307424, 94663434954⟩, ⟨210, 3, 1190405, 1873465, 494499292909, 492007975625⟩, ⟨211, 3, 1873466, 3350000, 0, 0⟩]),
  (4, [⟨226, 9, 498560, 713740, 56677703044, 49746636170⟩, ⟨228, 8, 713741, 888988, 99397999514, 93324016850⟩, ⟨235, 8, 888989, 1054015, 48478011435, 42477957120⟩, ⟨234, 7, 1054016, 1207570, 101618296816, 96434258405⟩, ⟨241, 7, 1207571, 1394544, 57018296816, 51867697255⟩, ⟨207, 2, 1394545, 2956348, 596603524009, 594728723151⟩, ⟨203, 2, 2956349, 3350000, 0, 0⟩]),
  (5, [⟨230, 8, 626416, 906160, 100413975831, 94268206104⟩, ⟨237, 8, 906161, 1114959, 0, 0⟩, ⟨237, 7, 1114960, 1310787, 48134339435, 43118215034⟩, ⟨245, 7, 1310788, 1511647, 5338328736, 322204335⟩, ⟨224, 4, 1511648, 1850805, 324327060286, 321265693082⟩, ⟨195, 2, 1850806, 3350000, 0, 0⟩]),
  (6, [⟨238, 8, 754272, 1075480, 49725975831, 43618209432⟩, ⟨236, 7, 1075481, 1238399, 104354275707, 99104880089⟩, ⟨243, 7, 1238400, 1424055, 60222275707, 55005968056⟩, ⟨240, 6, 1424056, 1580090, 130382544655, 125920209596⟩, ⟨246, 6, 1580091, 1779331, 91310544655, 86877503828⟩, ⟨213, 2, 1779332, 3350000, 572103517909, 570228792026⟩]),
  (7, [⟨238, 8, 882128, 1070392, 47409975831, 41303945853⟩, ⟨238, 7, 1070393, 1265727, 106986254757, 101672056747⟩, ⟨244, 7, 1265728, 1484239, 2862339435, 0⟩, ⟨242, 6, 1484240, 1680689, 80602581241, 76287290151⟩, ⟨250, 6, 1680690, 1918859, 46498562898, 42153830625⟩, ⟨213, 2, 1918860, 3350000, 545915524009, 544078726479⟩]),
  (8, [⟨240, 7, 1009984, 1275570, 108742233984, 103364421186⟩, ⟨246, 7, 1275571, 1523336, 6390318065, 1341402598⟩, ⟨244, 6, 1523337, 1727867, 85434562898, 81060638359⟩, ⟨251, 6, 1727868, 1938203, 48894553763, 44520629224⟩, ⟨259, 6, 1938204, 2151424, 15218535576, 10815316805⟩, ⟨213, 2, 2151425, 3350000, 519787530140, 517988708947⟩]),
  (9, [⟨247, 7, 1137840, 1454284, 63686233984, 58342201922⟩, ⟨241, 6, 1454285, 1647255, 77838590445, 73552974460⟩, ⟨249, 6, 1647256, 1890098, 43502572058, 39187556876⟩, ⟨257, 6, 1890099, 2111742, 9470553763, 5126187368⟩, ⟨252, 5, 2111743, 2363984, 113882790994, 110171597471⟩, ⟨209, 2, 2363985, 3350000, 0, 0⟩]),
  (10, [⟨252, 7, 1265696, 1602200, 15310254757, 10064790828⟩, ⟨247, 6, 1602201, 1787396, 91726535576, 87265954932⟩, ⟨254, 6, 1787397, 1991295, 55534526528, 51073945884⟩, ⟨247, 5, 1991296, 2209593, 98302829205, 94717911576⟩, ⟨255, 5, 2209594, 2496851, 73766806220, 70131352442⟩, ⟨214, 2, 2496852, 3350000, 472279539382, 470544054070⟩]),
  (11, [⟨244, 6, 1393552, 1612980, 135526508533, 130951986882⟩, ⟨249, 6, 1612981, 1820007, 95326517513, 90809066832⟩, ⟨255, 6, 1820008, 2063597, 3802572058, 0⟩, ⟨250, 5, 2063598, 2297117, 107202806220, 103542283801⟩, ⟨257, 5, 2297118, 2543904, 79826790994, 76141130957⟩, ⟨249, 4, 2543905, 2931435, 158955054149, 155999269739⟩, ⟨189, 1, 2931436, 3350000, 0, 0⟩]),
  (12, [⟨251, 6, 1521408, 1838851, 98142499590, 93569186536⟩, ⟨257, 6, 1838852, 2103118, 8154553763, 3811174039⟩, ⟨251, 5, 2103119, 2320005, 109902798596, 106217387476⟩, ⟨258, 5, 2320006, 2563807, 82562783415, 78852342641⟩, ⟨265, 5, 2563808, 2854803, 6182806220, 2598023546⟩, ⟨201, 1, 2854804, 3350000, 591779772009, 590652339945⟩]),
  (13, [⟨257, 6, 1649264, 2018168, 58718499590, 54174744680⟩, ⟨248, 5, 2018169, 2229019, 100842821526, 97232970211⟩, ⟨255, 5, 2229020, 2486634, 73146806220, 69511817287⟩, ⟨263, 5, 2486635, 2744413, 48770783415, 45085678193⟩, ⟨253, 4, 2744414, 3064972, 130751054149, 127816415688⟩, ⟨200, 1, 3064973, 3350000, 0, 0⟩]),
  (14, [⟨257, 6, 1777120, 2013068, 56930499590, 52388085233⟩, ⟨263, 6, 2013069, 2200011, 0, 0⟩, ⟨254, 5, 2200012, 2455501, 69930813864, 66321160483⟩, ⟨262, 5, 2455502, 2719271, 45294790994, 41635021324⟩, ⟨270, 5, 2719272, 2972769, 0, 0⟩, ⟨259, 4, 2972770, 3321742, 109811041918, 106855422453⟩, ⟨197, 1, 3321743, 3350000, 0, 0⟩]),
  (15, [⟨262, 6, 1904976, 2163112, 15642508533, 11157869911⟩, ⟨253, 5, 2163113, 2422632, 66786821526, 63202503697⟩, ⟨261, 5, 2422633, 2692622, 41910798596, 38276364478⟩, ⟨269, 5, 2692623, 2946178, 0, 0⟩, ⟨258, 4, 2946179, 3274763, 106083048026, 103148541521⟩, ⟨225, 2, 3274764, 3350000, 392351536296, 390666722088⟩]),
  (16, [⟨252, 5, 2032832, 2329440, 110326790994, 106618263582⟩, ⟨259, 5, 2329441, 2571652, 82678775861, 78945593670⟩, ⟨266, 5, 2571653, 2866463, 8118798596, 4509700030⟩, ⟨255, 4, 2866464, 3090884, 137391041918, 134414744348⟩, ⟨259, 4, 3090885, 3350000, 67303066436, 64452846826⟩]),
  (17, [⟨259, 5, 2160688, 2568635, 81646775861, 77914367412⟩, ⟨266, 5, 2568636, 2863292, 7626798596, 4018068907⟩, ⟨255, 4, 2863293, 3085544, 137087041918, 134110972272⟩, ⟨259, 4, 3085545, 3350000, 67259066436, 64408879815⟩]),
  (18, [⟨262, 5, 2288544, 2604894, 87514753366, 83710482879⟩, ⟨268, 5, 2604895, 2901869, 12426783415, 8768927107⟩, ⟨256, 4, 2901870, 3191980, 98659060286, 95766887665⟩, ⟨259, 4, 3191981, 3350000, 67187066436, 64336933797⟩]),
  (19, [⟨267, 5, 2416400, 2781313, 53722753366, 49943818431⟩, ⟨272, 5, 2781314, 2985799, 0, 0⟩, ⟨259, 4, 2985800, 3290883, 108555041918, 105600364139⟩, ⟨259, 4, 3290884, 3350000, 25335091135, 22590409334⟩]),
  (20, [⟨271, 5, 2544256, 2934124, 17622760835, 13893291406⟩, ⟨257, 4, 2934125, 3220350, 101531054149, 98618323383⟩, ⟨259, 4, 3220351, 3350000, 66939066436, 64089119735⟩]),
  (21, [⟨271, 5, 2672112, 2929278, 16014760835, 12286497004⟩, ⟨257, 4, 2929279, 3215807, 101159054149, 98246602290⟩, ⟨260, 4, 3215808, 3350000, 70063060286, 67192327516⟩]),
  (22, [⟨253, 4, 2799968, 2985410, 128351054149, 125418215088⟩, ⟨260, 4, 2985411, 3308844, 110067035827, 107092957517⟩, ⟨259, 4, 3308845, 3350000, 25255091135, 22510469314⟩]),
  (23, [⟨260, 4, 2927824, 3305155, 109263035827, 106289560316⟩, ⟨259, 4, 3305156, 3350000, 25183091135, 22438523296⟩]),
  (24, [⟨260, 4, 3055680, 3350000, 68943060286, 66073167236⟩])
]

def group3 : List (ℕ × List AQInterval) := [
  (2, [⟨216, 8, 242848, 585169, 129345952377, 123108152337⟩, ⟨223, 8, 585170, 821236, 20674059585, 14839253169⟩, ⟨226, 7, 821237, 1022022, 81014307424, 75877530254⟩, ⟨203, 2, 1022023, 2627550, 606995524009, 605112931749⟩, ⟨200, 2, 2627551, 3350000, 0, 0⟩]),
  (3, [⟨223, 8, 370704, 759650, 78009964074, 71845732503⟩, ⟨224, 7, 759651, 976840, 77266328736, 72196276317⟩, ⟨233, 7, 976841, 1201068, 36374307424, 31270999094⟩, ⟨205, 2, 1201069, 2776388, 590255524009, 588385482564⟩, ⟨201, 2, 2776389, 3350000, 0, 0⟩]),
  (4, [⟨224, 8, 498560, 763406, 76569952377, 70371721143⟩, ⟨225, 7, 763407, 996006, 78574318065, 73471282644⟩, ⟨234, 7, 996007, 1217810, 37762296816, 32626134441⟩, ⟨234, 6, 1217811, 1425739, 114830544655, 110379869708⟩, ⟨210, 2, 1425740, 3167996, 587003514872, 585108509751⟩, ⟨206, 2, 3167997, 3350000, 0, 0⟩]),
  (5, [⟨227, 7, 626416, 938517, 135054223670, 129625751764⟩, ⟨233, 7, 938518, 1196700, 35554307424, 30451613889⟩, ⟨233, 6, 1196701, 1395149, 112202553763, 107781164051⟩, ⟨240, 6, 1395150, 1609240, 75770544655, 71349154943⟩, ⟨212, 2, 1609241, 3315779, 570263514872, 568381060566⟩, ⟨207, 2, 3315780, 3350000, 0, 0⟩]),
  (6, [⟨234, 7, 754272, 1135697, 90414223670, 85019220604⟩, ⟨240, 7, 1135698, 1350225, 0, 0⟩, ⟨239, 6, 1350226, 1584416, 73142553763, 68750449286⟩, ⟨247, 6, 1584417, 1806527, 39102535576, 34681409776⟩, ⟨204, 2, 1806528, 3350000, 0, 0⟩]),
  (7, [⟨234, 7, 882128, 1132517, 88258223670, 82864837065⟩, ⟨242, 7, 1132518, 1380588, 0, 0⟩, ⟨240, 6, 1380589, 1604046, 74982544655, 70561745746⟩, ⟨248, 6, 1604047, 1822338, 41006526528, 36556838252⟩, ⟨232, 4, 1822339, 2189312, 230827060286, 227835794707⟩, ⟨200, 2, 2189313, 3350000, 0, 0⟩]),
  (8, [⟨240, 7, 1009984, 1291963, 42390233984, 37062168598⟩, ⟨238, 6, 1291964, 1555764, 70270562898, 65908007568⟩, ⟨247, 6, 1555765, 1801529, 38138535576, 33718132535⟩, ⟨242, 5, 1801530, 2045024, 87678829205, 84101876920⟩, ⟨225, 3, 2045025, 2664251, 352219292909, 349834650055⟩, ⟨200, 2, 2664252, 3350000, 0, 0⟩]),
  (9, [⟨238, 6, 1137840, 1482348, 119610508533, 115047919903⟩, ⟨245, 6, 1482349, 1757882, 33294553763, 28932325324⟩, ⟨253, 6, 1757883, 1960527, 0, 0⟩, ⟨248, 5, 1960528, 2209815, 104222783415, 100496103056⟩, ⟨228, 3, 2209816, 2828741, 329899292909, 327531384475⟩, ⟨186, 1, 2828742, 3350000, 0, 0⟩]),
  (10, [⟨245, 6, 1265696, 1683510, 82394499590, 77832993599⟩, ⟨252, 6, 1683511, 1935971, 0, 0⟩, ⟨247, 5, 1935972, 2182787, 101058790994, 97357212265⟩, ⟨255, 5, 2182788, 2502745, 28994806220, 25392920249⟩, ⟨199, 1, 2502746, 3350000, 600215772009, 599082015054⟩]),
  (11, [⟨246, 6, 1393552, 1688931, 82438490686, 77850248610⟩, ⟨253, 6, 1688932, 1952045, 0, 0⟩, ⟨248, 5, 1952046, 2203296, 103322783415, 99596777831⟩, ⟨255, 5, 2203297, 2499885, 28842806220, 25241034211⟩, ⟨248, 4, 2499886, 2817523, 160503035827, 157491143126⟩, ⟨193, 1, 2817524, 3350000, 0, 0⟩]),
  (12, [⟨252, 6, 1521408, 1854796, 43378490686, 38819533845⟩, ⟨245, 5, 1854797, 2123467, 95002806220, 91351430751⟩, ⟨253, 5, 2123468, 2389225, 69842783415, 66141879461⟩, ⟨261, 5, 2389226, 2688209, 0, 0⟩, ⟨235, 3, 2688210, 3100355, 289119288311, 286768165280⟩, ⟨191, 1, 3100356, 3350000, 0, 0⟩]),
  (13, [⟨257, 6, 1649264, 1988602, 2662499590, 0⟩, ⟨249, 5, 1988603, 2284083, 58950813864, 55349392738⟩, ⟨258, 5, 2284084, 2565311, 36362783415, 32686981091⟩, ⟨249, 4, 2565312, 2866989, 122439054149, 119510647610⟩, ⟨239, 3, 2866990, 3337467, 270703283724, 268352211676⟩, ⟨191, 1, 3337468, 3350000, 0, 0⟩]),
  (14, [⟨246, 5, 1777120, 2038748, 140454760835, 136633198114⟩, ⟨252, 5, 2038749, 2360216, 66094790994, 62419426524⟩, ⟨260, 5, 2360217, 2654003, 0, 0⟩, ⟨251, 4, 2654004, 2930432, 128875041918, 125905129219⟩, ⟨259, 4, 2930433, 3328333, 73411041918, 70482713353⟩, ⟨197, 1, 3328334, 3350000, 0, 0⟩]),
  (15, [⟨253, 5, 1904976, 2260168, 111250745929, 107406375813⟩, ⟨259, 5, 2260169, 2579784, 37566775861, 33867416392⟩, ⟨249, 4, 2579785, 2857630, 122191054149, 119262833548⟩, ⟨257, 4, 2857631, 3188323, 107571029754, 104580609893⟩, ⟨240, 3, 3188324, 3350000, 206755306759, 204521261689⟩]),
  (16, [⟨258, 5, 2032832, 2452826, 77770745929, 73951477443⟩, ⟨264, 5, 2452827, 2746780, 4086775861, 412518022⟩, ⟨254, 4, 2746781, 3095065, 97507048026, 94578971377⟩, ⟨259, 4, 3095066, 3350000, 32203066436, 29379163051⟩]),
  (17, [⟨263, 5, 2160688, 2621057, 44290745929, 40496579073⟩, ⟨250, 4, 2621058, 2883504, 124859048026, 121910464215⟩, ⟨257, 4, 2883505, 3254131, 66391054149, 63504669598⟩, ⟨259, 4, 3254132, 3350000, 0, 0⟩]),
  (18, [⟨262, 5, 2288544, 2614462, 40558753366, 36789688140⟩, ⟨250, 4, 2614463, 2878740, 124487048026, 121538743122⟩, ⟨257, 4, 2878741, 3250848, 66199054149, 63312813550⟩, ⟨259, 4, 3250849, 3350000, 0, 0⟩]),
  (19, [⟨267, 5, 2416400, 2763665, 7078753366, 3334789770⟩, ⟨254, 4, 2763666, 3084017, 96587048026, 93659661147⟩, ⟨259, 4, 3084018, 3350000, 31983066436, 29159327996⟩]),
  (20, [⟨267, 5, 2544256, 2762246, 0, 0⟩, ⟨255, 4, 2762247, 3112464, 99087041918, 96139462772⟩, ⟨259, 4, 3112465, 3350000, 31839066436, 29015435960⟩]),
  (21, [⟨254, 4, 2672112, 2982690, 133759023700, 130730813440⟩, ⟨261, 4, 2982691, 3350000, 77015029754, 74047519254⟩]),
  (22, [⟨261, 4, 2799968, 3245025, 113611005668, 110543823403⟩, ⟨259, 4, 3245026, 3350000, 0, 0⟩]),
  (23, [⟨261, 4, 2927824, 3350000, 75299029754, 72332805825⟩]),
  (24, [⟨260, 4, 3055680, 3350000, 33583060286, 30739678396⟩])
]

def group4 : List (ℕ × List AQInterval) := [
  (4, [⟨222, 7, 495344, 818887, 106322203198, 100853877581⟩, ⟨231, 7, 818888, 1101425, 15434254757, 10188697859⟩, ⟨232, 6, 1101426, 1387758, 49790562898, 45443362448⟩, ⟨232, 5, 1387759, 1653239, 150334790994, 146596267584⟩, ⟨201, 2, 1653240, 3350000, 0, 0⟩]),
  (5, [⟨228, 7, 623200, 981568, 61250213407, 55846297313⟩, ⟨228, 6, 981569, 1246237, 91406544655, 86973431852⟩, ⟨237, 6, 1246238, 1490020, 58930517513, 54440354733⟩, ⟨234, 5, 1490021, 1743685, 109942813864, 106303161486⟩, ⟨212, 2, 1743686, 3259715, 519323520955, 517497501831⟩, ⟨207, 2, 3259716, 3350000, 0, 0⟩]),
  (6, [⟨226, 6, 751056, 1131135, 135358508533, 130784112840⟩, ⟨234, 6, 1131136, 1428422, 52878544655, 48474318220⟩, ⟨243, 6, 1428423, 1655863, 20402517513, 15941241101⟩, ⟨240, 5, 1655864, 1959709, 79322806220, 75683186831⟩, ⟨196, 1, 1959710, 3350000, 618147772009, 617000570537⟩]),
  (7, [⟨229, 6, 878912, 1164980, 138626481823, 133969532657⟩, ⟨237, 6, 1164981, 1485253, 57554517513, 53065386389⟩, ⟨234, 5, 1485254, 1726873, 109826813864, 106187248457⟩, ⟨242, 5, 1726874, 2010412, 84134790994, 80445901034⟩, ⟨224, 3, 2010413, 2561188, 316339297517, 313995375085⟩, ⟨185, 1, 2561189, 3350000, 0, 0⟩]),
  (8, [⟨235, 6, 1006768, 1361225, 100098481823, 95470419025⟩, ⟨243, 6, 1361226, 1650628, 19026517513, 14566272757⟩, ⟨239, 5, 1650629, 1924048, 76802813864, 73188008201⟩, ⟨248, 5, 1924049, 2214607, 53614783415, 49926046404⟩, ⟨229, 3, 2214608, 2856923, 301527288311, 299166862382⟩, ⟨186, 1, 2856924, 3350000, 0, 0⟩]),
  (9, [⟨241, 6, 1134624, 1530776, 61570481823, 56971305393⟩, ⟨235, 5, 1530777, 1750323, 111810806220, 108146828953⟩, ⟨243, 5, 1750324, 2029346, 86042783415, 82329733511⟩, ⟨251, 5, 2029347, 2338909, 15622798596, 12008073906⟩, ⟨229, 3, 2338910, 2824059, 268759302134, 266464899190⟩, ⟨187, 1, 2824060, 3350000, 0, 0⟩]),
  (10, [⟨246, 6, 1262480, 1677328, 21578490686, 17035878395⟩, ⟨241, 5, 1677329, 1974825, 81050798596, 77387019263⟩, ⟨249, 5, 1974826, 2285018, 10754813864, 7189527689⟩, ⟨243, 4, 2285019, 2556633, 144155041918, 141173673039⟩, ⟨235, 3, 2556634, 3184831, 257495288311, 255167875374⟩, ⟨188, 1, 3184832, 3350000, 0, 0⟩]),
  (11, [⟨246, 6, 1390336, 1673053, 19966490686, 15425086992⟩, ⟨242, 5, 1673054, 1998504, 82926790994, 79238806732⟩, ⟨250, 5, 1998505, 2308357, 12942806220, 9352955236⟩, ⟨243, 4, 2308358, 2534323, 144051041918, 141069751013⟩, ⟨250, 4, 2534324, 2923420, 86143048026, 83223491536⟩, ⟨197, 1, 2923421, 3350000, 0, 0⟩]),
  (12, [⟨243, 5, 1518192, 1909844, 126874745929, 123018661719⟩, ⟨249, 5, 1909845, 2224972, 54342775861, 50630838586⟩, ⟨256, 5, 2224973, 2465297, 0, 0⟩, ⟨248, 4, 2465298, 2780263, 119543035827, 116561852886⟩, ⟨256, 4, 2780264, 3166671, 64751035827, 61810933188⟩, ⟨195, 1, 3166672, 3350000, 0, 0⟩]),
  (13, [⟨248, 5, 1646048, 2104571, 93850745929, 90019421463⟩, ⟨254, 5, 2104572, 2392912, 21318775861, 17631598330⟩, ⟨245, 4, 2392913, 2673998, 110519054149, 107599584630⟩, ⟨253, 4, 2673999, 3002531, 95059029754, 92077990765⟩, ⟨240, 3, 3002532, 3350000, 209839292909, 207561399460⟩]),
  (14, [⟨248, 5, 1773904, 2100964, 92398745929, 88568510100⟩, ⟨256, 5, 2100965, 2422258, 24878760835, 21143851220⟩, ⟨246, 4, 2422259, 2706588, 113299048026, 110359131325⟩, ⟨254, 4, 2706589, 3099568, 58507048026, 55608211627⟩, ⟨241, 3, 3099569, 3350000, 180695302134, 178466925174⟩]),
  (15, [⟨253, 5, 1901760, 2273527, 59374745929, 55569269844⟩, ⟨259, 5, 2273528, 2509171, 0, 0⟩, ⟨248, 4, 2509172, 2768333, 118803035827, 115822407701⟩, ⟨256, 4, 2768334, 3156623, 64311035827, 61371263078⟩, ⟨260, 4, 3156624, 3350000, 0, 0⟩]),
  (16, [⟨257, 5, 2029616, 2425222, 24526753366, 20769708132⟩, ⟨246, 4, 2425223, 2698239, 112863048026, 109923458216⟩, ⟨254, 4, 2698240, 3092952, 58259048026, 55360397565⟩, ⟨260, 4, 3092953, 3350000, 0, 0⟩]),
  (17, [⟨260, 5, 2157472, 2499031, 0, 0⟩, ⟨248, 4, 2499032, 2759795, 117987035827, 115007019497⟩, ⟨256, 4, 2759796, 3149907, 63763035827, 60823673941⟩, ⟨260, 4, 3149908, 3350000, 0, 0⟩]),
  (18, [⟨260, 5, 2285328, 2484217, 0, 0⟩, ⟨249, 4, 2484218, 2784061, 120079029754, 117079232020⟩, ⟨256, 4, 2784062, 3146696, 63391035827, 60451952848⟩, ⟨260, 4, 3146697, 3350000, 0, 0⟩]),
  (19, [⟨250, 4, 2413184, 2805635, 121875023700, 118855723469⟩, ⟨258, 4, 2805636, 3195931, 68343023700, 65363859086⟩, ⟨260, 4, 3195932, 3350000, 0, 0⟩]),
  (20, [⟨256, 4, 2541040, 3045620, 99283011656, 96244529821⟩, ⟨262, 4, 3045621, 3350000, 40823023700, 37864492206⟩]),
  (21, [⟨258, 4, 2668896, 3058824, 102698999705, 99622115675⟩, ⟨260, 4, 3058825, 3350000, 0, 0⟩]),
  (22, [⟨262, 4, 2796752, 3249668, 75178999705, 72122748795⟩, ⟨260, 4, 3249669, 3350000, 0, 0⟩]),
  (23, [⟨262, 4, 2924608, 3350000, 38403023700, 35446306601⟩]),
  (24, [⟨260, 4, 3052464, 3350000, 0, 0⟩])
]

def group5 : List (ℕ × List AQInterval) := [
  (3, [⟨221, 7, 367488, 815836, 43870213407, 38479327968⟩, ⟨223, 6, 815837, 1100919, 79898535576, 75446822975⟩, ⟨232, 6, 1100920, 1382300, 0, 0⟩, ⟨209, 2, 1382301, 3012854, 534979517909, 533132625745⟩, ⟨204, 2, 3012855, 3350000, 0, 0⟩]),
  (4, [⟨222, 7, 495344, 820687, 42578203198, 37157669645⟩, ⟨225, 6, 820688, 1140940, 82434517513, 77926732609⟩, ⟨234, 6, 1140941, 1425776, 2266544655, 0⟩, ⟨224, 4, 1425777, 1753451, 248791035827, 245712949198⟩, ⟨187, 1, 1753452, 3350000, 0, 0⟩]),
  (5, [⟨225, 6, 623200, 1032654, 126770464228, 122069636693⟩, ⟨232, 6, 1032655, 1332832, 45770508533, 41263281443⟩, ⟨230, 5, 1332833, 1594291, 102386806220, 98729894597⟩, ⟨228, 4, 1594292, 1927811, 221511035827, 218453402378⟩, ⟨188, 1, 1927812, 3350000, 0, 0⟩]),
  (6, [⟨231, 6, 751056, 1216615, 88578464228, 83906271145⟩, ⟨238, 6, 1216616, 1495008, 7578508533, 3099915895⟩, ⟨236, 5, 1495009, 1812091, 71782798596, 68125967946⟩, ⟨220, 3, 1812092, 2308761, 307543302134, 305219820886⟩, ⟨184, 1, 2308762, 3350000, 0, 0⟩]),
  (7, [⟨231, 6, 878912, 1214328, 86602464228, 81931752651⟩, ⟨239, 6, 1214329, 1505136, 8138499590, 3632667035⟩, ⟨236, 5, 1505137, 1809147, 71630798596, 67974081908⟩, ⟨245, 5, 1809148, 2140971, 4250806220, 667472063⟩, ⟨197, 1, 2140972, 3350000, 593891772009, 592762756473⟩]),
  (8, [⟨236, 6, 1006768, 1373094, 47294473003, 42679548824⟩, ⟨233, 5, 1373095, 1667380, 107906783415, 104177340977⟩, ⟨241, 5, 1667381, 1989084, 38894798596, 35262625724⟩, ⟨236, 4, 1989085, 2301845, 128539060286, 125624485135⟩, ⟨198, 1, 2301846, 3350000, 582979772009, 581858937745⟩]),
  (9, [⟨241, 6, 1134624, 1509255, 7978481823, 3419485995⟩, ⟨238, 5, 1509256, 1855441, 75170783415, 71465884793⟩, ⟨247, 5, 1855442, 2184023, 8282790994, 4650771071⟩, ⟨242, 4, 2184024, 2566104, 106743048026, 103808046686⟩, ⟨195, 1, 2566105, 3350000, 0, 0⟩]),
  (10, [⟨236, 5, 1262480, 1729920, 112334760835, 108534281084⟩, ⟨244, 5, 1729921, 2055592, 44462775861, 40758246116⟩, ⟨252, 5, 2055593, 2297603, 0, 0⟩, ⟨245, 4, 2297604, 2645356, 115131029754, 112134941783⟩, ⟨200, 1, 2645357, 3350000, 561155772009, 560051300289⟩]),
  (11, [⟨239, 5, 1390336, 1767872, 116350738525, 112480340088⟩, ⟨246, 5, 1767873, 2091817, 47770760835, 44018687943⟩, ⟨238, 4, 2091818, 2329855, 133803048026, 130847758451⟩, ⟨245, 4, 2329856, 2641017, 114939029754, 111943085735⟩, ⟨236, 3, 2641018, 3134954, 233863283724, 231539832466⟩, ⟨191, 1, 3134955, 3350000, 0, 0⟩]),
  (12, [⟨244, 5, 1518192, 1954590, 83614738525, 79768883904⟩, ⟨251, 5, 1954591, 2252046, 15034760835, 11307231759⟩, ⟨243, 4, 2252047, 2575367, 109227041918, 106271860307⟩, ⟨252, 4, 2575368, 2988293, 57727035827, 54792199432⟩, ⟨202, 1, 2988294, 3350000, 539331772009, 538243662833⟩]),
  (13, [⟨249, 5, 1646048, 2117676, 50878738525, 47057427720⟩, ⟨239, 4, 2117677, 2355766, 136071041918, 133095734018⟩, ⟨246, 4, 2355767, 2736468, 79243048026, 76328664811⟩, ⟨256, 4, 2736469, 3163742, 30447035827, 27532652612⟩, ⟨203, 1, 3163743, 3350000, 528419772009, 527339844105⟩]),
  (14, [⟨249, 5, 1773904, 2114833, 49270738525, 45450633318⟩, ⟨238, 4, 2114834, 2313297, 133223048026, 130268193306⟩, ⟨245, 4, 2313298, 2630154, 114019029754, 111023775505⟩, ⟨253, 4, 2630155, 3009117, 60135029754, 57180175034⟩, ⟨261, 4, 3009118, 3350000, 6011029754, 3096754503⟩]),
  (15, [⟨253, 5, 1901760, 2258816, 15022745929, 11250522756⟩, ⟨244, 4, 2258817, 2597126, 111031035827, 108056234758⟩, ⟨252, 4, 2597127, 2978527, 57147035827, 54212634287⟩, ⟨261, 4, 2978528, 3350000, 5819029754, 2904898455⟩]),
  (16, [⟨254, 5, 2029616, 2286806, 0, 0⟩, ⟨245, 4, 2286807, 2622726, 113051029754, 110056501263⟩, ⟨253, 4, 2622727, 3003173, 59459029754, 56504681865⟩, ⟨261, 4, 3003174, 3350000, 5575029754, 2661081394⟩]),
  (17, [⟨244, 4, 2157472, 2589489, 110063035827, 107088960516⟩, ⟨253, 4, 2589490, 3000347, 59015029754, 56061014754⟩, ⟨262, 4, 3000348, 3350000, 7963023700, 5029128991⟩]),
  (18, [⟨250, 4, 2285328, 2707405, 122782999705, 119691057696⟩, ⟨256, 4, 2707406, 3148175, 29191035827, 26277594298⟩, ⟨262, 4, 3148176, 3350000, 0, 0⟩]),
  (19, [⟨254, 4, 2413184, 2907043, 95502999705, 92431510876⟩, ⟨261, 4, 2907044, 3342942, 4455029754, 1541921114⟩, ⟨242, 3, 3342943, 3350000, 126327311391, 124167458582⟩]),
  (20, [⟨259, 4, 2541040, 3087681, 70350993768, 67280557588⟩, ⟨262, 4, 3087682, 3350000, 0, 0⟩]),
  (21, [⟨258, 4, 2668896, 3084245, 66818999705, 63769016705⟩, ⟨262, 4, 3084246, 3350000, 0, 0⟩]),
  (22, [⟨262, 4, 2796752, 3249534, 39538999705, 36509469885⟩, ⟨262, 4, 3249535, 3350000, 0, 0⟩]),
  (23, [⟨262, 4, 2924608, 3350000, 3963023700, 1032127991⟩]),
  (24, [⟨262, 4, 3052464, 3350000, 0, 0⟩])
]

def group6 : List (ℕ × List AQInterval) := [
  (5, [⟨226, 6, 619984, 1063354, 56186455500, 51512373047⟩, ⟨225, 5, 1063355, 1367574, 119774768334, 115991199944⟩, ⟨234, 5, 1367575, 1712016, 54118775861, 50407006530⟩, ⟨232, 4, 1712017, 2102219, 148387035827, 145384227097⟩, ⟨189, 1, 2102220, 3350000, 0, 0⟩]),
  (6, [⟨230, 6, 747840, 1199990, 16702473003, 12110485176⟩, ⟨230, 5, 1199991, 1553132, 87518768334, 83759383880⟩, ⟨239, 5, 1553133, 1880028, 21862775861, 18175190466⟩, ⟨236, 4, 1880029, 2277917, 121507035827, 118524380377⟩, ⟨190, 1, 2277918, 3350000, 0, 0⟩]),
  (7, [⟨224, 5, 875696, 1232074, 156162738525, 152262491041⟩, ⟨232, 5, 1232075, 1592109, 90398753366, 86592320600⟩, ⟨240, 5, 1592110, 1897890, 23414768334, 19703445854⟩, ⟨236, 4, 1897891, 2253709, 121463035827, 118480413366⟩, ⟨200, 1, 2253710, 3350000, 575579768919, 574455215895⟩]),
  (8, [⟨230, 5, 1003552, 1446409, 125382731156, 121483461346⟩, ⟨238, 5, 1446410, 1853001, 19558783415, 15895579890⟩, ⟨234, 4, 1853002, 2174306, 116543048026, 113600699136⟩, ⟨243, 4, 2174307, 2600305, 65255041918, 62332828314⟩, ⟨194, 1, 2600306, 3350000, 0, 0⟩]),
  (9, [⟨236, 5, 1131408, 1630267, 94602723824, 90704542651⟩, ⟨243, 5, 1630268, 1985603, 0, 0⟩, ⟨238, 4, 1985604, 2372590, 89663048026, 86740852416⟩, ⟨248, 4, 2372591, 2808699, 40867035827, 37944840217⟩, ⟨193, 1, 2808700, 3350000, 0, 0⟩]),
  (10, [⟨240, 5, 1259264, 1795310, 60870731156, 57019829218⟩, ⟨232, 4, 1795311, 2087837, 111823060286, 108921017956⟩, ⟨241, 4, 2087838, 2465605, 96851029754, 93868647213⟩, ⟨250, 4, 2465606, 2858202, 45899023700, 42936686475⟩, ⟨200, 1, 2858203, 3350000, 529619773557, 528543588405⟩]),
  (11, [⟨240, 5, 1387120, 1792941, 59418731156, 55568917855⟩, ⟨247, 5, 1792942, 2037813, 0, 0⟩, ⟨239, 4, 2037814, 2399679, 91891041918, 88948857973⟩, ⟨248, 4, 2399680, 2802479, 40751035827, 37828927188⟩, ⟨240, 3, 2802480, 3338719, 180899279149, 178601817225⟩, ⟨191, 1, 3338720, 3350000, 0, 0⟩]),
  (12, [⟨244, 5, 1514976, 1939774, 25834738525, 22032204459⟩, ⟨237, 4, 1939775, 2258821, 122991029754, 119989048748⟩, ⟨245, 4, 2258822, 2647413, 69779029754, 66816944445⟩, ⟨254, 4, 2647414, 3021765, 18875023700, 15932947719⟩, ⟨240, 3, 3021766, 3350000, 149939292909, 147706309485⟩]),
  (13, [⟨247, 5, 1642832, 2016943, 0, 0⟩, ⟨239, 4, 2016944, 2393140, 91555041918, 88613109889⟩, ⟨248, 4, 2393141, 2796559, 40503035827, 37581113126⟩, ⟨257, 4, 2796560, 3129073, 0, 0⟩, ⟨240, 3, 3129074, 3350000, 119323306759, 117154813831⟩]),
  (14, [⟨235, 4, 1770688, 2081907, 152627017667, 149566568157⟩, ⟨242, 4, 2081908, 2480350, 97959023700, 94957654490⟩, ⟨251, 4, 2480351, 2868925, 47391017667, 44409468848⟩, ⟨259, 4, 2868926, 3173813, 0, 0⟩, ⟨241, 3, 3173814, 3350000, 122327302134, 120142686582⟩]),
  (15, [⟨242, 4, 1898544, 2354855, 131798999705, 128700297950⟩, ⟨249, 4, 2354856, 2817692, 42351029754, 39409508588⟩, ⟨258, 4, 2817693, 3146170, 0, 0⟩, ⟨241, 3, 3146171, 3350000, 122327302134, 120142686582⟩]),
  (16, [⟨247, 4, 2026400, 2563691, 106906993768, 103809149727⟩, ⟨253, 4, 2563692, 2985437, 15471029754, 12549661868⟩, ⟨261, 4, 2985438, 3199665, 0, 0⟩, ⟨241, 3, 3199666, 3350000, 122327302134, 120142686582⟩]),
  (17, [⟨251, 4, 2154256, 2744364, 80026993768, 76949303007⟩, ⟨257, 4, 2744365, 3112938, 0, 0⟩, ⟨241, 3, 3112939, 3350000, 122323302134, 120138689581⟩]),
  (18, [⟨251, 4, 2282112, 2741624, 78754993768, 75678256689⟩, ⟨258, 4, 2741625, 3131730, 0, 0⟩, ⟨242, 3, 3131731, 3350000, 125323297517, 123122589331⟩]),
  (19, [⟨255, 4, 2409968, 2904464, 51874993768, 48818409969⟩, ⟨261, 4, 2904465, 3173263, 0, 0⟩, ⟨242, 3, 3173264, 3350000, 125279297517, 123078622320⟩]),
  (20, [⟨258, 4, 2537824, 3056443, 23134999705, 20117768784⟩, ⟨261, 4, 3056444, 3161215, 0, 0⟩, ⟨242, 3, 3161216, 3350000, 125211297517, 123010673303⟩]),
  (21, [⟨258, 4, 2665680, 3052339, 21862999705, 18846722466⟩, ⟨261, 4, 3052340, 3146981, 0, 0⟩, ⟨242, 3, 3146982, 3350000, 125115297517, 122914745279⟩]),
  (22, [⟨260, 4, 2793536, 3133573, 0, 0⟩, ⟨242, 3, 3133574, 3350000, 124983297517, 122782844246⟩]),
  (23, [⟨261, 4, 2921392, 3120607, 0, 0⟩, ⟨242, 3, 3120608, 3350000, 124811297517, 122610973203⟩]),
  (24, [⟨264, 4, 3049248, 3134453, 0, 0⟩, ⟨242, 3, 3134454, 3350000, 124595297517, 122395135149⟩])
]

def group7 : List (ℕ × List AQInterval) := [
  (4, [⟨221, 6, 492128, 903120, 43014446821, 38324211754⟩, ⟨222, 5, 903121, 1310704, 74330790994, 70649251583⟩, ⟨233, 5, 1310705, 1685616, 12174783415, 8517116044⟩, ⟨211, 2, 1685617, 3071462, 447447524009, 445684552862⟩, ⟨188, 1, 3071463, 3350000, 0, 0⟩]),
  (5, [⟨221, 5, 619984, 1107167, 149394723824, 145455462349⟩, ⟨228, 5, 1107168, 1513475, 43810783415, 40129396953⟩, ⟨226, 4, 1513476, 1819619, 137767048026, 134808786442⟩, ⟨224, 3, 1819620, 2527800, 259447283724, 257104650862⟩, ⟨185, 1, 2527801, 3350000, 0, 0⟩]),
  (6, [⟨227, 5, 747840, 1305952, 118766716530, 114828543692⟩, ⟨234, 5, 1305953, 1702878, 13330775861, 9649587333⟩, ⟨232, 4, 1702879, 2083166, 115563035827, 112584836891⟩, ⟨198, 1, 2083167, 3350000, 569479770463, 568364421370⟩]),
  (7, [⟨227, 5, 875696, 1304529, 117158716530, 113221749290⟩, ⟨235, 5, 1304530, 1721576, 14474768334, 10770148619⟩, ⟨232, 4, 1721577, 2074462, 115491035827, 112512890873⟩, ⟨226, 3, 2074463, 2538976, 235139288311, 232828636785⟩, ⟨189, 1, 2538977, 3350000, 0, 0⟩]),
  (8, [⟨231, 5, 1003552, 1478473, 83958723824, 80068522990⟩, ⟨239, 5, 1478474, 1813704, 0, 0⟩, ⟨234, 4, 1813705, 2200479, 84423048026, 81504781106⟩, ⟨244, 4, 2200480, 2633028, 35627035827, 32708768907⟩, ⟨192, 1, 2633029, 3350000, 0, 0⟩]),
  (9, [⟨236, 5, 1131408, 1635480, 51966723824, 48100508992⟩, ⟨229, 4, 1635481, 1959889, 108871054149, 105952820218⟩, ⟨238, 4, 1959890, 2322740, 93203023700, 90205220301⟩, ⟨247, 4, 2322741, 2708088, 42603017667, 39625058651⟩, ⟨198, 1, 2708089, 3350000, 0, 0⟩]),
  (10, [⟨240, 5, 1259264, 1776003, 18762731156, 14943399691⟩, ⟨234, 4, 1776004, 2124935, 119315023700, 116297642829⟩, ⟨243, 4, 2124936, 2529968, 68827017667, 65829397207⟩, ⟨234, 3, 2529969, 3008482, 168219292909, 165972604055⟩, ⟨175, 0, 3008483, 3350000, 0, 0⟩]),
  (11, [⟨240, 5, 1387120, 1772380, 17310731156, 13492488328⟩, ⟨234, 4, 1772381, 2121533, 118943023700, 115925921736⟩, ⟨243, 4, 2121534, 2526960, 68523017667, 65525625131⟩, ⟨252, 4, 2526961, 2918323, 0, 0⟩, ⟨219, 2, 2918324, 3350000, 313351542472, 311744480338⟩]),
  (12, [⟨230, 4, 1514976, 1907576, 144635023700, 141598659159⟩, ⟨238, 4, 1907577, 2313533, 92283023700, 89285910071⟩, ⟨247, 4, 2313534, 2698914, 41863017667, 38885613466⟩, ⟨235, 3, 2698915, 3012692, 141135302134, 138936585284⟩, ⟨223, 2, 3012693, 3350000, 328007530140, 326352496002⟩]),
  (13, [⟨237, 4, 1642832, 2188596, 123707005668, 120632253927⟩, ⟨245, 4, 2188597, 2646523, 37195029754, 34257374299⟩, ⟨254, 4, 2646524, 2959801, 0, 0⟩, ⟨241, 3, 2959802, 3350000, 128495288311, 126264593124⟩]),
  (14, [⟨239, 4, 1770688, 2211252, 126346993768, 123234574587⟩, ⟨246, 4, 2211253, 2670056, 38963023700, 36005886741⟩, ⟨255, 4, 2670057, 2975730, 0, 0⟩, ⟨241, 3, 2975731, 3350000, 128483288311, 126252602121⟩]),
  (15, [⟨244, 4, 1898544, 2410946, 101434987858, 98323522359⟩, ⟨251, 4, 2410947, 2856156, 14387017667, 11430213597⟩, ⟨238, 3, 2856157, 3101879, 149743288311, 147496662436⟩, ⟨240, 3, 3101880, 3350000, 95651306759, 93500561913⟩]),
  (16, [⟨248, 4, 2026400, 2583902, 74774987858, 71683510694⟩, ⟨254, 4, 2583903, 2945736, 0, 0⟩, ⟨241, 3, 2945737, 3336111, 128415288311, 126184653104⟩, ⟨240, 3, 3336112, 3350000, 65991320672, 63904538498⟩]),
  (17, [⟨251, 4, 2154256, 2744792, 46366993768, 43314539592⟩, ⟨256, 4, 2744793, 2973604, 0, 0⟩, ⟨241, 3, 2973605, 3330543, 128347288311, 126116704087⟩, ⟨240, 3, 3330544, 3350000, 65991320672, 63904538498⟩]),
  (18, [⟨251, 4, 2282112, 2742173, 45094993768, 42043493274⟩, ⟨257, 4, 2742174, 2966762, 0, 0⟩, ⟨241, 3, 2966763, 3325091, 128251288311, 126020776063⟩, ⟨240, 3, 3325092, 3350000, 65991320672, 63904538498⟩]),
  (19, [⟨254, 4, 2409968, 2886757, 16794999705, 13782522199⟩, ⟨238, 3, 2886758, 3157887, 119723302134, 117540638931⟩, ⟨241, 3, 3157888, 3350000, 98439302134, 96272596610⟩]),
  (20, [⟨256, 4, 2537824, 2945570, 0, 0⟩, ⟨240, 3, 2945571, 3265718, 125183292909, 122968870296⟩, ⟨240, 3, 3265719, 3350000, 65991320672, 63904538498⟩]),
  (21, [⟨256, 4, 2665680, 2931623, 0, 0⟩, ⟨240, 3, 2931624, 3259820, 125011292909, 122796999253⟩, ⟨240, 3, 3259821, 3350000, 65991320672, 63904538498⟩]),
  (22, [⟨258, 4, 2793536, 2928654, 0, 0⟩, ⟨240, 3, 2928655, 3253510, 124795292909, 122581161199⟩, ⟨241, 3, 3253511, 3350000, 68731316029, 66628555183⟩]),
  (23, [⟨240, 3, 2921392, 3247301, 124527292909, 122313362132⟩, ⟨241, 3, 3247302, 3350000, 68707316029, 66604573177⟩]),
  (24, [⟨243, 3, 3049248, 3350000, 131787279149, 129526638947⟩])
]

def group8 : List (ℕ × List AQInterval) := [
  (3, [⟨216, 5, 364272, 970801, 131054723824, 127129212764⟩, ⟨225, 5, 970802, 1387514, 30370768334, 26654230593⟩, ⟨215, 3, 1387515, 1919709, 292331283724, 289963996083⟩, ⟨183, 1, 1919710, 3350000, 0, 0⟩]),
  (4, [⟨218, 5, 492128, 982260, 131858709276, 127888965965⟩, ⟨226, 5, 982261, 1406985, 31314760835, 27575025829⟩, ⟨225, 4, 1406986, 1765216, 131659029754, 128650549915⟩, ⟨195, 1, 1765217, 3350000, 571715772009, 570603382929⟩]),
  (5, [⟨223, 5, 619984, 1165305, 100178709276, 96232718045⟩, ⟨231, 5, 1165306, 1557964, 0, 0⟩, ⟨229, 4, 1557965, 1949086, 105259029754, 102270343315⟩, ⟨196, 1, 1949087, 3350000, 561155772009, 560051300289⟩]),
  (6, [⟨227, 5, 747840, 1327194, 67442716530, 63543023861⟩, ⟨223, 4, 1327195, 1674684, 127515041918, 124546148879⟩, ⟨232, 4, 1674685, 2102268, 76823035827, 73873882206⟩, ⟨197, 1, 2102269, 3350000, 550595772009, 549499217649⟩]),
  (7, [⟨227, 5, 875696, 1326314, 65834716530, 61936229459⟩, ⟨223, 4, 1326315, 1670933, 127411041918, 124442226853⟩, ⟨232, 4, 1670934, 2099264, 76751035827, 73801936188⟩, ⟨228, 3, 2099265, 2648721, 210659279149, 208339504665⟩, ⟨187, 1, 2648722, 3350000, 0, 0⟩]),
  (8, [⟨231, 5, 1003552, 1471761, 33258723824, 29406535315⟩, ⟨227, 4, 1471762, 1872376, 101011041918, 98062020253⟩, ⟨237, 4, 1872377, 2307794, 52355029754, 49406008089⟩, ⟨232, 3, 2307795, 2865472, 192387274587, 190067518097⟩, ⟨171, 0, 2865473, 3350000, 0, 0⟩]),
  (9, [⟨235, 5, 1131408, 1589350, 678731156, 0⟩, ⟨231, 4, 1589351, 1992584, 108351017667, 105323764088⟩, ⟨240, 4, 1992585, 2450872, 23951035827, 21041522988⟩, ⟨235, 3, 2450873, 3033634, 171267274587, 168963352817⟩, ⟨171, 0, 3033635, 3350000, 0, 0⟩]),
  (10, [⟨227, 4, 1259264, 1791518, 133783017667, 130736696446⟩, ⟨236, 4, 1791519, 2201985, 83863011656, 80836090966⟩, ⟨245, 4, 2201986, 2637039, 0, 0⟩, ⟨238, 3, 2637040, 3202774, 150147274587, 147859187537⟩, ⟨171, 0, 3202775, 3350000, 0, 0⟩]),
  (11, [⟨232, 4, 1387120, 1876350, 141346987858, 138205598337⟩, ⟨239, 4, 1876351, 2352851, 55551017667, 52563350888⟩, ⟨248, 4, 2352852, 2713864, 0, 0⟩, ⟨239, 3, 2713865, 3288875, 123371283724, 121130673843⟩, ⟨172, 0, 3288876, 3350000, 0, 0⟩]),
  (12, [⟨236, 4, 1514976, 2079215, 114946987858, 111825391737⟩, ⟨244, 4, 2079216, 2544059, 31063011656, 28075677766⟩, ⟨233, 3, 2544060, 2871640, 136307297517, 134098354077⟩, ⟨240, 3, 2871641, 3350000, 96755292909, 94562184189⟩]),
  (13, [⟨240, 4, 1642832, 2262285, 88546987858, 85445185137⟩, ⟨247, 4, 2262286, 2682836, 2751017667, 0⟩, ⟨237, 3, 2682837, 3050317, 147163279149, 144891110791⟩, ⟨240, 3, 3050318, 3350000, 96755292909, 94562184189⟩]),
  (14, [⟨240, 4, 1770688, 2260360, 87274987858, 84174138819⟩, ⟨248, 4, 2260361, 2699815, 4139011656, 1171864035⟩, ⟨237, 3, 2699816, 3133113, 117859292909, 115650361465⟩, ⟨240, 3, 3133114, 3350000, 67675306759, 65545536919⟩]),
  (15, [⟨244, 4, 1898544, 2427589, 60874987858, 57793932219⟩, ⟨251, 4, 2427590, 2747247, 0, 0⟩, ⟨238, 3, 2747248, 3175338, 120519288311, 118294573130⟩, ⟨240, 3, 3175339, 3350000, 67675306759, 65545536919⟩]),
  (16, [⟨248, 4, 2026400, 2580792, 34474987858, 31413725619⟩, ⟨233, 3, 2580793, 2824425, 136223297517, 134014417056⟩, ⟨240, 3, 2824426, 3254531, 125815279149, 123559116454⟩, ⟨239, 3, 3254532, 3350000, 36315325319, 34264729079⟩]),
  (17, [⟨251, 4, 2154256, 2718944, 6586993768, 3564364647⟩, ⟨237, 3, 2718945, 3117804, 117723292909, 115514463431⟩, ⟨240, 3, 3117805, 3350000, 67675306759, 65545536919⟩]),
  (18, [⟨251, 4, 2282112, 2715253, 5314993768, 2293318329⟩, ⟨237, 3, 2715254, 3112803, 117627292909, 115418535407⟩, ⟨240, 3, 3112804, 3350000, 67671306759, 65541539918⟩]),
  (19, [⟨251, 4, 2409968, 2714855, 0, 0⟩, ⟨237, 3, 2714856, 3107910, 117495292909, 115286634374⟩, ⟨240, 3, 3107911, 3350000, 67659306759, 65529548915⟩]),
  (20, [⟨252, 4, 2537824, 2705269, 0, 0⟩, ⟨237, 3, 2705270, 3103117, 117323292909, 115114763331⟩, ⟨240, 3, 3103118, 3350000, 67635306759, 65505566909⟩]),
  (21, [⟨237, 3, 2665680, 3002969, 145119279149, 142848643280⟩, ⟨241, 3, 3002970, 3350000, 98715288311, 96506920679⟩]),
  (22, [⟨243, 3, 2793536, 3332608, 130979265506, 128678315745⟩, ⟨240, 3, 3332609, 3350000, 38843320672, 36776892711⟩]),
  (23, [⟨241, 3, 2921392, 3350000, 98123288311, 95915364531⟩]),
  (24, [⟨242, 3, 3049248, 3350000, 100059283724, 97836152015⟩])
]

def group9 : List (ℕ × List AQInterval) := [
  (6, [⟨227, 5, 744624, 1328266, 53054716530, 49165811264⟩, ⟨224, 4, 1328267, 1716928, 118511035827, 115530626628⟩, ⟨234, 4, 1716929, 2160138, 70003023700, 67022614501⟩, ⟨216, 2, 2160139, 3350000, 367547527071, 365853643887⟩]),
  (7, [⟨227, 5, 872480, 1327353, 51602716530, 47714899901⟩, ⟨224, 4, 1327354, 1713496, 118407035827, 115426704602⟩, ⟨234, 4, 1713497, 2157113, 69899023700, 66918692475⟩, ⟨228, 3, 2157114, 2648991, 173491292909, 171240651373⟩, ⟨176, 0, 2648992, 3350000, 0, 0⟩]),
  (8, [⟨231, 5, 1000336, 1465171, 19254723824, 15413034814⟩, ⟨229, 4, 1465172, 1939554, 93971029754, 90990806493⟩, ⟨239, 4, 1939555, 2354912, 45623017667, 42642794406⟩, ⟨232, 3, 2354913, 2880138, 155099288311, 152848646775⟩, ⟨174, 0, 2880139, 3350000, 0, 0⟩]),
  (9, [⟨224, 4, 1128192, 1621407, 150699011656, 147621980675⟩, ⟨233, 4, 1621408, 2123048, 67731029754, 64770479933⟩, ⟨243, 4, 2123049, 2519295, 19383017667, 16422467846⟩, ⟨236, 3, 2519296, 3103146, 136751283724, 134500642188⟩, ⟨172, 0, 3103147, 3350000, 0, 0⟩]),
  (10, [⟨228, 4, 1256048, 1679023, 156410987858, 153258304103⟩, ⟨235, 4, 1679024, 2175488, 71123017667, 68123675781⟩, ⟨245, 4, 2175489, 2600843, 0, 0⟩, ⟨237, 3, 2600844, 3106573, 139439279149, 137172901860⟩, ⟨179, 0, 3106574, 3350000, 0, 0⟩]),
  (11, [⟨232, 4, 1383904, 1900363, 130170987858, 127037977543⟩, ⟨240, 4, 1900364, 2370196, 46707011656, 43707948677⟩, ⟨248, 4, 2370197, 2668851, 0, 0⟩, ⟨237, 3, 2668852, 3072456, 139427279149, 137160910857⟩, ⟨220, 2, 3072457, 3350000, 268343545566, 266779507086⟩]),
  (12, [⟨237, 4, 1511760, 2089947, 105502981977, 102370829376⟩, ⟨244, 4, 2089948, 2532349, 20467011656, 17487622117⟩, ⟨233, 3, 2532350, 2853803, 128947297517, 126743872237⟩, ⟨241, 3, 2853804, 3306660, 121155274587, 118888924289⟩, ⟨189, 0, 3306661, 3350000, 711104000000, 710570849776⟩]),
  (13, [⟨241, 4, 1639616, 2262009, 79262981977, 76150502816⟩, ⟨247, 4, 2262010, 2638687, 0, 0⟩, ⟨236, 3, 2638688, 3002569, 136711283724, 134460672178⟩, ⟨241, 3, 3002570, 3350000, 92123288311, 89919863031⟩]),
  (14, [⟨241, 4, 1767472, 2259987, 77990981977, 74879456498⟩, ⟨248, 4, 2259988, 2654728, 0, 0⟩, ⟨236, 3, 2654729, 2997121, 136667283724, 134416705167⟩, ⟨241, 3, 2997122, 3350000, 92119288311, 89915866030⟩]),
  (15, [⟨244, 4, 1895328, 2418778, 50306987858, 47233855577⟩, ⟨250, 4, 2418779, 2675540, 0, 0⟩, ⟨237, 3, 2675541, 3035524, 139195279149, 136929084799⟩, ⟨241, 3, 3035525, 3350000, 92107288311, 89903875027⟩]),
  (16, [⟨247, 4, 2023184, 2563420, 22610993768, 19576350653⟩, ⟨233, 3, 2563421, 2825631, 128907297517, 126703902227⟩, ⟨240, 3, 2825632, 3247889, 118203279149, 115952823551⟩, ⟨240, 3, 3247890, 3350000, 32639320672, 30577544160⟩]),
  (17, [⟨247, 4, 2151040, 2560372, 21466993768, 18433208367⟩, ⟨233, 3, 2560373, 2818796, 128863297517, 126659935216⟩, ⟨240, 3, 2818797, 3243591, 118071279149, 115820922518⟩, ⟨240, 3, 3243592, 3350000, 32639320672, 30577544160⟩]),
  (18, [⟨249, 4, 2278896, 2642427, 0, 0⟩, ⟨236, 3, 2642428, 2974846, 136199283724, 133949056050⟩, ⟨241, 3, 2974847, 3350000, 91971288311, 89767976993⟩]),
  (19, [⟨250, 4, 2406752, 2633029, 0, 0⟩, ⟨235, 3, 2633030, 2919714, 133555288311, 131320799389⟩, ⟨241, 3, 2919715, 3350000, 91875288311, 89672048969⟩]),
  (20, [⟨253, 4, 2534608, 2644471, 0, 0⟩, ⟨237, 3, 2644472, 3008496, 138083279149, 135817918521⟩, ⟨241, 3, 3008497, 3350000, 91743288311, 89540147936⟩]),
  (21, [⟨240, 3, 2662464, 3107092, 144527265506, 142216158132⟩, ⟨240, 3, 3107093, 3350000, 60915306759, 58790605229⟩]),
  (22, [⟨244, 3, 2790320, 3350000, 125775260989, 123464666444⟩]),
  (23, [⟨242, 3, 2918176, 3350000, 93407283724, 91189139352⟩]),
  (24, [⟨242, 3, 3046032, 3350000, 93023283724, 90805427256⟩])
]

def group10 : List (ℕ × List AQInterval) := [
  (5, [⟨223, 5, 616768, 1168912, 45482709276, 41577726371⟩, ⟨221, 4, 1168913, 1580791, 115895029754, 112898368974⟩, ⟨231, 4, 1580792, 2014900, 67547017667, 64550356887⟩, ⟨216, 2, 2014901, 3350000, 372735520955, 371019406184⟩]),
  (6, [⟨227, 5, 744624, 1302008, 13454716530, 9595501364⟩, ⟨225, 4, 1302009, 1771029, 89855029754, 86877892464⟩, ⟨236, 4, 1771030, 2209000, 43359011656, 40362458840⟩, ⟨201, 1, 2209001, 3350000, 538163767377, 537062642541⟩]),
  (7, [⟨227, 5, 872480, 1299942, 12002716530, 8144590001⟩, ⟨226, 4, 1299943, 1799107, 91343023700, 88346614836⟩, ⟨237, 4, 1799108, 2297622, 11911029754, 8992330978⟩, ⟨216, 2, 2297623, 3220514, 350327527071, 348646554582⟩, ⟨171, 0, 3220515, 3350000, 0, 0⟩]),
  (8, [⟨225, 4, 1000336, 1544958, 152866981977, 149699318217⟩, ⟨232, 4, 1544959, 2032482, 68659011656, 65643490165⟩, ⟨242, 4, 2032483, 2446539, 0, 0⟩, ⟨236, 3, 2446540, 3057391, 142443270039, 140147319611⟩, ⟨171, 0, 3057392, 3350000, 0, 0⟩]),
  (9, [⟨229, 4, 1128192, 1754744, 126826981977, 123678841707⟩, ⟨237, 4, 1754745, 2222337, 44335005668, 41319763084⟩, ⟨228, 3, 2222338, 2543767, 150611292909, 148377805653⟩, ⟨237, 3, 2543768, 3144664, 116403279149, 114154173101⟩, ⟨171, 0, 3144665, 3350000, 0, 0⟩]),
  (10, [⟨229, 4, 1256048, 1753033, 125682981977, 122535699421⟩, ⟨238, 4, 1753034, 2238513, 45554999705, 42520959389⟩, ⟨245, 4, 2238514, 2500081, 0, 0⟩, ⟨235, 3, 2500082, 2941983, 139779274587, 137498960945⟩, ⟨203, 1, 2941984, 3350000, 488011770463, 486957502003⟩]),
  (11, [⟨233, 4, 1383904, 1936991, 99642981977, 96515222911⟩, ⟨241, 4, 1936992, 2378911, 17851005668, 14855619463⟩, ⟨231, 3, 2378912, 2737218, 129779292909, 127561424445⟩, ⟨240, 3, 2737219, 3296737, 95567279149, 93333794892⟩, ⟨179, 0, 3296738, 3350000, 0, 0⟩]),
  (12, [⟨237, 4, 1511760, 2105552, 73602981977, 70494746401⟩, ⟨244, 4, 2105553, 2473133, 0, 0⟩, ⟨234, 3, 2473134, 2874797, 137151279149, 134886617288⟩, ⟨240, 3, 2874798, 3350000, 67283292909, 65112280821⟩]),
  (13, [⟨241, 4, 1639616, 2257554, 47562981977, 44474269891⟩, ⟨246, 4, 2257555, 2491705, 0, 0⟩, ⟨234, 3, 2491706, 2869921, 137083279149, 134818668271⟩, ⟨242, 3, 2869922, 3350000, 100643270039, 98378659161⟩]),
  (14, [⟨241, 4, 1767472, 2255482, 46290981977, 43203223573⟩, ⟨246, 4, 2255483, 2483758, 0, 0⟩, ⟨234, 3, 2483759, 2865166, 136987279149, 134722740247⟩, ⟨242, 3, 2865167, 3350000, 100547270039, 98282731137⟩]),
  (15, [⟨244, 4, 1895328, 2397428, 19006987858, 15957322752⟩, ⟨231, 3, 2397429, 2713646, 129695292909, 127477487424⟩, ⟨239, 3, 2713647, 3235800, 92955283724, 90737478239⟩, ⟨239, 3, 3235801, 3350000, 9435325319, 7404882359⟩]),
  (16, [⟨246, 4, 2023184, 2461821, 0, 0⟩, ⟨233, 3, 2461822, 2810182, 134323283724, 132074462581⟩, ⟨241, 3, 2810183, 3309031, 97775274587, 95526453444⟩, ⟨239, 3, 3309032, 3350000, 9435325319, 7404882359⟩]),
  (17, [⟨245, 4, 2151040, 2452794, 0, 0⟩, ⟨233, 3, 2452795, 2804817, 134151283724, 131902591538⟩, ⟨241, 3, 2804818, 3305202, 97603274587, 95354582401⟩, ⟨240, 3, 3305203, 3350000, 11679320672, 9633258920⟩]),
  (18, [⟨247, 4, 2278896, 2448696, 0, 0⟩, ⟨234, 3, 2448697, 2844790, 136199279149, 133935331050⟩, ⟨242, 3, 2844791, 3335483, 99759270039, 97495321940⟩, ⟨240, 3, 3335484, 3350000, 11679320672, 9633258920⟩]),
  (19, [⟨235, 3, 2406752, 2881117, 138075274587, 135796238519⟩, ⟨241, 3, 2881118, 3350000, 69475288311, 67288843369⟩]),
  (20, [⟨240, 3, 2534608, 3160181, 121607265506, 119313342402⟩, ⟨240, 3, 3160182, 3350000, 39339306759, 37230781835⟩]),
  (21, [⟨244, 3, 2662464, 3221802, 129203247544, 126849761301⟩, ⟨240, 3, 3221803, 3350000, 39315306759, 37206799829⟩]),
  (22, [⟨243, 3, 2790320, 3350000, 100175265506, 97897411044⟩]),
  (23, [⟨241, 3, 2918176, 3350000, 68687288311, 66501434172⟩]),
  (24, [⟨241, 3, 3046032, 3350000, 68363288311, 66177677091⟩])
]

def group11 : List (ℕ × List AQInterval) := [
  (4, [⟨218, 5, 488912, 1001640, 28346709276, 24454574087⟩, ⟨219, 4, 1001641, 1479322, 107771017667, 104744198943⟩, ⟨230, 4, 1479323, 1987755, 29215023700, 26265195304⟩, ⟨182, 0, 1987756, 3350000, 0, 0⟩]),
  (5, [⟨215, 4, 616768, 1177031, 163770993768, 160630515943⟩, ⟨224, 4, 1177032, 1690215, 83483011656, 80456375871⟩, ⟨234, 4, 1690216, 2150978, 3415023700, 484538854⟩, ⟨184, 0, 2150979, 3350000, 709500000000, 708968052375⟩]),
  (6, [⟨220, 4, 744624, 1402517, 139326987858, 136187112832⟩, ⟨229, 4, 1402518, 1887967, 59227005668, 56200597807⟩, ⟨224, 3, 1887968, 2352833, 168975283724, 166700482244⟩, ⟨182, 0, 2352834, 3350000, 0, 0⟩]),
  (7, [⟨222, 4, 872480, 1420739, 140918976126, 137742723230⟩, ⟨230, 4, 1420740, 1907687, 60358999705, 57313860090⟩, ⟨239, 4, 1907688, 2264261, 0, 0⟩, ⟨215, 2, 2264262, 3105287, 326459530140, 324805656615⟩, ⟨171, 0, 3105288, 3350000, 0, 0⟩]),
  (8, [⟨226, 4, 1000336, 1614330, 115118976126, 111962066780⟩, ⟨234, 4, 1614331, 2070897, 34558999705, 31533203640⟩, ⟨227, 3, 2070898, 2493348, 148331283724, 146071960083⟩, ⟨218, 2, 2493349, 3350000, 314183527071, 312529653546⟩]),
  (9, [⟨230, 4, 1128192, 1790068, 89318976126, 86181410330⟩, ⟨238, 4, 1790069, 2223953, 8758999705, 5752547190⟩, ⟨230, 3, 2223954, 2690357, 127691283724, 125447434923⟩, ⟨219, 2, 2690358, 3350000, 295499530140, 293868868875⟩]),
  (10, [⟨230, 4, 1256048, 1789225, 88046976126, 84910364012⟩, ⟨239, 4, 1789226, 2233744, 9674993768, 6650049419⟩, ⟨230, 3, 2233745, 2674699, 127679283724, 125435443920⟩, ⟨240, 3, 2674700, 3230806, 96019265506, 93744527005⟩, ⟨174, 0, 3230807, 3350000, 0, 0⟩]),
  (11, [⟨234, 4, 1383904, 1950053, 62246976126, 59129707562⟩, ⟨241, 4, 1950054, 2269466, 0, 0⟩, ⟨231, 3, 2269467, 2713709, 129951279149, 127692015488⟩, ⟨241, 3, 2713710, 3342333, 70491274587, 68262909623⟩, ⟨176, 0, 3342334, 3350000, 0, 0⟩]),
  (12, [⟨237, 4, 1511760, 2096182, 35322981977, 32243446831⟩, ⟨226, 3, 2096183, 2381151, 145959288311, 143715499490⟩, ⟨234, 3, 2381152, 2918198, 109311279149, 107067490328⟩, ⟨240, 3, 2918199, 3350000, 40595292909, 38444290149⟩]),
  (13, [⟨240, 4, 1639616, 2230856, 8390987858, 5349282098⟩, ⟨230, 3, 2230857, 2660836, 127543283724, 125299545886⟩, ⟨239, 3, 2660837, 3182086, 93347270039, 91088129337⟩, ⟨239, 3, 3182087, 3350000, 11323311391, 9249682831⟩]),
  (14, [⟨240, 4, 1767472, 2228141, 7246987858, 4206139812⟩, ⟨230, 3, 2228142, 2656431, 127447283724, 125203617862⟩, ⟨239, 3, 2656432, 3178435, 93215270039, 90956228304⟩, ⟨239, 3, 3178436, 3350000, 11323311391, 9249682831⟩]),
  (15, [⟨240, 4, 1895328, 2237223, 0, 0⟩, ⟨230, 3, 2237224, 2652146, 127315283724, 125071716829⟩, ⟨239, 3, 2652147, 3174921, 93043270039, 90784357261⟩, ⟨240, 3, 3174922, 3350000, 13435306759, 11346203359⟩]),
  (16, [⟨241, 4, 2023184, 2229824, 0, 0⟩, ⟨231, 3, 2229825, 2692162, 129267279149, 127008528317⟩, ⟨240, 3, 2692163, 3288529, 67867279149, 65654562967⟩, ⟨240, 3, 3288530, 3350000, 0, 0⟩]),
  (17, [⟨231, 3, 2151040, 2568430, 155303265506, 152984078826⟩, ⟨239, 3, 2568431, 3168321, 92559270039, 90300720140⟩, ⟨240, 3, 3168322, 3350000, 13435306759, 11346203359⟩]),
  (18, [⟨237, 3, 2278896, 2865328, 140531252007, 138182657133⟩, ⟨242, 3, 2865329, 3350000, 71919270039, 69676194980⟩]),
  (19, [⟨241, 3, 2406752, 3084596, 121815247544, 119467300454⟩, ⟨240, 3, 3084597, 3350000, 13431306759, 11342206358⟩]),
  (20, [⟨245, 3, 2534608, 3282924, 103079243101, 100732018770⟩, ⟨240, 3, 3282925, 3350000, 0, 0⟩]),
  (21, [⟨245, 3, 2662464, 3280528, 102011243101, 99664819503⟩, ⟨240, 3, 3280529, 3350000, 0, 0⟩]),
  (22, [⟨243, 3, 2790320, 3350000, 72143265506, 69886428036⟩]),
  (23, [⟨241, 3, 2918176, 3350000, 41807288311, 39641587452⟩]),
  (24, [⟨241, 3, 3046032, 3350000, 41483288311, 39317830371⟩])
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
    (hgo : checkGroup.go r h yB yT pB pT (r - h) grp = true) :
    checkGroup r h grp = true := by
  unfold checkGroup
  rw [hy, hp]
  exact hgo

def yB_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1550)) (.node (.leaf 3131) (.leaf 4756))) (.node (.node (.leaf 7914) (.leaf 11144)) (.node (.leaf 14447) (.leaf 19275)))) (.node (.node (.node (.leaf 24202) (.leaf 29239)) (.node (.leaf 35780) (.leaf 42454))) (.node (.node (.leaf 49263) (.leaf 57561)) (.node (.leaf 66015) (.leaf 74634))))) (.node (.node (.node (.node (.leaf 84717) (.leaf 94983)) (.node (.leaf 105435) (.leaf 117329))) (.node (.node (.leaf 129425) (.leaf 141730)) (.node (.leaf 155448) (.leaf 169388)))) (.node (.node (.node (.leaf 183554) (.leaf 199104)) (.node (.leaf 214891) (.leaf 230920))) (.node (.node (.leaf 248300) (.leaf 265930)) (.node (.leaf 283815) (.leaf 303015)))))) (.node (.node (.node (.node (.node (.leaf 322475) (.leaf 342200)) (.node (.leaf 363202) (.leaf 384472))) (.node (.node (.leaf 406017) (.leaf 428799)) (.node (.leaf 451858) (.leaf 475199)))) (.node (.node (.node (.leaf 499739) (.leaf 524561)) (.node (.leaf 549675) (.leaf 575945))) (.node (.node (.leaf 602506) (.leaf 629363)) (.node (.leaf 657338) (.leaf 685606))))) (.node (.node (.node (.node (.leaf 714180) (.leaf 743826)) (.node (.leaf 773774) (.leaf 804029))) (.node (.node (.leaf 835318) (.leaf 866908)) (.node (.leaf 898815) (.leaf 931707)))) (.node (.node (.node (.leaf 964909) (.leaf 998426)) (.node (.leaf 1032890) (.leaf 1067660))) (.node (.node (.leaf 1102755) (.leaf 1138745)) (.node (.leaf 1175050) (.leaf 1211676))))))) (.node (.node (.node (.node (.node (.node (.leaf 1249159) (.leaf 1286952)) (.node (.leaf 1325076) (.leaf 1364005))) (.node (.node (.leaf 1403253) (.leaf 1442828)) (.node (.leaf 1483170) (.leaf 1523826)))) (.node (.node (.node (.leaf 1564819) (.leaf 1606527)) (.node (.leaf 1648558) (.leaf 1690922))) (.node (.node (.leaf 1733963) (.leaf 1777322)) (.node (.leaf 1821024) (.leaf 1865351))))) (.node (.node (.node (.node (.leaf 1910005) (.leaf 1954998)) (.node (.leaf 2000578) (.leaf 2046480))) (.node (.node (.leaf 2092731) (.leaf 2139517)) (.node (.leaf 2186634) (.leaf 2234096)))) (.node (.node (.node (.leaf 2282055) (.leaf 2330340)) (.node (.leaf 2378980) (.leaf 2428065))) (.node (.node (.leaf 2477485) (.leaf 2527256)) (.node (.leaf 2577434) (.leaf 2627942)))))) (.node (.node (.node (.node (.node (.leaf 2678811) (.leaf 2730035)) (.node (.leaf 2781598) (.leaf 2833518))) (.node (.node (.leaf 2885755) (.leaf 2938327)) (.node (.leaf 2991219) (.leaf 3044424)))) (.node (.node (.node (.leaf 3097927) (.leaf 3151747)) (.node (.leaf 3205843) (.leaf 3260234))) (.node (.node (.leaf 3314906) (.leaf 3369851)) (.node (.leaf 3425055) (.leaf 3480538))))) (.node (.node (.node (.node (.leaf 3536258) (.leaf 3592235)) (.node (.leaf 3648456) (.leaf 3704912))) (.node (.node (.leaf 3761590) (.leaf 3818511)) (.node (.leaf 3875632) (.leaf 3932974)))) (.node (.node (.node (.leaf 3990525) (.leaf 4048275)) (.node (.leaf 4106212) (.leaf 4164358))) (.node (.node (.leaf 4222669) (.leaf 4281167)) (.node (.leaf 4339841) (.leaf 4398680)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4457674) (.leaf 4516813)) (.node (.leaf 4576087) (.leaf 4635487))) (.node (.node (.leaf 4695004) (.leaf 4754629)) (.node (.leaf 4814354) (.leaf 4874171)))) (.node (.node (.node (.leaf 4934072) (.leaf 4994050)) (.node (.leaf 5054098) (.leaf 5114209))) (.node (.node (.leaf 5174377) (.leaf 5234596)) (.node (.leaf 5294860) (.leaf 5355164))))) (.node (.node (.node (.node (.leaf 5415503) (.leaf 5475872)) (.node (.leaf 5536267) (.leaf 5596684))) (.node (.node (.leaf 5657119) (.leaf 5717569)) (.node (.leaf 5778031) (.leaf 5838502)))) (.node (.node (.node (.leaf 5898980) (.leaf 5959463)) (.node (.leaf 6019949) (.leaf 6080437))) (.node (.node (.leaf 6140926) (.leaf 6201415)) (.node (.leaf 6261904) (.leaf 6322393)))))) (.node (.node (.node (.node (.node (.leaf 6382882) (.leaf 6443371)) (.node (.leaf 6503860) (.leaf 6564349))) (.node (.node (.leaf 6624838) (.leaf 6685327)) (.node (.leaf 6745816) (.leaf 6806305)))) (.node (.node (.node (.leaf 6866794) (.leaf 6927283)) (.node (.leaf 6987772) (.leaf 7048261))) (.node (.node (.leaf 7108750) (.leaf 7169239)) (.node (.leaf 7229728) (.leaf 7290217))))) (.node (.node (.node (.node (.leaf 7350706) (.leaf 7411195)) (.node (.leaf 7471684) (.leaf 7532173))) (.node (.node (.leaf 7592662) (.leaf 7653151)) (.node (.leaf 7713640) (.leaf 7774129)))) (.node (.node (.node (.leaf 7834618) (.leaf 7895107)) (.node (.leaf 7955596) (.leaf 8016085))) (.node (.node (.leaf 8076574) (.leaf 8137063)) (.node (.leaf 8197552) (.leaf 8258041))))))) (.node (.node (.node (.node (.node (.node (.leaf 8318530) (.leaf 8379019)) (.node (.leaf 8439508) (.leaf 8499997))) (.node (.node (.leaf 8560486) (.leaf 8620975)) (.node (.leaf 8681464) (.leaf 8741953)))) (.node (.node (.node (.leaf 8802442) (.leaf 8862931)) (.node (.leaf 8923420) (.leaf 8983909))) (.node (.node (.leaf 9044398) (.leaf 9104887)) (.node (.leaf 9165376) (.leaf 9225865))))) (.node (.node (.node (.node (.leaf 9286354) (.leaf 9346843)) (.node (.leaf 9407332) (.leaf 9467821))) (.node (.node (.leaf 9528310) (.leaf 9588799)) (.node (.leaf 9649288) (.leaf 9709777)))) (.node (.node (.node (.leaf 9770266) (.leaf 9830755)) (.node (.leaf 9891244) (.leaf 9951733))) (.node (.node (.leaf 10012222) (.leaf 10072711)) (.node (.leaf 10133200) (.leaf 10193689)))))) (.node (.node (.node (.node (.node (.leaf 10254178) (.leaf 10314667)) (.node (.leaf 10375156) (.leaf 10435645))) (.node (.node (.leaf 10496134) (.leaf 10556623)) (.node (.leaf 10617112) (.leaf 10677601)))) (.node (.node (.node (.leaf 10738090) (.leaf 10798579)) (.node (.leaf 10859068) (.leaf 10919557))) (.node (.node (.leaf 10980046) (.leaf 11040535)) (.node (.leaf 11101024) (.leaf 11161513))))) (.node (.node (.node (.node (.leaf 11222002) (.leaf 11282491)) (.node (.leaf 11342980) (.leaf 11403469))) (.node (.node (.leaf 11463958) (.leaf 11524447)) (.node (.leaf 11584936) (.leaf 11645425)))) (.node (.node (.node (.leaf 11705914) (.leaf 11766403)) (.node (.leaf 11826892) (.leaf 11887381))) (.node (.node (.leaf 11947870) (.leaf 12008359)) (.node (.leaf 12068848) (.leaf 12129337))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 12189826) (.leaf 12250315)) (.node (.leaf 12310804) (.leaf 12371293))) (.node (.node (.leaf 12431782) (.leaf 12492271)) (.node (.leaf 12552760) (.leaf 12613249)))) (.node (.node (.node (.leaf 12673738) (.leaf 12734227)) (.node (.leaf 12794716) (.leaf 12855205))) (.node (.node (.leaf 12915694) (.leaf 12976183)) (.node (.leaf 13036672) (.leaf 13097161))))) (.node (.node (.node (.node (.leaf 13157650) (.leaf 13218139)) (.node (.leaf 13278628) (.leaf 13339117))) (.node (.node (.leaf 13399606) (.leaf 13460095)) (.node (.leaf 13520584) (.leaf 13581073)))) (.node (.node (.node (.leaf 13641562) (.leaf 13702051)) (.node (.leaf 13762540) (.leaf 13823029))) (.node (.node (.leaf 13883518) (.leaf 13944007)) (.node (.leaf 14004496) (.leaf 14064985)))))) (.node (.node (.node (.node (.node (.leaf 14125474) (.leaf 14185963)) (.node (.leaf 14246452) (.leaf 14306941))) (.node (.node (.leaf 14367430) (.leaf 14427919)) (.node (.leaf 14488408) (.leaf 14548897)))) (.node (.node (.node (.leaf 14609386) (.leaf 14669875)) (.node (.leaf 14730364) (.leaf 14790853))) (.node (.node (.leaf 14851342) (.leaf 14911831)) (.node (.leaf 14972320) (.leaf 15032809))))) (.node (.node (.node (.node (.leaf 15093298) (.leaf 15153787)) (.node (.leaf 15214276) (.leaf 15274765))) (.node (.node (.leaf 15335254) (.leaf 15395743)) (.node (.leaf 15456232) (.leaf 15516721)))) (.node (.node (.node (.leaf 15577210) (.leaf 15637699)) (.node (.leaf 15698188) (.leaf 15758677))) (.node (.node (.leaf 15819166) (.leaf 15879655)) (.node (.leaf 15940144) (.leaf 16000633))))))) (.node (.node (.node (.node (.node (.node (.leaf 16061122) (.leaf 16121611)) (.node (.leaf 16182100) (.leaf 16242589))) (.node (.node (.leaf 16303078) (.leaf 16363567)) (.node (.leaf 16424056) (.leaf 16484545)))) (.node (.node (.node (.leaf 16545034) (.leaf 16605523)) (.node (.leaf 16666012) (.leaf 16726501))) (.node (.node (.leaf 16786990) (.leaf 16847479)) (.node (.leaf 16907968) (.leaf 16968457))))) (.node (.node (.node (.node (.leaf 17028946) (.leaf 17089435)) (.node (.leaf 17149924) (.leaf 17210413))) (.node (.node (.leaf 17270902) (.leaf 17331391)) (.node (.leaf 17391880) (.leaf 17452369)))) (.node (.node (.node (.leaf 17512858) (.leaf 17573347)) (.node (.leaf 17633836) (.leaf 17694325))) (.node (.node (.leaf 17754814) (.leaf 17815303)) (.node (.leaf 17875792) (.leaf 17936281)))))) (.node (.node (.node (.node (.node (.leaf 17996770) (.leaf 18057259)) (.node (.leaf 18117748) (.leaf 18178237))) (.node (.node (.leaf 18238726) (.leaf 18299215)) (.node (.leaf 18359704) (.leaf 18420193)))) (.node (.node (.node (.leaf 18480682) (.leaf 18541171)) (.node (.leaf 18601660) (.leaf 18662149))) (.node (.node (.leaf 18722638) (.leaf 18783127)) (.node (.leaf 18843616) (.leaf 18904105))))) (.node (.node (.node (.node (.leaf 18964594) (.leaf 19025083)) (.node (.leaf 19085572) (.leaf 19146061))) (.node (.node (.leaf 19206550) (.leaf 19267039)) (.node (.leaf 19327528) (.leaf 19388017)))) (.node (.node (.node (.leaf 19448506) (.leaf 19508995)) (.node (.leaf 19569484) (.leaf 19629973))) (.node (.node (.leaf 19690462) (.leaf 19750951)) (.node (.leaf 19811440) (.leaf 19871929)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19932418) (.leaf 19992907)) (.node (.leaf 20053396) (.leaf 20113885))) (.node (.node (.leaf 20174374) (.leaf 20234863)) (.node (.leaf 20295352) (.leaf 20355841)))) (.node (.node (.node (.leaf 20416330) (.leaf 20476819)) (.node (.leaf 20537308) (.leaf 20597797))) (.node (.node (.leaf 20658286) (.leaf 20718775)) (.node (.leaf 20779264) (.leaf 20839753))))) (.node (.node (.node (.node (.leaf 20900242) (.leaf 20960731)) (.node (.leaf 21021220) (.leaf 21081709))) (.node (.node (.leaf 21142198) (.leaf 21202687)) (.node (.leaf 21263176) (.leaf 21323665)))) (.node (.node (.node (.leaf 21384154) (.leaf 21444643)) (.node (.leaf 21505132) (.leaf 21565621))) (.node (.node (.leaf 21626110) (.leaf 21686599)) (.node (.leaf 21747088) (.leaf 21807577)))))) (.node (.node (.node (.node (.node (.leaf 21868066) (.leaf 21928555)) (.node (.leaf 21989044) (.leaf 22049533))) (.node (.node (.leaf 22110022) (.leaf 22170511)) (.node (.leaf 22231000) (.leaf 22291489)))) (.node (.node (.node (.leaf 22351978) (.leaf 22412467)) (.node (.leaf 22472956) (.leaf 22533445))) (.node (.node (.leaf 22593934) (.leaf 22654423)) (.node (.leaf 22714912) (.leaf 22775401))))) (.node (.node (.node (.node (.leaf 22835890) (.leaf 22896379)) (.node (.leaf 22956868) (.leaf 23017357))) (.node (.node (.leaf 23077846) (.leaf 23138335)) (.node (.leaf 23198824) (.leaf 23259313)))) (.node (.node (.node (.leaf 23319802) (.leaf 23380291)) (.node (.leaf 23440780) (.leaf 23501269))) (.node (.node (.leaf 23561758) (.leaf 23622247)) (.node (.leaf 23682736) (.leaf 23743225))))))) (.node (.node (.node (.node (.node (.node (.leaf 23803714) (.leaf 23864203)) (.node (.leaf 23924692) (.leaf 23985181))) (.node (.node (.leaf 24045670) (.leaf 24106159)) (.node (.leaf 24166648) (.leaf 24227137)))) (.node (.node (.node (.leaf 24287626) (.leaf 24348115)) (.node (.leaf 24408604) (.leaf 24469093))) (.node (.node (.leaf 24529582) (.leaf 24590071)) (.node (.leaf 24650560) (.leaf 24711049))))) (.node (.node (.node (.node (.leaf 24771538) (.leaf 24832027)) (.node (.leaf 24892516) (.leaf 24953005))) (.node (.node (.leaf 25013494) (.leaf 25073983)) (.node (.leaf 25134472) (.leaf 25194961)))) (.node (.node (.node (.leaf 25255450) (.leaf 25315939)) (.node (.leaf 25376428) (.leaf 25436917))) (.node (.node (.leaf 25497406) (.leaf 25557895)) (.node (.leaf 25618384) (.leaf 25678873)))))) (.node (.node (.node (.node (.node (.leaf 25739362) (.leaf 25799851)) (.node (.leaf 25860340) (.leaf 25920829))) (.node (.node (.leaf 25981318) (.leaf 26041807)) (.node (.leaf 26102296) (.leaf 26162785)))) (.node (.node (.node (.leaf 26223274) (.leaf 26283763)) (.node (.leaf 26344252) (.leaf 26404741))) (.node (.node (.leaf 26465230) (.leaf 26525719)) (.node (.leaf 26586208) (.leaf 26646697))))) (.node (.node (.node (.node (.leaf 26707186) (.leaf 26767675)) (.node (.leaf 26828164) (.leaf 26888653))) (.node (.node (.leaf 26949142) (.leaf 27009631)) (.node (.leaf 27070120) (.leaf 27130609)))) (.node (.node (.node (.leaf 27191098) (.leaf 27251587)) (.node (.leaf 27312076) (.leaf 27372565))) (.node (.node (.leaf 27433054) (.leaf 27493543)) (.node (.leaf 27554032) (.leaf 27614521))))))))))
def yT_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24530) (.leaf 27336))) (.node (.node (.leaf 30373) (.leaf 33654)) (.node (.leaf 37189) (.leaf 40991)))) (.node (.node (.node (.leaf 45070) (.leaf 49440)) (.node (.leaf 54110) (.leaf 59095))) (.node (.node (.leaf 64404) (.leaf 70052)) (.node (.leaf 76048) (.leaf 82408))))) (.node (.node (.node (.node (.leaf 89140) (.leaf 96261)) (.node (.leaf 103779) (.leaf 111711))) (.node (.node (.leaf 120065) (.leaf 128859)) (.node (.leaf 138100) (.leaf 147807)))) (.node (.node (.node (.leaf 157987) (.leaf 168659)) (.node (.leaf 179830) (.leaf 191520))) (.node (.node (.leaf 203735) (.leaf 216496)) (.node (.leaf 229809) (.leaf 243694))))))) (.node (.node (.node (.node (.node (.node (.leaf 258158) (.leaf 273221)) (.node (.leaf 288889) (.leaf 305183))) (.node (.node (.leaf 322109) (.leaf 339687)) (.node (.leaf 357924) (.leaf 376840)))) (.node (.node (.node (.leaf 396441) (.leaf 416748)) (.node (.leaf 437767) (.leaf 459518))) (.node (.node (.leaf 482008) (.leaf 505257)) (.node (.leaf 529271) (.leaf 554071))))) (.node (.node (.node (.node (.leaf 579663) (.leaf 606067)) (.node (.leaf 633290) (.leaf 661352))) (.node (.node (.leaf 690259) (.leaf 720032)) (.node (.leaf 750677) (.leaf 782214)))) (.node (.node (.node (.leaf 814650) (.leaf 848005)) (.node (.leaf 882285) (.leaf 917511))) (.node (.node (.leaf 953689) (.leaf 990839)) (.node (.leaf 1028968) (.leaf 1068096)))))) (.node (.node (.node (.node (.node (.leaf 1108229) (.leaf 1149388)) (.node (.leaf 1191579) (.leaf 1234822))) (.node (.node (.leaf 1279124) (.leaf 1324504)) (.node (.leaf 1370969) (.leaf 1418538)))) (.node (.node (.node (.leaf 1467218) (.leaf 1517027)) (.node (.leaf 1567973) (.leaf 1620073))) (.node (.node (.leaf 1673335) (.leaf 1727776)) (.node (.leaf 1783404) (.leaf 1840235))))) (.node (.node (.node (.node (.leaf 1898278) (.leaf 1957548)) (.node (.leaf 2018054) (.leaf 2079811))) (.node (.node (.leaf 2142828) (.leaf 2207119)) (.node (.leaf 2272694) (.leaf 2339566)))) (.node (.node (.node (.leaf 2407745) (.leaf 2477244)) (.node (.leaf 2548073) (.leaf 2620244))) (.node (.node (.leaf 2693768) (.leaf 2768656)) (.node (.leaf 2844919) (.leaf 2922568)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3001613) (.leaf 3082064)) (.node (.leaf 3163931) (.leaf 3247223))) (.node (.node (.leaf 3331949) (.leaf 3418118)) (.node (.leaf 3505738) (.leaf 3594817)))) (.node (.node (.node (.leaf 3685363) (.leaf 3777383)) (.node (.leaf 3870884) (.leaf 3965873))) (.node (.node (.leaf 4062356) (.leaf 4160339)) (.node (.leaf 4259828) (.leaf 4360828))))) (.node (.node (.node (.node (.leaf 4463344) (.leaf 4567381)) (.node (.leaf 4672943) (.leaf 4780034))) (.node (.node (.leaf 4888658) (.leaf 4998818)) (.node (.leaf 5110517) (.leaf 5223758)))) (.node (.node (.node (.leaf 5338543) (.leaf 5454874)) (.node (.leaf 5572753) (.leaf 5692181))) (.node (.node (.leaf 5813159) (.leaf 5935688)) (.node (.leaf 6059768) (.leaf 6185399)))))) (.node (.node (.node (.node (.node (.leaf 6312581) (.leaf 6441314)) (.node (.leaf 6571598) (.leaf 6703433))) (.node (.node (.leaf 6836819) (.leaf 6971756)) (.node (.leaf 7108244) (.leaf 7246283)))) (.node (.node (.node (.leaf 7385873) (.leaf 7527014)) (.node (.leaf 7669706) (.leaf 7813949))) (.node (.node (.leaf 7959743) (.leaf 8107088)) (.node (.leaf 8255984) (.leaf 8406431))))) (.node (.node (.node (.node (.leaf 8558429) (.leaf 8711978)) (.node (.leaf 8867078) (.leaf 9023729))) (.node (.node (.leaf 9181931) (.leaf 9341684)) (.node (.leaf 9502988) (.leaf 9665843)))) (.node (.node (.node (.leaf 9830249) (.leaf 9996206)) (.node (.leaf 10163714) (.leaf 10332773))) (.node (.node (.leaf 10503383) (.leaf 10675544)) (.node (.leaf 10849256) (.leaf 11024519))))))) (.node (.node (.node (.node (.node (.node (.leaf 11201333) (.leaf 11379698)) (.node (.leaf 11559614) (.leaf 11741081))) (.node (.node (.leaf 11924099) (.leaf 12108668)) (.node (.leaf 12294788) (.leaf 12482459)))) (.node (.node (.node (.leaf 12671681) (.leaf 12862454)) (.node (.leaf 13054778) (.leaf 13248653))) (.node (.node (.leaf 13444079) (.leaf 13641056)) (.node (.leaf 13839584) (.leaf 14039663))))) (.node (.node (.node (.node (.leaf 14241293) (.leaf 14444474)) (.node (.leaf 14649206) (.leaf 14855489))) (.node (.node (.leaf 15063323) (.leaf 15272708)) (.node (.leaf 15483644) (.leaf 15696131)))) (.node (.node (.node (.leaf 15910169) (.leaf 16125758)) (.node (.leaf 16342898) (.leaf 16561589))) (.node (.node (.leaf 16781831) (.leaf 17003624)) (.node (.leaf 17226968) (.leaf 17451863)))))) (.node (.node (.node (.node (.node (.leaf 17678309) (.leaf 17906306)) (.node (.leaf 18135854) (.leaf 18366953))) (.node (.node (.leaf 18599603) (.leaf 18833804)) (.node (.leaf 19069556) (.leaf 19306859)))) (.node (.node (.node (.leaf 19545713) (.leaf 19786118)) (.node (.leaf 20028074) (.leaf 20271581))) (.node (.node (.leaf 20516639) (.leaf 20763248)) (.node (.leaf 21011408) (.leaf 21261119))))) (.node (.node (.node (.node (.leaf 21512381) (.leaf 21765194)) (.node (.leaf 22019558) (.leaf 22275473))) (.node (.node (.leaf 22532939) (.leaf 22791956)) (.node (.leaf 23052524) (.leaf 23314643)))) (.node (.node (.node (.leaf 23578313) (.leaf 23843534)) (.node (.leaf 24110306) (.leaf 24378629))) (.node (.node (.leaf 24648503) (.leaf 24919928)) (.node (.leaf 25192904) (.leaf 25467431))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 25743509) (.leaf 26021138)) (.node (.leaf 26300318) (.leaf 26581049))) (.node (.node (.leaf 26863331) (.leaf 27147164)) (.node (.leaf 27432548) (.leaf 27719483)))) (.node (.node (.node (.leaf 28007969) (.leaf 28298006)) (.node (.leaf 28589594) (.leaf 28882733))) (.node (.node (.leaf 29177423) (.leaf 29473664)) (.node (.leaf 29771456) (.leaf 30070799))))) (.node (.node (.node (.node (.leaf 30371693) (.leaf 30674138)) (.node (.leaf 30978134) (.leaf 31283681))) (.node (.node (.leaf 31590779) (.leaf 31899428)) (.node (.leaf 32209628) (.leaf 32521379)))) (.node (.node (.node (.leaf 32834681) (.leaf 33149534)) (.node (.leaf 33465938) (.leaf 33783893))) (.node (.node (.leaf 34103399) (.leaf 34424456)) (.node (.leaf 34747064) (.leaf 35071223)))))) (.node (.node (.node (.node (.node (.leaf 35396933) (.leaf 35724194)) (.node (.leaf 36053006) (.leaf 36383369))) (.node (.node (.leaf 36715283) (.leaf 37048748)) (.node (.leaf 37383764) (.leaf 37720331)))) (.node (.node (.node (.leaf 38058449) (.leaf 38398118)) (.node (.leaf 38739338) (.leaf 39082109))) (.node (.node (.leaf 39426431) (.leaf 39772304)) (.node (.leaf 40119728) (.leaf 40468703))))) (.node (.node (.node (.node (.leaf 40819229) (.leaf 41171306)) (.node (.leaf 41524934) (.leaf 41880113))) (.node (.node (.leaf 42236843) (.leaf 42595124)) (.node (.leaf 42954956) (.leaf 43316339)))) (.node (.node (.node (.leaf 43679273) (.leaf 44043758)) (.node (.leaf 44409794) (.leaf 44777381))) (.node (.node (.leaf 45146519) (.leaf 45517208)) (.node (.leaf 45889448) (.leaf 46263239))))))) (.node (.node (.node (.node (.node (.node (.leaf 46638581) (.leaf 47015474)) (.node (.leaf 47393918) (.leaf 47773913))) (.node (.node (.leaf 48155459) (.leaf 48538556)) (.node (.leaf 48923204) (.leaf 49309403)))) (.node (.node (.node (.leaf 49697153) (.leaf 50086454)) (.node (.leaf 50477306) (.leaf 50869709))) (.node (.node (.leaf 51263663) (.leaf 51659168)) (.node (.leaf 52056224) (.leaf 52454831))))) (.node (.node (.node (.node (.leaf 52854989) (.leaf 53256698)) (.node (.leaf 53659958) (.leaf 54064769))) (.node (.node (.leaf 54471131) (.leaf 54879044)) (.node (.leaf 55288508) (.leaf 55699523)))) (.node (.node (.node (.leaf 56112089) (.leaf 56526206)) (.node (.leaf 56941874) (.leaf 57359093))) (.node (.node (.leaf 57777863) (.leaf 58198184)) (.node (.leaf 58620056) (.leaf 59043479)))))) (.node (.node (.node (.node (.node (.leaf 59468453) (.leaf 59894978)) (.node (.leaf 60323054) (.leaf 60752681))) (.node (.node (.leaf 61183859) (.leaf 61616588)) (.node (.leaf 62050868) (.leaf 62486699)))) (.node (.node (.node (.leaf 62924081) (.leaf 63363014)) (.node (.leaf 63803498) (.leaf 64245533))) (.node (.node (.leaf 64689119) (.leaf 65134256)) (.node (.leaf 65580944) (.leaf 66029183))))) (.node (.node (.node (.node (.leaf 66478973) (.leaf 66930314)) (.node (.leaf 67383206) (.leaf 67837649))) (.node (.node (.leaf 68293643) (.leaf 68751188)) (.node (.leaf 69210284) (.leaf 69670931)))) (.node (.node (.node (.leaf 70133129) (.leaf 70596878)) (.node (.leaf 71062178) (.leaf 71529029))) (.node (.node (.leaf 71997431) (.leaf 72467384)) (.node (.leaf 72938888) (.leaf 73411943)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 73886549) (.leaf 74362706)) (.node (.leaf 74840414) (.leaf 75319673))) (.node (.node (.leaf 75800483) (.leaf 76282844)) (.node (.leaf 76766756) (.leaf 77252219)))) (.node (.node (.node (.leaf 77739233) (.leaf 78227798)) (.node (.leaf 78717914) (.leaf 79209581))) (.node (.node (.leaf 79702799) (.leaf 80197568)) (.node (.leaf 80693888) (.leaf 81191759))))) (.node (.node (.node (.node (.leaf 81691181) (.leaf 82192154)) (.node (.leaf 82694678) (.leaf 83198753))) (.node (.node (.leaf 83704379) (.leaf 84211556)) (.node (.leaf 84720284) (.leaf 85230563)))) (.node (.node (.node (.leaf 85742393) (.leaf 86255774)) (.node (.leaf 86770706) (.leaf 87287189))) (.node (.node (.leaf 87805223) (.leaf 88324808)) (.node (.leaf 88845944) (.leaf 89368631)))))) (.node (.node (.node (.node (.node (.leaf 89892869) (.leaf 90418658)) (.node (.leaf 90945998) (.leaf 91474889))) (.node (.node (.leaf 92005331) (.leaf 92537324)) (.node (.leaf 93070868) (.leaf 93605963)))) (.node (.node (.node (.leaf 94142609) (.leaf 94680806)) (.node (.leaf 95220554) (.leaf 95761853))) (.node (.node (.leaf 96304703) (.leaf 96849104)) (.node (.leaf 97395056) (.leaf 97942559))))) (.node (.node (.node (.node (.leaf 98491613) (.leaf 99042218)) (.node (.leaf 99594374) (.leaf 100148081))) (.node (.node (.leaf 100703339) (.leaf 101260148)) (.node (.leaf 101818508) (.leaf 102378419)))) (.node (.node (.node (.leaf 102939881) (.leaf 103502894)) (.node (.leaf 104067458) (.leaf 104633573))) (.node (.node (.leaf 105201239) (.leaf 105770456)) (.node (.leaf 106341224) (.leaf 106913543))))))) (.node (.node (.node (.node (.node (.node (.leaf 107487413) (.leaf 108062834)) (.node (.leaf 108639806) (.leaf 109218329))) (.node (.node (.leaf 109798403) (.leaf 110380028)) (.node (.leaf 110963204) (.leaf 111547931)))) (.node (.node (.node (.leaf 112134209) (.leaf 112722038)) (.node (.leaf 113311418) (.leaf 113902349))) (.node (.node (.leaf 114494831) (.leaf 115088864)) (.node (.leaf 115684448) (.leaf 116281583))))) (.node (.node (.node (.node (.leaf 116880269) (.leaf 117480506)) (.node (.leaf 118082294) (.leaf 118685633))) (.node (.node (.leaf 119290523) (.leaf 119896964)) (.node (.leaf 120504956) (.leaf 121114499)))) (.node (.node (.node (.leaf 121725593) (.leaf 122338238)) (.node (.leaf 122952434) (.leaf 123568181))) (.node (.node (.leaf 124185479) (.leaf 124804328)) (.node (.leaf 125424728) (.leaf 126046679)))))) (.node (.node (.node (.node (.node (.leaf 126670181) (.leaf 127295234)) (.node (.leaf 127921838) (.leaf 128549993))) (.node (.node (.leaf 129179699) (.leaf 129810956)) (.node (.leaf 130443764) (.leaf 131078123)))) (.node (.node (.node (.leaf 131714033) (.leaf 132351494)) (.node (.leaf 132990506) (.leaf 133631069))) (.node (.node (.leaf 134273183) (.leaf 134916848)) (.node (.leaf 135562064) (.leaf 136208831))))) (.node (.node (.node (.node (.leaf 136857149) (.leaf 137507018)) (.node (.leaf 138158438) (.leaf 138811409))) (.node (.node (.leaf 139465931) (.leaf 140122004)) (.node (.leaf 140779628) (.leaf 141438803)))) (.node (.node (.node (.leaf 142099529) (.leaf 142761806)) (.node (.leaf 143425634) (.leaf 144091013))) (.node (.node (.leaf 144757943) (.leaf 145426424)) (.node (.leaf 146096456) (.leaf 146768039))))))))))

theorem yTables_eq_lit : yTables = (yB_lit, yT_lit) := by decide +kernel
theorem yStats_eq_lit : yStats = (344322, 51263135, 17183254, 9093383233) := by decide +kernel

end Koala7000.Anchor25QCert
