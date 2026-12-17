import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate for KoalaBear 70.03 Bits (`Anchor25QCert.lean`)

Verifies by `decide +kernel` the single-bank `(D=274, w=82, u=34, A=4000000)` supporting-line
certificate covering all 258 active residual profiles (`1 ≤ h ≤ 3`, `2*h ≤ r ≤ 7`, `r - h ≤ d ≤ 24`)
over `1 ≤ a ≤ 3650`, `1641 ≤ m ≤ 3300`, and `max(0, 131071*d - r - (d+r)*3300) ≤ λ ≤ 3400000`.

1. Balanced binary tree `IntTree` of depth 9 (512 leaves) implementing O(w²) difference-array
   rank tables `buildWUTables w u`, proved exactly equal to `triRank S D w w u` for all `S < 313`.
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

def D_BIG : ℕ := 274
def W_BIG : ℕ := 82
def U_BIG : ℕ := 34
def L_BIG : ℕ := 356
def A_BIG : ℕ := 4000000
def T7000 : ℕ := 179409
def n7000 : ℕ := 262144
def b7000 : ℕ := 131071
def p7000 : ℕ := 2130706433
def mLo : ℕ := 1641
def mHi : ℕ := 3300
def aMax : ℕ := 3650
def hMax : ℕ := 3400000
def SMAX : ℕ := 313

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

/-! #### Exact Equivalence Proof `rankFromTables = triRank` for `S < SMAX`, `w ≤ 82`, `w ≤ D` -/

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

/-- Master equivalence: for `w ≤ 82`, `w ≤ D`, and `S < SMAX`, `rankFromTables` equals `triRank`! -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hw : w ≤ 82) (hwD : w ≤ D) (hS : S < SMAX) :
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

/-- Precomputed big-bank `(274, 82, 34)` tables and stats. -/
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
  (1, [⟨220, 19, 121169, 181476, 107702470831, 87428276527⟩, ⟨222, 19, 181477, 215763, 0, 0⟩, ⟨225, 18, 215764, 270460, 26559138980, 8797043991⟩, ⟨231, 18, 270461, 327758, 32610956265, 14176613304⟩, ⟨233, 17, 327759, 359715, 95159136863, 77326736591⟩, ⟨235, 17, 359716, 382960, 0, 0⟩, ⟨235, 16, 382961, 417081, 22283760845, 6794752022⟩, ⟨239, 16, 417082, 465321, 28507651765, 12614932178⟩, ⟨244, 16, 465322, 517377, 37627516476, 21232807608⟩, ⟨242, 14, 517378, 557864, 172840006416, 158109741461⟩, ⟨194, 0, 557865, 3400000, 0, 0⟩]),
  (2, [⟨234, 17, 248940, 362347, 93379108641, 75445350096⟩, ⟨235, 17, 362348, 378021, 0, 0⟩, ⟨234, 16, 378022, 399377, 20691788191, 5304017224⟩, ⟨238, 16, 399378, 451232, 26391678980, 10600197249⟩, ⟨243, 16, 451233, 505091, 34391543411, 18098072399⟩, ⟨247, 16, 505092, 541305, 41515436124, 24823975980⟩, ⟨246, 15, 541306, 571772, 0, 0⟩, ⟨249, 15, 571773, 608411, 0, 0⟩, ⟨249, 14, 608412, 658650, 57296171410, 43273374575⟩, ⟨253, 14, 658651, 706067, 67052076759, 52674998514⟩, ⟨228, 7, 706068, 861165, 556550044085, 548905195688⟩, ⟨185, 0, 861166, 3400000, 0, 0⟩]),
  (3, [⟨243, 16, 376711, 502205, 32879543411, 16587451721⟩, ⟨248, 16, 502206, 544446, 40403409509, 23615845652⟩, ⟨246, 15, 544447, 567190, 0, 0⟩, ⟨249, 15, 567191, 605231, 0, 0⟩, ⟨248, 14, 605232, 642706, 54516195195, 40582725880⟩, ⟨252, 14, 642707, 692069, 63452100339, 49164349614⟩, ⟨255, 14, 692070, 723766, 70508029793, 55956419878⟩, ⟨253, 13, 723767, 763421, 21252566729, 8705170064⟩, ⟨257, 13, 763422, 824489, 31076477985, 18196292520⟩, ⟨262, 13, 824490, 887874, 44472367868, 31178144969⟩, ⟨215, 3, 887875, 1792865, 799759171875, 796007762690⟩, ⟨165, 0, 1792866, 3400000, 0, 0⟩]),
  (4, [⟨247, 15, 504482, 538347, 104647659030, 88711990713⟩, ⟨247, 15, 538348, 575551, 0, 0⟩, ⟨252, 15, 575552, 633902, 0, 0⟩, ⟨252, 14, 633903, 688850, 62172100339, 47885517294⟩, ⟨255, 14, 688851, 719953, 68508029793, 53958244378⟩, ⟨257, 14, 719954, 744807, 0, 0⟩, ⟨255, 13, 744808, 792016, 25860522305, 13146818816⟩, ⟨259, 13, 792017, 848564, 35680433804, 22634831871⟩, ⟨263, 13, 848565, 895953, 46028345996, 32652892708⟩, ⟨261, 12, 895954, 926933, 130464576785, 117854245817⟩, ⟨263, 12, 926934, 986409, 17124779555, 5357750732⟩, ⟨268, 12, 986410, 1057307, 31644677595, 19492350862⟩, ⟨235, 6, 1057308, 1224180, 528138338694, 521594437385⟩, ⟨185, 0, 1224181, 3400000, 0, 0⟩]),
  (5, [⟨256, 14, 632253, 722420, 68060006416, 53425327016⟩, ⟨257, 14, 722421, 738031, 0, 0⟩, ⟨254, 13, 738032, 771459, 23272544506, 10642213369⟩, ⟨258, 13, 771460, 831962, 32572455875, 19610226294⟩, ⟨262, 13, 831963, 881649, 42124367868, 28832286932⟩, ⟨265, 13, 881650, 912070, 49404302439, 35866829902⟩, ⟨262, 12, 912071, 967129, 14204800041, 2515188402⟩, ⟨266, 12, 967130, 1027570, 25212718269, 13214678554⟩, ⟨271, 12, 1027571, 1090183, 39648616939, 27267654813⟩, ⟨268, 11, 1090184, 1160036, 18465057291, 7710264717⟩, ⟨273, 11, 1160037, 1238257, 34384963730, 23274244047⟩, ⟨235, 5, 1238258, 1544793, 574266611340, 568675515017⟩, ⟨179, 0, 1544794, 3400000, 0, 0⟩]),
  (6, [⟨263, 13, 760024, 889285, 42820345996, 29447819206⟩, ⟨265, 13, 889286, 907293, 47160302439, 33624876991⟩, ⟨261, 12, 907294, 945452, 11372820549, 0⟩, ⟨265, 12, 945453, 1010187, 21932738665, 10012116134⟩, ⟨270, 12, 1010188, 1075781, 35448637105, 23145092163⟩, ⟨273, 12, 1075782, 1105431, 43664576785, 31133429117⟩, ⟨269, 11, 1105432, 1173874, 21345038520, 10519123287⟩, ⟨274, 11, 1173875, 1249229, 36960945124, 25779982191⟩, ⟨278, 11, 1249230, 1296843, 49892871177, 38430278424⟩, ⟨274, 10, 1296844, 1386448, 42853282169, 32896821464⟩, ⟨263, 8, 1386449, 1490453, 249301771439, 240942324776⟩, ⟨190, 0, 1490454, 3400000, 0, 0⟩]),
  (7, [⟨268, 13, 887795, 902369, 50064237634, 36289689567⟩, ⟨268, 13, 902370, 907965, 0, 0⟩, ⟨262, 12, 907966, 958815, 13700800041, 2011648176⟩, ⟨268, 12, 958816, 1048115, 28940677595, 16790817586⟩, ⟨272, 12, 1048116, 1092680, 38984596831, 26530866347⟩, ⟨268, 11, 1092681, 1152784, 18093057291, 7338604074⟩, ⟨272, 11, 1152785, 1217919, 30032982376, 18994272059⟩, ⟨276, 11, 1217920, 1271389, 42144908048, 30823925687⟩, ⟨272, 10, 1271390, 1345918, 35801316256, 25975672201⟩, ⟨277, 10, 1345919, 1432694, 52897231259, 42745837325⟩, ⟨281, 10, 1432695, 1487118, 66965163931, 56555256592⟩, ⟨276, 9, 1487119, 1582842, 74385546276, 65364046947⟩, ⟨244, 5, 1582843, 1832769, 490882619804, 485398475671⟩, ⟨182, 0, 1832770, 3400000, 0, 0⟩]),
  (8, [⟨272, 12, 1015566, 1086228, 36788596831, 24336869648⟩, ⟨267, 11, 1086229, 1129488, 14929076084, 4246084883⟩, ⟨271, 11, 1129489, 1199256, 26429001059, 15461752758⟩, ⟨276, 11, 1199257, 1267762, 40704908048, 29385239327⟩, ⟨271, 10, 1267763, 1321184, 32305333334, 22545196127⟩, ⟨275, 10, 1321185, 1396806, 45505265166, 35484341227⟩, ⟨279, 10, 1396807, 1458091, 58857197505, 48577198215⟩, ⟨283, 10, 1458092, 1529547, 0, 0⟩, ⟨278, 9, 1529548, 1616966, 81597515724, 72457953000⟩, ⟨283, 9, 1616967, 1730124, 1557576936, 0⟩, ⟨279, 8, 1730125, 1849573, 131797771439, 123545517800⟩, ⟨190, 0, 1849574, 3400000, 0, 0⟩]),
  (9, [⟨278, 11, 1143337, 1281696, 44212871177, 32755460004⟩, ⟨272, 10, 1281697, 1337430, 35297316256, 25472131975⟩, ⟨276, 10, 1337431, 1409581, 48105248195, 38020025227⟩, ⟨280, 10, 1409582, 1467506, 60805180694, 50462061002⟩, ⟨274, 9, 1467507, 1531514, 66465576936, 57563180967⟩, ⟨278, 9, 1531515, 1613216, 81009515724, 71870489403⟩, ⟨282, 9, 1613217, 1678226, 95637455040, 86263648410⟩, ⟨286, 9, 1678227, 1784735, 12557530985, 3536637390⟩, ⟨292, 9, 1784736, 1870291, 35373439974, 25999633344⟩, ⟨274, 7, 1870292, 2000848, 177570079624, 170400637543⟩, ⟨192, 0, 2000849, 3400000, 0, 0⟩]),
  (10, [⟨280, 11, 1271108, 1286568, 0, 0⟩, ⟨273, 10, 1286569, 1352367, 38025299200, 28135388957⟩, ⟨278, 10, 1352368, 1436766, 53261214361, 43047827566⟩, ⟨281, 10, 1436767, 1488487, 0, 0⟩, ⟨275, 9, 1488488, 1549246, 69713561594, 60752219679⟩, ⟨279, 9, 1549247, 1627278, 83805500496, 74608356552⟩, ⟨283, 9, 1627279, 1723793, 1185576936, 0⟩, ⟨289, 9, 1723794, 1828977, 23037485304, 13840341360⟩, ⟨283, 8, 1828978, 1947542, 56213825701, 48228525604⟩, ⟨289, 8, 1947543, 2059435, 80681744497, 72377810071⟩, ⟨295, 8, 2059436, 2209617, 14293771439, 6148710824⟩, ⟨190, 0, 2209618, 3400000, 0, 0⟩]),
  (11, [⟨281, 10, 1398879, 1466960, 60061163931, 49657554766⟩, ⟨284, 10, 1466961, 1528075, 0, 0⟩, ⟨278, 9, 1528076, 1605383, 79437515724, 70299923460⟩, ⟨282, 9, 1605384, 1669472, 92733455040, 83362297584⟩, ⟨286, 9, 1669473, 1778725, 11493530985, 2473608024⟩, ⟨291, 9, 1778726, 1851629, 29001455040, 19688437101⟩, ⟨284, 8, 1851630, 1965308, 59881812095, 51843517571⟩, ⟨290, 8, 1965309, 2071034, 83677731083, 75322115870⟩, ⟨295, 8, 2071035, 2206567, 13717771439, 5573236280⟩, ⟨288, 7, 2206568, 2368787, 73122079624, 66047920231⟩, ⟨191, 0, 2368788, 3400000, 0, 0⟩]),
  (12, [⟨282, 9, 1526650, 1665016, 90977455040, 81607899495⟩, ⟨286, 9, 1665017, 1775506, 10777530985, 1758261195⟩, ⟨291, 9, 1775507, 1847221, 27453455040, 18141849264⟩, ⟨284, 8, 1847222, 1961604, 59413812095, 51375944504⟩, ⟨289, 8, 1961605, 2052435, 78581744497, 70279725796⟩, ⟨294, 8, 2052436, 2187184, 9053784961, 962846314⟩, ⟨287, 7, 2187185, 2342478, 68482091520, 61455573471⟩, ⟨294, 7, 2342479, 2531129, 16474091520, 9495017769⟩, ⟨193, 0, 2531130, 3400000, 0, 0⟩]),
  (13, [⟨290, 9, 1654421, 1831401, 22617470151, 13365416055⟩, ⟨283, 8, 1831402, 1935796, 55085825701, 47101554622⟩, ⟨288, 8, 1935797, 2032716, 73641757950, 65393335761⟩, ⟨293, 8, 2032717, 2163433, 4513798514, 0⟩, ⟨285, 7, 2163434, 2287936, 59662115373, 52730682966⟩, ⟨291, 7, 2287937, 2424554, 85310044085, 78095084378⟩, ⟨297, 7, 2424555, 2588510, 29362055904, 22241262291⟩, ⟨273, 5, 2588511, 2837647, 250838628286, 245604415110⟩, ⟨184, 0, 2837648, 3400000, 0, 0⟩]),
  (14, [⟨292, 9, 1782192, 1843875, 26529439974, 17163701283⟩, ⟨284, 8, 1843876, 1953322, 58141812095, 50105104886⟩, ⟨289, 8, 1953323, 2044521, 75809744497, 67510254553⟩, ⟨294, 8, 2044522, 2180450, 7529784961, 0⟩, ⟨286, 7, 2180451, 2310028, 63642103437, 56663485811⟩, ⟨292, 7, 2310029, 2439086, 88662032296, 81400996666⟩, ⟨298, 7, 2439087, 2603867, 33086044085, 25918725722⟩, ⟨289, 6, 2603868, 2790392, 116522338694, 110353934081⟩, ⟨263, 4, 2790393, 3186445, 361950899229, 357603995138⟩, ⟨178, 0, 3186446, 3400000, 0, 0⟩]),
  (15, [⟨292, 8, 1909963, 2067422, 83657704381, 75204671815⟩, ⟨296, 8, 2067423, 2208737, 13593757950, 5400114549⟩, ⟨288, 7, 2208738, 2354662, 71462079624, 64389434566⟩, ⟨294, 7, 2354663, 2521597, 15610091520, 8631805953⟩, ⟨285, 6, 2521598, 2679101, 97722379480, 91719953281⟩, ⟨292, 6, 2679102, 2851803, 129850308339, 123558979863⟩, ⟨298, 6, 2851804, 3045474, 84898308339, 78647987325⟩, ⟨195, 0, 3045475, 3400000, 907392000000, 906564231648⟩]),
  (16, [⟨299, 8, 2037734, 2235675, 21785717710, 13437765397⟩, ⟨289, 7, 2235676, 2373484, 74734067751, 67615113234⟩, ⟨295, 7, 2373485, 2539915, 19238079624, 12213075910⟩, ⟨285, 6, 2539916, 2674041, 97510379480, 91508146678⟩, ⟨291, 6, 2674042, 2827620, 124522318431, 118272676131⟩, ⟨297, 6, 2827621, 3023460, 79570318431, 73361683593⟩, ⟨286, 5, 3023461, 3245877, 187238602896, 181969760710⟩, ⟨192, 0, 3245878, 3400000, 0, 0⟩]),
  (17, [⟨286, 7, 2165505, 2297101, 62266103437, 55288741067⟩, ⟨293, 7, 2297102, 2443783, 88618020540, 81314127405⟩, ⟨298, 7, 2443784, 2593883, 30302044085, 23137265426⟩, ⟨288, 6, 2593884, 2753690, 110530348861, 104404509833⟩, ⟨294, 6, 2753691, 2953258, 65362348861, 59277714341⟩, ⟨302, 6, 2953259, 3181097, 29286328550, 23160489522⟩, ⟨290, 5, 3181098, 3400000, 143086611340, 137888858972⟩]),
  (18, [⟨295, 7, 2293276, 2459957, 93589997135, 86196163448⟩, ⟨300, 7, 2459958, 2622042, 36394020540, 29137768749⟩, ⟨289, 6, 2622043, 2774178, 114182338694, 108016068746⟩, ⟨295, 6, 2774179, 2973897, 69230338694, 63105076208⟩, ⟨303, 6, 2973898, 3198092, 33130318431, 26964048483⟩, ⟨291, 5, 3198093, 3400000, 147578602896, 142345940545⟩]),
  (19, [⟨302, 7, 2421047, 2638071, 41365997135, 34019804792⟩, ⟨290, 6, 2638072, 2793554, 117442328550, 111236069211⟩, ⟨296, 6, 2793555, 2993065, 72742328550, 66576846786⟩, ⟨303, 6, 2993066, 3194818, 32266318431, 26100836667⟩, ⟨291, 5, 3194819, 3400000, 146994602896, 141762473299⟩]),
  (20, [⟨305, 7, 2548818, 2706351, 0, 0⟩, ⟨293, 6, 2706352, 2917732, 59258359049, 53216468915⟩, ⟨301, 6, 2917733, 3151091, 22790338694, 16707441098⟩, ⟨289, 5, 3151092, 3363827, 136874619804, 131713419469⟩, ⟨289, 5, 3363828, 3400000, 73962662365, 69014158591⟩]),
  (21, [⟨293, 6, 2676589, 2843332, 126170298276, 119845606993⟩, ⟨299, 6, 2843333, 3042842, 82262298276, 75977662066⟩, ⟨305, 6, 3042843, 3223076, 38178298276, 31933877695⟩, ⟨291, 5, 3223077, 3400000, 145518602896, 140287819780⟩]),
  (22, [⟨301, 6, 2804360, 3063451, 87594278245, 81231684799⟩, ⟨306, 6, 3063452, 3266702, 0, 0⟩, ⟨289, 5, 3266703, 3400000, 73606662365, 68658483352⟩]),
  (23, [⟨307, 6, 2932131, 3238980, 41898278245, 35577370975⟩, ⟨290, 5, 3238981, 3400000, 78022653826, 73039287506⟩]),
  (24, [⟨312, 6, 3059902, 3353770, 0, 0⟩, ⟨290, 5, 3353771, 3400000, 77614653826, 72631659704⟩])
]

def group1 : List (ℕ × List AQInterval) := [
  (2, [⟨230, 12, 245639, 445402, 139504477625, 126524065077⟩, ⟨236, 12, 445403, 573925, 50268596831, 37804572518⟩, ⟨238, 11, 573926, 673222, 46125001059, 35139785082⟩, ⟨245, 11, 673223, 772777, 59100871177, 47629878426⟩, ⟨246, 10, 772778, 886399, 66281248195, 56179444171⟩, ⟨198, 0, 886400, 3400000, 987564000000, 986663094741⟩]),
  (3, [⟨242, 12, 373410, 624839, 56408477625, 43503869403⟩, ⟨243, 11, 624840, 744682, 54232908048, 42900898409⟩, ⟨244, 10, 744683, 848869, 61769282169, 51795565343⟩, ⟨250, 10, 848870, 946730, 75057180694, 64701059615⟩, ⟨250, 9, 946731, 1066950, 95037530985, 85941395010⟩, ⟨198, 0, 1066951, 3400000, 981172000000, 980276925843⟩]),
  (4, [⟨242, 12, 501181, 617729, 53000477625, 40098978351⟩, ⟨246, 11, 617730, 779767, 58072852828, 46535842369⟩, ⟨247, 10, 779768, 897968, 67705231259, 57540328727⟩, ⟨253, 10, 897969, 1007594, 0, 0⟩, ⟨253, 9, 1007595, 1114998, 102717485304, 93447653280⟩, ⟨259, 9, 1114999, 1249844, 31117530985, 22079706030⟩, ⟨197, 0, 1249845, 3400000, 968388000000, 967504588047⟩]),
  (5, [⟨249, 11, 628952, 804751, 60444798169, 48706173162⟩, ⟨250, 10, 804752, 941557, 73145180694, 62790803837⟩, ⟨256, 10, 941558, 1054310, 0, 0⟩, ⟨255, 9, 1054311, 1144191, 107341455040, 97956971436⟩, ⟨260, 9, 1144192, 1264713, 33489515724, 24393839523⟩, ⟨258, 8, 1264714, 1386664, 72725839330, 64775208382⟩, ⟨231, 4, 1386665, 1794061, 534578899229, 530074515245⟩, ⟨177, 0, 1794062, 3400000, 0, 0⟩]),
  (6, [⟨256, 10, 756723, 1002682, 83073080959, 72345714269⟩, ⟨261, 10, 1002683, 1124654, 4881163931, 0⟩, ⟨259, 9, 1124655, 1244483, 30613530985, 21576165804⟩, ⟨265, 9, 1244484, 1338591, 46069439974, 36685875918⟩, ⟨262, 8, 1338592, 1469210, 84521784961, 76362000631⟩, ⟨259, 7, 1469211, 1615629, 138594091520, 131503613799⟩, ⟨196, 0, 1615630, 3400000, 0, 0⟩]),
  (7, [⟨256, 10, 884494, 993848, 80217080959, 69492319655⟩, ⟨264, 10, 993849, 1151886, 9053113966, 0⟩, ⟨262, 9, 1151887, 1292631, 37493485304, 28283153874⟩, ⟨260, 8, 1292632, 1425493, 78289812095, 70234724873⟩, ⟨266, 8, 1425494, 1535561, 96181731083, 87814709096⟩, ⟨272, 8, 1535562, 1684849, 33165757950, 24954259992⟩, ⟨268, 7, 1684850, 1847687, 94390067751, 87253182048⟩, ⟨190, 0, 1847688, 3400000, 0, 0⟩]),
  (8, [⟨259, 9, 1012265, 1177519, 112137395076, 102529727685⟩, ⟨265, 9, 1177520, 1332803, 43537439974, 34156185735⟩, ⟨262, 8, 1332804, 1462850, 83681784961, 75522766921⟩, ⟨268, 8, 1462851, 1609424, 20761812095, 12759204791⟩, ⟨275, 8, 1609425, 1726538, 41717717710, 33351582430⟩, ⟨270, 7, 1726539, 1880527, 101134044085, 93904648934⟩, ⟨253, 5, 1880528, 2108767, 304138628286, 298855792185⟩, ⟨185, 0, 2108768, 3400000, 0, 0⟩]),
  (9, [⟨268, 9, 1140036, 1354400, 48217395076, 38668038705⟩, ⟨264, 8, 1354401, 1496256, 88593757950, 80331695799⟩, ⟨270, 8, 1496257, 1644688, 26153784961, 18047246839⟩, ⟨266, 7, 1644689, 1788213, 87194091520, 80150503449⟩, ⟨272, 7, 1788214, 1914219, 107546020540, 100224860337⟩, ⟨278, 7, 1914220, 2083149, 53522032296, 46293053131⟩, ⟨247, 4, 2083150, 2463133, 406738899229, 402351137285⟩, ⟨178, 0, 2463134, 3400000, 0, 0⟩]),
  (10, [⟨263, 8, 1267807, 1475018, 85021771439, 76812189206⟩, ⟨270, 8, 1475019, 1641905, 25577784961, 17471772295⟩, ⟨265, 7, 1641906, 1758328, 83726103437, 76729164182⟩, ⟨271, 7, 1758329, 1892548, 103434032296, 96159520909⟩, ⟨277, 7, 1892549, 2061590, 49542044085, 42359713736⟩, ⟨284, 7, 2061591, 2231718, 0, 0⟩, ⟨264, 5, 2231719, 2500259, 231750619804, 226502868838⟩, ⟨184, 0, 2500260, 3400000, 0, 0⟩]),
  (11, [⟨269, 8, 1395578, 1552872, 98329691099, 89814807983⟩, ⟨275, 8, 1552873, 1715730, 37817717710, 29455140205⟩, ⟨269, 7, 1715731, 1848972, 96262055904, 89080232766⟩, ⟨275, 7, 1848973, 2018520, 42390067751, 35300619048⟩, ⟨282, 7, 2018521, 2185866, 0, 0⟩, ⟨275, 6, 2185867, 2378556, 80414359049, 74353169354⟩, ⟨268, 5, 2378557, 2640522, 189082628286, 183904752021⟩, ⟨185, 0, 2640523, 3400000, 0, 0⟩]),
  (12, [⟨277, 8, 1523349, 1723908, 40801691099, 32339287901⟩, ⟨270, 7, 1723909, 1865841, 98662044085, 91434904016⟩, ⟨276, 7, 1865842, 2035882, 45126055904, 37990881582⟩, ⟨283, 7, 2035883, 2203656, 0, 0⟩, ⟨276, 6, 2203657, 2400670, 84038348861, 77936677160⟩, ⟨283, 6, 2400671, 2613170, 43370338694, 37268666993⟩, ⟨244, 3, 2613171, 3262428, 466271176965, 462842565618⟩, ⟨172, 0, 3262429, 3400000, 0, 0⟩]),
  (13, [⟨269, 7, 1651120, 1841337, 94802055904, 87621564651⟩, ⟨276, 7, 1841338, 2032796, 44458055904, 37323490965⟩, ⟨283, 7, 2032797, 2199431, 0, 0⟩, ⟨276, 6, 2199432, 2397238, 83762348861, 77660928941⟩, ⟨283, 6, 2397239, 2609946, 43094338694, 36992918774⟩, ⟨291, 6, 2609947, 2831953, 6434318431, 292401909⟩, ⟨198, 0, 2831954, 3400000, 917252000000, 916415236863⟩]),
  (14, [⟨275, 7, 1778891, 1927775, 110097985491, 102646603425⟩, ⟨281, 7, 1927776, 2112932, 58101997135, 50740537376⟩, ⟨286, 7, 2112933, 2253643, 2490020540, 0⟩, ⟨278, 6, 2253644, 2441166, 90690328550, 84508473723⟩, ⟨285, 6, 2441167, 2650056, 50214318431, 44032463604⟩, ⟨292, 6, 2650057, 2846942, 9846308339, 3664453512⟩, ⟨282, 5, 2846943, 3087871, 129478594474, 124231711970⟩, ⟨191, 0, 3087872, 3400000, 0, 0⟩]),
  (15, [⟨282, 7, 1906662, 2117244, 58961985491, 51557252241⟩, ⟨288, 7, 2117245, 2279604, 6965997135, 0⟩, ⟨279, 6, 2279605, 2459309, 93582318431, 87360901146⟩, ⟨285, 6, 2459310, 2646994, 49582318431, 43401040146⟩, ⟨292, 6, 2646995, 2843932, 9214308339, 3033030054⟩, ⟨282, 5, 2843933, 3080096, 129070594474, 123824084168⟩, ⟨269, 4, 3080097, 3400000, 205570912828, 201416289143⟩]),
  (16, [⟨289, 7, 2034433, 2273233, 7825985491, 467901057⟩, ⟨279, 6, 2273234, 2455753, 92718318431, 86497689330⟩, ⟨286, 6, 2455754, 2663326, 52350308339, 46129679238⟩, ⟨292, 6, 2663327, 2840723, 8470308339, 2289708768⟩, ⟨281, 5, 2840724, 3052657, 124406602896, 119195079202⟩, ⟨288, 5, 3052658, 3354361, 35566628286, 30528796992⟩, ⟨198, 0, 3354362, 3400000, 898076000000, 897256730169⟩]),
  (17, [⟨276, 6, 2162204, 2381691, 81814348861, 75714706004⟩, ⟨284, 6, 2381692, 2619478, 44570328550, 38430546693⟩, ⟨291, 6, 2619479, 2816567, 4094318431, 0⟩, ⟨281, 5, 2816568, 3048436, 123914602896, 118703528029⟩, ⟨288, 5, 3048437, 3288577, 94398586075, 89153057350⟩, ⟨271, 4, 3288578, 3400000, 164290926472, 160223747423⟩]),
  (18, [⟨284, 6, 2289975, 2515369, 105602268281, 99186888401⟩, ⟨289, 6, 2515370, 2763781, 0, 0⟩, ⟨279, 5, 2763782, 2990980, 115334619804, 110193069334⟩, ⟨286, 5, 2990981, 3239524, 85562602896, 80386514641⟩, ⟨290, 5, 3239525, 3400000, 0, 0⟩]),
  (19, [⟨290, 6, 2417746, 2704676, 60858268281, 54483706115⟩, ⟨276, 5, 2704677, 2886830, 102998645299, 97961379600⟩, ⟨283, 5, 2886831, 3156431, 72966628286, 67894678842⟩, ⟨291, 5, 3156432, 3400000, 47210602896, 42069501253⟩]),
  (20, [⟨295, 6, 2545517, 2861953, 13202278245, 6907548901⟩, ⟨282, 5, 2861954, 3060316, 125610594474, 120367240553⟩, ⟨288, 5, 3060317, 3341183, 34614628286, 29577665454⟩, ⟨290, 5, 3341184, 3400000, 0, 0⟩]),
  (21, [⟨295, 6, 2673288, 2854481, 11226278245, 4933351507⟩, ⟨282, 5, 2854482, 3055741, 124578594474, 119336181995⟩, ⟨288, 5, 3055742, 3337873, 34206628286, 29170037652⟩, ⟨290, 5, 3337874, 3400000, 0, 0⟩]),
  (22, [⟨282, 5, 2801059, 3051106, 123414594474, 118173243854⟩, ⟨289, 5, 3051107, 3362068, 37554619804, 32484024139⟩, ⟨290, 5, 3362069, 3400000, 0, 0⟩]),
  (23, [⟨289, 5, 2928830, 3287451, 91918577701, 86644754630⟩, ⟨290, 5, 3287452, 3400000, 0, 0⟩]),
  (24, [⟨291, 5, 3056601, 3400000, 43210602896, 38073150253⟩])
]

def group2 : List (ℕ × List AQInterval) := [
  (3, [⟨235, 9, 370109, 714734, 116837350691, 107063434860⟩, ⟨242, 9, 714735, 868597, 53213380220, 43605256704⟩, ⟨243, 8, 868598, 1026980, 101657717710, 93236902165⟩, ⟨250, 8, 1026981, 1190595, 43813731083, 35494481804⟩, ⟨228, 4, 1190596, 1648436, 480674892450, 476194945819⟩, ⟨176, 0, 1648437, 3400000, 0, 0⟩]),
  (4, [⟨236, 9, 497880, 720118, 115557336024, 105731067990⟩, ⟨245, 9, 720119, 932838, 0, 0⟩, ⟨246, 8, 932839, 1117882, 35237784961, 27122959960⟩, ⟨246, 7, 1117883, 1278444, 100802079624, 93702669151⟩, ⟨245, 6, 1278445, 1488160, 180122359049, 173970210731⟩, ⟨190, 0, 1488161, 3400000, 0, 0⟩]),
  (5, [⟨245, 9, 625651, 881695, 52997336024, 43228138350⟩, ⟨245, 8, 881696, 1053084, 103597691099, 95078002250⟩, ⟨252, 8, 1053085, 1216277, 46541704381, 38122530886⟩, ⟨251, 7, 1216278, 1385562, 113122020540, 105795773631⟩, ⟨258, 7, 1385563, 1571913, 63530020540, 56249013933⟩, ⟨208, 1, 1571914, 3400000, 817495727354, 815755081374⟩]),
  (6, [⟨248, 8, 753422, 1084598, 107245651559, 98578353362⟩, ⟨254, 8, 1084599, 1267576, 0, 0⟩, ⟨253, 7, 1267577, 1465935, 50646079624, 43592423962⟩, ⟨261, 7, 1465936, 1665496, 3154067751, 0⟩, ⟨248, 5, 1665497, 1922132, 237342628286, 232120726836⟩, ⟨186, 0, 1922133, 3400000, 0, 0⟩]),
  (7, [⟨248, 8, 881193, 1080566, 104929651559, 96264466133⟩, ⟨256, 8, 1080567, 1296139, 0, 0⟩, ⟨255, 7, 1296140, 1507183, 55206055904, 48061686102⟩, ⟨263, 7, 1507184, 1706067, 7930044085, 785674283⟩, ⟨260, 6, 1706068, 1911372, 101538328550, 95346577635⟩, ⟨221, 2, 1911373, 3310998, 645995453008, 643410169349⟩, ⟨160, 0, 3310999, 3400000, 0, 0⟩]),
  (8, [⟨256, 8, 1008964, 1244065, 48625651559, 40011829457⟩, ⟨254, 7, 1244066, 1429104, 117837985491, 110379542610⟩, ⟨260, 7, 1429105, 1598633, 66609997135, 59240775953⟩, ⟨266, 7, 1598634, 1754906, 14966008819, 7686534792⟩, ⟨262, 6, 1754907, 1953618, 107438308339, 101167425210⟩, ⟨269, 6, 1953619, 2161462, 67186298276, 60915415147⟩, ⟨194, 0, 2161463, 3400000, 0, 0⟩]),
  (9, [⟨257, 7, 1136735, 1455933, 122645950820, 115056607362⟩, ⟨262, 7, 1455934, 1679048, 4794055904, 0⟩, ⟨259, 6, 1679049, 1879649, 98110338694, 91958730428⟩, ⟨267, 6, 1879650, 2116862, 60574318431, 54383012694⟩, ⟨275, 6, 2116863, 2331802, 23394298276, 17163364399⟩, ⟨195, 0, 2331803, 3400000, 900864000000, 900042186816⟩]),
  (10, [⟨264, 7, 1264506, 1634171, 72597950820, 65054263650⟩, ⟨257, 6, 1634172, 1822214, 92158359049, 86086455890⟩, ⟨264, 6, 1822215, 2043165, 51406348861, 45334445702⟩, ⟨272, 6, 2043166, 2269927, 13742328550, 7630669536⟩, ⟨266, 5, 2269928, 2515349, 135406602896, 130185044452⟩, ⟨195, 0, 2515350, 3400000, 0, 0⟩]),
  (11, [⟨264, 7, 1392277, 1629076, 70441950820, 62900230461⟩, ⟨257, 6, 1629077, 1818513, 91946359049, 85874649287⟩, ⟨264, 6, 1818514, 2040099, 51194348861, 45122639099⟩, ⟨272, 6, 2040100, 2266946, 13466328550, 7354921317⟩, ⟨265, 5, 2266947, 2472842, 131646611340, 126459295112⟩, ⟨272, 5, 2472843, 2726054, 101514594474, 96293222129⟩, ⟨191, 0, 2726055, 3400000, 0, 0⟩]),
  (12, [⟨269, 7, 1520048, 1776036, 16677973889, 9269478520⟩, ⟨264, 6, 1776037, 1980540, 110442288244, 104095338061⟩, ⟨270, 6, 1980541, 2219383, 7402348861, 1370588351⟩, ⟨263, 5, 2219384, 2407261, 124510628286, 119391657828⟩, ⟨270, 5, 2407262, 2670291, 94110611340, 88957537328⟩, ⟨261, 4, 2670292, 2953371, 234482885686, 230202845871⟩, ⟨188, 0, 2953372, 3400000, 0, 0⟩]),
  (13, [⟨264, 6, 1647819, 1977201, 109306288244, 102960374377⟩, ⟨271, 6, 1977202, 2239250, 9898338694, 3827201825⟩, ⟨264, 5, 2239251, 2434589, 127762619804, 122609731891⟩, ⟨271, 5, 2434590, 2693742, 97402602896, 92215713601⟩, ⟨279, 5, 2693743, 3010229, 15618619804, 10568035255⟩, ⟨197, 0, 3010230, 3400000, 888352000000, 887541600888⟩]),
  (14, [⟨267, 6, 1775590, 2013860, 114994258354, 108534086999⟩, ⟨274, 6, 2013861, 2298201, 17514308339, 11325458379⟩, ⟨266, 5, 2298202, 2487525, 134198602896, 128978146450⟩, ⟨273, 5, 2487526, 2739192, 103958586075, 98704336240⟩, ⟨280, 5, 2739193, 3032574, 19038611340, 13954021760⟩, ⟨270, 4, 3032575, 3354223, 176070878939, 171819505668⟩, ⟨185, 0, 3354224, 3400000, 0, 0⟩]),
  (15, [⟨273, 6, 1903361, 2192603, 71202258354, 64782036251⟩, ⟨279, 6, 2192604, 2394065, 0, 0⟩, ⟨269, 5, 2394066, 2631182, 89962619804, 84844214941⟩, ⟨277, 5, 2631183, 2899788, 62974594474, 57788380244⟩, ⟨285, 5, 2899789, 3173052, 0, 0⟩, ⟨271, 4, 3173053, 3400000, 132430899229, 128293374758⟩]),
  (16, [⟨278, 6, 2031132, 2346280, 25114268281, 18772313579⟩, ⟨268, 5, 2346281, 2597342, 86354628286, 81270465639⟩, ⟨276, 5, 2597343, 2872982, 59126602896, 53974630882⟩, ⟨284, 5, 2872983, 3143618, 0, 0⟩, ⟨271, 4, 3143619, 3400000, 132358899229, 128221440440⟩]),
  (17, [⟨280, 6, 2158903, 2385093, 0, 0⟩, ⟨270, 5, 2385094, 2652376, 92410611340, 87259088153⟩, ⟨278, 5, 2652377, 2915603, 65154586075, 59935735189⟩, ⟨285, 5, 2915604, 3164908, 0, 0⟩, ⟨271, 4, 3164909, 3400000, 132254899229, 128117535314⟩]),
  (18, [⟨269, 5, 2286674, 2539620, 140370577701, 135052554293⟩, ⟨276, 5, 2539621, 2866606, 58050602896, 52899612463⟩, ⟨284, 5, 2866607, 3106645, 30866577701, 25648449317⟩, ⟨271, 4, 3106646, 3400000, 132110899229, 127973666678⟩]),
  (19, [⟨277, 5, 2414445, 2782987, 111258552746, 105876025965⟩, ⟨283, 5, 2782988, 3084547, 26826586075, 21642699907⟩, ⟨270, 4, 3084548, 3357926, 128002906022, 123894208651⟩, ⟨270, 4, 3357927, 3400000, 81134933308, 77168557884⟩]),
  (20, [⟨282, 5, 2542216, 2964836, 73722552746, 68374268181⟩, ⟨287, 5, 2964837, 3197761, 0, 0⟩, ⟨272, 4, 3197762, 3400000, 135534892450, 131369799784⟩]),
  (21, [⟨282, 5, 2669987, 2959732, 71950552746, 66603884688⟩, ⟨288, 5, 2959733, 3212033, 0, 0⟩, ⟨272, 4, 3212034, 3400000, 135162892450, 130998139141⟩]),
  (22, [⟨287, 5, 2797758, 3121689, 34414552746, 29102126904⟩, ⟨271, 4, 3121690, 3382306, 130998899229, 126862681100⟩, ⟨271, 4, 3382307, 3400000, 84826926472, 80832238457⟩]),
  (23, [⟨290, 5, 2925529, 3213940, 0, 0⟩, ⟨272, 4, 3213941, 3400000, 134194892450, 130031022199⟩]),
  (24, [⟨290, 5, 3053300, 3194919, 0, 0⟩, ⟨272, 4, 3194920, 3400000, 133582892450, 129419580496⟩])
]

def group3 : List (ℕ × List AQInterval) := [
  (2, [⟨229, 9, 242338, 577456, 92493306900, 82581805524⟩, ⟨232, 8, 577457, 803945, 75933757950, 67683244884⟩, ⟨241, 8, 803946, 999815, 22121744497, 13871231431⟩, ⟨224, 4, 999816, 1471580, 470874892450, 466403885869⟩, ⟨176, 0, 1471581, 3400000, 0, 0⟩]),
  (3, [⟨236, 9, 370109, 721622, 28573336024, 18826419144⟩, ⟨239, 8, 721623, 962554, 18589771439, 10440791798⟩, ⟨241, 7, 962555, 1155680, 89866055904, 82690067517⟩, ⟨226, 4, 1155681, 1520875, 432170906022, 427784731393⟩, ⟨180, 0, 1520876, 3400000, 0, 0⟩]),
  (4, [⟨234, 8, 497880, 760161, 142313625481, 133519177879⟩, ⟨242, 8, 760162, 1012234, 22561731083, 14261868941⟩, ⟨244, 7, 1012235, 1216192, 95986020540, 88675405947⟩, ⟨252, 7, 1216193, 1415521, 49102008819, 41791394226⟩, ⟨197, 0, 1415522, 3400000, 936804000000, 935949400551⟩]),
  (5, [⟨242, 8, 625651, 938606, 86477625481, 77734114270⟩, ⟨241, 7, 938607, 1150414, 89366055904, 82190523642⟩, ⟨250, 7, 1150415, 1376063, 44202032296, 36981555301⟩, ⟨249, 6, 1376064, 1578051, 134714318431, 128455378479⟩, ⟨198, 0, 1578052, 3400000, 936804000000, 935949400551⟩]),
  (6, [⟨249, 8, 753422, 1084037, 29397638490, 20753668350⟩, ⟨248, 7, 1084038, 1333306, 39734055904, 32603800434⟩, ⟨257, 7, 1333307, 1534698, 0, 0⟩, ⟨255, 6, 1534699, 1763921, 91286318431, 85066995672⟩, ⟨197, 0, 1763922, 3400000, 924396000000, 923552719749⟩]),
  (7, [⟨243, 7, 881193, 1108178, 152645950820, 145029239862⟩, ⟨251, 7, 1108179, 1390243, 45130020540, 37865799333⟩, ⟨259, 7, 1390244, 1567823, 0, 0⟩, ⟨256, 6, 1567824, 1783150, 93718308339, 87459941280⟩, ⟨252, 5, 1783151, 2005342, 202830594474, 197516796608⟩, ⟨192, 0, 2005343, 3400000, 0, 0⟩]),
  (8, [⟨251, 7, 1008964, 1308584, 104641939358, 97027195211⟩, ⟨258, 7, 1308585, 1546254, 0, 0⟩, ⟨256, 6, 1546255, 1780162, 93282308339, 87024339021⟩, ⟨264, 6, 1780163, 2002456, 55802288244, 49505183401⟩, ⟨246, 4, 2002457, 2372703, 277070906022, 272826221368⟩, ⟨182, 0, 2372704, 3400000, 0, 0⟩]),
  (9, [⟨258, 7, 1136735, 1471287, 55009939358, 47440472003⟩, ⟨253, 6, 1471288, 1706431, 85206338694, 79066502102⟩, ⟨262, 6, 1706432, 1960839, 49854308339, 43635956214⟩, ⟨270, 6, 1960840, 2170482, 12374288244, 6116800594⟩, ⟨250, 4, 2170483, 2546023, 246050906022, 241834519363⟩, ⟨182, 0, 2546024, 3400000, 0, 0⟩]),
  (10, [⟨263, 7, 1264506, 1594878, 2109962331, 0⟩, ⟨258, 6, 1594879, 1815691, 96990288244, 90655609648⟩, ⟨265, 6, 1815692, 2061203, 0, 0⟩, ⟨260, 5, 2061204, 2304363, 121602611340, 116424457751⟩, ⟨268, 5, 2304364, 2577150, 94522586075, 89276944231⟩, ⟨189, 0, 2577151, 3400000, 0, 0⟩]),
  (11, [⟨255, 6, 1392277, 1662077, 144670258354, 138183015068⟩, ⟨262, 6, 1662078, 1955072, 48694308339, 42477014424⟩, ⟨270, 6, 1955073, 2164870, 10998288244, 4742055850⟩, ⟨263, 5, 2164871, 2439139, 77974628286, 72898110294⟩, ⟨272, 5, 2439140, 2734145, 53934594474, 48756626984⟩, ⟨190, 0, 2734146, 3400000, 0, 0⟩]),
  (12, [⟨262, 6, 1520048, 1867938, 103330248466, 96844636283⟩, ⟨269, 6, 1867939, 2145000, 7698298276, 1481683075⟩, ⟨263, 5, 2145001, 2375483, 130514586075, 125236110529⟩, ⟨270, 5, 2375484, 2680844, 47154611340, 42044372939⟩, ⟨262, 4, 2680845, 2999295, 199370878939, 195098250243⟩, ⟨185, 0, 2999296, 3400000, 0, 0⟩]),
  (13, [⟨268, 6, 1647819, 2040629, 59902248466, 53456253476⟩, ⟨259, 5, 2040630, 2263423, 117766619804, 112622850742⟩, ⟨267, 5, 2263424, 2543240, 90154594474, 84943585289⟩, ⟨275, 5, 2543241, 2855807, 9930611340, 4854330533⟩, ⟨267, 4, 2855808, 3211846, 172262872210, 167990418666⟩, ⟨184, 0, 3211847, 3400000, 0, 0⟩]),
  (14, [⟨268, 6, 1775590, 2036149, 57926248466, 51482056082⟩, ⟨259, 5, 2036150, 2259028, 117434619804, 112291153609⟩, ⟨267, 5, 2259029, 2539895, 89662594474, 84452034116⟩, ⟨275, 5, 2539896, 2852948, 9726611340, 4650516632⟩, ⟨266, 4, 2852949, 3142449, 168158878939, 163914723390⟩, ⟨216, 1, 3142450, 3400000, 684367729057, 682754743342⟩]),
  (15, [⟨273, 6, 1903361, 2181051, 12598258354, 6231497750⟩, ⟨265, 5, 2181052, 2484162, 83170611340, 78027517343⟩, ⟨274, 5, 2484163, 2766231, 58526577701, 53283216482⟩, ⟨281, 5, 2766232, 3001886, 0, 0⟩, ⟨270, 4, 3001887, 3338082, 137138878939, 132923021385⟩, ⟨198, 0, 3338083, 3400000, 874764000000, 873965996541⟩]),
  (16, [⟨263, 5, 2031132, 2360773, 127546586075, 122270818087⟩, ⟨271, 5, 2360774, 2694370, 48902602896, 43759957726⟩, ⟨280, 5, 2694371, 2975292, 0, 0⟩, ⟨269, 4, 2975293, 3302587, 133106885686, 128919326127⟩, ⟨270, 4, 3302588, 3400000, 45010933308, 41077512003⟩]),
  (17, [⟨270, 5, 2158903, 2596958, 95690569354, 90382847073⟩, ⟨278, 5, 2596959, 2911786, 17574586075, 12399140044⟩, ⟨267, 4, 2911787, 3228887, 125430899229, 121299760508⟩, ⟨271, 4, 3228888, 3400000, 94554899229, 90451927139⟩]),
  (18, [⟨273, 5, 2286674, 2631643, 101766544489, 96362546992⟩, ⟨279, 5, 2631644, 2928124, 19602577701, 14394724901⟩, ⟨267, 4, 2928125, 3224422, 125238899229, 121107935660⟩, ⟨271, 4, 3224423, 3400000, 94410899229, 90308058503⟩]),
  (19, [⟨278, 5, 2414445, 2803723, 64542544489, 59172504586⟩, ⟨283, 5, 2803724, 3020528, 0, 0⟩, ⟨270, 4, 3020529, 3322109, 135774878939, 131560265694⟩, ⟨270, 4, 3322110, 3400000, 44994933308, 41061526599⟩]),
  (20, [⟨282, 5, 2542216, 2957548, 24894552746, 19590811524⟩, ⟨268, 4, 2957549, 3252071, 128222892450, 124064470156⟩, ⟨270, 4, 3252072, 3400000, 44970933308, 41037548493⟩]),
  (21, [⟨282, 5, 2669987, 2952511, 23122552746, 17820428031⟩, ⟨268, 4, 2952512, 3247874, 127778892450, 123620875195⟩, ⟨270, 4, 3247875, 3400000, 44926933308, 40993588632⟩]),
  (22, [⟨284, 5, 2797758, 2996532, 0, 0⟩, ⟨270, 4, 2996533, 3309381, 133934878939, 129721944234⟩, ⟨270, 4, 3309382, 3400000, 44854933308, 40921654314⟩]),
  (23, [⟨269, 4, 2925529, 3273040, 129902885686, 125718248976⟩, ⟨270, 4, 3273041, 3400000, 44750933308, 40817749188⟩]),
  (24, [⟨271, 4, 3053300, 3400000, 92330899229, 88229955983⟩])
]

def group4 : List (ℕ × List AQInterval) := [
  (4, [⟨232, 7, 494579, 799109, 169617916590, 161860817655⟩, ⟨240, 7, 799110, 1098507, 65565985491, 58155227742⟩, ⟨240, 6, 1098508, 1327507, 99818348861, 93702281855⟩, ⟨249, 6, 1327508, 1591495, 63598318431, 57404254050⟩, ⟨197, 0, 1591496, 3400000, 921060000000, 920219763015⟩]),
  (5, [⟨239, 7, 622350, 996951, 120657916590, 112945481415⟩, ⟨247, 7, 996952, 1264661, 16605985491, 9239891502⟩, ⟨247, 6, 1264662, 1541284, 59078338694, 52962337370⟩, ⟨257, 6, 1541285, 1805610, 25450298276, 19217488813⟩, ⟨194, 0, 1805611, 3400000, 0, 0⟩]),
  (6, [⟨246, 7, 750121, 1160881, 71697916590, 64030145175⟩, ⟨244, 6, 1160882, 1423926, 107914308339, 101642990979⟩, ⟨253, 6, 1423927, 1668421, 72254278245, 65905678714⟩, ⟨249, 5, 1668422, 1920557, 134054619804, 128895992014⟩, ⟨199, 0, 1920558, 3400000, 921060000000, 920219763015⟩]),
  (7, [⟨246, 7, 877892, 1158384, 69321916590, 61656312681⟩, ⟨245, 6, 1158385, 1443435, 109538298276, 103228779535⟩, ⟨254, 6, 1443436, 1737677, 18238328550, 12122568060⟩, ⟨251, 5, 1737678, 1964272, 139638602896, 134413183810⟩, ⟨259, 5, 1964273, 2242121, 111942577701, 106650487736⟩, ⟨188, 0, 2242122, 3400000, 0, 0⟩]),
  (8, [⟨245, 6, 1005663, 1340536, 162078238619, 155503101870⟩, ⟨252, 6, 1340537, 1644661, 68778288244, 62469346045⟩, ⟨260, 6, 1644662, 1873832, 0, 0⟩, ⟨256, 5, 1873833, 2161042, 102918602896, 97726681630⟩, ⟨251, 4, 2161043, 2574484, 202210899229, 198009717953⟩, ⟨181, 0, 2574485, 3400000, 0, 0⟩]),
  (9, [⟨252, 6, 1133434, 1539278, 121074228815, 114500723169⟩, ⟨258, 6, 1539279, 1813807, 25938288244, 19668426835⟩, ⟨254, 5, 1813808, 2100363, 97218619804, 92093595655⟩, ⟨263, 5, 2100364, 2394000, 71998586075, 66773491750⟩, ⟨242, 3, 2394001, 3055385, 359495171875, 356145393524⟩, ⟨173, 0, 3055386, 3400000, 0, 0⟩]),
  (10, [⟨257, 6, 1261205, 1711149, 76398238619, 69901263450⟩, ⟨250, 5, 1711150, 1921969, 136338611340, 131147014835⟩, ⟨257, 5, 1921970, 2180991, 105330594474, 100105740983⟩, ⟨265, 5, 2180992, 2494921, 26642611340, 21551085011⟩, ⟨259, 4, 2494922, 2847264, 185678872210, 181394179920⟩, ⟨184, 0, 2847265, 3400000, 0, 0⟩]),
  (11, [⟨257, 6, 1388976, 1708050, 74610238619, 68114894553⟩, ⟨264, 6, 1708051, 1927794, 0, 0⟩, ⟨258, 5, 1927795, 2202076, 107714586075, 102456909829⟩, ⟨266, 5, 2202077, 2517766, 29326602896, 24201815932⟩, ⟨258, 4, 2517767, 2839918, 137582906022, 133465469296⟩, ⟨196, 0, 2839919, 3400000, 872100000000, 871304426775⟩]),
  (12, [⟨262, 6, 1516747, 1857303, 30106248466, 23687434877⟩, ⟨256, 5, 1857304, 2148022, 101966602896, 96775550092⟩, ⟨264, 5, 2148023, 2407156, 73726577701, 68469350282⟩, ⟨272, 5, 2407157, 2695778, 0, 0⟩, ⟨263, 4, 2695779, 3066901, 110398899229, 106281473450⟩, ⟨192, 0, 3066902, 3400000, 0, 0⟩]),
  (13, [⟨251, 5, 1644518, 1939848, 137786602896, 132562873297⟩, ⟨259, 5, 1939849, 2219136, 109178577701, 103889009195⟩, ⟨267, 5, 2219137, 2535697, 31558594474, 26401039490⟩, ⟨275, 5, 2535698, 2762453, 0, 0⟩, ⟨265, 4, 2762454, 3122577, 117286885686, 113113757922⟩, ⟨232, 2, 3122578, 3400000, 450875463234, 448505492469⟩]),
  (14, [⟨257, 5, 1772289, 2068419, 151038552746, 145619736660⟩, ⟨264, 5, 2068420, 2401172, 72458577701, 67202507015⟩, ⟨272, 5, 2401173, 2687922, 0, 0⟩, ⟨262, 4, 2687923, 2941527, 151058878939, 146830322865⟩, ⟨270, 4, 2941528, 3345225, 90194878939, 86021846049⟩, ⟨197, 0, 3345226, 3400000, 859860000000, 859075592715⟩]),
  (15, [⟨263, 5, 1900060, 2277227, 116558544489, 111141052990⟩, ⟨270, 5, 2277228, 2592776, 38278569354, 33023221170⟩, ⟨259, 4, 2592777, 2831354, 140754899229, 136609781189⟩, ⟨266, 4, 2831355, 3145802, 120458878939, 116258237715⟩, ⟨270, 4, 3145803, 3400000, 45770906022, 41737224793⟩]),
  (16, [⟨268, 5, 2027831, 2457989, 79838544489, 74454550810⟩, ⟨275, 5, 2457990, 2746494, 1558569354, 0⟩, ⟨264, 4, 2746495, 3077099, 113494892450, 109349905774⟩, ⟨271, 4, 3077100, 3400000, 49130899229, 45069365183⟩]),
  (17, [⟨273, 5, 2155602, 2621023, 43118544489, 37768048630⟩, ⟨260, 4, 2621024, 2858994, 143658892450, 139486388665⟩, ⟨267, 4, 2858995, 3167100, 123222872210, 118995155406⟩, ⟨271, 4, 3167101, 3400000, 49058899229, 44997430865⟩]),
  (18, [⟨273, 5, 2283373, 2616417, 41510544489, 36161515528⟩, ⟨259, 4, 2616418, 2814407, 140174899229, 136030310294⟩, ⟨266, 4, 2814408, 3133826, 119538878939, 115339076985⟩, ⟨271, 4, 3133827, 3400000, 48954899229, 44893525739⟩]),
  (19, [⟨277, 5, 2411144, 2749157, 2706552746, 0⟩, ⟨264, 4, 2749158, 3064382, 112754892450, 108610580839⟩, ⟨271, 4, 3064383, 3400000, 48810899229, 44749657103⟩]),
  (20, [⟨277, 5, 2538915, 2732210, 0, 0⟩, ⟨264, 4, 2732211, 3060299, 112382892450, 108238920196⟩, ⟨271, 4, 3060300, 3400000, 48618899229, 44557832255⟩]),
  (21, [⟨264, 4, 2666686, 2961110, 153582865500, 149302967996⟩, ⟨271, 4, 2961111, 3348168, 91042872210, 86844511611⟩, ⟨270, 4, 3348169, 3400000, 1890933308, 0⟩]),
  (22, [⟨271, 4, 2794457, 3230848, 131342845500, 127010256436⟩, ⟨270, 4, 3230849, 3400000, 1846933308, 0⟩]),
  (23, [⟨274, 4, 2922228, 3400000, 97990852144, 93712932398⟩]),
  (24, [⟨271, 4, 3049999, 3400000, 47254899229, 43195076564⟩])
]

def group5 : List (ℕ × List AQInterval) := [
  (3, [⟨233, 7, 366808, 847124, 106173905289, 98433445794⟩, ⟨241, 7, 847125, 1102400, 3989973889, 0⟩, ⟨242, 6, 1102401, 1394189, 50926328550, 44780748432⟩, ⟨197, 0, 1394190, 3400000, 919908000000, 919068813927⟩]),
  (4, [⟨233, 7, 494579, 845756, 103797905289, 96059613300⟩, ⟨242, 7, 845757, 1113475, 4341962331, 0⟩, ⟨243, 6, 1113476, 1415266, 52690318431, 46506204873⟩, ⟨243, 5, 1415267, 1689709, 173002586075, 167685350851⟩, ⟨189, 0, 1689710, 3400000, 0, 0⟩]),
  (5, [⟨239, 7, 622350, 999963, 54225916590, 46574084007⟩, ⟨240, 6, 999964, 1297530, 100154288244, 93816723289⟩, ⟨249, 6, 1297531, 1587260, 10186318431, 4040979147⟩, ⟨248, 5, 1587261, 1867424, 136570586075, 131286585943⟩, ⟨189, 0, 1867425, 3400000, 0, 0⟩]),
  (6, [⟨238, 6, 750121, 1180378, 147906248466, 141379971827⟩, ⟨247, 6, 1180379, 1495000, 59526278245, 53189289832⟩, ⟨245, 5, 1495001, 1765632, 128594611340, 123410079299⟩, ⟨254, 5, 1765633, 2069687, 102870577701, 97586763668⟩, ⟨187, 0, 2069688, 3400000, 0, 0⟩]),
  (7, [⟨241, 6, 877892, 1202630, 150958219056, 144321841140⟩, ⟨249, 6, 1202631, 1526799, 62366258354, 55954096892⟩, ⟨246, 5, 1526800, 1792023, 130990602896, 125773072948⟩, ⟨254, 5, 1792024, 2065057, 102606577701, 97323004502⟩, ⟨224, 2, 2065058, 3400000, 558167449611, 555649891392⟩]),
  (8, [⟨247, 6, 1005663, 1392911, 108454219056, 101856615414⟩, ⟨254, 6, 1392912, 1673373, 18062268281, 11726746766⟩, ⟨251, 5, 1673374, 1986374, 94558602896, 89374308040⟩, ⟨260, 5, 1986375, 2321979, 19370611340, 14285718893⟩, ⟨195, 0, 2321980, 3400000, 877404000000, 876603588201⟩]),
  (9, [⟨252, 6, 1133434, 1554891, 64458228815, 57936371115⟩, ⟨247, 5, 1554892, 1813479, 132934594474, 127684559234⟩, ⟨255, 5, 1813480, 2141809, 55622611340, 50504648006⟩, ⟨265, 5, 2141810, 2433147, 32454569354, 27204534114⟩, ⟨212, 1, 2433148, 3400000, 701395729057, 699767209549⟩]),
  (10, [⟨257, 6, 1261205, 1697312, 20454238619, 14008298364⟩, ⟨252, 5, 1697313, 2007511, 96502594474, 91285794326⟩, ⟨261, 5, 2007512, 2341943, 21694602896, 16576778224⟩, ⟨255, 4, 2341944, 2706840, 135718899229, 131578375280⟩, ⟨193, 0, 2706841, 3400000, 0, 0⟩]),
  (11, [⟨257, 6, 1388976, 1692918, 18666238619, 12221929467⟩, ⟨253, 5, 1692919, 2029507, 98438586075, 93189371860⟩, ⟨262, 5, 2029508, 2363275, 23970594474, 18819961643⟩, ⟨255, 4, 2363276, 2681258, 135694899229, 131554397174⟩, ⟨246, 3, 2681259, 3154939, 310343166796, 307019694086⟩, ⟨180, 0, 3154940, 3400000, 0, 0⟩]),
  (12, [⟨253, 5, 1516747, 1932316, 144218544489, 138775820155⟩, ⟨260, 5, 1932317, 2253232, 66718569354, 61437276780⟩, ⟨268, 5, 2253233, 2525817, 0, 0⟩, ⟨259, 4, 2525818, 2880195, 105334899229, 101222093084⟩, ⟨249, 3, 2880196, 3400000, 250019182065, 246806456505⟩]),
  (13, [⟨259, 5, 1644518, 2131162, 109870536265, 104429136518⟩, ⟨266, 5, 2131163, 2438714, 32650561035, 27369990963⟩, ⟨257, 4, 2438715, 2739964, 141878885686, 137683323870⟩, ⟨265, 4, 2739965, 3139456, 81406885686, 77266489452⟩, ⟨215, 1, 3139457, 3400000, 647499730763, 645926603075⟩]),
  (14, [⟨259, 5, 1772289, 2127702, 108262536265, 102822603416⟩, ⟨267, 5, 2127703, 2450059, 33986552746, 28674517347⟩, ⟨257, 4, 2450060, 2735382, 141686885686, 137491499022⟩, ⟨265, 4, 2735383, 3135878, 81302885686, 77162584326⟩, ⟨251, 3, 3135879, 3400000, 221879187174, 218710775070⟩]),
  (15, [⟨264, 5, 1900060, 2300551, 71830536265, 66423838508⟩, ⟨271, 5, 2300552, 2565521, 0, 0⟩, ⟨260, 4, 2565522, 2903936, 108214892450, 104074722454⟩, ⟨269, 4, 2903937, 3317218, 50942885686, 46830280236⟩, ⟨252, 3, 3317219, 3400000, 189979197415, 186877255495⟩]),
  (16, [⟨268, 5, 2027831, 2452431, 33470544489, 28128850018⟩, ⟨257, 4, 2452432, 2726496, 141138885686, 136943998935⟩, ⟨265, 4, 2726497, 3128962, 80966885686, 76826890842⟩, ⟨271, 4, 3128963, 3400000, 14210899229, 10181220953⟩]),
  (17, [⟨272, 5, 2155602, 2548810, 0, 0⟩, ⟨260, 4, 2548811, 2896067, 107778892450, 103639120195⟩, ⟨269, 4, 2896068, 3310892, 50606885686, 46494586752⟩, ⟨271, 4, 3310893, 3400000, 0, 0⟩]),
  (18, [⟨271, 5, 2283373, 2536396, 0, 0⟩, ⟨260, 4, 2536397, 2892248, 107474892450, 103335397519⟩, ⟨269, 4, 2892249, 3307556, 50362885686, 46250809341⟩, ⟨271, 4, 3307557, 3400000, 0, 0⟩]),
  (19, [⟨259, 4, 2411144, 2776203, 145298872210, 141051016575⟩, ⟨267, 4, 2776204, 3178624, 85894872210, 81701207874⟩, ⟨271, 4, 3178625, 3400000, 13890899229, 9861512873⟩]),
  (20, [⟨265, 4, 2538915, 3034454, 120346858811, 116072872687⟩, ⟨273, 4, 3034455, 3400000, 61342858811, 57122699086⟩]),
  (21, [⟨268, 4, 2666686, 3079251, 126862838881, 122510183966⟩, ⟨271, 4, 3079252, 3400000, 13454899229, 9425910614⟩]),
  (22, [⟨273, 4, 2794457, 3270401, 98946832288, 94595585887⟩, ⟨271, 4, 3270402, 3400000, 0, 0⟩]),
  (23, [⟨274, 4, 2922228, 3400000, 61150852144, 56906539688⟩]),
  (24, [⟨271, 4, 3049999, 3400000, 12334899229, 8306932334⟩])
]

def group6 : List (ℕ × List AQInterval) := [
  (5, [⟨237, 6, 619049, 1086397, 114422199681, 107748452356⟩, ⟨245, 6, 1086398, 1406453, 0, 0⟩, ⟨244, 5, 1406454, 1711389, 108678577701, 103389465320⟩, ⟨241, 4, 1711390, 2069440, 210246885686, 205988955162⟩, ⟨187, 0, 2069441, 3400000, 0, 0⟩]),
  (6, [⟨242, 6, 746820, 1245513, 71274209344, 64675084069⟩, ⟨239, 5, 1245514, 1515547, 143986577701, 138665255597⟩, ⟨248, 5, 1515548, 1867768, 70570586075, 65346794443⟩, ⟨245, 4, 1867769, 2246535, 180326885686, 176096249682⟩, ⟨187, 0, 2246536, 3400000, 0, 0⟩]),
  (7, [⟨242, 6, 874591, 1244005, 69298209344, 62700886675⟩, ⟨240, 5, 1244006, 1537174, 145602569354, 140249314851⟩, ⟨249, 5, 1537175, 1888864, 72510577701, 67254459578⟩, ⟨258, 5, 1888865, 2199772, 0, 0⟩, ⟨225, 2, 2199773, 3400000, 504831453008, 502374946208⟩]),
  (8, [⟨247, 6, 1002362, 1384082, 26346219056, 19823518437⟩, ⟨245, 5, 1384083, 1726840, 109698569354, 104378068275⟩, ⟨254, 5, 1726841, 2060430, 36606577701, 31383213002⟩, ⟨249, 4, 2060431, 2393257, 150382885686, 146179566096⟩, ⟨225, 2, 2393258, 3400000, 478223459820, 475816083156⟩]),
  (9, [⟨245, 5, 1130133, 1617955, 153542528076, 148031406886⟩, ⟨252, 5, 1617956, 2010980, 32154594474, 26996495789⟩, ⟨262, 5, 2010981, 2280489, 0, 0⟩, ⟨255, 4, 2280490, 2649596, 126282872210, 122052363921⟩, ⟨196, 0, 2649597, 3400000, 861696000000, 860909917824⟩]),
  (10, [⟨251, 5, 1257904, 1812131, 119482519924, 113972723321⟩, ⟨257, 5, 1812132, 2165433, 0, 0⟩, ⟨251, 4, 2165434, 2508744, 114818899229, 110697441305⟩, ⟨261, 4, 2508745, 2888895, 102358858811, 98101282240⟩, ⟨192, 0, 2888896, 3400000, 0, 0⟩]),
  (11, [⟨251, 5, 1385675, 1809210, 117874519924, 112366190219⟩, ⟨259, 5, 1809211, 2210390, 0, 0⟩, ⟨253, 4, 2210391, 2577376, 120346885686, 116170966437⟩, ⟨262, 4, 2577377, 2987821, 63510878939, 59362188528⟩, ⟨197, 0, 2987822, 3400000, 855712000000, 854931376728⟩]),
  (12, [⟨256, 5, 1513446, 1979331, 81970519924, 76494943643⟩, ⟨263, 5, 1979332, 2282051, 0, 0⟩, ⟨255, 4, 2282052, 2636391, 125842872210, 121612765311⟩, ⟨264, 4, 2636392, 3039430, 69274865500, 65071877969⟩, ⟨251, 3, 3039431, 3400000, 218059171875, 214838418515⟩]),
  (13, [⟨260, 5, 1641217, 2135365, 44378528076, 38966991745⟩, ⟨250, 4, 2135366, 2392583, 152514878939, 148284994629⟩, ⟨258, 4, 2392584, 2795943, 93110878939, 88935185928⟩, ⟨268, 4, 2795944, 3212253, 39354865500, 35179172489⟩, ⟨251, 3, 3212254, 3400000, 183511187174, 180377776278⟩]),
  (14, [⟨260, 5, 1768988, 2131060, 42770528076, 37360458643⟩, ⟨250, 4, 2131061, 2387600, 152210878939, 147981271953⟩, ⟨258, 4, 2387601, 2792628, 92918878939, 88743361080⟩, ⟨268, 4, 2792629, 3209002, 39162865500, 34987347641⟩, ⟨252, 3, 3209003, 3400000, 187011182065, 183855935553⟩]),
  (15, [⟨264, 5, 1896759, 2267892, 5326536265, 0⟩, ⟨255, 4, 2267893, 2625808, 124922872210, 120693604581⟩, ⟨264, 4, 2625809, 3030008, 68534865500, 64332553034⟩, ⟨273, 4, 3030009, 3395663, 12162858811, 7987563541⟩, ⟨253, 3, 3395664, 3400000, 156107192291, 153017452627⟩]),
  (16, [⟨250, 4, 2024530, 2377867, 151394878939, 147166016349⟩, ⟨259, 4, 2377868, 2815717, 95002872210, 90800899101⟩, ⟨268, 4, 2815718, 3202762, 38614865500, 34439847554⟩, ⟨273, 4, 3202763, 3400000, 0, 0⟩]),
  (17, [⟨256, 4, 2152301, 2504282, 164958838881, 160571430890⟩, ⟨262, 4, 2504283, 2888166, 102214852144, 97933079054⟩, ⟨270, 4, 2888167, 3316928, 3158878939, 0⟩, ⟨254, 3, 3316929, 3400000, 159575187174, 156463611894⟩]),
  (18, [⟨261, 4, 2280072, 2728840, 137314832288, 132928584679⟩, ⟨268, 4, 2728841, 3196863, 37798865500, 33624591950⟩, ⟨274, 4, 3196864, 3400000, 0, 0⟩]),
  (19, [⟨265, 4, 2407843, 2925868, 107394832288, 103035879199⟩, ⟨272, 4, 2925869, 3361711, 7878865500, 3731886470⟩, ⟨254, 3, 3361712, 3400000, 159559187174, 156447626490⟩]),
  (20, [⟨269, 4, 2535614, 3102800, 77474832288, 73143173719⟩, ⟨274, 4, 3102801, 3400000, 0, 0⟩]),
  (21, [⟨269, 4, 2663385, 3099547, 76070832288, 71740454518⟩, ⟨274, 4, 3099548, 3400000, 0, 0⟩]),
  (22, [⟨273, 4, 2791156, 3257535, 46150832288, 41847749038⟩, ⟨274, 4, 3257536, 3400000, 0, 0⟩]),
  (23, [⟨276, 4, 2918927, 3400000, 14086838881, 9837063872⟩]),
  (24, [⟨276, 4, 3046698, 3398698, 12682838881, 8434344671⟩, ⟨275, 4, 3398699, 3400000, 0, 0⟩])
]

def group7 : List (ℕ × List AQInterval) := [
  (4, [⟨232, 6, 491278, 935120, 103062190069, 96363731716⟩, ⟨231, 5, 935121, 1266049, 131538602896, 126320573035⟩, ⟨241, 5, 1266050, 1644615, 60438602896, 55285434010⟩, ⟨230, 3, 1644616, 2344785, 358419171875, 355070375105⟩, ⟨173, 0, 2344786, 3400000, 0, 0⟩]),
  (5, [⟨237, 6, 619049, 1086917, 60522199681, 53897622631⟩, ⟨236, 5, 1086918, 1457263, 95898602896, 90713085625⟩, ⟨247, 5, 1457264, 1843817, 26678594474, 21525491270⟩, ⟨222, 2, 1843818, 3218764, 524903449611, 522416236476⟩, ⟨162, 0, 3218765, 3400000, 0, 0⟩]),
  (6, [⟨241, 6, 746820, 1221252, 17046219056, 10532002362⟩, ⟨241, 5, 1221253, 1582427, 104802561035, 99456170301⟩, ⟨250, 5, 1582428, 1910669, 32390569354, 27140592498⟩, ⟨247, 4, 1910670, 2320853, 151654872210, 147401218314⟩, ⟨184, 0, 2320854, 3400000, 0, 0⟩]),
  (7, [⟨235, 5, 874591, 1259591, 180338528076, 174802962235⟩, ⟨243, 5, 1259592, 1689491, 63634586075, 58417121809⟩, ⟨253, 5, 1689492, 2011865, 0, 0⟩, ⟨249, 4, 2011866, 2428268, 116526885686, 112354451232⟩, ⟨187, 0, 2428269, 3400000, 0, 0⟩]),
  (8, [⟨241, 5, 1002362, 1472938, 146278519924, 140744278670⟩, ⟨249, 5, 1472939, 1883732, 29806577701, 24589416302⟩, ⟨245, 4, 1883733, 2205566, 146158885686, 141959419440⟩, ⟨254, 4, 2205567, 2638930, 89514878939, 85342466379⟩, ⟨186, 0, 2638931, 3400000, 0, 0⟩]),
  (9, [⟨247, 5, 1130133, 1658376, 112214511810, 106681737454⟩, ⟨254, 5, 1658377, 2028298, 0, 0⟩, ⟨249, 4, 2028299, 2408400, 116458885686, 112286513265⟩, ⟨259, 4, 2408401, 2844813, 62554872210, 58382499789⟩, ⟨185, 0, 2844814, 3400000, 0, 0⟩]),
  (10, [⟨251, 5, 1257904, 1824344, 74998519924, 69529303850⟩, ⟨243, 4, 1824345, 2119200, 140930899229, 136785620633⟩, ⟨251, 4, 2119201, 2468673, 121634872210, 117408604059⟩, ⟨260, 4, 2468674, 2868466, 65238865500, 61039559810⟩, ⟨194, 0, 2868467, 3400000, 837540000000, 836775954135⟩]),
  (11, [⟨251, 5, 1385675, 1821858, 73390519924, 67922770748⟩, ⟨259, 5, 1821859, 2099644, 0, 0⟩, ⟨251, 4, 2099645, 2465193, 121442872210, 117216779211⟩, ⟨260, 4, 2465194, 2865319, 65094865500, 60895691174⟩, ⟨251, 3, 2865320, 3400000, 226299156675, 223015421575⟩]),
  (12, [⟨255, 5, 1513446, 1969838, 36326528076, 30922337182⟩, ⟨247, 4, 1969839, 2257495, 150594872210, 146342185299⟩, ⟨255, 4, 2257496, 2652867, 91742872210, 87543873036⟩, ⟨265, 4, 2652868, 3060999, 38146858811, 33947859637⟩, ⟨232, 2, 3061000, 3400000, 383375463234, 381067069344⟩]),
  (13, [⟨259, 5, 1641217, 2077288, 0, 0⟩, ⟨251, 4, 2077289, 2458526, 120894872210, 116669279124⟩, ⟨260, 4, 2458527, 2859306, 64658865500, 60460088915⟩, ⟨269, 4, 2859307, 3223783, 8446858811, 4274953462⟩, ⟨234, 2, 3223784, 3400000, 391723456411, 389382549931⟩]),
  (14, [⟨258, 5, 1768988, 2065609, 0, 0⟩, ⟨252, 4, 2065610, 2484074, 122938865500, 118686922985⟩, ⟨261, 4, 2484075, 2880994, 66926858811, 62701605082⟩, ⟨270, 4, 2880995, 3251468, 0, 0⟩, ⟨251, 3, 3251469, 3400000, 124699202545, 121675531675⟩]),
  (15, [⟨251, 4, 1896759, 2349935, 158182845500, 153825771646⟩, ⟨259, 4, 2349936, 2826136, 61494872210, 57323466774⟩, ⟨269, 4, 2826137, 3217222, 7898858811, 3727453375⟩, ⟨253, 3, 3217223, 3400000, 164935176965, 161781459384⟩]),
  (16, [⟨257, 4, 2024530, 2578343, 132866832288, 128484642367⟩, ⟨264, 4, 2578344, 3024774, 34282865500, 30111799421⟩, ⟨272, 4, 3024775, 3285990, 0, 0⟩, ⟨252, 3, 3285991, 3400000, 127939197415, 124893851485⟩]),
  (17, [⟨257, 4, 2152301, 2574960, 131594832288, 127213802749⟩, ⟨265, 4, 2574961, 3045433, 36258858811, 32061581965⟩, ⟨273, 4, 3045434, 3296631, 0, 0⟩, ⟨252, 3, 3296632, 3400000, 127939197415, 124893851485⟩]),
  (18, [⟨262, 4, 2280072, 2767664, 103926825722, 99547076982⟩, ⟨269, 4, 2767665, 3208076, 6558858811, 2388675790⟩, ⟨253, 3, 3208077, 3400000, 164855176965, 161701532364⟩]),
  (19, [⟨266, 4, 2407843, 2939116, 74226825722, 69874170807⟩, ⟨272, 4, 2939117, 3269363, 0, 0⟩, ⟨253, 3, 3269364, 3400000, 131199192291, 128132174950⟩]),
  (20, [⟨269, 4, 2535614, 3097705, 42494832288, 38195084224⟩, ⟨274, 4, 3097706, 3278250, 0, 0⟩, ⟨253, 3, 3278251, 3400000, 131187192291, 128120185897⟩]),
  (21, [⟨269, 4, 2663385, 3093986, 41090832288, 36792365023⟩, ⟨273, 4, 3093987, 3267374, 0, 0⟩, ⟨253, 3, 3267375, 3400000, 131163192291, 128096207791⟩]),
  (22, [⟨272, 4, 2791156, 3234966, 9466838881, 5221278467⟩, ⟨253, 3, 3234967, 3400000, 131119192291, 128052247930⟩]),
  (23, [⟨273, 4, 2918927, 3246260, 0, 0⟩, ⟨253, 3, 3246261, 3400000, 131051192291, 127984309963⟩]),
  (24, [⟨273, 4, 3046698, 3234895, 0, 0⟩, ⟨253, 3, 3234896, 3400000, 130955192291, 127888397539⟩])
]

def group8 : List (ℕ × List AQInterval) := [
  (3, [⟨231, 6, 363507, 922653, 40014199681, 33408331054⟩, ⟨233, 5, 922654, 1347136, 84682586075, 79445920771⟩, ⟨234, 4, 1347137, 1766305, 196674878939, 192404709669⟩, ⟨185, 0, 1766306, 3400000, 0, 0⟩]),
  (4, [⟨231, 6, 491278, 921461, 38038199681, 31434133660⟩, ⟨234, 5, 921462, 1370560, 86046577701, 80778111362⟩, ⟨245, 5, 1370561, 1738293, 17594569354, 12358090149⟩, ⟨197, 0, 1738294, 3400000, 883200000000, 882394300800⟩]),
  (5, [⟨232, 5, 619049, 1148355, 166610511810, 161028114703⟩, ⟨240, 5, 1148356, 1568437, 52326569354, 47058405882⟩, ⟨239, 4, 1568438, 1939783, 169642872210, 165372808761⟩, ⟨196, 0, 1939784, 3400000, 871424000000, 870629043456⟩]),
  (6, [⟨238, 5, 746820, 1340546, 132706503736, 127125573527⟩, ⟨245, 5, 1340547, 1733419, 16998569354, 11762633850⟩, ⟨243, 4, 1733420, 2124205, 140202872210, 135959665401⟩, ⟨195, 0, 2124206, 3400000, 859648000000, 858863786112⟩]),
  (7, [⟨238, 5, 874591, 1339177, 130934503736, 125355190034⟩, ⟨247, 5, 1339178, 1769905, 19738552746, 14439515085⟩, ⟨244, 4, 1769906, 2141808, 142554865500, 138285028289⟩, ⟨239, 3, 2141809, 2728511, 288995156675, 285654227149⟩, ⟨177, 0, 2728512, 3400000, 0, 0⟩]),
  (8, [⟨242, 5, 1002362, 1509953, 94346511810, 88830037537⟩, ⟨250, 5, 1509954, 1843995, 0, 0⟩, ⟨246, 4, 1843996, 2273542, 108238878939, 104049385410⟩, ⟨241, 3, 2273543, 2842464, 262131161729, 258833180933⟩, ⟨179, 0, 2842465, 3400000, 0, 0⟩]),
  (9, [⟨247, 5, 1130133, 1664810, 59018511810, 53534265505⟩, ⟨240, 4, 1664811, 1998384, 132842892450, 128680255561⟩, ⟨250, 4, 1998385, 2459344, 78798878939, 74636242050⟩, ⟨245, 3, 2459345, 3061320, 241891156675, 238593197773⟩, ⟨178, 0, 3061321, 3400000, 0, 0⟩]),
  (10, [⟨251, 5, 1257904, 1804360, 22426519924, 17005262657⟩, ⟨245, 4, 1804361, 2233228, 105682885686, 101520343671⟩, ⟨256, 4, 2233229, 2692597, 54234865500, 50045598209⟩, ⟨228, 2, 2692598, 3400000, 396551463234, 394231049538⟩]),
  (11, [⟨251, 5, 1385675, 1801027, 20818519924, 15398729555⟩, ⟨245, 4, 1801028, 2229884, 105538885686, 101376475035⟩, ⟨256, 4, 2229885, 2689741, 54042865500, 49853773361⟩, ⟨247, 3, 2689742, 3111664, 215003161729, 211748173451⟩, ⟨189, 0, 3111665, 3400000, 0, 0⟩]),
  (12, [⟨240, 4, 1513446, 1909670, 169914865500, 165620069129⟩, ⟨249, 4, 1909671, 2350949, 114242858811, 109974441061⟩, ⟨258, 4, 2350950, 2803683, 19814878939, 15706050204⟩, ⟨249, 3, 2803684, 3246899, 188191166796, 184979127248⟩, ⟨192, 0, 3246900, 3400000, 0, 0⟩]),
  (13, [⟨247, 4, 1641217, 2201327, 146674845500, 142328269819⟩, ⟨256, 4, 2201328, 2683925, 53494865500, 49306273274⟩, ⟨266, 4, 2683926, 3051893, 70852144, 0⟩, ⟨251, 3, 3051894, 3400000, 128407187174, 125324044902⟩]),
  (14, [⟨250, 4, 1768988, 2241503, 151530825722, 147107650233⟩, ⟨258, 4, 2241504, 2729792, 57610852144, 53369769053⟩, ⟨267, 4, 2729793, 3069691, 0, 0⟩, ⟨251, 3, 3069692, 3400000, 128407187174, 125324044902⟩]),
  (15, [⟨254, 4, 1896759, 2436910, 122090825722, 117694506873⟩, ⟨262, 4, 2436911, 2894774, 28170852144, 23956625693⟩, ⟨248, 3, 2894775, 3144455, 151959187174, 148854559590⟩, ⟨252, 3, 3144456, 3400000, 131523182065, 128418554481⟩]),
  (16, [⟨258, 4, 2024530, 2615871, 92650825722, 88281363513⟩, ⟨265, 4, 2615872, 3014331, 0, 0⟩, ⟨252, 3, 3014332, 3363175, 164503166796, 161312736626⟩, ⟨251, 3, 3363176, 3400000, 95683202545, 92686001521⟩]),
  (17, [⟨258, 4, 2152301, 2613490, 91246825722, 86878644312⟩, ⟨266, 4, 2613491, 3032409, 0, 0⟩, ⟨252, 3, 3032410, 3357072, 164407166796, 161216824202⟩, ⟨251, 3, 3357073, 3400000, 95683202545, 92686001521⟩]),
  (18, [⟨262, 4, 2280072, 2777321, 61806825722, 57465500952⟩, ⟨269, 4, 2777322, 3072871, 0, 0⟩, ⟨252, 3, 3072872, 3400000, 131483182065, 128378590971⟩]),
  (19, [⟨265, 4, 2407843, 2926894, 30594832288, 26305939999⟩, ⟨269, 4, 2926895, 3060224, 0, 0⟩, ⟨252, 3, 3060225, 3400000, 131439182065, 128334631110⟩]),
  (20, [⟨269, 4, 2535614, 3046727, 1154832288, 0⟩, ⟨252, 3, 3046728, 3338824, 163887166796, 160697298572⟩, ⟨251, 3, 3338825, 3400000, 95683202545, 92686001521⟩]),
  (21, [⟨268, 4, 2663385, 3032781, 0, 0⟩, ⟨252, 3, 3032782, 3332048, 163619166796, 160429543055⟩, ⟨251, 3, 3332049, 3400000, 95679202545, 92682005170⟩]),
  (22, [⟨268, 4, 2791156, 3018578, 0, 0⟩, ⟨251, 3, 3018579, 3275034, 160383171875, 157215033446⟩, ⟨252, 3, 3275035, 3400000, 98675197415, 95656547569⟩]),
  (23, [⟨271, 4, 2918927, 3023549, 0, 0⟩, ⟨251, 3, 3023550, 3268081, 160059171875, 156891329015⟩, ⟨252, 3, 3268082, 3400000, 98631197415, 95612587708⟩]),
  (24, [⟨254, 3, 3046698, 3397161, 167955156675, 164724645889⟩, ⟨252, 3, 3397162, 3400000, 98563197415, 95544649741⟩])
]

def group9 : List (ℕ × List AQInterval) := [
  (6, [⟨238, 5, 743519, 1359175, 110218503736, 104658088205⟩, ⟨247, 5, 1359176, 1751181, 0, 0⟩, ⟨244, 4, 1751182, 2152837, 125622865500, 121368474506⟩, ⟨240, 3, 2152838, 2768707, 279067151635, 275716887967⟩, ⟨176, 0, 2768708, 3400000, 0, 0⟩]),
  (7, [⟨239, 5, 871290, 1358294, 109798495704, 104209154550⟩, ⟨248, 5, 1358295, 1764775, 0, 0⟩, ⟨244, 4, 1764776, 2149364, 125518865500, 121264569380⟩, ⟨254, 4, 2149365, 2570834, 72094852144, 67840556024⟩, ⟨189, 0, 2570835, 3400000, 0, 0⟩]),
  (8, [⟨243, 5, 999061, 1517309, 73522503736, 67995564131⟩, ⟨237, 4, 1517310, 1844718, 147886885686, 143685843072⟩, ⟨246, 4, 1844719, 2274621, 91730878939, 87556444833⟩, ⟨257, 4, 2274622, 2716406, 40386858811, 36185816197⟩, ⟨192, 0, 2716407, 3400000, 0, 0⟩]),
  (9, [⟨247, 5, 1126832, 1661442, 37250511810, 31786123363⟩, ⟨242, 4, 1661443, 2079831, 120794878939, 116593931199⟩, ⟨252, 4, 2079832, 2513544, 67038865500, 62837917760⟩, ⟨244, 3, 2513545, 3012130, 193267176965, 190087613517⟩, ⟨185, 0, 3012131, 3400000, 0, 0⟩]),
  (10, [⟨247, 5, 1254603, 1658839, 35642511810, 30179590261⟩, ⟨243, 4, 1658840, 2108831, 122782872210, 118555556796⟩, ⟨253, 4, 2108832, 2537066, 69186858811, 64959543397⟩, ⟨263, 4, 2537067, 2937412, 0, 0⟩, ⟨214, 1, 2937413, 3400000, 607275730763, 605739297419⟩]),
  (11, [⟨239, 4, 1382374, 1795233, 188178845500, 183794407795⟩, ⟨247, 4, 1795234, 2296586, 93542872210, 89342230986⟩, ⟨258, 4, 2296587, 2731062, 42274852144, 38047759319⟩, ⟨248, 3, 2731063, 3189830, 172907171875, 169727608427⟩, ⟨195, 0, 3189831, 3400000, 821644000000, 820894455261⟩]),
  (12, [⟨246, 4, 1510145, 2060243, 164806825722, 160371539202⟩, ⟨253, 4, 2060244, 2531536, 68638858811, 64412043310⟩, ⟨263, 4, 2531537, 2929847, 0, 0⟩, ⟨252, 3, 2929848, 3400000, 152591166796, 149411603348⟩]),
  (13, [⟨251, 4, 1637916, 2266610, 137514819185, 133080576279⟩, ⟨258, 4, 2266611, 2725091, 41598852144, 37372376000⟩, ⟨266, 4, 2725092, 2985911, 0, 0⟩, ⟨253, 3, 2985912, 3400000, 155699161729, 152498273525⟩]),
  (14, [⟨251, 4, 1765687, 2263208, 136242819185, 131809736661⟩, ⟨259, 4, 2263209, 2742860, 43294845500, 39042578224⟩, ⟨266, 4, 2742861, 2980440, 0, 0⟩, ⟨252, 3, 2980441, 3376996, 152575166796, 149395617944⟩, ⟨251, 3, 3376997, 3400000, 85059202545, 82071693265⟩]),
  (15, [⟨255, 4, 1893458, 2449667, 107002819185, 102596410851⟩, ⟨263, 4, 2449668, 2898961, 14054845500, 9829252414⟩, ⟨250, 3, 2898962, 3273129, 146479176965, 143342295870⟩, ⟨251, 3, 3273130, 3400000, 85059202545, 82071693265⟩]),
  (16, [⟨259, 4, 2021229, 2616829, 77762819185, 73383085041⟩, ⟨265, 4, 2616830, 2954671, 0, 0⟩, ⟨251, 3, 2954672, 3318279, 149475171875, 146316984269⟩, ⟨251, 3, 3318280, 3400000, 85059202545, 82071693265⟩]),
  (17, [⟨259, 4, 2149000, 2614344, 76358819185, 71980365840⟩, ⟨266, 4, 2614345, 2962855, 0, 0⟩, ⟨251, 3, 2962856, 3312454, 149431171875, 146273024408⟩, ⟨251, 3, 3312455, 3400000, 85059202545, 82071693265⟩]),
  (18, [⟨262, 4, 2276771, 2767596, 45430825722, 41104439958⟩, ⟨267, 4, 2767597, 2958758, 0, 0⟩, ⟨251, 3, 2958759, 3306736, 149363171875, 146205086441⟩, ⟨251, 3, 3306737, 3400000, 85059202545, 82071693265⟩]),
  (19, [⟨265, 4, 2404542, 2907007, 14486832288, 10212634522⟩, ⟨249, 3, 2907008, 3189770, 143407182065, 140291713302⟩, ⟨252, 3, 3189771, 3400000, 120059182065, 116965012515⟩]),
  (20, [⟨266, 4, 2532313, 2939541, 0, 0⟩, ⟨250, 3, 2939542, 3241657, 146235176965, 143098518459⟩, ⟨251, 3, 3241658, 3400000, 85059202545, 82071693265⟩]),
  (21, [⟨266, 4, 2660084, 2929234, 0, 0⟩, ⟨249, 3, 2929235, 3175630, 143243182065, 140127862911⟩, ⟨252, 3, 3175631, 3400000, 119947182065, 116853114687⟩]),
  (22, [⟨269, 4, 2787855, 2930112, 0, 0⟩, ⟨249, 3, 2930113, 3167264, 143111182065, 139995983328⟩, ⟨252, 3, 3167265, 3400000, 119851182065, 116757202263⟩]),
  (23, [⟨272, 4, 2915626, 2955897, 0, 0⟩, ⟨252, 3, 2955898, 3325798, 151231166796, 148052844008⟩, ⟨252, 3, 3325799, 3400000, 87891197415, 84882385273⟩]),
  (24, [⟨254, 3, 3043397, 3400000, 156171156675, 152951395843⟩])
]

def group10 : List (ℕ × List AQInterval) := [
  (5, [⟨234, 5, 615748, 1205402, 104418495704, 98834062455⟩, ⟨243, 5, 1205403, 1585574, 0, 0⟩, ⟨241, 4, 1585575, 2009918, 124942858811, 120664679986⟩, ⟨225, 2, 2009919, 3381406, 459467446221, 457027556967⟩, ⟨163, 0, 3381407, 3400000, 0, 0⟩]),
  (6, [⟨239, 5, 743519, 1357862, 69570495704, 64017852543⟩, ⟨234, 4, 1357863, 1713365, 147478878939, 143253588720⟩, ⟨244, 4, 1713366, 2165618, 93722865500, 89497575281⟩, ⟨226, 2, 2165619, 3400000, 438179449611, 435771350445⟩]),
  (7, [⟨239, 5, 871290, 1356949, 67798495704, 62247469050⟩, ⟨235, 4, 1356950, 1743960, 149354872210, 145103316489⟩, ⟨245, 4, 1743961, 2191159, 95758858811, 91507303090⟩, ⟨240, 3, 2191160, 2775210, 221679166796, 218436577820⟩, ⟨181, 0, 2775211, 3400000, 0, 0⟩]),
  (8, [⟨242, 5, 999061, 1497066, 31058511810, 25599772015⟩, ⟨239, 4, 1497067, 1940136, 120314872210, 116089808229⟩, ⟨250, 4, 1940137, 2392620, 68898852144, 64647471575⟩, ⟨244, 3, 2392621, 2996041, 201411161729, 198168572753⟩, ⟨180, 0, 2996042, 3400000, 0, 0⟩]),
  (9, [⟨245, 5, 1126832, 1583042, 0, 0⟩, ⟨242, 4, 1583043, 2025458, 126058852144, 121755327365⟩, ⟨252, 4, 2025459, 2510671, 35538865500, 31366653635⟩, ⟨245, 3, 2510672, 2981299, 204411156675, 201147388903⟩, ⟨186, 0, 2981300, 3400000, 0, 0⟩]),
  (10, [⟨238, 4, 1254603, 1676560, 189586825722, 185128933647⟩, ⟨245, 4, 1676561, 2182606, 95018858811, 90767978155⟩, ⟨255, 4, 2182607, 2648970, 4402872210, 283548951⟩, ⟨248, 3, 2648971, 3160060, 181179156675, 177936582295⟩, ⟨186, 0, 3160061, 3400000, 0, 0⟩]),
  (11, [⟨243, 4, 1382374, 1911001, 162294819185, 157837970724⟩, ⟨251, 4, 1911002, 2407379, 69998845500, 65722217500⟩, ⟨260, 4, 2407380, 2775007, 0, 0⟩, ⟨250, 3, 2775008, 3296693, 154943161729, 151742963186⟩, ⟨189, 0, 3296694, 3400000, 0, 0⟩]),
  (12, [⟨247, 4, 1510145, 2110893, 133254819185, 128824462464⟩, ⟨255, 4, 2110894, 2574185, 40958845500, 36708709240⟩, ⟨263, 4, 2574186, 2819846, 0, 0⟩, ⟨250, 3, 2819847, 3264212, 154931161729, 151730974133⟩, ⟨217, 1, 3264213, 3400000, 577315729057, 575800401529⟩]),
  (13, [⟨251, 4, 1637916, 2292778, 104214819185, 99810954204⟩, ⟨259, 4, 2292779, 2730210, 11918845500, 7695200980⟩, ⟨247, 3, 2730211, 3101998, 146195176965, 143058554949⟩, ⟨251, 3, 3101999, 3400000, 94103187174, 91051338726⟩]),
  (14, [⟨251, 4, 1765687, 2290718, 102942819185, 98540114586⟩, ⟨260, 4, 2290719, 2742657, 13346838881, 9097738937⟩, ⟨248, 3, 2742658, 3147631, 149051171875, 145893371063⟩, ⟨251, 3, 3147632, 3400000, 94103187174, 91051338726⟩]),
  (15, [⟨255, 4, 1893458, 2456948, 73902819185, 69526606326⟩, ⟨262, 4, 2456949, 2791515, 0, 0⟩, ⟨249, 3, 2791516, 3189770, 151899166796, 148720234625⟩, ⟨251, 3, 3189771, 3400000, 94103187174, 91051338726⟩]),
  (16, [⟨258, 4, 2021229, 2605638, 43242825722, 38918435961⟩, ⟨263, 4, 2605639, 2791428, 0, 0⟩, ⟨249, 3, 2791429, 3184529, 151831166796, 148652296658⟩, ⟨251, 3, 3184530, 3400000, 94103187174, 91051338726⟩]),
  (17, [⟨258, 4, 2149000, 2603378, 41970825722, 37647596343⟩, ⟨263, 4, 2603379, 2782666, 0, 0⟩, ⟨248, 3, 2782667, 3131408, 148915171875, 145757495129⟩, ⟨251, 3, 3131409, 3400000, 94103187174, 91051338726⟩]),
  (18, [⟨261, 4, 2276771, 2740313, 11426832288, 7155426007⟩, ⟨247, 3, 2740314, 3071956, 146043176965, 142906693611⟩, ⟨251, 3, 3071957, 3400000, 94099187174, 91047342375⟩]),
  (19, [⟨262, 4, 2404542, 2763330, 0, 0⟩, ⟨248, 3, 2763331, 3119364, 148687171875, 145529703122⟩, ⟨251, 3, 3119365, 3400000, 94087187174, 91035353322⟩]),
  (20, [⟨262, 4, 2532313, 2753803, 0, 0⟩, ⟨247, 3, 2753804, 3059575, 145815176965, 142678901604⟩, ⟨251, 3, 3059576, 3400000, 94063187174, 91011375216⟩]),
  (21, [⟨266, 4, 2660084, 2763973, 0, 0⟩, ⟨248, 3, 2763974, 3107700, 148299171875, 145142057075⟩, ⟨252, 3, 3107701, 3400000, 96747182065, 93674278887⟩]),
  (22, [⟨252, 3, 2787855, 3275629, 158315151635, 155075043979⟩, ⟨251, 3, 3275630, 3400000, 62655202545, 59688131314⟩]),
  (23, [⟨253, 3, 2915626, 3400000, 129971161729, 126793743893⟩]),
  (24, [⟨253, 3, 3043397, 3400000, 129519161729, 126342156230⟩])
]

def group11 : List (ℕ × List AQInterval) := [
  (4, [⟨230, 5, 487977, 1052770, 89122487715, 83522856381⟩, ⟨228, 4, 1052771, 1414678, 170394865500, 166099631249⟩, ⟨238, 4, 1414679, 1871315, 116970852144, 112675617893⟩, ⟨208, 1, 1871316, 3400000, 651051730763, 649475362763⟩]),
  (5, [⟨234, 5, 615748, 1198203, 53730495704, 48192302583⟩, ⟨232, 4, 1198204, 1617809, 141594865500, 137325904049⟩, ⟨243, 4, 1617810, 2144326, 53598872210, 49434669900⟩, ⟨194, 0, 2144327, 3400000, 838080000000, 837315461520⟩]),
  (6, [⟨238, 5, 743519, 1331237, 18346503736, 12869898437⟩, ⟨236, 4, 1331238, 1808067, 112794865500, 108552176849⟩, ⟨247, 4, 1808068, 2313594, 24798872210, 20660942700⟩, ⟨194, 0, 2313595, 3400000, 832320000000, 831560716080⟩]),
  (7, [⟨238, 5, 871290, 1329505, 16738503736, 11263365335⟩, ⟨237, 4, 1329506, 1834884, 114402858811, 110134295101⟩, ⟨248, 4, 1834885, 2338301, 26642865500, 22478769011⟩, ⟨227, 2, 2338302, 3400000, 395391453008, 393034782848⟩]),
  (8, [⟨235, 4, 999061, 1567103, 180598819185, 176125272900⟩, ⟨243, 4, 1567104, 2068241, 89282845500, 84988625671⟩, ⟨253, 4, 2068242, 2515649, 0, 0⟩, ⟨227, 2, 2515650, 3400000, 370799459820, 368490080700⟩]),
  (9, [⟨240, 4, 1126832, 1779194, 153426812678, 148954310007⟩, ⟨248, 4, 1779195, 2260108, 62362838881, 58069024091⟩, ⟨257, 4, 2260109, 2602205, 0, 0⟩, ⟨249, 3, 2602206, 3246253, 154683151635, 151446357271⟩, ⟨178, 0, 3246254, 3400000, 0, 0⟩]),
  (10, [⟨240, 4, 1254603, 1777253, 152154812678, 147683470389⟩, ⟨249, 4, 1777254, 2276622, 63654832288, 59335781014⟩, ⟨257, 4, 2276623, 2598045, 0, 0⟩, ⟨248, 3, 2598046, 3167937, 151803156675, 148587380551⟩, ⟨186, 0, 3167938, 3400000, 0, 0⟩]),
  (11, [⟨244, 4, 1382374, 1966694, 123354812678, 118909743189⟩, ⟨253, 4, 1966695, 2435682, 34854832288, 30562053814⟩, ⟨242, 3, 2435683, 2769296, 166535171875, 163361421284⟩, ⟨251, 3, 2769297, 3346425, 128763156675, 125568398791⟩, ⟨186, 0, 3346426, 3400000, 0, 0⟩]),
  (12, [⟨248, 4, 1510145, 2139415, 94554812678, 90136015989⟩, ⟨256, 4, 2139416, 2572732, 4238838881, 0⟩, ⟨246, 3, 2572733, 3034874, 146207166796, 143033427152⟩, ⟨251, 3, 3034875, 3400000, 97419171875, 94308472355⟩]),
  (13, [⟨252, 4, 1637916, 2296767, 65754812678, 61362288789⟩, ⟨258, 4, 2296768, 2595544, 0, 0⟩, ⟨246, 3, 2595545, 3029843, 146183166796, 143009449046⟩, ⟨252, 3, 3029844, 3400000, 100139166796, 97007452685⟩]),
  (14, [⟨252, 4, 1765687, 2294580, 64350812678, 59959569588⟩, ⟨259, 4, 2294581, 2589514, 0, 0⟩, ⟨246, 3, 2589515, 3024913, 146139166796, 142965489185⟩, ⟨252, 3, 3024914, 3400000, 100127166796, 96995463632⟩]),
  (15, [⟨255, 4, 1893458, 2441900, 34182819185, 29842840896⟩, ⟨241, 3, 2441901, 2671256, 163775176965, 160622517594⟩, ⟨248, 3, 2671257, 3105274, 151439156675, 148223712610⟩, ⟨251, 3, 3105275, 3400000, 66455187174, 63428560614⟩]),
  (16, [⟨258, 4, 2021229, 2575159, 4002825722, 0⟩, ⟨245, 3, 2575160, 2967689, 143347171875, 140194574537⟩, ⟨252, 3, 2967690, 3400000, 100059166796, 96927525665⟩]),
  (17, [⟨258, 4, 2149000, 2563893, 2730825722, 0⟩, ⟨245, 3, 2563894, 2962859, 143251171875, 140098662113⟩, ⟨252, 3, 2962860, 3400000, 99991166796, 96859587698⟩]),
  (18, [⟨258, 4, 2276771, 2550998, 0, 0⟩, ⟨245, 3, 2550999, 2957439, 143119171875, 139966782530⟩, ⟨252, 3, 2957440, 3400000, 99895166796, 96763675274⟩]),
  (19, [⟨260, 4, 2404542, 2550819, 0, 0⟩, ⟨246, 3, 2550820, 3000932, 145455166796, 142282113164⟩, ⟨252, 3, 3000933, 3400000, 99763166796, 96631795691⟩]),
  (20, [⟨247, 3, 2532313, 3041195, 147635161729, 144441629909⟩, ⟨252, 3, 3041196, 3400000, 99591166796, 96459952598⟩]),
  (21, [⟨253, 3, 2660084, 3218880, 161219131635, 157903394805⟩, ⟨251, 3, 3218881, 3400000, 66371187174, 63344637243⟩]),
  (22, [⟨255, 3, 2787855, 3400000, 135899136609, 132624648075⟩]),
  (23, [⟨252, 3, 2915626, 3400000, 98783166796, 95652689696⟩]),
  (24, [⟨253, 3, 3043397, 3400000, 100719161729, 97568429030⟩])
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

def yB_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1714)) (.node (.leaf 3461) (.leaf 5254))) (.node (.node (.leaf 8744) (.leaf 12310)) (.node (.leaf 15953) (.leaf 21285)))) (.node (.node (.node (.leaf 26722) (.leaf 32275)) (.node (.leaf 39496) (.leaf 46858))) (.node (.node (.leaf 54363) (.leaf 63521)) (.node (.leaf 72845) (.leaf 82344))))) (.node (.node (.node (.node (.leaf 93471) (.leaf 104793)) (.node (.leaf 116313) (.leaf 129439))) (.node (.node (.leaf 142781) (.leaf 156346)) (.node (.leaf 171488) (.leaf 186868)))) (.node (.node (.node (.leaf 202490) (.leaf 219660)) (.node (.leaf 237085) (.leaf 254770))) (.node (.node (.leaf 273970) (.leaf 293440)) (.node (.leaf 313185) (.leaf 334409)))))) (.node (.node (.node (.node (.node (.leaf 355915) (.leaf 377708)) (.node (.leaf 400941) (.leaf 424465))) (.node (.node (.leaf 448286) (.leaf 473506)) (.node (.leaf 499026) (.leaf 524851)))) (.node (.node (.node (.leaf 552035) (.leaf 579525)) (.node (.leaf 607330) (.leaf 636450))) (.node (.node (.leaf 665885) (.leaf 695640)) (.node (.leaf 726670) (.leaf 758018))))) (.node (.node (.node (.node (.leaf 789696) (.leaf 822602)) (.node (.leaf 855835) (.leaf 889400))) (.node (.node (.leaf 924153) (.leaf 959233)) (.node (.leaf 994655) (.leaf 1031215)))) (.node (.node (.node (.leaf 1068111) (.leaf 1105348)) (.node (.leaf 1143683) (.leaf 1182351))) (.node (.node (.leaf 1221370) (.leaf 1261434)) (.node (.leaf 1301840) (.leaf 1342593))))))) (.node (.node (.node (.node (.node (.node (.leaf 1384351) (.leaf 1426446)) (.node (.leaf 1468898) (.leaf 1512301))) (.node (.node (.leaf 1556050) (.leaf 1600152)) (.node (.leaf 1645165) (.leaf 1690519)))) (.node (.node (.node (.leaf 1736236) (.leaf 1782810)) (.node (.leaf 1829734) (.leaf 1877017))) (.node (.node (.leaf 1925117) (.leaf 1973562)) (.node (.leaf 2022376) (.leaf 2071953))))) (.node (.node (.node (.node (.leaf 2121884) (.leaf 2172180)) (.node (.leaf 2223199) (.leaf 2274567))) (.node (.node (.leaf 2326310) (.leaf 2378722)) (.node (.leaf 2431492) (.leaf 2484633)))) (.node (.node (.node (.leaf 2538403) (.leaf 2592526)) (.node (.leaf 2647030) (.leaf 2702109))) (.node (.node (.leaf 2757550) (.leaf 2813368)) (.node (.leaf 2869721) (.leaf 2926431)))))) (.node (.node (.node (.node (.node (.leaf 2983528) (.leaf 3041106)) (.node (.leaf 3099050) (.leaf 3157377))) (.node (.node (.leaf 3216145) (.leaf 3275274)) (.node (.leaf 3334796) (.leaf 3394705)))) (.node (.node (.node (.leaf 3454984) (.leaf 3515652)) (.node (.leaf 3576667) (.leaf 3638048))) (.node (.node (.leaf 3699779) (.leaf 3761853)) (.node (.leaf 3824254) (.leaf 3887002))))) (.node (.node (.node (.node (.leaf 3950054) (.leaf 4013430)) (.node (.leaf 4077115) (.leaf 4141101))) (.node (.node (.leaf 4205373) (.leaf 4269952)) (.node (.leaf 4334794) (.leaf 4399920)))) (.node (.node (.node (.leaf 4465316) (.leaf 4530973)) (.node (.leaf 4596877) (.leaf 4663050))) (.node (.node (.leaf 4729447) (.leaf 4796090)) (.node (.leaf 4862966) (.leaf 4930065)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 4997374) (.leaf 5064916)) (.node (.leaf 5132645) (.leaf 5200584))) (.node (.node (.leaf 5268721) (.leaf 5337045)) (.node (.leaf 5405545) (.leaf 5474210)))) (.node (.node (.node (.leaf 5543030) (.leaf 5611995)) (.node (.leaf 5681095) (.leaf 5750321))) (.node (.node (.leaf 5819664) (.leaf 5889115)) (.node (.leaf 5958666) (.leaf 6028309))))) (.node (.node (.node (.node (.leaf 6098036) (.leaf 6167840)) (.node (.leaf 6237714) (.leaf 6307651))) (.node (.node (.leaf 6377645) (.leaf 6447690)) (.node (.leaf 6517780) (.leaf 6587910)))) (.node (.node (.node (.leaf 6658075) (.leaf 6728270)) (.node (.leaf 6798491) (.leaf 6868734))) (.node (.node (.leaf 6938995) (.leaf 7009271)) (.node (.leaf 7079559) (.leaf 7149856)))))) (.node (.node (.node (.node (.node (.leaf 7220160) (.leaf 7290469)) (.node (.leaf 7360781) (.leaf 7431095))) (.node (.node (.leaf 7501410) (.leaf 7571725)) (.node (.leaf 7642040) (.leaf 7712355)))) (.node (.node (.node (.leaf 7782670) (.leaf 7852985)) (.node (.leaf 7923300) (.leaf 7993615))) (.node (.node (.leaf 8063930) (.leaf 8134245)) (.node (.leaf 8204560) (.leaf 8274875))))) (.node (.node (.node (.node (.leaf 8345190) (.leaf 8415505)) (.node (.leaf 8485820) (.leaf 8556135))) (.node (.node (.leaf 8626450) (.leaf 8696765)) (.node (.leaf 8767080) (.leaf 8837395)))) (.node (.node (.node (.leaf 8907710) (.leaf 8978025)) (.node (.leaf 9048340) (.leaf 9118655))) (.node (.node (.leaf 9188970) (.leaf 9259285)) (.node (.leaf 9329600) (.leaf 9399915))))))) (.node (.node (.node (.node (.node (.node (.leaf 9470230) (.leaf 9540545)) (.node (.leaf 9610860) (.leaf 9681175))) (.node (.node (.leaf 9751490) (.leaf 9821805)) (.node (.leaf 9892120) (.leaf 9962435)))) (.node (.node (.node (.leaf 10032750) (.leaf 10103065)) (.node (.leaf 10173380) (.leaf 10243695))) (.node (.node (.leaf 10314010) (.leaf 10384325)) (.node (.leaf 10454640) (.leaf 10524955))))) (.node (.node (.node (.node (.leaf 10595270) (.leaf 10665585)) (.node (.leaf 10735900) (.leaf 10806215))) (.node (.node (.leaf 10876530) (.leaf 10946845)) (.node (.leaf 11017160) (.leaf 11087475)))) (.node (.node (.node (.leaf 11157790) (.leaf 11228105)) (.node (.leaf 11298420) (.leaf 11368735))) (.node (.node (.leaf 11439050) (.leaf 11509365)) (.node (.leaf 11579680) (.leaf 11649995)))))) (.node (.node (.node (.node (.node (.leaf 11720310) (.leaf 11790625)) (.node (.leaf 11860940) (.leaf 11931255))) (.node (.node (.leaf 12001570) (.leaf 12071885)) (.node (.leaf 12142200) (.leaf 12212515)))) (.node (.node (.node (.leaf 12282830) (.leaf 12353145)) (.node (.leaf 12423460) (.leaf 12493775))) (.node (.node (.leaf 12564090) (.leaf 12634405)) (.node (.leaf 12704720) (.leaf 12775035))))) (.node (.node (.node (.node (.leaf 12845350) (.leaf 12915665)) (.node (.leaf 12985980) (.leaf 13056295))) (.node (.node (.leaf 13126610) (.leaf 13196925)) (.node (.leaf 13267240) (.leaf 13337555)))) (.node (.node (.node (.leaf 13407870) (.leaf 13478185)) (.node (.leaf 13548500) (.leaf 13618815))) (.node (.node (.leaf 13689130) (.leaf 13759445)) (.node (.leaf 13829760) (.leaf 13900075))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 13970390) (.leaf 14040705)) (.node (.leaf 14111020) (.leaf 14181335))) (.node (.node (.leaf 14251650) (.leaf 14321965)) (.node (.leaf 14392280) (.leaf 14462595)))) (.node (.node (.node (.leaf 14532910) (.leaf 14603225)) (.node (.leaf 14673540) (.leaf 14743855))) (.node (.node (.leaf 14814170) (.leaf 14884485)) (.node (.leaf 14954800) (.leaf 15025115))))) (.node (.node (.node (.node (.leaf 15095430) (.leaf 15165745)) (.node (.leaf 15236060) (.leaf 15306375))) (.node (.node (.leaf 15376690) (.leaf 15447005)) (.node (.leaf 15517320) (.leaf 15587635)))) (.node (.node (.node (.leaf 15657950) (.leaf 15728265)) (.node (.leaf 15798580) (.leaf 15868895))) (.node (.node (.leaf 15939210) (.leaf 16009525)) (.node (.leaf 16079840) (.leaf 16150155)))))) (.node (.node (.node (.node (.node (.leaf 16220470) (.leaf 16290785)) (.node (.leaf 16361100) (.leaf 16431415))) (.node (.node (.leaf 16501730) (.leaf 16572045)) (.node (.leaf 16642360) (.leaf 16712675)))) (.node (.node (.node (.leaf 16782990) (.leaf 16853305)) (.node (.leaf 16923620) (.leaf 16993935))) (.node (.node (.leaf 17064250) (.leaf 17134565)) (.node (.leaf 17204880) (.leaf 17275195))))) (.node (.node (.node (.node (.leaf 17345510) (.leaf 17415825)) (.node (.leaf 17486140) (.leaf 17556455))) (.node (.node (.leaf 17626770) (.leaf 17697085)) (.node (.leaf 17767400) (.leaf 17837715)))) (.node (.node (.node (.leaf 17908030) (.leaf 17978345)) (.node (.leaf 18048660) (.leaf 18118975))) (.node (.node (.leaf 18189290) (.leaf 18259605)) (.node (.leaf 18329920) (.leaf 18400235))))))) (.node (.node (.node (.node (.node (.node (.leaf 18470550) (.leaf 18540865)) (.node (.leaf 18611180) (.leaf 18681495))) (.node (.node (.leaf 18751810) (.leaf 18822125)) (.node (.leaf 18892440) (.leaf 18962755)))) (.node (.node (.node (.leaf 19033070) (.leaf 19103385)) (.node (.leaf 19173700) (.leaf 19244015))) (.node (.node (.leaf 19314330) (.leaf 19384645)) (.node (.leaf 19454960) (.leaf 19525275))))) (.node (.node (.node (.node (.leaf 19595590) (.leaf 19665905)) (.node (.leaf 19736220) (.leaf 19806535))) (.node (.node (.leaf 19876850) (.leaf 19947165)) (.node (.leaf 20017480) (.leaf 20087795)))) (.node (.node (.node (.leaf 20158110) (.leaf 20228425)) (.node (.leaf 20298740) (.leaf 20369055))) (.node (.node (.leaf 20439370) (.leaf 20509685)) (.node (.leaf 20580000) (.leaf 20650315)))))) (.node (.node (.node (.node (.node (.leaf 20720630) (.leaf 20790945)) (.node (.leaf 20861260) (.leaf 20931575))) (.node (.node (.leaf 21001890) (.leaf 21072205)) (.node (.leaf 21142520) (.leaf 21212835)))) (.node (.node (.node (.leaf 21283150) (.leaf 21353465)) (.node (.leaf 21423780) (.leaf 21494095))) (.node (.node (.leaf 21564410) (.leaf 21634725)) (.node (.leaf 21705040) (.leaf 21775355))))) (.node (.node (.node (.node (.leaf 21845670) (.leaf 21915985)) (.node (.leaf 21986300) (.leaf 22056615))) (.node (.node (.leaf 22126930) (.leaf 22197245)) (.node (.leaf 22267560) (.leaf 22337875)))) (.node (.node (.node (.leaf 22408190) (.leaf 22478505)) (.node (.leaf 22548820) (.leaf 22619135))) (.node (.node (.leaf 22689450) (.leaf 22759765)) (.node (.leaf 22830080) (.leaf 22900395)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 22970710) (.leaf 23041025)) (.node (.leaf 23111340) (.leaf 23181655))) (.node (.node (.leaf 23251970) (.leaf 23322285)) (.node (.leaf 23392600) (.leaf 23462915)))) (.node (.node (.node (.leaf 23533230) (.leaf 23603545)) (.node (.leaf 23673860) (.leaf 23744175))) (.node (.node (.leaf 23814490) (.leaf 23884805)) (.node (.leaf 23955120) (.leaf 24025435))))) (.node (.node (.node (.node (.leaf 24095750) (.leaf 24166065)) (.node (.leaf 24236380) (.leaf 24306695))) (.node (.node (.leaf 24377010) (.leaf 24447325)) (.node (.leaf 24517640) (.leaf 24587955)))) (.node (.node (.node (.leaf 24658270) (.leaf 24728585)) (.node (.leaf 24798900) (.leaf 24869215))) (.node (.node (.leaf 24939530) (.leaf 25009845)) (.node (.leaf 25080160) (.leaf 25150475)))))) (.node (.node (.node (.node (.node (.leaf 25220790) (.leaf 25291105)) (.node (.leaf 25361420) (.leaf 25431735))) (.node (.node (.leaf 25502050) (.leaf 25572365)) (.node (.leaf 25642680) (.leaf 25712995)))) (.node (.node (.node (.leaf 25783310) (.leaf 25853625)) (.node (.leaf 25923940) (.leaf 25994255))) (.node (.node (.leaf 26064570) (.leaf 26134885)) (.node (.leaf 26205200) (.leaf 26275515))))) (.node (.node (.node (.node (.leaf 26345830) (.leaf 26416145)) (.node (.leaf 26486460) (.leaf 26556775))) (.node (.node (.leaf 26627090) (.leaf 26697405)) (.node (.leaf 26767720) (.leaf 26838035)))) (.node (.node (.node (.leaf 26908350) (.leaf 26978665)) (.node (.leaf 27048980) (.leaf 27119295))) (.node (.node (.leaf 27189610) (.leaf 27259925)) (.node (.leaf 27330240) (.leaf 27400555))))))) (.node (.node (.node (.node (.node (.node (.leaf 27470870) (.leaf 27541185)) (.node (.leaf 27611500) (.leaf 27681815))) (.node (.node (.leaf 27752130) (.leaf 27822445)) (.node (.leaf 27892760) (.leaf 27963075)))) (.node (.node (.node (.leaf 28033390) (.leaf 28103705)) (.node (.leaf 28174020) (.leaf 28244335))) (.node (.node (.leaf 28314650) (.leaf 28384965)) (.node (.leaf 28455280) (.leaf 28525595))))) (.node (.node (.node (.node (.leaf 28595910) (.leaf 28666225)) (.node (.leaf 28736540) (.leaf 28806855))) (.node (.node (.leaf 28877170) (.leaf 28947485)) (.node (.leaf 29017800) (.leaf 29088115)))) (.node (.node (.node (.leaf 29158430) (.leaf 29228745)) (.node (.leaf 29299060) (.leaf 29369375))) (.node (.node (.leaf 29439690) (.leaf 29510005)) (.node (.leaf 29580320) (.leaf 29650635)))))) (.node (.node (.node (.node (.node (.leaf 29720950) (.leaf 29791265)) (.node (.leaf 29861580) (.leaf 29931895))) (.node (.node (.leaf 30002210) (.leaf 30072525)) (.node (.leaf 30142840) (.leaf 30213155)))) (.node (.node (.node (.leaf 30283470) (.leaf 30353785)) (.node (.leaf 30424100) (.leaf 30494415))) (.node (.node (.leaf 30564730) (.leaf 30635045)) (.node (.leaf 30705360) (.leaf 30775675))))) (.node (.node (.node (.node (.leaf 30845990) (.leaf 30916305)) (.node (.leaf 30986620) (.leaf 31056935))) (.node (.node (.leaf 31127250) (.leaf 31197565)) (.node (.leaf 31267880) (.leaf 31338195)))) (.node (.node (.node (.leaf 31408510) (.leaf 31478825)) (.node (.leaf 31549140) (.leaf 31619455))) (.node (.node (.leaf 31689770) (.leaf 31760085)) (.node (.leaf 31830400) (.leaf 31900715))))))))))
def yT_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30380) (.leaf 33667)) (.node (.leaf 37211) (.leaf 41025)))) (.node (.node (.node (.leaf 45120) (.leaf 49510)) (.node (.leaf 54205) (.leaf 59220))) (.node (.node (.leaf 64565) (.leaf 70255)) (.node (.leaf 76300) (.leaf 82716))))) (.node (.node (.node (.node (.leaf 89512) (.leaf 96705)) (.node (.leaf 104304) (.leaf 112326))) (.node (.node (.leaf 120780) (.leaf 129684)) (.node (.leaf 139046) (.leaf 148885)))) (.node (.node (.node (.leaf 159209) (.leaf 170037)) (.node (.leaf 181377) (.leaf 193249))) (.node (.node (.leaf 205660) (.leaf 218631)) (.node (.leaf 232169) (.leaf 246295))))))) (.node (.node (.node (.node (.node (.node (.leaf 261016) (.leaf 276353)) (.node (.leaf 292313) (.leaf 308917))) (.node (.node (.leaf 326172) (.leaf 344099)) (.node (.leaf 362705) (.leaf 382011)))) (.node (.node (.node (.leaf 402024) (.leaf 422765)) (.node (.leaf 444241) (.leaf 466473))) (.node (.node (.leaf 489468) (.leaf 513247)) (.node (.leaf 537817) (.leaf 563199))))) (.node (.node (.node (.node (.leaf 589400) (.leaf 616441)) (.node (.leaf 644329) (.leaf 673085))) (.node (.node (.leaf 702716) (.leaf 733243)) (.node (.leaf 764673) (.leaf 797027)))) (.node (.node (.node (.leaf 830312) (.leaf 864549)) (.node (.leaf 899745) (.leaf 935921))) (.node (.node (.leaf 973084) (.leaf 1011255)) (.node (.leaf 1050441) (.leaf 1090663)))))) (.node (.node (.node (.node (.node (.leaf 1131928) (.leaf 1174257)) (.node (.leaf 1217657) (.leaf 1262149))) (.node (.node (.leaf 1307740) (.leaf 1354451)) (.node (.leaf 1402289) (.leaf 1451275)))) (.node (.node (.node (.leaf 1501416) (.leaf 1552733)) (.node (.leaf 1605233) (.leaf 1658936))) (.node (.node (.leaf 1713850) (.leaf 1769994)) (.node (.leaf 1827376) (.leaf 1886015))))) (.node (.node (.node (.node (.leaf 1945919) (.leaf 2007106)) (.node (.leaf 2069585) (.leaf 2133373))) (.node (.node (.leaf 2198479) (.leaf 2264920)) (.node (.leaf 2332705) (.leaf 2401850)))) (.node (.node (.node (.leaf 2472365) (.leaf 2544265)) (.node (.leaf 2617560) (.leaf 2692265))) (.node (.node (.leaf 2768390) (.leaf 2845949)) (.node (.leaf 2924953) (.leaf 3005415)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3087346) (.leaf 3170759)) (.node (.leaf 3255665) (.leaf 3342076))) (.node (.node (.leaf 3430004) (.leaf 3519460)) (.node (.leaf 3610455) (.leaf 3703000)))) (.node (.node (.node (.leaf 3797105) (.leaf 3892780)) (.node (.leaf 3990035) (.leaf 4088879))) (.node (.node (.leaf 4189321) (.leaf 4291370)) (.node (.leaf 4395034) (.leaf 4500321))))) (.node (.node (.node (.node (.leaf 4607239) (.leaf 4715795)) (.node (.leaf 4825996) (.leaf 4937849))) (.node (.node (.leaf 5051360) (.leaf 5166535)) (.node (.leaf 5283380) (.leaf 5401900)))) (.node (.node (.node (.leaf 5522100) (.leaf 5643985)) (.node (.leaf 5767559) (.leaf 5892826))) (.node (.node (.leaf 6019790) (.leaf 6148454)) (.node (.leaf 6278821) (.leaf 6410894)))))) (.node (.node (.node (.node (.node (.leaf 6544675) (.leaf 6680166)) (.node (.leaf 6817369) (.leaf 6956285))) (.node (.node (.leaf 7096915) (.leaf 7239260)) (.node (.leaf 7383320) (.leaf 7529095)))) (.node (.node (.node (.leaf 7676585) (.leaf 7825790)) (.node (.leaf 7976710) (.leaf 8129345))) (.node (.node (.leaf 8283695) (.leaf 8439760)) (.node (.leaf 8597540) (.leaf 8757035))))) (.node (.node (.node (.node (.leaf 8918245) (.leaf 9081170)) (.node (.leaf 9245810) (.leaf 9412165))) (.node (.node (.leaf 9580235) (.leaf 9750020)) (.node (.leaf 9921520) (.leaf 10094735)))) (.node (.node (.node (.leaf 10269665) (.leaf 10446310)) (.node (.leaf 10624670) (.leaf 10804745))) (.node (.node (.leaf 10986535) (.leaf 11170040)) (.node (.leaf 11355260) (.leaf 11542195))))))) (.node (.node (.node (.node (.node (.node (.leaf 11730845) (.leaf 11921210)) (.node (.leaf 12113290) (.leaf 12307085))) (.node (.node (.leaf 12502595) (.leaf 12699820)) (.node (.leaf 12898760) (.leaf 13099415)))) (.node (.node (.node (.leaf 13301785) (.leaf 13505870)) (.node (.leaf 13711670) (.leaf 13919185))) (.node (.node (.leaf 14128415) (.leaf 14339360)) (.node (.leaf 14552020) (.leaf 14766395))))) (.node (.node (.node (.node (.leaf 14982485) (.leaf 15200290)) (.node (.leaf 15419810) (.leaf 15641045))) (.node (.node (.leaf 15863995) (.leaf 16088660)) (.node (.leaf 16315040) (.leaf 16543135)))) (.node (.node (.node (.leaf 16772945) (.leaf 17004470)) (.node (.leaf 17237710) (.leaf 17472665))) (.node (.node (.leaf 17709335) (.leaf 17947720)) (.node (.leaf 18187820) (.leaf 18429635)))))) (.node (.node (.node (.node (.node (.leaf 18673165) (.leaf 18918410)) (.node (.leaf 19165370) (.leaf 19414045))) (.node (.node (.leaf 19664435) (.leaf 19916540)) (.node (.leaf 20170360) (.leaf 20425895)))) (.node (.node (.node (.leaf 20683145) (.leaf 20942110)) (.node (.leaf 21202790) (.leaf 21465185))) (.node (.node (.leaf 21729295) (.leaf 21995120)) (.node (.leaf 22262660) (.leaf 22531915))))) (.node (.node (.node (.node (.leaf 22802885) (.leaf 23075570)) (.node (.leaf 23349970) (.leaf 23626085))) (.node (.node (.leaf 23903915) (.leaf 24183460)) (.node (.leaf 24464720) (.leaf 24747695)))) (.node (.node (.node (.leaf 25032385) (.leaf 25318790)) (.node (.leaf 25606910) (.leaf 25896745))) (.node (.node (.leaf 26188295) (.leaf 26481560)) (.node (.leaf 26776540) (.leaf 27073235))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 27371645) (.leaf 27671770)) (.node (.leaf 27973610) (.leaf 28277165))) (.node (.node (.leaf 28582435) (.leaf 28889420)) (.node (.leaf 29198120) (.leaf 29508535)))) (.node (.node (.node (.leaf 29820665) (.leaf 30134510)) (.node (.leaf 30450070) (.leaf 30767345))) (.node (.node (.leaf 31086335) (.leaf 31407040)) (.node (.leaf 31729460) (.leaf 32053595))))) (.node (.node (.node (.node (.leaf 32379445) (.leaf 32707010)) (.node (.leaf 33036290) (.leaf 33367285))) (.node (.node (.leaf 33699995) (.leaf 34034420)) (.node (.leaf 34370560) (.leaf 34708415)))) (.node (.node (.node (.leaf 35047985) (.leaf 35389270)) (.node (.leaf 35732270) (.leaf 36076985))) (.node (.node (.leaf 36423415) (.leaf 36771560)) (.node (.leaf 37121420) (.leaf 37472995)))))) (.node (.node (.node (.node (.node (.leaf 37826285) (.leaf 38181290)) (.node (.leaf 38538010) (.leaf 38896445))) (.node (.node (.leaf 39256595) (.leaf 39618460)) (.node (.leaf 39982040) (.leaf 40347335)))) (.node (.node (.node (.leaf 40714345) (.leaf 41083070)) (.node (.leaf 41453510) (.leaf 41825665))) (.node (.node (.leaf 42199535) (.leaf 42575120)) (.node (.leaf 42952420) (.leaf 43331435))))) (.node (.node (.node (.node (.leaf 43712165) (.leaf 44094610)) (.node (.leaf 44478770) (.leaf 44864645))) (.node (.node (.leaf 45252235) (.leaf 45641540)) (.node (.leaf 46032560) (.leaf 46425295)))) (.node (.node (.node (.leaf 46819745) (.leaf 47215910)) (.node (.leaf 47613790) (.leaf 48013385))) (.node (.node (.leaf 48414695) (.leaf 48817720)) (.node (.leaf 49222460) (.leaf 49628915))))))) (.node (.node (.node (.node (.node (.node (.leaf 50037085) (.leaf 50446970)) (.node (.leaf 50858570) (.leaf 51271885))) (.node (.node (.leaf 51686915) (.leaf 52103660)) (.node (.leaf 52522120) (.leaf 52942295)))) (.node (.node (.node (.leaf 53364185) (.leaf 53787790)) (.node (.leaf 54213110) (.leaf 54640145))) (.node (.node (.leaf 55068895) (.leaf 55499360)) (.node (.leaf 55931540) (.leaf 56365435))))) (.node (.node (.node (.node (.leaf 56801045) (.leaf 57238370)) (.node (.leaf 57677410) (.leaf 58118165))) (.node (.node (.leaf 58560635) (.leaf 59004820)) (.node (.leaf 59450720) (.leaf 59898335)))) (.node (.node (.node (.leaf 60347665) (.leaf 60798710)) (.node (.leaf 61251470) (.leaf 61705945))) (.node (.node (.leaf 62162135) (.leaf 62620040)) (.node (.leaf 63079660) (.leaf 63540995)))))) (.node (.node (.node (.node (.node (.leaf 64004045) (.leaf 64468810)) (.node (.leaf 64935290) (.leaf 65403485))) (.node (.node (.leaf 65873395) (.leaf 66345020)) (.node (.leaf 66818360) (.leaf 67293415)))) (.node (.node (.node (.leaf 67770185) (.leaf 68248670)) (.node (.leaf 68728870) (.leaf 69210785))) (.node (.node (.leaf 69694415) (.leaf 70179760)) (.node (.leaf 70666820) (.leaf 71155595))))) (.node (.node (.node (.node (.leaf 71646085) (.leaf 72138290)) (.node (.leaf 72632210) (.leaf 73127845))) (.node (.node (.leaf 73625195) (.leaf 74124260)) (.node (.leaf 74625040) (.leaf 75127535)))) (.node (.node (.node (.leaf 75631745) (.leaf 76137670)) (.node (.leaf 76645310) (.leaf 77154665))) (.node (.node (.leaf 77665735) (.leaf 78178520)) (.node (.leaf 78693020) (.leaf 79209235)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 79727165) (.leaf 80246810)) (.node (.leaf 80768170) (.leaf 81291245))) (.node (.node (.leaf 81816035) (.leaf 82342540)) (.node (.leaf 82870760) (.leaf 83400695)))) (.node (.node (.node (.leaf 83932345) (.leaf 84465710)) (.node (.leaf 85000790) (.leaf 85537585))) (.node (.node (.leaf 86076095) (.leaf 86616320)) (.node (.leaf 87158260) (.leaf 87701915))))) (.node (.node (.node (.node (.leaf 88247285) (.leaf 88794370)) (.node (.leaf 89343170) (.leaf 89893685))) (.node (.node (.leaf 90445915) (.leaf 90999860)) (.node (.leaf 91555520) (.leaf 92112895)))) (.node (.node (.node (.leaf 92671985) (.leaf 93232790)) (.node (.leaf 93795310) (.leaf 94359545))) (.node (.node (.leaf 94925495) (.leaf 95493160)) (.node (.leaf 96062540) (.leaf 96633635)))))) (.node (.node (.node (.node (.node (.leaf 97206445) (.leaf 97780970)) (.node (.leaf 98357210) (.leaf 98935165))) (.node (.node (.leaf 99514835) (.leaf 100096220)) (.node (.leaf 100679320) (.leaf 101264135)))) (.node (.node (.node (.leaf 101850665) (.leaf 102438910)) (.node (.leaf 103028870) (.leaf 103620545))) (.node (.node (.leaf 104213935) (.leaf 104809040)) (.node (.leaf 105405860) (.leaf 106004395))))) (.node (.node (.node (.node (.leaf 106604645) (.leaf 107206610)) (.node (.leaf 107810290) (.leaf 108415685))) (.node (.node (.leaf 109022795) (.leaf 109631620)) (.node (.leaf 110242160) (.leaf 110854415)))) (.node (.node (.node (.leaf 111468385) (.leaf 112084070)) (.node (.leaf 112701470) (.leaf 113320585))) (.node (.node (.leaf 113941415) (.leaf 114563960)) (.node (.leaf 115188220) (.leaf 115814195))))))) (.node (.node (.node (.node (.node (.node (.leaf 116441885) (.leaf 117071290)) (.node (.leaf 117702410) (.leaf 118335245))) (.node (.node (.leaf 118969795) (.leaf 119606060)) (.node (.leaf 120244040) (.leaf 120883735)))) (.node (.node (.node (.leaf 121525145) (.leaf 122168270)) (.node (.leaf 122813110) (.leaf 123459665))) (.node (.node (.leaf 124107935) (.leaf 124757920)) (.node (.leaf 125409620) (.leaf 126063035))))) (.node (.node (.node (.node (.leaf 126718165) (.leaf 127375010)) (.node (.leaf 128033570) (.leaf 128693845))) (.node (.node (.leaf 129355835) (.leaf 130019540)) (.node (.leaf 130684960) (.leaf 131352095)))) (.node (.node (.node (.leaf 132020945) (.leaf 132691510)) (.node (.leaf 133363790) (.leaf 134037785))) (.node (.node (.leaf 134713495) (.leaf 135390920)) (.node (.leaf 136070060) (.leaf 136750915)))))) (.node (.node (.node (.node (.node (.leaf 137433485) (.leaf 138117770)) (.node (.leaf 138803770) (.leaf 139491485))) (.node (.node (.leaf 140180915) (.leaf 140872060)) (.node (.leaf 141564920) (.leaf 142259495)))) (.node (.node (.node (.leaf 142955785) (.leaf 143653790)) (.node (.leaf 144353510) (.leaf 145054945))) (.node (.node (.leaf 145758095) (.leaf 146462960)) (.node (.leaf 147169540) (.leaf 147877835))))) (.node (.node (.node (.node (.leaf 148587845) (.leaf 149299570)) (.node (.leaf 150013010) (.leaf 150728165))) (.node (.node (.leaf 151445035) (.leaf 152163620)) (.node (.leaf 152883920) (.leaf 153605935)))) (.node (.node (.node (.leaf 154329665) (.leaf 155055110)) (.node (.leaf 155782270) (.leaf 156511145))) (.node (.node (.leaf 157241735) (.leaf 157974040)) (.node (.leaf 158708060) (.leaf 159443795))))))))))

theorem yTables_eq_lit : yTables = (yB_lit, yT_lit) := by decide +kernel
theorem yStats_eq_lit : yStats = (401310, 62947360, 21087290, 11765164110) := by decide +kernel

end Koala7000.Anchor25QCert
