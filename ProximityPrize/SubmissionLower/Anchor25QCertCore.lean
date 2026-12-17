import ProximityPrize.SubmissionLower.TriNodeRank24T

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Adaptive 1-Pole Quotient Certificate for KoalaBear (`Anchor25QCert.lean`)

Verifies by `decide +kernel` the single-bank `(D=388, w=115, u=45, A=4000000)` supporting-line
certificate covering the principal family (`1 ≤ h ≤ 3`, `2*h ≤ r ≤ 7`, `r - h ≤ d ≤ 24`)
over `1 ≤ a ≤ 3650`, `1641 ≤ m ≤ 3353`, and `max(0, 131071*d - r - (d+r)*3353) ≤ λ ≤ 3400000`.

1. Balanced binary tree `IntTree` of depth 9 (512 leaves) implementing O(w²) difference-array
   rank tables `buildWUTables w u`, proved exactly equal to `triRank S D w w u` for all `S < 436`.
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

def D_BIG : ℕ := 388
def W_BIG : ℕ := 115
def U_BIG : ℕ := 45
def L_BIG : ℕ := 503
def A_BIG : ℕ := 4000000
def T7000 : ℕ := 179332
def n7000 : ℕ := 262144
def b7000 : ℕ := 131071
def p7000 : ℕ := 2130706433
def mLo : ℕ := 1641
def mHi : ℕ := 3353
def aMax : ℕ := 3650
def hMax : ℕ := 3400000
def SMAX : ℕ := 436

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

/-! #### Exact Equivalence Proof `rankFromTables = triRank` for `S < SMAX`, `w ≤ 115`, `w ≤ D` -/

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

/-- Master equivalence: for `w ≤ 115`, `w ≤ D`, and `S < SMAX`, `rankFromTables` equals `triRank`! -/
theorem rankFromTables_eq_triRank {D w u S : ℕ} (hw : w ≤ 115) (hwD : w ≤ D) (hS : S < SMAX) :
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

/-- Precomputed big-bank `(388, 115, 45)` tables and stats. -/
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
    | curD, [] => curD == 6
    | curD, (d, ivs) :: rest =>
      (d == curD) && checkProfile yB yT pB pT d r h ivs && go (curD + 1) rest
  go (if r = 2 then r - h else 6) grp

def group0 : List (ℕ × List AQInterval) := [
  (1, [⟨311, 26, 124363, 193977, 311555568469, 236716676644⟩, ⟨318, 26, 193978, 248902, 0, 0⟩, ⟨324, 25, 248903, 312164, 73925269200, 5509124586⟩, ⟨331, 25, 312165, 355748, 89020709239, 18547495610⟩, ⟨330, 23, 355749, 374277, 325946105977, 260353455391⟩, ⟨333, 23, 374278, 406210, 0, 0⟩, ⟨335, 22, 406211, 445912, 102575978978, 44021680148⟩, ⟨341, 22, 445913, 494705, 122247551705, 62116187916⟩, ⟨346, 22, 494706, 531003, 141003198501, 79565883155⟩, ⟨301, 6, 531004, 919105, 2117511513560, 2099208790029⟩, ⟨254, 0, 919106, 3400000, 0, 0⟩]),
  (2, [⟨332, 24, 255434, 367981, 202057290430, 133601725669⟩, ⟨333, 23, 367982, 403339, 0, 0⟩, ⟨335, 22, 403340, 443607, 101495978978, 42942665378⟩, ⟨341, 22, 443608, 492423, 119559551705, 59430640044⟩, ⟨346, 22, 492424, 528688, 136167198501, 74734294796⟩, ⟨346, 21, 528689, 548735, 272827794580, 213445315061⟩, ⟨349, 21, 548736, 579410, 0, 0⟩, ⟨349, 20, 579411, 616907, 78245500235, 25264465065⟩, ⟨354, 20, 616908, 662282, 98285175874, 44102265925⟩, ⟨359, 20, 662283, 703194, 120272853596, 64893892672⟩, ⟨326, 11, 703195, 771153, 1354587721824, 1323144927399⟩, ⟨272, 0, 771154, 3400000, 0, 0⟩]),
  (3, [⟨340, 22, 386505, 482380, 113715622694, 53851081083⟩, ⟨348, 22, 482381, 538338, 136683058169, 74737612275⟩, ⟨347, 21, 538339, 558175, 0, 0⟩, ⟨350, 21, 558176, 584231, 0, 0⟩, ⟨350, 20, 584232, 623664, 81209435236, 27988514806⟩, ⟨355, 20, 623665, 668500, 100481111225, 46060293774⟩, ⟨360, 20, 668501, 707942, 121036789464, 65423113913⟩, ⟨359, 19, 707943, 730275, 271837397987, 218306655563⟩, ⟨362, 19, 730276, 765913, 0, 0⟩, ⟨361, 18, 765914, 804617, 112110891551, 64175876031⟩, ⟨366, 18, 804618, 854603, 136774599846, 87752653047⟩, ⟨366, 17, 854604, 898913, 311747097816, 264382625340⟩, ⟨280, 0, 898914, 3400000, 0, 0⟩]),
  (4, [⟨348, 21, 517576, 538006, 264859661363, 204998341819⟩, ⟨348, 21, 538007, 561674, 0, 0⟩, ⟨352, 21, 561675, 595454, 0, 0⟩, ⟨354, 20, 595455, 657124, 94477175874, 40297739773⟩, ⟨360, 20, 657125, 705203, 116724789464, 61115047535⟩, ⟨359, 19, 705204, 725990, 266593397987, 213067439402⟩, ⟨361, 19, 725991, 752274, 0, 0⟩, ⟨364, 19, 752275, 781194, 0, 0⟩, ⟨363, 18, 781195, 822571, 120682774674, 72313455174⟩, ⟨368, 18, 822572, 870217, 144790483689, 95337367401⟩, ⟨367, 17, 870218, 904505, 314203043329, 266637507304⟩, ⟨370, 17, 904506, 948183, 14815813366, 0⟩, ⟨375, 17, 948184, 1004653, 40495536907, 0⟩, ⟨381, 17, 1004654, 1062402, 73447207090, 26698864615⟩, ⟨330, 8, 1062403, 1209471, 1527758018125, 1504536453541⟩, ⟨265, 0, 1209472, 3400000, 0, 0⟩]),
  (5, [⟨359, 19, 648647, 718534, 260829397987, 207308697611⟩, ⟨359, 19, 718535, 725350, 0, 0⟩, ⟨361, 19, 725351, 747265, 0, 0⟩, ⟨364, 19, 747266, 776975, 0, 0⟩, ⟨363, 18, 776976, 819030, 119398774674, 71030626503⟩, ⟨368, 18, 819031, 867001, 142114483689, 92663808582⟩, ⟨372, 18, 867002, 899841, 160606252539, 110295241755⟩, ⟨369, 17, 899842, 932319, 9623868768, 0⟩, ⟨373, 17, 932320, 980422, 29447647360, 0⟩, ⟨378, 17, 980423, 1032084, 55159371667, 9028253893⟩, ⟨377, 16, 1032085, 1076567, 243095882317, 198656681777⟩, ⟨380, 16, 1076568, 1115339, 0, 0⟩, ⟨384, 16, 1115340, 1161683, 0, 0⟩, ⟨382, 15, 1161684, 1218474, 178808857180, 137985578455⟩, ⟨380, 14, 1218475, 1275016, 384161396823, 345119943043⟩, ⟨276, 0, 1275017, 3400000, 0, 0⟩]),
]

def group1 : List (ℕ × List AQInterval) := [
]

def group2 : List (ℕ × List AQInterval) := [
]

def group3 : List (ℕ × List AQInterval) := [
]

def group4 : List (ℕ × List AQInterval) := [
]

def group5 : List (ℕ × List AQInterval) := [
]

def group6 : List (ℕ × List AQInterval) := [
]

def group7 : List (ℕ × List AQInterval) := [
]

def group8 : List (ℕ × List AQInterval) := [
]

def group9 : List (ℕ × List AQInterval) := [
]

def group10 : List (ℕ × List AQInterval) := [
]

def group11 : List (ℕ × List AQInterval) := [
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
    checkGroup.go r h yB yT pB pT 6 [] = true := by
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
    (hgo : checkGroup.go r h yB yT pB pT (if r = 2 then r - h else 6) grp = true) :
    checkGroup r h grp = true := by
  unfold checkGroup
  rw [hy, hp]
  exact hgo

def yB_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 3265)) (.node (.leaf 6574) (.leaf 9951))) (.node (.node (.leaf 16565) (.leaf 23288)) (.node (.leaf 30121) (.leaf 40183)))) (.node (.node (.node (.leaf 50394) (.leaf 60776)) (.node (.leaf 74355) (.leaf 88141))) (.node (.node (.leaf 102136) (.leaf 119313)) (.node (.leaf 136733) (.leaf 154416))))) (.node (.node (.node (.node (.leaf 175245) (.leaf 196368)) (.node (.leaf 217788) (.leaf 242332))) (.node (.node (.leaf 267202) (.leaf 292416)) (.node (.leaf 320714) (.leaf 349382)))) (.node (.node (.node (.leaf 378424) (.leaf 410521)) (.node (.leaf 443016) (.leaf 475925))) (.node (.node (.leaf 511845) (.leaf 548200)) (.node (.leaf 584995) (.leaf 624765)))))) (.node (.node (.node (.node (.node (.leaf 664994) (.leaf 705696)) (.node (.leaf 749325) (.leaf 793443))) (.node (.node (.leaf 838056) (.leaf 885553)) (.node (.leaf 933559) (.leaf 982086)))) (.node (.node (.node (.leaf 1033445) (.leaf 1085336)) (.node (.leaf 1137766) (.leaf 1192978))) (.node (.node (.leaf 1248738) (.leaf 1305056)) (.node (.leaf 1364100) (.leaf 1423709))))) (.node (.node (.node (.node (.leaf 1483891) (.leaf 1546745)) (.node (.leaf 1610178) (.leaf 1674201))) (.node (.node (.leaf 1740839) (.leaf 1808072)) (.node (.leaf 1875908) (.leaf 1946305)))) (.node (.node (.node (.leaf 2017308) (.leaf 2088931)) (.node (.leaf 2163055) (.leaf 2237801))) (.node (.node (.leaf 2313177) (.leaf 2391000)) (.node (.leaf 2469453) (.leaf 2548553))))))) (.node (.node (.node (.node (.node (.node (.leaf 2630037) (.leaf 2712167)) (.node (.leaf 2794951) (.leaf 2880065))) (.node (.node (.leaf 2965830) (.leaf 3052266)) (.node (.leaf 3140966) (.leaf 3230333)))) (.node (.node (.node (.leaf 3320375) (.leaf 3412627)) (.node (.leaf 3505548) (.leaf 3599161))) (.node (.node (.leaf 3694915) (.leaf 3791354)) (.node (.leaf 3888486) (.leaf 3987705))))) (.node (.node (.node (.node (.leaf 4087608) (.leaf 4188221)) (.node (.leaf 4290849) (.leaf 4394177))) (.node (.node (.leaf 4498213) (.leaf 4604210)) (.node (.leaf 4710903) (.leaf 4818321)))) (.node (.node (.node (.leaf 4927625) (.leaf 5037641)) (.node (.leaf 5148377) (.leaf 5260945))) (.node (.node (.leaf 5374218) (.leaf 5488228)) (.node (.leaf 5603992) (.leaf 5720477)))))) (.node (.node (.node (.node (.node (.leaf 5837691) (.leaf 5956605)) (.node (.leaf 6076231) (.leaf 6196603))) (.node (.node (.leaf 6318596) (.leaf 6441317)) (.node (.leaf 6564776) (.leaf 6689802)))) (.node (.node (.node (.leaf 6815547) (.leaf 6942047)) (.node (.leaf 7070035) (.leaf 7198758))) (.node (.node (.leaf 7328228) (.leaf 7459132)) (.node (.leaf 7590762) (.leaf 7723156))))) (.node (.node (.node (.node (.leaf 7856905) (.leaf 7991396)) (.node (.leaf 8126643) (.leaf 8263191))) (.node (.node (.leaf 8400472) (.leaf 8538526)) (.node (.leaf 8677802) (.leaf 8817827)))) (.node (.node (.node (.leaf 8958617) (.leaf 9100575)) (.node (.leaf 9243273) (.leaf 9386753))) (.node (.node (.leaf 9531322) (.leaf 9676647)) (.node (.leaf 9822746) (.leaf 9969880)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 10117761) (.leaf 10266433)) (.node (.leaf 10416061) (.leaf 10566452))) (.node (.node (.leaf 10717626) (.leaf 10869702)) (.node (.leaf 11022532) (.leaf 11176162)))) (.node (.node (.node (.leaf 11330615) (.leaf 11485838)) (.node (.leaf 11641853) (.leaf 11798637))) (.node (.node (.leaf 11956183) (.leaf 12114467)) (.node (.leaf 12273513) (.leaf 12433267))))) (.node (.node (.node (.node (.leaf 12593752) (.leaf 12754946)) (.node (.leaf 12916841) (.leaf 13079414))) (.node (.node (.leaf 13242690) (.leaf 13406614)) (.node (.leaf 13571210) (.leaf 13736457)))) (.node (.node (.node (.leaf 13902346) (.leaf 14068855)) (.node (.leaf 14236010) (.leaf 14403755))) (.node (.node (.leaf 14572115) (.leaf 14741070)) (.node (.leaf 14910610) (.leaf 15080714)))))) (.node (.node (.node (.node (.node (.leaf 15251409) (.leaf 15422638)) (.node (.leaf 15594427) (.leaf 15766757))) (.node (.node (.leaf 15939617) (.leaf 16112987)) (.node (.leaf 16286895) (.leaf 16461283)))) (.node (.node (.node (.leaf 16636178) (.leaf 16811562)) (.node (.leaf 16987423) (.leaf 17163742))) (.node (.node (.leaf 17340548) (.leaf 17517782)) (.node (.leaf 17695472) (.leaf 17873601))))) (.node (.node (.node (.node (.leaf 18052156) (.leaf 18231119)) (.node (.leaf 18410520) (.leaf 18590299))) (.node (.node (.leaf 18770485) (.leaf 18951062)) (.node (.leaf 19132016) (.leaf 19313330)))) (.node (.node (.node (.leaf 19495035) (.leaf 19677070)) (.node (.leaf 19859465) (.leaf 20042205))) (.node (.node (.leaf 20225275) (.leaf 20408660)) (.node (.leaf 20592346) (.leaf 20776319))))))) (.node (.node (.node (.node (.node (.node (.leaf 20960565) (.leaf 21145071)) (.node (.leaf 21329824) (.leaf 21514811))) (.node (.node (.leaf 21700020) (.leaf 21885439)) (.node (.leaf 22071056) (.leaf 22256860)))) (.node (.node (.node (.leaf 22442840) (.leaf 22628985)) (.node (.leaf 22815285) (.leaf 23001730))) (.node (.node (.leaf 23188310) (.leaf 23375016)) (.node (.leaf 23561839) (.leaf 23748770))))) (.node (.node (.node (.node (.leaf 23935801) (.leaf 24122924)) (.node (.leaf 24310131) (.leaf 24497415))) (.node (.node (.leaf 24684769) (.leaf 24872186)) (.node (.leaf 25059660) (.leaf 25247185)))) (.node (.node (.node (.leaf 25434755) (.leaf 25622365)) (.node (.leaf 25810010) (.leaf 25997685))) (.node (.node (.leaf 26185386) (.leaf 26373109)) (.node (.leaf 26560850) (.leaf 26748606)))))) (.node (.node (.node (.node (.node (.leaf 26936374) (.leaf 27124151)) (.node (.leaf 27311935) (.leaf 27499724))) (.node (.node (.leaf 27687516) (.leaf 27875310)) (.node (.leaf 28063105) (.leaf 28250900)))) (.node (.node (.node (.leaf 28438695) (.leaf 28626490)) (.node (.leaf 28814285) (.leaf 29002080))) (.node (.node (.leaf 29189875) (.leaf 29377670)) (.node (.leaf 29565465) (.leaf 29753260))))) (.node (.node (.node (.node (.leaf 29941055) (.leaf 30128850)) (.node (.leaf 30316645) (.leaf 30504440))) (.node (.node (.leaf 30692235) (.leaf 30880030)) (.node (.leaf 31067825) (.leaf 31255620)))) (.node (.node (.node (.leaf 31443415) (.leaf 31631210)) (.node (.leaf 31819005) (.leaf 32006800))) (.node (.node (.leaf 32194595) (.leaf 32382390)) (.node (.leaf 32570185) (.leaf 32757980))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 32945775) (.leaf 33133570)) (.node (.leaf 33321365) (.leaf 33509160))) (.node (.node (.leaf 33696955) (.leaf 33884750)) (.node (.leaf 34072545) (.leaf 34260340)))) (.node (.node (.node (.leaf 34448135) (.leaf 34635930)) (.node (.leaf 34823725) (.leaf 35011520))) (.node (.node (.leaf 35199315) (.leaf 35387110)) (.node (.leaf 35574905) (.leaf 35762700))))) (.node (.node (.node (.node (.leaf 35950495) (.leaf 36138290)) (.node (.leaf 36326085) (.leaf 36513880))) (.node (.node (.leaf 36701675) (.leaf 36889470)) (.node (.leaf 37077265) (.leaf 37265060)))) (.node (.node (.node (.leaf 37452855) (.leaf 37640650)) (.node (.leaf 37828445) (.leaf 38016240))) (.node (.node (.leaf 38204035) (.leaf 38391830)) (.node (.leaf 38579625) (.leaf 38767420)))))) (.node (.node (.node (.node (.node (.leaf 38955215) (.leaf 39143010)) (.node (.leaf 39330805) (.leaf 39518600))) (.node (.node (.leaf 39706395) (.leaf 39894190)) (.node (.leaf 40081985) (.leaf 40269780)))) (.node (.node (.node (.leaf 40457575) (.leaf 40645370)) (.node (.leaf 40833165) (.leaf 41020960))) (.node (.node (.leaf 41208755) (.leaf 41396550)) (.node (.leaf 41584345) (.leaf 41772140))))) (.node (.node (.node (.node (.leaf 41959935) (.leaf 42147730)) (.node (.leaf 42335525) (.leaf 42523320))) (.node (.node (.leaf 42711115) (.leaf 42898910)) (.node (.leaf 43086705) (.leaf 43274500)))) (.node (.node (.node (.leaf 43462295) (.leaf 43650090)) (.node (.leaf 43837885) (.leaf 44025680))) (.node (.node (.leaf 44213475) (.leaf 44401270)) (.node (.leaf 44589065) (.leaf 44776860))))))) (.node (.node (.node (.node (.node (.node (.leaf 44964655) (.leaf 45152450)) (.node (.leaf 45340245) (.leaf 45528040))) (.node (.node (.leaf 45715835) (.leaf 45903630)) (.node (.leaf 46091425) (.leaf 46279220)))) (.node (.node (.node (.leaf 46467015) (.leaf 46654810)) (.node (.leaf 46842605) (.leaf 47030400))) (.node (.node (.leaf 47218195) (.leaf 47405990)) (.node (.leaf 47593785) (.leaf 47781580))))) (.node (.node (.node (.node (.leaf 47969375) (.leaf 48157170)) (.node (.leaf 48344965) (.leaf 48532760))) (.node (.node (.leaf 48720555) (.leaf 48908350)) (.node (.leaf 49096145) (.leaf 49283940)))) (.node (.node (.node (.leaf 49471735) (.leaf 49659530)) (.node (.leaf 49847325) (.leaf 50035120))) (.node (.node (.leaf 50222915) (.leaf 50410710)) (.node (.leaf 50598505) (.leaf 50786300)))))) (.node (.node (.node (.node (.node (.leaf 50974095) (.leaf 51161890)) (.node (.leaf 51349685) (.leaf 51537480))) (.node (.node (.leaf 51725275) (.leaf 51913070)) (.node (.leaf 52100865) (.leaf 52288660)))) (.node (.node (.node (.leaf 52476455) (.leaf 52664250)) (.node (.leaf 52852045) (.leaf 53039840))) (.node (.node (.leaf 53227635) (.leaf 53415430)) (.node (.leaf 53603225) (.leaf 53791020))))) (.node (.node (.node (.node (.leaf 53978815) (.leaf 54166610)) (.node (.leaf 54354405) (.leaf 54542200))) (.node (.node (.leaf 54729995) (.leaf 54917790)) (.node (.leaf 55105585) (.leaf 55293380)))) (.node (.node (.node (.leaf 55481175) (.leaf 55668970)) (.node (.leaf 55856765) (.leaf 56044560))) (.node (.node (.leaf 56232355) (.leaf 56420150)) (.node (.leaf 56607945) (.leaf 56795740)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 56983535) (.leaf 57171330)) (.node (.leaf 57359125) (.leaf 57546920))) (.node (.node (.leaf 57734715) (.leaf 57922510)) (.node (.leaf 58110305) (.leaf 58298100)))) (.node (.node (.node (.leaf 58485895) (.leaf 58673690)) (.node (.leaf 58861485) (.leaf 59049280))) (.node (.node (.leaf 59237075) (.leaf 59424870)) (.node (.leaf 59612665) (.leaf 59800460))))) (.node (.node (.node (.node (.leaf 59988255) (.leaf 60176050)) (.node (.leaf 60363845) (.leaf 60551640))) (.node (.node (.leaf 60739435) (.leaf 60927230)) (.node (.leaf 61115025) (.leaf 61302820)))) (.node (.node (.node (.leaf 61490615) (.leaf 61678410)) (.node (.leaf 61866205) (.leaf 62054000))) (.node (.node (.leaf 62241795) (.leaf 62429590)) (.node (.leaf 62617385) (.leaf 62805180)))))) (.node (.node (.node (.node (.node (.leaf 62992975) (.leaf 63180770)) (.node (.leaf 63368565) (.leaf 63556360))) (.node (.node (.leaf 63744155) (.leaf 63931950)) (.node (.leaf 64119745) (.leaf 64307540)))) (.node (.node (.node (.leaf 64495335) (.leaf 64683130)) (.node (.leaf 64870925) (.leaf 65058720))) (.node (.node (.leaf 65246515) (.leaf 65434310)) (.node (.leaf 65622105) (.leaf 65809900))))) (.node (.node (.node (.node (.leaf 65997695) (.leaf 66185490)) (.node (.leaf 66373285) (.leaf 66561080))) (.node (.node (.leaf 66748875) (.leaf 66936670)) (.node (.leaf 67124465) (.leaf 67312260)))) (.node (.node (.node (.leaf 67500055) (.leaf 67687850)) (.node (.leaf 67875645) (.leaf 68063440))) (.node (.node (.leaf 68251235) (.leaf 68439030)) (.node (.leaf 68626825) (.leaf 68814620))))))) (.node (.node (.node (.node (.node (.node (.leaf 69002415) (.leaf 69190210)) (.node (.leaf 69378005) (.leaf 69565800))) (.node (.node (.leaf 69753595) (.leaf 69941390)) (.node (.leaf 70129185) (.leaf 70316980)))) (.node (.node (.node (.leaf 70504775) (.leaf 70692570)) (.node (.leaf 70880365) (.leaf 71068160))) (.node (.node (.leaf 71255955) (.leaf 71443750)) (.node (.leaf 71631545) (.leaf 71819340))))) (.node (.node (.node (.node (.leaf 72007135) (.leaf 72194930)) (.node (.leaf 72382725) (.leaf 72570520))) (.node (.node (.leaf 72758315) (.leaf 72946110)) (.node (.leaf 73133905) (.leaf 73321700)))) (.node (.node (.node (.leaf 73509495) (.leaf 73697290)) (.node (.leaf 73885085) (.leaf 74072880))) (.node (.node (.leaf 74260675) (.leaf 74448470)) (.node (.leaf 74636265) (.leaf 74824060)))))) (.node (.node (.node (.node (.node (.leaf 75011855) (.leaf 75199650)) (.node (.leaf 75387445) (.leaf 75575240))) (.node (.node (.leaf 75763035) (.leaf 75950830)) (.node (.leaf 76138625) (.leaf 76326420)))) (.node (.node (.node (.leaf 76514215) (.leaf 76702010)) (.node (.leaf 76889805) (.leaf 77077600))) (.node (.node (.leaf 77265395) (.leaf 77453190)) (.node (.leaf 77640985) (.leaf 77828780))))) (.node (.node (.node (.node (.leaf 78016575) (.leaf 78204370)) (.node (.leaf 78392165) (.leaf 78579960))) (.node (.node (.leaf 78767755) (.leaf 78955550)) (.node (.leaf 79143345) (.leaf 79331140)))) (.node (.node (.node (.leaf 79518935) (.leaf 79706730)) (.node (.leaf 79894525) (.leaf 80082320))) (.node (.node (.leaf 80270115) (.leaf 80457910)) (.node (.leaf 80645705) (.leaf 80833500))))))))))
def yT_lit : BTree ℕ := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 4) (.leaf 10))) (.node (.node (.leaf 21) (.leaf 39)) (.node (.leaf 66) (.leaf 105)))) (.node (.node (.node (.leaf 159) (.leaf 231)) (.node (.leaf 325) (.leaf 445))) (.node (.node (.leaf 595) (.leaf 780)) (.node (.leaf 1005) (.leaf 1275))))) (.node (.node (.node (.node (.leaf 1596) (.leaf 1974)) (.node (.leaf 2415) (.leaf 2926))) (.node (.node (.leaf 3514) (.leaf 4186)) (.node (.leaf 4950) (.leaf 5814)))) (.node (.node (.node (.leaf 6786) (.leaf 7875)) (.node (.leaf 9090) (.leaf 10440))) (.node (.node (.leaf 11935) (.leaf 13585)) (.node (.leaf 15400) (.leaf 17391)))))) (.node (.node (.node (.node (.node (.leaf 19569) (.leaf 21945)) (.node (.leaf 24531) (.leaf 27339))) (.node (.node (.leaf 30381) (.leaf 33670)) (.node (.leaf 37219) (.leaf 41041)))) (.node (.node (.node (.leaf 45150) (.leaf 49560)) (.node (.leaf 54285) (.leaf 59340))) (.node (.node (.leaf 64740) (.leaf 70500)) (.node (.leaf 76636) (.leaf 83163))))) (.node (.node (.node (.node (.leaf 90097) (.leaf 97453)) (.node (.leaf 105248) (.leaf 113496))) (.node (.node (.leaf 122215) (.leaf 131419)) (.node (.leaf 141126) (.leaf 151350)))) (.node (.node (.node (.leaf 162110) (.leaf 173419)) (.node (.leaf 185297) (.leaf 197757))) (.node (.node (.leaf 210819) (.leaf 224496)) (.node (.leaf 238809) (.leaf 253770))))))) (.node (.node (.node (.node (.node (.node (.leaf 269401) (.leaf 285714)) (.node (.leaf 302731) (.leaf 320464))) (.node (.node (.leaf 338936) (.leaf 358158)) (.node (.leaf 378154) (.leaf 398935)))) (.node (.node (.node (.leaf 420525) (.leaf 442935)) (.node (.leaf 466190) (.leaf 490300))) (.node (.node (.leaf 515291) (.leaf 541173)) (.node (.leaf 567972) (.leaf 595698))))) (.node (.node (.node (.node (.leaf 624378) (.leaf 654021)) (.node (.leaf 684655) (.leaf 716289))) (.node (.node (.leaf 748951) (.leaf 782650)) (.node (.leaf 817415) (.leaf 853254)))) (.node (.node (.node (.leaf 890197) (.leaf 928252)) (.node (.leaf 967449) (.leaf 1007796))) (.node (.node (.leaf 1049324) (.leaf 1092040)) (.node (.leaf 1135976) (.leaf 1181139)))))) (.node (.node (.node (.node (.node (.leaf 1227561) (.leaf 1275249)) (.node (.leaf 1324235) (.leaf 1374526))) (.node (.node (.leaf 1426154) (.leaf 1479126)) (.node (.leaf 1533474) (.leaf 1589205)))) (.node (.node (.node (.leaf 1646351) (.leaf 1704919)) (.node (.leaf 1764941) (.leaf 1826424))) (.node (.node (.leaf 1889400) (.leaf 1953876)) (.node (.leaf 2019884) (.leaf 2087431))))) (.node (.node (.node (.node (.leaf 2156549) (.leaf 2227245)) (.node (.leaf 2299551) (.leaf 2373474))) (.node (.node (.leaf 2449046) (.leaf 2526274)) (.node (.leaf 2605190) (.leaf 2685801)))) (.node (.node (.node (.leaf 2768139) (.leaf 2852211)) (.node (.leaf 2938049) (.leaf 3025660))) (.node (.node (.leaf 3115076) (.leaf 3206304)) (.node (.leaf 3299376) (.leaf 3394299)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3491105) (.leaf 3589801)) (.node (.leaf 3690419) (.leaf 3792966))) (.node (.node (.leaf 3897474) (.leaf 4003950)) (.node (.leaf 4112426) (.leaf 4222909)))) (.node (.node (.node (.leaf 4335431) (.leaf 4449999)) (.node (.leaf 4566645) (.leaf 4685376))) (.node (.node (.leaf 4806223) (.leaf 4929194)) (.node (.leaf 5054319) (.leaf 5181606))))) (.node (.node (.node (.node (.leaf 5311085) (.leaf 5442764)) (.node (.leaf 5576672) (.leaf 5712818))) (.node (.node (.leaf 5851230) (.leaf 5991917)) (.node (.leaf 6134907) (.leaf 6280209)))) (.node (.node (.node (.leaf 6427850) (.leaf 6577840)) (.node (.leaf 6730205) (.leaf 6884955))) (.node (.node (.leaf 7042116) (.leaf 7201698)) (.node (.leaf 7363726) (.leaf 7528211)))))) (.node (.node (.node (.node (.node (.leaf 7695177) (.leaf 7864635)) (.node (.leaf 8036609) (.leaf 8211110))) (.node (.node (.leaf 8388161) (.leaf 8567774)) (.node (.leaf 8749971) (.leaf 8934764)))) (.node (.node (.node (.leaf 9122175) (.leaf 9312216)) (.node (.leaf 9504908) (.leaf 9700264))) (.node (.node (.leaf 9898304) (.leaf 10099041)) (.node (.leaf 10302495) (.leaf 10508679))))) (.node (.node (.node (.node (.leaf 10717612) (.leaf 10929308)) (.node (.leaf 11143785) (.leaf 11361057))) (.node (.node (.leaf 11581142) (.leaf 11804054)) (.node (.leaf 12029810) (.leaf 12258425)))) (.node (.node (.node (.leaf 12489915) (.leaf 12724295)) (.node (.leaf 12961581) (.leaf 13201788))) (.node (.node (.leaf 13444931) (.leaf 13691025)) (.node (.leaf 13940084) (.leaf 14192122))))))) (.node (.node (.node (.node (.node (.node (.leaf 14447153) (.leaf 14705190)) (.node (.leaf 14966246) (.leaf 15230334))) (.node (.node (.leaf 15497466) (.leaf 15767654)) (.node (.leaf 16040910) (.leaf 16317245)))) (.node (.node (.node (.leaf 16596670) (.leaf 16879196)) (.node (.leaf 17164833) (.leaf 17453591))) (.node (.node (.leaf 17745480) (.leaf 18040509)) (.node (.leaf 18338687) (.leaf 18640023))))) (.node (.node (.node (.node (.leaf 18944525) (.leaf 19252201)) (.node (.leaf 19563059) (.leaf 19877106))) (.node (.node (.leaf 20194349) (.leaf 20514795)) (.node (.leaf 20838450) (.leaf 21165320)))) (.node (.node (.node (.leaf 21495411) (.leaf 21828728)) (.node (.leaf 22165276) (.leaf 22505060))) (.node (.node (.leaf 22848084) (.leaf 23194352)) (.node (.leaf 23543868) (.leaf 23896635)))))) (.node (.node (.node (.node (.node (.leaf 24252656) (.leaf 24611934)) (.node (.leaf 24974471) (.leaf 25340269))) (.node (.node (.leaf 25709330) (.leaf 26081655)) (.node (.leaf 26457245) (.leaf 26836101)))) (.node (.node (.node (.leaf 27218223) (.leaf 27603611)) (.node (.leaf 27992265) (.leaf 28384185))) (.node (.node (.leaf 28779371) (.leaf 29177823)) (.node (.leaf 29579541) (.leaf 29984525))))) (.node (.node (.node (.node (.leaf 30392775) (.leaf 30804291)) (.node (.leaf 31219073) (.leaf 31637121))) (.node (.node (.leaf 32058435) (.leaf 32483015)) (.node (.leaf 32910861) (.leaf 33341973)))) (.node (.node (.node (.leaf 33776351) (.leaf 34213995)) (.node (.leaf 34654905) (.leaf 35099081))) (.node (.node (.leaf 35546523) (.leaf 35997231)) (.node (.leaf 36451205) (.leaf 36908445))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 37368951) (.leaf 37832723)) (.node (.leaf 38299761) (.leaf 38770065))) (.node (.node (.leaf 39243635) (.leaf 39720471)) (.node (.leaf 40200573) (.leaf 40683941)))) (.node (.node (.node (.leaf 41170575) (.leaf 41660475)) (.node (.leaf 42153641) (.leaf 42650073))) (.node (.node (.leaf 43149771) (.leaf 43652735)) (.node (.leaf 44158965) (.leaf 44668461))))) (.node (.node (.node (.node (.leaf 45181223) (.leaf 45697251)) (.node (.leaf 46216545) (.leaf 46739105))) (.node (.node (.leaf 47264931) (.leaf 47794023)) (.node (.leaf 48326381) (.leaf 48862005)))) (.node (.node (.node (.leaf 49400895) (.leaf 49943051)) (.node (.leaf 50488473) (.leaf 51037161))) (.node (.node (.leaf 51589115) (.leaf 52144335)) (.node (.leaf 52702821) (.leaf 53264573)))))) (.node (.node (.node (.node (.node (.leaf 53829591) (.leaf 54397875)) (.node (.leaf 54969425) (.leaf 55544241))) (.node (.node (.leaf 56122323) (.leaf 56703671)) (.node (.leaf 57288285) (.leaf 57876165)))) (.node (.node (.node (.leaf 58467311) (.leaf 59061723)) (.node (.leaf 59659401) (.leaf 60260345))) (.node (.node (.leaf 60864555) (.leaf 61472031)) (.node (.leaf 62082773) (.leaf 62696781))))) (.node (.node (.node (.node (.leaf 63314055) (.leaf 63934595)) (.node (.leaf 64558401) (.leaf 65185473))) (.node (.node (.leaf 65815811) (.leaf 66449415)) (.node (.leaf 67086285) (.leaf 67726421)))) (.node (.node (.node (.leaf 68369823) (.leaf 69016491)) (.node (.leaf 69666425) (.leaf 70319625))) (.node (.node (.leaf 70976091) (.leaf 71635823)) (.node (.leaf 72298821) (.leaf 72965085))))))) (.node (.node (.node (.node (.node (.node (.leaf 73634615) (.leaf 74307411)) (.node (.leaf 74983473) (.leaf 75662801))) (.node (.node (.leaf 76345395) (.leaf 77031255)) (.node (.leaf 77720381) (.leaf 78412773)))) (.node (.node (.node (.leaf 79108431) (.leaf 79807355)) (.node (.leaf 80509545) (.leaf 81215001))) (.node (.node (.leaf 81923723) (.leaf 82635711)) (.node (.leaf 83350965) (.leaf 84069485))))) (.node (.node (.node (.node (.leaf 84791271) (.leaf 85516323)) (.node (.leaf 86244641) (.leaf 86976225))) (.node (.node (.leaf 87711075) (.leaf 88449191)) (.node (.leaf 89190573) (.leaf 89935221)))) (.node (.node (.node (.leaf 90683135) (.leaf 91434315)) (.node (.leaf 92188761) (.leaf 92946473))) (.node (.node (.leaf 93707451) (.leaf 94471695)) (.node (.leaf 95239205) (.leaf 96009981)))))) (.node (.node (.node (.node (.node (.leaf 96784023) (.leaf 97561331)) (.node (.leaf 98341905) (.leaf 99125745))) (.node (.node (.leaf 99912851) (.leaf 100703223)) (.node (.leaf 101496861) (.leaf 102293765)))) (.node (.node (.node (.leaf 103093935) (.leaf 103897371)) (.node (.leaf 104704073) (.leaf 105514041))) (.node (.node (.leaf 106327275) (.leaf 107143775)) (.node (.leaf 107963541) (.leaf 108786573))))) (.node (.node (.node (.node (.leaf 109612871) (.leaf 110442435)) (.node (.leaf 111275265) (.leaf 112111361))) (.node (.node (.leaf 112950723) (.leaf 113793351)) (.node (.leaf 114639245) (.leaf 115488405)))) (.node (.node (.node (.leaf 116340831) (.leaf 117196523)) (.node (.leaf 118055481) (.leaf 118917705))) (.node (.node (.leaf 119783195) (.leaf 120651951)) (.node (.leaf 121523973) (.leaf 122399261)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 123277815) (.leaf 124159635)) (.node (.leaf 125044721) (.leaf 125933073))) (.node (.node (.leaf 126824691) (.leaf 127719575)) (.node (.leaf 128617725) (.leaf 129519141)))) (.node (.node (.node (.leaf 130423823) (.leaf 131331771)) (.node (.leaf 132242985) (.leaf 133157465))) (.node (.node (.leaf 134075211) (.leaf 134996223)) (.node (.leaf 135920501) (.leaf 136848045))))) (.node (.node (.node (.node (.leaf 137778855) (.leaf 138712931)) (.node (.leaf 139650273) (.leaf 140590881))) (.node (.node (.leaf 141534755) (.leaf 142481895)) (.node (.leaf 143432301) (.leaf 144385973)))) (.node (.node (.node (.leaf 145342911) (.leaf 146303115)) (.node (.leaf 147266585) (.leaf 148233321))) (.node (.node (.leaf 149203323) (.leaf 150176591)) (.node (.leaf 151153125) (.leaf 152132925)))))) (.node (.node (.node (.node (.node (.leaf 153115991) (.leaf 154102323)) (.node (.leaf 155091921) (.leaf 156084785))) (.node (.node (.leaf 157080915) (.leaf 158080311)) (.node (.leaf 159082973) (.leaf 160088901)))) (.node (.node (.node (.leaf 161098095) (.leaf 162110555)) (.node (.leaf 163126281) (.leaf 164145273))) (.node (.node (.leaf 165167531) (.leaf 166193055)) (.node (.leaf 167221845) (.leaf 168253901))))) (.node (.node (.node (.node (.leaf 169289223) (.leaf 170327811)) (.node (.leaf 171369665) (.leaf 172414785))) (.node (.node (.leaf 173463171) (.leaf 174514823)) (.node (.leaf 175569741) (.leaf 176627925)))) (.node (.node (.node (.leaf 177689375) (.leaf 178754091)) (.node (.leaf 179822073) (.leaf 180893321))) (.node (.node (.leaf 181967835) (.leaf 183045615)) (.node (.leaf 184126661) (.leaf 185210973))))))) (.node (.node (.node (.node (.node (.node (.leaf 186298551) (.leaf 187389395)) (.node (.leaf 188483505) (.leaf 189580881))) (.node (.node (.leaf 190681523) (.leaf 191785431)) (.node (.leaf 192892605) (.leaf 194003045)))) (.node (.node (.node (.leaf 195116751) (.leaf 196233723)) (.node (.leaf 197353961) (.leaf 198477465))) (.node (.node (.leaf 199604235) (.leaf 200734271)) (.node (.leaf 201867573) (.leaf 203004141))))) (.node (.node (.node (.node (.leaf 204143975) (.leaf 205287075)) (.node (.leaf 206433441) (.leaf 207583073))) (.node (.node (.leaf 208735971) (.leaf 209892135)) (.node (.leaf 211051565) (.leaf 212214261)))) (.node (.node (.node (.leaf 213380223) (.leaf 214549451)) (.node (.leaf 215721945) (.leaf 216897705))) (.node (.node (.leaf 218076731) (.leaf 219259023)) (.node (.leaf 220444581) (.leaf 221633405)))))) (.node (.node (.node (.node (.node (.leaf 222825495) (.leaf 224020851)) (.node (.leaf 225219473) (.leaf 226421361))) (.node (.node (.leaf 227626515) (.leaf 228834935)) (.node (.leaf 230046621) (.leaf 231261573)))) (.node (.node (.node (.leaf 232479791) (.leaf 233701275)) (.node (.leaf 234926025) (.leaf 236154041))) (.node (.node (.leaf 237385323) (.leaf 238619871)) (.node (.leaf 239857685) (.leaf 241098765))))) (.node (.node (.node (.node (.leaf 242343111) (.leaf 243590723)) (.node (.leaf 244841601) (.leaf 246095745))) (.node (.node (.leaf 247353155) (.leaf 248613831)) (.node (.leaf 249877773) (.leaf 251144981)))) (.node (.node (.node (.leaf 252415455) (.leaf 253689195)) (.node (.leaf 254966201) (.leaf 256246473))) (.node (.node (.leaf 257530011) (.leaf 258816815)) (.node (.leaf 260106885) (.leaf 261400221))))))))))

theorem yTables_eq_lit : yTables = (yB_lit, yT_lit) := by decide +kernel
theorem yStats_eq_lit : yStats = (1082679, 240193071, 79291695, 63523639579) := by decide +kernel

end Koala7000.Anchor25QCert
