set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Shared Zero-Mathlib Shave-S2 Case I-2 Certificate Replay Engine (`Band78_CaseI2Core`)

Pure `Init` (zero Mathlib import) kernel replay verifier and complete soundness proof
for 6-tuple Shave-S2 books `(bf, bg, bmw, mWidY, boc, bsc)` and `I2Cert` witness trees
(`.L w`, `.E ws`, `.S idx mask l r`). Shared across all near-band windows `[2325, 2401]`.
-/

namespace Koala6978.Band78.CaseI2Core

/-! ### 1. Core Data Structures -/

structure BookS2 where
  bf : Nat
  bg : Nat
  bmw : Nat
  mWidY : Nat
  boc : Nat
  bsc : Nat
deriving DecidableEq, Repr

structure Box where
  f : Nat
  e : Nat
  v : Nat
deriving DecidableEq, Repr

structure BoxPair where
  b1 : Box
  b2 : Box
  h2 : Bool
deriving DecidableEq, Repr

structure FastProf where
  pc : Nat
  dc : Nat
  wc : Nat
  oC : Nat
  sC : Nat
  km : Nat
  affFee : Nat
deriving DecidableEq, Repr

structure FastIvl where
  a : Nat
  slo : Nat
  shi : Nat
  b00 : BoxPair
  b10 : BoxPair
  b01 : BoxPair
  b11 : BoxPair
deriving DecidableEq, Repr

inductive I2Cert where
  | L (w : Nat) : I2Cert
  | E (ws : List Nat) : I2Cert
  | S (idx mask : Nat) (l r : I2Cert) : I2Cert

/-! ### 2. 6-Tuple Shave-S2 Book Fit and Monotonicity -/

def fitsBookS2 (pc dc wc oC sC f e v : Nat) (b : BookS2) : Bool :=
  let pd := Nat.add dc e
  let pw := Nat.add wc v
  let ax := Nat.add (Nat.div wc 2) v
  Nat.ble pd b.bg && Nat.ble pw b.bmw && Nat.ble ax b.mWidY &&
  Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add pc f) (Nat.mul oC e)) (Nat.mul sC v))
    (Nat.add (Nat.mul (Nat.sub b.boc oC) pd) (Nat.mul (Nat.sub b.bsc sC) pw))) b.bf

def fitsAnyBookS2 (books : List BookS2) (pc dc wc oC sC f e v : Nat) : Bool :=
  books.any (fitsBookS2 pc dc wc oC sC f e v)

theorem fitsBookS2_mono {pc dc wc oC sC f e v f' e' v' : Nat} {b : BookS2}
    (hf : f ≤ f') (he : e ≤ e') (hv : v ≤ v')
    (hok : fitsBookS2 pc dc wc oC sC f' e' v' b = true) :
    fitsBookS2 pc dc wc oC sC f e v b = true := by
  unfold fitsBookS2 at hok ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.div_eq] at hok ⊢
  obtain ⟨⟨⟨hbg, hbmw⟩, hax⟩, hbf⟩ := hok
  have h1 : dc + e ≤ dc + e' := Nat.add_le_add_left he dc
  have h2 : wc + v ≤ wc + v' := Nat.add_le_add_left hv wc
  have h3 : wc / 2 + v ≤ wc / 2 + v' := Nat.add_le_add_left hv (wc / 2)
  have hm1 : oC * e ≤ oC * e' := Nat.mul_le_mul_left oC he
  have hm2 : sC * v ≤ sC * v' := Nat.mul_le_mul_left sC hv
  have hm3 : (b.boc - oC) * (dc + e) ≤ (b.boc - oC) * (dc + e') := Nat.mul_le_mul_left _ h1
  have hm4 : (b.bsc - sC) * (wc + v) ≤ (b.bsc - sC) * (wc + v') := Nat.mul_le_mul_left _ h2
  exact ⟨⟨⟨Nat.le_trans h1 hbg, Nat.le_trans h2 hbmw⟩, Nat.le_trans h3 hax⟩, by omega⟩

theorem fitsAnyBookS2_mono {books : List BookS2} {pc dc wc oC sC f e v f' e' v' : Nat}
    (hf : f ≤ f') (he : e ≤ e') (hv : v ≤ v')
    (hok : fitsAnyBookS2 books pc dc wc oC sC f' e' v' = true) :
    fitsAnyBookS2 books pc dc wc oC sC f e v = true := by
  unfold fitsAnyBookS2 at hok ⊢
  rw [List.any_eq_true] at hok ⊢
  obtain ⟨b, hb, hfit⟩ := hok
  exact ⟨b, hb, fitsBookS2_mono hf he hv hfit⟩

/-! ### 3. Pure-`Nat` Adjacency, MIS Enumeration, Box Summaries, and Replay Checker -/

def pairEdge5B (a1 s1 a2 s2 : Nat) : Bool :=
  let asum := Nat.add a1 a2
  let ssum := Nat.add s1 s2
  (Nat.ble 4 asum && Nat.ble 20 ssum) ||
  (Nat.ble 5 asum && Nat.ble 17 ssum) ||
  (Nat.ble 6 asum && Nat.ble 14 ssum) ||
  (Nat.ble 7 asum && Nat.ble 12 ssum) ||
  (Nat.ble 8 asum && Nat.ble 10 ssum) ||
  (Nat.ble 9 asum && Nat.ble 2 ssum)

theorem pairEdge5B_symm (a1 s1 a2 s2 : Nat) :
    pairEdge5B a1 s1 a2 s2 = pairEdge5B a2 s2 a1 s1 := by
  unfold pairEdge5B
  simp only [Nat.add_eq]
  rw [Nat.add_comm a1 a2, Nat.add_comm s1 s2]

def allPairsEdge5 (s1 s2 : List FastIvl) : Bool :=
  !s1.isEmpty && !s2.isEmpty &&
  s1.all (fun x => s2.all (fun y => pairEdge5B x.a x.slo y.a y.slo))

def adjRowGo (si : List FastIvl) (i : Nat) : Nat → List (List FastIvl) → Nat → Nat
  | _, [], acc => acc
  | j, sj :: rest, acc =>
    let acc' :=
      bif Nat.beq i j then acc
      else bif allPairsEdge5 si sj then Nat.lor acc (Nat.shiftLeft 1 j)
      else acc
    adjRowGo si i (Nat.add j 1) rest acc'

def boxAdjFastGo (cur : List (List FastIvl)) : Nat → List (List FastIvl) → List Nat
  | _, [] => []
  | i, si :: rest => adjRowGo si i 0 cur 0 :: boxAdjFastGo cur (Nat.add i 1) rest

def boxAdjFast (cur : List (List FastIvl)) : List Nat :=
  boxAdjFastGo cur 0 cur

def pairEdge5BD (a1 s1 a2 s2 : Nat) : Bool :=
  let asum := Nat.add a1 a2
  let ssum := Nat.add s1 s2
  (Nat.ble 4 asum && Nat.ble 57 ssum) ||
  (Nat.ble 5 asum && Nat.ble 49 ssum) ||
  (Nat.ble 6 asum && Nat.ble 42 ssum) ||
  (Nat.ble 7 asum && Nat.ble 35 ssum) ||
  (Nat.ble 8 asum && Nat.ble 28 ssum) ||
  (Nat.ble 9 asum && Nat.ble 22 ssum)

theorem pairEdge5BD_symm (a1 s1 a2 s2 : Nat) :
    pairEdge5BD a1 s1 a2 s2 = pairEdge5BD a2 s2 a1 s1 := by
  unfold pairEdge5BD
  simp only [Nat.add_eq]
  rw [Nat.add_comm a1 a2, Nat.add_comm s1 s2]

def allPairsEdge5D (s1 s2 : List FastIvl) : Bool :=
  !s1.isEmpty && !s2.isEmpty &&
  s1.all (fun x => s2.all (fun y => pairEdge5BD x.a x.slo y.a y.slo))

def adjRowGoD (si : List FastIvl) (i : Nat) : Nat → List (List FastIvl) → Nat → Nat
  | _, [], acc => acc
  | j, sj :: rest, acc =>
    let acc' :=
      bif Nat.beq i j then acc
      else bif allPairsEdge5D si sj then Nat.lor acc (Nat.shiftLeft 1 j)
      else acc
    adjRowGoD si i (Nat.add j 1) rest acc'

def boxAdjFastDGo (cur : List (List FastIvl)) : Nat → List (List FastIvl) → List Nat
  | _, [] => []
  | i, si :: rest => adjRowGoD si i 0 cur 0 :: boxAdjFastDGo cur (Nat.add i 1) rest

def boxAdjFastD (cur : List (List FastIvl)) : List Nat :=
  boxAdjFastDGo cur 0 cur

def isMisGo (mask : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, a :: rest =>
    let inM := Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1
    let hit := Nat.beq (Nat.land mask a) 0
    (bif inM then hit else !hit) && isMisGo mask (Nat.add i 1) rest

def allMisGo (adj : List Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, mask =>
    let tail := allMisGo adj n (Nat.add mask 1)
    bif isMisGo mask 0 adj then mask :: tail else tail

def allMis (m : Nat) (adj : List Nat) : List Nat :=
  allMisGo adj (Nat.shiftLeft 1 m) 0

def nMax (a b : Nat) : Nat := bif Nat.ble a b then b else a

def boxMax (a b : Box) : Box :=
  ⟨nMax a.f b.f, nMax a.e b.e, nMax a.v b.v⟩

def boxPairStep (acc x : BoxPair) : BoxPair :=
  let h := acc.h2 && x.h2
  ⟨boxMax acc.b1 x.b1, bif h then boxMax acc.b2 x.b2 else ⟨0, 0, 0⟩, h⟩

def boxSummaryBP00Go (acc : BoxPair) : List FastIvl → BoxPair
  | [] => acc
  | x :: rest => boxSummaryBP00Go (boxPairStep acc x.b00) rest

def boxSummaryBP00 : List FastIvl → BoxPair
  | [] => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
  | x :: rest => boxSummaryBP00Go x.b00 rest

def boxSummary4Go (a00 a10 a01 a11 : BoxPair) :
    List FastIvl → BoxPair × BoxPair × BoxPair × BoxPair
  | [] => (a00, a10, a01, a11)
  | x :: rest =>
    boxSummary4Go (boxPairStep a00 x.b00) (boxPairStep a10 x.b10)
      (boxPairStep a01 x.b01) (boxPairStep a11 x.b11) rest

def boxSummary4 : List FastIvl → BoxPair × BoxPair × BoxPair × BoxPair
  | [] =>
    let z : BoxPair := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
    (z, z, z, z)
  | x :: rest => boxSummary4Go x.b00 x.b10 x.b01 x.b11 rest

def getFastProf : Nat → List FastProf → Option FastProf
  | _, [] => none
  | 0, fp :: _ => some fp
  | k + 1, _ :: rest => getFastProf k rest

def checkOneWitnessGo (books : List BookS2) (pc dc wc oC sC keep cmask f e v : Nat) :
    List Nat → List BoxPair → Bool
  | sm :: ps, bp :: rest =>
    bif Nat.beq (Nat.land sm keep) 0 then
      checkOneWitnessGo books pc dc wc oC sC keep (Nat.shiftRight cmask 1) f e v ps rest
    else bif Nat.beq (Nat.land cmask 1) 1 then
      bp.h2 && checkOneWitnessGo books pc dc wc oC sC keep (Nat.shiftRight cmask 1)
        (Nat.add f bp.b2.f) (Nat.add e bp.b2.e) (Nat.add v bp.b2.v) ps rest
    else
      checkOneWitnessGo books pc dc wc oC sC keep (Nat.shiftRight cmask 1)
        (Nat.add f bp.b1.f) (Nat.add e bp.b1.e) (Nat.add v bp.b1.v) ps rest
  | _, _ => fitsAnyBookS2 books pc dc wc oC sC f e v

def pickBP4 (gw gd : Bool) (u : BoxPair × BoxPair × BoxPair × BoxPair) : BoxPair :=
  bif gw then (bif gd then u.2.2.2 else u.2.1)
  else (bif gd then u.2.2.1 else u.1)

def pickIvl4 (gw gd : Bool) (x : FastIvl) : BoxPair :=
  bif gw then (bif gd then x.b11 else x.b10)
  else (bif gd then x.b01 else x.b00)

def checkOneWitness4Go (books : List BookS2) (pc dc wc oC sC keep fW5 fD5 cmask f e v : Nat) :
    List Nat → List (BoxPair × BoxPair × BoxPair × BoxPair) → Bool
  | sm :: ps, u :: rest =>
    bif Nat.beq (Nat.land sm keep) 0 then
      checkOneWitness4Go books pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1)
        (Nat.shiftRight cmask 1) f e v ps rest
    else
      let gw := Nat.beq (Nat.land fW5 1) 0
      let gd := Nat.beq (Nat.land fD5 1) 0
      let bp := pickBP4 gw gd u
      bif Nat.beq (Nat.land cmask 1) 1 then
        bp.h2 && checkOneWitness4Go books pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1)
          (Nat.shiftRight cmask 1) (Nat.add f bp.b2.f) (Nat.add e bp.b2.e) (Nat.add v bp.b2.v) ps rest
      else
        checkOneWitness4Go books pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1)
          (Nat.shiftRight cmask 1) (Nat.add f bp.b1.f) (Nat.add e bp.b1.e) (Nat.add v bp.b1.v) ps rest
  | _, _ => fitsAnyBookS2 books pc dc wc oC sC f e v

def checkWitness (books : List BookS2) (bprofs : List FastProf) (part : List Nat)
    (bps : List BoxPair) (w : Nat) : Bool :=
  match getFastProf (Nat.shiftRight w 5) bprofs with
  | none => false
  | some fp =>
    checkOneWitnessGo books fp.pc fp.dc fp.wc fp.oC fp.sC (Nat.sub 31 fp.km) (Nat.land w 31)
      fp.affFee 0 0 part bps

def checkWitness4 (books : List BookS2) (bprofs : List FastProf) (part : List Nat)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 fD5 w : Nat) : Bool :=
  match getFastProf (Nat.shiftRight w 5) bprofs with
  | none => false
  | some fp =>
    checkOneWitness4Go books fp.pc fp.dc fp.wc fp.oC fp.sC (Nat.sub 31 fp.km) fW5 fD5 (Nat.land w 31)
      fp.affFee 0 0 part ups

def checkE5WitnessGoD (books : List BookS2) (bprofs : List FastProf) (part : List Nat)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 : Nat) :
    List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | fD5 :: ds, w :: ws =>
    bif checkWitness4 books bprofs part ups fW5 fD5 w then
      checkE5WitnessGoD books bprofs part ups fW5 ds ws
    else none
  | _, [] => none

def checkE5WitnessGoW (books : List BookS2) (bprofs : List FastProf) (part : List Nat)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (mis : List Nat) :
    List Nat → List Nat → Bool
  | [], _ => true
  | fW5 :: fws, ws =>
    match checkE5WitnessGoD books bprofs part ups fW5 mis ws with
    | none => false
    | some ws2 => checkE5WitnessGoW books bprofs part ups mis fws ws2

def splitByMask (mask : Nat) : List FastIvl → List FastIvl × List FastIvl
  | [] => ([], [])
  | x :: rest =>
    let p := splitByMask (Nat.shiftRight mask 1) rest
    bif Nat.beq (Nat.land mask 1) 1 then (x :: p.1, p.2) else (p.1, x :: p.2)

def checkI2Cert (books : List BookS2) (bprofs : List FastProf) (part : List Nat) :
    List (List FastIvl) → I2Cert → Bool
  | cur, .L w =>
    checkWitness books bprofs part (cur.map boxSummaryBP00) w
  | cur, .E ws =>
    let m := cur.length
    let adj := boxAdjFast cur
    bif adj.any (fun a => !Nat.beq a 0) then
      let mis := allMis m adj
      let ups := cur.map boxSummary4
      checkE5WitnessGoW books bprofs part ups (allMis m (boxAdjFastD cur)) mis ws
    else false
  | cur, .S idx mask l r =>
    let sp := splitByMask mask (cur.getD idx [])
    checkI2Cert books bprofs part (cur.set idx sp.1) l &&
    checkI2Cert books bprofs part (cur.set idx sp.2) r

/-! ### 4. Concrete Evaluation Semantics and Soundness Proof -/

def BoxLe (a b : Box) : Prop := a.f ≤ b.f ∧ a.e ≤ b.e ∧ a.v ≤ b.v

def BoxPairLe (a b : BoxPair) : Prop :=
  BoxLe a.b1 b.b1 ∧ (b.h2 = true → a.h2 = true ∧ BoxLe a.b2 b.b2)

private theorem nMax_ge_left (a b : Nat) : a ≤ nMax a b := by
  unfold nMax
  cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.le_of_ble_eq_true h

private theorem nMax_ge_right (a b : Nat) : b ≤ nMax a b := by
  unfold nMax
  cases h : Nat.ble a b
  · have hlt : b < a := Nat.gt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    exact Nat.le_of_lt hlt
  · exact Nat.le_refl b

private theorem boxLe_refl (a : Box) : BoxLe a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem boxLe_trans {a b c : Box} (h1 : BoxLe a b) (h2 : BoxLe b c) : BoxLe a c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

private theorem boxPairLe_refl (a : BoxPair) : BoxPairLe a a :=
  ⟨boxLe_refl a.b1, fun h => ⟨h, boxLe_refl a.b2⟩⟩

private theorem boxPairLe_trans {a b c : BoxPair} (h1 : BoxPairLe a b) (h2 : BoxPairLe b c) :
    BoxPairLe a c :=
  ⟨boxLe_trans h1.1 h2.1, fun hc =>
    let ⟨hb, hbc⟩ := h2.2 hc
    let ⟨ha, hab⟩ := h1.2 hb
    ⟨ha, boxLe_trans hab hbc⟩⟩

private theorem boxPairLe_step_left (acc x : BoxPair) : BoxPairLe acc (boxPairStep acc x) := by
  refine ⟨⟨nMax_ge_left _ _, nMax_ge_left _ _, nMax_ge_left _ _⟩, fun hh => ?_⟩
  simp only [boxPairStep, Bool.and_eq_true] at hh ⊢
  rw [hh.1, hh.2]
  exact ⟨rfl, ⟨nMax_ge_left _ _, nMax_ge_left _ _, nMax_ge_left _ _⟩⟩

private theorem boxPairLe_step_right (acc x : BoxPair) : BoxPairLe x (boxPairStep acc x) := by
  refine ⟨⟨nMax_ge_right _ _, nMax_ge_right _ _, nMax_ge_right _ _⟩, fun hh => ?_⟩
  simp only [boxPairStep, Bool.and_eq_true] at hh ⊢
  rw [hh.1, hh.2]
  exact ⟨rfl, ⟨nMax_ge_right _ _, nMax_ge_right _ _, nMax_ge_right _ _⟩⟩

private theorem boxSummaryBP00Go_acc (acc : BoxPair) (l : List FastIvl) :
    BoxPairLe acc (boxSummaryBP00Go acc l) := by
  induction l generalizing acc with
  | nil => exact boxPairLe_refl acc
  | cons y ys ih => exact boxPairLe_trans (boxPairLe_step_left acc y.b00) (ih _)

private theorem mem_boxSummaryBP00Go {acc : BoxPair} {l : List FastIvl} {x : FastIvl} (hx : x ∈ l) :
    BoxPairLe x.b00 (boxSummaryBP00Go acc l) := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact boxPairLe_trans (boxPairLe_step_right acc x.b00) (boxSummaryBP00Go_acc _ ys)
    | tail _ hmem => exact ih hmem

theorem mem_boxSummaryBP00 {l : List FastIvl} {x : FastIvl} (hx : x ∈ l) :
    BoxPairLe x.b00 (boxSummaryBP00 l) := by
  cases l with
  | nil => cases hx
  | cons y ys =>
    cases hx with
    | head => exact boxSummaryBP00Go_acc x.b00 ys
    | tail _ hmem => exact mem_boxSummaryBP00Go hmem

private theorem boxSummary4Go_acc (a00 a10 a01 a11 : BoxPair) (l : List FastIvl) :
    let r := boxSummary4Go a00 a10 a01 a11 l
    BoxPairLe a00 r.1 ∧ BoxPairLe a10 r.2.1 ∧ BoxPairLe a01 r.2.2.1 ∧ BoxPairLe a11 r.2.2.2 := by
  induction l generalizing a00 a10 a01 a11 with
  | nil => exact ⟨boxPairLe_refl _, boxPairLe_refl _, boxPairLe_refl _, boxPairLe_refl _⟩
  | cons y ys ih =>
    have h := ih (boxPairStep a00 y.b00) (boxPairStep a10 y.b10)
      (boxPairStep a01 y.b01) (boxPairStep a11 y.b11)
    exact ⟨boxPairLe_trans (boxPairLe_step_left _ _) h.1,
      boxPairLe_trans (boxPairLe_step_left _ _) h.2.1,
      boxPairLe_trans (boxPairLe_step_left _ _) h.2.2.1,
      boxPairLe_trans (boxPairLe_step_left _ _) h.2.2.2⟩

private theorem mem_boxSummary4Go {a00 a10 a01 a11 : BoxPair} {l : List FastIvl} {x : FastIvl}
    (hx : x ∈ l) :
    let r := boxSummary4Go a00 a10 a01 a11 l
    BoxPairLe x.b00 r.1 ∧ BoxPairLe x.b10 r.2.1 ∧ BoxPairLe x.b01 r.2.2.1 ∧ BoxPairLe x.b11 r.2.2.2 := by
  induction l generalizing a00 a10 a01 a11 with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head =>
      have h := boxSummary4Go_acc (boxPairStep a00 x.b00) (boxPairStep a10 x.b10)
        (boxPairStep a01 x.b01) (boxPairStep a11 x.b11) ys
      exact ⟨boxPairLe_trans (boxPairLe_step_right _ _) h.1,
        boxPairLe_trans (boxPairLe_step_right _ _) h.2.1,
        boxPairLe_trans (boxPairLe_step_right _ _) h.2.2.1,
        boxPairLe_trans (boxPairLe_step_right _ _) h.2.2.2⟩
    | tail _ hmem => exact ih hmem

theorem mem_boxSummary4 {l : List FastIvl} {x : FastIvl} (hx : x ∈ l) (gw gd : Bool) :
    BoxPairLe (pickIvl4 gw gd x) (pickBP4 gw gd (boxSummary4 l)) := by
  have hall :
      let r := boxSummary4 l
      BoxPairLe x.b00 r.1 ∧ BoxPairLe x.b10 r.2.1 ∧ BoxPairLe x.b01 r.2.2.1 ∧ BoxPairLe x.b11 r.2.2.2 := by
    cases l with
    | nil => cases hx
    | cons y ys =>
      cases hx with
      | head => exact boxSummary4Go_acc x.b00 x.b10 x.b01 x.b11 ys
      | tail _ hmem => exact mem_boxSummary4Go hmem
  cases gw <;> cases gd <;> simp [pickIvl4, pickBP4]
  · exact hall.1
  · exact hall.2.2.1
  · exact hall.2.1
  · exact hall.2.2.2

/-- Concrete evaluation predicate for a chosen profile `fp`, masks `fW5 fD5 cmask`,
and concrete `xs : List FastIvl` matching `part : List Nat`. -/
def ConcreteEval (books : List BookS2) (fp : FastProf) (fW5 fD5 cmask : Nat)
    (part : List Nat) (xs : List FastIvl) : Prop :=
  let rec go (keep fW fD cm f e v : Nat) : List Nat → List FastIvl → Prop
    | sm :: ps, x :: rest =>
      if Nat.land sm keep = 0 then
        go keep (Nat.shiftRight fW 1) (Nat.shiftRight fD 1) (Nat.shiftRight cm 1) f e v ps rest
      else
        let bp := pickIvl4 (Nat.beq (Nat.land fW 1) 0) (Nat.beq (Nat.land fD 1) 0) x
        if Nat.land cm 1 = 1 then
          bp.h2 = true ∧ go keep (Nat.shiftRight fW 1) (Nat.shiftRight fD 1) (Nat.shiftRight cm 1)
            (f + bp.b2.f) (e + bp.b2.e) (v + bp.b2.v) ps rest
        else
          go keep (Nat.shiftRight fW 1) (Nat.shiftRight fD 1) (Nat.shiftRight cm 1)
            (f + bp.b1.f) (e + bp.b1.e) (v + bp.b1.v) ps rest
    | _, _ => fitsAnyBookS2 books fp.pc fp.dc fp.wc fp.oC fp.sC f e v = true
  go (Nat.sub 31 fp.km) fW5 fD5 cmask fp.affFee 0 0 part xs

private theorem checkOneWitnessGo_sound {books : List BookS2} {fp : FastProf}
    {keep cmask f e v f' e' v' : Nat} {part : List Nat}
    {xs : List FastIvl} {bps : List BoxPair}
    (hf : f ≤ f') (he : e ≤ e') (hv : v ≤ v')
    (hlen : xs.length = bps.length)
    (hle : ∀ i (h1 : i < xs.length) (h2 : i < bps.length), BoxPairLe (xs[i]'h1).b00 (bps[i]'h2))
    (fW fD : Nat)
    (hW : ∀ i, i < xs.length → Nat.land (Nat.shiftRight fW i) 1 = 1)
    (hD : ∀ i, i < xs.length → Nat.land (Nat.shiftRight fD i) 1 = 1)
    (hok : checkOneWitnessGo books fp.pc fp.dc fp.wc fp.oC fp.sC keep cmask f' e' v' part bps = true) :
    ConcreteEval.go books fp keep fW fD cmask f e v part xs := by
  induction part generalizing xs bps cmask f e v f' e' v' fW fD with
  | nil =>
    cases xs <;> cases bps <;> simp_all [checkOneWitnessGo, ConcreteEval.go]
    all_goals exact fitsAnyBookS2_mono hf he hv hok
  | cons sm ps ih =>
    cases xs with
    | nil =>
      cases bps with
      | nil => exact fitsAnyBookS2_mono hf he hv hok
      | cons _ _ => simp at hlen
    | cons x xrest =>
      cases bps with
      | nil => simp at hlen
      | cons bp brest =>
        have hlen' : xrest.length = brest.length := Nat.succ.inj hlen
        have hle0 : BoxPairLe x.b00 bp := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hle' : ∀ i (h1 : i < xrest.length) (h2 : i < brest.length),
            BoxPairLe (xrest[i]'h1).b00 (brest[i]'h2) :=
          fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        have hW0 : Nat.land fW 1 = 1 := by simpa using hW 0 (Nat.zero_lt_succ _)
        have hD0 : Nat.land fD 1 = 1 := by simpa using hD 0 (Nat.zero_lt_succ _)
        have hW' : ∀ i, i < xrest.length → Nat.land (Nat.shiftRight (Nat.shiftRight fW 1) i) 1 = 1 := by
          intro i hi
          change ((fW >>> 1) >>> i) &&& 1 = 1
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
            ← Nat.pow_add, Nat.add_comm 1 i, ← Nat.shiftRight_eq_div_pow]
          exact hW (i + 1) (Nat.succ_lt_succ hi)
        have hD' : ∀ i, i < xrest.length → Nat.land (Nat.shiftRight (Nat.shiftRight fD 1) i) 1 = 1 := by
          intro i hi
          change ((fD >>> 1) >>> i) &&& 1 = 1
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
            ← Nat.pow_add, Nat.add_comm 1 i, ← Nat.shiftRight_eq_div_pow]
          exact hD (i + 1) (Nat.succ_lt_succ hi)
        unfold ConcreteEval.go
        unfold checkOneWitnessGo at hok
        by_cases hskip : Nat.land sm keep = 0
        · rw [if_pos hskip]
          have hbeq : Nat.beq (Nat.land sm keep) 0 = true := Nat.beq_eq.mpr hskip
          rw [hbeq] at hok
          exact ih hf he hv hlen' hle' _ _ hW' hD' hok
        · rw [if_neg hskip]
          have hbeq : Nat.beq (Nat.land sm keep) 0 = false :=
            Bool.eq_false_iff.mpr fun h => hskip (Nat.beq_eq.mp h)
          rw [hbeq] at hok
          have hgw : Nat.beq (Nat.land fW 1) 0 = false := by rw [hW0]; rfl
          have hgd : Nat.beq (Nat.land fD 1) 0 = false := by rw [hD0]; rfl
          simp only [hgw, hgd, pickIvl4, cond_false]
          by_cases hcm : Nat.land cmask 1 = 1
          · rw [if_pos hcm]
            have hcb : Nat.beq (Nat.land cmask 1) 1 = true := Nat.beq_eq.mpr hcm
            simp only [cond_false, hcb, cond_true, Bool.and_eq_true] at hok
            have ⟨hh2, hbox2⟩ := hle0.2 hok.1
            exact ⟨hh2, ih (Nat.add_le_add hf hbox2.1) (Nat.add_le_add he hbox2.2.1)
              (Nat.add_le_add hv hbox2.2.2) hlen' hle' _ _ hW' hD' hok.2⟩
          · rw [if_neg hcm]
            have hcb : Nat.beq (Nat.land cmask 1) 1 = false :=
              Bool.eq_false_iff.mpr fun h => hcm (Nat.beq_eq.mp h)
            simp only [cond_false, hcb] at hok
            exact ih (Nat.add_le_add hf hle0.1.1) (Nat.add_le_add he hle0.1.2.1)
              (Nat.add_le_add hv hle0.1.2.2) hlen' hle' _ _ hW' hD' hok

private theorem checkOneWitness4Go_sound {books : List BookS2} {fp : FastProf}
    {keep fW fD cmask f e v f' e' v' : Nat} {part : List Nat}
    {xs : List FastIvl} {ups : List (BoxPair × BoxPair × BoxPair × BoxPair)}
    (hf : f ≤ f') (he : e ≤ e') (hv : v ≤ v')
    (hlen : xs.length = ups.length)
    (hle : ∀ i (h1 : i < xs.length) (h2 : i < ups.length) (gw gd : Bool),
      BoxPairLe (pickIvl4 gw gd (xs[i]'h1)) (pickBP4 gw gd (ups[i]'h2)))
    (hok : checkOneWitness4Go books fp.pc fp.dc fp.wc fp.oC fp.sC keep fW fD cmask f' e' v' part ups = true) :
    ConcreteEval.go books fp keep fW fD cmask f e v part xs := by
  induction part generalizing xs ups fW fD cmask f e v f' e' v' with
  | nil =>
    cases xs <;> cases ups <;> simp_all [checkOneWitness4Go, ConcreteEval.go]
    all_goals exact fitsAnyBookS2_mono hf he hv hok
  | cons sm ps ih =>
    cases xs with
    | nil =>
      cases ups with
      | nil => exact fitsAnyBookS2_mono hf he hv hok
      | cons _ _ => simp at hlen
    | cons x xrest =>
      cases ups with
      | nil => simp at hlen
      | cons u urest =>
        have hlen' : xrest.length = urest.length := Nat.succ.inj hlen
        have hle' : ∀ i (h1 : i < xrest.length) (h2 : i < urest.length) (gw gd : Bool),
            BoxPairLe (pickIvl4 gw gd (xrest[i]'h1)) (pickBP4 gw gd (urest[i]'h2)) :=
          fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        unfold ConcreteEval.go
        unfold checkOneWitness4Go at hok
        by_cases hskip : Nat.land sm keep = 0
        · rw [if_pos hskip]
          have hbeq : Nat.beq (Nat.land sm keep) 0 = true := Nat.beq_eq.mpr hskip
          rw [hbeq] at hok
          exact ih hf he hv hlen' hle' hok
        · rw [if_neg hskip]
          have hbeq : Nat.beq (Nat.land sm keep) 0 = false :=
            Bool.eq_false_iff.mpr fun h => hskip (Nat.beq_eq.mp h)
          rw [hbeq] at hok
          have hle0 := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            (Nat.beq (Nat.land fW 1) 0) (Nat.beq (Nat.land fD 1) 0)
          by_cases hcm : Nat.land cmask 1 = 1
          · rw [if_pos hcm]
            have hcb : Nat.beq (Nat.land cmask 1) 1 = true := Nat.beq_eq.mpr hcm
            simp only [cond_false, hcb, cond_true, Bool.and_eq_true] at hok
            have ⟨hh2, hbox2⟩ := hle0.2 hok.1
            exact ⟨hh2, ih (Nat.add_le_add hf hbox2.1) (Nat.add_le_add he hbox2.2.1)
              (Nat.add_le_add hv hbox2.2.2) hlen' hle' hok.2⟩
          · rw [if_neg hcm]
            have hcb : Nat.beq (Nat.land cmask 1) 1 = false :=
              Bool.eq_false_iff.mpr fun h => hcm (Nat.beq_eq.mp h)
            simp only [cond_false, hcb] at hok
            exact ih (Nat.add_le_add hf hle0.1.1) (Nat.add_le_add he hle0.1.2.1)
              (Nat.add_le_add hv hle0.1.2.2) hlen' hle' hok

private theorem getFastProf_spec {k : Nat} {bprofs : List FastProf} {fp : FastProf}
    (h : getFastProf k bprofs = some fp) :
    ∃ hk : k < bprofs.length, bprofs[k]'hk = fp := by
  induction bprofs generalizing k with
  | nil => simp [getFastProf] at h
  | cons p ps ih =>
    cases k with
    | zero =>
      simp [getFastProf] at h
      exact ⟨Nat.zero_lt_succ _, h⟩
    | succ k' =>
      simp only [getFastProf] at h
      obtain ⟨hk, heq⟩ := ih h
      exact ⟨Nat.succ_lt_succ hk, heq⟩

private theorem checkE5WitnessGoD_mem {books : List BookS2} {bprofs : List FastProf}
    {part : List Nat} {ups : List (BoxPair × BoxPair × BoxPair × BoxPair)} {fW5 : Nat}
    {ds ws ws2 : List Nat}
    (h : checkE5WitnessGoD books bprofs part ups fW5 ds ws = some ws2) :
    ∀ fD5 ∈ ds, ∃ w, checkWitness4 books bprofs part ups fW5 fD5 w = true := by
  induction ds generalizing ws with
  | nil => intro _ hm; cases hm
  | cons d ds ih =>
    cases ws with
    | nil => simp [checkE5WitnessGoD] at h
    | cons w ws' =>
      simp only [checkE5WitnessGoD] at h
      cases hw : checkWitness4 books bprofs part ups fW5 d w with
      | false => rw [hw] at h; cases h
      | true =>
        rw [hw] at h
        intro fD5 hfD5
        cases hfD5 with
        | head => exact ⟨w, hw⟩
        | tail _ hmem => exact ih h fD5 hmem

private theorem checkE5WitnessGoW_mem {books : List BookS2} {bprofs : List FastProf}
    {part : List Nat} {ups : List (BoxPair × BoxPair × BoxPair × BoxPair)}
    {mis fws ws : List Nat}
    (h : checkE5WitnessGoW books bprofs part ups mis fws ws = true) :
    ∀ fW5 ∈ fws, ∀ fD5 ∈ mis, ∃ w, checkWitness4 books bprofs part ups fW5 fD5 w = true := by
  induction fws generalizing ws with
  | nil => intro _ hm; cases hm
  | cons fw fws ih =>
    simp only [checkE5WitnessGoW] at h
    cases hd : checkE5WitnessGoD books bprofs part ups fw mis ws with
    | none => rw [hd] at h; cases h
    | some ws2 =>
      rw [hd] at h
      intro fW5 hfW5 fD5 hfD5
      cases hfW5 with
      | head => exact checkE5WitnessGoD_mem hd fD5 hfD5
      | tail _ hmem => exact ih h fW5 hmem fD5 hfD5

private theorem splitByMask_mem {mask : Nat} {l : List FastIvl} {x : FastIvl} (hx : x ∈ l) :
    x ∈ (splitByMask mask l).1 ∨ x ∈ (splitByMask mask l).2 := by
  induction l generalizing mask with
  | nil => cases hx
  | cons y ys ih =>
    simp only [splitByMask]
    cases hx with
    | head =>
      cases Nat.beq (Nat.land mask 1) 1
      · exact Or.inr (List.Mem.head _)
      · exact Or.inl (List.Mem.head _)
    | tail _ hmem =>
      rcases ih (mask := Nat.shiftRight mask 1) hmem with h1 | h2
      · cases Nat.beq (Nat.land mask 1) 1
        · exact Or.inl h1
        · exact Or.inl (List.Mem.tail _ h1)
      · cases Nat.beq (Nat.land mask 1) 1
        · exact Or.inr (List.Mem.tail _ h2)
        · exact Or.inr h2

/-! ### 5. Bitwise Adjacency & Maximal Independent Set Soundness -/

private theorem bit_test_lt_pow2 {n k : Nat} (hk : k < n) :
    Nat.land (Nat.shiftRight (Nat.shiftLeft 1 n - 1) k) 1 = 1 := by
  have h1 : Nat.shiftLeft 1 n = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [h1]
  change ((2 ^ n - 1) >>> k) &&& 1 = 1
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
  have hpos : 1 ≤ 2 ^ (n - k) := Nat.one_le_pow _ _ (by decide)
  have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdiv : (2 ^ n - 1) / 2 ^ k = 2 ^ (n - k) - 1 := by
    have hmul : (2 ^ (n - k) - 1) * 2 ^ k + (2 ^ k - 1) = 2 ^ n - 1 := by
      have h2 : (2 ^ (n - k) - 1) * 2 ^ k = 2 ^ n - 2 ^ k := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hpow]
      have hge : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk)
      omega
    rw [← hmul, Nat.mul_comm (2 ^ (n - k) - 1) (2 ^ k), Nat.mul_add_div hposk,
        Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.add_zero]
  rw [hdiv]
  have hodd : (2 ^ (n - k) - 1) % 2 = 1 := by
    cases hm : n - k with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ]
      have hposm : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
  rw [Nat.and_one_is_mod, hodd]

private theorem testBit_eq_land_shift (x i : Nat) :
    x.testBit i = Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1 := by
  change x.testBit i = Nat.beq ((x >>> i) &&& 1) 1
  rw [Nat.testBit, Nat.one_and_eq_mod_two, Nat.and_one_is_mod]
  cases h : (x >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (x >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem land_eq_zero_iff_testBit (a b : Nat) :
    Nat.land a b = 0 ↔ ∀ j, a.testBit j = true → b.testBit j = false := by
  constructor
  · intro h j ha
    have ht : (a &&& b).testBit j = false := by rw [show a &&& b = 0 from h]; simp
    rw [Nat.testBit_and, ha] at ht
    simpa using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    change (a &&& b).testBit j = (0 : Nat).testBit j
    rw [Nat.zero_testBit, Nat.testBit_and]
    cases ha : a.testBit j
    · rfl
    · rw [h j ha]; rfl

private theorem adjRowGo_testBit (si : List FastIvl) (i j0 : Nat) (l : List (List FastIvl)) (acc k : Nat) :
    (adjRowGo si i j0 l acc).testBit k =
      (acc.testBit k ||
        if hk : j0 ≤ k ∧ k < j0 + l.length then
          (!Nat.beq i k) && allPairsEdge5 si (l[k - j0]'(by omega))
        else false) := by
  induction l generalizing j0 acc with
  | nil =>
    simp only [adjRowGo, List.length_nil, Nat.add_zero]
    have hno : ¬ (j0 ≤ k ∧ k < j0) := by omega
    simp only [hno, ↓reduceDIte, Bool.or_false]
  | cons sj rest ih =>
    simp only [adjRowGo]
    rw [ih]
    by_cases hkj : k = j0
    · subst hkj
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
      have hin : k ≤ k ∧ k < k + (sj :: rest).length := by simp
      simp only [Nat.add_eq, hnot, ↓reduceDIte, Bool.or_false, hin, Nat.sub_self, List.getElem_cons_zero]
      cases hEq : Nat.beq i k
      · cases hAll : allPairsEdge5 si sj
        · simp
        · simp only [Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.true_and]
          have hbit : (Nat.lor acc (Nat.shiftLeft 1 k)).testBit k = true := by
            change (acc ||| (1 <<< k)).testBit k = true
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            simp
          rw [hbit]
          simp
      · simp
    · have hnot1 : (Nat.shiftLeft 1 j0).testBit k = false := by
        change (1 <<< j0).testBit k = false
        rw [Nat.testBit_shiftLeft]
        by_cases hlt : j0 ≤ k
        · have hne : k - j0 ≠ 0 := by omega
          have h1 : (1 : Nat).testBit (k - j0) = false := by
            cases hm : k - j0 with
            | zero => omega
            | succ m => simp [Nat.testBit_succ]
          simp [hlt, h1]
        · simp [hlt]
      have hacc' : (bif Nat.beq i j0 then acc else bif allPairsEdge5 si sj then Nat.lor acc (Nat.shiftLeft 1 j0) else acc).testBit k = acc.testBit k := by
        cases Nat.beq i j0 <;> cases allPairsEdge5 si sj
        · rfl
        · change (acc ||| Nat.shiftLeft 1 j0).testBit k = acc.testBit k
          rw [Nat.testBit_or, hnot1, Bool.or_false]
        · rfl
        · rfl
      rw [hacc']
      simp only [Nat.add_eq]
      by_cases hin : j0 + 1 ≤ k ∧ k < j0 + 1 + rest.length
      · have hin2 : j0 ≤ k ∧ k < j0 + (sj :: rest).length := by simp only [List.length_cons]; omega
        simp only [hin, hin2, ↓reduceDIte]
        have hidx : k - j0 = (k - (j0 + 1)) + 1 := by omega
        simp [hidx]
      · have hin2 : ¬ (j0 ≤ k ∧ k < j0 + (sj :: rest).length) := by simp only [List.length_cons]; omega
        simp only [hin, hin2, ↓reduceDIte]

private theorem boxAdjFastGo_length (cur : List (List FastIvl)) (i : Nat) (l : List (List FastIvl)) :
    (boxAdjFastGo cur i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [boxAdjFastGo, ih]

private theorem boxAdjFastGo_getElem (cur : List (List FastIvl)) (i : Nat) (l : List (List FastIvl))
    (k : Nat) (hk : k < l.length) :
    (boxAdjFastGo cur i l)[k]'(by rw [boxAdjFastGo_length]; exact hk) =
      adjRowGo (l[k]'hk) (i + k) 0 cur 0 := by
  induction l generalizing i k with
  | nil => cases hk
  | cons si rest ih =>
    cases k with
    | zero => simp [boxAdjFastGo]
    | succ k' =>
      simp only [boxAdjFastGo, List.getElem_cons_succ]
      rw [ih (i + 1) k' (Nat.lt_of_succ_lt_succ hk)]
      congr 1; omega

theorem boxAdjFast_testBit (cur : List (List FastIvl)) (i : Nat) (hi : i < cur.length) (j : Nat) :
    ((boxAdjFast cur)[i]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hi)).testBit j =
      if hj : j < cur.length then
        (!Nat.beq i j) && allPairsEdge5 (cur[i]'hi) (cur[j]'hj)
      else false := by
  unfold boxAdjFast
  rw [boxAdjFastGo_getElem cur 0 cur i hi]
  simp only [Nat.zero_add]
  rw [adjRowGo_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

private theorem allPairsEdge5_symm (s1 s2 : List FastIvl) :
    allPairsEdge5 s1 s2 = allPairsEdge5 s2 s1 := by
  by_cases h : allPairsEdge5 s1 s2 = true
  · rw [h]; symm
    unfold allPairsEdge5 at h ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, fun y hy x hx => by rw [pairEdge5B_symm]; exact h.2 x hx y hy⟩
  · have hf : allPairsEdge5 s1 s2 = false := Bool.eq_false_iff.mpr h
    rw [hf]; symm
    apply Bool.eq_false_iff.mpr
    intro h2
    unfold allPairsEdge5 at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
    apply h
    unfold allPairsEdge5
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨⟨h2.1.2, h2.1.1⟩, fun x hx y hy => by rw [pairEdge5B_symm]; exact h2.2 y hy x hx⟩

private theorem boxAdjFast_symm (cur : List (List FastIvl))
    (i j : Nat) (hi : i < cur.length) (hj : j < cur.length) :
    ((boxAdjFast cur)[i]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hi)).testBit j =
    ((boxAdjFast cur)[j]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hj)).testBit i := by
  rw [boxAdjFast_testBit cur i hi j, boxAdjFast_testBit cur j hj i]
  simp only [hj, hi, ↓reduceDIte]
  rw [allPairsEdge5_symm]
  cases h : Nat.beq i j
  · have hne : i ≠ j := fun heq => by rw [Nat.beq_eq.mpr heq] at h; cases h
    have h2 : Nat.beq j i = false := Bool.eq_false_iff.mpr fun hji => hne (Nat.beq_eq.mp hji).symm
    rw [h2]
  · have heq : i = j := Nat.beq_eq.mp h
    subst heq; rw [h]

private theorem adjRowGoD_testBit (si : List FastIvl) (i j0 : Nat) (l : List (List FastIvl)) (acc k : Nat) :
    (adjRowGoD si i j0 l acc).testBit k =
      (acc.testBit k ||
        if hk : j0 ≤ k ∧ k < j0 + l.length then
          (!Nat.beq i k) && allPairsEdge5D si (l[k - j0]'(by omega))
        else false) := by
  induction l generalizing j0 acc with
  | nil =>
    simp only [adjRowGoD, List.length_nil, Nat.add_zero]
    have hno : ¬ (j0 ≤ k ∧ k < j0) := by omega
    simp only [hno, ↓reduceDIte, Bool.or_false]
  | cons sj rest ih =>
    simp only [adjRowGoD]
    rw [ih]
    by_cases hkj : k = j0
    · subst hkj
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
      have hin : k ≤ k ∧ k < k + (sj :: rest).length := by simp
      simp only [Nat.add_eq, hnot, ↓reduceDIte, Bool.or_false, hin, Nat.sub_self, List.getElem_cons_zero]
      cases hEq : Nat.beq i k
      · cases hAll : allPairsEdge5D si sj
        · simp
        · simp only [Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.true_and]
          have hbit : (Nat.lor acc (Nat.shiftLeft 1 k)).testBit k = true := by
            change (acc ||| (1 <<< k)).testBit k = true
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            simp
          rw [hbit]
          simp
      · simp
    · have hnot1 : (Nat.shiftLeft 1 j0).testBit k = false := by
        change (1 <<< j0).testBit k = false
        rw [Nat.testBit_shiftLeft]
        by_cases hlt : j0 ≤ k
        · have hne : k - j0 ≠ 0 := by omega
          have h1 : (1 : Nat).testBit (k - j0) = false := by
            cases hm : k - j0 with
            | zero => omega
            | succ m => simp [Nat.testBit_succ]
          simp [hlt, h1]
        · simp [hlt]
      have hacc' : (bif Nat.beq i j0 then acc else bif allPairsEdge5D si sj then Nat.lor acc (Nat.shiftLeft 1 j0) else acc).testBit k = acc.testBit k := by
        cases Nat.beq i j0 <;> cases allPairsEdge5D si sj
        · rfl
        · change (acc ||| Nat.shiftLeft 1 j0).testBit k = acc.testBit k
          rw [Nat.testBit_or, hnot1, Bool.or_false]
        · rfl
        · rfl
      rw [hacc']
      simp only [Nat.add_eq]
      by_cases hin : j0 + 1 ≤ k ∧ k < j0 + 1 + rest.length
      · have hin2 : j0 ≤ k ∧ k < j0 + (sj :: rest).length := by simp only [List.length_cons]; omega
        simp only [hin, hin2, ↓reduceDIte]
        have hidx : k - j0 = (k - (j0 + 1)) + 1 := by omega
        simp [hidx]
      · have hin2 : ¬ (j0 ≤ k ∧ k < j0 + (sj :: rest).length) := by simp only [List.length_cons]; omega
        simp only [hin, hin2, ↓reduceDIte]

private theorem boxAdjFastDGo_length (cur : List (List FastIvl)) (i : Nat) (l : List (List FastIvl)) :
    (boxAdjFastDGo cur i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [boxAdjFastDGo, ih]

private theorem boxAdjFastDGo_getElem (cur : List (List FastIvl)) (i : Nat) (l : List (List FastIvl))
    (k : Nat) (hk : k < l.length) :
    (boxAdjFastDGo cur i l)[k]'(by rw [boxAdjFastDGo_length]; exact hk) =
      adjRowGoD (l[k]'hk) (i + k) 0 cur 0 := by
  induction l generalizing i k with
  | nil => cases hk
  | cons si rest ih =>
    cases k with
    | zero => simp [boxAdjFastDGo]
    | succ k' =>
      simp only [boxAdjFastDGo, List.getElem_cons_succ]
      rw [ih (i + 1) k' (Nat.lt_of_succ_lt_succ hk)]
      congr 1; omega

theorem boxAdjFastD_testBit (cur : List (List FastIvl)) (i : Nat) (hi : i < cur.length) (j : Nat) :
    ((boxAdjFastD cur)[i]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hi)).testBit j =
      if hj : j < cur.length then
        (!Nat.beq i j) && allPairsEdge5D (cur[i]'hi) (cur[j]'hj)
      else false := by
  unfold boxAdjFastD
  rw [boxAdjFastDGo_getElem cur 0 cur i hi]
  simp only [Nat.zero_add]
  rw [adjRowGoD_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

private theorem allPairsEdge5D_symm (s1 s2 : List FastIvl) :
    allPairsEdge5D s1 s2 = allPairsEdge5D s2 s1 := by
  by_cases h : allPairsEdge5D s1 s2 = true
  · rw [h]; symm
    unfold allPairsEdge5D at h ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, fun y hy x hx => by rw [pairEdge5BD_symm]; exact h.2 x hx y hy⟩
  · have hf : allPairsEdge5D s1 s2 = false := Bool.eq_false_iff.mpr h
    rw [hf]; symm
    apply Bool.eq_false_iff.mpr
    intro h2
    unfold allPairsEdge5D at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
    apply h
    unfold allPairsEdge5D
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    exact ⟨⟨h2.1.2, h2.1.1⟩, fun x hx y hy => by rw [pairEdge5BD_symm]; exact h2.2 y hy x hx⟩

private theorem boxAdjFastD_symm (cur : List (List FastIvl))
    (i j : Nat) (hi : i < cur.length) (hj : j < cur.length) :
    ((boxAdjFastD cur)[i]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hi)).testBit j =
    ((boxAdjFastD cur)[j]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hj)).testBit i := by
  rw [boxAdjFastD_testBit cur i hi j, boxAdjFastD_testBit cur j hj i]
  simp only [hj, hi, ↓reduceDIte]
  rw [allPairsEdge5D_symm]
  cases h : Nat.beq i j
  · have hne : i ≠ j := fun heq => by rw [Nat.beq_eq.mpr heq] at h; cases h
    have h2 : Nat.beq j i = false := Bool.eq_false_iff.mpr fun hji => hne (Nat.beq_eq.mp hji).symm
    rw [h2]
  · have heq : i = j := Nat.beq_eq.mp h
    subst heq; rw [h]

private theorem isMisGo_iff (mask i0 : Nat) (l : List Nat) :
    isMisGo mask i0 l = true ↔
      ∀ k (hk : k < l.length),
        (mask.testBit (i0 + k) = true → Nat.land mask (l[k]'hk) = 0) ∧
        (mask.testBit (i0 + k) = false → Nat.land mask (l[k]'hk) ≠ 0) := by
  induction l generalizing i0 with
  | nil => simp [isMisGo]
  | cons a rest ih =>
    simp only [isMisGo, Bool.and_eq_true]
    rw [ih (i0 + 1), ← testBit_eq_land_shift]
    constructor
    · intro ⟨h0, hrest⟩ k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        cases hm : mask.testBit i0
        · rw [hm] at h0
          simp only [Bool.cond_false, Bool.not_eq_true'] at h0
          exact ⟨(fun hc => by cases hc), (fun _ heq => by rw [Nat.beq_eq.mpr heq] at h0; cases h0)⟩
        · rw [hm] at h0
          simp only [Bool.cond_true, Nat.beq_eq] at h0
          exact ⟨fun _ => h0, fun hc => by cases hc⟩
      | succ k' =>
        have hr := hrest k' (Nat.lt_of_succ_lt_succ hk)
        have hidx : i0 + (k' + 1) = i0 + 1 + k' := by omega
        simpa [hidx] using hr
    · intro hall
      constructor
      · have h0 := hall 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        cases hm : mask.testBit i0
        · simp only [cond_false, Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr (fun heq => h0.2 hm (Nat.beq_eq.mp heq))
        · simp only [cond_true, Nat.beq_eq]
          exact h0.1 hm
      · intro k hk
        have hs := hall (k + 1) (Nat.succ_lt_succ hk)
        have hidx : i0 + 1 + k = i0 + (k + 1) := by omega
        simpa [hidx] using hs

private theorem mem_allMisGo_iff (adj : List Nat) (n lo x : Nat) :
    x ∈ allMisGo adj n lo ↔ lo ≤ x ∧ x < lo + n ∧ isMisGo x 0 adj = true := by
  induction n generalizing lo with
  | zero =>
    simp [allMisGo]; omega
  | succ k ih =>
    simp only [allMisGo]
    cases hm : isMisGo lo 0 adj with
    | true =>
      simp only [cond_true, List.mem_cons]
      rw [ih (lo + 1)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by omega, hm⟩
        · exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        by_cases heq : x = lo
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, by omega, h3⟩
    | false =>
      simp only [cond_false]
      rw [ih (lo + 1)]
      constructor
      · intro ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        have hne : x ≠ lo := by intro heq; subst heq; rw [h3] at hm; cases hm
        exact ⟨by omega, by omega, h3⟩

/-- Greedy extension of an independent set `bad` to a maximal independent set in `allMis m adj`. -/
def extendMis (adj : List Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | k + 1, mask =>
    let a := adj.getD k 0
    let mask' := bif Nat.beq (Nat.land mask a) 0 then Nat.lor mask (Nat.shiftLeft 1 k) else mask
    extendMis adj k mask'

theorem exists_mis_superset (cur : List (List FastIvl)) (bad : Nat)
    (hbound : ∀ j, cur.length ≤ j → bad.testBit j = false)
    (hind : ∀ i (hi : i < cur.length), bad.testBit i = true →
      Nat.land bad ((boxAdjFast cur)[i]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hi)) = 0) :
    ∃ mis ∈ allMis cur.length (boxAdjFast cur),
      ∀ i, i < cur.length → bad.testBit i = true → mis.testBit i = true := by
  let adj := boxAdjFast cur
  have hlen : adj.length = cur.length := boxAdjFastGo_length cur 0 cur
  have hsym : ∀ i j (hi : i < cur.length) (hj : j < cur.length),
      (adj[i]'(hlen ▸ hi)).testBit j = (adj[j]'(hlen ▸ hj)).testBit i :=
    boxAdjFast_symm cur
  have hirr : ∀ i (hi : i < cur.length), (adj[i]'(hlen ▸ hi)).testBit i = false := by
    intro i hi
    change ((boxAdjFast cur)[i]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hi)).testBit i = false
    rw [boxAdjFast_testBit cur i hi i]
    simp [hi]
  have hstep : ∀ k (hk : k ≤ cur.length) (mask : Nat),
      (∀ j, cur.length ≤ j → mask.testBit j = false) →
      (∀ i (hi : i < cur.length), mask.testBit i = true → Nat.land mask (adj[i]'(hlen ▸ hi)) = 0) →
      (∀ i (hi : i < cur.length), k ≤ i → mask.testBit i = false → Nat.land mask (adj[i]'(hlen ▸ hi)) ≠ 0) →
      ∃ mis,
        (∀ j, cur.length ≤ j → mis.testBit j = false) ∧
        (∀ i (hi : i < cur.length), mis.testBit i = true → Nat.land mis (adj[i]'(hlen ▸ hi)) = 0) ∧
        (∀ i (hi : i < cur.length), mis.testBit i = false → Nat.land mis (adj[i]'(hlen ▸ hi)) ≠ 0) ∧
        (∀ i, mask.testBit i = true → mis.testBit i = true) := by
    intro k
    induction k with
    | zero =>
      intro _ mask hb hindM hmaxM
      exact ⟨mask, hb, hindM, fun i hi h0 => hmaxM i hi (Nat.zero_le i) h0, fun _ h => h⟩
    | succ k' ih =>
      intro hk mask hb hindM hmaxM
      have hklt : k' < cur.length := Nat.lt_of_succ_le hk
      by_cases hhit : Nat.land mask (adj[k']'(hlen ▸ hklt)) = 0
      · let mask' := Nat.lor mask (Nat.shiftLeft 1 k')
        have hbit : ∀ j, mask'.testBit j = (mask.testBit j || decide (j = k')) := by
          intro j
          change (mask ||| (1 <<< k')).testBit j = _
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hje : j = k'
          · subst hje; simp
          · have hf : (1 : Nat).testBit (j - k') = false ∨ ¬ k' ≤ j := by
              by_cases hle : k' ≤ j
              · left
                cases hm : j - k' with
                | zero => omega
                | succ m => simp [Nat.testBit_succ]
              · right; exact hle
            rcases hf with hf | hf
            · simp [hje, hf]
            · simp [hje, hf]
        have hb' : ∀ j, cur.length ≤ j → mask'.testBit j = false := by
          intro j hj
          rw [hbit, hb j hj]
          have hne : j ≠ k' := by omega
          simp [hne]
        have hind' : ∀ i (hi : i < cur.length), mask'.testBit i = true →
            Nat.land mask' (adj[i]'(hlen ▸ hi)) = 0 := by
          intro i hi hmi
          rw [land_eq_zero_iff_testBit]
          intro j hmj
          rw [hbit] at hmi hmj
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmi hmj
          rcases hmi with hmi | hik
          · rcases hmj with hmj | hjk
            · exact (land_eq_zero_iff_testBit _ _).mp (hindM i hi hmi) j hmj
            · rw [hjk, hsym i k' hi hklt]
              exact (land_eq_zero_iff_testBit _ _).mp hhit i hmi
          · rcases hmj with hmj | hjk
            · subst hik
              exact (land_eq_zero_iff_testBit _ _).mp hhit j hmj
            · subst hik; rw [hjk]; exact hirr i hi
        have hmax' : ∀ i (hi : i < cur.length), k' ≤ i → mask'.testBit i = false →
            Nat.land mask' (adj[i]'(hlen ▸ hi)) ≠ 0 := by
          intro i hi hki hmi
          rw [hbit] at hmi
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmi
          have hgt : k' + 1 ≤ i := by omega
          have hne := hmaxM i hi hgt hmi.1
          intro hz
          apply hne
          rw [land_eq_zero_iff_testBit] at hz ⊢
          intro j hmj
          apply hz j
          rw [hbit, hmj]; rfl
        obtain ⟨mis, h1, h2, h3, h4⟩ := ih (Nat.le_of_lt hklt) mask' hb' hind' hmax'
        refine ⟨mis, h1, h2, h3, fun i hi => h4 i (by rw [hbit, hi]; rfl)⟩
      · have hmax' : ∀ i (hi : i < cur.length), k' ≤ i → mask.testBit i = false →
            Nat.land mask (adj[i]'(hlen ▸ hi)) ≠ 0 := by
          intro i hi hki hmi
          by_cases heq : i = k'
          · subst heq; exact hhit
          · exact hmaxM i hi (by omega) hmi
        exact ih (Nat.le_of_lt hklt) mask hb hindM hmax'
  obtain ⟨mis, hb, hindM, hmaxM, hsub⟩ := hstep cur.length (Nat.le_refl _) bad hbound hind (fun i hi hge _ => by omega)
  have hlt : mis < Nat.shiftLeft 1 cur.length := by
    change mis < 1 <<< cur.length
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow_bound : ∀ n x, (∀ j, n ≤ j → x.testBit j = false) → x < 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro x hx
        have hx0 : x = 0 := Nat.eq_of_testBit_eq fun j => by
          rw [hx j (Nat.zero_le _), Nat.zero_testBit]
        subst hx0; decide
      | succ n ih =>
        intro x hx
        have hdiv : x / 2 < 2 ^ n := ih (x / 2) fun j hj => by
          rw [← Nat.testBit_succ]
          exact hx (j + 1) (Nat.succ_le_succ hj)
        have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
    exact hpow_bound cur.length mis hb
  have his : isMisGo mis 0 adj = true := by
    rw [isMisGo_iff]
    intro k hk
    have hk' : k < cur.length := hlen ▸ hk
    simp only [Nat.zero_add]
    exact ⟨hindM k hk', hmaxM k hk'⟩
  refine ⟨mis, ?_, fun i _ hbi => hsub i hbi⟩
  unfold allMis
  rw [mem_allMisGo_iff]
  exact ⟨Nat.zero_le _, by simpa using hlt, his⟩

theorem exists_mis_supersetD (cur : List (List FastIvl)) (bad : Nat)
    (hbound : ∀ j, cur.length ≤ j → bad.testBit j = false)
    (hind : ∀ i (hi : i < cur.length), bad.testBit i = true →
      Nat.land bad ((boxAdjFastD cur)[i]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hi)) = 0) :
    ∃ mis ∈ allMis cur.length (boxAdjFastD cur),
      ∀ i, i < cur.length → bad.testBit i = true → mis.testBit i = true := by
  let adj := boxAdjFastD cur
  have hlen : adj.length = cur.length := boxAdjFastDGo_length cur 0 cur
  have hsym : ∀ i j (hi : i < cur.length) (hj : j < cur.length),
      (adj[i]'(hlen ▸ hi)).testBit j = (adj[j]'(hlen ▸ hj)).testBit i :=
    boxAdjFastD_symm cur
  have hirr : ∀ i (hi : i < cur.length), (adj[i]'(hlen ▸ hi)).testBit i = false := by
    intro i hi
    change ((boxAdjFastD cur)[i]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hi)).testBit i = false
    rw [boxAdjFastD_testBit cur i hi i]
    simp [hi]
  have hstep : ∀ k (hk : k ≤ cur.length) (mask : Nat),
      (∀ j, cur.length ≤ j → mask.testBit j = false) →
      (∀ i (hi : i < cur.length), mask.testBit i = true → Nat.land mask (adj[i]'(hlen ▸ hi)) = 0) →
      (∀ i (hi : i < cur.length), k ≤ i → mask.testBit i = false → Nat.land mask (adj[i]'(hlen ▸ hi)) ≠ 0) →
      ∃ mis,
        (∀ j, cur.length ≤ j → mis.testBit j = false) ∧
        (∀ i (hi : i < cur.length), mis.testBit i = true → Nat.land mis (adj[i]'(hlen ▸ hi)) = 0) ∧
        (∀ i (hi : i < cur.length), mis.testBit i = false → Nat.land mis (adj[i]'(hlen ▸ hi)) ≠ 0) ∧
        (∀ i, mask.testBit i = true → mis.testBit i = true) := by
    intro k
    induction k with
    | zero =>
      intro _ mask hb hindM hmaxM
      exact ⟨mask, hb, hindM, fun i hi h0 => hmaxM i hi (Nat.zero_le i) h0, fun _ h => h⟩
    | succ k' ih =>
      intro hk mask hb hindM hmaxM
      have hklt : k' < cur.length := Nat.lt_of_succ_le hk
      by_cases hhit : Nat.land mask (adj[k']'(hlen ▸ hklt)) = 0
      · let mask' := Nat.lor mask (Nat.shiftLeft 1 k')
        have hbit : ∀ j, mask'.testBit j = (mask.testBit j || decide (j = k')) := by
          intro j
          change (mask ||| (1 <<< k')).testBit j = _
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hje : j = k'
          · subst hje; simp
          · have hf : (1 : Nat).testBit (j - k') = false ∨ ¬ k' ≤ j := by
              by_cases hle : k' ≤ j
              · left
                cases hm : j - k' with
                | zero => omega
                | succ m => simp [Nat.testBit_succ]
              · right; exact hle
            rcases hf with hf | hf
            · simp [hje, hf]
            · simp [hje, hf]
        have hb' : ∀ j, cur.length ≤ j → mask'.testBit j = false := by
          intro j hj
          rw [hbit, hb j hj]
          have hne : j ≠ k' := by omega
          simp [hne]
        have hind' : ∀ i (hi : i < cur.length), mask'.testBit i = true →
            Nat.land mask' (adj[i]'(hlen ▸ hi)) = 0 := by
          intro i hi hmi
          rw [land_eq_zero_iff_testBit]
          intro j hmj
          rw [hbit] at hmi hmj
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmi hmj
          rcases hmi with hmi | hik
          · rcases hmj with hmj | hjk
            · exact (land_eq_zero_iff_testBit _ _).mp (hindM i hi hmi) j hmj
            · rw [hjk, hsym i k' hi hklt]
              exact (land_eq_zero_iff_testBit _ _).mp hhit i hmi
          · rcases hmj with hmj | hjk
            · subst hik
              exact (land_eq_zero_iff_testBit _ _).mp hhit j hmj
            · subst hik; rw [hjk]; exact hirr i hi
        have hmax' : ∀ i (hi : i < cur.length), k' ≤ i → mask'.testBit i = false →
            Nat.land mask' (adj[i]'(hlen ▸ hi)) ≠ 0 := by
          intro i hi hki hmi
          rw [hbit] at hmi
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmi
          have hgt : k' + 1 ≤ i := by omega
          have hne := hmaxM i hi hgt hmi.1
          intro hz
          apply hne
          rw [land_eq_zero_iff_testBit] at hz ⊢
          intro j hmj
          apply hz j
          rw [hbit, hmj]; rfl
        obtain ⟨mis, h1, h2, h3, h4⟩ := ih (Nat.le_of_lt hklt) mask' hb' hind' hmax'
        refine ⟨mis, h1, h2, h3, fun i hi => h4 i (by rw [hbit, hi]; rfl)⟩
      · have hmax' : ∀ i (hi : i < cur.length), k' ≤ i → mask.testBit i = false →
            Nat.land mask (adj[i]'(hlen ▸ hi)) ≠ 0 := by
          intro i hi hki hmi
          by_cases heq : i = k'
          · subst heq; exact hhit
          · exact hmaxM i hi (by omega) hmi
        exact ih (Nat.le_of_lt hklt) mask hb hindM hmax'
  obtain ⟨mis, hb, hindM, hmaxM, hsub⟩ := hstep cur.length (Nat.le_refl _) bad hbound hind (fun i hi hge _ => by omega)
  have hlt : mis < Nat.shiftLeft 1 cur.length := by
    change mis < 1 <<< cur.length
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow_bound : ∀ n x, (∀ j, n ≤ j → x.testBit j = false) → x < 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro x hx
        have hx0 : x = 0 := Nat.eq_of_testBit_eq fun j => by
          rw [hx j (Nat.zero_le _), Nat.zero_testBit]
        subst hx0; decide
      | succ n ih =>
        intro x hx
        have hdiv : x / 2 < 2 ^ n := ih (x / 2) fun j hj => by
          rw [← Nat.testBit_succ]
          exact hx (j + 1) (Nat.succ_le_succ hj)
        have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
    exact hpow_bound cur.length mis hb
  have his : isMisGo mis 0 adj = true := by
    rw [isMisGo_iff]
    intro k hk
    have hk' : k < cur.length := hlen ▸ hk
    simp only [Nat.zero_add]
    exact ⟨hindM k hk', hmaxM k hk'⟩
  refine ⟨mis, ?_, fun i _ hbi => hsub i hbi⟩
  unfold allMis
  rw [mem_allMisGo_iff]
  exact ⟨Nat.zero_le _, by simpa using hlt, his⟩

/-! ### 6. Master Soundness Theorem for `checkI2Cert` -/

theorem exists_prof_of_checkI2Cert {books : List BookS2} {bprofs : List FastProf}
    {part : List Nat} {cur : List (List FastIvl)} {cert : I2Cert}
    (hchk : checkI2Cert books bprofs part cur cert = true)
    (xs : List FastIvl) (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length), xs[i]'h1 ∈ cur[i]'h2)
    (badW badD : Nat)
    (hWbound : ∀ j, xs.length ≤ j → badW.testBit j = false)
    (hDbound : ∀ j, xs.length ≤ j → badD.testBit j = false)
    (hWind : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (badW.testBit i = true ∧ badW.testBit j = true))
    (hDind : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      pairEdge5BD (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (badD.testBit i = true ∧ badD.testBit j = true)) :
    ∃ (pIdx : Nat) (hp : pIdx < bprofs.length) (fW5 fD5 cmask : Nat),
      (∀ i, i < xs.length → Nat.land (Nat.shiftRight fW5 i) 1 = 0 → badW.testBit i = false) ∧
      (∀ i, i < xs.length → Nat.land (Nat.shiftRight fD5 i) 1 = 0 → badD.testBit i = false) ∧
      ConcreteEval books (bprofs[pIdx]'hp) fW5 fD5 cmask part xs := by
  induction cert generalizing cur with
  | L w =>
    unfold checkI2Cert checkWitness at hchk
    cases hget : getFastProf (Nat.shiftRight w 5) bprofs with
    | none => rw [hget] at hchk; cases hchk
    | some fp =>
      rw [hget] at hchk
      obtain ⟨hp, hfp⟩ := getFastProf_spec hget
      let all1 := Nat.shiftLeft 1 xs.length - 1
      have hall1 : ∀ i, i < xs.length → Nat.land (Nat.shiftRight all1 i) 1 = 1 :=
        fun i hi => bit_test_lt_pow2 hi
      refine ⟨Nat.shiftRight w 5, hp, all1, all1, Nat.land w 31,
        (fun i hi h0 => by rw [hall1 i hi] at h0; cases h0),
        (fun i hi h0 => by rw [hall1 i hi] at h0; cases h0), ?_⟩
      rw [hfp]
      exact checkOneWitnessGo_sound (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (by simp [hlen])
        (fun i h1 h2 => by
          have hi_c : i < cur.length := by omega
          simpa using mem_boxSummaryBP00 (hmem i h1 hi_c))
        all1 all1 hall1 hall1 hchk
  | E ws =>
    unfold checkI2Cert at hchk
    dsimp only at hchk
    cases hany : (boxAdjFast cur).any (fun a => !Nat.beq a 0) with
    | false => rw [hany] at hchk; cases hchk
    | true =>
      rw [hany] at hchk
      have hind_of : ∀ bad,
          (∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
            pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
            ¬ (bad.testBit i = true ∧ bad.testBit j = true)) →
          ∀ i (hi : i < cur.length), bad.testBit i = true →
            Nat.land bad ((boxAdjFast cur)[i]'(by unfold boxAdjFast; rw [boxAdjFastGo_length]; exact hi)) = 0 := by
        intro bad hindB i hi hbi
        rw [land_eq_zero_iff_testBit]
        intro j hbj
        rw [boxAdjFast_testBit cur i hi j]
        by_cases hj : j < cur.length
        · simp only [hj, ↓reduceDIte]
          by_cases heq : i = j
          · subst heq; simp
          · have hneq : Nat.beq i j = false := Bool.eq_false_iff.mpr fun h => heq (Nat.beq_eq.mp h)
            simp only [hneq, Bool.not_false, Bool.true_and]
            apply Bool.eq_false_iff.mpr
            intro hall
            unfold allPairsEdge5 at hall
            simp only [Bool.and_eq_true, List.all_eq_true] at hall
            have hi' : i < xs.length := by omega
            have hj' : j < xs.length := by omega
            have hpe := hall.2 (xs[i]'hi') (hmem i hi' hi) (xs[j]'hj') (hmem j hj' hj)
            exact hindB i j hi' hj' heq hpe ⟨hbi, hbj⟩
        · simp [hj]
      have hind_ofD : ∀ bad,
          (∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
            pairEdge5BD (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
            ¬ (bad.testBit i = true ∧ bad.testBit j = true)) →
          ∀ i (hi : i < cur.length), bad.testBit i = true →
            Nat.land bad ((boxAdjFastD cur)[i]'(by unfold boxAdjFastD; rw [boxAdjFastDGo_length]; exact hi)) = 0 := by
        intro bad hindB i hi hbi
        rw [land_eq_zero_iff_testBit]
        intro j hbj
        rw [boxAdjFastD_testBit cur i hi j]
        by_cases hj : j < cur.length
        · simp only [hj, ↓reduceDIte]
          by_cases heq : i = j
          · subst heq; simp
          · have hneq : Nat.beq i j = false := Bool.eq_false_iff.mpr fun h => heq (Nat.beq_eq.mp h)
            simp only [hneq, Bool.not_false, Bool.true_and]
            apply Bool.eq_false_iff.mpr
            intro hall
            unfold allPairsEdge5D at hall
            simp only [Bool.and_eq_true, List.all_eq_true] at hall
            have hi' : i < xs.length := by omega
            have hj' : j < xs.length := by omega
            have hpe := hall.2 (xs[i]'hi') (hmem i hi' hi) (xs[j]'hj') (hmem j hj' hj)
            exact hindB i j hi' hj' heq hpe ⟨hbi, hbj⟩
        · simp [hj]
      obtain ⟨fW5, hfW5, hWsub⟩ := exists_mis_superset cur badW
        (fun j hj => hWbound j (by omega)) (hind_of badW hWind)
      obtain ⟨fD5, hfD5, hDsub⟩ := exists_mis_supersetD cur badD
        (fun j hj => hDbound j (by omega)) (hind_ofD badD hDind)
      obtain ⟨w, hw⟩ := checkE5WitnessGoW_mem hchk fW5 hfW5 fD5 hfD5
      unfold checkWitness4 at hw
      cases hget : getFastProf (Nat.shiftRight w 5) bprofs with
      | none => rw [hget] at hw; cases hw
      | some fp =>
        rw [hget] at hw
        obtain ⟨hp, hfp⟩ := getFastProf_spec hget
        refine ⟨Nat.shiftRight w 5, hp, fW5, fD5, Nat.land w 31,
          (fun i hi h0 => by
            cases hbi : badW.testBit i
            · rfl
            · have hm := hWsub i (by omega) hbi
              rw [testBit_eq_land_shift, h0] at hm; cases hm),
          (fun i hi h0 => by
            cases hbi : badD.testBit i
            · rfl
            · have hm := hDsub i (by omega) hbi
              rw [testBit_eq_land_shift, h0] at hm; cases hm), ?_⟩
        rw [hfp]
        exact checkOneWitness4Go_sound (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
          (by simp [hlen])
          (fun i h1 h2 gw gd => by
            have hi_c : i < cur.length := by omega
            simpa using mem_boxSummary4 (hmem i h1 hi_c) gw gd)
          hw
  | S idx mask l r ihl ihr =>
    unfold checkI2Cert at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hidx : idx < cur.length
    · have hidx_x : idx < xs.length := by omega
      have hgetD : cur.getD idx [] = cur[idx]'hidx := by simp [List.getD, hidx]
      have hx_in := hmem idx hidx_x hidx
      rw [← hgetD] at hx_in
      rcases splitByMask_mem (mask := mask) hx_in with h1 | h2
      · apply ihl hchk.1 (by simp [hlen])
        intro i hi1 hi2
        by_cases heq : i = idx
        · subst heq; simpa [hidx] using h1
        · have hi_c : i < cur.length := by omega
          simpa [List.getElem_set_ne (Ne.symm heq)] using hmem i hi1 hi_c
      · apply ihr hchk.2 (by simp [hlen])
        intro i hi1 hi2
        by_cases heq : i = idx
        · subst heq; simpa [hidx] using h2
        · have hi_c : i < cur.length := by omega
          simpa [List.getElem_set_ne (Ne.symm heq)] using hmem i hi1 hi_c
    · have hset : cur.set idx (splitByMask mask (cur.getD idx [])).1 = cur :=
        List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
      rw [hset] at hchk
      exact ihl hchk.1 hlen hmem

-- Adapted for the shared 69.82 checker from RKursatV, Proximity Prize PR #811 (2e8a9191).
/-! ### 5. Frontier-based adjacency (same values, fewer kernel steps)

`allPairsEdge5`/`allPairsEdge5D` test a predicate that is monotone in all four
arguments over every pair of intervals. Only the Pareto-minimal `(a, slo)`
points of each list matter, so `checkI2CertF` evaluates the predicate on those
points only. `checkI2CertF_eq` shows it computes exactly `checkI2Cert`. -/

def frIns (acc : List (Nat × Nat)) (a s : Nat) : List (Nat × Nat) :=
  bif acc.any (fun p => Nat.ble p.1 a && Nat.ble p.2 s) then acc else (a, s) :: acc

def frontier : List FastIvl → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | x :: rest, acc => frontier rest (frIns acc x.a x.slo)

def frPairs (E : Nat → Nat → Nat → Nat → Bool) (f1 f2 : List (Nat × Nat)) : Bool :=
  f1.all (fun p => f2.all (fun q => E p.1 p.2 q.1 q.2))

def apF (E : Nat → Nat → Nat → Nat → Bool) (s1 s2 : List FastIvl) : Bool :=
  !s1.isEmpty && !s2.isEmpty && frPairs E (frontier s1 []) (frontier s2 [])

def adjRowGoF (E : Nat → Nat → Nat → Nat → Bool) (si : List FastIvl) (i : Nat) :
    Nat → List (List FastIvl) → Nat → Nat
  | _, [], acc => acc
  | j, sj :: rest, acc =>
    let acc' :=
      bif Nat.beq i j then acc
      else bif apF E si sj then Nat.lor acc (Nat.shiftLeft 1 j)
      else acc
    adjRowGoF E si i (Nat.add j 1) rest acc'

def adjGoF (E : Nat → Nat → Nat → Nat → Bool) (cur : List (List FastIvl)) :
    Nat → List (List FastIvl) → List Nat
  | _, [] => []
  | i, si :: rest => adjRowGoF E si i 0 cur 0 :: adjGoF E cur (Nat.add i 1) rest

def boxAdjF (cur : List (List FastIvl)) : List Nat := adjGoF pairEdge5B cur 0 cur

def boxAdjFD (cur : List (List FastIvl)) : List Nat := adjGoF pairEdge5BD cur 0 cur

def checkI2CertF (books : List BookS2) (bprofs : List FastProf) (part : List Nat) :
    List (List FastIvl) → I2Cert → Bool
  | cur, .L w =>
    checkWitness books bprofs part (cur.map boxSummaryBP00) w
  | cur, .E ws =>
    let m := cur.length
    let adj := boxAdjF cur
    bif adj.any (fun a => !Nat.beq a 0) then
      let mis := allMis m adj
      let ups := cur.map boxSummary4
      checkE5WitnessGoW books bprofs part ups (allMis m (boxAdjFD cur)) mis ws
    else false
  | cur, .S idx mask l r =>
    let sp := splitByMask mask (cur.getD idx [])
    checkI2CertF books bprofs part (cur.set idx sp.1) l &&
    checkI2CertF books bprofs part (cur.set idx sp.2) r

private theorem frontier_sub : ∀ (l : List FastIvl) (acc : List (Nat × Nat)) (p : Nat × Nat),
    p ∈ frontier l acc → p ∈ acc ∨ ∃ x ∈ l, p = (x.a, x.slo)
  | [], _, _, h => Or.inl h
  | x :: rest, acc, p, h => by
    rcases frontier_sub rest _ p h with h1 | ⟨y, hy, rfl⟩
    · unfold frIns at h1
      cases hb : acc.any (fun q => Nat.ble q.1 x.a && Nat.ble q.2 x.slo) <;>
        simp only [hb, cond_true, cond_false, List.mem_cons] at h1
      · rcases h1 with rfl | h1
        · exact Or.inr ⟨x, by simp, rfl⟩
        · exact Or.inl h1
      · exact Or.inl h1
    · exact Or.inr ⟨y, by simp [hy], rfl⟩

private theorem frontier_acc : ∀ (l : List FastIvl) (acc : List (Nat × Nat)) (q : Nat × Nat),
    q ∈ acc → ∃ p ∈ frontier l acc, p.1 ≤ q.1 ∧ p.2 ≤ q.2
  | [], _, q, hq => ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩
  | x :: rest, acc, q, hq => by
    have h : q ∈ frIns acc x.a x.slo := by
      unfold frIns
      cases acc.any (fun q => Nat.ble q.1 x.a && Nat.ble q.2 x.slo) <;> simp [hq]
    exact frontier_acc rest _ q h

private theorem frontier_cover : ∀ (l : List FastIvl) (acc : List (Nat × Nat)) (x : FastIvl),
    x ∈ l → ∃ p ∈ frontier l acc, p.1 ≤ x.a ∧ p.2 ≤ x.slo
  | [], _, _, hx => absurd hx (by simp)
  | y :: rest, acc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have h : ∃ q ∈ frIns acc x.a x.slo, q.1 ≤ x.a ∧ q.2 ≤ x.slo := by
        unfold frIns
        cases hb : acc.any (fun q => Nat.ble q.1 x.a && Nat.ble q.2 x.slo)
        · exact ⟨(x.a, x.slo), by simp, Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp hb
          simp only [Bool.and_eq_true, Nat.ble_eq] at hq2
          exact ⟨q, by simpa using hq, hq2⟩
      obtain ⟨q, hq, h1, h2⟩ := h
      obtain ⟨p, hp, h3, h4⟩ := frontier_acc rest _ q hq
      exact ⟨p, hp, Nat.le_trans h3 h1, Nat.le_trans h4 h2⟩
    · exact frontier_cover rest _ x hx

private theorem frPairs_eq (E : Nat → Nat → Nat → Nat → Bool)
    (hE : ∀ a1 s1 a2 s2 a1' s1' a2' s2' : Nat, a1 ≤ a1' → s1 ≤ s1' → a2 ≤ a2' → s2 ≤ s2' →
      E a1 s1 a2 s2 = true → E a1' s1' a2' s2' = true)
    (s1 s2 : List FastIvl) :
    frPairs E (frontier s1 []) (frontier s2 []) =
      s1.all (fun x => s2.all (fun y => E x.a x.slo y.a y.slo)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [frPairs, List.all_eq_true]
  constructor
  · intro h x hx y hy
    obtain ⟨p, hp, h1, h2⟩ := frontier_cover s1 [] x hx
    obtain ⟨q, hq, h3, h4⟩ := frontier_cover s2 [] y hy
    exact hE _ _ _ _ _ _ _ _ h1 h2 h3 h4 (h p hp q hq)
  · intro h p hp q hq
    rcases frontier_sub s1 [] p hp with h0 | ⟨x, hx, rfl⟩
    · simp at h0
    rcases frontier_sub s2 [] q hq with h0 | ⟨y, hy, rfl⟩
    · simp at h0
    exact h x hx y hy

private theorem pairEdge5B_mono : ∀ a1 s1 a2 s2 a1' s1' a2' s2' : Nat,
    a1 ≤ a1' → s1 ≤ s1' → a2 ≤ a2' → s2 ≤ s2' →
    pairEdge5B a1 s1 a2 s2 = true → pairEdge5B a1' s1' a2' s2' = true := by
  intro a1 s1 a2 s2 a1' s1' a2' s2' h1 h2 h3 h4 h
  unfold pairEdge5B at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h ⊢
  omega

private theorem pairEdge5BD_mono : ∀ a1 s1 a2 s2 a1' s1' a2' s2' : Nat,
    a1 ≤ a1' → s1 ≤ s1' → a2 ≤ a2' → s2 ≤ s2' →
    pairEdge5BD a1 s1 a2 s2 = true → pairEdge5BD a1' s1' a2' s2' = true := by
  intro a1 s1 a2 s2 a1' s1' a2' s2' h1 h2 h3 h4 h
  unfold pairEdge5BD at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h ⊢
  omega

private theorem apF_5B (s1 s2 : List FastIvl) : apF pairEdge5B s1 s2 = allPairsEdge5 s1 s2 := by
  unfold apF allPairsEdge5; rw [frPairs_eq _ pairEdge5B_mono]

private theorem apF_5BD (s1 s2 : List FastIvl) : apF pairEdge5BD s1 s2 = allPairsEdge5D s1 s2 := by
  unfold apF allPairsEdge5D; rw [frPairs_eq _ pairEdge5BD_mono]

private theorem adjRowGoF_5B (si : List FastIvl) (i : Nat) :
    ∀ (j : Nat) (l : List (List FastIvl)) (acc : Nat),
      adjRowGoF pairEdge5B si i j l acc = adjRowGo si i j l acc
  | _, [], _ => by simp only [adjRowGoF, adjRowGo]
  | j, sj :: rest, acc => by
    simp only [adjRowGoF, adjRowGo, apF_5B]
    exact adjRowGoF_5B si i _ rest _

private theorem adjRowGoF_5BD (si : List FastIvl) (i : Nat) :
    ∀ (j : Nat) (l : List (List FastIvl)) (acc : Nat),
      adjRowGoF pairEdge5BD si i j l acc = adjRowGoD si i j l acc
  | _, [], _ => by simp only [adjRowGoF, adjRowGoD]
  | j, sj :: rest, acc => by
    simp only [adjRowGoF, adjRowGoD, apF_5BD]
    exact adjRowGoF_5BD si i _ rest _

private theorem adjGoF_5B (cur : List (List FastIvl)) :
    ∀ (i : Nat) (l : List (List FastIvl)), adjGoF pairEdge5B cur i l = boxAdjFastGo cur i l
  | _, [] => by simp only [adjGoF, boxAdjFastGo]
  | i, si :: rest => by
    simp only [adjGoF, boxAdjFastGo, adjRowGoF_5B, adjGoF_5B cur _ rest]

private theorem adjGoF_5BD (cur : List (List FastIvl)) :
    ∀ (i : Nat) (l : List (List FastIvl)), adjGoF pairEdge5BD cur i l = boxAdjFastDGo cur i l
  | _, [] => by simp only [adjGoF, boxAdjFastDGo]
  | i, si :: rest => by
    simp only [adjGoF, boxAdjFastDGo, adjRowGoF_5BD, adjGoF_5BD cur _ rest]

theorem boxAdjF_eq (cur : List (List FastIvl)) : boxAdjF cur = boxAdjFast cur := by
  unfold boxAdjF boxAdjFast; exact adjGoF_5B cur 0 cur

theorem boxAdjFD_eq (cur : List (List FastIvl)) : boxAdjFD cur = boxAdjFastD cur := by
  unfold boxAdjFD boxAdjFastD; exact adjGoF_5BD cur 0 cur

theorem checkI2CertF_eq (books : List BookS2) (bprofs : List FastProf) (part : List Nat) :
    ∀ (cur : List (List FastIvl)) (c : I2Cert),
      checkI2CertF books bprofs part cur c = checkI2Cert books bprofs part cur c
  | cur, .L w => by simp only [checkI2CertF, checkI2Cert]
  | cur, .E ws => by simp only [checkI2CertF, checkI2Cert, boxAdjF_eq, boxAdjFD_eq]
  | cur, .S idx mask l r => by
    simp only [checkI2CertF, checkI2Cert, checkI2CertF_eq books bprofs part _ l,
      checkI2CertF_eq books bprofs part _ r]

end Koala6978.Band78.CaseI2Core
