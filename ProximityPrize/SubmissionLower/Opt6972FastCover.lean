import ProximityPrize.SubmissionLower.Z6969CoverFast
import ProximityPrize.SubmissionLower.R6966ProofPadeRank
import ProximityPrize.SubmissionLower.Band94_PhysicalWindow


set_option Elab.async false


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

/-!
O(1) closed-form Faulhaber upper bound for `Research6969.PhysicalWindow.Triangular` covers.
For every interval `(lo, hi)`, replaces the O(N) `lp (termD ...) N` loop with at most 7
exact degree-4 Faulhaber polynomial evaluations (falling back to `ZCover.triCheckD` if ever tight).
-/

namespace Opt6972FastCover

open Finset
open Research6969.PhysicalWindow
open Research6969.PhysicalWindow.Fast
open _root_.Research6966.HelperWindowPrefix (volume volume_eq_sum)
open _root_.Research6966.PadeFiltered (physicalWindow)
open _root_.Research6966.PadeRank (positions)

/-- Pure-Nat Faulhaber prefix sums `(∑ k^0, ∑ k^1, ∑ k^2, ∑ k^3, ∑ k^4)` for `k ∈ [0, N)`. -/
def faulhaber5 (N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  cond (Nat.beq N 0) (0, 0, 0, 0, 0)
    (let m := Nat.sub N 1
     let mn := Nat.mul m N
     let m21 := Nat.add (Nat.mul 2 m) 1
     let s1 := Nat.div mn 2
     let s2 := Nat.div (Nat.mul mn m21) 6
     let s3 := Nat.mul s1 s1
     let s4 := Nat.div (Nat.mul (Nat.mul mn m21) (Nat.sub (Nat.add (Nat.mul (Nat.mul 3 m) m) (Nat.mul 3 m)) 1)) 30
     (N, s1, s2, s3, s4))

/-- Evaluate `∑_{k ∈ [k0, k1)} ((p0-n0) + (p1-n1)*k + ... + (p4-n4)*k^4)` in pure `Nat` via signed sums. -/
def evalPoly4Diff (k0 k1 p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ) : ℕ :=
  let a := faulhaber5 k1
  let b := faulhaber5 k0
  let d0 := Nat.sub a.1 b.1
  let d1 := Nat.sub a.2.1 b.2.1
  let d2 := Nat.sub a.2.2.1 b.2.2.1
  let d3 := Nat.sub a.2.2.2.1 b.2.2.2.1
  let d4 := Nat.sub a.2.2.2.2 b.2.2.2.2
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul p0 d0) (Nat.mul p1 d1)) (Nat.mul p2 d2))
    (Nat.mul p3 d3)) (Nat.mul p4 d4)
  let neg := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n0 d0) (Nat.mul n1 d1)) (Nat.mul n2 d2))
    (Nat.mul n3 d3)) (Nat.mul n4 d4)
  Nat.sub pos neg

/-- Pure-Nat sum `∑_{k ∈ [k0, k1)} (a0 - da*k)*(b0 + dbP*k - dbM*k)*(u1 - s*k)*(u2 - s*k)`. -/
def sumProd4 (k0 k1 a0 da b0 dbP dbM u1 u2 s : ℕ) : ℕ :=
  let p0p := Nat.mul a0 b0
  let p1p := Nat.mul a0 dbP
  let p1n := Nat.add (Nat.mul a0 dbM) (Nat.mul da b0)
  let p2p := Nat.mul da dbM
  let p2n := Nat.mul da dbP
  let q0 := Nat.mul u1 u2
  let q1 := Nat.mul s (Nat.add u1 u2)
  let q2 := Nat.mul s s
  let c0p := Nat.mul p0p q0
  let c1p := Nat.mul p1p q0
  let c1n := Nat.add (Nat.mul p0p q1) (Nat.mul p1n q0)
  let c2p := Nat.add (Nat.add (Nat.mul p0p q2) (Nat.mul p1n q1)) (Nat.mul p2p q0)
  let c2n := Nat.add (Nat.mul p1p q1) (Nat.mul p2n q0)
  let c3p := Nat.add (Nat.mul p1p q2) (Nat.mul p2n q1)
  let c3n := Nat.add (Nat.mul p1n q2) (Nat.mul p2p q1)
  let c4p := Nat.mul p2p q2
  let c4n := Nat.mul p2n q2
  evalPoly4Diff k0 k1 c0p c1p c2p c3p c4p 0 c1n c2n c3n c4n

def ceilDivN (x d : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add x d) 1) d

/-- Upper bound on `∑_{k ∈ [k0, k1)} termB(...) k` on one sub-interval `[k0, k1)` where `stop_k ≥ 1`. -/
def intervalUB (U seed B J lo hi a b wt c w k0 k1 : ℕ) : ℕ :=
  cond (Nat.ble k1 k0) 0
    (let d := Nat.mul 2 hi
     let stepS := Nat.add (Nat.mul 2 lo) wt
     let u1 := Nat.add (Nat.sub U seed) 1
     let u2 := Nat.add (Nat.sub U seed) 2
     let kL := Nat.sub k1 1
     let B_lo := Nat.sub B (Nat.mul (Nat.add k0 1) a)
     let B_hi := Nat.sub B (Nat.mul k1 a)
     let J_lo := Nat.sub J (Nat.mul (Nat.add k0 1) b)
     let J_hi := Nat.sub J (Nat.mul k1 b)
     let S_lo := Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k0)) (Nat.mul (Nat.add k0 1) wt)
     let S_hi := Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) kL)) (Nat.mul k1 wt)
     let fallback :=
       let l1 := Nat.add (Nat.sub (Nat.sub c wt) 1) (Nat.mul 2 w)
       let l2 := Nat.add (Nat.sub (Nat.sub c wt) 1) (Nat.mul 3 w)
       ceilDivN (Nat.mul d (sumProd4 k0 k1 l1 stepS l2 0 stepS u1 u2 seed)) (Nat.mul 4 (Nat.mul w w))
     let useB := Nat.ble (Nat.mul w B_lo) (Nat.sub S_lo 1) &&
                 Nat.ble (Nat.mul w B_hi) (Nat.sub S_hi 1)
     cond useB
       (cond (Nat.ble J_lo B_lo && Nat.ble J_hi B_hi && Nat.ble (Nat.sub J b) (Nat.mul 2 (Nat.sub B a)))
         (let j0 := Nat.add (Nat.sub J b) 1
          let x0 := Nat.add (Nat.sub (Nat.mul 2 (Nat.sub B a)) (Nat.sub J b)) 2
          ceilDivN (Nat.mul d (sumProd4 k0 k1 j0 b x0 b (Nat.mul 2 a) u1 u2 seed)) 4)
         (cond (Nat.ble B_lo J_lo && Nat.ble B_hi J_hi)
           (let b0 := Nat.add (Nat.sub B a) 1
            let b1 := Nat.add (Nat.sub B a) 2
            ceilDivN (Nat.mul d (sumProd4 k0 k1 b0 a b1 0 a u1 u2 seed)) 4)
           fallback))
       (let baseX := Nat.add (Nat.mul 2 (Nat.sub (Nat.sub c wt) 1)) (Nat.mul 4 w)
        let subX := Nat.mul (Nat.sub J b) w
        cond (Nat.ble (Nat.mul w J_lo) (Nat.add (Nat.sub S_lo 1) w) &&
              Nat.ble (Nat.mul w J_hi) (Nat.add (Nat.sub S_hi 1) w) &&
              Nat.ble subX baseX)
          (let j0 := Nat.add (Nat.sub J b) 1
           ceilDivN (Nat.mul d (sumProd4 k0 k1 j0 b (Nat.sub baseX subX) (Nat.mul b w) (Nat.mul 2 stepS) u1 u2 seed))
             (Nat.mul 4 w))
          fallback))

def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)

def addCand (N : ℕ) (lhs0 dlhs rhs0 drhs : ℕ) (acc : List ℕ) : List ℕ :=
  let addPt (p : ℕ) (l : List ℕ) := cond (Nat.blt 0 p && Nat.blt p N) (insertSorted p l) l
  cond (Nat.blt dlhs drhs)
    (cond (Nat.ble lhs0 rhs0)
      (let kc := Nat.div (Nat.sub rhs0 lhs0) (Nat.sub drhs dlhs)
       addPt (Nat.add kc 1) (addPt kc acc))
      acc)
    (cond (Nat.blt drhs dlhs)
      (cond (Nat.ble rhs0 lhs0)
        (let kc := Nat.div (Nat.sub lhs0 rhs0) (Nat.sub dlhs drhs)
         addPt (Nat.add kc 1) (addPt kc acc))
        acc)
      acc)

def sumIntervals (U seed B J lo hi a b wt c w : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k0, k1 :: rest =>
    Nat.add (intervalUB U seed B J lo hi a b wt c w k0 k1)
      (sumIntervals U seed B J lo hi a b wt c w k1 rest)

/-- O(1) upper bound on `lp (termB U seed B J lo hi a b wt c w) N`. -/
def fastSumUB (U seed B J lo hi a b wt c w N : ℕ) : ℕ :=
  cond (Nat.beq N 0 || Nat.ble c wt) 0
    (let stepS := Nat.add (Nat.mul 2 lo) wt
     let N' := cond (Nat.beq stepS 0) N (mnA N (Nat.add (Nat.div (Nat.sub (Nat.sub c wt) 1) stepS) 1))
     let p1 := addCand N' (Nat.mul w (Nat.sub B a)) (Nat.mul w a) (Nat.sub (Nat.sub c wt) 1) stepS [N']
     let p2 := addCand N' (Nat.sub J b) b (Nat.sub B a) a p1
     let p3 := addCand N' (Nat.mul w (Nat.sub J b)) (Nat.mul w b) (Nat.add (Nat.sub (Nat.sub c wt) 1) w) stepS p2
     sumIntervals U seed B J lo hi a b wt c w 0 p3)

/-- O(1) fast triangular step check (with exact `ZCover.TFD` fallback if ever tight). -/
def TFO1 (m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  let c := Nat.sub (Nat.mul m 179604) (Nat.mul (Nat.mul 2 lo) reserve)
  let w := Nat.sub 131071 hi
  let N := capL (limF J U seed) B J jet slope
  let lhsBase := Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole)
  let rhs := Nat.mul (triF U) (volA (Nat.sub (Nat.mul m 179604) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo))
  (Nat.blt hi 131071 && Nat.blt J w &&
    Nat.blt (Nat.add lhsBase (fastSumUB U seed B J lo hi jet slope weight c w N)) rhs) ||
  (Nat.blt hi 131071 && ZCover.TFD m B J U rows pole reserve jet slope weight seed lo hi)

def triCheckO1 (b : Request) (lo hi : ℕ) : Bool :=
  TFO1 b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

def fastCheck (b : Request) (last first : ℕ) (ends : List ℕ) : Bool :=
  Compact.check (triCheckO1 b) last first ends

/-! ### Agreement-generic copies (Band94 fork).
`TFDA`/`TFO1A`/`triCheckO1A`/`fastCheckA` are copies of `ZCover.TFD`/`TFO1`/`triCheckO1`/`fastCheck`
with the literal `179604` replaced by a parameter `A`, targeting `PhysicalWindowA.Fast.TFBA A`.
At `A = 179604` they coincide with the originals; the band at `A = 179594` must use these. -/

/-- `ZCover.TFD` with agreement `A`. -/
def TFDA (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (lp (ZCover.termD U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope)))
    (Nat.mul (triF U)
      (volA (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

theorem TFDA_eq (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) (hw : hi < 131071) :
    TFDA A m B J U rows pole reserve jet slope weight seed lo hi =
      Research6969.PhysicalWindowA.Fast.TFBA A m B J U rows pole reserve jet slope weight seed lo hi := by
  unfold TFDA Research6969.PhysicalWindowA.Fast.TFBA
  have : ZCover.termD U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi) =
      termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi) :=
    funext fun k => ZCover.termD_eq _ _ _ _ _ _ _ _ _ _ _ k (by simp only [Nat.sub_eq]; omega)
  rw [this]

/-- `TFO1` with agreement `A` (exact `TFDA` fallback). -/
def TFO1A (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  let c := Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)
  let w := Nat.sub 131071 hi
  let N := capL (limF J U seed) B J jet slope
  let lhsBase := Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole)
  let rhs := Nat.mul (triF U) (volA (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo))
  (Nat.blt hi 131071 && Nat.blt J w &&
    Nat.blt (Nat.add lhsBase (fastSumUB U seed B J lo hi jet slope weight c w N)) rhs) ||
  (Nat.blt hi 131071 && TFDA A m B J U rows pole reserve jet slope weight seed lo hi)

def triCheckO1A (A : ℕ) (b : Request) (lo hi : ℕ) : Bool :=
  TFO1A A b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

def fastCheckA (A : ℕ) (b : Request) (last first : ℕ) (ends : List ℕ) : Bool :=
  Compact.check (triCheckO1A A b) last first ends

section Soundness

private theorem positions_card_double (M J : ℕ) :
    2 * (positions (M + 1) (J + 1)).card =
      if J ≤ M then (J + 1) * (2 * M - J + 2) else (M + 1) * (M + 2) := by
  have hcard : (positions (M + 1) (J + 1)).card =
      ∑ j ∈ range (J + 1), (M + 1 - j) := by
    rw [positions, card_filter, sum_product]
    apply sum_congr rfl
    intro j _
    rw [← card_filter]
    have hset : (range (M + 1)).filter (fun i => j + i < M + 1) = range (M + 1 - j) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [hset, card_range]
  rw [hcard]; clear hcard
  induction J with
  | zero => simp; omega
  | succ J ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    split_ifs with h1 h2 h2
    · zify [show J ≤ 2 * M by omega, show J + 1 ≤ 2 * M by omega, show J + 1 ≤ M + 1 by omega]; ring
    · have hJM : J = M := by omega
      rw [hJM]
      have h0 : M + 1 - (M + 1) = 0 := by omega
      have hsub : 2 * M - M = M := by omega
      rw [h0, hsub]; ring
    · omega
    · have h0 : M + 1 - (J + 1) = 0 := by omega
      rw [h0]; omega

private theorem volume_sub_le_positions (stop d B J w M : ℕ) (hJw : J < w) (hpos : 0 < stop)
    (hM : B ≤ M ∨ (stop - 1) / w + 1 ≤ M) :
    volume stop B J w - volume (stop - d) B J w ≤
      d * (positions (M + 1) (J + 1)).card := by
  rw [volume_eq_sum stop B J w hJw, volume_eq_sum (stop - d) B J w hJw]
  have hle : stop - d ≤ stop := Nat.sub_le _ _
  have hsplit : ∑ W ∈ range stop, (physicalWindow B J w W).card =
      (∑ W ∈ range (stop - d), (physicalWindow B J w W).card) +
      ∑ W ∈ Ico (stop - d) stop, (physicalWindow B J w W).card := by
    rw [← sum_range_add_sum_Ico _ hle]
  rw [hsplit, Nat.add_sub_cancel_left]
  have hbound : ∀ W ∈ Ico (stop - d) stop,
      (physicalWindow B J w W).card ≤ (positions (M + 1) (J + 1)).card := by
    intro W hW
    have hWlt : W < stop := (mem_Ico.mp hW).2
    apply card_le_card
    intro t ht
    rw [physicalWindow, mem_filter, positions, mem_filter, mem_product, mem_range, mem_range] at ht
    rw [positions, mem_filter, mem_product, mem_range, mem_range]
    rcases ht with ⟨⟨⟨hj, _⟩, hjiB⟩, hw⟩
    have hqM : t.1 + t.2 ≤ M := by
      rcases hM with hBM | hSM
      · omega
      · have hrel : w * (t.1 + t.2) = w * t.2 + (w - 1) * t.1 + t.1 := by
          have : w = (w - 1) + 1 := by omega
          nlinarith
        have hlt : w * (t.1 + t.2) < stop + w := by omega
        have hq : t.1 + t.2 ≤ (stop - 1) / w + 1 := by
          have hdiv := Nat.lt_div_mul_add (a := stop - 1) (b := w) (by omega : 0 < w)
          by_contra hcon
          have hge : (stop - 1) / w + 2 ≤ t.1 + t.2 := by omega
          have hm := Nat.mul_le_mul_left w hge
          have hmul_eq : w * ((stop - 1) / w + 2) = (stop - 1) / w * w + 2 * w := by ring
          omega
        omega
    exact ⟨⟨hj, by omega⟩, by omega⟩
  calc ∑ W ∈ Ico (stop - d) stop, (physicalWindow B J w W).card
      ≤ ∑ _W ∈ Ico (stop - d) stop, (positions (M + 1) (J + 1)).card := sum_le_sum hbound
    _ = (Ico (stop - d) stop).card * (positions (M + 1) (J + 1)).card := by
        rw [sum_const, smul_eq_mul]
    _ ≤ d * (positions (M + 1) (J + 1)).card := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Ico]; omega

private theorem volA_sub_le_BJ (stop d B J w : ℕ) (hJw : J < w) (hpos : 0 < stop) (hJB : J ≤ B) :
    2 * (volA stop B J w - volA (stop - d) B J w) ≤ d * ((J + 1) * (2 * B - J + 2)) := by
  rw [volA_eq, volF_eq, volA_eq, volF_eq]
  have h1 := volume_sub_le_positions stop d B J w B hJw hpos (Or.inl le_rfl)
  have h2 := positions_card_double B J
  rw [if_pos hJB] at h2
  nlinarith

private theorem volA_sub_le_BB (stop d B J w : ℕ) (hJw : J < w) (hpos : 0 < stop) (hBJ : B ≤ J) :
    2 * (volA stop B J w - volA (stop - d) B J w) ≤ d * ((B + 1) * (B + 2)) := by
  rw [volA_eq, volF_eq, volA_eq, volF_eq]
  have h1 := volume_sub_le_positions stop d B J w B hJw hpos (Or.inl le_rfl)
  have h2 := positions_card_double B J
  by_cases h : J ≤ B
  · have heq : J = B := by omega
    rw [heq] at h1 h2 ⊢; rw [if_pos le_rfl] at h2
    have hmul : (B + 1) * (2 * B - B + 2) = (B + 1) * (B + 2) := by congr 1; omega
    rw [hmul] at h2; nlinarith
  · rw [if_neg h] at h2; nlinarith

private theorem volA_sub_le_SJ (stop d B J w : ℕ) (hJw : J < w) (hpos : 0 < stop)
    (hJS : w * J ≤ stop - 1 + w) :
    2 * w * (volA stop B J w - volA (stop - d) B J w) ≤
      d * ((J + 1) * (2 * (stop - 1) + 4 * w - J * w)) := by
  rw [volA_eq, volF_eq, volA_eq, volF_eq]
  set M := (stop - 1) / w + 1
  have h1 := volume_sub_le_positions stop d B J w M hJw hpos (Or.inr le_rfl)
  have h2 := positions_card_double M J
  have hw : 0 < w := by omega
  have hMw_le : w * M ≤ stop - 1 + w := by
    have := Nat.mul_div_le (stop - 1) w
    dsimp only [M]; nlinarith
  have hJM : J ≤ M := by
    by_cases hle : J ≤ M
    · exact hle
    · exfalso
      have hge : M + 1 ≤ J := by omega
      have hmul : w * (M + 1) ≤ w * J := Nat.mul_le_mul_left w hge
      have hdiv := Nat.lt_div_mul_add (a := stop - 1) (b := w) hw
      dsimp only [M] at hmul
      nlinarith
  rw [if_pos hJM] at h2
  have h3 : w * (2 * M - J + 2) ≤ 2 * (stop - 1) + 4 * w - J * w := by
    have h4 : w * (2 * M - J + 2) + J * w = 2 * (w * M) + 2 * w := by
      have hle : J ≤ 2 * M := by omega
      zify [hle]; ring
    omega
  have h5 := Nat.mul_le_mul_left w h1
  have h6 : 2 * w * (volume stop B J w - volume (stop - d) B J w) ≤
      d * ((J + 1) * (w * (2 * M - J + 2))) := by
    have ha : 2 * w * (volume stop B J w - volume (stop - d) B J w) =
        w * (2 * (volume stop B J w - volume (stop - d) B J w)) := by ring
    have hb : w * (2 * (d * (positions (M + 1) (J + 1)).card)) =
        d * ((J + 1) * (w * (2 * M - J + 2))) := by
      have : 2 * (d * (positions (M + 1) (J + 1)).card) = d * ((J + 1) * (2 * M - J + 2)) := by
        rw [← h2]; ring
      rw [this]; ring
    rw [ha, ← hb]
    exact Nat.mul_le_mul_left w (Nat.mul_le_mul_left 2 h1)
  have h8 : d * ((J + 1) * (w * (2 * M - J + 2))) ≤ d * ((J + 1) * (2 * (stop - 1) + 4 * w - J * w)) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul_left (J + 1) h3)
  exact h6.trans h8

private theorem volA_sub_le_SS (stop d B J w : ℕ) (hJw : J < w) (hpos : 0 < stop) :
    2 * (w * w) * (volA stop B J w - volA (stop - d) B J w) ≤
      d * ((stop - 1 + 2 * w) * (stop - 1 + 3 * w)) := by
  rw [volA_eq, volF_eq, volA_eq, volF_eq]
  set M := (stop - 1) / w + 1
  have h1 := volume_sub_le_positions stop d B J w M hJw hpos (Or.inr le_rfl)
  have h2 := positions_card_double M J
  have hMw_le : w * M ≤ stop - 1 + w := by
    have := Nat.mul_div_le (stop - 1) w
    dsimp only [M]; nlinarith
  have hpos_le : 2 * (positions (M + 1) (J + 1)).card ≤ (M + 1) * (M + 2) := by
    rw [h2]
    split_ifs with hJM
    · have hle : J ≤ 2 * M := by omega
      zify [hle]
      nlinarith [sq_nonneg ((M : ℤ) - J)]
    · exact le_rfl
  have hA : w * (M + 1) ≤ stop - 1 + 2 * w := by nlinarith
  have hB : w * (M + 2) ≤ stop - 1 + 3 * w := by nlinarith
  have hAB : (w * (M + 1)) * (w * (M + 2)) ≤ (stop - 1 + 2 * w) * (stop - 1 + 3 * w) :=
    Nat.mul_le_mul hA hB
  have hmul : 2 * (w * w) * (volume stop B J w - volume (stop - d) B J w) ≤
      d * ((w * (M + 1)) * (w * (M + 2))) := by
    have ha : 2 * (w * w) * (volume stop B J w - volume (stop - d) B J w) =
        (w * w) * (2 * (volume stop B J w - volume (stop - d) B J w)) := by ring
    have hb : (w * w) * (d * ((M + 1) * (M + 2))) = d * ((w * (M + 1)) * (w * (M + 2))) := by ring
    rw [ha, ← hb]
    apply Nat.mul_le_mul_left (w * w)
    calc 2 * (volume stop B J w - volume (stop - d) B J w)
        ≤ 2 * (d * (positions (M + 1) (J + 1)).card) := Nat.mul_le_mul_left 2 h1
      _ = d * (2 * (positions (M + 1) (J + 1)).card) := by ring
      _ ≤ d * ((M + 1) * (M + 2)) := Nat.mul_le_mul_left d hpos_le
  exact hmul.trans (Nat.mul_le_mul_left d hAB)

private theorem faulhaber5_spec (N : ℕ) :
    (faulhaber5 N).1 = ∑ k ∈ range N, (1 : ℕ) ∧
    (faulhaber5 N).2.1 = ∑ k ∈ range N, k ∧
    (faulhaber5 N).2.2.1 = ∑ k ∈ range N, k ^ 2 ∧
    (faulhaber5 N).2.2.2.1 = ∑ k ∈ range N, k ^ 3 ∧
    (faulhaber5 N).2.2.2.2 = ∑ k ∈ range N, k ^ 4 := by
  have hs1 : ∀ m, 2 * ∑ k ∈ range (m + 1), k = m * (m + 1) := by
    intro m; induction m with | zero => rfl | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
  have hs2 : ∀ m, 6 * ∑ k ∈ range (m + 1), k ^ 2 = m * (m + 1) * (2 * m + 1) := by
    intro m; induction m with | zero => rfl | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
  have hs3 : ∀ m, 4 * ∑ k ∈ range (m + 1), k ^ 3 = (m * (m + 1)) ^ 2 := by
    intro m; induction m with | zero => rfl | succ m ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
  have hs4 : ∀ m, 30 * ∑ k ∈ range (m + 1), k ^ 4 = m * (m + 1) * (2 * m + 1) * (3 * m * m + 3 * m - 1) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      cases m with
      | zero => rfl
      | succ r =>
        have h1 : 1 ≤ 3 * (r + 1) * (r + 1) + 3 * (r + 1) := by nlinarith
        have h2 : 1 ≤ 3 * (r + 2) * (r + 2) + 3 * (r + 2) := by nlinarith
        zify [h1, h2]; ring
  cases N with
  | zero => simp [faulhaber5]
  | succ m =>
    have hbeq : Nat.beq (m + 1) 0 = false := rfl
    unfold faulhaber5
    rw [hbeq, Bool.cond_false]
    dsimp only
    simp only [Nat.sub_eq, Nat.add_sub_cancel, Nat.add_eq, Nat.mul_eq]
    have e1 : (m * (m + 1)).div 2 = ∑ k ∈ range (m + 1), k := by
      change m * (m + 1) / 2 = _; rw [← hs1 m, Nat.mul_div_cancel_left _ (by decide)]
    have e2 : (m * (m + 1) * (2 * m + 1)).div 6 = ∑ k ∈ range (m + 1), k ^ 2 := by
      change m * (m + 1) * (2 * m + 1) / 6 = _; rw [← hs2 m, Nat.mul_div_cancel_left _ (by decide)]
    have e3 : ((m * (m + 1)).div 2) * ((m * (m + 1)).div 2) = ∑ k ∈ range (m + 1), k ^ 3 := by
      rw [e1]; have h3 := hs3 m; have h1 := hs1 m; nlinarith
    have e4 : (m * (m + 1) * (2 * m + 1) * (3 * m * m + 3 * m - 1)).div 30 = ∑ k ∈ range (m + 1), k ^ 4 := by
      change m * (m + 1) * (2 * m + 1) * (3 * m * m + 3 * m - 1) / 30 = _
      rw [← hs4 m, Nat.mul_div_cancel_left _ (by decide)]
    refine ⟨by simp, e1, e2, e3, e4⟩

private theorem evalPoly4Diff_ge (k0 k1 p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ) (hle : k0 ≤ k1)
    (f : ℕ → ℕ)
    (hf : ∀ k, k0 ≤ k → k < k1 →
      (f k : ℤ) ≤ ((p0 : ℤ) - n0) + ((p1 : ℤ) - n1) * k + ((p2 : ℤ) - n2) * (k : ℤ) ^ 2 +
        ((p3 : ℤ) - n3) * (k : ℤ) ^ 3 + ((p4 : ℤ) - n4) * (k : ℤ) ^ 4) :
    ∑ k ∈ Ico k0 k1, f k ≤ evalPoly4Diff k0 k1 p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 := by
  have ha := faulhaber5_spec k1
  have hb := faulhaber5_spec k0
  have hIco : ∀ (g : ℕ → ℕ), (∑ k ∈ range k1, g k) - (∑ k ∈ range k0, g k) = ∑ k ∈ Ico k0 k1, g k := by
    intro g; rw [← sum_range_add_sum_Ico g hle, Nat.add_sub_cancel_left]
  have hd0 : (faulhaber5 k1).1 - (faulhaber5 k0).1 = ∑ k ∈ Ico k0 k1, (1 : ℕ) := by rw [ha.1, hb.1]; exact hIco _
  have hd1 : (faulhaber5 k1).2.1 - (faulhaber5 k0).2.1 = ∑ k ∈ Ico k0 k1, k := by rw [ha.2.1, hb.2.1]; exact hIco _
  have hd2 : (faulhaber5 k1).2.2.1 - (faulhaber5 k0).2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 2 := by rw [ha.2.2.1, hb.2.2.1]; exact hIco _
  have hd3 : (faulhaber5 k1).2.2.2.1 - (faulhaber5 k0).2.2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 3 := by rw [ha.2.2.2.1, hb.2.2.2.1]; exact hIco _
  have hd4 : (faulhaber5 k1).2.2.2.2 - (faulhaber5 k0).2.2.2.2 = ∑ k ∈ Ico k0 k1, k ^ 4 := by rw [ha.2.2.2.2, hb.2.2.2.2]; exact hIco _
  have hsum : (∑ k ∈ Ico k0 k1, (f k : ℤ)) ≤
      ((p0 : ℤ) * (∑ k ∈ Ico k0 k1, (1 : ℕ)) + (p1 : ℤ) * (∑ k ∈ Ico k0 k1, k) +
       (p2 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 2) + (p3 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 3) +
       (p4 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 4)) -
      ((n0 : ℤ) * (∑ k ∈ Ico k0 k1, (1 : ℕ)) + (n1 : ℤ) * (∑ k ∈ Ico k0 k1, k) +
       (n2 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 2) + (n3 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 3) +
       (n4 : ℤ) * (∑ k ∈ Ico k0 k1, k ^ 4)) := by
    have h1 := Finset.sum_le_sum (s := Ico k0 k1) (fun k hk => hf k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    refine h1.trans (le_of_eq ?_)
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_one, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  unfold evalPoly4Diff
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  rw [hd0, hd1, hd2, hd3, hd4]
  rw [← Nat.cast_sum] at hsum
  omega

private theorem sumProd4_ge (k0 k1 a0 da b0 dbP dbM u1 u2 s : ℕ) (hle : k0 ≤ k1)
    (f : ℕ → ℕ)
    (hf : ∀ k, k0 ≤ k → k < k1 →
      (f k : ℤ) ≤ ((a0 : ℤ) - da * k) * ((b0 : ℤ) + dbP * k - dbM * k) *
        ((u1 : ℤ) - s * k) * ((u2 : ℤ) - s * k)) :
    ∑ k ∈ Ico k0 k1, f k ≤ sumProd4 k0 k1 a0 da b0 dbP dbM u1 u2 s := by
  unfold sumProd4
  apply evalPoly4Diff_ge k0 k1 _ _ _ _ _ _ _ _ _ _ hle f
  intro k hk0 hk1
  refine (hf k hk0 hk1).trans (le_of_eq ?_)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_zero]
  ring

private theorem le_ceilDivN {x y d : ℕ} (hd : 0 < d) (h : d * x ≤ y) :
    x ≤ ceilDivN y d := by
  change x ≤ (y + d - 1) / d
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  omega

private theorem linear_on_Ico {k0 k1 A0 dA B0 dB : ℕ} (h0 : A0 - dA * k0 ≤ B0 - dB * k0)
    (h1 : A0 - dA * (k1 - 1) ≤ B0 - dB * (k1 - 1))
    (hA : dA * (k1 - 1) ≤ A0) (hB : dB * (k1 - 1) ≤ B0)
    {k : ℕ} (hk0 : k0 ≤ k) (hk1 : k < k1) :
    A0 - dA * k ≤ B0 - dB * k := by
  have hkA : dA * k ≤ A0 := (Nat.mul_le_mul_left dA (by omega : k ≤ k1 - 1)).trans hA
  have hkB : dB * k ≤ B0 := (Nat.mul_le_mul_left dB (by omega : k ≤ k1 - 1)).trans hB
  have hk0A : dA * k0 ≤ A0 := (Nat.mul_le_mul_left dA (by omega : k0 ≤ k1 - 1)).trans hA
  have hk0B : dB * k0 ≤ B0 := (Nat.mul_le_mul_left dB (by omega : k0 ≤ k1 - 1)).trans hB
  by_cases hspan : k1 - 1 = k0
  · have : k = k0 := by omega
    subst this; exact h0
  · zify [hA, hB, hkA, hkB, hk0A, hk0B] at h0 h1 ⊢
    have hp1 : (0 : ℤ) ≤ (k1 - 1 : ℕ) - k := by omega
    have hp2 : (0 : ℤ) ≤ (k : ℤ) - k0 := by omega
    have hp3 : (0 : ℤ) < (k1 - 1 : ℕ) - k0 := by omega
    have hm1 : 0 ≤ ((k1 - 1 : ℕ) - k : ℤ) * (((B0 : ℤ) - dB * k0) - ((A0 : ℤ) - dA * k0)) :=
      mul_nonneg hp1 (by linarith)
    have hm2 : 0 ≤ ((k : ℤ) - k0) * (((B0 : ℤ) - dB * (k1 - 1 : ℕ)) - ((A0 : ℤ) - dA * (k1 - 1 : ℕ))) :=
      mul_nonneg hp2 (by linarith)
    have hid : (((k1 - 1 : ℕ) : ℤ) - k0) * (((B0 : ℤ) - dB * k) - ((A0 : ℤ) - dA * k)) =
        (((k1 - 1 : ℕ) : ℤ) - k) * (((B0 : ℤ) - dB * k0) - ((A0 : ℤ) - dA * k0)) +
        ((k : ℤ) - k0) * (((B0 : ℤ) - dB * (k1 - 1 : ℕ)) - ((A0 : ℤ) - dA * (k1 - 1 : ℕ))) := by ring
    nlinarith

private theorem intervalUB_ge (U seed B J lo hi a b wt c w k0 k1 : ℕ)
    (hJw : J < w)
    (hU : k1 * seed ≤ U) (hB : k1 * a ≤ B) (hJ : k1 * b ≤ J)
    (hSpos : ∀ k, k < k1 → 0 < c - 2 * lo * k - (k + 1) * wt) :
    ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k ≤
      intervalUB U seed B J lo hi a b wt c w k0 k1 := by
  unfold intervalUB
  by_cases hle : k1 ≤ k0
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true, Ico_eq_empty_of_le hle, sum_empty]
  · have hb_le : Nat.ble k1 k0 = false := Bool.eq_false_iff.mpr (fun h => hle (Nat.le_of_ble_eq_true h))
    rw [hb_le, Bool.cond_false]
    dsimp only
    have hlt : k0 < k1 := by omega
    have hk1pos : 1 ≤ k1 := by omega
    set kL := k1 - 1
    set stepS := 2 * lo + wt
    have hstop_eq : ∀ k, c - 2 * lo * k - (k + 1) * wt = c - wt - stepS * k := by
      intro k; dsimp only [stepS]
      have : (k + 1) * wt = wt + wt * k := by ring
      have : (2 * lo + wt) * k = 2 * lo * k + wt * k := by ring
      omega
    have hS_kL : 0 < c - 2 * lo * kL - (kL + 1) * wt := hSpos kL (by omega)
    have hcw_ge : stepS * kL + 1 ≤ c - wt := by rw [hstop_eq] at hS_kL; omega
    have hcw1 : wt + 1 ≤ c := by omega
    have hstop_cast : ∀ k, k0 ≤ k → k < k1 →
        ((c - 2 * lo * k - (k + 1) * wt - 1 : ℕ) : ℤ) = ((c - wt - 1 : ℕ) : ℤ) - (stepS : ℤ) * k := by
      intro k _ hk1
      rw [hstop_eq]
      have h1 : stepS * k ≤ c - wt - 1 := by
        have := Nat.mul_le_mul_left stepS (show k ≤ kL by omega); omega
      omega
    have htri_cast : ∀ k, k0 ≤ k → k < k1 →
        2 * (triF (U - (k + 1) * seed) : ℤ) =
          (((U - seed + 1 : ℕ) : ℤ) - (seed : ℤ) * k) * (((U - seed + 2 : ℕ) : ℤ) - (seed : ℤ) * k) := by
      intro k _ hk1
      have hks : (k + 1) * seed ≤ U := (Nat.mul_le_mul_right seed (by omega : k + 1 ≤ k1)).trans hU
      have hks_eq : (k + 1) * seed = seed + seed * k := by ring
      have hseedU : seed ≤ U := by omega
      have hks' : seed * k ≤ U - seed := by omega
      unfold triF
      simp only [Nat.add_eq, Nat.mul_eq]
      change (2 : ℤ) * (((U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) / 2 : ℕ) : ℤ) = _
      have hev : 2 ∣ (U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) := by
        have := Nat.even_mul_succ_self (U - (k + 1) * seed + 1)
        obtain ⟨t, ht⟩ := this
        exact ⟨t, by rw [show U - (k + 1) * seed + 2 = U - (k + 1) * seed + 1 + 1 by omega]; omega⟩
      have hmul : 2 * ((U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) / 2) =
          (U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) := Nat.mul_div_cancel' hev
      have hcast : (2 : ℤ) * (((U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) / 2 : ℕ) : ℤ) =
          (((U - (k + 1) * seed + 1) * (U - (k + 1) * seed + 2) : ℕ) : ℤ) := by exact_mod_cast hmul
      rw [hcast]
      have hsub : ((U - (k + 1) * seed : ℕ) : ℤ) = ((U - seed : ℕ) : ℤ) - (seed : ℤ) * k := by
        rw [hks_eq, Nat.sub_add_eq]; omega
      push_cast [hsub]; ring
    have hB_cast : ∀ k, k0 ≤ k → k < k1 →
        ((B - (k + 1) * a : ℕ) : ℤ) = ((B - a : ℕ) : ℤ) - (a : ℤ) * k := by
      intro k _ hk1
      have hka : (k + 1) * a ≤ B := (Nat.mul_le_mul_right a (by omega : k + 1 ≤ k1)).trans hB
      have hka_eq : (k + 1) * a = a + a * k := by ring
      rw [hka_eq, Nat.sub_add_eq]; omega
    have hJ_cast : ∀ k, k0 ≤ k → k < k1 →
        ((J - (k + 1) * b : ℕ) : ℤ) = ((J - b : ℕ) : ℤ) - (b : ℤ) * k := by
      intro k _ hk1
      have hkb : (k + 1) * b ≤ J := (Nat.mul_le_mul_right b (by omega : k + 1 ≤ k1)).trans hJ
      have hkb_eq : (k + 1) * b = b + b * k := by ring
      rw [hkb_eq, Nat.sub_add_eq]; omega
    have hJ_lt_w : ∀ k, J - (k + 1) * b < w := fun k => lt_of_le_of_lt (Nat.sub_le _ _) hJw
    have hfallback : ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k ≤
        ceilDivN (Nat.mul (Nat.mul 2 hi) (sumProd4 k0 k1
          (Nat.add (Nat.sub (Nat.sub c wt) 1) (Nat.mul 2 w)) (Nat.add (Nat.mul 2 lo) wt)
          (Nat.add (Nat.sub (Nat.sub c wt) 1) (Nat.mul 3 w)) 0 (Nat.add (Nat.mul 2 lo) wt)
          (Nat.add (Nat.sub U seed) 1) (Nat.add (Nat.sub U seed) 2) seed)) (Nat.mul 4 (Nat.mul w w)) := by
      have hw0 : 0 < w := by omega
      apply le_ceilDivN (by simp only [Nat.mul_eq]; positivity)
      rw [show Nat.mul 4 (Nat.mul w w) * ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k =
          ∑ k ∈ Ico k0 k1, (4 * (w * w) * termB U seed B J lo hi a b wt c w k) by
        simp only [Nat.mul_eq, Finset.mul_sum]]
      have hle_sum : ∑ k ∈ Ico k0 k1, (4 * (w * w) * termB U seed B J lo hi a b wt c w k) ≤
          (2 * hi) * ∑ k ∈ Ico k0 k1,
            (((c - 2 * lo * k - (k + 1) * wt - 1 + 2 * w) *
              (c - 2 * lo * k - (k + 1) * wt - 1 + 3 * w)) * (2 * triF (U - (k + 1) * seed))) := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro k hk
        have hv := volA_sub_le_SS (c - 2 * lo * k - (k + 1) * wt) (2 * hi)
          (B - (k + 1) * a) (J - (k + 1) * b) w (hJ_lt_w k) (hSpos k (mem_Ico.mp hk).2)
        unfold termB
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        have hmul := Nat.mul_le_mul_right (2 * triF (U - (k + 1) * seed)) hv
        linarith
      refine hle_sum.trans (Nat.mul_le_mul_left (2 * hi) ?_)
      apply sumProd4_ge _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt hlt)
      intro k hk0 hk1
      push_cast
      rw [htri_cast k hk0 hk1, hstop_cast k hk0 hk1]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, stepS]
      apply le_of_eq; ring
    cases huseB : (Nat.ble (Nat.mul w (Nat.sub B (Nat.mul (Nat.add k0 1) a)))
                     (Nat.sub (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k0)) (Nat.mul (Nat.add k0 1) wt)) 1) &&
                   Nat.ble (Nat.mul w (Nat.sub B (Nat.mul k1 a)))
                     (Nat.sub (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) (Nat.sub k1 1))) (Nat.mul k1 wt)) 1)) with
    | true =>
      simp only [Bool.cond_true]
      cases hJB : (Nat.ble (Nat.sub J (Nat.mul (Nat.add k0 1) b)) (Nat.sub B (Nat.mul (Nat.add k0 1) a)) &&
                   Nat.ble (Nat.sub J (Nat.mul k1 b)) (Nat.sub B (Nat.mul k1 a)) &&
                   Nat.ble (Nat.sub J b) (Nat.mul 2 (Nat.sub B a))) with
      | true =>
        simp only [Bool.cond_true]
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at hJB
        obtain ⟨⟨hJB0, hJB1⟩, h2Ba⟩ := hJB
        have hJBk : ∀ k, k0 ≤ k → k < k1 → J - (k + 1) * b ≤ B - (k + 1) * a := by
          intro k hk0 hk1
          have hb0 : (k0 + 1) * b = b + b * k0 := by ring
          have ha0 : (k0 + 1) * a = a + a * k0 := by ring
          have hb1 : k1 * b = b + b * kL := by
            have : k1 = kL + 1 := by omega
            rw [this]; ring
          have ha1 : k1 * a = a + a * kL := by
            have : k1 = kL + 1 := by omega
            rw [this]; ring
          have hlin := linear_on_Ico (A0 := J - b) (dA := b) (B0 := B - a) (dB := a)
            (by rw [hb0, ha0] at hJB0; omega)
            (by change J - b - b * kL ≤ B - a - a * kL; rw [hb1, ha1] at hJB1; omega)
            (by change b * kL ≤ J - b; omega)
            (by change a * kL ≤ B - a; omega) hk0 hk1
          have : (k + 1) * b = b + b * k := by ring
          have : (k + 1) * a = a + a * k := by ring
          omega
        apply le_ceilDivN (by decide : 0 < 4)
        rw [show 4 * ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k =
            ∑ k ∈ Ico k0 k1, (4 * termB U seed B J lo hi a b wt c w k) by rw [Finset.mul_sum]]
        have hle_sum : ∑ k ∈ Ico k0 k1, (4 * termB U seed B J lo hi a b wt c w k) ≤
            (2 * hi) * ∑ k ∈ Ico k0 k1,
              (((J - (k + 1) * b + 1) * (2 * (B - (k + 1) * a) - (J - (k + 1) * b) + 2)) *
               (2 * triF (U - (k + 1) * seed))) := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro k hk
          have hv := volA_sub_le_BJ (c - 2 * lo * k - (k + 1) * wt) (2 * hi)
            (B - (k + 1) * a) (J - (k + 1) * b) w (hJ_lt_w k)
            (hSpos k (mem_Ico.mp hk).2) (hJBk k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
          unfold termB
          simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
          have hmul := Nat.mul_le_mul_right (2 * triF (U - (k + 1) * seed)) hv
          linarith
        refine hle_sum.trans (Nat.mul_le_mul_left (2 * hi) ?_)
        apply sumProd4_ge _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt hlt)
        intro k hk0 hk1
        have hjb := hJBk k hk0 hk1
        have hle2 : J - (k + 1) * b ≤ 2 * (B - (k + 1) * a) := by omega
        push_cast [Nat.cast_sub hle2]
        rw [htri_cast k hk0 hk1, hB_cast k hk0 hk1, hJ_cast k hk0 hk1]
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2Ba]
        apply le_of_eq; ring
      | false =>
        simp only [Bool.cond_false]
        cases hBJ : (Nat.ble (Nat.sub B (Nat.mul (Nat.add k0 1) a)) (Nat.sub J (Nat.mul (Nat.add k0 1) b)) &&
                     Nat.ble (Nat.sub B (Nat.mul k1 a)) (Nat.sub J (Nat.mul k1 b))) with
        | true =>
          simp only [Bool.cond_true]
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at hBJ
          obtain ⟨hBJ0, hBJ1⟩ := hBJ
          have hBJk : ∀ k, k0 ≤ k → k < k1 → B - (k + 1) * a ≤ J - (k + 1) * b := by
            intro k hk0 hk1
            have hb0 : (k0 + 1) * b = b + b * k0 := by ring
            have ha0 : (k0 + 1) * a = a + a * k0 := by ring
            have hb1 : k1 * b = b + b * kL := by
              have : k1 = kL + 1 := by omega
              rw [this]; ring
            have ha1 : k1 * a = a + a * kL := by
              have : k1 = kL + 1 := by omega
              rw [this]; ring
            have hlin := linear_on_Ico (A0 := B - a) (dA := a) (B0 := J - b) (dB := b)
              (by rw [hb0, ha0] at hBJ0; omega)
              (by change B - a - a * kL ≤ J - b - b * kL; rw [hb1, ha1] at hBJ1; omega)
              (by change a * kL ≤ B - a; omega)
              (by change b * kL ≤ J - b; omega) hk0 hk1
            have : (k + 1) * b = b + b * k := by ring
            have : (k + 1) * a = a + a * k := by ring
            omega
          apply le_ceilDivN (by decide : 0 < 4)
          rw [show 4 * ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k =
              ∑ k ∈ Ico k0 k1, (4 * termB U seed B J lo hi a b wt c w k) by rw [Finset.mul_sum]]
          have hle_sum : ∑ k ∈ Ico k0 k1, (4 * termB U seed B J lo hi a b wt c w k) ≤
              (2 * hi) * ∑ k ∈ Ico k0 k1,
                (((B - (k + 1) * a + 1) * (B - (k + 1) * a + 2)) * (2 * triF (U - (k + 1) * seed))) := by
            rw [Finset.mul_sum]
            apply sum_le_sum
            intro k hk
            have hv := volA_sub_le_BB (c - 2 * lo * k - (k + 1) * wt) (2 * hi)
              (B - (k + 1) * a) (J - (k + 1) * b) w (hJ_lt_w k)
              (hSpos k (mem_Ico.mp hk).2) (hBJk k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
            unfold termB
            simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
            have hmul := Nat.mul_le_mul_right (2 * triF (U - (k + 1) * seed)) hv
            linarith
          refine hle_sum.trans (Nat.mul_le_mul_left (2 * hi) ?_)
          apply sumProd4_ge _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt hlt)
          intro k hk0 hk1
          push_cast
          rw [htri_cast k hk0 hk1, hB_cast k hk0 hk1]
          simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          apply le_of_eq; ring
        | false =>
          simp only [Bool.cond_false]
          exact hfallback
    | false =>
      simp only [Bool.cond_false]
      cases hJS : (Nat.ble (Nat.mul w (Nat.sub J (Nat.mul (Nat.add k0 1) b)))
                     (Nat.add (Nat.sub (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k0)) (Nat.mul (Nat.add k0 1) wt)) 1) w) &&
                   Nat.ble (Nat.mul w (Nat.sub J (Nat.mul k1 b)))
                     (Nat.add (Nat.sub (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) (Nat.sub k1 1))) (Nat.mul k1 wt)) 1) w) &&
                   Nat.ble (Nat.mul (Nat.sub J b) w) (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub c wt) 1)) (Nat.mul 4 w))) with
      | true =>
        simp only [Bool.cond_true]
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at hJS
        obtain ⟨⟨hJS0, hJS1⟩, hsubX⟩ := hJS
        have hJSk : ∀ k, k0 ≤ k → k < k1 → w * (J - (k + 1) * b) ≤ (c - 2 * lo * k - (k + 1) * wt - 1) + w := by
          intro k hk0 hk1
          have hb0 : (k0 + 1) * b = b + b * k0 := by ring
          have hb1 : k1 * b = b + b * kL := by
            have : k1 = kL + 1 := by omega
            rw [this]; ring
          have hbJ : b ≤ J := by omega
          have hk0b : (k0 + 1) * b ≤ J := (Nat.mul_le_mul_right b (by omega : k0 + 1 ≤ k1)).trans hJ
          have hA0 : w * (J - (k0 + 1) * b) = w * (J - b) - (w * b) * k0 := by
            have h1 : b * k0 ≤ J - b := by omega
            have h2 : (w * b) * k0 ≤ w * (J - b) := by
              have := Nat.mul_le_mul_left w h1
              rw [← Nat.mul_assoc] at this; exact this
            zify [hk0b, hbJ, h1, h2]; ring
          have hA1 : w * (J - k1 * b) = w * (J - b) - (w * b) * kL := by
            have h1 : b * kL ≤ J - b := by omega
            have h2 : (w * b) * kL ≤ w * (J - b) := by
              have := Nat.mul_le_mul_left w h1
              rw [← Nat.mul_assoc] at this; exact this
            zify [hJ, hbJ, h1, h2]; rw [show (k1 : ℤ) * b = b + b * kL by exact_mod_cast hb1]; ring
          have hB0 : c - 2 * lo * k0 - (k0 + 1) * wt - 1 + w = (c - wt - 1 + w) - stepS * k0 := by
            have := hstop_eq k0
            have h1 : stepS * k0 ≤ c - wt - 1 := by
              have := Nat.mul_le_mul_left stepS (show k0 ≤ kL by omega); omega
            omega
          have hB1 : c - 2 * lo * (k1 - 1) - k1 * wt - 1 + w = (c - wt - 1 + w) - stepS * kL := by
            have h1 : k1 * wt = (kL + 1) * wt := by
              have : k1 = kL + 1 := by omega
              rw [this]
            have h2 := hstop_eq kL
            change c - 2 * lo * kL - k1 * wt - 1 + w = (c - wt - 1 + w) - stepS * kL
            rw [h1, h2]; omega
          have hlin := linear_on_Ico (A0 := w * (J - b)) (dA := w * b) (B0 := c - wt - 1 + w) (dB := stepS)
            (by omega)
            (by change w * (J - b) - w * b * kL ≤ c - wt - 1 + w - stepS * kL; rw [← hA1, ← hB1]; exact hJS1)
            (by change w * b * kL ≤ w * (J - b)
                have h1 : b * kL ≤ J - b := by omega
                have hmul := Nat.mul_le_mul_left w h1
                rw [← Nat.mul_assoc] at hmul; exact hmul)
            (by change stepS * kL ≤ c - wt - 1 + w; omega) hk0 hk1
          have hAk : w * (J - (k + 1) * b) = w * (J - b) - (w * b) * k := by
            have hk1b : (k + 1) * b ≤ J := (Nat.mul_le_mul_right b (by omega : k + 1 ≤ k1)).trans hJ
            have hkb_eq : (k + 1) * b = b + k * b := by ring
            have hkb : k * b ≤ J - b := by omega
            have hwbk : (w * b) * k ≤ w * (J - b) := by
              have := Nat.mul_le_mul_left w hkb
              have h1 : w * (k * b) = (w * b) * k := by ring
              omega
            zify [hk1b, hbJ, hkb, hwbk]; ring
          have hBk : c - 2 * lo * k - (k + 1) * wt - 1 + w = (c - wt - 1 + w) - stepS * k := by
            have := hstop_eq k
            have h1 : stepS * k ≤ c - wt - 1 := by
              have := Nat.mul_le_mul_left stepS (show k ≤ kL by omega); omega
            omega
          omega
        have hw0 : 0 < w := by omega
        apply le_ceilDivN (by simp only [Nat.mul_eq]; positivity)
        rw [show Nat.mul 4 w * ∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k =
            ∑ k ∈ Ico k0 k1, (4 * w * termB U seed B J lo hi a b wt c w k) by
          simp only [Nat.mul_eq, Finset.mul_sum]]
        have hle_sum : ∑ k ∈ Ico k0 k1, (4 * w * termB U seed B J lo hi a b wt c w k) ≤
            (2 * hi) * ∑ k ∈ Ico k0 k1,
              (((J - (k + 1) * b + 1) * (2 * (c - 2 * lo * k - (k + 1) * wt - 1) + 4 * w - (J - (k + 1) * b) * w)) *
               (2 * triF (U - (k + 1) * seed))) := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro k hk
          have hv := volA_sub_le_SJ (c - 2 * lo * k - (k + 1) * wt) (2 * hi)
            (B - (k + 1) * a) (J - (k + 1) * b) w (hJ_lt_w k)
            (hSpos k (mem_Ico.mp hk).2) (hJSk k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
          unfold termB
          simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
          have hmul := Nat.mul_le_mul_right (2 * triF (U - (k + 1) * seed)) hv
          linarith
        refine hle_sum.trans (Nat.mul_le_mul_left (2 * hi) ?_)
        apply sumProd4_ge _ _ _ _ _ _ _ _ _ _ (Nat.le_of_lt hlt)
        intro k hk0 hk1
        have hjs := hJSk k hk0 hk1
        have hsubk : (J - (k + 1) * b) * w ≤ 2 * (c - 2 * lo * k - (k + 1) * wt - 1) + 4 * w := by nlinarith
        push_cast [Nat.cast_sub hsubk]
        rw [htri_cast k hk0 hk1, hstop_cast k hk0 hk1, hJ_cast k hk0 hk1]
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hsubX, stepS]
        apply le_of_eq; ring
      | false =>
        simp only [Bool.cond_false]
        exact hfallback

private def sortedChain (k0 : ℕ) : List ℕ → Prop
  | [] => True
  | k1 :: rest => k0 ≤ k1 ∧ sortedChain k1 rest

private def lastOr (k0 : ℕ) : List ℕ → ℕ
  | [] => k0
  | k1 :: rest => lastOr k1 rest

private theorem insertSorted_chain (x : ℕ) : ∀ (k0 : ℕ) (l : List ℕ),
    k0 ≤ x → sortedChain k0 l → sortedChain k0 (insertSorted x l) := by
  intro k0 l hx hc
  induction l generalizing k0 with
  | nil => exact ⟨hx, trivial⟩
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x ≤ y
    · rw [Nat.ble_eq_true_of_le hxy, Bool.cond_true]
      exact ⟨hx, hxy, hc.2⟩
    · have hb : Nat.ble x y = false := Bool.eq_false_iff.mpr (fun h => hxy (Nat.le_of_ble_eq_true h))
      rw [hb, Bool.cond_false]
      exact ⟨hc.1, ih y (by omega) hc.2⟩

private theorem insertSorted_lastOr (x : ℕ) : ∀ (k0 : ℕ) (l : List ℕ),
    (l ≠ [] → x ≤ lastOr k0 l) → lastOr k0 (insertSorted x l) = if l = [] then x else lastOr k0 l := by
  intro k0 l
  induction l generalizing k0 with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro hle
    have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
    simp only [hne, ↓reduceIte]
    unfold insertSorted
    by_cases hxy : x ≤ y
    · rw [Nat.ble_eq_true_of_le hxy, Bool.cond_true]; rfl
    · have hb : Nat.ble x y = false := Bool.eq_false_iff.mpr (fun h => hxy (Nat.le_of_ble_eq_true h))
      rw [hb, Bool.cond_false]
      cases ys with
      | nil =>
        exfalso
        have := hle hne
        simp only [lastOr] at this
        omega
      | cons z zs =>
        have ih' := ih y (fun _ => hle hne)
        simp only [List.cons_ne_nil, ↓reduceIte] at ih'
        exact ih'

private theorem addCand_chain (N lhs0 dlhs rhs0 drhs : ℕ) (l : List ℕ)
    (hc : sortedChain 0 l) (hl : l ≠ [] ∧ lastOr 0 l = N) :
    sortedChain 0 (addCand N lhs0 dlhs rhs0 drhs l) ∧
    (addCand N lhs0 dlhs rhs0 drhs l ≠ [] ∧ lastOr 0 (addCand N lhs0 dlhs rhs0 drhs l) = N) := by
  have hadd : ∀ p (xs : List ℕ), sortedChain 0 xs → (xs ≠ [] ∧ lastOr 0 xs = N) →
      let res := cond (Nat.blt 0 p && Nat.blt p N) (insertSorted p xs) xs
      sortedChain 0 res ∧ (res ≠ [] ∧ lastOr 0 res = N) := by
    intro p xs hxc ⟨hne, hlast⟩
    dsimp only
    cases e : (Nat.blt 0 p && Nat.blt p N) with
    | false => exact ⟨hxc, hne, hlast⟩
    | true =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at e
      refine ⟨insertSorted_chain p 0 xs (Nat.zero_le p) hxc, ?_, ?_⟩
      · cases xs <;> unfold insertSorted <;> [exact List.cons_ne_nil _ _; cases Nat.ble p _ <;> exact List.cons_ne_nil _ _]
      · have := insertSorted_lastOr p 0 xs (fun _ => by omega)
        simp only [hne, ↓reduceIte, hlast] at this
        exact this
  unfold addCand
  dsimp only
  cases Nat.blt dlhs drhs
  · simp only [Bool.cond_false]
    cases Nat.blt drhs dlhs
    · exact ⟨hc, hl⟩
    · simp only [Bool.cond_true]
      cases Nat.ble rhs0 lhs0
      · exact ⟨hc, hl⟩
      · have h1 := hadd (Nat.div (Nat.sub lhs0 rhs0) (Nat.sub dlhs drhs)) l hc hl
        exact hadd (Nat.add (Nat.div (Nat.sub lhs0 rhs0) (Nat.sub dlhs drhs)) 1) _ h1.1 h1.2
  · simp only [Bool.cond_true]
    cases Nat.ble lhs0 rhs0
    · exact ⟨hc, hl⟩
    · have h1 := hadd (Nat.div (Nat.sub rhs0 lhs0) (Nat.sub drhs dlhs)) l hc hl
      exact hadd (Nat.add (Nat.div (Nat.sub rhs0 lhs0) (Nat.sub drhs dlhs)) 1) _ h1.1 h1.2

private theorem sumIntervals_ge (U seed B J lo hi a b wt c w N' : ℕ)
    (hJw : J < w) (hU : N' * seed ≤ U) (hB : N' * a ≤ B) (hJ : N' * b ≤ J)
    (hSpos : ∀ k, k < N' → 0 < c - 2 * lo * k - (k + 1) * wt) :
    ∀ (k0 : ℕ) (l : List ℕ), sortedChain k0 l → lastOr k0 l = N' →
      ∑ k ∈ Ico k0 N', termB U seed B J lo hi a b wt c w k ≤
        sumIntervals U seed B J lo hi a b wt c w k0 l := by
  intro k0 l
  induction l generalizing k0 with
  | nil =>
    intro _ hlast
    simp only [lastOr] at hlast
    subst hlast
    simp [sumIntervals]
  | cons k1 rest ih =>
    intro ⟨hle, hcr⟩ hlast
    simp only [lastOr] at hlast
    have hk1N : k1 ≤ N' := by
      clear ih hle
      induction rest generalizing k1 with
      | nil => simp only [lastOr] at hlast; omega
      | cons k2 rs ihr =>
        exact le_trans hcr.1 (ihr k2 hcr.2 hlast)
    have hsplit : ∑ k ∈ Ico k0 N', termB U seed B J lo hi a b wt c w k =
        (∑ k ∈ Ico k0 k1, termB U seed B J lo hi a b wt c w k) +
        ∑ k ∈ Ico k1 N', termB U seed B J lo hi a b wt c w k :=
      (sum_Ico_consecutive _ hle hk1N).symm
    rw [hsplit]
    unfold sumIntervals
    simp only [Nat.add_eq]
    apply Nat.add_le_add
    · exact intervalUB_ge U seed B J lo hi a b wt c w k0 k1 hJw
        ((Nat.mul_le_mul_right seed hk1N).trans hU)
        ((Nat.mul_le_mul_right a hk1N).trans hB)
        ((Nat.mul_le_mul_right b hk1N).trans hJ)
        (fun k hk => hSpos k (lt_of_lt_of_le hk hk1N))
    · exact ih k1 hcr hlast

private theorem lp_eq_sum (f : ℕ → ℕ) (n : ℕ) : lp f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (lp f n) (f n) = _
    rw [sum_range_succ, ← ih]; rfl

private theorem capL_bounds (J U seed B a b : ℕ) :
    let N := capL (limF J U seed) B J a b
    N * seed ≤ U ∧ N * a ≤ B ∧ N * b ≤ J := by
  dsimp only
  unfold capL limF
  simp only [mn_eq]
  have h1 : min (min (cond (Nat.beq seed 0) J (min J (U / seed))) (cond (Nat.beq a 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (B / a)))
      (cond (Nat.beq b 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (J / b)) ≤ cond (Nat.beq seed 0) J (min J (U / seed)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min (cond (Nat.beq seed 0) J (min J (U / seed))) (cond (Nat.beq a 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (B / a)))
      (cond (Nat.beq b 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (J / b)) ≤
      cond (Nat.beq a 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (B / a) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min (cond (Nat.beq seed 0) J (min J (U / seed))) (cond (Nat.beq a 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (B / a)))
      (cond (Nat.beq b 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (J / b)) ≤
      cond (Nat.beq b 0) (cond (Nat.beq seed 0) J (min J (U / seed))) (J / b) :=
    min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · cases es : Nat.beq seed 0 with
    | true => have := Nat.eq_of_beq_eq_true es; subst this; simp
    | false =>
      rw [es, Bool.cond_false] at h1
      have hdiv : _ ≤ U / seed := h1.trans (min_le_right _ _)
      exact (Nat.mul_le_mul_right seed hdiv).trans (Nat.div_mul_le_self U seed)
  · cases ea : Nat.beq a 0 with
    | true => have := Nat.eq_of_beq_eq_true ea; subst this; simp
    | false =>
      rw [ea, Bool.cond_false] at h2
      exact (Nat.mul_le_mul_right a h2).trans (Nat.div_mul_le_self B a)
  · cases eb : Nat.beq b 0 with
    | true => have := Nat.eq_of_beq_eq_true eb; subst this; simp
    | false =>
      rw [eb, Bool.cond_false] at h3
      exact (Nat.mul_le_mul_right b h3).trans (Nat.div_mul_le_self J b)

private theorem fastSumUB_ge (U seed B J lo hi a b wt c w N : ℕ)
    (hJw : J < w) (hU : N * seed ≤ U) (hB : N * a ≤ B) (hJ : N * b ≤ J) :
    lp (termB U seed B J lo hi a b wt c w) N ≤ fastSumUB U seed B J lo hi a b wt c w N := by
  rw [lp_eq_sum]
  unfold fastSumUB
  by_cases h0 : N = 0 ∨ c ≤ wt
  · have hb : (Nat.beq N 0 || Nat.ble c wt) = true := by
      rcases h0 with rfl | hle
      · simp
      · rw [Nat.ble_eq_true_of_le hle, Bool.or_true]
    rw [hb, Bool.cond_true]
    rcases h0 with rfl | hle
    · simp
    · have hz : ∀ k ∈ range N, termB U seed B J lo hi a b wt c w k = 0 := by
        intro k _
        unfold termB
        have hstop0 : Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt) = 0 := by
          simp only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq]
          have : wt ≤ (k + 1) * wt := Nat.le_mul_of_pos_left wt (Nat.succ_pos k)
          omega
        change Nat.mul (Nat.sub (volA (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt)) _ _ w) _) _ = 0
        rw [hstop0]
        have hv0 : volA 0 (Nat.sub B (Nat.mul (Nat.add k 1) a)) (Nat.sub J (Nat.mul (Nat.add k 1) b)) w = 0 := by
          rw [volA_eq, volF_eq]; rfl
        rw [hv0]; simp
      rw [sum_eq_zero hz]
  · push_neg at h0
    obtain ⟨hN0, hwt⟩ := h0
    have hb : (Nat.beq N 0 || Nat.ble c wt) = false := by
      have h1 : Nat.beq N 0 = false := Bool.eq_false_iff.mpr (fun h => hN0 (Nat.eq_of_beq_eq_true h))
      have h2 : Nat.ble c wt = false := Bool.eq_false_iff.mpr (fun h => Nat.not_le_of_gt hwt (Nat.le_of_ble_eq_true h))
      rw [h1, h2]; rfl
    rw [hb, Bool.cond_false]
    dsimp only
    set stepS := Nat.add (Nat.mul 2 lo) wt
    set N' := cond (Nat.beq stepS 0) N (mnA N (Nat.add (Nat.div (Nat.sub (Nat.sub c wt) 1) stepS) 1))
    have hN'_le : N' ≤ N := by
      dsimp only [N']
      cases Nat.beq stepS 0 <;> simp [ZCover.mnA_eq']
    have hSpos : ∀ k, k < N' → 0 < c - 2 * lo * k - (k + 1) * wt := by
      intro k hk
      dsimp only [N'] at hk
      cases es : Nat.beq stepS 0 with
      | true =>
        have hs0 : 2 * lo + wt = 0 := Nat.eq_of_beq_eq_true es
        have hlo0 : lo = 0 := by omega
        have hwt0 : wt = 0 := by omega
        subst hlo0 hwt0; simp; omega
      | false =>
        rw [es, Bool.cond_false, ZCover.mnA_eq'] at hk
        have hspos : 0 < stepS := Nat.pos_of_ne_zero (fun h => Bool.noConfusion (h ▸ es))
        have hkle : k ≤ (c - wt - 1) / stepS := by
          have hlt' : k < (c - wt - 1) / stepS + 1 := lt_of_lt_of_le hk (min_le_right _ _)
          omega
        have hmul : stepS * k ≤ c - wt - 1 :=
          (Nat.mul_le_mul_left stepS hkle).trans (Nat.mul_div_le (c - wt - 1) stepS)
        have hst : c - 2 * lo * k - (k + 1) * wt = c - wt - stepS * k := by
          dsimp only [stepS]; simp only [Nat.add_eq, Nat.mul_eq]
          have : (k + 1) * wt = wt + wt * k := by ring
          have : (2 * lo + wt) * k = 2 * lo * k + wt * k := by ring
          omega
        omega
    have htail0 : ∀ k ∈ Ico N' N, termB U seed B J lo hi a b wt c w k = 0 := by
      intro k hk
      have hkge : N' ≤ k := (mem_Ico.mp hk).1
      have hklt : k < N := (mem_Ico.mp hk).2
      dsimp only [N'] at hkge
      cases es : Nat.beq stepS 0 with
      | true => rw [es, Bool.cond_true] at hkge; omega
      | false =>
        rw [es, Bool.cond_false, ZCover.mnA_eq'] at hkge
        have hspos : 0 < stepS := Nat.pos_of_ne_zero (fun h => Bool.noConfusion (h ▸ es))
        have hkgt : (c - wt - 1) / stepS < k := by
          change min N ((c - wt - 1) / stepS + 1) ≤ k at hkge
          omega
        have hmul : c - wt ≤ stepS * k := by
          have hdiv := Nat.lt_div_mul_add (a := c - wt - 1) (b := stepS) hspos
          have hle1 : (c - wt - 1) / stepS + 1 ≤ k := by omega
          have hm := Nat.mul_le_mul_left stepS hle1
          have hstep_comm : stepS * ((c - wt - 1) / stepS + 1) = (c - wt - 1) / stepS * stepS + stepS := by ring
          omega
        have hstop0 : Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt) = 0 := by
          simp only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq]
          dsimp only [stepS] at hmul
          simp only [Nat.add_eq, Nat.mul_eq] at hmul
          have : (k + 1) * wt = wt + wt * k := by ring
          have : (2 * lo + wt) * k = 2 * lo * k + wt * k := by ring
          omega
        unfold termB
        change Nat.mul (Nat.sub (volA (Nat.sub (Nat.sub c (Nat.mul (Nat.mul 2 lo) k)) (Nat.mul (Nat.add k 1) wt)) _ _ w) _) _ = 0
        rw [hstop0]
        have hv0 : volA 0 (Nat.sub B (Nat.mul (Nat.add k 1) a)) (Nat.sub J (Nat.mul (Nat.add k 1) b)) w = 0 := by
          rw [volA_eq, volF_eq]; rfl
        rw [hv0]; simp
    have hcut : ∑ k ∈ range N, termB U seed B J lo hi a b wt c w k =
        ∑ k ∈ Ico 0 N', termB U seed B J lo hi a b wt c w k := by
      rw [← sum_range_add_sum_Ico _ hN'_le, sum_eq_zero htail0, Nat.add_zero, Nat.Ico_zero_eq_range]
    rw [hcut]
    have hc0 : sortedChain 0 [N'] := ⟨Nat.zero_le N', trivial⟩
    have hl0 : [N'] ≠ [] ∧ lastOr 0 [N'] = N' := ⟨List.cons_ne_nil _ _, rfl⟩
    have hc1 := addCand_chain N' (Nat.mul w (Nat.sub B a)) (Nat.mul w a) (Nat.sub (Nat.sub c wt) 1) stepS [N'] hc0 hl0
    have hc2 := addCand_chain N' (Nat.sub J b) b (Nat.sub B a) a _ hc1.1 hc1.2
    have hc3 := addCand_chain N' (Nat.mul w (Nat.sub J b)) (Nat.mul w b) (Nat.add (Nat.sub (Nat.sub c wt) 1) w) stepS _ hc2.1 hc2.2
    exact sumIntervals_ge U seed B J lo hi a b wt c w N' hJw
      ((Nat.mul_le_mul_right seed hN'_le).trans hU)
      ((Nat.mul_le_mul_right a hN'_le).trans hB)
      ((Nat.mul_le_mul_right b hN'_le).trans hJ)
      hSpos 0 _ hc3.1 hc3.2.2

theorem TFO1_imp_TFB (m B J U rows pole reserve jet slope weight seed lo hi : ℕ)
    (h : TFO1 m B J U rows pole reserve jet slope weight seed lo hi = true) :
    TFB m B J U rows pole reserve jet slope weight seed lo hi = true := by
  unfold TFO1 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hhi, hJw⟩, hlt⟩ | ⟨hhi, htfd⟩
  · have hJw' : J < Nat.sub 131071 hi := Nat.blt_eq.mp hJw
    have hcap := capL_bounds J U seed B jet slope
    have hsum := fastSumUB_ge U seed B J lo hi jet slope weight
      (Nat.sub (Nat.mul m 179604) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi)
      (capL (limF J U seed) B J jet slope) hJw' hcap.1 hcap.2.1 hcap.2.2
    have hlt' := Nat.blt_eq.mp hlt
    unfold TFB
    exact Nat.blt_eq.mpr (lt_of_le_of_lt (Nat.add_le_add_left hsum _) hlt')
  · rw [ZCover.TFD_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.blt_eq.mp hhi)] at htfd
    exact htfd

private theorem check_mono (t1 t2 : ℕ → ℕ → Bool) (last : ℕ)
    (h : ∀ lo hi, t1 lo hi = true → t2 lo hi = true)
    (ends : List ℕ) : ∀ first, Compact.check t1 last first ends = true →
      Compact.check t2 last first ends = true := by
  induction ends with
  | nil => intro first hc; exact hc
  | cons hi ends ih =>
    intro first hc
    simp only [Compact.check, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, h first hi hc.1.2⟩, ih (hi + 1) hc.2⟩

/-- **Drop-in O(1) Faulhaber replacement for `Compact.triangleCover` and `ZCover.triangleCover2`!** -/
theorem triangleCover {b : Request} {last first : ℕ} {ends : List ℕ}
    (h : fastCheck b last first ends = true) : Cover (Triangular b) last first ends := by
  apply Compact.triangleCover
  exact check_mono (triCheckO1 b) (Compact.triCheck b) last
    (fun lo hi hstep => TFO1_imp_TFB _ _ _ _ _ _ _ _ _ _ _ _ _ hstep) ends first h

theorem TFO1A_imp_TFBA (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ)
    (h : TFO1A A m B J U rows pole reserve jet slope weight seed lo hi = true) :
    Research6969.PhysicalWindowA.Fast.TFBA A m B J U rows pole reserve jet slope weight seed lo hi = true := by
  unfold TFO1A at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hhi, hJw⟩, hlt⟩ | ⟨hhi, htfd⟩
  · have hJw' : J < Nat.sub 131071 hi := Nat.blt_eq.mp hJw
    have hcap := capL_bounds J U seed B jet slope
    have hsum := fastSumUB_ge U seed B J lo hi jet slope weight
      (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi)
      (capL (limF J U seed) B J jet slope) hJw' hcap.1 hcap.2.1 hcap.2.2
    have hlt' := Nat.blt_eq.mp hlt
    unfold Research6969.PhysicalWindowA.Fast.TFBA
    exact Nat.blt_eq.mpr (lt_of_le_of_lt (Nat.add_le_add_left hsum _) hlt')
  · rw [TFDA_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.blt_eq.mp hhi)] at htfd
    exact htfd

/-- Agreement-generic O(1) replacement for `PhysicalWindowA.Compact.triangleCover`. -/
theorem triangleCoverA {A : ℕ} {b : Request} {last first : ℕ} {ends : List ℕ}
    (h : fastCheckA A b last first ends = true) :
    Cover (Research6969.PhysicalWindowA.Triangular A b) last first ends := by
  apply Research6969.PhysicalWindowA.Compact.triangleCover
  exact check_mono (triCheckO1A A b) (Research6969.PhysicalWindowA.Compact.triCheck A b) last
    (fun lo hi hstep => TFO1A_imp_TFBA _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep) ends first h

end Soundness

end Opt6972FastCover
