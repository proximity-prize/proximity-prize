import ProximityPrize.SubmissionLower.LegacyPart217
import ProximityPrize.SubmissionLower.LegacyPart219
import ProximityPrize.SubmissionLower.LegacyPart242
import ProximityPrize.SubmissionLower.LegacyPart243
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
namespace Research6969.SummitRows
open Finset K1_14
open Research6966.HelperWindowPrefix (volume volume_eq_shapeSum)
open Research6966.FarSourceArithmetic (fastLayer)
set_option maxHeartbeats 1000000

/-- A full row contains one point for each second coordinate up to the smaller cap. -/
private theorem size (B J : ℕ) (fit : J ≤ B) :
    2 * (∑ q ∈ range (B+1), (min q J + 1)) =
      (J+1) * (2*(B+1)-J) := by
  induction B, fit using Nat.le_induction with
  | base =>
    rw [show 2*(J+1)-J = J+2 by omega]
    have h : (∑ q ∈ range (J+1), (min q J+1)) = ∑ q ∈ range (J+1), (q+1) := by
      apply sum_congr rfl
      intro q hq
      rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hq))]
    rw [h]
    clear h
    induction J with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      ring
  | succ b hb ih =>
    rw [sum_range_succ, min_eq_right (by omega : J ≤ b+1), Nat.mul_add, ih,
      show 2*(b+1+1)-J = (2*(b+1)-J)+2 by omega]
    ring

theorem shift (B J w t h : ℕ) (fit : J ≤ B) (narrow : J < w) (full : w*B ≤ t) :
    volume (t+2*h) B J w = volume t B J w + h * ((J+1) * (2*(B+1)-J)) := by
  let s : Shape := ⟨0,B,J,0⟩
  rw [volume_eq_shapeSum s (t+2*h) w narrow, volume_eq_shapeSum s t w narrow, ← size B J fit]
  unfold shapeSum
  dsimp only [s]
  rw [← mul_assoc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have paid := (Nat.mul_le_mul_left w (Nat.le_of_lt_succ (mem_range.mp hq))).trans full
  rw [show h*2*(min q J+1) = ∑ _j ∈ range (min q J+1), (2*h) by
    simp only [sum_const, card_range, smul_eq_mul]; ring, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  omega

private theorem slots_twice (U x : ℕ) (hx : x ≤ U) :
    2*slots U x = (U-x+1)*(U-x+2) := by
  unfold slots triangle
  rw [ite_eq_left hx]
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd (U-x+1) with he|ho
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by
      rw [Nat.even_iff, show U-x+2 = U-x+1+1 by omega]
      have := Nat.odd_iff.mp ho
      omega)) _

/-- Every row from 1 through K fits, and the volume is full throughout that prefix. -/
def Ready (s : Shape) (A h r c v K : ℕ) : Prop :=
  let w := 131071-h
  K ≤ s.J ∧ K*v ≤ s.U ∧ s.J+K*c ≤ s.B ∧ s.J < w ∧
    w*s.B + 2*h*r ≤ s.m*A ∧ (2*h ≤ w*c ∨ w*s.B + 2*h*(r+K) ≤ s.m*A)

instance (s : Shape) (A h r c v K : ℕ) : Decidable (Ready s A h r c v K) := by
  unfold Ready
  dsimp only
  infer_instance

private theorem paid (s : Shape) (A h r c v K j : ℕ)
    (ok : Ready s A h r c v K) (hj : j ≤ K) :
    let w := 131071-h
    w*(s.B-j*c-j)+(w-1)*j+2*h*(r+j) ≤ s.m*A := by
  let w := 131071-h
  obtain ⟨k,_,b,narrow,base,upper⟩ := ok
  change w*s.B + 2*h*r ≤ s.m*A at base
  have room := (Nat.mul_le_mul_right c hj)
  have fit : s.B-j*c-j+j+j*c = s.B := by omega
  have eq : w*(s.B-j*c-j)+w*j+w*c*j = w*s.B := by
    conv => rhs; rw [← fit]
    ring
  have dec := Nat.mul_le_mul_right j (Nat.sub_le w 1)
  have pay : 2*h*(r+j) ≤ 2*h*r + w*c*j ∨ w*s.B+2*h*(r+j) ≤ s.m*A := by
    rcases upper with small|endpt
    · left
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right j small) _
    · right
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hj r)) _).trans endpt
  dsimp only
  change w*(s.B-j*c-j)+(w-1)*j+2*h*(r+j) ≤ _
  omega

theorem pair (s : Shape) (A h r c v K i : ℕ) (ok : Ready s A h r c v K) (hi : i < K) :
    let j := i+1
    let b := s.B-j*c-j
    let t := s.J-j
    2*fastLayer s A h r 1 c v 1 i = 2*fastLayer s A h r 1 c v 0 j +
      h*((s.U-j*v+1)*(s.U-j*v+2)*(t+1)*(2*(b+1)-t)) := by
  let w := 131071-h
  let j := i+1
  have enough : w*(s.B-j*c-j)+(w-1)*j+2*h*(r+j) ≤ s.m*A :=
    paid s A h r c v K j ok hi
  obtain ⟨k,u,b,narrow,_,_⟩ := ok
  have hv : j*v ≤ s.U := (Nat.mul_le_mul_right v hi).trans u
  have hc : j*c ≤ K*c := Nat.mul_le_mul_right c hi
  have hj : j ≤ s.J := Nat.le_trans hi k
  have arm : j ≤ s.J ∧ j*c+j ≤ s.B := ⟨hj,by omega⟩
  let stop := s.m*A-2*h*(r+j)-(w-1)*j
  have live : w*(s.B-j*c-j) ≤ stop := by unfold stop; omega
  have inc : s.m*A-2*h*(r+i)-(w-1)*j = stop+2*h := by
    have e : 2*h*(r+j) = 2*h*(r+i)+2*h := by unfold j; ring
    unfold stop
    omega
  have jump := shift (s.B-j*c-j) (s.J-j) w stop h (by omega) (by unfold w; omega) live
  simp only [fastLayer, Nat.mul_one, Nat.add_zero]
  rw [ite_eq_left arm, ite_eq_left arm, inc, jump]
  rw [Nat.mul_add (slots _ _) _ _, Nat.mul_add 2 _ _, ← Nat.mul_assoc 2 (slots _ _) (h*_),
    slots_twice _ _ hv]
  ring
end Research6969.SummitRows
end

section
set_option autoImplicit false
namespace Research6969.SummitRows
open Finset
set_option maxHeartbeats 1200000

/- The factor 60 clears all the denominators in the four power sums. -/
private def plusPart (n a b c d e : ℕ) :=
    60*a*n + 30*b*n^2 + c*(20*n^3+10*n) + d*(15*n^4+15*n^2) + e*(12*n^5+20*n^3)
private def minusPart (n b c d e : ℕ) :=
    30*b*n + 30*c*n^2 + 30*d*n^3 + e*(30*n^4+2*n)

private theorem powers (n a b c d e : ℕ) :
    60*(∑ i ∈ range n, (a+b*i+c*i^2+d*i^3+e*i^4)) + minusPart n b c d e =
      plusPart n a b c d e := by
  induction n with
  | zero => simp [plusPart, minusPart]
  | succ n ih =>
    have step : plusPart (n+1) a b c d e + minusPart n b c d e =
        plusPart n a b c d e + 60*(a+b*n+c*n^2+d*n^3+e*n^4) + minusPart (n+1) b c d e := by
      unfold plusPart minusPart
      ring
    rw [sum_range_succ, Nat.mul_add]
    omega

/-- Sum of a product of four affine factors on the initial segment of length n. -/
def quartic (n x v y z w : ℕ) :=
  let a := x*(x+1)
  let b := x*v+(x+1)*v
  let c := v*v
  let d := y*z
  let e := z+y*w
  let A := a*d
  let B := a*e+b*d
  let C := a*w+b*e+c*d
  let D := b*w+c*e
  let E := c*w
  (plusPart n A B C D E - minusPart n B C D E)/60

theorem quartic_eq (n x v y z w : ℕ) :
    quartic n x v y z w =
      ∑ i ∈ range n, (x+v*i)*(x+1+v*i)*(y+i)*(z+w*i) := by
  unfold quartic
  dsimp only
  rw [← powers, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 60)]
  apply sum_congr rfl
  intro i _
  ring
end Research6969.SummitRows
end

section
set_option autoImplicit false
namespace Research6969.SummitRows
open Finset K1_14
open Research6966.HelperWindowGrouping (sumCount sumCount_eq)
open Research6966.FarSourceArithmetic (fastPhase fastLayer)
set_option maxHeartbeats 1200000

def premium (s : Shape) (K c v : ℕ) : ℕ :=
  quartic K (s.U-K*v+1) v (s.J-K+1) (2*(s.B-K*c-K+1)-(s.J-K)) (2*c+1)

private theorem prefix_eq (s : Shape) (A h r c v K : ℕ) (ok : Ready s A h r c v K) :
    2*(∑ i ∈ range K, fastLayer s A h r 1 c v 1 i) =
      2*(∑ i ∈ range K, fastLayer s A h r 1 c v 0 (i+1)) + h*premium s K c v := by
  rw [premium, quartic_eq, ← sum_range_reflect (fun i =>
    (s.U-K*v+1+v*i)*(s.U-K*v+1+1+v*i)*(s.J-K+1+i)*
      (2*(s.B-K*c-K+1)-(s.J-K)+(2*c+1)*i)) K,
      mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [pair _ _ _ _ _ _ _ _ ok hi']
  let k := K-1-i
  have hki : i+1+k=K := by unfold k; omega
  have hv : (i+1)*v + v*k = K*v := by rw [Nat.mul_comm v k, ← Nat.add_mul, hki]
  have hc : (i+1)*c + c*k = K*c := by rw [Nat.mul_comm c k, ← Nat.add_mul, hki]
  obtain ⟨le,room,b,_,_,_⟩ := ok
  have hu : s.U-(i+1)*v = s.U-K*v+v*k := by omega
  have hj : s.J-(i+1) = s.J-K+k := by omega
  have hb : 2*(s.B-(i+1)*c-(i+1)+1)-(s.J-(i+1)) =
      2*(s.B-K*c-K+1)-(s.J-K)+(2*c+1)*k := by
    rw [Nat.add_mul (2*c) 1 k, Nat.one_mul, Nat.mul_assoc 2 c k]
    omega
  rw [hb, hu, hj]
  unfold k
  ring

/-- The suffix can still contain incomplete rows. Evaluate just that part directly. -/
def difference (s : Shape) (A h r c v K : ℕ) : ℕ :=
  let left := fastLayer s A h r 1 c v 0 0 +
      sumCount (fun i => fastLayer s A h r 1 c v 0 (K+i+1)) (s.J-K)
  let right := sumCount (fun i => fastLayer s A h r 1 c v 1 (K+i)) (s.J-K)
  (2*left - (2*right + h*premium s K c v))/2

private theorem split (K J : ℕ) (le : K ≤ J) (f : ℕ → ℕ) :
    ∑ i ∈ range J, f i = (∑ i ∈ range K, f i) + ∑ i ∈ range (J-K), f (K+i) := by
  rw [← sum_range_add, Nat.add_sub_of_le le]

theorem difference_eq (s : Shape) (A h r c v K : ℕ) (ok : Ready s A h r c v K) :
    fastPhase s A h r 1 c v 0 - fastPhase s A h r 1 c v 1 =
      difference s A h r c v K := by
  have last : fastLayer s A h r 1 c v 1 s.J = 0 := by simp [fastLayer]
  have pre := prefix_eq s A h r c v K ok
  have le : K ≤ s.J := ok.1
  simp only [fastPhase, Nat.div_one, difference, sumCount_eq]
  rw [sum_range_succ', sum_range_succ (fastLayer s A h r 1 c v 1), last,
      split K s.J le (fun i => fastLayer s A h r 1 c v 0 (i+1)),
      split K s.J le (fastLayer s A h r 1 c v 1)]
  omega
end Research6969.SummitRows
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- RangeBanks71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
namespace KSummit
open KShort
open Lower6960
def widths (rect : Fin 4) (i : Fin 17) : ℕ :=
  (([
    [18082, 21878, 22052, 22005, 26405, 38140, 45297, 86823, 82331, 137347, 182157, 386966, 482066, 122914, 155525, 189411, 70794],
    [14891, 18009, 18133, 18075, 21656, 31182, 37125, 71099, 67921, 112387, 149169, 317321, 396838, 101137, 127974, 155963, 58313],
    [10046, 11984, 12251, 12599, 14072, 18091, 22170, 30485, 32169, 44348, 45665, 62613, 103131, 64417, 81671, 164895, 49756],
    [9739, 11422, 11566, 10799, 12709, 15652, 19603, 25989, 24202, 30057, 37560, 55404, 63569, 61762, 76156, 89164, 45779]] : List (List ℕ)).getD rect.val []).getD i.val 0
/- Each list has 17 entries, one for every permissible stage. The default
entry is itself a certified row, so the rank lemma is total even without
a proof about the length of either list. -/
inductive Choice
  | r0
  | r1
  | r2
  | r3
  | r4
  | r5
  | r6
  | r7
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
  | r16
  | r17
  | r18
  | r19
  | r20
  | r21
  | r22
  | r23
  | r24
  | r25
  | r26
  | r27
  | r28
  | r29
  | r30
  | r31
  | r32
  | r33
def pick (rect : Fin 4) (i : Fin 17) : Choice :=
  let v : List Choice := if rect.val = 2 then
    [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .r16]
  else
    [.r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31, .r32, .r33]
  v.getD i.val .r0
def choose (r : Choice) (rect : Fin 4) (i : Fin 17) (w : ℕ) : P1_7.Bank :=
  match r with
  | .r0 => Row0.bank w
  | .r1 => Row1.bank w
  | .r2 => Row2.bank w
  | .r3 => Row3.bank w
  | .r4 => Row4.bank w
  | .r5 => Row5.bank w
  | .r6 => Row6.bank w
  | .r7 => Row7.bank w
  | .r8 => Row8.bank w
  | .r9 => Row9.bank w
  | .r10 => Row10.bank w
  | .r11 => Row11.bank w
  | .r12 => Row12.bank w
  | .r13 => Row13.bank w
  | .r14 => Row14.bank w
  | .r15 => Row15.bank w
  | .r16 => Row16.bank w
  | .r17 => Row17.bank w
  | .r18 => Row18.bank w
  | .r19 => Row19.bank w
  | .r20 => Row20.bank w
  | .r21 => Row21.bank w
  | .r22 => Row22.bank w
  | .r23 => Row23.bank w
  | .r24 => Row24.bank w
  | .r25 => Row25.bank w
  | .r26 => Row26.bank w
  | .r27 => Row27.bank w
  | .r28 => Row28.bank w
  | .r29 => Row29.bank w
  | .r30 => Row30.bank w
  | .r31 => Row31.bank w
  | .r32 => Row32.bank w
  | .r33 => Row33.bank w
def bank (rect : Fin 4) (i : Fin 17) : P1_7.Bank :=
  choose (pick rect i) rect i (widths rect i)
def reserve (i : Fin 17) := ([0, 1, 1, 1, 2, 4, 6, 10, 9, 12, 16, 25, 29, 26, 34, 42, 1] : List ℕ).getD i.val 0
def freeReserve (i : Fin 17) := ([0, 1, 2, 7, 4, 6, 10, 16, 13, 13, 26, 21, 32, 64, 109, 10, 109] : List ℕ).getD i.val 0
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row100
def bank (w : ℕ) : P1_7.Bank := ⟨⟨65,90,20,w⟩,8982364160,2008779⟩
private theorem b0 : blockEstimate 90 20 20 110 = 2008779 := by decide +kernel
private theorem receipt : momentEstimate 90 20 = 2008779 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=65) (B:=90) (J:=20) (N:=8982364160) (M:=2008779)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row100
namespace Row101
def bank (w : ℕ) : P1_7.Bank := ⟨⟨76,106,24,w⟩,14483456000,3866923⟩
private theorem b0 : blockEstimate 106 24 24 130 = 3866923 := by decide +kernel
private theorem receipt : momentEstimate 106 24 = 3866923 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=76) (B:=106) (J:=24) (N:=14483456000) (M:=3866923)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row101
namespace Row102
def bank (w : ℕ) : P1_7.Bank := ⟨⟨90,125,28,w⟩,23574347776,7333362⟩
private theorem b0 : blockEstimate 125 28 28 153 = 7333362 := by decide +kernel
private theorem receipt : momentEstimate 125 28 = 7333362 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=90) (B:=125) (J:=28) (N:=23574347776) (M:=7333362)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row102
namespace Row104
def bank (w : ℕ) : P1_7.Bank := ⟨⟨108,150,34,w⟩,40746352640,15177896⟩
private theorem b0 : blockEstimate 150 34 34 184 = 15177896 := by decide +kernel
private theorem receipt : momentEstimate 150 34 = 15177896 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=108) (B:=150) (J:=34) (N:=40746352640) (M:=15177896)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row104
namespace Row105
def bank (w : ℕ) : P1_7.Bank := ⟨⟨125,174,39,w⟩,62400757760,27047773⟩
private theorem b0 : blockEstimate 174 39 39 213 = 27047773 := by decide +kernel
private theorem receipt : momentEstimate 174 39 = 27047773 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=125) (B:=174) (J:=39) (N:=62400757760) (M:=27047773)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row105
namespace Row107
def bank (w : ℕ) : P1_7.Bank := ⟨⟨180,250,57,w⟩,186291322880,115121986⟩
private theorem b0 : blockEstimate 250 57 57 153 = 64867200 := by decide +kernel
private theorem b1 : blockEstimate 250 57 210 154 = 50254786 := by decide +kernel
private theorem b2 : blockEstimate 250 57 57 307 = 115121986 := block_append b0 b1 rfl rfl rfl
private theorem receipt : momentEstimate 250 57 = 115121986 := b2
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=180) (B:=250) (J:=57) (N:=186291322880) (M:=115121986)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row107
def freeWidth (i : Fin 17) : ℕ := ([770, 857, 905, 1622, 1117, 1340, 1843, 3523, 1879, 2264, 5700, 2511, 4386, 50934, 271272, 2956, 13183] : List ℕ).getD i.val 0
/- Only the shape parameters used by freeBank enter the rank calculation.
The last coordinate is supplied by freeWidth at the point of use. -/
namespace LocalFree3
def bank (w : ℕ) : P1_7.Bank := ⟨⟨124,172,38,w⟩,60131901440,25559185⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=124) (B:=172) (J:=38) (N:=60131901440) (M:=25559185)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 172 38 _ (by decide +kernel))
end LocalFree3
namespace LocalFree6
def bank (w : ℕ) : P1_7.Bank := ⟨⟨158,219,48,w⟩,122606059520,66089082⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=158) (B:=219) (J:=48) (N:=122606059520) (M:=66089082)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 219 48 _ (by decide +kernel))
end LocalFree6
namespace LocalFree8
def bank (w : ℕ) : P1_7.Bank := ⟨⟨214,297,67,w⟩,309161623552,226287616⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=214) (B:=297) (J:=67) (N:=309161623552) (M:=226287616)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 297 67 _ (by decide +kernel))
end LocalFree8
namespace LocalFree9
def bank (w : ℕ) : P1_7.Bank := ⟨⟨178,247,55,w⟩,176946151424,107778015⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=178) (B:=247) (J:=55) (N:=176946151424) (M:=107778015)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 247 55 _ (by decide +kernel))
end LocalFree9
namespace LocalFree10
def bank (w : ℕ) : P1_7.Bank := ⟨⟨250,347,78,w⟩,490108092416,418829988⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=250) (B:=347) (J:=78) (N:=490108092416) (M:=418829988)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 347 78 _ (by decide +kernel))
end LocalFree10
namespace LocalFree11
def bank (w : ℕ) : P1_7.Bank := ⟨⟨378,524,119,w⟩,1694923489280,2177690453⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=378) (B:=524) (J:=119) (N:=1694923489280) (M:=2177690453)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 524 119 _ (by decide +kernel))
end LocalFree11
namespace LocalFree12
def bank (w : ℕ) : P1_7.Bank := ⟨⟨345,478,108,w⟩,1284701945856,1504282153⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=345) (B:=478) (J:=108) (N:=1284701945856) (M:=1504282153)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 478 108 _ (by decide +kernel))
end LocalFree12
namespace LocalFree13
def bank (w : ℕ) : P1_7.Bank := ⟨⟨470,651,148,w⟩,3250957582336,5176394869⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=470) (B:=651) (J:=148) (N:=3250957582336) (M:=5176394869)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 651 148 _ (by decide +kernel))
end LocalFree13
namespace LocalFree14
def bank (w : ℕ) : P1_7.Bank := ⟨⟨749,1038,236,w⟩,13115102855168,33302514887⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=749) (B:=1038) (J:=236) (N:=13115102855168) (M:=33302514887)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 1038 236 _ (by decide +kernel))
end LocalFree14
namespace LocalFree15
def bank (w : ℕ) : P1_7.Bank := ⟨⟨722,1000,227,w⟩,11730838618112,28660654832⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=722) (B:=1000) (J:=227) (N:=11730838618112) (M:=28660654832)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 1000 227 _ (by decide +kernel))
end LocalFree15
namespace LocalFree16
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1011,1401,318,w⟩,32159926059008,110150758881⟩
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1011) (B:=1401) (J:=318) (N:=32159926059008) (M:=110150758881)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide)
    (MiscMom.moment_of_fast 1401 318 _ (by decide +kernel))
end LocalFree16
def freeBank (i : Fin 17) : P1_7.Bank :=
  let w := freeWidth i
  match i.val with
  | 0 => Row100.bank w
  | 1 => Row101.bank w
  | 2 => Row102.bank w
  | 4 => Row104.bank w
  | 5 => Row105.bank w
  | 7 => Row107.bank w
  | 3 => LocalFree3.bank w
  | 6 => LocalFree6.bank w
  | 8 => LocalFree8.bank w
  | 9 => LocalFree9.bank w
  | 10 => LocalFree10.bank w
  | 11 => LocalFree11.bank w
  | 12 => LocalFree12.bank w
  | 13 => LocalFree13.bank w
  | 14 => LocalFree14.bank w
  | 15 => LocalFree15.bank w
  | _ => LocalFree16.bank w
def free (i : Fin 17) : Research6966.FarSourceArithmetic.Request :=
  ⟨freeBank i, freeReserve i, (freeBank i).shape.J+1, 0, 0⟩
theorem freeRank (i : Fin 17) : P3_7_1.BankOK (freeBank i) := by
  fin_cases i
  · exact Row100.rank (freeWidth 0)
  · exact Row101.rank (freeWidth 1)
  · exact Row102.rank (freeWidth 2)
  · exact LocalFree3.rank (freeWidth 3)
  · exact Row104.rank (freeWidth 4)
  · exact Row105.rank (freeWidth 5)
  · exact LocalFree6.rank (freeWidth 6)
  · exact Row107.rank (freeWidth 7)
  · exact LocalFree8.rank (freeWidth 8)
  · exact LocalFree9.rank (freeWidth 9)
  · exact LocalFree10.rank (freeWidth 10)
  · exact LocalFree11.rank (freeWidth 11)
  · exact LocalFree12.rank (freeWidth 12)
  · exact LocalFree13.rank (freeWidth 13)
  · exact LocalFree14.rank (freeWidth 14)
  · exact LocalFree15.rank (freeWidth 15)
  · exact LocalFree16.rank (freeWidth 16)
def odeExcess (rect : Fin 4) : ℕ := if rect.val = 2 then 0 else if rect.val = 3 then 2 else 1
def odeSeed (rect : Fin 4) : ℕ := if rect.val = 2 then 20 else if rect.val = 1 then 5 else 1
def odeJetCap (rect : Fin 4) : ℕ := if rect.val = 2 then 1 else if rect.val = 3 then 7 else 2
def odeSeedCap (rect : Fin 4) : ℕ := if rect.val = 2 then 85 else if rect.val = 0 then 4 else 78
def rescue (rect : Fin 4) (i : Fin 17) : Research6966.FarSourceArithmetic.Request :=
  ⟨bank rect i, reserve i, 1, odeExcess rect, odeSeed rect⟩
theorem rank (rect : Fin 4) (i : Fin 17) : P3_7_1.BankOK (bank rect i) := by
  unfold bank
  generalize pick rect i = x
  cases x with
  | r0 => exact Row0.rank (widths rect i)
  | r1 => exact Row1.rank (widths rect i)
  | r2 => exact Row2.rank (widths rect i)
  | r3 => exact Row3.rank (widths rect i)
  | r4 => exact Row4.rank (widths rect i)
  | r5 => exact Row5.rank (widths rect i)
  | r6 => exact Row6.rank (widths rect i)
  | r7 => exact Row7.rank (widths rect i)
  | r8 => exact Row8.rank (widths rect i)
  | r9 => exact Row9.rank (widths rect i)
  | r10 => exact Row10.rank (widths rect i)
  | r11 => exact Row11.rank (widths rect i)
  | r12 => exact Row12.rank (widths rect i)
  | r13 => exact Row13.rank (widths rect i)
  | r14 => exact Row14.rank (widths rect i)
  | r15 => exact Row15.rank (widths rect i)
  | r16 => exact Row16.rank (widths rect i)
  | r17 => exact Row17.rank (widths rect i)
  | r18 => exact Row18.rank (widths rect i)
  | r19 => exact Row19.rank (widths rect i)
  | r20 => exact Row20.rank (widths rect i)
  | r21 => exact Row21.rank (widths rect i)
  | r22 => exact Row22.rank (widths rect i)
  | r23 => exact Row23.rank (widths rect i)
  | r24 => exact Row24.rank (widths rect i)
  | r25 => exact Row25.rank (widths rect i)
  | r26 => exact Row26.rank (widths rect i)
  | r27 => exact Row27.rank (widths rect i)
  | r28 => exact Row28.rank (widths rect i)
  | r29 => exact Row29.rank (widths rect i)
  | r30 => exact Row30.rank (widths rect i)
  | r31 => exact Row31.rank (widths rect i)
  | r32 => exact Row32.rank (widths rect i)
  | r33 => exact Row33.rank (widths rect i)
end KSummit
end
section Z7000FarBanks0
set_option autoImplicit true
namespace Research6969.FarSummitProfileArithmetic
open Research6966.FarSourceArithmetic (Request fastPhase fastPhase_eq)
open Lower6960.HelperSource (WidthGuard gain surplus gain_eq_compressed)
abbrev agreement : ℕ := 178373
abbrev firstHeight : ℕ := 5412
abbrev heightCap : ℕ := 11304
def value (q:Request) (h:ℕ) : ℤ :=
  (fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 0-
    fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 1:ℕ) -
    (P1_7.debit h q.bank:ℤ)
theorem value_eq (q:Request) (h:ℕ) (pos:0<q.slope) (narrow:q.bank.shape.J<131071-h) :
    value q h=surplus q.bank agreement h q.reserve q.slope q.excess q.seed := by
  unfold value surplus
  rw [gain_eq_compressed _ _ _ _ _ _ _ pos,fastPhase_eq _ _ _ _ _ _ _ _ narrow,fastPhase_eq _ _ _ _ _ _ _ _ narrow]
structure Checked (q:Request) : Prop where
  rank : P3_7_1.BankOK q.bank
  width : WidthGuard q.bank agreement firstHeight q.reserve
  reserve_fit : 2*q.reserve≤q.bank.shape.B
  positive_slope : 0<q.slope
  narrow : q.bank.shape.J<131071-(firstHeight+1)
  positive : 0<value q firstHeight
  increases : value q firstHeight≤value q (firstHeight+1)
theorem Checked.gain_all {q:Request} (cert:Checked q) {h:ℕ} (lo:firstHeight≤h) (hi:h≤heightCap) :
    WidthGuard q.bank agreement h q.reserve ∧
    P1_7.debit h q.bank<gain q.bank.shape agreement h q.reserve q.slope q.excess q.seed := by
  have earlier:=cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ firstHeight) _)
  have pos:=cert.positive
  have next:=cert.increases
  rw [value_eq _ _ cert.positive_slope earlier] at pos
  rw [value_eq _ _ cert.positive_slope earlier,value_eq _ _ cert.positive_slope cert.narrow] at next
  exact ⟨Lower6960.HelperSource.width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width,
         Lower6960.HelperSource.surplus_positive _ _ _ _ _ _ _ _ lo (hi.trans (by decide)) pos next⟩
theorem Checked.window {q:Request} (cert:Checked q) {h:ℕ} (lo:firstHeight≤h) (hi:h≤heightCap) :
    WidthGuard q.bank agreement h q.reserve := (cert.gain_all lo hi).1
theorem Checked.gain {q:Request} (cert:Checked q) {h:ℕ} (lo:firstHeight≤h) (hi:h≤heightCap) :
    P1_7.debit h q.bank<Lower6960.HelperSource.gain q.bank.shape agreement h q.reserve q.slope q.excess q.seed :=
  (cert.gain_all lo hi).2
end Research6969.FarSummitProfileArithmetic
end Z7000FarBanks0
end

section
set_option autoImplicit false
namespace Research6969.FarSummitProfileArithmetic
open Research6966.FarSourceArithmetic (Request)
open Lower6960.HelperSource (WidthGuard)
open Research6969.SummitRows (Ready difference difference_eq)

def reduced (q : Request) (h K : ℕ) : ℤ :=
  (difference q.bank.shape agreement h q.reserve q.excess q.seed K : ℤ) -
    (P1_7.debit h q.bank : ℤ)

private theorem reduced_eq (q : Request) (h K : ℕ) (slope : q.slope = 1)
    (fit : Ready q.bank.shape agreement h q.reserve q.excess q.seed K) :
    value q h = reduced q h K := by
  unfold reduced value
  rw [slope, difference_eq _ _ _ _ _ _ K fit]

/-- Both evaluations use the same full prefix. The exact first value certifies
    positivity and gives the comparison point for the second evaluation. -/
theorem Checked.of_rows {q : Request} (K : ℕ) (s : ℤ)
    (rank : P3_7_1.BankOK q.bank)
    (width : WidthGuard q.bank agreement firstHeight q.reserve)
    (fit : 2*q.reserve ≤ q.bank.shape.B) (slope : q.slope = 1)
    (lo : Ready q.bank.shape agreement firstHeight q.reserve q.excess q.seed K)
    (hi : Ready q.bank.shape agreement (firstHeight+1) q.reserve q.excess q.seed K)
    (pos : 0 < s) (start : reduced q firstHeight K = s)
    (step : s ≤ reduced q (firstHeight+1) K) : Checked q := by
  have e := (reduced_eq q _ K slope lo).trans start
  exact ⟨rank, width, fit, slope.symm ▸ Nat.one_pos, hi.2.2.2.1, pos.trans_eq e.symm,
    e.trans_le (step.trans_eq (reduced_eq q _ K slope hi).symm)⟩
end Research6969.FarSummitProfileArithmetic
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z7000FarBanks1
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Research6969.FarSummitSources
open FarSummitProfileArithmetic (value Checked)
open Research6966.FarSourceData (helper)
open KSummit (free)
open KSummit (rescue)
open Lower6960
theorem free0 : Checked (free 0) := by
  refine ⟨KSummit.freeRank 0, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free1 : Checked (free 1) := by
  refine ⟨KSummit.freeRank 1, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free2 : Checked (free 2) := by
  refine ⟨KSummit.freeRank 2, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free3 : Checked (free 3) := by
  refine ⟨KSummit.freeRank 3, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free4 : Checked (free 4) := by
  refine ⟨KSummit.freeRank 4, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free5 : Checked (free 5) := by
  refine ⟨KSummit.freeRank 5, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free6 : Checked (free 6) := by
  refine ⟨KSummit.freeRank 6, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free7 : Checked (free 7) := by
  refine ⟨KSummit.freeRank 7, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free8 : Checked (free 8) := by
  refine ⟨KSummit.freeRank 8, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free9 : Checked (free 9) := by
  refine ⟨KSummit.freeRank 9, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free10 : Checked (free 10) := by
  refine ⟨KSummit.freeRank 10, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free11 : Checked (free 11) := by
  refine ⟨KSummit.freeRank 11, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free12 : Checked (free 12) := by
  refine ⟨KSummit.freeRank 12, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free13 : Checked (free 13) := by
  refine ⟨KSummit.freeRank 13, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free14 : Checked (free 14) := by
  refine ⟨KSummit.freeRank 14, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free15 : Checked (free 15) := by
  refine ⟨KSummit.freeRank 15, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem free16 : Checked (free 16) := by
  refine ⟨KSummit.freeRank 16, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem helper_twoSlopes : Checked (helper .twoSlopes) := by
  refine ⟨Lower6960.HelperSource.helper_bank_checked, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem helper_seedBoundary : Checked (helper .seedBoundary) := by
  refine ⟨Lower6960.HelperSource.helper_bank_checked, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem helper_mixedBoundary : Checked (helper .mixedBoundary) := by
  refine ⟨Lower6960.HelperSource.helper_bank_checked, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
theorem helper_jetBoundary : Checked (helper .jetBoundary) := by
  refine ⟨Lower6960.HelperSource.helper_bank_checked, (by unfold Lower6960.HelperSource.WidthGuard; decide),
    (by decide), (by decide), (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
end Research6969.FarSummitSources
end Z7000FarBanks1
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z7000FarBanks1
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Research6969.FarSummitSources
open FarSummitProfileArithmetic (value Checked)
open Research6966.FarSourceData (helper)
open KSummit (free)
open KSummit (rescue)
open Lower6960
theorem rescue0_0 : Checked (rescue 0 0) := by
  refine Checked.of_rows (q := rescue 0 0) 132 3695007040326162 (KSummit.rank 0 0)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_1 : Checked (rescue 0 1) := by
  refine Checked.of_rows (q := rescue 0 1) 150 7311794801894484 (KSummit.rank 0 1)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_2 : Checked (rescue 0 2) := by
  refine Checked.of_rows (q := rescue 0 2) 154 7812799402210005 (KSummit.rank 0 2)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_3 : Checked (rescue 0 3) := by
  refine Checked.of_rows (q := rescue 0 3) 135 5632841703283484 (KSummit.rank 0 3)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_4 : Checked (rescue 0 4) := by
  refine Checked.of_rows (q := rescue 0 4) 158 11579862382742664 (KSummit.rank 0 4)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_5 : Checked (rescue 0 5) := by
  refine Checked.of_rows (q := rescue 0 5) 175 29993406766844928 (KSummit.rank 0 5)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_6 : Checked (rescue 0 6) := by
  refine Checked.of_rows (q := rescue 0 6) 224 78789299592948681 (KSummit.rank 0 6)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_7 : Checked (rescue 0 7) := by
  refine Checked.of_rows (q := rescue 0 7) 241 349164491262990524 (KSummit.rank 0 7)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_8 : Checked (rescue 0 8) := by
  refine Checked.of_rows (q := rescue 0 8) 210 245828196609579354 (KSummit.rank 0 8)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_9 : Checked (rescue 0 9) := by
  refine Checked.of_rows (q := rescue 0 9) 251 963650136900130536 (KSummit.rank 0 9)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_10 : Checked (rescue 0 10) := by
  refine Checked.of_rows (q := rescue 0 10) 307 2849560641464939006 (KSummit.rank 0 10)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_11 : Checked (rescue 0 11) := by
  refine Checked.of_rows (q := rescue 0 11) 415 28935481375307023968 (KSummit.rank 0 11)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_12 : Checked (rescue 0 12) := by
  refine Checked.of_rows (q := rescue 0 12) 456 61798925992641147132 (KSummit.rank 0 12)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_13 : Checked (rescue 0 13) := by
  refine Checked.of_rows (q := rescue 0 13) 785 16925159063458153206 (KSummit.rank 0 13)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_14 : Checked (rescue 0 14) := by
  refine Checked.of_rows (q := rescue 0 14) 943 45352098214613093736 (KSummit.rank 0 14)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_15 : Checked (rescue 0 15) := by
  refine Checked.of_rows (q := rescue 0 15) 1058 94638975899576731464 (KSummit.rank 0 15)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue0_16 : Checked (rescue 0 16) := by
  refine Checked.of_rows (q := rescue 0 16) 821 6235702374489449532 (KSummit.rank 0 16)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_0 : Checked (rescue 1 0) := by
  refine Checked.of_rows (q := rescue 1 0) 132 2506689564998106 (KSummit.rank 1 0)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_1 : Checked (rescue 1 1) := by
  refine Checked.of_rows (q := rescue 1 1) 150 4945876613352965 (KSummit.rank 1 1)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_2 : Checked (rescue 1 2) := by
  refine Checked.of_rows (q := rescue 1 2) 154 5293466572672911 (KSummit.rank 1 2)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_3 : Checked (rescue 1 3) := by
  refine Checked.of_rows (q := rescue 1 3) 135 3782730268546808 (KSummit.rank 1 3)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_4 : Checked (rescue 1 4) := by
  refine Checked.of_rows (q := rescue 1 4) 158 7793853621376824 (KSummit.rank 1 4)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_5 : Checked (rescue 1 5) := by
  refine Checked.of_rows (q := rescue 1 5) 175 20078841549682784 (KSummit.rank 1 5)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_6 : Checked (rescue 1 6) := by
  refine Checked.of_rows (q := rescue 1 6) 224 53059449829147527 (KSummit.rank 1 6)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_7 : Checked (rescue 1 7) := by
  refine Checked.of_rows (q := rescue 1 7) 241 234367618552253010 (KSummit.rank 1 7)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_8 : Checked (rescue 1 8) := by
  refine Checked.of_rows (q := rescue 1 8) 210 167341181554717413 (KSummit.rank 1 8)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_9 : Checked (rescue 1 9) := by
  refine Checked.of_rows (q := rescue 1 9) 251 645080053584907992 (KSummit.rank 1 9)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_10 : Checked (rescue 1 10) := by
  refine Checked.of_rows (q := rescue 1 10) 307 1911428349106483130 (KSummit.rank 1 10)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_11 : Checked (rescue 1 11) := by
  refine Checked.of_rows (q := rescue 1 11) 415 19459816972210983984 (KSummit.rank 1 11)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_12 : Checked (rescue 1 12) := by
  refine Checked.of_rows (q := rescue 1 12) 456 41879509919248434816 (KSummit.rank 1 12)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_13 : Checked (rescue 1 13) := by
  refine Checked.of_rows (q := rescue 1 13) 785 11494137907711301859 (KSummit.rank 1 13)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_14 : Checked (rescue 1 14) := by
  refine Checked.of_rows (q := rescue 1 14) 943 30733393978943619600 (KSummit.rank 1 14)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_15 : Checked (rescue 1 15) := by
  refine Checked.of_rows (q := rescue 1 15) 1058 64185005919392658024 (KSummit.rank 1 15)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue1_16 : Checked (rescue 1 16) := by
  refine Checked.of_rows (q := rescue 1 16) 821 4226503067386723242 (KSummit.rank 1 16)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_0 : Checked (rescue 3 0) := by
  refine Checked.of_rows (q := rescue 3 0) 132 1097749102661370 (KSummit.rank 3 0)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_1 : Checked (rescue 3 1) := by
  refine Checked.of_rows (q := rescue 3 1) 150 1980280129987224 (KSummit.rank 3 1)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_2 : Checked (rescue 3 2) := by
  refine Checked.of_rows (q := rescue 3 2) 154 2201269790678448 (KSummit.rank 3 2)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_3 : Checked (rescue 3 3) := by
  refine Checked.of_rows (q := rescue 3 3) 135 1393319983377600 (KSummit.rank 3 3)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_4 : Checked (rescue 3 4) := by
  refine Checked.of_rows (q := rescue 3 4) 158 2759721608741640 (KSummit.rank 3 4)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_5 : Checked (rescue 3 5) := by
  refine Checked.of_rows (q := rescue 3 5) 175 5086245671336544 (KSummit.rank 3 5)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_6 : Checked (rescue 3 6) := by
  refine Checked.of_rows (q := rescue 3 6) 224 14788655116273158 (KSummit.rank 3 6)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_7 : Checked (rescue 3 7) := by
  refine Checked.of_rows (q := rescue 3 7) 241 31352952878843255 (KSummit.rank 3 7)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_8 : Checked (rescue 3 8) := by
  refine Checked.of_rows (q := rescue 3 8) 210 21451531757886342 (KSummit.rank 3 8)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_9 : Checked (rescue 3 9) := by
  refine Checked.of_rows (q := rescue 3 9) 251 46631415220682208 (KSummit.rank 3 9)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_10 : Checked (rescue 3 10) := by
  refine Checked.of_rows (q := rescue 3 10) 307 121152086698197038 (KSummit.rank 3 10)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_11 : Checked (rescue 3 11) := by
  refine Checked.of_rows (q := rescue 3 11) 415 593530106564798480 (KSummit.rank 3 11)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_12 : Checked (rescue 3 12) := by
  refine Checked.of_rows (q := rescue 3 12) 456 1074807423332101290 (KSummit.rank 3 12)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_13 : Checked (rescue 3 13) := by
  refine Checked.of_rows (q := rescue 3 13) 785 4321661853543848094 (KSummit.rank 3 13)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_14 : Checked (rescue 3 14) := by
  refine Checked.of_rows (q := rescue 3 14) 943 10893808957110887688 (KSummit.rank 3 14)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_15 : Checked (rescue 3 15) := by
  refine Checked.of_rows (q := rescue 3 15) 1058 21118852863487169340 (KSummit.rank 3 15)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue3_16 : Checked (rescue 3 16) := by
  refine Checked.of_rows (q := rescue 3 16) 821 2610437244237470820 (KSummit.rank 3 16)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
end Research6969.FarSummitSources
end Z7000FarBanks1
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z7000FarBanks1
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Research6969.FarSummitSources
open FarSummitProfileArithmetic (value Checked)
open Research6966.FarSourceData (helper)
open KSummit (free)
open KSummit (rescue)
open Lower6960
theorem rescue2_0 : Checked (rescue 2 0) := by
  refine Checked.of_rows (q := rescue 2 0) 194 4485800419035162 (KSummit.rank 2 0)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_1 : Checked (rescue 2 1) := by
  refine Checked.of_rows (q := rescue 2 1) 223 9018937184643840 (KSummit.rank 2 1)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_2 : Checked (rescue 2 2) := by
  refine Checked.of_rows (q := rescue 2 2) 236 10848289821362322 (KSummit.rank 2 2)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_3 : Checked (rescue 2 3) := by
  refine Checked.of_rows (q := rescue 2 3) 251 13324923359328240 (KSummit.rank 2 3)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_4 : Checked (rescue 2 4) := by
  refine Checked.of_rows (q := rescue 2 4) 258 18320457352941317 (KSummit.rank 2 4)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_5 : Checked (rescue 2 5) := by
  refine Checked.of_rows (q := rescue 2 5) 319 51394475005377864 (KSummit.rank 2 5)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_6 : Checked (rescue 2 6) := by
  refine Checked.of_rows (q := rescue 2 6) 370 123515625066657066 (KSummit.rank 2 6)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_7 : Checked (rescue 2 7) := by
  refine Checked.of_rows (q := rescue 2 7) 486 497916089529451983 (KSummit.rank 2 7)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_8 : Checked (rescue 2 8) := by
  refine Checked.of_rows (q := rescue 2 8) 334 215280612807363525 (KSummit.rank 2 8)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_9 : Checked (rescue 2 9) := by
  refine Checked.of_rows (q := rescue 2 9) 376 591142730599229760 (KSummit.rank 2 9)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_10 : Checked (rescue 2 10) := by
  refine Checked.of_rows (q := rescue 2 10) 544 1669586623378672194 (KSummit.rank 2 10)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_11 : Checked (rescue 2 11) := by
  refine Checked.of_rows (q := rescue 2 11) 906 12082105706566070173 (KSummit.rank 2 11)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_12 : Checked (rescue 2 12) := by
  refine Checked.of_rows (q := rescue 2 12) 736 20570401826103700070 (KSummit.rank 2 12)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_13 : Checked (rescue 2 13) := by
  refine Checked.of_rows (q := rescue 2 13) 1039 18664496578570028225 (KSummit.rank 2 13)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_14 : Checked (rescue 2 14) := by
  refine Checked.of_rows (q := rescue 2 14) 1199 44839058471977527340 (KSummit.rank 2 14)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_15 : Checked (rescue 2 15) := by
  refine Checked.of_rows (q := rescue 2 15) 969 123212616262270157424 (KSummit.rank 2 15)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
theorem rescue2_16 : Checked (rescue 2 16) := by
  refine Checked.of_rows (q := rescue 2 16) 1440 20874299628584579708 (KSummit.rank 2 16)
    (by unfold Lower6960.HelperSource.WidthGuard; decide)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel
end Research6969.FarSummitSources
end Z7000FarBanks1
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z7000FarBanks1
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Research6969.FarSummitSources
open FarSummitProfileArithmetic (value Checked)
open Research6966.FarSourceData (helper)
open KSummit (free)
open KSummit (rescue)
open Lower6960
theorem free_checked (i : Fin 17) : Checked (free i) := by
  fin_cases i
  · exact free0
  · exact free1
  · exact free2
  · exact free3
  · exact free4
  · exact free5
  · exact free6
  · exact free7
  · exact free8
  · exact free9
  · exact free10
  · exact free11
  · exact free12
  · exact free13
  · exact free14
  · exact free15
  · exact free16
theorem helper_checked (test : HelperSource.HelperTest) : Checked (helper test) := by
  cases test
  · exact helper_twoSlopes
  · exact helper_seedBoundary
  · exact helper_mixedBoundary
  · exact helper_jetBoundary
theorem rescue_checked (rect : Fin 4) (i : Fin 17) : Checked (rescue rect i) := by
  fin_cases rect <;> fin_cases i
  · exact rescue0_0
  · exact rescue0_1
  · exact rescue0_2
  · exact rescue0_3
  · exact rescue0_4
  · exact rescue0_5
  · exact rescue0_6
  · exact rescue0_7
  · exact rescue0_8
  · exact rescue0_9
  · exact rescue0_10
  · exact rescue0_11
  · exact rescue0_12
  · exact rescue0_13
  · exact rescue0_14
  · exact rescue0_15
  · exact rescue0_16
  · exact rescue1_0
  · exact rescue1_1
  · exact rescue1_2
  · exact rescue1_3
  · exact rescue1_4
  · exact rescue1_5
  · exact rescue1_6
  · exact rescue1_7
  · exact rescue1_8
  · exact rescue1_9
  · exact rescue1_10
  · exact rescue1_11
  · exact rescue1_12
  · exact rescue1_13
  · exact rescue1_14
  · exact rescue1_15
  · exact rescue1_16
  · exact rescue2_0
  · exact rescue2_1
  · exact rescue2_2
  · exact rescue2_3
  · exact rescue2_4
  · exact rescue2_5
  · exact rescue2_6
  · exact rescue2_7
  · exact rescue2_8
  · exact rescue2_9
  · exact rescue2_10
  · exact rescue2_11
  · exact rescue2_12
  · exact rescue2_13
  · exact rescue2_14
  · exact rescue2_15
  · exact rescue2_16
  · exact rescue3_0
  · exact rescue3_1
  · exact rescue3_2
  · exact rescue3_3
  · exact rescue3_4
  · exact rescue3_5
  · exact rescue3_6
  · exact rescue3_7
  · exact rescue3_8
  · exact rescue3_9
  · exact rescue3_10
  · exact rescue3_11
  · exact rescue3_12
  · exact rescue3_13
  · exact rescue3_14
  · exact rescue3_15
  · exact rescue3_16
end Research6969.FarSummitSources
end Z7000FarBanks1
section Z6969Source0577
set_option autoImplicit true
namespace Lower6960.FarSummitFreeSource
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7 (debit)
open HelperSource (WidthGuard cutoffCount)
open KSummit (free)
open Research6969.FarSummitSources (free_checked)
open Research6969.FarSummitProfileArithmetic (agreement)
abbrev bank := KSummit.freeBank
abbrev reserve := KSummit.freeReserve
def cutoff (h : ℕ) (i : Fin 17) : ℕ := cutoffCount (bank i).shape agreement h (reserve i)-1
theorem shape_guards (i : Fin 17) :
    0<(bank i).shape.J ∧ (bank i).shape.J≤(bank i).shape.B ∧
      (bank i).shape.B<K1.p ∧ (bank i).shape.U<K1.p ∧ (bank i).shape.m*agreement<K1.p := by
  fin_cases i <;> decide +kernel
theorem cutoff_fit {h : ℕ} (lo : 5412≤h) (hi : h≤11304) (i : Fin 17) :
    cutoff h i+2*h*(reserve i)<(bank i).shape.m*agreement :=
  FreeSource.buffered_fit _ _ _ _ ((free_checked i).window lo hi)
theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) (i : Fin 17) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P≠0 := by
  have cert := free_checked i
  have positive := cert.gain lo hi
  change debit h (bank i)<HelperSource.gain (bank i).shape agreement h (reserve i)
    ((bank i).shape.J+1) 0 0 at positive
  rw [FreeSource.gain_eq_raw _ _ _ _ (by omega)] at positive
  exact FreeSource.nonzero_row Crt word (bank i) agreement (reserve i) (by omega) (by omega)
    cert.rank (cert.window lo hi) positive
end Lower6960.FarSummitFreeSource
namespace Lower6960.FarSummitHelperSource
open Polynomial
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open HelperSource (HelperTest cutoffCount WidthGuard)
open Research6969.FarSummitSources (helper_checked)
open Research6969.FarSummitProfileArithmetic (agreement)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev helperBank := HelperSource.helperBank
def helperCutoff (h : ℕ) : ℕ := cutoffCount helperBank.shape agreement h 10-1
theorem helper_width {h : ℕ} (lo : 5412≤h) (hi : h≤11304) : WidthGuard helperBank agreement h 10 :=
  (helper_checked .twoSlopes).window lo hi
theorem helper_avoids {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) (test : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : test.slope≤G.natDegree) (seed : test.seed≤seedDegree G)
    (excess : G.natDegree+test.excess≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), ¬G∣Q := by
  have cert := helper_checked test
  exact HelperSource.crt_avoiding_row Crt word helperBank agreement 10 test.slope test.excess test.seed
    (by omega) (by omega) cert.positive_slope cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2
    (by decide) (cert.window lo hi) (cert.gain lo hi) irr seeded slope seed excess
theorem helper_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) :
    ∃ P ∈ evaluated Crt word helperBank.shape (helperCutoff h), P≠0 := by
  have cert := helper_checked .twoSlopes
  have sup := HelperSource.crt_supply Crt word helperBank agreement 10 2 0 1 (by omega) (by omega)
    (by decide) cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2 (cert.window lo hi) (cert.gain lo hi)
  exact HelperSource.nonzero_of_supply Crt word helperBank.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)
private theorem shape_lower_bound {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega
theorem helper_common_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0<G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q) :
    G.natDegree=1 ∧ 1≤jetDegree G ∧ jetDegree G≤7 ∧
      1≤seedDegree G ∧ seedDegree G≤85 ∧ (2≤jetDegree G → seedDegree G≤78) := by
  have sb : 1≤seedDegree G := by
    obtain ⟨j,i,hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (test : HelperTest) (a : test.slope≤G.natDegree)
      (b : test.seed≤seedDegree G) (c : G.natDegree+test.excess≤jetDegree G) : False := by
    obtain ⟨Q,hQ,avoid⟩ := helper_avoids Crt word lo hi test irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree=1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2≤G.natDegree; omega) sb (by simpa [HelperSource.HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb, ?_, ?_⟩
  · by_contra! bad
    exact not_test .jetBoundary (by change 1≤G.natDegree; omega) sb
      (by change G.natDegree+7≤jetDegree G; omega)
  · by_contra! bad
    exact not_test .seedBoundary (by change 1≤G.natDegree; omega) (by change 86≤seedDegree G; omega)
      (by simpa [HelperSource.HelperTest.excess] using jb)
  · intro j
    by_contra! bad
    exact not_test .mixedBoundary (by change 1≤G.natDegree; omega) (by change 79≤seedDegree G; omega)
      (by change G.natDegree+1≤jetDegree G; omega)
theorem helper_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0<G.natDegree) (hs : 0<H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q)
    (allH : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), H∣Q) : False := by
  have cert := helper_checked .twoSlopes
  have supply := HelperSource.crt_supply Crt word helperBank agreement 10 2 0 1 (by omega) (by omega) (by decide)
    cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2 (cert.window lo hi) (cert.gain lo hi)
  obtain ⟨P,hP,np⟩ := helper_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ helperBank.shape.U := by
    by_cases zero : ((P.coeff j).coeff i)=0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common helperBank.shape h (cutoffCount helperBank.shape agreement h 10)
    (by omega) (evaluated Crt word helperBank.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word helperBank.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH
end Lower6960.FarSummitHelperSource
namespace Lower6960.FarSummitRescueSource
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open HelperSource (cutoffCount)
open Research6969.FarSummitSources (rescue_checked)
open Research6969.FarSummitProfileArithmetic (agreement)
abbrev bank := KSummit.bank
abbrev reserve := KSummit.reserve
abbrev excess := KSummit.odeExcess
abbrev seed := KSummit.odeSeed
abbrev jetCap := KSummit.odeJetCap
abbrev seedCap := KSummit.odeSeedCap
def cutoff (h : ℕ) (rect : Fin 4) (i : Fin 17) : ℕ := cutoffCount (bank rect i).shape agreement h (reserve i)-1
theorem shape_guards (rect : Fin 4) (i : Fin 17) :
    0<(bank rect i).shape.J ∧ (bank rect i).shape.J≤(bank rect i).shape.B ∧
      (bank rect i).shape.B<K1.p ∧ (bank rect i).shape.U<K1.p ∧ (bank rect i).shape.m*agreement<K1.p := by
  fin_cases rect <;> fin_cases i <;> decide +kernel
theorem cutoff_fit {h : ℕ} (lo : 5412≤h) (hi : h≤11304) (rect : Fin 4) (i : Fin 17) :
    cutoff h rect i+2*h*(reserve i)<(bank rect i).shape.m*agreement :=
  FreeSource.buffered_fit _ _ _ _ ((rescue_checked rect i).window lo hi)
theorem rescue_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) (rect : Fin 4) (i : Fin 17) {G : Jet}
    (irr : Irreducible G) (seeded : UsesSeed G) (slope : 1≤G.natDegree)
    (hs : seed rect≤seedDegree G) (hj : G.natDegree+excess rect≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word (bank rect i).shape (cutoff h rect i), ¬G∣Q := by
  have cert := rescue_checked rect i
  exact HelperSource.crt_avoiding_row Crt word (bank rect i) agreement (reserve i) 1 (excess rect) (seed rect)
    (by omega) (by omega) (by decide) cert.rank.nodes cert.rank.moment.1 cert.rank.moment.2
    (shape_guards rect i).2.2.2.1 (cert.window lo hi) (cert.gain lo hi) irr seeded slope hs hj
private theorem fits_rectangle {j u : ℕ} (loJ : 1≤j) (hiJ : j≤7)
    (loU : 1≤u) (hiU : u≤85) (mixed : 2≤j → u≤78)
    (notSmall : ¬ (j≤1 ∧ u≤19)) :
    ∃ rect : Fin 4, 1+excess rect≤j ∧ j≤jetCap rect ∧ seed rect≤u ∧ u≤seedCap rect := by
  by_cases hJ : 3≤j
  · refine ⟨3,?_⟩
    change 3≤j ∧ j≤7 ∧ 1≤u ∧ u≤78
    omega
  by_cases hJ2 : 2≤j
  · by_cases hU : u≤4
    · refine ⟨0,?_⟩
      change 2≤j ∧ j≤2 ∧ 1≤u ∧ u≤4
      omega
    · refine ⟨1,?_⟩
      change 2≤j ∧ j≤2 ∧ 5≤u ∧ u≤78
      omega
  · refine ⟨2,?_⟩
    change 1≤j ∧ j≤1 ∧ 20≤u ∧ u≤85
    omega
theorem exceptional_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 5412≤h) (hi : h≤11304) {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (slope : 0<G.natDegree)
    (common : ∀ P ∈ evaluated Crt word FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff h), G∣P)
    (notSmall : ¬ (K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 19)) :
    ∃ rect : Fin 4, G.natDegree=1 ∧ jetDegree G≤jetCap rect ∧ seedDegree G≤seedCap rect ∧
      ∀ i : Fin 17, ∃ Q ∈ evaluated Crt word (bank rect i).shape (cutoff h rect i), ¬G∣Q := by
  obtain ⟨linear,loJ,hiJ,loU,hiU,mixed⟩ := FarSummitHelperSource.helper_common_caps Crt word lo hi irr seeded slope common
  obtain ⟨rect,lowJ,highJ,lowU,highU⟩ := fits_rectangle loJ hiJ loU hiU mixed notSmall
  refine ⟨rect,linear,highJ,highU,fun i => ?_⟩
  exact rescue_row Crt word lo hi rect i irr seeded (by omega) lowU (by rw [linear]; exact lowJ)
end Lower6960.FarSummitRescueSource
end Z6969Source0577
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z6969Source0578
set_option autoImplicit true
section Merged_R6960RescueGeometry
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (I K)
open K1_14 (L FX Shape Jet jetAt atX liftPoly)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient OnJet toJet jetMarkHom UsesSeed ODE)
open K1_14_2_2 (RowCaps Active dual Fits mass sectionDegree ordinateIncl ODECaps fixedOn)
open K1_14_2_2_2 (FiniteSections residualBudget ordinate_eq length_le_mass)
open K1_14_2_2_2_1 (rowCaps_iff jetDegree seedDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open FarSummitRescueSource (bank reserve cutoff jetCap seedCap)
open DifferentialContact (Native)
open scoped Classical
open K1_14_2_2_3 (shiftedWord)
open P0_10R_1 (seed_projection section_bound component_height)
open P1_7_4_1 (irreducible_cut)
abbrev Model (u : P1.Words) (deleted : Finset I) := P1.ModelAt 11304 u deleted
abbrev Family {u deleted} (M : Model u deleted) (Γ : Finset K) := P1.FamilyAt 178373 M Γ
def word {u deleted} (M : Model u deleted) : I→L := fun i => algebraMap K L (M.word i)
def OnMark {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (A : Ideal Ambient) (γ : K) : Prop := OnJet A (M.label γ) (F.scalar γ)
theorem label_injective {u deleted} (M : Model u deleted) : Function.Injective M.label :=
  fun _ _ h => sub_left_inj.mp h
def primeShape (rect : Fin 4) : Shape := ⟨0,jetCap rect,1,seedCap rect⟩
def initialCap (rect : Fin 4) : Fin 4 → ℕ := pairCap (primeShape rect) (bank rect 0).shape
theorem prime_shape_fit (rect : Fin 4) : (primeShape rect).J≤(primeShape rect).B := by
  fin_cases rect <;> decide
theorem initial_small (rect : Fin 4) (k : Fin 4) : initialCap rect k<K1.p := by
  fin_cases rect <;> fin_cases k <;> decide +kernel
theorem free_reserve_small (i : Fin 17) : FarSummitFreeSource.reserve i<K1.p := by
  fin_cases i <;> decide +kernel
theorem reserve_small (i : Fin 17) : reserve i<K1.p := by
  fin_cases i <;> decide +kernel
theorem contact_at_mark {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {s : Shape} {W r : ℕ} {P : Jet} (inside : P∈evaluated Crt (word M) s W)
    (width : W+2*M.E.natDegree*r<s.m*178373)
    (γ : K) (hγ : γ∈Γ) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P := by
  let B := F.mark γ hγ
  have degree : (liftPoly (F.scalar γ)).natDegree≤131071+M.E.natDegree := by
    rw [liftPoly, Polynomial.natDegree_map]
    rcases B.scalar_degree with hzero | hd
    · simp [hzero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at hd
      unfold P1.ModelAt.overhead at hd
      omega
  refine PrefixRows.contact_of_crt Crt (word M) s P inside width noPole
    (M.label γ) (F.scalar γ) (residues γ hγ) degree B.bad.support B.bad.agreement ?_
  intro i hit
  rw [word,liftPoly,nodeL,Polynomial.eval_map,Polynomial.eval₂_hom]
  exact congrArg (algebraMap K L) (B.scalar_hits i hit)
theorem zero_of_contact {z : K} {S : (Polynomial K)} {P : Jet} {r : ℕ}
    (contact : Native (RingHom.ker (jetMarkHom z S)) (r+1) P) : jetAt P z S=0 := by
  have test := contact [] (by simp)
  change toJet P∈RingHom.ker (jetMarkHom z S) at test
  rwa [RingHom.mem_ker,K1_14_2.eval_toJet] at test
private theorem initial_sections {G Q : Jet} {s t : Shape} (irr : Irreducible G)
    (avoid : ¬G∣Q) (gs : RowCaps G s) (qs : RowCaps Q t) (js : s.J≤s.B) (jt : t.J≤t.B) :
    ∃ A : Finset (Ideal Ambient), P1_7_4_1.SectionGeometry A ∧ Fits A (pairCap s t) ∧
      (∀ J∈A,toJet G∈J ∧ toJet Q∈J) ∧
      ∀ z S,jetAt G z S=0 → jetAt Q z S=0 → ∃ J∈A,OnJet J z S := by
  have proper := irreducible_cut irr avoid
  obtain ⟨A,geom,cover⟩ := K1_14_2_2_2_3.proof _ _ proper
  obtain ⟨finite,fit⟩ := section_bound _ _ proper s t js jt gs qs A geom
  refine ⟨A,?_,fit,fun J mem=>(geom J mem).2.2,cover⟩
  intro J mem
  obtain ⟨prime,dim,g,q⟩ := geom J mem
  exact ⟨prime,dim,component_height proper prime dim g q,finite J mem⟩
structure Initial {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (G Q₀ : Jet) (rect : Fin 4) where
  seeds : SeedCover
  seed_degree : seeds.curve.totalDegree ≤ initialCap rect 2
  seed_points : seeds.points.card ≤ initialCap rect 3
  ordinates : Finset FX
  ordinate_card : ordinates.card ≤ initialCap rect 0
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ toJet G∈J ∧ toJet Q₀∈J
  disjoint : Disjoint rankExit parents
  fits : Fits (rankExit∪parents) (initialCap rect)
  covers : ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 →
    seeds.Covers (M.label γ) ∨ atX (F.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark F J γ) ∨ ∃ J∈parents,OnMark F J γ
private theorem classify {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {G Q₀ : Jet} {rect : Fin 4} {A : Finset (Ideal Ambient)}
    (geom : P1_7_4_1.SectionGeometry A) (fit : Fits A (initialCap rect))
    (rows : ∀ J∈A,toJet G∈J ∧ toJet Q₀∈J)
    (cover : ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → ∃ J∈A,OnMark F J γ) :
    Nonempty (Initial F G Q₀ rect) := by
  classical
  let noSeeds := A.filter (fun J=>sectionDegree J 0=0)
  let constY := A.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := A.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>¬dual J)
  let parents := active.filter dual
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (initial_small rect k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) := (Γ.filter (OnMark F J)).image fun γ=>atX (F.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  · intro J mem
    obtain ⟨hin,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,rows J (mem_filter.mp hin).1⟩
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2 (mem_filter.mp b).2
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · intro γ hγ zero
    obtain ⟨J,hin,on⟩ := cover γ hγ zero
    by_cases z : sectionDegree J 0=0
    · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
      exact Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))
    · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
      · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        by_cases d : dual J
        · exact Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
      · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        exact Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
          mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))
theorem initial_cover {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {G Q₀ : Jet} {rect : Fin 4} (irr : Irreducible G) (avoid : ¬G∣Q₀)
    (capsG : RowCaps G (primeShape rect)) (capsQ : RowCaps Q₀ (bank rect 0).shape)
    (zero : ∀ γ∈Γ,jetAt Q₀ (M.label γ) (F.scalar γ)=0) :
    Nonempty (Initial F G Q₀ rect) := by
  obtain ⟨A,geom,fit,rows,cover⟩ := initial_sections irr avoid capsG capsQ (prime_shape_fit rect)
    (FarSummitRescueSource.shape_guards rect 0).2.1
  exact classify F geom fit rows (fun γ hγ hG => cover _ _ hG (zero γ hγ))
theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (initial : Initial F G Q₀ rect) :
    ∃ E : ODE, ODECaps E (mass initial.rankExit 2) (mass initial.rankExit 1) ∧
      ∀ γ∈Γ,(∃ J∈initial.rankExit,OnMark F J γ) → K1_14_2.fixedAt E (F.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation initial.rankExit initial.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometry
section Merged_R6960RescueGeometryHistory
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient OnJet toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual Fits mass)
open K1_14_2_2_2_1 (rowCaps_iff jetDegree seedDegree)
open K1_14_2_2_4 (pairCap)
open FarSummitRescueSource (bank reserve cutoff jetCap seedCap)
open DifferentialContact (Native)
open scoped Classical
open K1_14_2_2_3 (shiftedWord)
theorem history_from_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G : Jet} {rect : Fin 4} (irr : Irreducible G) (capsG : RowCaps G (primeShape rect))
    (Q : Fin 17→Jet) (init : Initial F G (Q 0) rect) (avoid : ∀ i,¬G∣Q i)
    (caps : ∀ i,RowCaps (Q i) (bank rect i).shape)
    (contact : ∀ i γ,γ∈Γ → Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ)))
      (reserve i+1) (Q i)) :
    ∃ kept : ℕ→Finset (Ideal Ambient),
      kept 0=init.parents ∧ kept 1=init.parents ∧ Antitone kept ∧
      (∀ i : Fin 17,∀ n,i.val<n → ∀ J∈kept n,Native J (reserve i+1) (Q i)) ∧
      (∀ i : Fin 17,∀ n,i.val<n → ∀ c : Fin 4,
        (reserve i+1)*mass (kept n) c≤pairCap (primeShape rect) (bank rect i).shape c) ∧
      ∀ i : Fin 17,∀ J∈kept i.val,J∉kept (i.val+1) →
        ∃ C : Jet,RowCaps C (bank rect i).shape ∧ toJet C∉J ∧
          ∀ γ∈Γ,jetAt C (M.label γ) (F.scalar γ)=0 := by
  have on (J : Ideal Ambient) (mem : J∈init.parents) : Active J ∧ dual J ∧ toJet G∈J :=
    let h := init.parent_geom J mem
    ⟨h.1,h.2.1,h.2.2.2.1⟩
  choose S sub pass bound cut using fun i =>
    ExceptionalStage.filter irr (avoid i) capsG (caps i) (prime_shape_fit rect)
      (FarSummitRescueSource.shape_guards rect i).2.1 init.parents on (reserve i) (reserve_small i)
  let selected (i : Fin 17) := if i = 0 then init.parents else S i
  have first : selected 0=init.parents := by simp [selected]
  have rzero : reserve 0=0 := by decide
  have contact_zero (J : Ideal Ambient) (mem : J∈init.parents) : Native J (reserve 0+1) (Q 0) := by
    intro w hw
    have hz : w.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hz]
    exact (init.parent_geom J mem).2.2.2.2
  have sel_pass (i : Fin 17) (J : Ideal Ambient) (mem : J∈selected i) :
      Native J (reserve i+1) (Q i) := by
    by_cases zi : i = 0
    · subst i; exact contact_zero J (first ▸ mem)
    · exact pass i J (by simpa only [selected,ite_eq_right zi] using mem)
  have sel_bound (i : Fin 17) (c : Fin 4) :
      (reserve i+1)*mass (selected i) c≤pairCap (primeShape rect) (bank rect i).shape c := by
    by_cases zi : i = 0
    · subst i
      rw [rzero, Nat.zero_add, first, one_mul]
      exact K1_14_2_2.mass_mono (subset_union_right (s₁:=init.rankExit) (s₂:=init.parents)) c
        |>.trans (init.fits c)
    · simpa only [selected,ite_eq_right zi] using bound i c
  let kept (n : ℕ) := init.parents.filter (fun J=>∀ i : Fin 17,i.val<n → J∈selected i)
  have spec {J n} : J∈kept n ↔ J∈init.parents ∧ ∀ i : Fin 17,i.val<n → J∈selected i := mem_filter
  refine ⟨kept,?_,?_,?_,?_,?_,?_⟩
  · ext J; simp [kept]
  · ext J
    refine ⟨fun h=>(spec.mp h).1,fun h=>spec.mpr ⟨h,?_⟩⟩
    intro i hi
    have zi : i = 0 := Fin.ext (by omega)
    subst i
    exact first.symm ▸ h
  · intro n m h J mem
    exact spec.mpr ⟨(spec.mp mem).1,fun i hi=>(spec.mp mem).2 i (hi.trans_le h)⟩
  · intro i n hi J mem
    exact sel_pass i J ((spec.mp mem).2 i hi)
  · intro i n hi c
    have hsub : kept n⊆selected i := fun _ mem=>(spec.mp mem).2 i hi
    exact (Nat.mul_le_mul_left _ (K1_14_2_2.mass_mono hsub c)).trans (sel_bound i c)
  · intro i J prev lost
    obtain ⟨root,prior⟩ := spec.mp prev
    have fail : J∉selected i := by
      intro pass
      apply lost (spec.mpr ⟨root,?_⟩)
      intro j hj
      by_cases same : j=i
      · exact same ▸ pass
      · apply prior
        have diff : j.val≠i.val := fun h=>same (Fin.ext h)
        omega
    have nz : i ≠ 0 := by
      intro z
      subst i
      exact fail (first.symm ▸ root)
    obtain ⟨C,cap,proper,zero⟩ := cut i J root (by simpa only [selected,ite_eq_right nz] using fail)
    exact ⟨C,cap,proper,fun γ hγ=>zero _ _ (contact i γ hγ)⟩
structure Run {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D) (G : Jet) where
  rect : Fin 4
  row : Fin 17→Jet
  row_mem : ∀ i,row i∈evaluated Crt (word M) (bank rect i).shape (cutoff M.E.natDegree rect i)
  avoids : ∀ i,¬G∣row i
  initial : Initial F G (row 0) rect
  kept : ℕ→Finset (Ideal Ambient)
  start : kept 0=initial.parents
  intro_pass : kept 1=initial.parents
  antitone : Antitone kept
  passed : ∀ i : Fin 17,∀ n,i.val<n → ∀ J∈kept n,Native J (reserve i+1) (row i)
  cap : ∀ i : Fin 17,∀ n,i.val<n → ∀ c : Fin 4,
    (reserve i+1)*mass (kept n) c≤pairCap (primeShape rect) (bank rect i).shape c
  cut : ∀ i : Fin 17,∀ J∈kept i.val,J∉kept (i.val+1) →
    ∃ C : Jet,RowCaps C (bank rect i).shape ∧ toJet C∉J ∧
      ∀ γ∈Γ,jetAt C (M.label γ) (F.scalar γ)=0
theorem prepare {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5412≤M.E.natDegree) (hi : M.E.natDegree≤11304)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (evaluated Crt (word M) FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff M.E.natDegree)) G)
    (notSmall : ¬ (K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 19)) :
    Nonempty (Run F Crt G) := by
  obtain ⟨rect,linear,jCap,uCap,rows⟩ := FarSummitRescueSource.exceptional_rows Crt (word M) lo hi
    common.1 common.2.2.1 common.2.1 common.2.2.2 notSmall
  choose Q inside avoid using rows
  have capsG : RowCaps G (primeShape rect) :=
    (rowCaps_iff G _).mpr ⟨jCap,linear.le,uCap⟩
  have caps (i : Fin 17) : RowCaps (Q i) (bank rect i).shape :=
    evaluated_shape Crt (word M) (inside i)
  have contact (i : Fin 17) (γ : K) (hγ : γ∈Γ) :
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (Q i) :=
    contact_at_mark F Crt noPole residues (inside i) (FarSummitRescueSource.cutoff_fit lo hi rect i) γ hγ
  obtain ⟨ini⟩ := initial_cover F common.1 (avoid 0) capsG (caps 0)
    (fun γ hγ=>zero_of_contact (contact 0 γ hγ))
  obtain ⟨kept,start,intro_pass,anti,passed,cap,cut⟩ :=
    history_from_initial common.1 capsG Q ini avoid caps contact
  exact ⟨⟨rect,Q,inside,avoid,ini,kept,start,intro_pass,anti,passed,cap,cut⟩⟩
theorem Run.parent_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈R.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ toJet G∈J ∧ toJet (R.row 0)∈J :=
  R.initial.parent_geom J (R.start ▸ R.antitone (Nat.zero_le n) mem)
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryHistory
end Z6969Source0578
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z6969Source0578
set_option autoImplicit true
section Merged_R6960RescueGeometryCuts
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt atX seedEmbedding)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient OnJet toJet jetMarkHom eval_toJet CoordinateRing)
open K1_14_2_2 (RowCaps Active dual mass sectionDegree CutCover weight dot emptyCut joinCuts
  joinCuts_cost sum_dot)
open K1_14_2_2_3 K1_14_2_2_7
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open FarSummitRescueSource (bank reserve)
open scoped Classical
open HighCore82258_3 (envelope_caps)
open K1_14_2_2_7 (seed_value_eq)
def terminalShape : Shape := ⟨2407,3400,663,420000⟩
def terminalCutoff : ℕ := terminalShape.m*178373-1
def TerminalFits (s : Shape) : Prop :=
  0<s.m ∧ s.B≤terminalShape.B ∧ s.J≤terminalShape.J ∧ s.U≤terminalShape.U
def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*178373-1),toJet P∈J
theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0<s.m ∧ P∈evaluated Crt w s (s.m*178373-1) ∧
      RowCaps P terminalShape ∧ toJet P∉J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩ := failed
  refine ⟨s,P,sm,inside,?_,proper⟩
  intro j i nz
  obtain ⟨b,v,u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb,v.trans sj,u.trans su⟩
def Run.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    Finset (Ideal Ambient) :=
  (R.kept 17).filter (TerminalPass Crt (word M))
def Run.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (n : ℕ) : Finset (Ideal Ambient) :=
  if n<17 then R.kept (n+1) else R.final
def Run.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (n : ℕ) : Finset (Ideal Ambient) :=
  R.live n \ R.live (n+1)
theorem Run.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {i : ℕ} (hi : i<17) : R.live (i+1)⊆R.live i := by
  by_cases hn : i+1<17
  · simp only [Run.live,ite_eq_left hi,ite_eq_left hn]
    exact R.antitone (by omega)
  · have eq : i+1=17 := by omega
    rw [Run.live,Run.live,ite_eq_right hn,ite_eq_left hi,eq]
    exact filter_subset _ _
theorem Run.live_active {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {i : ℕ} {J : Ideal Ambient} (hi : i<17) (mem : J∈R.live i) : Active J := by
  rw [Run.live,ite_eq_left hi] at mem
  exact (R.parent_geom mem).1
theorem Run.live_start {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    R.live 0=R.initial.parents := by
  rw [Run.live,ite_eq_left (by decide : 0<17)]
  exact R.intro_pass
def rescueStage (rect : Fin 4) (i : Fin 17) : P1_7.Stage :=
  ⟨reserve i,⟨HelperPrefix.timesShape (reserve i+1) (primeShape rect),0,0⟩,bank rect i⟩
def cutShape (rect : Fin 4) (i : ℕ) : Shape :=
  if hi : i+1<17 then HighCore82258_3.envelope (rescueStage rect ⟨i+1,hi⟩) else terminalShape
theorem cutShape_fit (rect : Fin 4) (i : ℕ) : (cutShape rect i).J≤(cutShape rect i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide
theorem Run.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<17) (mem : J∈R.lost i) :
    ∃ C : Jet, RowCaps C (cutShape R.rect i) ∧ toJet C∉J ∧
      ∀ γ∈Γ,jetAt C (M.label γ) (F.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Run.live,ite_eq_left hi] at prev
  by_cases hn : i+1<17
  · let j : Fin 17 := ⟨i+1,hn⟩
    rw [Run.live,ite_eq_left hn] at lost
    obtain ⟨C,cap,proper,zero⟩ := R.cut j J prev lost
    refine ⟨C,?_,proper,zero⟩
    rw [cutShape,dite_eq_left hn]
    apply envelope_caps (s:=rescueStage R.rect j)
    · exact Nat.mul_le_mul_left _ (prime_shape_fit R.rect)
    · exact (FarSummitRescueSource.shape_guards R.rect j).2.1
    · exact Or.inr cap
  · have eq : i+1=17 := by omega
    rw [Run.live,ite_eq_right hn] at lost
    have hf : ¬ TerminalPass Crt (word M) J := fun pass =>
      lost (mem_filter.mpr ⟨eq ▸ prev,pass⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    rw [cutShape,dite_eq_right hn]
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ
    apply zero_of_contact (r:=0)
    exact contact_at_mark F Crt noPole residues inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<178373)) (by decide : 0<1)) γ hγ
private theorem mark_on_cut {J : Ideal Ambient} {P : Jet} {z : K} {S : (Polynomial K)}
    (on : OnJet J z S) (zero : jetAt P z S=0) :
    ∃ Q∈cutComponents J P,OnJet Q z S := by
  let e := jetMarkHom z S
  have incl : J ⊔ Ideal.span {toJet P} ≤ RingHom.ker e :=
    sup_le on ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr ((eval_toJet _ _ _).trans zero)))
  have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨Q,minimal,mark⟩ := Ideal.exists_minimalPrimes_le incl
  exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr minimal,mark⟩
theorem proper_cut {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (s : Shape) {J : Ideal Ambient} {P : Jet} (sl : s.J≤s.B) (act : Active J)
    (cap : RowCaps P s) (proper : toJet P∉J) (zero : ∀ γ∈Γ,jetAt P (M.label γ) (F.scalar γ)=0) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight s fee) (sectionDegree J)) ∧
      ∀ γ∈Γ,OnMark F J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark F Q γ := by
  let marked (Q : Ideal Ambient) := Γ.filter (OnMark F Q)
  let direct := (constantComponents J P).biUnion marked
  have card : direct.card≤(constantComponents J P).card := by
    have single (Q : Ideal Ambient) (mem : Q∈constantComponents J P) : (marked Q).card≤1 := by
      obtain ⟨comp,seed⟩ := mem_filter.mp mem
      let _ : Q.IsPrime := (cutComponent_curve act proper comp).1
      apply card_le_one.mpr
      intro γ hγ δ hδ
      apply label_injective M
      apply seedEmbedding.injective
      apply (algebraMap K1_14.FX (CoordinateRing Q)).injective
      exact (seed_value_eq seed (mem_filter.mp hγ).2).trans (seed_value_eq seed (mem_filter.mp hδ).2).symm
    calc
      _ ≤ ∑ Q∈constantComponents J P,(marked Q).card := card_biUnion_le
      _ ≤ ∑ _∈constantComponents J P,1 := sum_le_sum single
      _ = _ := by simp
  let C : CutCover := ⟨direct,movingComponents J P,by
    intro Q hQ
    obtain ⟨comp,moving⟩ := mem_filter.mp hQ
    obtain ⟨prime,dim⟩ := cutComponent_curve act proper comp
    exact ⟨prime,dim,K1_14_2_2_7_1.proof Q prime dim moving⟩⟩
  refine ⟨C,?_,?_⟩
  · intro fee
    fin_cases fee
    · exact P0_10R.Bridge.cut_seed_mass s J P sl act cap proper
    · exact P0_10R.Bridge.cut_ordinate_mass s J P sl act cap proper
    · exact card.trans (P0_10R.Bridge.cut_constant_count s J P sl act cap proper)
  · intro γ hγ on
    obtain ⟨Q,comp,mark⟩ := mark_on_cut on (zero γ hγ)
    by_cases c : ConstantSeed Q
    · exact Or.inl (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨comp,c⟩,mem_filter.mpr ⟨hγ,mark⟩⟩)
    · exact Or.inr ⟨Q,mem_filter.mpr ⟨comp,c⟩,mark⟩
theorem Run.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<17) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape R.rect i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ,(∃ J∈R.lost i,OnMark F J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark F Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈R.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape R.rect i) fee) (sectionDegree J)) ∧
        ∀ γ∈Γ,OnMark F J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark F Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := R.marked_cutter noPole residues hi mem
    exact proper_cut F _ (cutShape_fit _ _) (R.live_active hi (mem_sdiff.mp mem).1) cap proper zero
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈R.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈R.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (cutShape R.rect i) fee) (sectionDegree J)) ∧
        ∀ γ∈Γ,OnMark F J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark F Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (R.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩
theorem Run.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {J : Ideal Ambient} (mem : J∈R.initial.parents) :
    J∈R.final ∨ ∃ i<17,J∈R.lost i := by
  by_cases h : ∃ i<17,J∈R.lost i
  · exact Or.inr h
  · have live : ∀ n≤17,J∈R.live n := by
      intro n hn
      induction n with
      | zero => exact R.live_start.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Run.live] using live 17 le_rfl)
def OnSurface {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (q : Surface) (γ : K) : Prop :=
  ∀ P∈q.asIdeal,jetAt P (M.label γ) (F.scalar γ)=0
def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*178373-1),P∈q.asIdeal
theorem SurfacePass.original {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {w : I→L}
    {q : Surface} (pass : SurfacePass Crt w q) :
    ∀ P∈evaluated Crt w terminalShape terminalCutoff,P∈q.asIdeal :=
  pass terminalShape ⟨by decide,le_rfl,le_rfl,le_rfl⟩
theorem Run.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈R.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈Γ,(∃ J∈R.final,OnMark F J γ) → ∃ q∈S,OnSurface F q γ := by
  let getGeom (J : R.final) := R.parent_geom (mem_filter.mp J.property).1
  let surface (J : R.final) := surfaceOf J.val (getGeom J).1.prime
  let S := R.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := getGeom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : R.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←eval_toJet]
    exact RingHom.mem_ker.mp (on mem)
theorem Run.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,(∃ J∈R.final,OnMark F J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=R.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryCuts
end Z6969Source0578
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
section Z6969Source0578
set_option autoImplicit true
section Merged_R6960RescueGeometryBills
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Lower6960.FarSummitRescueGeometry
open Finset Polynomial
open K1 (I K)
open K1_14 (Shape Jet atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass weight dot CutCover emptyCut mass_mono)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Surface Parent)
open FarSummitRescueSource (bank reserve)
open P1_7_4 (Mass massQ dotQ massQ_mono weightedBill bill_bound)
open scoped Classical
def initialMass (rect : Fin 4) : Mass := fun k => initialCap rect k
def history (rect : Fin 4) : ℕ → Mass
  | 0 => initialMass rect
  | n+1 => fun k =>
    if hn : n+1<17 then
      let i : Fin 17 := ⟨n+1,hn⟩
      min (history rect n k)
        ((pairCap (primeShape rect) (bank rect i).shape k : ℚ)/(reserve i+1))
    else history rect n k
theorem Run.initial_cap {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (n : ℕ) (k : Fin 4) : massQ (R.kept n) k ≤ initialMass R.rect k := by
  have sub : R.kept n ⊆ R.initial.parents := by
    simpa only [R.start] using (R.antitone (Nat.zero_le n) : R.kept n⊆R.kept 0)
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono (sub.trans subset_union_right) k).trans (R.initial.fits k))
theorem Run.history_cap {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {i n : ℕ} (hi : i<17) (prior : i<n) (k : Fin 4) :
    massQ (R.kept n) k ≤ history R.rect i k := by
  induction i with
  | zero => exact R.initial_cap n k
  | succ i ih =>
    simp only [history,dite_eq_left hi]
    apply le_min (ih (by omega) (by omega))
    let j : Fin 17 := ⟨i+1,hi⟩
    change massQ (R.kept n) k ≤ (pairCap (primeShape R.rect) (bank R.rect j).shape k : ℚ) / (reserve j+1)
    have pos : (0 : ℚ)<reserve j+1 := by positivity
    apply (le_div_iff₀ pos).mpr
    have bound := R.cap j n prior k
    rw [Nat.mul_comm] at bound
    unfold massQ
    exact_mod_cast bound
theorem Run.live_history {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {i : ℕ} (hi : i<17) (k : Fin 4) : massQ (R.live i) k ≤ history R.rect i k := by
  rw [Run.live,ite_eq_left hi]
  exact R.history_cap hi (Nat.lt_succ_self _) k
theorem Run.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    {i : ℕ} (hi : i<17) (k : Fin 4) : massQ (R.live i) k ≤ initialMass R.rect k := by
  rw [Run.live,ite_eq_left hi]
  exact R.initial_cap _ k
def cutWeight (rect : Fin 4) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (cutShape rect i) fee k
def seedLimit (rect : Fin 4) : ℚ := weightedBill 17 (cutWeight rect 0) (history rect)
def pointLimit (rect : Fin 4) : ℚ := weightedBill 17 (cutWeight rect 2) (fun _ => initialMass rect)
def initialSeedLimit (rect : Fin 4) : ℕ := (K1.p+1)*initialCap rect 2+initialCap rect 3
theorem seed_limit_small (rect : Fin 4) : seedLimit rect < (K1.p : ℚ) := by
  fin_cases rect <;> decide +kernel
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) : Finset K :=
  Γ.filter (fun γ=>ini.seeds.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) : Finset K :=
  Γ.filter (fun γ=>atX (F.scalar γ)∈ini.ordinates)
theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) :
    ini.seedMarks.card ≤ initialSeedLimit rect := by
  have bound := K1_14_3.seed_count (T := ini.seedMarks) (label_injective M).injOn ini.seeds
    (ini.seed_degree.trans_lt (initial_small rect 2)) (fun _ hγ => (mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_degree) ini.seed_points)
theorem Initial.ordinate_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {rect : Fin 4} (ini : Initial F G Q₀ rect) :
    ini.ordinateMarks.card ≤ initialCap rect 0 := by
  refine (card_le_card_of_injOn (fun γ=>atX (F.scalar γ)) (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_card
  intro γ hγ δ hδ eq
  exact F.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1 (K1_14_3.scalar_atX_injective eq)
structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) where
  cover : ℕ→CutCover
  cost : ∀ i<17,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape R.rect i) fee) (mass (R.lost i))
  covers : ∀ i<17,∀ γ∈Γ,(∃ J∈R.lost i,OnMark F J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark F Q γ
theorem Run.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks R) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<17 →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape R.rect i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ,(∃ J∈R.lost i,OnMark F J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark F Q γ := by
    by_cases hi : i<17
    · obtain ⟨C,cap,cover⟩ := R.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩
theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) {i : ℕ} (hi : i<17) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight R.rect fee i) (massQ (R.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound
theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) : (∑ i∈range 17,((C.cover i).cost 0 : ℚ))≤seedLimit R.rect :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 17 _ _ R.live R.lost (fun _ hi=>R.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>R.live_history hi))
def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) : Finset K := (range 17).biUnion fun i=>(C.cover i).direct
theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} {R : Run F Crt G}
    (C : CutBooks R) : (C.pointMarks.card : ℚ) ≤ pointLimit R.rect := by
  calc
    _ ≤ ∑ i∈range 17,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 17,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 17,dotQ (cutWeight R.rect 2 i) (massQ (R.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 17 _ _ R.live R.lost (fun _ hi=>R.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>R.live_initial hi)
def beforeCuts (first : Mass) (rest : ℕ → Mass) : ℕ → Mass
  | 0 => first
  | i+1 => rest i
private def Run.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    ℕ→Finset (Ideal Ambient)
  | 0 => R.initial.rankExit∪R.initial.parents
  | i+1 => R.live i
private def Run.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G) :
    ℕ→Finset (Ideal Ambient)
  | 0 => R.initial.rankExit
  | i+1 => R.lost i
theorem Run.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ R.initial.rankExit) + (∑ i∈range 17,dotQ (cut i) (massQ (R.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) 18) (massQ R.final) ≤
      weightedBill 18 (beforeCuts rank cut) (beforeCuts (initialMass R.rect) (history R.rect)) := by
  have bill := P1_7_4.bill_bound_with_final 18 (beforeCuts rank cut) (beforeCuts (initialMass R.rect) (history R.rect))
    R.jointLive R.jointLost ?_ ?_ ?_
  · rw [show 18=17+1 by decide,sum_range_succ'] at bill
    have final : R.jointLive 18 = R.final := by simp [Run.jointLive,Run.live]
    simpa only [beforeCuts,Run.jointLost,final,add_comm] using bill
  · intro i hi
    cases i with
    | zero => simpa only [Run.jointLive,R.live_start] using
        (subset_union_right : R.initial.parents⊆ R.initial.rankExit∪R.initial.parents)
    | succ i => exact R.next_sub (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem,?_⟩
      rw [Run.jointLive,R.live_start]
      exact fun h=>(disjoint_left.mp R.initial.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α:=ℚ)).mpr (R.initial.fits k)
    | succ i => exact R.live_history (by omega) k
theorem Run.joint_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.E.natDegree} {Crt : CRTLift D} {G : Jet} (R : Run F Crt G)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ R.initial.rankExit) + (∑ i∈range 17,dotQ (cut i) (massQ (R.lost i))) ≤
      weightedBill 18 (beforeCuts rank cut) (beforeCuts (initialMass R.rect) (history R.rect)) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg 18 (beforeCuts rank cut) R.final)).trans
    (R.joint_bill_with_final rank cut)
theorem inventory {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.E.natDegree} (Crt : CRTLift D)
    (lo : 5412≤M.E.natDegree) (hi : M.E.natDegree≤11304)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (common : PrefixRows.Common
      (K1_14_1.evaluated Crt (word M) FarSummitHelperSource.helperBank.shape (FarSummitHelperSource.helperCutoff M.E.natDegree)) G)
    (notSmall : ¬ (K1_14_2_2_2_1.jetDegree G ≤ 1 ∧ K1_14_2_2_2_1.seedDegree G ≤ 19)) :
    ∃ (R : Run F Crt G) (C : CutBooks R) (S : Finset Surface),
      (∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 →
        γ∈R.initial.seedMarks ∨ γ∈R.initial.ordinateMarks ∨
        (∃ J∈R.initial.rankExit,OnMark F J γ) ∨ γ∈C.pointMarks ∨
        (∃ i<17,∃ Q∈(C.cover i).curves,OnMark F Q γ) ∨ ∃ q∈S,OnSurface F q γ := by
  obtain ⟨R⟩ := prepare F Crt lo hi noPole residues common notSmall
  obtain ⟨C⟩ := R.cutBooks noPole residues
  obtain ⟨S,geom,pass⟩ := R.terminal_surfaces
  refine ⟨R,C,S,geom,?_⟩
  intro γ hγ zero
  rcases R.initial.covers γ hγ zero with seed | ordinate | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_filter.mpr ⟨hγ,seed⟩)
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hγ,ordinate⟩))
  · exact Or.inr (Or.inr (Or.inl rank))
  · rcases R.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pass γ hγ ⟨J,final,on⟩)))))
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | curve
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,curve⟩))))
end Lower6960.FarSummitRescueGeometry
end
end Merged_R6960RescueGeometryBills
end Z6969Source0578
end
