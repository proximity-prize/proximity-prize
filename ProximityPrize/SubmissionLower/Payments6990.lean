import ProximityPrize.SubmissionLower.SurfacePay6990
import ProximityPrize.SubmissionLower.Debit6990
import ProximityPrize.SubmissionLower.Join6990
import ProximityPrize.SubmissionLower.Jet6990
namespace Koala6978.Band78A1.MiddleGross6990
open Research6969 MiddlePacket6990
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && every f n
theorem every_spec {f : ℕ → Bool} {i n : ℕ} (ok : every f n = true) (hi : i ≤ n) :
    f i = true := by
  induction n with
  | zero => simpa [every,show i=0 by omega] using ok
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    by_cases h : i=n+1
    · exact h.symm ▸ ok.1
    exact ih ok.2 (by omega)

def markedPay (b c t : ℕ) := 2149680000 + grossH (b-t)*c
def surfacePay (a b r c s t : ℕ) := Jet6990.grossStart a s (b-t) (2*c-r*s) 0
def fitsPay (pay t : ℕ) := decide (pay + regularL t + 149400002149680000 ≤ 274758629620597812)
def markTest (b c o : ℕ) := every (fun t => fitsPay (markedPay b c t) t) o
def faceTest (a b r c o l u : ℕ) :=
  every (fun i => every (fun t => fitsPay (surfacePay a b r c (l+i) t) t) o) (u-l)
theorem mark_pay {b c o t : ℕ} (ok : markTest b c o = true) (ht : t ≤ o) :
    markedPay b c t + regularL t + 149400002149680000 ≤ 274758629620597812 :=
  of_decide_eq_true (every_spec ok ht)
theorem face_pay {a b r c o l u s t : ℕ} (ok : faceTest a b r c o l u = true)
    (hl : l ≤ s) (hu : s ≤ u) (ht : t ≤ o) :
    surfacePay a b r c s t + regularL t + 149400002149680000 ≤ 274758629620597812 := by
  unfold faceTest at ok
  have outer := every_spec ok (Nat.sub_le_sub_right hu l)
  have h := every_spec outer ht
  rw [Nat.add_sub_of_le hl] at h
  exact of_decide_eq_true h
theorem pay_2_39 : markTest 44 2430 9 = true := by decide +kernel
theorem pay_2_45 : markTest 48 2430 13 = true := by decide +kernel
theorem pay_2_49 : markTest 51 2430 16 = true := by decide +kernel
theorem pay_2_52 : markTest 52 2430 19 = true := by decide +kernel
theorem pay_2_53 : faceTest 2 63 49 3380 17 56 98 = true := by decide +kernel
theorem pay_2_64 : faceTest 2 84 49 3380 17 56 88 = true := by decide +kernel
theorem pay_2_85 : faceTest 2 109 49 3380 17 56 62 = true := by decide +kernel
theorem pay_2_110 : faceTest 2 134 49 3380 17 56 56 = true := by decide +kernel
theorem pay_3_39 : markTest 44 1650 9 = true := by decide +kernel
theorem pay_3_45 : markTest 48 1650 13 = true := by decide +kernel
theorem pay_3_49 : markTest 51 1650 16 = true := by decide +kernel
theorem pay_3_52 : markTest 52 1650 11 = true := by decide +kernel
theorem pay_3_53 : markTest 63 1650 11 = true := by decide +kernel
theorem pay_3_64 : faceTest 3 71 68 3450 11 56 74 = true := by decide +kernel
theorem pay_3_72 : faceTest 3 84 68 3450 11 56 68 = true := by decide +kernel
theorem pay_3_85 : faceTest 3 100 68 3450 11 56 62 = true := by decide +kernel
theorem pay_3_101 : faceTest 3 129 68 3450 11 56 56 = true := by decide +kernel
theorem pay_4_39 : markTest 44 1650 9 = true := by decide +kernel
theorem pay_4_45 : markTest 48 1650 13 = true := by decide +kernel
theorem pay_4_49 : markTest 51 1650 16 = true := by decide +kernel
theorem pay_4_52 : markTest 52 1650 7 = true := by decide +kernel
theorem pay_4_53 : markTest 63 1650 7 = true := by decide +kernel
theorem pay_4_64 : faceTest 4 71 45 2410 7 56 74 = true := by decide +kernel
theorem pay_4_72 : faceTest 4 84 45 2410 7 56 68 = true := by decide +kernel
theorem pay_4_85 : faceTest 4 100 45 2410 7 56 60 = true := by decide +kernel
theorem pay_4_101 : faceTest 4 111 45 2410 7 56 56 = true := by decide +kernel
theorem pay_5_39 : markTest 44 2430 9 = true := by decide +kernel
theorem pay_5_45 : markTest 48 2430 13 = true := by decide +kernel
theorem pay_5_49 : markTest 51 2430 16 = true := by decide +kernel
theorem pay_5_52 : markTest 52 2430 4 = true := by decide +kernel
theorem pay_5_53 : markTest 63 1650 3 = true := by decide +kernel
theorem pay_5_64 : faceTest 5 64 43 2192 3 52 74 = true := by decide +kernel
theorem pay_5_65 : faceTest 5 66 43 2192 3 52 74 = true := by decide +kernel
theorem pay_5_67 : faceTest 5 67 43 2192 3 52 72 = true := by decide +kernel
theorem pay_5_68 : faceTest 5 71 43 2192 3 52 70 = true := by decide +kernel
theorem pay_5_72 : faceTest 5 84 60 2620 3 52 66 = true := by decide +kernel
theorem pay_5_85 : faceTest 5 100 60 2568 3 52 58 = true := by decide +kernel
theorem pay_5_101 : faceTest 5 105 60 2568 3 52 52 = true := by decide +kernel
theorem pay_5_106 : faceTest 5 107 0 1002 3 52 52 = true := by decide +kernel
theorem pay_6_39 : markTest 44 1650 9 = true := by decide +kernel
theorem pay_6_45 : markTest 48 1650 13 = true := by decide +kernel
theorem pay_6_49 : markTest 51 1650 16 = true := by decide +kernel
theorem pay_6_52 : markTest 52 1650 1 = true := by decide +kernel
theorem pay_6_53 : markTest 63 1650 1 = true := by decide +kernel
theorem pay_6_64 : faceTest 6 64 0 965 1 47 50 = true := by decide +kernel

#print axioms pay_2_64
#print axioms face_pay
open Research6966 Research6969 Leaf6990
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Lower6960.Far6978RescueGeometry (Model Family)
open MiddlePacket6990 Koala6978.ShaveS2Core
open scoped Classical
variable {u : P1.Words} {del : Finset K1.I} {M : Model u del} {Γ : Finset K1.K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

theorem close_mark {P : Packet F Crt} {G : Pade.Row SeedField} {H J : Equation}
    (N : PadeNativeQuotient.Native G)
    (S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J)
    (hi : M.overhead.toNat ≤ 2619) {l w c b o : ℕ}
    (lower : l ≤ K1_14_2_2_2_1.seedDegree N.poly)
    (upper : ∀ z, PadeNativeQuotient.axis N.poly z ≤ w)
    (cert : Half6990.Segment N.poly H l w 0 c (l-w))
    (hn : H ≠ 0) (grade : P.projected.natDegree ≤ b) (small : b ≤ 63)
    (off : J.natDegree ≤ o) (ok : markTest b c o = true) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  have cap := Half6990.directional lower upper cert 1
  rw [Nat.zero_mul,Nat.add_zero] at cap
  have eq := S.degree
  have le : S.onEq.natDegree ≤ b-J.natDegree := by omega
  have mono : grossH S.onEq.natDegree ≤ grossH (b-J.natDegree) :=
    Nat.mul_le_mul_left _ (max_le_max (coeffP_mono le) (Nat.mul_le_mul_left _ le))
  have on := marked_on S hi (by omega) hn cap
  have mul := Nat.mul_le_mul_right c mono
  have bill := mark_pay ok off
  unfold markedPay at bill
  omega
theorem close_face {P : Packet F Crt} {G : Pade.Row SeedField} {H J : Equation}
    (N : PadeNativeQuotient.Native G)
    (S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J)
    (gp : G.primitive) (nl : 2 ≤ G.graphDegree)
    (seen : NativeWitnessBank.witnessed N (NearBook.owning N.poly P.parents) H)
    (hi : M.overhead.toNat ≤ 2619) {l w r c b o low high : ℕ}
    (lower : l ≤ K1_14_2_2_2_1.seedDegree N.poly)
    (upper : ∀ z, PadeNativeQuotient.axis N.poly z ≤ w)
    (cert : Half6990.Segment N.poly H l w r c (l-w))
    (grade : P.projected.natDegree ≤ b) (off : J.natDegree ≤ o)
    (sl : low ≤ K1_14_2_2_2_1.seedDegree N.poly) (sh : K1_14_2_2_2_1.seedDegree N.poly ≤ high)
    (wp : 0<low) (char : (2*G.graphDegree-1)*high < K1.p)
    (ok : faceTest G.graphDegree b r c o low high = true) :
    S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812 := by
  have cap := Half6990.surface lower upper cert
  have pay := face_pay ok sl sh off
  unfold surfacePay at pay
  have on := surface_on N S gp nl seen hi (wp.trans_le sl) le_rfl
    ((Nat.mul_le_mul_left _ sh).trans_lt char) grade (Nat.le_sub_of_add_le cap)
  exact (Nat.add_le_add_right (Nat.add_le_add_right on _) _).trans pay
#print axioms close_face
#print axioms close_mark
end Koala6978.Band78A1.MiddleGross6990
