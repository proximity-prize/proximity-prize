/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Fibre87
import ProximityPrize.SubmissionLower.SuffixTrace93
import ProximityPrize.SubmissionLower.SuffixEqualRank93
import ProximityPrize.SubmissionLower.Layer89Data
import ProximityPrize.SubmissionLower.SuffixFour93
import ProximityPrize.SubmissionLower.Basis91

/-!
One rank bill for the nondual early batch at agreement 179506.
The factor and section arguments are adapted from gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The aggregate contact
argument is due to Codex GPT-6. We use seventeen joint probes at order ten.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRankAggregate93
noncomputable section

open Polynomial Finset
open K1 (I p)
open K1_14 (L Jet Shape Seeds Equation seedHasse)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual mass orderOn sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree seedDegree_le)
open P1_7_4_1 (caps_iff own_caps ownShape own_J_le_B hasse_power irreducible_cut)
open Layer89 (band Force)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open GateMath93 (Check93 cover93 request93)
open Research6969.PhysicalWindow (Cover)
open Koala6978.Band78A1.Banks (bank_ok_fast)
open _root_.Band78A1.Early80 (System)
open scoped Classical Polynomial

abbrev rankBank : P1_7.Bank := ⟨⟨271,376,84,4109⟩,620337561600,573622873⟩

theorem rankGood : P3_7_1.BankOK rankBank :=
  bank_ok_fast 271 376 84 4109 620337561600 573622873 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

abbrev rankShape : Shape := rankBank.shape
abbrev earlyShape : Shape := ⟨185,257,57,3131⟩

abbrev Rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) :=
  band Crt word rankShape (cutoffCount rankShape 179506 h 9) 2905

theorem row_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {Q : Jet} (row : Rows Crt word Q) : RowCaps Q rankShape :=
  K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ row)

private theorem rank_width : WidthGuard rankBank 179506 2412 9 := by
  unfold WidthGuard
  decide +kernel

private theorem gate14 :
    Cover (Check93 (request93 rankBank 9 14 14 1370) 2905 2905)
      2669 2412 [2427, 2520, 2669] := by
  apply cover93
  decide +kernel

private theorem gate22 :
    Cover (Check93 (request93 rankBank 9 22 22 1184) 2905 2905)
      2669 2412 [2425, 2507, 2669] := by
  apply cover93
  decide +kernel

private theorem gate24 :
    Cover (Check93 (request93 rankBank 9 24 24 1118) 2905 2905)
      2669 2412 [2425, 2506, 2669] := by
  apply cover93
  decide +kernel

private theorem gate25 :
    Cover (Check93 (request93 rankBank 9 25 25 1064) 2905 2905)
      2669 2412 [2423, 2493, 2669] := by
  apply cover93
  decide +kernel

private theorem gate26 :
    Cover (Check93 (request93 rankBank 9 26 26 1018) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate27 :
    Cover (Check93 (request93 rankBank 9 27 27 979) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate28 :
    Cover (Check93 (request93 rankBank 9 28 28 945) 2905 2905)
      2669 2412 [2423, 2493, 2669] := by
  apply cover93
  decide +kernel

private theorem gate29 :
    Cover (Check93 (request93 rankBank 9 29 29 890) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate31 :
    Cover (Check93 (request93 rankBank 9 31 31 797) 2905 2905)
      2669 2412 [2422, 2486, 2669] := by
  apply cover93
  decide +kernel

private theorem gate36 :
    Cover (Check93 (request93 rankBank 9 36 36 583) 2905 2905)
      2669 2412 [2426, 2514, 2669] := by
  apply cover93
  decide +kernel

private theorem gate60 :
    Cover (Check93 (request93 rankBank 9 60 0 1333) 2905 2905)
      2669 2412 [2424, 2499, 2669] := by
  apply cover93
  decide +kernel

private theorem gate95 :
    Cover (Check93 (request93 rankBank 9 95 0 1143) 2905 2905)
      2669 2412 [2423, 2493, 2669] := by
  apply cover93
  decide +kernel

private theorem gate105 :
    Cover (Check93 (request93 rankBank 9 105 0 1054) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate112 :
    Cover (Check93 (request93 rankBank 9 112 0 996) 2905 2905)
      2669 2412 [2423, 2493, 2669] := by
  apply cover93
  decide +kernel

private theorem gate118 :
    Cover (Check93 (request93 rankBank 9 118 0 927) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate127 :
    Cover (Check93 (request93 rankBank 9 127 0 822) 2905 2905)
      2669 2412 [2423, 2492, 2669] := by
  apply cover93
  decide +kernel

private theorem gate148 :
    Cover (Check93 (request93 rankBank 9 148 0 581) 2905 2905)
      2669 2412 [2426, 2514, 2669] := by
  apply cover93
  decide +kernel

theorem factor_cap {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {f : Jet}
    (ir : Irreducible f) (seed : UsesSeed f) (cap : RowCaps f rankShape)
    (all : ∀ Q, Rows Crt word Q → f ∣ Q) :
    SuffixEqualRank93.Paid earlyShape rankShape f := by
  have force := Layer89.forced (by omega : 0 < h)
    (by decide : rankShape.U < p) ir seed all
  have bound {a j d : ℕ} {ends : List ℕ}
      (cert : Cover (Check93 (request93 rankBank 9 a j d) 2905 2905) 2669 2412 ends)
      (tail : Layer89.Tail (request93 rankBank 9 a j d))
      (ha : a ≤ jetDegree f) (hj : j ≤ f.natDegree) : seedDegree f < d := by
    by_contra! big
    exact SuffixRetain93.excludeRectangle cert rankGood (by decide) (by decide) (by decide)
      (by decide) (by decide) rank_width tail (by decide) (by decide)
      lo hi (by omega) Crt word ir.ne_zero force ⟨ha,hj,big⟩
  have jd : f.natDegree ≤ jetDegree f := own_J_le_B ir.ne_zero
  have sx : f.natDegree ≤ 84 := (caps_iff ..).mp cap 1
  have bx : jetDegree f ≤ 376 := (caps_iff ..).mp cap 0
  have du : seedDegree f ≤ 4109 := (caps_iff ..).mp cap 2
  constructor
  · rcases lt_or_ge f.natDegree 14 with sm | ge14
    · exact SuffixEqualRank93.corner (D := 4109) (xx := 13) du
        (Nat.le_of_lt_succ sm) (by decide)
    have d14 : seedDegree f ≤ 1369 := Nat.le_of_lt_succ
      (bound gate14 (by decide) (ge14.trans jd) ge14)
    rcases lt_or_ge f.natDegree 22 with sm | ge22
    · exact SuffixEqualRank93.corner (D := 1369) (xx := 21) d14
        (Nat.le_of_lt_succ sm) (by decide)
    have d22 : seedDegree f ≤ 1183 := Nat.le_of_lt_succ
      (bound gate22 (by decide) (ge22.trans jd) ge22)
    rcases lt_or_ge f.natDegree 24 with sm | ge24
    · exact SuffixEqualRank93.corner (D := 1183) (xx := 23) d22
        (Nat.le_of_lt_succ sm) (by decide)
    have d24 : seedDegree f ≤ 1117 := Nat.le_of_lt_succ
      (bound gate24 (by decide) (ge24.trans jd) ge24)
    rcases lt_or_ge f.natDegree 25 with sm | ge25
    · exact SuffixEqualRank93.corner (D := 1117) (xx := 24) d24
        (Nat.le_of_lt_succ sm) (by decide)
    have d25 : seedDegree f ≤ 1063 := Nat.le_of_lt_succ
      (bound gate25 (by decide) (ge25.trans jd) ge25)
    rcases lt_or_ge f.natDegree 26 with sm | ge26
    · exact SuffixEqualRank93.corner (D := 1063) (xx := 25) d25
        (Nat.le_of_lt_succ sm) (by decide)
    have d26 : seedDegree f ≤ 1017 := Nat.le_of_lt_succ
      (bound gate26 (by decide) (ge26.trans jd) ge26)
    rcases lt_or_ge f.natDegree 27 with sm | ge27
    · exact SuffixEqualRank93.corner (D := 1017) (xx := 26) d26
        (Nat.le_of_lt_succ sm) (by decide)
    have d27 : seedDegree f ≤ 978 := Nat.le_of_lt_succ
      (bound gate27 (by decide) (ge27.trans jd) ge27)
    rcases lt_or_ge f.natDegree 28 with sm | ge28
    · exact SuffixEqualRank93.corner (D := 978) (xx := 27) d27
        (Nat.le_of_lt_succ sm) (by decide)
    have d28 : seedDegree f ≤ 944 := Nat.le_of_lt_succ
      (bound gate28 (by decide) (ge28.trans jd) ge28)
    rcases lt_or_ge f.natDegree 29 with sm | ge29
    · exact SuffixEqualRank93.corner (D := 944) (xx := 28) d28
        (Nat.le_of_lt_succ sm) (by decide)
    have d29 : seedDegree f ≤ 889 := Nat.le_of_lt_succ
      (bound gate29 (by decide) (ge29.trans jd) ge29)
    rcases lt_or_ge f.natDegree 31 with sm | ge31
    · exact SuffixEqualRank93.corner (D := 889) (xx := 30) d29
        (Nat.le_of_lt_succ sm) (by decide)
    have d31 : seedDegree f ≤ 796 := Nat.le_of_lt_succ
      (bound gate31 (by decide) (ge31.trans jd) ge31)
    rcases lt_or_ge f.natDegree 36 with sm | ge36
    · exact SuffixEqualRank93.corner (D := 796) (xx := 35) d31
        (Nat.le_of_lt_succ sm) (by decide)
    have d36 : seedDegree f ≤ 582 := Nat.le_of_lt_succ
      (bound gate36 (by decide) (ge36.trans jd) ge36)
    exact SuffixEqualRank93.corner (D := 582) (xx := 84) d36 sx (by decide)
  · rcases lt_or_ge (jetDegree f) 60 with sm | ge60
    · exact SuffixEqualRank93.corner (D := 4109) (xx := 59) du
        (Nat.le_of_lt_succ sm) (by decide)
    have d60 : seedDegree f ≤ 1332 := Nat.le_of_lt_succ
      (bound gate60 (by decide) ge60 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 95 with sm | ge95
    · exact SuffixEqualRank93.corner (D := 1332) (xx := 94) d60
        (Nat.le_of_lt_succ sm) (by decide)
    have d95 : seedDegree f ≤ 1142 := Nat.le_of_lt_succ
      (bound gate95 (by decide) ge95 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 105 with sm | ge105
    · exact SuffixEqualRank93.corner (D := 1142) (xx := 104) d95
        (Nat.le_of_lt_succ sm) (by decide)
    have d105 : seedDegree f ≤ 1053 := Nat.le_of_lt_succ
      (bound gate105 (by decide) ge105 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 112 with sm | ge112
    · exact SuffixEqualRank93.corner (D := 1053) (xx := 111) d105
        (Nat.le_of_lt_succ sm) (by decide)
    have d112 : seedDegree f ≤ 995 := Nat.le_of_lt_succ
      (bound gate112 (by decide) ge112 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 118 with sm | ge118
    · exact SuffixEqualRank93.corner (D := 995) (xx := 117) d112
        (Nat.le_of_lt_succ sm) (by decide)
    have d118 : seedDegree f ≤ 926 := Nat.le_of_lt_succ
      (bound gate118 (by decide) ge118 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 127 with sm | ge127
    · exact SuffixEqualRank93.corner (D := 926) (xx := 126) d118
        (Nat.le_of_lt_succ sm) (by decide)
    have d127 : seedDegree f ≤ 821 := Nat.le_of_lt_succ
      (bound gate127 (by decide) ge127 (Nat.zero_le _))
    rcases lt_or_ge (jetDegree f) 148 with sm | ge148
    · exact SuffixEqualRank93.corner (D := 821) (xx := 147) d127
        (Nat.le_of_lt_succ sm) (by decide)
    have d148 : seedDegree f ≤ 580 := Nat.le_of_lt_succ
      (bound gate148 (by decide) ge148 (Nat.zero_le _))
    exact SuffixEqualRank93.corner (D := 580) (xx := 376) d148 bx (by decide)

theorem batch {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {S : Finset (Ideal Ambient)} {P : Jet}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (system : System S earlyShape)
    (tests : ∀ Q, Rows Crt word Q → ∀ J ∈ S, Native J 10 Q)
    (nz : P ≠ 0) (cap : RowCaps P rankShape)
    (seed : ∀ f : Jet, Irreducible f → f ∣ P → ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (contact : ∀ J ∈ S, Native J 10 P) :
    mass S 1 ≤ 69031 ∧ mass S 2 ≤ 308996 := by
  have data : SuffixEqualRank93.Data S 10 rankShape earlyShape rankShape (Rows Crt word) :=
    ⟨live,system,tests,fun _ r => row_caps Crt word r,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,
      fun _ ir uses _ fc all => factor_cap lo hi Crt word ir uses fc all⟩
  have first := SuffixEqualRank93.batch data nz cap seed contact 1 (Or.inl rfl)
  have second := SuffixEqualRank93.batch data nz cap seed contact 2 (Or.inr rfl)
  change 10 * mass S 1 ≤ 4109 * 84 + 4109 * 84 at first
  change 10 * mass S 2 ≤ 4109 * 376 + 4109 * 376 at second
  omega

#print axioms factor_cap
#print axioms batch

end
end Koala6978.Band78A1.SuffixRankAggregate93
