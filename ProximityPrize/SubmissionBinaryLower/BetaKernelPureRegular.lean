import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 10000000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace PureRegularRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z)))), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) (n 1 z z) z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n (-1) z z)))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r3 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))), .le⟩
def r4 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) (n 0 z (n 10485760 z z))) (n 0 (n 0 z (n (-1048576) z z)) z)) (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) (n 0 (n 0 z (n 1048576 z z)) (n 0 z (n 8388608 z (n (-4194304) z z)))))), .le⟩
def r5 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z), .le⟩
def r6 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r7 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z), .le⟩
def r8 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 1 z z) z) (n 0 z (n 0 z (n (-2097152) z z)))), .eq⟩
def r10 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) (n 0 (n 1 z z) z)), .eq⟩
def r11 : Row := ⟨(n 0 (n 1 z z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048575) z z)))))), .eq⟩
def r12 : Row := ⟨(n (-1069545) (n 1 (n 0 z (n 0 (n 2097152 z z) z)) (n 0 z (n 0 (n (-6291456) z z) z))) (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 0 z (n 0 (n (-10485760) z z) z)))), .le⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 1 z z)), .le⟩
def r14 : Row := ⟨(n 57671610 (n (-19) (n (-14) (n 0 (n 8388608 z z) z) z) (n (-10) (n 0 (n 71303168 (n (-10485760) z z) z) z) (n 0 (n 31457280 z z) z))) (n 15 (n (-10) (n 0 (n 33554432 (n (-6291456) z z) z) z) (n 0 (n 10485760 z z) z)) (n (-10) (n 0 (n 0 (n (-10485760) z z) z) z) (n 8388608 (n 52428800 z z) z)))), .le⟩
def r15 : Row := ⟨(n 5242874 (n (-1) z z) z), .le⟩
def r16 : Row := ⟨(n 5242874 (n (-1) z z) (n 1 z z)), .le⟩
def r17 : Row := ⟨(n 0 (n 0 (n (-1) z z) z) z), .le⟩
def r18 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r19 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r20 : Row := ⟨(n (-29999) (n 0 z (n 3 z z)) (n 0 z (n 1 z z))), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n (-1) (n 1 z z) z) z) (n 0 (n (-1) z z) z)), .eq⟩
def r22 : Row := ⟨(n 5242874 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .eq⟩
def r23 : Row := ⟨(n (-1048576) (n 0 (n 0 (n 4 z z) z) z) (n 0 (n 0 (n 3 z z) z) z)), .lt⟩
def r24 : Row := ⟨(n 0 (n 0 z (n 0 (n 1 z z) z)) z), .eq⟩
def r25 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 0 z (n 0 (n 1 z z) z))), .eq⟩
def r26 : Row := ⟨(n 2097152 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z))), .eq⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) (n (-5242880) z z)) z) z) (n 0 (n 0 (n 0 z (n (-2097152) z z)) (n 1 z z)) (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r28 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 (n 0 z (n 2 z z)) (n 0 (n (-1) z z) z))), .eq⟩
def r29 : Row := ⟨(n 2097152 (n 0 (n 0 (n 0 z (n (-1048576) z z)) (n 0 z (n (-2097152) z z))) (n 0 z (n 1 z z))) (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r30 : Row := ⟨(n 0 (n 0 (n (-4) (n (-9) z z) z) (n 27 z (n (-10) z z))) (n 0 z (n 0 (n 3 z z) z))), .le⟩
def r31 : Row := ⟨(n 356161991 (n 0 (n (-214) z z) (n 938 z z)) (n 0 (n (-214) z z) (n (-214) z z))), .lt⟩
def r32 : Row := ⟨(n 1201747786 (n 0 (n (-3354) z z) (n 0 (n 184 z z) z)) (n (-4953) (n (-3354) z z) (n (-3354) z z))), .lt⟩
def r33 : Row := ⟨(n 1201747787 (n 0 (n (-3354) z z) (n 0 (n 184 z z) z)) (n (-4952) (n (-3354) (n (-1) z z) z) (n (-3354) z z))), .lt⟩
def r34 : Row := ⟨(n (-343726864050) (n 0 (n 3062315 z z) (n (-1548125) (n 1644 z z) z)) (n (-169801) (n 1531030 (n 1363823 z z) z) (n 19 z z))), .le⟩
def r35 : Row := ⟨(n 361404866 (n (-1) (n (-214) z z) (n 938 z z)) (n 0 (n (-214) z z) (n (-214) z z))), .lt⟩
def r36 : Row := ⟨(n (-978644384432373122594) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z)) (n 0 (n 243873668698644 z z) (n 3114141268 z z))), .le⟩
def r37 : Row := ⟨(n (-244658530062681084636) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z)) (n 0 (n 60969174331867 z z) (n 1614543223 z z))), .le⟩
def r38 : Row := ⟨(n (-1957288756333226740818) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z)) (n 0 (n 487747334274488 z z) (n 6228282536 z z))), .le⟩
def r39 : Row := ⟨(n (-1957268227969929172718) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z)) (n 0 (n 487753391532136 z z) (n 12916345784 z z))), .le⟩
end PureRegularRowTable
namespace pureRegular
open PureRegularRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 31) || [31,32].contains i
def active0_1 (i : ℕ) : Bool := (i < 31) || [31,33].contains i
def active0_2 (i : ℕ) : Bool := (i < 31) || [31,34].contains i
def active1_0 (i : ℕ) : Bool := (i < 31) || [32,35].contains i
def active1_1 (i : ℕ) : Bool := (i < 31) || [33,35].contains i
def active1_2 (i : ℕ) : Bool := (i < 31) || [34,35].contains i
def active2_0 (i : ℕ) : Bool := (i < 31) || [32,36].contains i
def active2_1 (i : ℕ) : Bool := (i < 31) || [33,36].contains i
def active2_2 (i : ℕ) : Bool := (i < 31) || [34,36].contains i
def active3_0 (i : ℕ) : Bool := (i < 31) || [32,37].contains i
def active3_1 (i : ℕ) : Bool := (i < 31) || [33,37].contains i
def active3_2 (i : ℕ) : Bool := (i < 31) || [34,37].contains i
def active4_0 (i : ℕ) : Bool := (i < 31) || [32,38].contains i
def active4_1 (i : ℕ) : Bool := (i < 31) || [33,38].contains i
def active4_2 (i : ℕ) : Bool := (i < 31) || [34,38].contains i
def active5_0 (i : ℕ) : Bool := (i < 31) || [32,39].contains i
def active5_1 (i : ℕ) : Bool := (i < 31) || [33,39].contains i
def active5_2 (i : ℕ) : Bool := (i < 31) || [34,39].contains i
def active (branch : Fin 18) : ℕ → Bool := ![active0_0, active0_1, active0_2, active1_0, active1_1, active1_2, active2_0, active2_1, active2_2, active3_0, active3_1, active3_2, active4_0, active4_1, active4_2, active5_0, active5_1, active5_2] branch
def Satisfies (branch : Fin 18) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 31
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 2537676378628414448721054400512
def mw1 : ℤ := 1691784252418942965814036267008
def mw2 : ℤ := -4033527976081235327277270
def mw3 : ℤ := 3357947789814143762786550
def mw4 : ℤ := -6715895579628287525573100
def mw5 : ℤ := 183125633470
def mw6 : ℤ := 7612307845369383867469082394624
def mw7 : ℤ := 5074871896912922578312721596416
def mw8 : ℤ := -12099437467844301648885540
def mw9 : ℤ := 10069864550196634095014850
def mw10 : ℤ := 549220662575
def mw11 : ℤ := -127495487773357133148678300
def mw12 : ℤ := 63747743886678566574339150
def mw13 : ℤ := 634491119101945306075644297216
def mw14 : ℤ := 422994079401296870717096198144
def mw15 : ℤ := 839465599543636661781900
def mw16 : ℤ := 1903292996303577459434226450432
def mw17 : ℤ := 1268861997535718306289484300288
def mw18 : ℤ := 2517402094229328741021675
def mw19 : ℤ := 15938110913021939566502325
def mw20 : ℤ := 5075352724767738517939053133824
def mw21 : ℤ := 3383568483178492345292702089216
def mw22 : ℤ := 6715895536626909639070350
def mw23 : ℤ := 15224615593280729429700035739648
def mw24 : ℤ := 10149743728853819619800023826432
def mw25 : ℤ := 20139728971440084433255950
def mw26 : ℤ := -254990973914313402840020100
def mw27 : ℤ := 127495486957156701420010050
def mw28 : ℤ := 5075928920326472069102098710528
def mw29 : ℤ := 3383952613550981379401399140352
def mw30 : ℤ := 6715724753347715407752450
def mw31 : ℤ := 15226343872970581370235682553856
def mw32 : ℤ := 10150895915313720913490455035904
def mw33 : ℤ := 20139216624881446171399650
def mw34 : ℤ := -255009772975950169606700700
def mw35 : ℤ := 127504886487975084803350350
def wb0 : Weights := [(15,321),(18,3160),(20,428),(21,-428),(22,-321),(23,107)]
def wb0q : List (ℤ × Form) := [(321,PureRegularRowTable.r15.form),(3160,PureRegularRowTable.r18.form),(428,PureRegularRowTable.r20.form),(-428,PureRegularRowTable.r21.form),(-321,PureRegularRowTable.r22.form),(107,PureRegularRowTable.r23.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(31,2)]
def wb1q : List (ℤ × Form) := [(2,PureRegularRowTable.r31.form)]
theorem wb1_scan_active0_0 : scanOk active0_0 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0_0 : valid rows active0_0 wb1 = true := (scan_valid_pairs rows active0_0 wb1 wb1q wb1_scan_active0_0).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active0_0 wb1 wb1q wb1_scan_active0_0).2
theorem wb1_scan_active0_1 : scanOk active0_1 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0_1 : valid rows active0_1 wb1 = true := (scan_valid_pairs rows active0_1 wb1 wb1q wb1_scan_active0_1).1
def wb2 : Weights := [(15,319),(18,3160),(20,428),(21,-428),(22,-321),(23,107)]
def wb2q : List (ℤ × Form) := [(319,PureRegularRowTable.r15.form),(3160,PureRegularRowTable.r18.form),(428,PureRegularRowTable.r20.form),(-428,PureRegularRowTable.r21.form),(-321,PureRegularRowTable.r22.form),(107,PureRegularRowTable.r23.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(35,2)]
def wb3q : List (ℤ × Form) := [(2,PureRegularRowTable.r35.form)]
theorem wb3_scan_active1_0 : scanOk active1_0 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active1_0 : valid rows active1_0 wb3 = true := (scan_valid_pairs rows active1_0 wb3 wb3q wb3_scan_active1_0).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active1_0 wb3 wb3q wb3_scan_active1_0).2
theorem wb3_scan_active1_1 : scanOk active1_1 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active1_1 : valid rows active1_1 wb3 = true := (scan_valid_pairs rows active1_1 wb3 wb3q wb3_scan_active1_1).1

namespace case0_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_0 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    587286778 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active0_0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case0_0
namespace case0_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_1 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    587286778 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active0_1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case0_1
namespace case0_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_2 i = true → Holds x i
private def b0w : Weights := [(15,127760354),(16,18168707),(17,163847495),(18,1043858226),(20,163818177),(22,-145929061)]
private def b0wq : List (ℤ × Form) := [(127760354,PureRegularRowTable.r15.form),(18168707,PureRegularRowTable.r16.form),(163847495,PureRegularRowTable.r17.form),(1043858226,PureRegularRowTable.r18.form),(163818177,PureRegularRowTable.r20.form),(-145929061,PureRegularRowTable.r22.form)]
private theorem b0w_scan_active0_2 : scanOk active0_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_2 : valid rows active0_2 b0w = true := (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan_active0_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan_active0_2).2
private def b1w : Weights := [(24,-175908),(31,765515),(34,107)]
private def b1wq : List (ℤ × Form) := [(-175908,PureRegularRowTable.r24.form),(765515,PureRegularRowTable.r31.form),(107,PureRegularRowTable.r34.form)]
private theorem b1w_scan_active0_2 : scanOk active0_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_2 : valid rows active0_2 b1w = true := (scan_valid_pairs rows active0_2 b1w b1wq b1w_scan_active0_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_2 b1w b1wq b1w_scan_active0_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    230954190595192 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_2, b1w_valid_active0_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0_2
namespace case1_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_0 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    587286780 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active1_0⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case1_0
namespace case1_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_1 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    587286780 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active1_1⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case1_1
namespace case1_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_2 i = true → Holds x i
private def b0w : Weights := [(15,126994839),(16,18168707),(17,163847495),(18,1043858226),(20,163818177),(22,-145929061)]
private def b0wq : List (ℤ × Form) := [(126994839,PureRegularRowTable.r15.form),(18168707,PureRegularRowTable.r16.form),(163847495,PureRegularRowTable.r17.form),(1043858226,PureRegularRowTable.r18.form),(163818177,PureRegularRowTable.r20.form),(-145929061,PureRegularRowTable.r22.form)]
private theorem b0w_scan_active1_2 : scanOk active1_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_2 : valid rows active1_2 b0w = true := (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan_active1_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan_active1_2).2
private def b1w : Weights := [(24,-175908),(34,107),(35,765515)]
private def b1wq : List (ℤ × Form) := [(-175908,PureRegularRowTable.r24.form),(107,PureRegularRowTable.r34.form),(765515,PureRegularRowTable.r35.form)]
private theorem b1w_scan_active1_2 : scanOk active1_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_2 : valid rows active1_2 b1w = true := (scan_valid_pairs rows active1_2 b1w b1wq b1w_scan_active1_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_2 b1w b1wq b1w_scan_active1_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    230954191360707 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_2, b1w_valid_active1_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1_2
namespace case2_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_0 i = true → Holds x i
private def b0w : Weights := [(0,9304813388304186311977199468544),(1,mw0),(2,mw1),(3,mw1),(4,6715895579628287525573100),(5,15226058271770486692326326403072),(6,4229460631047357414535090667520),(8,mw0),(9,mw2),(10,mw2),(11,-26863607937646086242435072)]
private def b0wq : List (ℤ × Form) := [(9304813388304186311977199468544,PureRegularRowTable.r0.form),(mw0,PureRegularRowTable.r1.form),(mw1,PureRegularRowTable.r2.form),(mw1,PureRegularRowTable.r3.form),(6715895579628287525573100,PureRegularRowTable.r4.form),(15226058271770486692326326403072,PureRegularRowTable.r5.form),(4229460631047357414535090667520,PureRegularRowTable.r6.form),(mw0,PureRegularRowTable.r8.form),(mw2,PureRegularRowTable.r9.form),(mw2,PureRegularRowTable.r10.form),(-26863607937646086242435072,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active2_0 : scanOk active2_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_0 : valid rows active2_0 b0w = true := (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan_active2_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan_active2_0).2
private def b1w : Weights := [(12,2016763988040617663638635),(13,mw3),(14,403352797608123532727727),(17,29636142126716952352658912),(18,87259052265114498972985340),(20,10403891703591146268618500),(21,30221530108327293865078950)]
private def b1wq : List (ℤ × Form) := [(2016763988040617663638635,PureRegularRowTable.r12.form),(mw3,PureRegularRowTable.r13.form),(403352797608123532727727,PureRegularRowTable.r14.form),(29636142126716952352658912,PureRegularRowTable.r17.form),(87259052265114498972985340,PureRegularRowTable.r18.form),(10403891703591146268618500,PureRegularRowTable.r20.form),(30221530108327293865078950,PureRegularRowTable.r21.form)]
private theorem b1w_scan_active2_0 : scanOk active2_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_0 : valid rows active2_0 b1w = true := (scan_valid_pairs rows active2_0 b1w b1wq b1w_scan_active2_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_0 b1w b1wq b1w_scan_active2_0).2
private def b2w : Weights := [(24,-349508603820759822871240),(25,mw4),(26,mw3),(27,mw4),(28,mw3),(29,33579477898141437627865500),(30,mw3),(32,1899503281634564254735)]
private def b2wq : List (ℤ × Form) := [(-349508603820759822871240,PureRegularRowTable.r24.form),(mw4,PureRegularRowTable.r25.form),(mw3,PureRegularRowTable.r26.form),(mw4,PureRegularRowTable.r27.form),(mw3,PureRegularRowTable.r28.form),(33579477898141437627865500,PureRegularRowTable.r29.form),(mw3,PureRegularRowTable.r30.form),(1899503281634564254735,PureRegularRowTable.r32.form)]
private theorem b2w_scan_active2_0 : scanOk active2_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_0 : valid rows active2_0 b2w = true := (scan_valid_pairs rows active2_0 b2w b2wq b2w_scan_active2_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_0 b2w b2wq b2w_scan_active2_0).2
private def b3w : Weights := [(36,mw5)]
private def b3wq : List (ℤ × Form) := [(mw5,PureRegularRowTable.r36.form)]
private theorem b3w_scan_active2_0 : scanOk active2_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_0 : valid rows active2_0 b3w = true := (scan_valid_pairs rows active2_0 b3w b3wq b3w_scan_active2_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_0 b3w b3wq b3w_scan_active2_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1050108110688265115487777013069 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_0, b1w_valid_active2_0, b2w_valid_active2_0, b3w_valid_active2_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_0
namespace case2_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_1 i = true → Holds x i
private def b0w : Weights := [(0,27911795433021074180719968780288),(1,mw6),(2,mw7),(3,mw7),(4,20139729100393268190029700),(5,45673847072216303204814494367744),(6,12687179742282306445781803991040),(8,mw6),(9,mw8),(10,mw8),(11,-80558993228615870436081664)]
private def b0wq : List (ℤ × Form) := [(27911795433021074180719968780288,PureRegularRowTable.r0.form),(mw6,PureRegularRowTable.r1.form),(mw7,PureRegularRowTable.r2.form),(mw7,PureRegularRowTable.r3.form),(20139729100393268190029700,PureRegularRowTable.r4.form),(45673847072216303204814494367744,PureRegularRowTable.r5.form),(12687179742282306445781803991040,PureRegularRowTable.r6.form),(mw6,PureRegularRowTable.r8.form),(mw8,PureRegularRowTable.r9.form),(mw8,PureRegularRowTable.r10.form),(-80558993228615870436081664,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active2_1 : scanOk active2_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_1 : valid rows active2_1 b0w = true := (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan_active2_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan_active2_1).2
private def b1w : Weights := [(12,6049718733922150824442770),(13,mw9),(14,1209943746784430164888554),(17,88886679327287377586473834),(18,261693530387145516089399290),(20,31210529136920724069384010),(21,90628780951769706855133650),(22,5698509844903692764205)]
private def b1wq : List (ℤ × Form) := [(6049718733922150824442770,PureRegularRowTable.r12.form),(mw9,PureRegularRowTable.r13.form),(1209943746784430164888554,PureRegularRowTable.r14.form),(88886679327287377586473834,PureRegularRowTable.r17.form),(261693530387145516089399290,PureRegularRowTable.r18.form),(31210529136920724069384010,PureRegularRowTable.r20.form),(90628780951769706855133650,PureRegularRowTable.r21.form),(5698509844903692764205,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active2_1 : scanOk active2_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_1 : valid rows active2_1 b1w = true := (scan_valid_pairs rows active2_1 b1w b1wq b1w_scan_active2_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_1 b1w b1wq b1w_scan_active2_1).2
private def b2w : Weights := [(24,-1048525811462279468613720),(25,-20139729100393268190029700),(26,mw9),(27,-20139729100393268190029700),(28,mw9),(29,100698645501966340950148500),(30,mw9),(33,5698509844903692764205)]
private def b2wq : List (ℤ × Form) := [(-1048525811462279468613720,PureRegularRowTable.r24.form),(-20139729100393268190029700,PureRegularRowTable.r25.form),(mw9,PureRegularRowTable.r26.form),(-20139729100393268190029700,PureRegularRowTable.r27.form),(mw9,PureRegularRowTable.r28.form),(100698645501966340950148500,PureRegularRowTable.r29.form),(mw9,PureRegularRowTable.r30.form),(5698509844903692764205,PureRegularRowTable.r33.form)]
private theorem b2w_scan_active2_1 : scanOk active2_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_1 : valid rows active2_1 b2w = true := (scan_valid_pairs rows active2_1 b2w b2wq b2w_scan_active2_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_1 b2w b2wq b2w_scan_active2_1).2
private def b3w : Weights := [(36,mw10)]
private def b3wq : List (ℤ × Form) := [(mw10,PureRegularRowTable.r36.form)]
private theorem b3w_scan_active2_1 : scanOk active2_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_1 : valid rows active2_1 b3w = true := (scan_valid_pairs rows active2_1 b3w b3wq b3w_scan_active2_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_1 b3w b3wq b3w_scan_active2_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    3149265262541464456809968952243 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_1, b1w_valid_active2_1, b2w_valid_active2_1, b3w_valid_active2_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_1
namespace case2_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_2 i = true → Holds x i
private def b0w : Weights := [(4,127495487773357133148678300),(7,1801974582107335647732952989696),(11,-509982437450580947470647296)]
private def b0wq : List (ℤ × Form) := [(127495487773357133148678300,PureRegularRowTable.r4.form),(1801974582107335647732952989696,PureRegularRowTable.r7.form),(-509982437450580947470647296,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active2_2 : scanOk active2_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_2 : valid rows active2_2 b0w = true := (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan_active2_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan_active2_2).2
private def b1w : Weights := [(13,62888495447792240906131527),(17,318836431263830140775322905),(18,1143236053039174072019644205),(19,7122359428342516390993),(21,573729694980107099169052350),(22,-505113494779738384163361921)]
private def b1wq : List (ℤ × Form) := [(62888495447792240906131527,PureRegularRowTable.r13.form),(318836431263830140775322905,PureRegularRowTable.r17.form),(1143236053039174072019644205,PureRegularRowTable.r18.form),(7122359428342516390993,PureRegularRowTable.r19.form),(573729694980107099169052350,PureRegularRowTable.r21.form),(-505113494779738384163361921,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active2_2 : scanOk active2_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_2 : valid rows active2_2 b1w = true := (scan_valid_pairs rows active2_2 b1w b1wq b1w_scan_active2_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_2 b1w b1wq b1w_scan_active2_2).2
private def b2w : Weights := [(24,-608881493726011295867988),(25,mw11),(26,mw12),(27,mw11),(28,mw12),(29,637477438866785665743391500),(30,mw12),(34,370365872096113926927)]
private def b2wq : List (ℤ × Form) := [(-608881493726011295867988,PureRegularRowTable.r24.form),(mw11,PureRegularRowTable.r25.form),(mw12,PureRegularRowTable.r26.form),(mw11,PureRegularRowTable.r27.form),(mw12,PureRegularRowTable.r28.form),(637477438866785665743391500,PureRegularRowTable.r29.form),(mw12,PureRegularRowTable.r30.form),(370365872096113926927,PureRegularRowTable.r34.form)]
private theorem b2w_scan_active2_2 : scanOk active2_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_2 : valid rows active2_2 b2w = true := (scan_valid_pairs rows active2_2 b2w b2wq b2w_scan_active2_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_2 b2w b2wq b2w_scan_active2_2).2
private def b3w : Weights := [(36,27425813785)]
private def b3wq : List (ℤ × Form) := [(27425813785,PureRegularRowTable.r36.form)]
private theorem b3w_scan_active2_2 : scanOk active2_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_2 : valid rows active2_2 b3w = true := (scan_valid_pairs rows active2_2 b3w b3wq b3w_scan_active2_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_2 b3w b3wq b3w_scan_active2_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    5069740658088754249528657308706 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_2, b1w_valid_active2_2, b2w_valid_active2_2, b3w_valid_active2_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_2
namespace case3_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_0 i = true → Holds x i
private def b0w : Weights := [(0,2326467436707132788944029089792),(1,mw13),(2,mw14),(3,mw14),(4,1678931199087273323563800),(5,3806946714611671836453865783296),(6,1057485198503242176792740495360),(8,mw13),(9,-1008496473792307068627110),(10,-1008496473792307068627110),(11,-6715731200969455546925056)]
private def b0wq : List (ℤ × Form) := [(2326467436707132788944029089792,PureRegularRowTable.r0.form),(mw13,PureRegularRowTable.r1.form),(mw14,PureRegularRowTable.r2.form),(mw14,PureRegularRowTable.r3.form),(1678931199087273323563800,PureRegularRowTable.r4.form),(3806946714611671836453865783296,PureRegularRowTable.r5.form),(1057485198503242176792740495360,PureRegularRowTable.r6.form),(mw13,PureRegularRowTable.r8.form),(-1008496473792307068627110,PureRegularRowTable.r9.form),(-1008496473792307068627110,PureRegularRowTable.r10.form),(-6715731200969455546925056,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active3_0 : scanOk active3_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_0 : valid rows active3_0 b0w = true := (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan_active3_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan_active3_0).2
private def b1w : Weights := [(12,504248236896153534313555),(13,mw15),(14,100849647379230706862711),(17,7409060684584586620317556),(18,21817026754578107014120340),(20,2601036137730494787650470),(21,7555190395892729956037100)]
private def b1wq : List (ℤ × Form) := [(504248236896153534313555,PureRegularRowTable.r12.form),(mw15,PureRegularRowTable.r13.form),(100849647379230706862711,PureRegularRowTable.r14.form),(7409060684584586620317556,PureRegularRowTable.r17.form),(21817026754578107014120340,PureRegularRowTable.r18.form),(2601036137730494787650470,PureRegularRowTable.r20.form),(7555190395892729956037100,PureRegularRowTable.r21.form)]
private theorem b1w_scan_active3_0 : scanOk active3_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_0 : valid rows active3_0 b1w = true := (scan_valid_pairs rows active3_0 b1w b1wq b1w_scan_active3_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_0 b1w b1wq b1w_scan_active3_0).2
private def b2w : Weights := [(24,-87382737145710861439320),(25,-1678931199087273323563800),(26,mw15),(27,-1678931199087273323563800),(28,mw15),(29,8394655995436366617819000),(30,mw15),(32,474906180139732942605)]
private def b2wq : List (ℤ × Form) := [(-87382737145710861439320,PureRegularRowTable.r24.form),(-1678931199087273323563800,PureRegularRowTable.r25.form),(mw15,PureRegularRowTable.r26.form),(-1678931199087273323563800,PureRegularRowTable.r27.form),(mw15,PureRegularRowTable.r28.form),(8394655995436366617819000,PureRegularRowTable.r29.form),(mw15,PureRegularRowTable.r30.form),(474906180139732942605,PureRegularRowTable.r32.form)]
private theorem b2w_scan_active3_0 : scanOk active3_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_0 : valid rows active3_0 b2w = true := (scan_valid_pairs rows active3_0 b2w b2wq b2w_scan_active3_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_0 b2w b2wq b2w_scan_active3_0).2
private def b3w : Weights := [(37,mw5)]
private def b3wq : List (ℤ × Form) := [(mw5,PureRegularRowTable.r37.form)]
private theorem b3w_scan_active3_0 : scanOk active3_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_0 : valid rows active3_0 b3w = true := (scan_valid_pairs rows active3_0 b3w b3wq b3w_scan_active3_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_0 b3w b3wq b3w_scan_active3_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    262954451674788028029227915907 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_0, b1w_valid_active3_0, b2w_valid_active3_0, b3w_valid_active3_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_0
namespace case3_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_1 i = true → Holds x i
private def b0w : Weights := [(0,6978740986446450684592163651584),(1,mw16),(2,mw17),(3,mw17),(4,5034804188458657482043350),(5,11419757977821464756605358702592),(6,3172154993839295765723710750720),(8,mw16),(9,-3025202745284362569545470),(10,-3025202745284362569545470),(11,-20139235960106717127114752)]
private def b0wq : List (ℤ × Form) := [(6978740986446450684592163651584,PureRegularRowTable.r0.form),(mw16,PureRegularRowTable.r1.form),(mw17,PureRegularRowTable.r2.form),(mw17,PureRegularRowTable.r3.form),(5034804188458657482043350,PureRegularRowTable.r4.form),(11419757977821464756605358702592,PureRegularRowTable.r5.form),(3172154993839295765723710750720,PureRegularRowTable.r6.form),(mw16,PureRegularRowTable.r8.form),(-3025202745284362569545470,PureRegularRowTable.r9.form),(-3025202745284362569545470,PureRegularRowTable.r10.form),(-20139235960106717127114752,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active3_1 : scanOk active3_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_1 : valid rows active3_1 b0w = true := (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan_active3_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan_active3_1).2
private def b1w : Weights := [(12,1512601372642181284772735),(13,mw18),(14,302520274528436256954547),(17,22221745325621141332855112),(18,65430171583653881190468670),(20,7802821989351663402057755),(21,22656618848063958669195075),(22,1424718540419198827815)]
private def b1wq : List (ℤ × Form) := [(1512601372642181284772735,PureRegularRowTable.r12.form),(mw18,PureRegularRowTable.r13.form),(302520274528436256954547,PureRegularRowTable.r14.form),(22221745325621141332855112,PureRegularRowTable.r17.form),(65430171583653881190468670,PureRegularRowTable.r18.form),(7802821989351663402057755,PureRegularRowTable.r20.form),(22656618848063958669195075,PureRegularRowTable.r21.form),(1424718540419198827815,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active3_1 : scanOk active3_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_1 : valid rows active3_1 b1w = true := (scan_valid_pairs rows active3_1 b1w b1wq b1w_scan_active3_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_1 b1w b1wq b1w_scan_active3_1).2
private def b2w : Weights := [(24,-262148211437132584317960),(25,-5034804188458657482043350),(26,mw18),(27,-5034804188458657482043350),(28,mw18),(29,25174020942293287410216750),(30,mw18),(33,1424718540419198827815)]
private def b2wq : List (ℤ × Form) := [(-262148211437132584317960,PureRegularRowTable.r24.form),(-5034804188458657482043350,PureRegularRowTable.r25.form),(mw18,PureRegularRowTable.r26.form),(-5034804188458657482043350,PureRegularRowTable.r27.form),(mw18,PureRegularRowTable.r28.form),(25174020942293287410216750,PureRegularRowTable.r29.form),(mw18,PureRegularRowTable.r30.form),(1424718540419198827815,PureRegularRowTable.r33.form)]
private theorem b2w_scan_active3_1 : scanOk active3_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_1 : valid rows active3_1 b2w = true := (scan_valid_pairs rows active3_1 b2w b2wq b2w_scan_active3_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_1 b2w b2wq b2w_scan_active3_1).2
private def b3w : Weights := [(37,mw10)]
private def b3wq : List (ℤ × Form) := [(mw10,PureRegularRowTable.r37.form)]
private theorem b3w_scan_active3_1 : scanOk active3_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_1 : valid rows active3_1 b3w = true := (scan_valid_pairs rows active3_1 b3w b3wq b3w_scan_active3_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_1 b3w b3wq b3w_scan_active3_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    788598220369383404335892363799 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_1, b1w_valid_active3_1, b2w_valid_active3_1, b3w_valid_active3_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_1
namespace case3_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_2 i = true → Holds x i
private def b0w : Weights := [(4,31876221826043879133004650),(7,450503015459625791508004732928),(11,-127505008902427719927595008)]
private def b0wq : List (ℤ × Form) := [(31876221826043879133004650,PureRegularRowTable.r4.form),(450503015459625791508004732928,PureRegularRowTable.r7.form),(-127505008902427719927595008,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active3_2 : scanOk active3_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_2 : valid rows active3_2 b0w = true := (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan_active3_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan_active3_2).2
private def b1w : Weights := [(13,15723294335368233115320911),(17,79714961351205166759656335),(18,285830479219629033254999370),(19,1803649025168952118164),(21,143442998217197456098520925),(22,-126287774809011194233463353)]
private def b1wq : List (ℤ × Form) := [(15723294335368233115320911,PureRegularRowTable.r13.form),(79714961351205166759656335,PureRegularRowTable.r17.form),(285830479219629033254999370,PureRegularRowTable.r18.form),(1803649025168952118164,PureRegularRowTable.r19.form),(143442998217197456098520925,PureRegularRowTable.r21.form),(-126287774809011194233463353,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active3_2 : scanOk active3_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_2 : valid rows active3_2 b1w = true := (scan_valid_pairs rows active3_2 b1w b1wq b1w_scan_active3_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_2 b1w b1wq b1w_scan_active3_2).2
private def b2w : Weights := [(24,-152231705863601364194484),(25,-31876221826043879133004650),(26,mw19),(27,-31876221826043879133004650),(28,mw19),(29,159381109130219395665023250),(30,mw19),(34,92598361230901073111)]
private def b2wq : List (ℤ × Form) := [(-152231705863601364194484,PureRegularRowTable.r24.form),(-31876221826043879133004650,PureRegularRowTable.r25.form),(mw19,PureRegularRowTable.r26.form),(-31876221826043879133004650,PureRegularRowTable.r27.form),(mw19,PureRegularRowTable.r28.form),(159381109130219395665023250,PureRegularRowTable.r29.form),(mw19,PureRegularRowTable.r30.form),(92598361230901073111,PureRegularRowTable.r34.form)]
private theorem b2w_scan_active3_2 : scanOk active3_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_2 : valid rows active3_2 b2w = true := (scan_valid_pairs rows active3_2 b2w b2wq b2w_scan_active3_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_2 b2w b2wq b2w_scan_active3_2).2
private def b3w : Weights := [(37,27425813785)]
private def b3wq : List (ℤ × Form) := [(27425813785,PureRegularRowTable.r37.form)]
private theorem b3w_scan_active3_2 : scanOk active3_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_2 : valid rows active3_2 b3w = true := (scan_valid_pairs rows active3_2 b3w b3wq b3w_scan_active3_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_2 b3w b3wq b3w_scan_active3_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1267591910956732486104654913318 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_2, b1w_valid_active3_2, b2w_valid_active3_2, b3w_valid_active3_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_2
namespace case4_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_0 i = true → Holds x i
private def b0w : Weights := [(0,18609626657481707899109861490688),(1,mw20),(2,mw21),(3,mw21),(4,13431791073253819278140700),(5,30452116348606431107634318802944),(6,8458921207946230863231755223040),(8,mw20),(9,-8067055900522452223998790),(10,-8067055900522452223998790),(11,-53727215531280821318057984)]
private def b0wq : List (ℤ × Form) := [(18609626657481707899109861490688,PureRegularRowTable.r0.form),(mw20,PureRegularRowTable.r1.form),(mw21,PureRegularRowTable.r2.form),(mw21,PureRegularRowTable.r3.form),(13431791073253819278140700,PureRegularRowTable.r4.form),(30452116348606431107634318802944,PureRegularRowTable.r5.form),(8458921207946230863231755223040,PureRegularRowTable.r6.form),(mw20,PureRegularRowTable.r8.form),(-8067055900522452223998790,PureRegularRowTable.r9.form),(-8067055900522452223998790,PureRegularRowTable.r10.form),(-53727215531280821318057984,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active4_0 : scanOk active4_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_0 : valid rows active4_0 b0w = true := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).2
private def b1w : Weights := [(12,4033527950261226111999395),(13,mw22),(14,806705590052245222399879),(17,59272283873943920681421104),(18,174518103412823338042851340),(20,20807783273969983746201500),(21,60443059829642186751633150)]
private def b1wq : List (ℤ × Form) := [(4033527950261226111999395,PureRegularRowTable.r12.form),(mw22,PureRegularRowTable.r13.form),(806705590052245222399879,PureRegularRowTable.r14.form),(59272283873943920681421104,PureRegularRowTable.r17.form),(174518103412823338042851340,PureRegularRowTable.r18.form),(20807783273969983746201500,PureRegularRowTable.r20.form),(60443059829642186751633150,PureRegularRowTable.r21.form)]
private theorem b1w_scan_active4_0 : scanOk active4_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_0 : valid rows active4_0 b1w = true := (scan_valid_pairs rows active4_0 b1w b1wq b1w_scan_active4_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_0 b1w b1wq b1w_scan_active4_0).2
private def b2w : Weights := [(24,-699017203166474497761480),(25,-13431791073253819278140700),(26,mw22),(27,-13431791073253819278140700),(28,mw22),(29,67158955366269096390703500),(30,mw22),(32,3799006538948230966095)]
private def b2wq : List (ℤ × Form) := [(-699017203166474497761480,PureRegularRowTable.r24.form),(-13431791073253819278140700,PureRegularRowTable.r25.form),(mw22,PureRegularRowTable.r26.form),(-13431791073253819278140700,PureRegularRowTable.r27.form),(mw22,PureRegularRowTable.r28.form),(67158955366269096390703500,PureRegularRowTable.r29.form),(mw22,PureRegularRowTable.r30.form),(3799006538948230966095,PureRegularRowTable.r32.form)]
private theorem b2w_scan_active4_0 : scanOk active4_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_0 : valid rows active4_0 b2w = true := (scan_valid_pairs rows active4_0 b2w b2wq b2w_scan_active4_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_0 b2w b2wq b2w_scan_active4_0).2
private def b3w : Weights := [(38,mw5)]
private def b3wq : List (ℤ × Form) := [(mw5,PureRegularRowTable.r38.form)]
private theorem b3w_scan_active4_0 : scanOk active4_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_0 : valid rows active4_0 b3w = true := (scan_valid_pairs rows active4_0 b3w b3wq b3w_scan_active4_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_0 b3w b3wq b3w_scan_active4_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    2100216207872677440059550236013 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_0, b1w_valid_active4_0, b2w_valid_active4_0, b3w_valid_active4_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_0
namespace case4_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_1 i = true → Holds x i
private def b0w : Weights := [(0,55823590508696007908900131045376),(1,mw23),(2,mw24),(3,mw24),(4,40279457942880168866511900),(5,91347693559684376578200214437888),(6,25374359322134549049500059566080),(8,mw23),(9,-24198874780783223199367580),(10,-24198874780783223199367580),(11,-161117985425605286982320128)]
private def b0wq : List (ℤ × Form) := [(55823590508696007908900131045376,PureRegularRowTable.r0.form),(mw23,PureRegularRowTable.r1.form),(mw24,PureRegularRowTable.r2.form),(mw24,PureRegularRowTable.r3.form),(40279457942880168866511900,PureRegularRowTable.r4.form),(91347693559684376578200214437888,PureRegularRowTable.r5.form),(25374359322134549049500059566080,PureRegularRowTable.r6.form),(mw23,PureRegularRowTable.r8.form),(-24198874780783223199367580,PureRegularRowTable.r9.form),(-24198874780783223199367580,PureRegularRowTable.r10.form),(-161117985425605286982320128,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active4_1 : scanOk active4_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_1 : valid rows active4_1 b0w = true := (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan_active4_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan_active4_1).2
private def b1w : Weights := [(12,12099437390391611599683790),(13,mw25),(14,2419887478078322319936758),(17,177773357516383277592601618),(18,523387057423144923433100930),(20,62421057874219196958925270),(21,181257560742960759899303550),(22,11397019616844692898285)]
private def b1wq : List (ℤ × Form) := [(12099437390391611599683790,PureRegularRowTable.r12.form),(mw25,PureRegularRowTable.r13.form),(2419887478078322319936758,PureRegularRowTable.r14.form),(177773357516383277592601618,PureRegularRowTable.r17.form),(523387057423144923433100930,PureRegularRowTable.r18.form),(62421057874219196958925270,PureRegularRowTable.r20.form),(181257560742960759899303550,PureRegularRowTable.r21.form),(11397019616844692898285,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active4_1 : scanOk active4_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_1 : valid rows active4_1 b1w = true := (scan_valid_pairs rows active4_1 b1w b1wq b1w_scan_active4_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_1 b1w b1wq b1w_scan_active4_1).2
private def b2w : Weights := [(24,-2097051609499423493284440),(25,-40279457942880168866511900),(26,mw25),(27,-40279457942880168866511900),(28,mw25),(29,201397289714400844332559500),(30,mw25),(33,11397019616844692898285)]
private def b2wq : List (ℤ × Form) := [(-2097051609499423493284440,PureRegularRowTable.r24.form),(-40279457942880168866511900,PureRegularRowTable.r25.form),(mw25,PureRegularRowTable.r26.form),(-40279457942880168866511900,PureRegularRowTable.r27.form),(mw25,PureRegularRowTable.r28.form),(201397289714400844332559500,PureRegularRowTable.r29.form),(mw25,PureRegularRowTable.r30.form),(11397019616844692898285,PureRegularRowTable.r33.form)]
private theorem b2w_scan_active4_1 : scanOk active4_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_1 : valid rows active4_1 b2w = true := (scan_valid_pairs rows active4_1 b2w b2wq b2w_scan_active4_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_1 b2w b2wq b2w_scan_active4_1).2
private def b3w : Weights := [(38,mw10)]
private def b3wq : List (ℤ × Form) := [(mw10,PureRegularRowTable.r38.form)]
private theorem b3w_scan_active4_1 : scanOk active4_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_1 : valid rows active4_1 b3w = true := (scan_valid_pairs rows active4_1 b3w b3wq b3w_scan_active4_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_1 b3w b3wq b3w_scan_active4_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    6298530484584980550776950629411 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_1, b1w_valid_active4_1, b2w_valid_active4_1, b3w_valid_active4_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_1
namespace case4_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_2 i = true → Holds x i
private def b0w : Weights := [(4,254990973914313402840020100),(7,3603949141140747182005804859392),(11,-1019964868371552213990899712)]
private def b0wq : List (ℤ × Form) := [(254990973914313402840020100,PureRegularRowTable.r4.form),(3603949141140747182005804859392,PureRegularRowTable.r7.form),(-1019964868371552213990899712,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active4_2 : scanOk active4_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_2 : valid rows active4_2 b0w = true := (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan_active4_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan_active4_2).2
private def b1w : Weights := [(13,125776990090386554486451679),(17,637672858445405961702141625),(18,2286472091440811933233490265),(19,14244718766586855390861),(21,1147459382614410312780090450),(22,-1010226983092215369163762217)]
private def b1wq : List (ℤ × Form) := [(125776990090386554486451679,PureRegularRowTable.r13.form),(637672858445405961702141625,PureRegularRowTable.r17.form),(2286472091440811933233490265,PureRegularRowTable.r18.form),(14244718766586855390861,PureRegularRowTable.r19.form),(1147459382614410312780090450,PureRegularRowTable.r21.form),(-1010226983092215369163762217,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active4_2 : scanOk active4_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_2 : valid rows active4_2 b1w = true := (scan_valid_pairs rows active4_2 b1w b1wq b1w_scan_active4_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_2 b1w b1wq b1w_scan_active4_2).2
private def b2w : Weights := [(24,-1217762979656159242735476),(25,mw26),(26,mw27),(27,mw26),(28,mw27),(29,1274954869571567014200100500),(30,mw27),(34,740731739450218517479)]
private def b2wq : List (ℤ × Form) := [(-1217762979656159242735476,PureRegularRowTable.r24.form),(mw26,PureRegularRowTable.r25.form),(mw27,PureRegularRowTable.r26.form),(mw26,PureRegularRowTable.r27.form),(mw27,PureRegularRowTable.r28.form),(1274954869571567014200100500,PureRegularRowTable.r29.form),(mw27,PureRegularRowTable.r30.form),(740731739450218517479,PureRegularRowTable.r34.form)]
private theorem b2w_scan_active4_2 : scanOk active4_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_2 : valid rows active4_2 b2w = true := (scan_valid_pairs rows active4_2 b2w b2wq b2w_scan_active4_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_2 b2w b2wq b2w_scan_active4_2).2
private def b3w : Weights := [(38,27425813785)]
private def b3wq : List (ℤ × Form) := [(27425813785,PureRegularRowTable.r38.form)]
private theorem b3w_scan_active4_2 : scanOk active4_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_2 : valid rows active4_2 b3w = true := (scan_valid_pairs rows active4_2 b3w b3wq b3w_scan_active4_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_2 b3w b3wq b3w_scan_active4_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    10139481251258030431628265630362 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_2, b1w_valid_active4_2, b2w_valid_active4_2, b3w_valid_active4_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_2
namespace case5_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_0 i = true → Holds x i
private def b0w : Weights := [(0,18611739374530397586707695271936),(1,mw28),(2,mw29),(3,mw29),(4,13431449506695430815504900),(5,30455573521958832414612592263168),(6,8459881533877453448503497850880),(8,mw28),(9,-8067971738698438118461130),(10,-8067971738698438118461130),(11,-53725849263744293208588288)]
private def b0wq : List (ℤ × Form) := [(18611739374530397586707695271936,PureRegularRowTable.r0.form),(mw28,PureRegularRowTable.r1.form),(mw29,PureRegularRowTable.r2.form),(mw29,PureRegularRowTable.r3.form),(13431449506695430815504900,PureRegularRowTable.r4.form),(30455573521958832414612592263168,PureRegularRowTable.r5.form),(8459881533877453448503497850880,PureRegularRowTable.r6.form),(mw28,PureRegularRowTable.r8.form),(-8067971738698438118461130,PureRegularRowTable.r9.form),(-8067971738698438118461130,PureRegularRowTable.r10.form),(-53725849263744293208588288,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active5_0 : scanOk active5_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_0 : valid rows active5_0 b0w = true := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).2
private def b1w : Weights := [(12,4033985869349219059230565),(13,mw30),(14,806797173869843811846113),(17,59272485097186708938643728),(18,174536212919219196209843380),(20,20808288968631649510168260),(21,60441522780129438669772050)]
private def b1wq : List (ℤ × Form) := [(4033985869349219059230565,PureRegularRowTable.r12.form),(mw30,PureRegularRowTable.r13.form),(806797173869843811846113,PureRegularRowTable.r14.form),(59272485097186708938643728,PureRegularRowTable.r17.form),(174536212919219196209843380,PureRegularRowTable.r18.form),(20808288968631649510168260,PureRegularRowTable.r20.form),(60441522780129438669772050,PureRegularRowTable.r21.form)]
private theorem b1w_scan_active5_0 : scanOk active5_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_0 : valid rows active5_0 b1w = true := (scan_valid_pairs rows active5_0 b1w b1wq b1w_scan_active5_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_0 b1w b1wq b1w_scan_active5_0).2
private def b2w : Weights := [(24,-699061892690641743533560),(25,-13431449506695430815504900),(26,mw30),(27,-13431449506695430815504900),(28,mw30),(29,67157247533477154077524500),(30,mw30),(32,3799249416796965997465)]
private def b2wq : List (ℤ × Form) := [(-699061892690641743533560,PureRegularRowTable.r24.form),(-13431449506695430815504900,PureRegularRowTable.r25.form),(mw30,PureRegularRowTable.r26.form),(-13431449506695430815504900,PureRegularRowTable.r27.form),(mw30,PureRegularRowTable.r28.form),(67157247533477154077524500,PureRegularRowTable.r29.form),(mw30,PureRegularRowTable.r30.form),(3799249416796965997465,PureRegularRowTable.r32.form)]
private theorem b2w_scan_active5_0 : scanOk active5_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_0 : valid rows active5_0 b2w = true := (scan_valid_pairs rows active5_0 b2w b2wq b2w_scan_active5_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_0 b2w b2wq b2w_scan_active5_0).2
private def b3w : Weights := [(39,mw5)]
private def b3wq : List (ℤ × Form) := [(mw5,PureRegularRowTable.r39.form)]
private theorem b3w_scan_active5_0 : scanOk active5_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_0 : valid rows active5_0 b3w = true := (scan_valid_pairs rows active5_0 b3w b3wq b3w_scan_active5_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_0 b3w b3wq b3w_scan_active5_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    2103635599894451433317819537131 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_0, b1w_valid_active5_0, b2w_valid_active5_0, b3w_valid_active5_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_0
namespace case5_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_1 i = true → Holds x i
private def b0w : Weights := [(0,55829927534225465024197502697472),(1,mw31),(2,mw32),(3,mw32),(4,40278433249762892342799300),(5,91358063237823488221414095323136),(6,25377239788284302283726137589760),(8,mw31),(9,-24201621807369520457960260),(10,-24201621807369520457960260),(11,-161113886649227283127074816)]
private def b0wq : List (ℤ × Form) := [(55829927534225465024197502697472,PureRegularRowTable.r0.form),(mw31,PureRegularRowTable.r1.form),(mw32,PureRegularRowTable.r2.form),(mw32,PureRegularRowTable.r3.form),(40278433249762892342799300,PureRegularRowTable.r4.form),(91358063237823488221414095323136,PureRegularRowTable.r5.form),(25377239788284302283726137589760,PureRegularRowTable.r6.form),(mw31,PureRegularRowTable.r8.form),(-24201621807369520457960260,PureRegularRowTable.r9.form),(-24201621807369520457960260,PureRegularRowTable.r10.form),(-161113886649227283127074816,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active5_1 : scanOk active5_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_1 : valid rows active5_1 b0w = true := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).2
private def b1w : Weights := [(12,12100810903684760228980130),(13,mw33),(14,2420162180736952045796026),(17,177773961466777653082494846),(18,523441369318084940778051710),(20,62422575515191056036619290),(21,181252949623933015542596850),(22,11397748250390897992395)]
private def b1wq : List (ℤ × Form) := [(12100810903684760228980130,PureRegularRowTable.r12.form),(mw33,PureRegularRowTable.r13.form),(2420162180736952045796026,PureRegularRowTable.r14.form),(177773961466777653082494846,PureRegularRowTable.r17.form),(523441369318084940778051710,PureRegularRowTable.r18.form),(62422575515191056036619290,PureRegularRowTable.r20.form),(181252949623933015542596850,PureRegularRowTable.r21.form),(11397748250390897992395,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active5_1 : scanOk active5_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_1 : valid rows active5_1 b1w = true := (scan_valid_pairs rows active5_1 b1w b1wq b1w_scan_active5_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_1 b1w b1wq b1w_scan_active5_1).2
private def b2w : Weights := [(24,-2097185678071925230600680),(25,-40278433249762892342799300),(26,mw33),(27,-40278433249762892342799300),(28,mw33),(29,201392166248814461713996500),(30,mw33),(33,11397748250390897992395)]
private def b2wq : List (ℤ × Form) := [(-2097185678071925230600680,PureRegularRowTable.r24.form),(-40278433249762892342799300,PureRegularRowTable.r25.form),(mw33,PureRegularRowTable.r26.form),(-40278433249762892342799300,PureRegularRowTable.r27.form),(mw33,PureRegularRowTable.r28.form),(201392166248814461713996500,PureRegularRowTable.r29.form),(mw33,PureRegularRowTable.r30.form),(11397748250390897992395,PureRegularRowTable.r33.form)]
private theorem b2w_scan_active5_1 : scanOk active5_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_1 : valid rows active5_1 b2w = true := (scan_valid_pairs rows active5_1 b2w b2wq b2w_scan_active5_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_1 b2w b2wq b2w_scan_active5_1).2
private def b3w : Weights := [(39,mw10)]
private def b3wq : List (ℤ × Form) := [(mw10,PureRegularRowTable.r39.form)]
private theorem b3w_scan_active5_1 : scanOk active5_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_1 : valid rows active5_1 b3w = true := (scan_valid_pairs rows active5_1 b3w b3wq b3w_scan_active5_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_1 b3w b3wq b3w_scan_active5_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    6308785722457118871844151635317 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_1, b1w_valid_active5_1, b2w_valid_active5_1, b3w_valid_active5_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_1
namespace case5_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_2 i = true → Holds x i
private def b0w : Weights := [(4,255009772975950169606700700),(7,3604024100603082218603936743424),(11,-1020040064689812078470365184)]
private def b0wq : List (ℤ × Form) := [(255009772975950169606700700,PureRegularRowTable.r4.form),(3604024100603082218603936743424,PureRegularRowTable.r7.form),(-1020040064689812078470365184,PureRegularRowTable.r11.form)]
private theorem b0w_scan_active5_2 : scanOk active5_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_2 : valid rows active5_2 b0w = true := (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan_active5_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan_active5_2).2
private def b1w : Weights := [(13,125786353877747937596755913),(17,637719686727387014228746495),(18,2286643819119496055234196815),(19,14429192111253439554187),(21,1147543978391775763230153150),(22,-1010302192004828154704745199)]
private def b1wq : List (ℤ × Form) := [(125786353877747937596755913,PureRegularRowTable.r13.form),(637719686727387014228746495,PureRegularRowTable.r17.form),(2286643819119496055234196815,PureRegularRowTable.r18.form),(14429192111253439554187,PureRegularRowTable.r19.form),(1147543978391775763230153150,PureRegularRowTable.r21.form),(-1010302192004828154704745199,PureRegularRowTable.r22.form)]
private theorem b1w_scan_active5_2 : scanOk active5_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_2 : valid rows active5_2 b1w = true := (scan_valid_pairs rows active5_2 b1w b1wq b1w_scan_active5_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_2 b1w b1wq b1w_scan_active5_2).2
private def b2w : Weights := [(24,-1217853639112947564555372),(25,mw34),(26,mw35),(27,mw34),(28,mw35),(29,1275048864879750848033503500),(30,mw35),(34,740786885105199248513)]
private def b2wq : List (ℤ × Form) := [(-1217853639112947564555372,PureRegularRowTable.r24.form),(mw34,PureRegularRowTable.r25.form),(mw35,PureRegularRowTable.r26.form),(mw34,PureRegularRowTable.r27.form),(mw35,PureRegularRowTable.r28.form),(1275048864879750848033503500,PureRegularRowTable.r29.form),(mw35,PureRegularRowTable.r30.form),(740786885105199248513,PureRegularRowTable.r34.form)]
private theorem b2w_scan_active5_2 : scanOk active5_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_2 : valid rows active5_2 b2w = true := (scan_valid_pairs rows active5_2 b2w b2wq b2w_scan_active5_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_2 b2w b2wq b2w_scan_active5_2).2
private def b3w : Weights := [(39,27425813785)]
private def b3wq : List (ℤ × Form) := [(27425813785,PureRegularRowTable.r39.form)]
private theorem b3w_scan_active5_2 : scanOk active5_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_2 : valid rows active5_2 b3w = true := (scan_valid_pairs rows active5_2 b3w b3wq b3w_scan_active5_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_2 b3w b3wq b3w_scan_active5_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    10140735222734381821408190319494 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_2, b1w_valid_active5_2, b2w_valid_active5_2, b3w_valid_active5_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_2
theorem infeasible (branch : Fin 18) (x : ℕ → ℚ) (hx : x 0=1)
    (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0_0.infeasible x hx h
  · exact case0_1.infeasible x hx h
  · exact case0_2.infeasible x hx h
  · exact case1_0.infeasible x hx h
  · exact case1_1.infeasible x hx h
  · exact case1_2.infeasible x hx h
  · exact case2_0.infeasible x hx h
  · exact case2_1.infeasible x hx h
  · exact case2_2.infeasible x hx h
  · exact case3_0.infeasible x hx h
  · exact case3_1.infeasible x hx h
  · exact case3_2.infeasible x hx h
  · exact case4_0.infeasible x hx h
  · exact case4_1.infeasible x hx h
  · exact case4_2.infeasible x hx h
  · exact case5_0.infeasible x hx h
  · exact case5_1.infeasible x hx h
  · exact case5_2.infeasible x hx h
end pureRegular
end ProximityPrize.SubmissionBinaryLower.BetaKernel
