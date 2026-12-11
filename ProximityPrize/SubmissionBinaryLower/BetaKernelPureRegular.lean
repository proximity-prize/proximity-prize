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
def r20 : Row := ⟨(n (-44420) (n 0 z (n 3 z z)) (n 0 z (n 1 z z))), .le⟩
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
def r31 : Row := ⟨(n 210927319 (n 0 (n (-160) z z) (n 1940 z z)) (n 0 (n (-160) z z) (n (-160) z z))), .lt⟩
def r32 : Row := ⟨(n 1170598149 (n 0 (n (-3500) z z) (n 0 (n 184 z z) z)) (n (-4850) (n (-3500) z z) (n (-3500) z z))), .lt⟩
def r33 : Row := ⟨(n 1170598150 (n 0 (n (-3500) z z) (n 0 (n 184 z z) z)) (n (-4849) (n (-3500) (n (-1) z z) z) (n (-3500) z z))), .lt⟩
def r34 : Row := ⟨(n (-343890054421) (n 0 (n 3028826 z z) (n (-1509084) (n 3045 z z) z)) (n (-162912) (n 1514289 (n 1369897 z z) z) (n 20 z z))), .le⟩
def r35 : Row := ⟨(n 216170194 (n (-1) (n (-160) z z) (n 1940 z z)) (n 0 (n (-160) z z) (n (-160) z z))), .lt⟩
def r36 : Row := ⟨(n (-23883137167532067343652) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z)) (n 0 (n 5962028001004356 z z) (n 4708424560 z z))), .le⟩
def r37 : Row := ⟨(n (-23883103459339244295738) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z)) (n 0 (n 5962031793057234 z z) (n 9102643680 z z))), .le⟩
def r38 : Row := ⟨(n (-47766274311180953965270) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z)) (n 0 (n 11924055996046670 z z) (n 9416849120 z z))), .le⟩
def r39 : Row := ⟨(n (-47766206894795307869442) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z)) (n 0 (n 11924063580152426 z z) (n 18205287360 z z))), .le⟩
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
private def b0w : Weights := [(15,120),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(31,1)]
private def b0wq : List (ℤ × Form) := [(120,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r31.form)]
private theorem b0w_scan : scanOk active0_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_0 b0w b0wq 161877079 x hx h (by decide)
    (scan_valid_pairs rows active0_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0_0
namespace case0_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_1 i = true → Holds x i
private def b0w : Weights := [(15,120),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(31,1)]
private def b0wq : List (ℤ × Form) := [(120,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r31.form)]
private theorem b0w_scan : scanOk active0_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_1 b0w b0wq 161877079 x hx h (by decide)
    (scan_valid_pairs rows active0_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0_1
namespace case0_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_2 i = true → Holds x i
private def b0w : Weights := [(15,120),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(31,1)]
private def b0wq : List (ℤ × Form) := [(120,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r31.form)]
private theorem b0w_scan : scanOk active0_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_2 b0w b0wq 161877079 x hx h (by decide)
    (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0_2
namespace case1_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_0 i = true → Holds x i
private def b0w : Weights := [(15,119),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(35,1)]
private def b0wq : List (ℤ × Form) := [(119,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r35.form)]
private theorem b0w_scan : scanOk active1_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_0 b0w b0wq 161877080 x hx h (by decide)
    (scan_valid_pairs rows active1_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1_0
namespace case1_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_1 i = true → Holds x i
private def b0w : Weights := [(15,119),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(35,1)]
private def b0wq : List (ℤ × Form) := [(119,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r35.form)]
private theorem b0w_scan : scanOk active1_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_1 b0w b0wq 161877080 x hx h (by decide)
    (scan_valid_pairs rows active1_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1_1
namespace case1_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_2 i = true → Holds x i
private def b0w : Weights := [(15,119),(18,2420),(20,160),(21,-160),(22,-120),(23,40),(35,1)]
private def b0wq : List (ℤ × Form) := [(119,PureRegularRowTable.r15.form),(2420,PureRegularRowTable.r18.form),(160,PureRegularRowTable.r20.form),(-160,PureRegularRowTable.r21.form),(-120,PureRegularRowTable.r22.form),(40,PureRegularRowTable.r23.form),(1,PureRegularRowTable.r35.form)]
private theorem b0w_scan : scanOk active1_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_2 b0w b0wq 161877080 x hx h (by decide)
    (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1_2
namespace case2_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_0 i = true → Holds x i
private def b0w : Weights := [(0,65610624113840656152662806364160),(1,17893806576501997132544401735680),(2,11929204384334664755029601157120),(3,11929204384334664755029601157120),(4,50887608898359483183549000),(5,107362839459011982795266410414080),(6,29823010960836661887574002892800),(8,17893806576501997132544401735680),(9,-28441439591252004516195300),(10,-28441439591252004516195300),(11,-203550629714445579719802880),(12,14220719795626002258097650),(13,25443804449179741591774500),(14,2844143959125200451619530),(17,221990463586978801670837880),(18,678065303838968630762966500),(20,77589808705679619167048800),(21,228994240042617674325970500),(24,-2583813885739098082341528),(25,-50887608898359483183549000),(26,25443804449179741591774500),(27,-50887608898359483183549000),(28,25443804449179741591774500),(29,254438044491797415917745000),(30,25443804449179741591774500),(32,14042466770321185230117),(36,56193253850)]
private def b0wq : List (ℤ × Form) := [(65610624113840656152662806364160,PureRegularRowTable.r0.form),(17893806576501997132544401735680,PureRegularRowTable.r1.form),(11929204384334664755029601157120,PureRegularRowTable.r2.form),(11929204384334664755029601157120,PureRegularRowTable.r3.form),(50887608898359483183549000,PureRegularRowTable.r4.form),(107362839459011982795266410414080,PureRegularRowTable.r5.form),(29823010960836661887574002892800,PureRegularRowTable.r6.form),(17893806576501997132544401735680,PureRegularRowTable.r8.form),(-28441439591252004516195300,PureRegularRowTable.r9.form),(-28441439591252004516195300,PureRegularRowTable.r10.form),(-203550629714445579719802880,PureRegularRowTable.r11.form),(14220719795626002258097650,PureRegularRowTable.r12.form),(25443804449179741591774500,PureRegularRowTable.r13.form),(2844143959125200451619530,PureRegularRowTable.r14.form),(221990463586978801670837880,PureRegularRowTable.r17.form),(678065303838968630762966500,PureRegularRowTable.r18.form),(77589808705679619167048800,PureRegularRowTable.r20.form),(228994240042617674325970500,PureRegularRowTable.r21.form),(-2583813885739098082341528,PureRegularRowTable.r24.form),(-50887608898359483183549000,PureRegularRowTable.r25.form),(25443804449179741591774500,PureRegularRowTable.r26.form),(-50887608898359483183549000,PureRegularRowTable.r27.form),(25443804449179741591774500,PureRegularRowTable.r28.form),(254438044491797415917745000,PureRegularRowTable.r29.form),(25443804449179741591774500,PureRegularRowTable.r30.form),(14042466770321185230117,PureRegularRowTable.r32.form),(56193253850,PureRegularRowTable.r36.form)]
private theorem b0w_scan : scanOk active2_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_0 b0w b0wq 5896912109275192630366774804443 x hx h (by decide)
    (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2_0
namespace case2_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_1 i = true → Holds x i
private def b0w : Weights := [(0,656039577157216983140020984479744),(1,178919884679240995401823904858112),(2,119279923119493996934549269905408),(3,119279923119493996934549269905408),(4,508681933820947349417070600),(5,1073519308075445972410943429148672),(6,298199807798734992336373174763520),(8,178919884679240995401823904858112),(9,-284385497854933731399892020),(10,-284385497854933731399892020),(11,-2034729675753221993132982272),(12,142192748927466865699946010),(13,254340966910473674708535300),(14,28438549785493373139989202),(17,2219372687146392760809482592),(18,6778567050138952166347429250),(20,775869189734843937423654620),(21,2289068702194263072376817700),(22,140424667703211852301170),(24,-25838138857390980823415280),(25,-508681933820947349417070600),(26,254340966910473674708535300),(27,-508681933820947349417070600),(28,254340966910473674708535300),(29,2543409669104736747085353000),(30,254340966910473674708535300),(33,140424667703211852301170),(36,561776300665)]
private def b0wq : List (ℤ × Form) := [(656039577157216983140020984479744,PureRegularRowTable.r0.form),(178919884679240995401823904858112,PureRegularRowTable.r1.form),(119279923119493996934549269905408,PureRegularRowTable.r2.form),(119279923119493996934549269905408,PureRegularRowTable.r3.form),(508681933820947349417070600,PureRegularRowTable.r4.form),(1073519308075445972410943429148672,PureRegularRowTable.r5.form),(298199807798734992336373174763520,PureRegularRowTable.r6.form),(178919884679240995401823904858112,PureRegularRowTable.r8.form),(-284385497854933731399892020,PureRegularRowTable.r9.form),(-284385497854933731399892020,PureRegularRowTable.r10.form),(-2034729675753221993132982272,PureRegularRowTable.r11.form),(142192748927466865699946010,PureRegularRowTable.r12.form),(254340966910473674708535300,PureRegularRowTable.r13.form),(28438549785493373139989202,PureRegularRowTable.r14.form),(2219372687146392760809482592,PureRegularRowTable.r17.form),(6778567050138952166347429250,PureRegularRowTable.r18.form),(775869189734843937423654620,PureRegularRowTable.r20.form),(2289068702194263072376817700,PureRegularRowTable.r21.form),(140424667703211852301170,PureRegularRowTable.r22.form),(-25838138857390980823415280,PureRegularRowTable.r24.form),(-508681933820947349417070600,PureRegularRowTable.r25.form),(254340966910473674708535300,PureRegularRowTable.r26.form),(-508681933820947349417070600,PureRegularRowTable.r27.form),(254340966910473674708535300,PureRegularRowTable.r28.form),(2543409669104736747085353000,PureRegularRowTable.r29.form),(254340966910473674708535300,PureRegularRowTable.r30.form),(140424667703211852301170,PureRegularRowTable.r33.form),(561776300665,PureRegularRowTable.r36.form)]
private theorem b0w_scan : scanOk active2_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_1 b0w b0wq 58944901082098483200014205737214 x hx h (by decide)
    (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2_1
namespace case2_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_2 i = true → Holds x i
private def b0w : Weights := [(4,1124838205112898691894957500),(7,138417032554234956160805703254016),(11,-4499357111372912223741542400),(13,496416718106378508849926592),(17,2813006826047564661819110282),(18,10302072695998937326655814800),(19,61296344227213340065080),(21,5061771923008044113527308750),(22,-4174276743786667649638994602),(24,-9278560858831286580779970),(25,-1124838205112898691894957500),(26,562419102556449345947478750),(27,-1124838205112898691894957500),(28,562419102556449345947478750),(29,5624191025564493459474787500),(30,562419102556449345947478750),(34,3047146423261506266266),(36,75060300421)]
private def b0wq : List (ℤ × Form) := [(1124838205112898691894957500,PureRegularRowTable.r4.form),(138417032554234956160805703254016,PureRegularRowTable.r7.form),(-4499357111372912223741542400,PureRegularRowTable.r11.form),(496416718106378508849926592,PureRegularRowTable.r13.form),(2813006826047564661819110282,PureRegularRowTable.r17.form),(10302072695998937326655814800,PureRegularRowTable.r18.form),(61296344227213340065080,PureRegularRowTable.r19.form),(5061771923008044113527308750,PureRegularRowTable.r21.form),(-4174276743786667649638994602,PureRegularRowTable.r22.form),(-9278560858831286580779970,PureRegularRowTable.r24.form),(-1124838205112898691894957500,PureRegularRowTable.r25.form),(562419102556449345947478750,PureRegularRowTable.r26.form),(-1124838205112898691894957500,PureRegularRowTable.r27.form),(562419102556449345947478750,PureRegularRowTable.r28.form),(5624191025564493459474787500,PureRegularRowTable.r29.form),(562419102556449345947478750,PureRegularRowTable.r30.form),(3047146423261506266266,PureRegularRowTable.r34.form),(75060300421,PureRegularRowTable.r36.form)]
private theorem b0w_scan : scanOk active2_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_2 b0w b0wq 43262579561799101201243632851874 x hx h (by decide)
    (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2_2
namespace case3_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_0 i = true → Holds x i
private def b0w : Weights := [(0,32805514951835303490940431237120),(1,8946958623227810042983753973760),(2,5964639082151873361989169315840),(3,5964639082151873361989169315840),(4,25443770593267332848965500),(5,53681751739366860257902523842560),(6,14911597705379683404972923289600),(8,8946958623227810042983753973760),(9,-14220807748202975659344600),(10,-14220807748202975659344600),(11,-101775179433444004709007360),(12,7110403874101487829672300),(13,12721885296633666424482750),(14,1422080774820297565934460),(17,110995247399546316791507160),(18,339037192946575186969570850),(20,38794951833028427221652100),(21,114496967669702997820344750),(24,-1291911305790642454450296),(25,-25443770593267332848965500),(26,12721885296633666424482750),(27,-25443770593267332848965500),(28,12721885296633666424482750),(29,127218852966336664244827500),(30,12721885296633666424482750),(32,7021257096688274208969),(37,28096626925)]
private def b0wq : List (ℤ × Form) := [(32805514951835303490940431237120,PureRegularRowTable.r0.form),(8946958623227810042983753973760,PureRegularRowTable.r1.form),(5964639082151873361989169315840,PureRegularRowTable.r2.form),(5964639082151873361989169315840,PureRegularRowTable.r3.form),(25443770593267332848965500,PureRegularRowTable.r4.form),(53681751739366860257902523842560,PureRegularRowTable.r5.form),(14911597705379683404972923289600,PureRegularRowTable.r6.form),(8946958623227810042983753973760,PureRegularRowTable.r8.form),(-14220807748202975659344600,PureRegularRowTable.r9.form),(-14220807748202975659344600,PureRegularRowTable.r10.form),(-101775179433444004709007360,PureRegularRowTable.r11.form),(7110403874101487829672300,PureRegularRowTable.r12.form),(12721885296633666424482750,PureRegularRowTable.r13.form),(1422080774820297565934460,PureRegularRowTable.r14.form),(110995247399546316791507160,PureRegularRowTable.r17.form),(339037192946575186969570850,PureRegularRowTable.r18.form),(38794951833028427221652100,PureRegularRowTable.r20.form),(114496967669702997820344750,PureRegularRowTable.r21.form),(-1291911305790642454450296,PureRegularRowTable.r24.form),(-25443770593267332848965500,PureRegularRowTable.r25.form),(12721885296633666424482750,PureRegularRowTable.r26.form),(-25443770593267332848965500,PureRegularRowTable.r27.form),(12721885296633666424482750,PureRegularRowTable.r28.form),(127218852966336664244827500,PureRegularRowTable.r29.form),(12721885296633666424482750,PureRegularRowTable.r30.form),(7021257096688274208969,PureRegularRowTable.r32.form),(28096626925,PureRegularRowTable.r37.form)]
private theorem b0w_scan : scanOk active3_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_0 b0w b0wq 2949346375789804077908920790451 x hx h (by decide)
    (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3_0
namespace case3_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_1 i = true → Holds x i
private def b0w : Weights := [(0,656043634318199037044262558498816),(1,178920991177690646466617061408768),(2,119280660785127097644411374272512),(3,119280660785127097644411374272512),(4,508681256713093593598698900),(5,1073525947066143878799702368452608),(6,298201651962817744111028435681280),(8,178920991177690646466617061408768),(9,-284387256586854690657642780),(10,-284387256586854690657642780),(11,-2034726967319224005917933568),(12,142193628293427345328821390),(13,254340628356546796799349450),(14,28438725658685469065764278),(17,2219372999468703586207005888),(18,6778657844751482209335579530),(20,775870139705541063243425580),(21,2289065655208921171194145050),(22,140425141933765484179380),(24,-25838226115812849089005920),(25,-508681256713093593598698900),(26,254340628356546796799349450),(27,-508681256713093593598698900),(28,254340628356546796799349450),(29,2543406283565467967993494500),(30,254340628356546796799349450),(33,140425141933765484179380),(37,561776300665)]
private def b0wq : List (ℤ × Form) := [(656043634318199037044262558498816,PureRegularRowTable.r0.form),(178920991177690646466617061408768,PureRegularRowTable.r1.form),(119280660785127097644411374272512,PureRegularRowTable.r2.form),(119280660785127097644411374272512,PureRegularRowTable.r3.form),(508681256713093593598698900,PureRegularRowTable.r4.form),(1073525947066143878799702368452608,PureRegularRowTable.r5.form),(298201651962817744111028435681280,PureRegularRowTable.r6.form),(178920991177690646466617061408768,PureRegularRowTable.r8.form),(-284387256586854690657642780,PureRegularRowTable.r9.form),(-284387256586854690657642780,PureRegularRowTable.r10.form),(-2034726967319224005917933568,PureRegularRowTable.r11.form),(142193628293427345328821390,PureRegularRowTable.r12.form),(254340628356546796799349450,PureRegularRowTable.r13.form),(28438725658685469065764278,PureRegularRowTable.r14.form),(2219372999468703586207005888,PureRegularRowTable.r17.form),(6778657844751482209335579530,PureRegularRowTable.r18.form),(775870139705541063243425580,PureRegularRowTable.r20.form),(2289065655208921171194145050,PureRegularRowTable.r21.form),(140425141933765484179380,PureRegularRowTable.r22.form),(-25838226115812849089005920,PureRegularRowTable.r24.form),(-508681256713093593598698900,PureRegularRowTable.r25.form),(254340628356546796799349450,PureRegularRowTable.r26.form),(-508681256713093593598698900,PureRegularRowTable.r27.form),(254340628356546796799349450,PureRegularRowTable.r28.form),(2543406283565467967993494500,PureRegularRowTable.r29.form),(254340628356546796799349450,PureRegularRowTable.r30.form),(140425141933765484179380,PureRegularRowTable.r33.form),(561776300665,PureRegularRowTable.r37.form)]
private theorem b0w_scan : scanOk active3_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_1 b0w b0wq 58962702527880570584469498845496 x hx h (by decide)
    (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3_1
namespace case3_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_2 i = true → Holds x i
private def b0w : Weights := [(4,1124842299525603834063533700),(7,138417233091505682076813464961024),(11,-4499373489039351752261894144),(13,496418669689108793177695488),(17,2813016735203049907063337008),(18,10302123099538107905896578842),(19,61626415221827730765760),(21,5061790347865217253285901650),(22,-4174293154286369748377931128),(24,-9278597336005550697469080),(25,-1124842299525603834063533700),(26,562421149762801917031766850),(27,-1124842299525603834063533700),(28,562421149762801917031766850),(29,5624211497628019170317668500),(30,562421149762801917031766850),(34,3047158402629080688824),(37,75060300421)]
private def b0wq : List (ℤ × Form) := [(1124842299525603834063533700,PureRegularRowTable.r4.form),(138417233091505682076813464961024,PureRegularRowTable.r7.form),(-4499373489039351752261894144,PureRegularRowTable.r11.form),(496418669689108793177695488,PureRegularRowTable.r13.form),(2813016735203049907063337008,PureRegularRowTable.r17.form),(10302123099538107905896578842,PureRegularRowTable.r18.form),(61626415221827730765760,PureRegularRowTable.r19.form),(5061790347865217253285901650,PureRegularRowTable.r21.form),(-4174293154286369748377931128,PureRegularRowTable.r22.form),(-9278597336005550697469080,PureRegularRowTable.r24.form),(-1124842299525603834063533700,PureRegularRowTable.r25.form),(562421149762801917031766850,PureRegularRowTable.r26.form),(-1124842299525603834063533700,PureRegularRowTable.r27.form),(562421149762801917031766850,PureRegularRowTable.r28.form),(5624211497628019170317668500,PureRegularRowTable.r29.form),(562421149762801917031766850,PureRegularRowTable.r30.form),(3047158402629080688824,PureRegularRowTable.r34.form),(75060300421,PureRegularRowTable.r37.form)]
private theorem b0w_scan : scanOk active3_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_2 b0w b0wq 43265111240711469282283559051226 x hx h (by decide)
    (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3_2
namespace case4_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_0 i = true → Holds x i
private def b0w : Weights := [(0,26244249632414312485866113597440),(1,7157522627022085223418030981120),(2,4771681751348056815612020654080),(3,4771681751348056815612020654080),(4,20355043549166191062120000),(5,42945135762132511340508185886720),(6,11929204378370142039030051635200),(8,7157522627022085223418030981120),(9,-11376575830812589682607700),(10,-11376575830812589682607700),(11,-81420251845067784218214400),(12,5688287915406294841303850),(13,10177521774583095531060000),(14,1137657583081258968260770),(17,88796185390393348110110120),(18,271226121399973528274096540),(20,31035923466753961827465800),(21,91597695971247859779540000),(24,-1033525553778879243322632),(25,-20355043549166191062120000),(26,10177521774583095531060000),(27,-20355043549166191062120000),(28,10177521774583095531060000),(29,101775217745830955310600000),(30,10177521774583095531060000),(32,5616986705319995887623),(38,11238650770)]
private def b0wq : List (ℤ × Form) := [(26244249632414312485866113597440,PureRegularRowTable.r0.form),(7157522627022085223418030981120,PureRegularRowTable.r1.form),(4771681751348056815612020654080,PureRegularRowTable.r2.form),(4771681751348056815612020654080,PureRegularRowTable.r3.form),(20355043549166191062120000,PureRegularRowTable.r4.form),(42945135762132511340508185886720,PureRegularRowTable.r5.form),(11929204378370142039030051635200,PureRegularRowTable.r6.form),(7157522627022085223418030981120,PureRegularRowTable.r8.form),(-11376575830812589682607700,PureRegularRowTable.r9.form),(-11376575830812589682607700,PureRegularRowTable.r10.form),(-81420251845067784218214400,PureRegularRowTable.r11.form),(5688287915406294841303850,PureRegularRowTable.r12.form),(10177521774583095531060000,PureRegularRowTable.r13.form),(1137657583081258968260770,PureRegularRowTable.r14.form),(88796185390393348110110120,PureRegularRowTable.r17.form),(271226121399973528274096540,PureRegularRowTable.r18.form),(31035923466753961827465800,PureRegularRowTable.r20.form),(91597695971247859779540000,PureRegularRowTable.r21.form),(-1033525553778879243322632,PureRegularRowTable.r24.form),(-20355043549166191062120000,PureRegularRowTable.r25.form),(10177521774583095531060000,PureRegularRowTable.r26.form),(-20355043549166191062120000,PureRegularRowTable.r27.form),(10177521774583095531060000,PureRegularRowTable.r28.form),(101775217745830955310600000,PureRegularRowTable.r29.form),(10177521774583095531060000,PureRegularRowTable.r30.form),(5616986705319995887623,PureRegularRowTable.r32.form),(11238650770,PureRegularRowTable.r38.form)]
private theorem b0w_scan : scanOk active4_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_0 b0w b0wq 2358764842529998808966551024817 x hx h (by decide)
    (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4_0
namespace case4_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_1 i = true → Holds x i
private def b0w : Weights := [(0,262415830731680625939000376426496),(1,71567953835912897983363739025408),(2,47711969223941931988909159350272),(3,47711969223941931988909159350272),(4,203472773426641748853169500),(5,429407723015477387900182434152448),(6,119279923059854829972272898375680),(8,71567953835912897983363739025408),(9,-113754199085097150776169680),(10,-113754199085097150776169680),(11,-813891869894339645501603840),(12,56877099542548575388084840),(13,101736386713320874426584750),(14,11375419908509715077616968),(17,887749074414681768800197408),(18,2711426818699858826061862366),(20,310347675738764496030841720),(21,915627480419887869839262750),(22,56169867053199958876230),(24,-10335255537788792433226320),(25,-203472773426641748853169500),(26,101736386713320874426584750),(27,-203472773426641748853169500),(28,101736386713320874426584750),(29,1017363867133208744265847500),(30,101736386713320874426584750),(33,56169867053199958876230),(38,112355260133)]
private def b0wq : List (ℤ × Form) := [(262415830731680625939000376426496,PureRegularRowTable.r0.form),(71567953835912897983363739025408,PureRegularRowTable.r1.form),(47711969223941931988909159350272,PureRegularRowTable.r2.form),(47711969223941931988909159350272,PureRegularRowTable.r3.form),(203472773426641748853169500,PureRegularRowTable.r4.form),(429407723015477387900182434152448,PureRegularRowTable.r5.form),(119279923059854829972272898375680,PureRegularRowTable.r6.form),(71567953835912897983363739025408,PureRegularRowTable.r8.form),(-113754199085097150776169680,PureRegularRowTable.r9.form),(-113754199085097150776169680,PureRegularRowTable.r10.form),(-813891869894339645501603840,PureRegularRowTable.r11.form),(56877099542548575388084840,PureRegularRowTable.r12.form),(101736386713320874426584750,PureRegularRowTable.r13.form),(11375419908509715077616968,PureRegularRowTable.r14.form),(887749074414681768800197408,PureRegularRowTable.r17.form),(2711426818699858826061862366,PureRegularRowTable.r18.form),(310347675738764496030841720,PureRegularRowTable.r20.form),(915627480419887869839262750,PureRegularRowTable.r21.form),(56169867053199958876230,PureRegularRowTable.r22.form),(-10335255537788792433226320,PureRegularRowTable.r24.form),(-203472773426641748853169500,PureRegularRowTable.r25.form),(101736386713320874426584750,PureRegularRowTable.r26.form),(-203472773426641748853169500,PureRegularRowTable.r27.form),(101736386713320874426584750,PureRegularRowTable.r28.form),(1017363867133208744265847500,PureRegularRowTable.r29.form),(101736386713320874426584750,PureRegularRowTable.r30.form),(56169867053199958876230,PureRegularRowTable.r33.form),(112355260133,PureRegularRowTable.r38.form)]
private theorem b0w_scan : scanOk active4_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_1 b0w b0wq 23577960421043456776531666512886 x hx h (by decide)
    (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4_1
namespace case4_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_2 i = true → Holds x i
private def b0w : Weights := [(4,6749029227302898244569537600),(7,830502194910158617552235538677760),(11,-26996142654739484842563469312),(13,2978500307149031263420825920),(17,16878040947846418216840444550),(18,61812436145087590843244265756),(19,367778065180452527416760),(21,30370631522863042100562919200),(22,-25045660450197262820825962270),(24,-55671365125152230634430950),(25,-6749029227302898244569537600),(26,3374514613651449122284768800),(27,-6749029227302898244569537600),(28,3374514613651449122284768800),(29,33745146136514491222847688000),(30,3374514613651449122284768800),(34,18282878530427661948910),(38,225180901263)]
private def b0wq : List (ℤ × Form) := [(6749029227302898244569537600,PureRegularRowTable.r4.form),(830502194910158617552235538677760,PureRegularRowTable.r7.form),(-26996142654739484842563469312,PureRegularRowTable.r11.form),(2978500307149031263420825920,PureRegularRowTable.r13.form),(16878040947846418216840444550,PureRegularRowTable.r17.form),(61812436145087590843244265756,PureRegularRowTable.r18.form),(367778065180452527416760,PureRegularRowTable.r19.form),(30370631522863042100562919200,PureRegularRowTable.r21.form),(-25045660450197262820825962270,PureRegularRowTable.r22.form),(-55671365125152230634430950,PureRegularRowTable.r24.form),(-6749029227302898244569537600,PureRegularRowTable.r25.form),(3374514613651449122284768800,PureRegularRowTable.r26.form),(-6749029227302898244569537600,PureRegularRowTable.r27.form),(3374514613651449122284768800,PureRegularRowTable.r28.form),(33745146136514491222847688000,PureRegularRowTable.r29.form),(3374514613651449122284768800,PureRegularRowTable.r30.form),(18282878530427661948910,PureRegularRowTable.r34.form),(225180901263,PureRegularRowTable.r38.form)]
private theorem b0w_scan : scanOk active4_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_2 b0w b0wq 259575477240993861909868951414500 x hx h (by decide)
    (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4_2
namespace case5_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_0 i = true → Holds x i
private def b0w : Weights := [(0,131222059741731464087766680207360),(1,35787834475017672023936367329280),(2,23858556316678448015957578219520),(3,23858556316678448015957578219520),(4,101775082322181320339364000),(5,214727006850106032143618203975680),(6,59646390791696120039893945548800),(8,35787834475017672023936367329280),(9,-56883230964370842018026300),(10,-56883230964370842018026300),(11,-407100717530223780487495680),(12,28441615482185421009013150),(13,50887541161090660169682000),(14,5688323096437084201802630),(17,443980989376194404374903480),(18,1356148771108231127722833100),(20,155179807254524279689839800),(21,457987870449815941527138000),(24,-5167645220578769869731288),(25,-101775082322181320339364000),(26,50887541161090660169682000),(27,-101775082322181320339364000),(28,50887541161090660169682000),(29,508875411610906601696820000),(30,50887541161090660169682000),(32,28085028372710705813757),(39,56193253850)]
private def b0wq : List (ℤ × Form) := [(131222059741731464087766680207360,PureRegularRowTable.r0.form),(35787834475017672023936367329280,PureRegularRowTable.r1.form),(23858556316678448015957578219520,PureRegularRowTable.r2.form),(23858556316678448015957578219520,PureRegularRowTable.r3.form),(101775082322181320339364000,PureRegularRowTable.r4.form),(214727006850106032143618203975680,PureRegularRowTable.r5.form),(59646390791696120039893945548800,PureRegularRowTable.r6.form),(35787834475017672023936367329280,PureRegularRowTable.r8.form),(-56883230964370842018026300,PureRegularRowTable.r9.form),(-56883230964370842018026300,PureRegularRowTable.r10.form),(-407100717530223780487495680,PureRegularRowTable.r11.form),(28441615482185421009013150,PureRegularRowTable.r12.form),(50887541161090660169682000,PureRegularRowTable.r13.form),(5688323096437084201802630,PureRegularRowTable.r14.form),(443980989376194404374903480,PureRegularRowTable.r17.form),(1356148771108231127722833100,PureRegularRowTable.r18.form),(155179807254524279689839800,PureRegularRowTable.r20.form),(457987870449815941527138000,PureRegularRowTable.r21.form),(-5167645220578769869731288,PureRegularRowTable.r24.form),(-101775082322181320339364000,PureRegularRowTable.r25.form),(50887541161090660169682000,PureRegularRowTable.r26.form),(-101775082322181320339364000,PureRegularRowTable.r27.form),(50887541161090660169682000,PureRegularRowTable.r28.form),(508875411610906601696820000,PureRegularRowTable.r29.form),(50887541161090660169682000,PureRegularRowTable.r30.form),(28085028372710705813757,PureRegularRowTable.r32.form),(56193253850,PureRegularRowTable.r39.form)]
private theorem b0w_scan : scanOk active5_0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_0 b0w b0wq 11797385497258825095734888677003 x hx h (by decide)
    (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5_0
namespace case5_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_1 i = true → Holds x i
private def b0w : Weights := [(0,1312087267980367237503485030170624),(1,357841982176463792046405008228352),(2,238561321450975861364270005485568),(3,238561321450975861364270005485568),(4,1017362512917501232629104100),(5,2147051893058782752278430049370112),(6,596403303627439653410675013713920),(8,357841982176463792046405008228352),(9,-568774512889327672396349920),(10,-568774512889327672396349920),(11,-4069453932603702253077921792),(12,284387256444663836198174960),(13,508681256458750616314552050),(14,56877451288932767239634992),(17,4438745996718030494796033632),(18,13557315682724354216285612390),(20,1551740278635216731793750520),(21,4578131308128755546830968450),(22,280850283727107058137570),(24,-51676452205787698697312880),(25,-1017362512917501232629104100),(26,508681256458750616314552050),(27,-1017362512917501232629104100),(28,508681256458750616314552050),(29,5086812564587506163145520500),(30,508681256458750616314552050),(33,280850283727107058137570),(39,561776300665)]
private def b0wq : List (ℤ × Form) := [(1312087267980367237503485030170624,PureRegularRowTable.r0.form),(357841982176463792046405008228352,PureRegularRowTable.r1.form),(238561321450975861364270005485568,PureRegularRowTable.r2.form),(238561321450975861364270005485568,PureRegularRowTable.r3.form),(1017362512917501232629104100,PureRegularRowTable.r4.form),(2147051893058782752278430049370112,PureRegularRowTable.r5.form),(596403303627439653410675013713920,PureRegularRowTable.r6.form),(357841982176463792046405008228352,PureRegularRowTable.r8.form),(-568774512889327672396349920,PureRegularRowTable.r9.form),(-568774512889327672396349920,PureRegularRowTable.r10.form),(-4069453932603702253077921792,PureRegularRowTable.r11.form),(284387256444663836198174960,PureRegularRowTable.r12.form),(508681256458750616314552050,PureRegularRowTable.r13.form),(56877451288932767239634992,PureRegularRowTable.r14.form),(4438745996718030494796033632,PureRegularRowTable.r17.form),(13557315682724354216285612390,PureRegularRowTable.r18.form),(1551740278635216731793750520,PureRegularRowTable.r20.form),(4578131308128755546830968450,PureRegularRowTable.r21.form),(280850283727107058137570,PureRegularRowTable.r22.form),(-51676452205787698697312880,PureRegularRowTable.r24.form),(-1017362512917501232629104100,PureRegularRowTable.r25.form),(508681256458750616314552050,PureRegularRowTable.r26.form),(-1017362512917501232629104100,PureRegularRowTable.r27.form),(508681256458750616314552050,PureRegularRowTable.r28.form),(5086812564587506163145520500,PureRegularRowTable.r29.form),(508681256458750616314552050,PureRegularRowTable.r30.form),(280850283727107058137570,PureRegularRowTable.r33.form),(561776300665,PureRegularRowTable.r39.form)]
private theorem b0w_scan : scanOk active5_1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_1 b0w b0wq 117925404996781458651568918780994 x hx h (by decide)
    (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5_1
namespace case5_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_2 i = true → Holds x i
private def b0w : Weights := [(4,6749053793779129097580994800),(7,830503398133782973048282108919808),(11,-26996240920738122013685579776),(13,2978512016645412969387439296),(17,16878100402779329688305804906),(18,61812738566322614318688850008),(19,369758491148138871620840),(21,30370742072006080939114476600),(22,-25045758913195475413259581426),(24,-55671583988197815334565610),(25,-6749053793779129097580994800),(26,3374526896889564548790497400),(27,-6749053793779129097580994800),(28,3374526896889564548790497400),(29,33745268968895645487904974000),(30,3374526896889564548790497400),(34,18282950406633108484258),(39,225180901263)]
private def b0wq : List (ℤ × Form) := [(6749053793779129097580994800,PureRegularRowTable.r4.form),(830503398133782973048282108919808,PureRegularRowTable.r7.form),(-26996240920738122013685579776,PureRegularRowTable.r11.form),(2978512016645412969387439296,PureRegularRowTable.r13.form),(16878100402779329688305804906,PureRegularRowTable.r17.form),(61812738566322614318688850008,PureRegularRowTable.r18.form),(369758491148138871620840,PureRegularRowTable.r19.form),(30370742072006080939114476600,PureRegularRowTable.r21.form),(-25045758913195475413259581426,PureRegularRowTable.r22.form),(-55671583988197815334565610,PureRegularRowTable.r24.form),(-6749053793779129097580994800,PureRegularRowTable.r25.form),(3374526896889564548790497400,PureRegularRowTable.r26.form),(-6749053793779129097580994800,PureRegularRowTable.r27.form),(3374526896889564548790497400,PureRegularRowTable.r28.form),(33745268968895645487904974000,PureRegularRowTable.r29.form),(3374526896889564548790497400,PureRegularRowTable.r30.form),(18282950406633108484258,PureRegularRowTable.r34.form),(225180901263,PureRegularRowTable.r39.form)]
private theorem b0w_scan : scanOk active5_2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_2 b0w b0wq 259590667314468070396108508610612 x hx h (by decide)
    (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan).2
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
