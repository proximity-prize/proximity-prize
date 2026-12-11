import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelFlatWronskian
section Merged_BetaKernelFlatWronskian
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace FlatWronskianRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r12 : Row := ⟨(n 2097152 (n 0 (n (-8) z (n 1 z z)) (n 0 (n (-2) z z) z)) (n 0 (n 0 (n (-2) z z) z) (n 2 z z))), .le⟩
def r13 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097158 (n (-2) (n (-12) z (n 4 z z)) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097158 (n (-2) (n (-12) z (n 4 z z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r19 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r20 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r21 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r22 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end FlatWronskianRowTable
namespace flatWronskian
open FlatWronskianRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 13) || [13,14,15].contains i
def active1 (i : ℕ) : Bool := (i < 13) || [13,14,16].contains i
def active2 (i : ℕ) : Bool := (i < 13) || [13,15,17].contains i
def active3 (i : ℕ) : Bool := (i < 13) || [13,16,17].contains i
def active4 (i : ℕ) : Bool := (i < 13) || [14,15,18].contains i
def active5 (i : ℕ) : Bool := (i < 13) || [14,16,18].contains i
def active6 (i : ℕ) : Bool := (i < 13) || [15,17,18].contains i
def active7 (i : ℕ) : Bool := (i < 13) || [16,17,18].contains i
def active8 (i : ℕ) : Bool := (i < 13) || [14,15,19].contains i
def active9 (i : ℕ) : Bool := (i < 13) || [14,16,19].contains i
def active10 (i : ℕ) : Bool := (i < 13) || [15,17,19].contains i
def active11 (i : ℕ) : Bool := (i < 13) || [16,17,19].contains i
def active12 (i : ℕ) : Bool := (i < 13) || [14,15,20].contains i
def active13 (i : ℕ) : Bool := (i < 13) || [14,16,20].contains i
def active14 (i : ℕ) : Bool := (i < 13) || [15,17,20].contains i
def active15 (i : ℕ) : Bool := (i < 13) || [16,17,20].contains i
def active16 (i : ℕ) : Bool := (i < 13) || [14,15,21].contains i
def active17 (i : ℕ) : Bool := (i < 13) || [14,16,21].contains i
def active18 (i : ℕ) : Bool := (i < 13) || [15,17,21].contains i
def active19 (i : ℕ) : Bool := (i < 13) || [16,17,21].contains i
def active20 (i : ℕ) : Bool := (i < 13) || [14,15,22].contains i
def active21 (i : ℕ) : Bool := (i < 13) || [14,16,22].contains i
def active22 (i : ℕ) : Bool := (i < 13) || [15,17,22].contains i
def active23 (i : ℕ) : Bool := (i < 13) || [16,17,22].contains i
def active (branch : Fin 24) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23] branch
def Satisfies (branch : Fin 24) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 13
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,28000),(3,1200),(5,-1200),(6,1400),(7,500),(9,100),(10,400),(12,200),(13,3),(14,400)]
private def b0wq : List (ℤ × Form) := [(28000,FlatWronskianRowTable.r1.form),(1200,FlatWronskianRowTable.r3.form),(-1200,FlatWronskianRowTable.r5.form),(1400,FlatWronskianRowTable.r6.form),(500,FlatWronskianRowTable.r7.form),(100,FlatWronskianRowTable.r9.form),(400,FlatWronskianRowTable.r10.form),(200,FlatWronskianRowTable.r12.form),(3,FlatWronskianRowTable.r13.form),(400,FlatWronskianRowTable.r14.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 296855747 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(1,28000),(3,1200),(5,-1200),(6,1400),(7,500),(9,100),(10,400),(12,200),(13,3),(14,400)]
private def b1wq : List (ℤ × Form) := [(28000,FlatWronskianRowTable.r1.form),(1200,FlatWronskianRowTable.r3.form),(-1200,FlatWronskianRowTable.r5.form),(1400,FlatWronskianRowTable.r6.form),(500,FlatWronskianRowTable.r7.form),(100,FlatWronskianRowTable.r9.form),(400,FlatWronskianRowTable.r10.form),(200,FlatWronskianRowTable.r12.form),(3,FlatWronskianRowTable.r13.form),(400,FlatWronskianRowTable.r14.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 296855747 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(1,9300),(3,400),(5,-400),(6,400),(8,50),(9,100),(10,100),(12,50),(13,1),(17,100)]
private def b2wq : List (ℤ × Form) := [(9300,FlatWronskianRowTable.r1.form),(400,FlatWronskianRowTable.r3.form),(-400,FlatWronskianRowTable.r5.form),(400,FlatWronskianRowTable.r6.form),(50,FlatWronskianRowTable.r8.form),(100,FlatWronskianRowTable.r9.form),(100,FlatWronskianRowTable.r10.form),(50,FlatWronskianRowTable.r12.form),(1,FlatWronskianRowTable.r13.form),(100,FlatWronskianRowTable.r17.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 92895949 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(1,9300),(3,400),(5,-400),(6,400),(8,50),(9,100),(10,100),(12,50),(13,1),(17,100)]
private def b3wq : List (ℤ × Form) := [(9300,FlatWronskianRowTable.r1.form),(400,FlatWronskianRowTable.r3.form),(-400,FlatWronskianRowTable.r5.form),(400,FlatWronskianRowTable.r6.form),(50,FlatWronskianRowTable.r8.form),(100,FlatWronskianRowTable.r9.form),(100,FlatWronskianRowTable.r10.form),(50,FlatWronskianRowTable.r12.form),(1,FlatWronskianRowTable.r13.form),(100,FlatWronskianRowTable.r17.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 92895949 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(1,55996),(3,2400),(4,6),(5,-2400),(6,2792),(7,995),(9,199),(10,796),(12,398),(14,796),(18,6)]
private def b4wq : List (ℤ × Form) := [(55996,FlatWronskianRowTable.r1.form),(2400,FlatWronskianRowTable.r3.form),(6,FlatWronskianRowTable.r4.form),(-2400,FlatWronskianRowTable.r5.form),(2792,FlatWronskianRowTable.r6.form),(995,FlatWronskianRowTable.r7.form),(199,FlatWronskianRowTable.r9.form),(796,FlatWronskianRowTable.r10.form),(398,FlatWronskianRowTable.r12.form),(796,FlatWronskianRowTable.r14.form),(6,FlatWronskianRowTable.r18.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 592984781 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(1,55996),(3,2400),(4,6),(5,-2400),(6,2792),(7,995),(9,199),(10,796),(12,398),(14,796),(18,6)]
private def b5wq : List (ℤ × Form) := [(55996,FlatWronskianRowTable.r1.form),(2400,FlatWronskianRowTable.r3.form),(6,FlatWronskianRowTable.r4.form),(-2400,FlatWronskianRowTable.r5.form),(2792,FlatWronskianRowTable.r6.form),(995,FlatWronskianRowTable.r7.form),(199,FlatWronskianRowTable.r9.form),(796,FlatWronskianRowTable.r10.form),(398,FlatWronskianRowTable.r12.form),(796,FlatWronskianRowTable.r14.form),(6,FlatWronskianRowTable.r18.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 592984781 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(1,37198),(3,1600),(4,4),(5,-1600),(6,1596),(8,199),(9,398),(10,398),(12,199),(17,398),(18,4)]
private def b6wq : List (ℤ × Form) := [(37198,FlatWronskianRowTable.r1.form),(1600,FlatWronskianRowTable.r3.form),(4,FlatWronskianRowTable.r4.form),(-1600,FlatWronskianRowTable.r5.form),(1596,FlatWronskianRowTable.r6.form),(199,FlatWronskianRowTable.r8.form),(398,FlatWronskianRowTable.r9.form),(398,FlatWronskianRowTable.r10.form),(199,FlatWronskianRowTable.r12.form),(398,FlatWronskianRowTable.r17.form),(4,FlatWronskianRowTable.r18.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 371220440 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(1,37198),(3,1600),(4,4),(5,-1600),(6,1596),(8,199),(9,398),(10,398),(12,199),(17,398),(18,4)]
private def b7wq : List (ℤ × Form) := [(37198,FlatWronskianRowTable.r1.form),(1600,FlatWronskianRowTable.r3.form),(4,FlatWronskianRowTable.r4.form),(-1600,FlatWronskianRowTable.r5.form),(1596,FlatWronskianRowTable.r6.form),(199,FlatWronskianRowTable.r8.form),(398,FlatWronskianRowTable.r9.form),(398,FlatWronskianRowTable.r10.form),(199,FlatWronskianRowTable.r12.form),(398,FlatWronskianRowTable.r17.form),(4,FlatWronskianRowTable.r18.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 371220440 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(0,1337492817031108188),(2,186723436633698092),(3,186722002387014292),(4,-840153024956526036),(5,960174885664601184),(7,300054651770187870),(9,60010930354037574),(10,240043721416150296),(11,188609294112894588),(12,120021860708075148),(14,240043721416150296),(19,7)]
private def b8wq : List (ℤ × Form) := [(1337492817031108188,FlatWronskianRowTable.r0.form),(186723436633698092,FlatWronskianRowTable.r2.form),(186722002387014292,FlatWronskianRowTable.r3.form),(-840153024956526036,FlatWronskianRowTable.r4.form),(960174885664601184,FlatWronskianRowTable.r5.form),(300054651770187870,FlatWronskianRowTable.r7.form),(60010930354037574,FlatWronskianRowTable.r9.form),(240043721416150296,FlatWronskianRowTable.r10.form),(188609294112894588,FlatWronskianRowTable.r11.form),(120021860708075148,FlatWronskianRowTable.r12.form),(240043721416150296,FlatWronskianRowTable.r14.form),(7,FlatWronskianRowTable.r19.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 13846389286401514905462 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(0,1337492817031108188),(2,186723436633698092),(3,186722002387014292),(4,-840153024956526036),(5,960174885664601184),(7,300054651770187870),(9,60010930354037574),(10,240043721416150296),(11,188609294112894588),(12,120021860708075148),(14,240043721416150296),(19,7)]
private def b9wq : List (ℤ × Form) := [(1337492817031108188,FlatWronskianRowTable.r0.form),(186723436633698092,FlatWronskianRowTable.r2.form),(186722002387014292,FlatWronskianRowTable.r3.form),(-840153024956526036,FlatWronskianRowTable.r4.form),(960174885664601184,FlatWronskianRowTable.r5.form),(300054651770187870,FlatWronskianRowTable.r7.form),(60010930354037574,FlatWronskianRowTable.r9.form),(240043721416150296,FlatWronskianRowTable.r10.form),(188609294112894588,FlatWronskianRowTable.r11.form),(120021860708075148,FlatWronskianRowTable.r12.form),(240043721416150296,FlatWronskianRowTable.r14.form),(7,FlatWronskianRowTable.r19.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 13846389286401514905462 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(0,4605300259813850460),(2,712592030151998004),(3,712586907842413004),(4,-3000546517701878700),(5,3600655821242254440),(9,420076512478263018),(10,1020185816018638758),(11,502144820820230460),(12,360065582124225444),(15,60010930354037574),(17,720131164248450888),(19,25)]
private def b10wq : List (ℤ × Form) := [(4605300259813850460,FlatWronskianRowTable.r0.form),(712592030151998004,FlatWronskianRowTable.r2.form),(712586907842413004,FlatWronskianRowTable.r3.form),(-3000546517701878700,FlatWronskianRowTable.r4.form),(3600655821242254440,FlatWronskianRowTable.r5.form),(420076512478263018,FlatWronskianRowTable.r9.form),(1020185816018638758,FlatWronskianRowTable.r10.form),(502144820820230460,FlatWronskianRowTable.r11.form),(360065582124225444,FlatWronskianRowTable.r12.form),(60010930354037574,FlatWronskianRowTable.r15.form),(720131164248450888,FlatWronskianRowTable.r17.form),(25,FlatWronskianRowTable.r19.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 29432186880289184062820 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(0,1930314625751634084),(2,339145156884601820),(3,339142903068384420),(4,-1320240467788826628),(5,1680306049913052072),(9,120021860708075148),(10,480087442832300592),(11,124926232594441284),(12,120021860708075148),(16,60010930354037574),(17,300054651770187870),(19,11)]
private def b11wq : List (ℤ × Form) := [(1930314625751634084,FlatWronskianRowTable.r0.form),(339145156884601820,FlatWronskianRowTable.r2.form),(339142903068384420,FlatWronskianRowTable.r3.form),(-1320240467788826628,FlatWronskianRowTable.r4.form),(1680306049913052072,FlatWronskianRowTable.r5.form),(120021860708075148,FlatWronskianRowTable.r9.form),(480087442832300592,FlatWronskianRowTable.r10.form),(124926232594441284,FlatWronskianRowTable.r11.form),(120021860708075148,FlatWronskianRowTable.r12.form),(60010930354037574,FlatWronskianRowTable.r16.form),(300054651770187870,FlatWronskianRowTable.r17.form),(11,FlatWronskianRowTable.r19.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 1739648351207570402192 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(0,2674988776423791188),(2,373387514296891036),(3,373381319758711836),(4,-1680305934530662138),(5,1920349639463613872),(7,600109262332379335),(9,120021852466475867),(10,480087409865903468),(11,377221888368696788),(12,240043704932951734),(14,480087409865903468),(20,14)]
private def b12wq : List (ℤ × Form) := [(2674988776423791188,FlatWronskianRowTable.r0.form),(373387514296891036,FlatWronskianRowTable.r2.form),(373381319758711836,FlatWronskianRowTable.r3.form),(-1680305934530662138,FlatWronskianRowTable.r4.form),(1920349639463613872,FlatWronskianRowTable.r5.form),(600109262332379335,FlatWronskianRowTable.r7.form),(120021852466475867,FlatWronskianRowTable.r9.form),(480087409865903468,FlatWronskianRowTable.r10.form),(377221888368696788,FlatWronskianRowTable.r11.form),(240043704932951734,FlatWronskianRowTable.r12.form),(480087409865903468,FlatWronskianRowTable.r14.form),(14,FlatWronskianRowTable.r20.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 27736223857623979020553 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(0,2674988776423791188),(2,373387514296891036),(3,373381319758711836),(4,-1680305934530662138),(5,1920349639463613872),(7,600109262332379335),(9,120021852466475867),(10,480087409865903468),(11,377221888368696788),(12,240043704932951734),(14,480087409865903468),(20,14)]
private def b13wq : List (ℤ × Form) := [(2674988776423791188,FlatWronskianRowTable.r0.form),(373387514296891036,FlatWronskianRowTable.r2.form),(373381319758711836,FlatWronskianRowTable.r3.form),(-1680305934530662138,FlatWronskianRowTable.r4.form),(1920349639463613872,FlatWronskianRowTable.r5.form),(600109262332379335,FlatWronskianRowTable.r7.form),(120021852466475867,FlatWronskianRowTable.r9.form),(480087409865903468,FlatWronskianRowTable.r10.form),(377221888368696788,FlatWronskianRowTable.r11.form),(240043704932951734,FlatWronskianRowTable.r12.form),(480087409865903468,FlatWronskianRowTable.r14.form),(14,FlatWronskianRowTable.r20.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 27736223857623979020553 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(0,27631835297685112440),(2,4274916173104348796),(3,4274849803052428796),(4,-18003277869971380050),(5,21603933443965656060),(9,2520458901795993207),(10,6121114475790269217),(11,3012904354237672440),(12,2160393344396565606),(15,360065557399427601),(17,4320786688793131212),(20,150)]
private def b14wq : List (ℤ × Form) := [(27631835297685112440,FlatWronskianRowTable.r0.form),(4274916173104348796,FlatWronskianRowTable.r2.form),(4274849803052428796,FlatWronskianRowTable.r3.form),(-18003277869971380050,FlatWronskianRowTable.r4.form),(21603933443965656060,FlatWronskianRowTable.r5.form),(2520458901795993207,FlatWronskianRowTable.r9.form),(6121114475790269217,FlatWronskianRowTable.r10.form),(3012904354237672440,FlatWronskianRowTable.r11.form),(2160393344396565606,FlatWronskianRowTable.r12.form),(360065557399427601,FlatWronskianRowTable.r15.form),(4320786688793131212,FlatWronskianRowTable.r17.form),(150,FlatWronskianRowTable.r20.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 177058614724255342349380 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(0,11581902639142365312),(2,2034591087323002580),(3,2034561884500157780),(4,-7921442262787407222),(5,10081835607183972828),(9,720131114798855202),(10,2880524459195420808),(11,749573024025491712),(12,720131114798855202),(16,360065557399427601),(17,1800327786997138005),(20,66)]
private def b15wq : List (ℤ × Form) := [(11581902639142365312,FlatWronskianRowTable.r0.form),(2034591087323002580,FlatWronskianRowTable.r2.form),(2034561884500157780,FlatWronskianRowTable.r3.form),(-7921442262787407222,FlatWronskianRowTable.r4.form),(10081835607183972828,FlatWronskianRowTable.r5.form),(720131114798855202,FlatWronskianRowTable.r9.form),(2880524459195420808,FlatWronskianRowTable.r10.form),(749573024025491712,FlatWronskianRowTable.r11.form),(720131114798855202,FlatWronskianRowTable.r12.form),(360065557399427601,FlatWronskianRowTable.r16.form),(1800327786997138005,FlatWronskianRowTable.r17.form),(66,FlatWronskianRowTable.r20.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 10642711840741065936466 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(0,16049913799023301068),(2,2240681238857487956),(3,2240664027897282356),(4,-10081836296117660298),(5,11522098624134468912),(7,3600655820042021535),(9,720131164008404307),(10,2880524656033617228),(11,2263311528600310668),(12,1440262328016808614),(14,2880524656033617228),(21,42)]
private def b16wq : List (ℤ × Form) := [(16049913799023301068,FlatWronskianRowTable.r0.form),(2240681238857487956,FlatWronskianRowTable.r2.form),(2240664027897282356,FlatWronskianRowTable.r3.form),(-10081836296117660298,FlatWronskianRowTable.r4.form),(11522098624134468912,FlatWronskianRowTable.r5.form),(3600655820042021535,FlatWronskianRowTable.r7.form),(720131164008404307,FlatWronskianRowTable.r9.form),(2880524656033617228,FlatWronskianRowTable.r10.form),(2263311528600310668,FlatWronskianRowTable.r11.form),(1440262328016808614,FlatWronskianRowTable.r12.form),(2880524656033617228,FlatWronskianRowTable.r14.form),(42,FlatWronskianRowTable.r21.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 166156671381320852212273 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(0,16049913799023301068),(2,2240681238857487956),(3,2240664027897282356),(4,-10081836296117660298),(5,11522098624134468912),(7,3600655820042021535),(9,720131164008404307),(10,2880524656033617228),(11,2263311528600310668),(12,1440262328016808614),(14,2880524656033617228),(21,42)]
private def b17wq : List (ℤ × Form) := [(16049913799023301068,FlatWronskianRowTable.r0.form),(2240681238857487956,FlatWronskianRowTable.r2.form),(2240664027897282356,FlatWronskianRowTable.r3.form),(-10081836296117660298,FlatWronskianRowTable.r4.form),(11522098624134468912,FlatWronskianRowTable.r5.form),(3600655820042021535,FlatWronskianRowTable.r7.form),(720131164008404307,FlatWronskianRowTable.r9.form),(2880524656033617228,FlatWronskianRowTable.r10.form),(2263311528600310668,FlatWronskianRowTable.r11.form),(1440262328016808614,FlatWronskianRowTable.r12.form),(2880524656033617228,FlatWronskianRowTable.r14.form),(42,FlatWronskianRowTable.r21.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 166156671381320852212273 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(0,55263603099344920080),(2,8551104358973622172),(3,8551042891258602172),(4,-36006558200420215350),(5,43207869840504258420),(9,5040918148058830149),(10,12242229788142873219),(11,6025737847834240080),(12,4320786984050425842),(15,720131164008404307),(17,8641573968100851684),(21,150)]
private def b18wq : List (ℤ × Form) := [(55263603099344920080,FlatWronskianRowTable.r0.form),(8551104358973622172,FlatWronskianRowTable.r2.form),(8551042891258602172,FlatWronskianRowTable.r3.form),(-36006558200420215350,FlatWronskianRowTable.r4.form),(43207869840504258420,FlatWronskianRowTable.r5.form),(5040918148058830149,FlatWronskianRowTable.r9.form),(12242229788142873219,FlatWronskianRowTable.r10.form),(6025737847834240080,FlatWronskianRowTable.r11.form),(4320786984050425842,FlatWronskianRowTable.r12.form),(720131164008404307,FlatWronskianRowTable.r15.form),(8641573968100851684,FlatWronskianRowTable.r17.form),(150,FlatWronskianRowTable.r21.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 353186242445343238355660 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(0,7721258500432772648),(2,1356580627086215420),(3,1356571611821345820),(4,-5280961869394964918),(5,6721224197411773532),(9,480087442672269538),(10,1920349770689078152),(11,499704930211206248),(12,480087442672269538),(16,240043721336134769),(17,1200218606680673845),(21,22)]
private def b19wq : List (ℤ × Form) := [(7721258500432772648,FlatWronskianRowTable.r0.form),(1356580627086215420,FlatWronskianRowTable.r2.form),(1356571611821345820,FlatWronskianRowTable.r3.form),(-5280961869394964918,FlatWronskianRowTable.r4.form),(6721224197411773532,FlatWronskianRowTable.r5.form),(480087442672269538,FlatWronskianRowTable.r9.form),(1920349770689078152,FlatWronskianRowTable.r10.form),(499704930211206248,FlatWronskianRowTable.r11.form),(480087442672269538,FlatWronskianRowTable.r12.form),(240043721336134769,FlatWronskianRowTable.r16.form),(1200218606680673845,FlatWronskianRowTable.r17.form),(22,FlatWronskianRowTable.r21.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 6958593402452522516114 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(0,16049932653192749940),(2,2240325085034457068),(3,2240287917805381868),(4,-10081835603823320694),(5,11522097832940937936),(7,3600655572794043105),(9,720131114558808621),(10,2880524458235234484),(11,2263331329457756340),(12,1440262229117617242),(14,2880524458235234484),(22,42)]
private def b20wq : List (ℤ × Form) := [(16049932653192749940,FlatWronskianRowTable.r0.form),(2240325085034457068,FlatWronskianRowTable.r2.form),(2240287917805381868,FlatWronskianRowTable.r3.form),(-10081835603823320694,FlatWronskianRowTable.r4.form),(11522097832940937936,FlatWronskianRowTable.r5.form),(3600655572794043105,FlatWronskianRowTable.r7.form),(720131114558808621,FlatWronskianRowTable.r9.form),(2880524458235234484,FlatWronskianRowTable.r10.form),(2263331329457756340,FlatWronskianRowTable.r11.form),(1440262229117617242,FlatWronskianRowTable.r12.form),(2880524458235234484,FlatWronskianRowTable.r14.form),(42,FlatWronskianRowTable.r22.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 166417343090246547470047 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(0,16049932653192749940),(2,2240325085034457068),(3,2240287917805381868),(4,-10081835603823320694),(5,11522097832940937936),(7,3600655572794043105),(9,720131114558808621),(10,2880524458235234484),(11,2263331329457756340),(12,1440262229117617242),(14,2880524458235234484),(22,42)]
private def b21wq : List (ℤ × Form) := [(16049932653192749940,FlatWronskianRowTable.r0.form),(2240325085034457068,FlatWronskianRowTable.r2.form),(2240287917805381868,FlatWronskianRowTable.r3.form),(-10081835603823320694,FlatWronskianRowTable.r4.form),(11522097832940937936,FlatWronskianRowTable.r5.form),(3600655572794043105,FlatWronskianRowTable.r7.form),(720131114558808621,FlatWronskianRowTable.r9.form),(2880524458235234484,FlatWronskianRowTable.r10.form),(2263331329457756340,FlatWronskianRowTable.r11.form),(1440262229117617242,FlatWronskianRowTable.r12.form),(2880524458235234484,FlatWronskianRowTable.r14.form),(42,FlatWronskianRowTable.r22.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 166417343090246547470047 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(0,55263670576948939440),(2,8549832343358343716),(3,8549699603254503716),(4,-36006555727940431050),(5,43207866873528517260),(9,5040917801911660347),(10,12242228947499746557),(11,6025808706466819440),(12,4320786687352851726),(15,720131114558808621),(17,8641573374705703452),(22,150)]
private def b22wq : List (ℤ × Form) := [(55263670576948939440,FlatWronskianRowTable.r0.form),(8549832343358343716,FlatWronskianRowTable.r2.form),(8549699603254503716,FlatWronskianRowTable.r3.form),(-36006555727940431050,FlatWronskianRowTable.r4.form),(43207866873528517260,FlatWronskianRowTable.r5.form),(5040917801911660347,FlatWronskianRowTable.r9.form),(12242228947499746557,FlatWronskianRowTable.r10.form),(6025808706466819440,FlatWronskianRowTable.r11.form),(4320786687352851726,FlatWronskianRowTable.r12.form),(720131114558808621,FlatWronskianRowTable.r15.form),(8641573374705703452,FlatWronskianRowTable.r17.form),(150,FlatWronskianRowTable.r22.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 354117229330383714300580 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(0,23163805270563439560),(2,4069182173289429580),(3,4069123767643739980),(4,-15842884520293789662),(5,20163671207646641388),(9,1440262229117617242),(10,5761048916470468968),(11,1499146047551306760),(12,1440262229117617242),(16,720131114558808621),(17,3600655572794043105),(22,66)]
private def b23wq : List (ℤ × Form) := [(23163805270563439560,FlatWronskianRowTable.r0.form),(4069182173289429580,FlatWronskianRowTable.r2.form),(4069123767643739980,FlatWronskianRowTable.r3.form),(-15842884520293789662,FlatWronskianRowTable.r4.form),(20163671207646641388,FlatWronskianRowTable.r5.form),(1440262229117617242,FlatWronskianRowTable.r9.form),(5761048916470468968,FlatWronskianRowTable.r10.form),(1499146047551306760,FlatWronskianRowTable.r11.form),(1440262229117617242,FlatWronskianRowTable.r12.form),(720131114558808621,FlatWronskianRowTable.r16.form),(3600655572794043105,FlatWronskianRowTable.r17.form),(66,FlatWronskianRowTable.r22.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 21285423674348854594970 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
end flatWronskian
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelFlatWronskian

-- merged module BetaKernelFlatWronskianRows
section Merged_BetaKernelFlatWronskianRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
open FlatWronskianRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.flatWronskian.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.flatWronskian.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.flatWronskian.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.flatWronskian.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.flatWronskian.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.flatWronskian.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.flatWronskian.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.flatWronskian.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.flatWronskian.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.flatWronskian.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.flatWronskian.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.flatWronskian.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.flatWronskian.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.flatWronskian.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.flatWronskian.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2097158 : ℚ) + ((-(2 : ℚ)) * (x 1)) + ((-(12 : ℚ)) * (x 3)) + ((-(5 : ℚ)) * (x 8)) + ((4 : ℚ) * (x 11))) ≤ (0 : ℚ))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.flatWronskian.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((2097158 : ℚ) + ((-(2 : ℚ)) * (x 1)) + ((-(12 : ℚ)) * (x 3)) + ((-(4 : ℚ)) * (x 8)) + ((-(1 : ℚ)) * (x 9)) + ((4 : ℚ) * (x 11))) ≤ (0 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.flatWronskian.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.flatWronskian.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.flatWronskian.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
structure NativeRows (x : ℕ → ℚ) : Prop where
  row0 : Predicate0 x
  row1 : Predicate1 x
  row2 : Predicate2 x
  row3 : Predicate3 x
  row4 : Predicate4 x
  row5 : Predicate5 x
  row6 : Predicate6 x
  row7 : Predicate7 x
  row8 : Predicate8 x
  row9 : Predicate9 x
  row10 : Predicate10 x
  row11 : Predicate11 x
  row12 : Predicate12 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate13 x ∨ Predicate18 x ∨ Predicate19 x ∨ Predicate20 x ∨ Predicate21 x ∨ Predicate22 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate14 x ∨ Predicate17 x
def PolarLower (x : ℕ → ℚ) : Prop := Predicate15 x ∨ Predicate16 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case0.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate15 x hx u
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case1.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate16 x hx u
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case2.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate15 x hx u
  · exact predicate17 x hx h
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case3.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate16 x hx u
  · exact predicate17 x hx h
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case4.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate18 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case5.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate18 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case6.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case7.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case8.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate19 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case9.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate19 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case10.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case11.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case12.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate20 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case13.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate20 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case14.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case15.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case16.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate21 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case17.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate21 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case18.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case19.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case20.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate22 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case21.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate22 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case22.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case23.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (price : PriceFailure x) (companion : CompanionUpper x) (polar : PolarLower x) : False := by
  have rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i := by
    suffices proof : ∀ i : Fin 13, BetaKernel.flatWronskian.Holds x i.val by
      exact fun i hi => proof ⟨i,hi⟩
    intro i
    fin_cases i
    · exact predicate0 x hx source.row0
    · exact predicate1 x hx source.row1
    · exact predicate2 x hx source.row2
    · exact predicate3 x hx source.row3
    · exact predicate4 x hx source.row4
    · exact predicate5 x hx source.row5
    · exact predicate6 x hx source.row6
    · exact predicate7 x hx source.row7
    · exact predicate8 x hx source.row8
    · exact predicate9 x hx source.row9
    · exact predicate10 x hx source.row10
    · exact predicate11 x hx source.row11
    · exact predicate12 x hx source.row12
  rcases price with p|p|p|p|p|p <;> rcases companion with h|h <;> rcases polar with u|u
  · exact exclude_case0 x hx rows p h u
  · exact exclude_case1 x hx rows p h u
  · exact exclude_case2 x hx rows p h u
  · exact exclude_case3 x hx rows p h u
  · exact exclude_case4 x hx rows p h u
  · exact exclude_case5 x hx rows p h u
  · exact exclude_case6 x hx rows p h u
  · exact exclude_case7 x hx rows p h u
  · exact exclude_case8 x hx rows p h u
  · exact exclude_case9 x hx rows p h u
  · exact exclude_case10 x hx rows p h u
  · exact exclude_case11 x hx rows p h u
  · exact exclude_case12 x hx rows p h u
  · exact exclude_case13 x hx rows p h u
  · exact exclude_case14 x hx rows p h u
  · exact exclude_case15 x hx rows p h u
  · exact exclude_case16 x hx rows p h u
  · exact exclude_case17 x hx rows p h u
  · exact exclude_case18 x hx rows p h u
  · exact exclude_case19 x hx rows p h u
  · exact exclude_case20 x hx rows p h u
  · exact exclude_case21 x hx rows p h u
  · exact exclude_case22 x hx rows p h u
  · exact exclude_case23 x hx rows p h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian

end Merged_BetaKernelFlatWronskianRows
