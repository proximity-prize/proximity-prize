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
def r3 : Row := ⟨(n (-40659) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433533) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r12 : Row := ⟨(n 2097152 (n 0 (n (-8) z (n 1 z z)) (n 0 (n (-2) z z) z)) (n 0 (n 0 (n (-2) z z) z) (n 2 z z))), .le⟩
def r13 : Row := ⟨(n 210447319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n 215690194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n (-23888263069523649583652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r20 : Row := ⟨(n (-23888229571294894695738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r21 : Row := ⟨(n (-47776526115158992525270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r22 : Row := ⟨(n (-47776459118701482749442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 169259359 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 169259359 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 169259359 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 169259359 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 338518717 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 338518717 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 338518717 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 338518717 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,6976503206945324),(2,852488440049666),(3,852483731625106),(4,-4330922814895838),(5,4949626074166672),(7,1546758148177085),(9,309351629635417),(10,1237406518541668),(11,1012401926837684),(12,618703259270834),(14,1237406518541668),(19,1)]
private def b0wq : List (ℤ × Form) := [(6976503206945324,FlatWronskianRowTable.r0.form),(852488440049666,FlatWronskianRowTable.r2.form),(852483731625106,FlatWronskianRowTable.r3.form),(-4330922814895838,FlatWronskianRowTable.r4.form),(4949626074166672,FlatWronskianRowTable.r5.form),(1546758148177085,FlatWronskianRowTable.r7.form),(309351629635417,FlatWronskianRowTable.r9.form),(1237406518541668,FlatWronskianRowTable.r10.form),(1012401926837684,FlatWronskianRowTable.r11.form),(618703259270834,FlatWronskianRowTable.r12.form),(1237406518541668,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 81085258956310835937 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,6976503206945324),(2,852488440049666),(3,852483731625106),(4,-4330922814895838),(5,4949626074166672),(7,1546758148177085),(9,309351629635417),(10,1237406518541668),(11,1012401926837684),(12,618703259270834),(14,1237406518541668),(19,1)]
private def b0wq : List (ℤ × Form) := [(6976503206945324,FlatWronskianRowTable.r0.form),(852488440049666,FlatWronskianRowTable.r2.form),(852483731625106,FlatWronskianRowTable.r3.form),(-4330922814895838,FlatWronskianRowTable.r4.form),(4949626074166672,FlatWronskianRowTable.r5.form),(1546758148177085,FlatWronskianRowTable.r7.form),(309351629635417,FlatWronskianRowTable.r9.form),(1237406518541668,FlatWronskianRowTable.r10.form),(1012401926837684,FlatWronskianRowTable.r11.form),(618703259270834,FlatWronskianRowTable.r12.form),(1237406518541668,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 81085258956310835937 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,833468165277813876),(2,108485645398668260),(3,108485080387721060),(4,-519710737787500560),(5,597667348455625644),(9,97445763335156355),(10,162409605558593925),(11,117776011664897076),(12,64963842223437570),(15,6496384222343757),(17,129927684446875140),(19,120)]
private def b0wq : List (ℤ × Form) := [(833468165277813876,FlatWronskianRowTable.r0.form),(108485645398668260,FlatWronskianRowTable.r2.form),(108485080387721060,FlatWronskianRowTable.r3.form),(-519710737787500560,FlatWronskianRowTable.r4.form),(597667348455625644,FlatWronskianRowTable.r5.form),(97445763335156355,FlatWronskianRowTable.r9.form),(162409605558593925,FlatWronskianRowTable.r10.form),(117776011664897076,FlatWronskianRowTable.r11.form),(64963842223437570,FlatWronskianRowTable.r12.form),(6496384222343757,FlatWronskianRowTable.r15.form),(129927684446875140,FlatWronskianRowTable.r17.form),(120,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 3639772492491804062334 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,540455030586110268),(2,72681130916582288),(3,72680763659466608),(4,-337811979561875364),(5,389783053340625420),(9,64963842223437570),(10,103942147557500112),(11,75255130737714348),(12,38978305334062542),(16,6496384222343757),(17,84452994890468841),(19,78)]
private def b0wq : List (ℤ × Form) := [(540455030586110268,FlatWronskianRowTable.r0.form),(72681130916582288,FlatWronskianRowTable.r2.form),(72680763659466608,FlatWronskianRowTable.r3.form),(-337811979561875364,FlatWronskianRowTable.r4.form),(389783053340625420,FlatWronskianRowTable.r5.form),(64963842223437570,FlatWronskianRowTable.r9.form),(103942147557500112,FlatWronskianRowTable.r10.form),(75255130737714348,FlatWronskianRowTable.r11.form),(38978305334062542,FlatWronskianRowTable.r12.form),(6496384222343757,FlatWronskianRowTable.r16.form),(84452994890468841,FlatWronskianRowTable.r17.form),(78,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 234217601863638328008 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,20929520689609590),(2,2557302678055036),(3,2557275370123996),(4,-12992767132412088),(5,14848876722756672),(7,4640273975861460),(9,928054795172292),(10,3712219180689168),(11,3037218656415030),(12,1856109590344584),(14,3712219180689168),(20,3)]
private def b0wq : List (ℤ × Form) := [(20929520689609590,FlatWronskianRowTable.r0.form),(2557302678055036,FlatWronskianRowTable.r2.form),(2557275370123996,FlatWronskianRowTable.r3.form),(-12992767132412088,FlatWronskianRowTable.r4.form),(14848876722756672,FlatWronskianRowTable.r5.form),(4640273975861460,FlatWronskianRowTable.r7.form),(928054795172292,FlatWronskianRowTable.r9.form),(3712219180689168,FlatWronskianRowTable.r10.form),(3037218656415030,FlatWronskianRowTable.r11.form),(1856109590344584,FlatWronskianRowTable.r12.form),(3712219180689168,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 243356147166674564490 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,20929520689609590),(2,2557302678055036),(3,2557275370123996),(4,-12992767132412088),(5,14848876722756672),(7,4640273975861460),(9,928054795172292),(10,3712219180689168),(11,3037218656415030),(12,1856109590344584),(14,3712219180689168),(20,3)]
private def b0wq : List (ℤ × Form) := [(20929520689609590,FlatWronskianRowTable.r0.form),(2557302678055036,FlatWronskianRowTable.r2.form),(2557275370123996,FlatWronskianRowTable.r3.form),(-12992767132412088,FlatWronskianRowTable.r4.form),(14848876722756672,FlatWronskianRowTable.r5.form),(4640273975861460,FlatWronskianRowTable.r7.form),(928054795172292,FlatWronskianRowTable.r9.form),(3712219180689168,FlatWronskianRowTable.r10.form),(3037218656415030,FlatWronskianRowTable.r11.form),(1856109590344584,FlatWronskianRowTable.r12.form),(3712219180689168,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 243356147166674564490 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,208367152100923608),(2,27119784772504180),(3,27119511693193780),(4,-129927671324120880),(5,149416822022739012),(9,24361438373272665),(10,40602397288787775),(11,29444131768978008),(12,16240958915515110),(15,1624095891551511),(17,32481917831030220),(20,30)]
private def b0wq : List (ℤ × Form) := [(208367152100923608,FlatWronskianRowTable.r0.form),(27119784772504180,FlatWronskianRowTable.r2.form),(27119511693193780,FlatWronskianRowTable.r3.form),(-129927671324120880,FlatWronskianRowTable.r4.form),(149416822022739012,FlatWronskianRowTable.r5.form),(24361438373272665,FlatWronskianRowTable.r9.form),(40602397288787775,FlatWronskianRowTable.r10.form),(29444131768978008,FlatWronskianRowTable.r11.form),(16240958915515110,FlatWronskianRowTable.r12.form),(1624095891551511,FlatWronskianRowTable.r15.form),(32481917831030220,FlatWronskianRowTable.r17.form),(30,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 910946979885132016662 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,270227659374580086),(2,36338450798623108),(3,36338095795519588),(4,-168905972721357144),(5,194891506986181320),(9,32481917831030220),(10,51971068529648352),(11,37627732943050806),(12,19489150698618132),(16,3248191783103022),(17,42226493180339286),(20,39)]
private def b0wq : List (ℤ × Form) := [(270227659374580086,FlatWronskianRowTable.r0.form),(36338450798623108,FlatWronskianRowTable.r2.form),(36338095795519588,FlatWronskianRowTable.r3.form),(-168905972721357144,FlatWronskianRowTable.r4.form),(194891506986181320,FlatWronskianRowTable.r5.form),(32481917831030220,FlatWronskianRowTable.r9.form),(51971068529648352,FlatWronskianRowTable.r10.form),(37627732943050806,FlatWronskianRowTable.r11.form),(19489150698618132,FlatWronskianRowTable.r12.form),(3248191783103022,FlatWronskianRowTable.r16.form),(42226493180339286,FlatWronskianRowTable.r17.form),(39,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 118413922370674493982 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,13953006406914134),(2,1704976879246848),(3,1704967462397728),(4,-8661845625460734),(5,9899252143383696),(7,3093516294807405),(9,618703258961481),(10,2474813035845924),(11,2024803852662974),(12,1237406517922962),(14,2474813035845924),(21,1)]
private def b0wq : List (ℤ × Form) := [(13953006406914134,FlatWronskianRowTable.r0.form),(1704976879246848,FlatWronskianRowTable.r2.form),(1704967462397728,FlatWronskianRowTable.r3.form),(-8661845625460734,FlatWronskianRowTable.r4.form),(9899252143383696,FlatWronskianRowTable.r5.form),(3093516294807405,FlatWronskianRowTable.r7.form),(618703258961481,FlatWronskianRowTable.r9.form),(2474813035845924,FlatWronskianRowTable.r10.form),(2024803852662974,FlatWronskianRowTable.r11.form),(1237406517922962,FlatWronskianRowTable.r12.form),(2474813035845924,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 162170517831473663477 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,13953006406914134),(2,1704976879246848),(3,1704967462397728),(4,-8661845625460734),(5,9899252143383696),(7,3093516294807405),(9,618703258961481),(10,2474813035845924),(11,2024803852662974),(12,1237406517922962),(14,2474813035845924),(21,1)]
private def b0wq : List (ℤ × Form) := [(13953006406914134,FlatWronskianRowTable.r0.form),(1704976879246848,FlatWronskianRowTable.r2.form),(1704967462397728,FlatWronskianRowTable.r3.form),(-8661845625460734,FlatWronskianRowTable.r4.form),(9899252143383696,FlatWronskianRowTable.r5.form),(3093516294807405,FlatWronskianRowTable.r7.form),(618703258961481,FlatWronskianRowTable.r9.form),(2474813035845924,FlatWronskianRowTable.r10.form),(2024803852662974,FlatWronskianRowTable.r11.form),(1237406517922962,FlatWronskianRowTable.r12.form),(2474813035845924,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 162170517831473663477 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,555645443240719436),(2,72323763562950460),(3,72323386888985660),(4,-346473825018429360),(5,398444898771193764),(9,64963842190955505),(10,108273070318259175),(11,78517341070673036),(12,43309228127303670),(15,4330922812730367),(17,86618456254607340),(21,40)]
private def b0wq : List (ℤ × Form) := [(555645443240719436,FlatWronskianRowTable.r0.form),(72323763562950460,FlatWronskianRowTable.r2.form),(72323386888985660,FlatWronskianRowTable.r3.form),(-346473825018429360,FlatWronskianRowTable.r4.form),(398444898771193764,FlatWronskianRowTable.r5.form),(64963842190955505,FlatWronskianRowTable.r9.form),(108273070318259175,FlatWronskianRowTable.r10.form),(78517341070673036,FlatWronskianRowTable.r11.form),(43309228127303670,FlatWronskianRowTable.r12.form),(4330922812730367,FlatWronskianRowTable.r15.form),(86618456254607340,FlatWronskianRowTable.r17.form),(40,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 2426514993778777559594 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,360303353543921560),(2,48454087253494588),(3,48453842415417468),(4,-225207986261979084),(5,259855368763822020),(9,43309228127303670),(10,69294765003685872),(11,50170087133391400),(12,25985536876382202),(16,4330922812730367),(17,56301996565494771),(21,26)]
private def b0wq : List (ℤ × Form) := [(360303353543921560,FlatWronskianRowTable.r0.form),(48454087253494588,FlatWronskianRowTable.r2.form),(48453842415417468,FlatWronskianRowTable.r3.form),(-225207986261979084,FlatWronskianRowTable.r4.form),(259855368763822020,FlatWronskianRowTable.r5.form),(43309228127303670,FlatWronskianRowTable.r9.form),(69294765003685872,FlatWronskianRowTable.r10.form),(50170087133391400,FlatWronskianRowTable.r11.form),(25985536876382202,FlatWronskianRowTable.r12.form),(4330922812730367,FlatWronskianRowTable.r16.form),(56301996565494771,FlatWronskianRowTable.r17.form),(26,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 156145067829397192384 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,41859041358289638),(2,5114605353552620),(3,5114550737690540),(4,-25985534251831350),(5,29697753430664400),(7,9280547947082625),(9,1856109589416525),(10,7424438357666100),(11,6074437309792878),(12,3712219178833050),(14,7424438357666100),(22,3)]
private def b0wq : List (ℤ × Form) := [(41859041358289638,FlatWronskianRowTable.r0.form),(5114605353552620,FlatWronskianRowTable.r2.form),(5114550737690540,FlatWronskianRowTable.r3.form),(-25985534251831350,FlatWronskianRowTable.r4.form),(29697753430664400,FlatWronskianRowTable.r5.form),(9280547947082625,FlatWronskianRowTable.r7.form),(1856109589416525,FlatWronskianRowTable.r9.form),(7424438357666100,FlatWronskianRowTable.r10.form),(6074437309792878,FlatWronskianRowTable.r11.form),(3712219178833050,FlatWronskianRowTable.r12.form),(7424438357666100,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 486712294089905103789 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,41859041358289638),(2,5114605353552620),(3,5114550737690540),(4,-25985534251831350),(5,29697753430664400),(7,9280547947082625),(9,1856109589416525),(10,7424438357666100),(11,6074437309792878),(12,3712219178833050),(14,7424438357666100),(22,3)]
private def b0wq : List (ℤ × Form) := [(41859041358289638,FlatWronskianRowTable.r0.form),(5114605353552620,FlatWronskianRowTable.r2.form),(5114550737690540,FlatWronskianRowTable.r3.form),(-25985534251831350,FlatWronskianRowTable.r4.form),(29697753430664400,FlatWronskianRowTable.r5.form),(9280547947082625,FlatWronskianRowTable.r7.form),(1856109589416525,FlatWronskianRowTable.r9.form),(7424438357666100,FlatWronskianRowTable.r10.form),(6074437309792878,FlatWronskianRowTable.r11.form),(3712219178833050,FlatWronskianRowTable.r12.form),(7424438357666100,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 486712294089905103789 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,333387443194783884),(2,43391655614309660),(3,43391218687413020),(4,-207884274014650800),(5,239066915116848420),(9,38978301377747025),(10,64963835629578375),(11,47110610806809804),(12,25985534251831350),(15,2598553425183135),(17,51971068503662700),(22,24)]
private def b0wq : List (ℤ × Form) := [(333387443194783884,FlatWronskianRowTable.r0.form),(43391655614309660,FlatWronskianRowTable.r2.form),(43391218687413020,FlatWronskianRowTable.r3.form),(-207884274014650800,FlatWronskianRowTable.r4.form),(239066915116848420,FlatWronskianRowTable.r5.form),(38978301377747025,FlatWronskianRowTable.r9.form),(64963835629578375,FlatWronskianRowTable.r10.form),(47110610806809804,FlatWronskianRowTable.r11.form),(25985534251831350,FlatWronskianRowTable.r12.form),(2598553425183135,FlatWronskianRowTable.r15.form),(51971068503662700,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 1457515167086756137482 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,360303545652621496),(2,48451267707270540),(3,48450794369799180),(4,-225207963515871700),(5,259855342518313500),(9,43309223753052250),(10,69294758004883600),(11,50170310565649576),(12,25985534251831350),(16,4330922375305225),(17,56301990878967925),(22,26)]
private def b0wq : List (ℤ × Form) := [(360303545652621496,FlatWronskianRowTable.r0.form),(48451267707270540,FlatWronskianRowTable.r2.form),(48450794369799180,FlatWronskianRowTable.r3.form),(-225207963515871700,FlatWronskianRowTable.r4.form),(259855342518313500,FlatWronskianRowTable.r5.form),(43309223753052250,FlatWronskianRowTable.r9.form),(69294758004883600,FlatWronskianRowTable.r10.form),(50170310565649576,FlatWronskianRowTable.r11.form),(25985534251831350,FlatWronskianRowTable.r12.form),(4330922375305225,FlatWronskianRowTable.r16.form),(56301990878967925,FlatWronskianRowTable.r17.form),(26,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 157885229747870965688 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (40659 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433533 : ℚ))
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
def Predicate13 (x : ℕ → ℚ) : Prop := (((210447319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate15 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 8))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.flatWronskian.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 9))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((215690194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(23888263069523649583652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(23888229571294894695738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(47776526115158992525270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(47776459118701482749442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
