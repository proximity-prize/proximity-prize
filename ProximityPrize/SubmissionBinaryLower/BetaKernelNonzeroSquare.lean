import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace NonzeroSquareRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r4 : Row := ⟨(n 5242874 z (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .le⟩
def r5 : Row := ⟨(n 1048561 (n 0 (n 0 z (n 0 z (n 524288 z z))) z) (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) (n 0 (n (-524288) z z) z)) z) z)), .le⟩
def r6 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r7 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r8 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))), .le⟩
def r11 : Row := ⟨(n 0 z (n 0 (n 1 z z) (n 0 (n 0 (n (-2097152) z z) z) z))), .eq⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 1 z z)) z), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-2097152) z z) z))) (n 0 z (n 1 z z))), .eq⟩
def r14 : Row := ⟨(n 0 (n 1 z z) (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .eq⟩
def r15 : Row := ⟨(n 5242874 (n (-1) z z) (n 1 z z)), .eq⟩
def r16 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r17 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r18 : Row := ⟨(n (-45000) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-433453) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
def r20 : Row := ⟨(n 0 z (n (-1) (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 2 (n 0 z (n 0 (n 1 z z) z)) (n (-1) z z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2 z z) z))), .eq⟩
def r23 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1048576) z z))) z) (n 0 z (n 0 (n 1 z z) (n 0 z (n (-2097152) z z))))), .eq⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z (n 2097152 z z))) z) (n 0 (n 0 z (n 0 z (n (-2097152) z z))) z)), .eq⟩
def r25 : Row := ⟨(n 5 (n 0 z (n 0 z (n 2 z z))) (n (-2) (n 0 z (n 1 z z)) z)), .le⟩
def r26 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n (-3145728) z z))) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) z z) (n (-2) z z)))), .eq⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)) (n 0 z (n 0 (n 6291456 z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2097152 z z) z)) (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z))), .le⟩
def r28 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n 2097152 z z))) (n 0 (n 0 (n 1 z z) z) (n (-2) z z))) z), .eq⟩
def r29 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 2097152 (n (-4194304) z z) z) z)) (n 0 (n 0 (n (-1) (n (-2097152) z z) z) z) (n 0 (n 16777216 z z) z))) (n 0 (n 0 z (n 0 (n 8388608 z z) z)) (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z))), .le⟩
def r30 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n (-1) z z) (n (-1) z z)))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r32 : Row := ⟨(n (-1048575) (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r33 : Row := ⟨(n (-5487588728946) (n 1000000 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 0 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n (-5516487024718) (n 1000000 z (n 1037101 z z)) (n 0 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r39 : Row := ⟨(n (-5516007071693) (n 1000000 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 0 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r40 : Row := ⟨(n (-5516401470995) (n 1000000 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 0 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r41 : Row := ⟨(n (-5517723157763) (n 1000000 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 0 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r42 : Row := ⟨(n (-5517723157763) (n 1000000 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 0 (n 2747029 z z) (n (-717267) z z))), .le⟩
end NonzeroSquareRowTable
namespace nonzeroSquare
open NonzeroSquareRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 33) || [33,34,35,39,40,41].contains i
def active1 (i : ℕ) : Bool := (i < 33) || [33,34,36,39,40,41].contains i
def active2 (i : ℕ) : Bool := (i < 33) || [33,35,37,39,40,41].contains i
def active3 (i : ℕ) : Bool := (i < 33) || [33,36,37,39,40,41].contains i
def active4 (i : ℕ) : Bool := (i < 33) || [34,35,38,39,40,41].contains i
def active5 (i : ℕ) : Bool := (i < 33) || [34,36,38,39,40,41].contains i
def active6 (i : ℕ) : Bool := (i < 33) || [35,37,38,39,40,41].contains i
def active7 (i : ℕ) : Bool := (i < 33) || [36,37,38,39,40,41].contains i
def active (branch : Fin 8) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7] branch
def Satisfies (branch : Fin 8) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 33
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,10970750685385064448),(1,1828458447564177408),(5,16039309383900),(6,83366322049696923648),(10,7313833790256709632),(11,-44983421676198),(12,-5231261580174),(13,6975015440232),(14,-8019662340096),(15,20921013659904),(16,34517454575406),(17,4594421078096),(18,4594392137420),(20,8019654691950),(21,11157605107896),(22,8019654691950),(23,-3487507720116),(25,871876930029),(26,-6275900831892),(27,1743753860058),(28,871876930029),(29,871876930029),(30,12551801663784),(31,871876930029),(34,3137950415946),(35,8019654691950),(41,28940676)]
private def b0wq : List (ℤ × Form) := [(10970750685385064448,NonzeroSquareRowTable.r0.form),(1828458447564177408,NonzeroSquareRowTable.r1.form),(16039309383900,NonzeroSquareRowTable.r5.form),(83366322049696923648,NonzeroSquareRowTable.r6.form),(7313833790256709632,NonzeroSquareRowTable.r10.form),(-44983421676198,NonzeroSquareRowTable.r11.form),(-5231261580174,NonzeroSquareRowTable.r12.form),(6975015440232,NonzeroSquareRowTable.r13.form),(-8019662340096,NonzeroSquareRowTable.r14.form),(20921013659904,NonzeroSquareRowTable.r15.form),(34517454575406,NonzeroSquareRowTable.r16.form),(4594421078096,NonzeroSquareRowTable.r17.form),(4594392137420,NonzeroSquareRowTable.r18.form),(8019654691950,NonzeroSquareRowTable.r20.form),(11157605107896,NonzeroSquareRowTable.r21.form),(8019654691950,NonzeroSquareRowTable.r22.form),(-3487507720116,NonzeroSquareRowTable.r23.form),(871876930029,NonzeroSquareRowTable.r25.form),(-6275900831892,NonzeroSquareRowTable.r26.form),(1743753860058,NonzeroSquareRowTable.r27.form),(871876930029,NonzeroSquareRowTable.r28.form),(871876930029,NonzeroSquareRowTable.r29.form),(12551801663784,NonzeroSquareRowTable.r30.form),(871876930029,NonzeroSquareRowTable.r31.form),(3137950415946,NonzeroSquareRowTable.r34.form),(8019654691950,NonzeroSquareRowTable.r35.form),(28940676,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 247930921205179161 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,723882344448000000),(1,241294114816000000),(2,361941172224000000),(3,361941172224000000),(6,728966253168820224),(8,587798035224854528),(9,60323528704000000),(11,-692772196587),(12,-345174000000),(13,295006055286),(15,287645000000),(18,2393668227),(20,28764500000),(21,28764500000),(22,28764500000),(23,-57529000000),(24,-115058000000),(25,115058000000),(27,57529000000),(28,115058000000),(29,115058000000),(32,115058000000),(33,33242),(36,57529000000),(39,254403)]
private def b0wq : List (ℤ × Form) := [(723882344448000000,NonzeroSquareRowTable.r0.form),(241294114816000000,NonzeroSquareRowTable.r1.form),(361941172224000000,NonzeroSquareRowTable.r2.form),(361941172224000000,NonzeroSquareRowTable.r3.form),(728966253168820224,NonzeroSquareRowTable.r6.form),(587798035224854528,NonzeroSquareRowTable.r8.form),(60323528704000000,NonzeroSquareRowTable.r9.form),(-692772196587,NonzeroSquareRowTable.r11.form),(-345174000000,NonzeroSquareRowTable.r12.form),(295006055286,NonzeroSquareRowTable.r13.form),(287645000000,NonzeroSquareRowTable.r15.form),(2393668227,NonzeroSquareRowTable.r18.form),(28764500000,NonzeroSquareRowTable.r20.form),(28764500000,NonzeroSquareRowTable.r21.form),(28764500000,NonzeroSquareRowTable.r22.form),(-57529000000,NonzeroSquareRowTable.r23.form),(-115058000000,NonzeroSquareRowTable.r24.form),(115058000000,NonzeroSquareRowTable.r25.form),(57529000000,NonzeroSquareRowTable.r27.form),(115058000000,NonzeroSquareRowTable.r28.form),(115058000000,NonzeroSquareRowTable.r29.form),(115058000000,NonzeroSquareRowTable.r32.form),(33242,NonzeroSquareRowTable.r33.form),(57529000000,NonzeroSquareRowTable.r36.form),(254403,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 42919410357247789 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,34817995733855109120),(1,5802999288975851520),(5,42447846919500),(6,199354241616577560576),(10,23211997155903406080),(11,-111662024188248),(12,-16602514140060),(13,22136685520080),(14,-21223943700480),(15,47982018299520),(16,78448760398650),(17,9167558281220),(18,9167489075258),(20,29068799499615),(21,13379047419885),(22,13379047419885),(23,-11068342760040),(25,2767085690010),(26,-15689752079730),(27,5534171380020),(28,2767085690010),(29,2767085690010),(30,31379504159460),(31,2767085690010),(35,21223923459750),(37,15689752079730),(41,69205962)]
private def b0wq : List (ℤ × Form) := [(34817995733855109120,NonzeroSquareRowTable.r0.form),(5802999288975851520,NonzeroSquareRowTable.r1.form),(42447846919500,NonzeroSquareRowTable.r5.form),(199354241616577560576,NonzeroSquareRowTable.r6.form),(23211997155903406080,NonzeroSquareRowTable.r10.form),(-111662024188248,NonzeroSquareRowTable.r11.form),(-16602514140060,NonzeroSquareRowTable.r12.form),(22136685520080,NonzeroSquareRowTable.r13.form),(-21223943700480,NonzeroSquareRowTable.r14.form),(47982018299520,NonzeroSquareRowTable.r15.form),(78448760398650,NonzeroSquareRowTable.r16.form),(9167558281220,NonzeroSquareRowTable.r17.form),(9167489075258,NonzeroSquareRowTable.r18.form),(29068799499615,NonzeroSquareRowTable.r20.form),(13379047419885,NonzeroSquareRowTable.r21.form),(13379047419885,NonzeroSquareRowTable.r22.form),(-11068342760040,NonzeroSquareRowTable.r23.form),(2767085690010,NonzeroSquareRowTable.r25.form),(-15689752079730,NonzeroSquareRowTable.r26.form),(5534171380020,NonzeroSquareRowTable.r27.form),(2767085690010,NonzeroSquareRowTable.r28.form),(2767085690010,NonzeroSquareRowTable.r29.form),(31379504159460,NonzeroSquareRowTable.r30.form),(2767085690010,NonzeroSquareRowTable.r31.form),(21223923459750,NonzeroSquareRowTable.r35.form),(15689752079730,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 2820584489229220794 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,723882344448000000),(1,241294114816000000),(2,361941172224000000),(3,361941172224000000),(6,728966253168820224),(8,587798035224854528),(9,60323528704000000),(11,-692772196587),(12,-345174000000),(13,295006055286),(15,287645000000),(18,2393668227),(20,28764500000),(21,28764500000),(22,28764500000),(23,-57529000000),(24,-115058000000),(25,115058000000),(27,57529000000),(28,115058000000),(29,115058000000),(32,115058000000),(33,33242),(36,57529000000),(39,254403)]
private def b0wq : List (ℤ × Form) := [(723882344448000000,NonzeroSquareRowTable.r0.form),(241294114816000000,NonzeroSquareRowTable.r1.form),(361941172224000000,NonzeroSquareRowTable.r2.form),(361941172224000000,NonzeroSquareRowTable.r3.form),(728966253168820224,NonzeroSquareRowTable.r6.form),(587798035224854528,NonzeroSquareRowTable.r8.form),(60323528704000000,NonzeroSquareRowTable.r9.form),(-692772196587,NonzeroSquareRowTable.r11.form),(-345174000000,NonzeroSquareRowTable.r12.form),(295006055286,NonzeroSquareRowTable.r13.form),(287645000000,NonzeroSquareRowTable.r15.form),(2393668227,NonzeroSquareRowTable.r18.form),(28764500000,NonzeroSquareRowTable.r20.form),(28764500000,NonzeroSquareRowTable.r21.form),(28764500000,NonzeroSquareRowTable.r22.form),(-57529000000,NonzeroSquareRowTable.r23.form),(-115058000000,NonzeroSquareRowTable.r24.form),(115058000000,NonzeroSquareRowTable.r25.form),(57529000000,NonzeroSquareRowTable.r27.form),(115058000000,NonzeroSquareRowTable.r28.form),(115058000000,NonzeroSquareRowTable.r29.form),(115058000000,NonzeroSquareRowTable.r32.form),(33242,NonzeroSquareRowTable.r33.form),(57529000000,NonzeroSquareRowTable.r36.form),(254403,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 42919410357247789 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,10970750685385064448),(1,1828458447564177408),(5,16039309383900),(6,83366322049696923648),(10,7313833790256709632),(11,-44983421676198),(12,-5231261580174),(13,6975015440232),(14,-8019662340096),(15,20921013659904),(16,34517454575406),(17,4594421078096),(18,4594392137420),(20,8019654691950),(21,11157605107896),(22,8019654691950),(23,-3487507720116),(25,871876930029),(26,-6275900831892),(27,1743753860058),(28,871876930029),(29,871876930029),(30,12551801663784),(31,871876930029),(34,3137950415946),(35,8019654691950),(41,28940676)]
private def b0wq : List (ℤ × Form) := [(10970750685385064448,NonzeroSquareRowTable.r0.form),(1828458447564177408,NonzeroSquareRowTable.r1.form),(16039309383900,NonzeroSquareRowTable.r5.form),(83366322049696923648,NonzeroSquareRowTable.r6.form),(7313833790256709632,NonzeroSquareRowTable.r10.form),(-44983421676198,NonzeroSquareRowTable.r11.form),(-5231261580174,NonzeroSquareRowTable.r12.form),(6975015440232,NonzeroSquareRowTable.r13.form),(-8019662340096,NonzeroSquareRowTable.r14.form),(20921013659904,NonzeroSquareRowTable.r15.form),(34517454575406,NonzeroSquareRowTable.r16.form),(4594421078096,NonzeroSquareRowTable.r17.form),(4594392137420,NonzeroSquareRowTable.r18.form),(8019654691950,NonzeroSquareRowTable.r20.form),(11157605107896,NonzeroSquareRowTable.r21.form),(8019654691950,NonzeroSquareRowTable.r22.form),(-3487507720116,NonzeroSquareRowTable.r23.form),(871876930029,NonzeroSquareRowTable.r25.form),(-6275900831892,NonzeroSquareRowTable.r26.form),(1743753860058,NonzeroSquareRowTable.r27.form),(871876930029,NonzeroSquareRowTable.r28.form),(871876930029,NonzeroSquareRowTable.r29.form),(12551801663784,NonzeroSquareRowTable.r30.form),(871876930029,NonzeroSquareRowTable.r31.form),(3137950415946,NonzeroSquareRowTable.r34.form),(8019654691950,NonzeroSquareRowTable.r35.form),(28940676,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 247930921205179161 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,75293628825600000),(1,25097876275200000),(2,37646814412800000),(3,37646814412800000),(6,52639889675517952),(8,38492177954766848),(9,6274469068800000),(11,-61003455401),(12,-35902800000),(13,41483499251),(15,29919000000),(17,14809),(20,2991900000),(21,2991900000),(22,2991900000),(23,-5983800000),(24,-11967600000),(25,11967600000),(27,5983800000),(28,11967600000),(29,11967600000),(32,11967600000),(36,5983800000),(38,15110),(39,14809)]
private def b0wq : List (ℤ × Form) := [(75293628825600000,NonzeroSquareRowTable.r0.form),(25097876275200000,NonzeroSquareRowTable.r1.form),(37646814412800000,NonzeroSquareRowTable.r2.form),(37646814412800000,NonzeroSquareRowTable.r3.form),(52639889675517952,NonzeroSquareRowTable.r6.form),(38492177954766848,NonzeroSquareRowTable.r8.form),(6274469068800000,NonzeroSquareRowTable.r9.form),(-61003455401,NonzeroSquareRowTable.r11.form),(-35902800000,NonzeroSquareRowTable.r12.form),(41483499251,NonzeroSquareRowTable.r13.form),(29919000000,NonzeroSquareRowTable.r15.form),(14809,NonzeroSquareRowTable.r17.form),(2991900000,NonzeroSquareRowTable.r20.form),(2991900000,NonzeroSquareRowTable.r21.form),(2991900000,NonzeroSquareRowTable.r22.form),(-5983800000,NonzeroSquareRowTable.r23.form),(-11967600000,NonzeroSquareRowTable.r24.form),(11967600000,NonzeroSquareRowTable.r25.form),(5983800000,NonzeroSquareRowTable.r27.form),(11967600000,NonzeroSquareRowTable.r28.form),(11967600000,NonzeroSquareRowTable.r29.form),(11967600000,NonzeroSquareRowTable.r32.form),(5983800000,NonzeroSquareRowTable.r36.form),(15110,NonzeroSquareRowTable.r38.form),(14809,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 4369895464809383 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,34817995733855109120),(1,5802999288975851520),(5,42447846919500),(6,199354241616577560576),(10,23211997155903406080),(11,-111662024188248),(12,-16602514140060),(13,22136685520080),(14,-21223943700480),(15,47982018299520),(16,78448760398650),(17,9167558281220),(18,9167489075258),(20,29068799499615),(21,13379047419885),(22,13379047419885),(23,-11068342760040),(25,2767085690010),(26,-15689752079730),(27,5534171380020),(28,2767085690010),(29,2767085690010),(30,31379504159460),(31,2767085690010),(35,21223923459750),(37,15689752079730),(41,69205962)]
private def b0wq : List (ℤ × Form) := [(34817995733855109120,NonzeroSquareRowTable.r0.form),(5802999288975851520,NonzeroSquareRowTable.r1.form),(42447846919500,NonzeroSquareRowTable.r5.form),(199354241616577560576,NonzeroSquareRowTable.r6.form),(23211997155903406080,NonzeroSquareRowTable.r10.form),(-111662024188248,NonzeroSquareRowTable.r11.form),(-16602514140060,NonzeroSquareRowTable.r12.form),(22136685520080,NonzeroSquareRowTable.r13.form),(-21223943700480,NonzeroSquareRowTable.r14.form),(47982018299520,NonzeroSquareRowTable.r15.form),(78448760398650,NonzeroSquareRowTable.r16.form),(9167558281220,NonzeroSquareRowTable.r17.form),(9167489075258,NonzeroSquareRowTable.r18.form),(29068799499615,NonzeroSquareRowTable.r20.form),(13379047419885,NonzeroSquareRowTable.r21.form),(13379047419885,NonzeroSquareRowTable.r22.form),(-11068342760040,NonzeroSquareRowTable.r23.form),(2767085690010,NonzeroSquareRowTable.r25.form),(-15689752079730,NonzeroSquareRowTable.r26.form),(5534171380020,NonzeroSquareRowTable.r27.form),(2767085690010,NonzeroSquareRowTable.r28.form),(2767085690010,NonzeroSquareRowTable.r29.form),(31379504159460,NonzeroSquareRowTable.r30.form),(2767085690010,NonzeroSquareRowTable.r31.form),(21223923459750,NonzeroSquareRowTable.r35.form),(15689752079730,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 2820584489229220794 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,75293628825600000),(1,25097876275200000),(2,37646814412800000),(3,37646814412800000),(6,52639889675517952),(8,38492177954766848),(9,6274469068800000),(11,-61003455401),(12,-35902800000),(13,41483499251),(15,29919000000),(17,14809),(20,2991900000),(21,2991900000),(22,2991900000),(23,-5983800000),(24,-11967600000),(25,11967600000),(27,5983800000),(28,11967600000),(29,11967600000),(32,11967600000),(36,5983800000),(38,15110),(39,14809)]
private def b0wq : List (ℤ × Form) := [(75293628825600000,NonzeroSquareRowTable.r0.form),(25097876275200000,NonzeroSquareRowTable.r1.form),(37646814412800000,NonzeroSquareRowTable.r2.form),(37646814412800000,NonzeroSquareRowTable.r3.form),(52639889675517952,NonzeroSquareRowTable.r6.form),(38492177954766848,NonzeroSquareRowTable.r8.form),(6274469068800000,NonzeroSquareRowTable.r9.form),(-61003455401,NonzeroSquareRowTable.r11.form),(-35902800000,NonzeroSquareRowTable.r12.form),(41483499251,NonzeroSquareRowTable.r13.form),(29919000000,NonzeroSquareRowTable.r15.form),(14809,NonzeroSquareRowTable.r17.form),(2991900000,NonzeroSquareRowTable.r20.form),(2991900000,NonzeroSquareRowTable.r21.form),(2991900000,NonzeroSquareRowTable.r22.form),(-5983800000,NonzeroSquareRowTable.r23.form),(-11967600000,NonzeroSquareRowTable.r24.form),(11967600000,NonzeroSquareRowTable.r25.form),(5983800000,NonzeroSquareRowTable.r27.form),(11967600000,NonzeroSquareRowTable.r28.form),(11967600000,NonzeroSquareRowTable.r29.form),(11967600000,NonzeroSquareRowTable.r32.form),(5983800000,NonzeroSquareRowTable.r36.form),(15110,NonzeroSquareRowTable.r38.form),(14809,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 4369895464809383 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
