/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Layer89Data

/- The five initial class banks are the exact Retain6990 bank table inherited
   from the private q280 and gunjoh001 8991a39f (Apache-2.0).
   The 179506 interval certificates are proved separately. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

namespace Koala6978.Band78A1.SuffixClassData93
open Koala6978.Band78A1.Banks (bank_ok_fast)
open Layer89 (Point)

def bank : Fin 5 → P1_7.Bank :=
  ![⟨⟨161,223,50,2257⟩,131790536704,72243171⟩,⟨⟨185,257,57,3131⟩,198036684800,125775629⟩,⟨⟨271,376,84,3796⟩,620337561600,573622873⟩,⟨⟨349,484,108,7421⟩,1318247464960,1565802843⟩,⟨⟨455,632,139,14108⟩,2883935272960,4483689134⟩]

def side : Fin 5 → ℕ :=
  ![1602,2442,2960,6530,13120]

def cap : Fin 5 → Point :=
  ![⟨66,16,547⟩,⟨26,6,259⟩,⟨17,4,142⟩,⟨11,2,132⟩,⟨9,2,153⟩]

def probe : Fin 5 → Fin 3 → Point :=
  ![![⟨67,0,1⟩,⟨17,17,1⟩,⟨1,0,548⟩],![⟨27,0,1⟩,⟨7,7,1⟩,⟨1,0,260⟩],![⟨18,0,1⟩,⟨5,5,1⟩,⟨1,0,143⟩],![⟨12,0,1⟩,⟨3,3,1⟩,⟨1,0,133⟩],![⟨10,0,1⟩,⟨3,3,1⟩,⟨1,0,154⟩]]

theorem bank_ok (i : Fin 5) : P3_7_1.BankOK (bank i) := by
  fin_cases i
  · exact bank_ok_fast 161 223 50 2257 131790536704 72243171 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 185 257 57 3131 198036684800 125775629 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 271 376 84 3796 620337561600 573622873 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 349 484 108 7421 1318247464960 1565802843 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 455 632 139 14108 2883935272960 4483689134 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

end Koala6978.Band78A1.SuffixClassData93
