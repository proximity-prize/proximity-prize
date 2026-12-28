import ProximityPrize.SubmissionLower.JointValuesA
import ProximityPrize.SubmissionLower.JointValuesB
import ProximityPrize.SubmissionLower.JointValuesC
import ProximityPrize.SubmissionLower.JointValuesD
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (7241919511092,24251582),
  (6887886638106,23361774),
  (6540445720230,22474836),
  (6199734838500,21590302),
  (5865892073952,20707826),
  (5539055507622,19827182),
  (5219363220546,18948264),
  (4906953293760,18071086),
  (4601963808300,17195782),
  (4304532845202,16322606),
  (4014798485502,15451932),
  (3732898810236,14584254),
  (3458971900440,13720186),
  (3193155837150,12860462),
  (2935588701402,12005936),
  (2686408574232,11157582),
  (2448464310168,10329049),
  (2219210042274,9509563),
  (2001521582676,8713413),
  (1792826503074,7929715),
  (1596027705270,7173416),
  (1408526067522,6433504),
  (1233251713386,5725602),
  (1067578695600,5038552),
  (914465097198,4388676),
  (771260545392,3764672),
  (640954648800,3183605),
  (520874171454,2634023),
  (414040566456,2133753),
  (317757602580,1671175),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<36) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
  · exact sum31
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<36 → subtotal g i = data i) :
    rows 106 29 g = loop data 36 := by
  unfold rows
  rw [show 106/3+1=36 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+320713482) :
    a = 262144*b+320713482 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132078 (183*178344) = 262144 * bill 183 + 320713482 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132078 by decide) (183*178344)).symm.trans hc
  have hb := (fee_rows 183).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 183 247 106 29 132078 (183*178344),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
