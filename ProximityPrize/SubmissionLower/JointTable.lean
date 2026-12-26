import ProximityPrize.SubmissionLower.JointValuesA
import ProximityPrize.SubmissionLower.JointValuesB
import ProximityPrize.SubmissionLower.JointValuesC
import ProximityPrize.SubmissionLower.JointValuesD
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (3774073685361,12643508),
  (3557824535245,12098878),
  (3346335585200,11556373),
  (3139722626271,11015607),
  (2938101449503,10476314),
  (2741587845941,9938348),
  (2550297606630,9401683),
  (2364346522615,8866413),
  (2183850384941,8332752),
  (2008924984653,7801034),
  (1839686112796,7271713),
  (1676249560415,6745363),
  (1518731118555,6222678),
  (1367246578261,5704472),
  (1223863101280,5200782),
  (1086767873642,4704044),
  (958050954810,4224881),
  (835877029185,3755673),
  (722359185975,3307647),
  (615639475923,2873109),
  (517854583360,2463909),
  (427125980330,2072273),
  (345617511070,1710718),
  (271431974836,1371392),
  (206760866625,1067502),
  (149688180876,791100),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<31) :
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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<31 → subtotal g i = data i) :
    rows 90 25 g = loop data 31 := by
  unfold rows
  rw [show 90/3+1=31 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+782806395) :
    a = 262144*b+782806395 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132029 (155*178392) = 262144 * bill 155 + 782806395 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  rw [show demand = clipped (rowBill 155) from congrArg clipped (funext fun b => funext fun c => funext fun d => countFee_eq b c d)] at hf
  have ha := (col_rows (show 0 < 132029 by decide) (155*178392)).symm.trans hc
  have hb := (fee_rows 155).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 155 209 90 25 132029 (155*178392),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
