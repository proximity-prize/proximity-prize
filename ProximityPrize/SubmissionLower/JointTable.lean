import ProximityPrize.SubmissionLower.JointValuesA
import ProximityPrize.SubmissionLower.JointValuesB
import ProximityPrize.SubmissionLower.JointValuesC
import ProximityPrize.SubmissionLower.JointValuesD
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (5391468562740,18068966),
  (5106458417040,17350911),
  (4827193153930,16635193),
  (4553800032800,15921396),
  (4286406313040,15209224),
  (4025139254040,14498501),
  (3770126115190,13789171),
  (3521494155880,13081298),
  (3279370635500,12375066),
  (3043882813440,11670779),
  (2815157949090,10968861),
  (2593323301840,10269856),
  (2378506131080,9574428),
  (2170833696200,8883361),
  (1972769896370,8208290),
  (1782130258860,7540029),
  (1601403722550,6890820),
  (1428381171150,6251400),
  (1265576715300,5634636),
  (1110756463100,5031170),
  (966459829000,4454512),
  (830428063230,3895191),
  (705227024880,3367383),
  (588575914000,2861506),
  (483070300930,2392446),
  (386408439560,1950504),
  (301215825790,1551295),
  (225169635300,1184985),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<33) :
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

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<33 → subtotal g i = data i) :
    rows 98 27 g = loop data 33 := by
  unfold rows
  rw [show 98/3+1=33 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+2875546198) :
    a = 262144*b+2875546198 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132050 (170*178363) = 262144 * bill 170 + 2875546198 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132050 by decide) (170*178363)).symm.trans hc
  have hb := (fee_rows 170).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 170 229 98 27 132050 (170*178363),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
