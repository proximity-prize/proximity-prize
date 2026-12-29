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
  (7839599316312,26220733),
  (7467378870426,25287506),
  (7101863915052,24357465),
  (6743194976670,23430090),
  (6391512581760,22504981),
  (6046957256802,21581858),
  (5709669528276,20660561),
  (5379789922662,19741050),
  (5057458966440,18823405),
  (4742817186090,17907826),
  (4436005108092,16994633),
  (4137163258926,16084266),
  (3846432165072,15177285),
  (3563952353010,14274370),
  (3289864349220,13376321),
  (3024308680182,12484058),
  (2767425872376,11598621),
  (2522149099728,10734196),
  (2285853467886,9879616),
  (2061499509468,9049716),
  (1846435367664,8233210),
  (1643649065862,7445600),
  (1450461652716,6675463),
  (1269888774462,5938986),
  (1099224253140,5224591),
  (941512076118,4549173),
  (794021199936,3901001),
  (659827519200,3297722),
  (536176726176,2727446),
  (426176961048,2208591),
  (327050519730,1729090),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals.getD i (0,0)).1
def fees (i : ℕ) := (subtotals.getD i (0,0)).2

theorem read_sums (i : ℕ) (hi : i < 37) :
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
  · exact sum36

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<37 → subtotal g i = data i) :
    rows 109 30 g = loop data 37 := by
  unfold rows
  rw [show 109/3+1=37 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+1367522582) :
    a = 262144*b+1367522582 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132078 (186*178334) = 262144 * bill 186 + 1367522582 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132078 by decide) (186*178334)).symm.trans hc
  have hb := (fee_rows 186).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 186 251 109 30 132078 (186*178334),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
