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
  (8498307698786,28438356),
  (8101420932534,27442567),
  (7711583268328,26450143),
  (7328936871838,25460556),
  (6953623908734,24473398),
  (6585786544686,23488381),
  (6225566945364,22505337),
  (5873107276438,21524218),
  (5528549703578,20545096),
  (5192036392454,19568163),
  (4863709508736,18593731),
  (4543711218094,17622232),
  (4232183686198,16654218),
  (3929269078718,15690361),
  (3635109561324,14731453),
  (3349847299686,13778406),
  (3073624459474,12832252),
  (2809496272388,11907680),
  (2554719644040,10993014),
  (2312377744180,10103598),
  (2079699936604,9227631),
  (1859797461190,8381130),
  (1649872007840,7552151),
  (1453063018638,6757402),
  (1266544440000,5984778),
  (1093485146086,5251701),
  (931034224224,4545907),
  (782393171840,3885576),
  (644687232630,3258279),
  (521150728956,2682973),
  (408884928804,2147046),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals.getD i (0,0)).1
def fees (i : ℕ) := (subtotals.getD i (0,0)).2

theorem read_sums (i : ℕ) (hi : i < 38) :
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
  · exact sum37

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<38 → subtotal g i = data i) :
    rows 111 30 g = loop data 38 := by
  unfold rows
  rw [show 111/3+1=38 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+697210694) :
    a = 262144*b+697210694 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132078 (190*178324) = 262144 * bill 190 + 697210694 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132078 by decide) (190*178324)).symm.trans hc
  have hb := (fee_rows 190).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 190 256 111 30 132078 (190*178324),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
