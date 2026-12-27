import ProximityPrize.SubmissionLower.FourthLeft0
import ProximityPrize.SubmissionLower.FourthLeft1
import ProximityPrize.SubmissionLower.FourthLeft2
import ProximityPrize.SubmissionLower.FourthLeft3
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<27 → subtotal g i = data i) :
    rows 80 22 g = loop data 27 := by
  unfold rows
  rw [show 80/3+1=27 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([2281909962780,2135931984622,1993563770980,1854907763206,1720066402652,1589142130670,1462237388612,1339454617830,1220896259676,1106664755502,996862546660,891592074502,790955780380,695056105646,605504882820,520915193854,442919035086,370109720800,304139583034,243582975428,190115577762,142295845290,101824243360,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([7653481,7285677,6919651,6555055,6191661,5829361,5468167,5108211,4749745,4393141,4038891,3687607,3340021,2996985,2666702,2343472,2036057,1738728,1460824,1196574,955932,733093,538656,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<27) :
    subtotal capacity i = value0 i ∧ subtotal (demand 136) i = value1 i := by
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
theorem calc0 : heightSum 132050 (136*178363-0) = 23000648601152 := by
  rw [← col_rows (show 0<132050 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 136 = 87887692 := by
  rw [← fee_rows 136]
  refine Eq.trans (table (demand 136) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthLeft
end
