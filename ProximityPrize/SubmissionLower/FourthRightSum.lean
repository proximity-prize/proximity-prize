import ProximityPrize.SubmissionLower.FourthRight0
import ProximityPrize.SubmissionLower.FourthRight1
import ProximityPrize.SubmissionLower.FourthRight2
import ProximityPrize.SubmissionLower.FourthRight3
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<26 → subtotal g i = data i) :
    rows 76 21 g = loop data 26 := by
  unfold rows
  rw [show 76/3+1=26 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([2102562624080,1960279466544,1821762394152,1687113715136,1556435737728,1429830770160,1307401120664,1189249097472,1075477008816,966187162928,861481868040,761463432384,667743513080,578935100200,496670013632,419541476800,349201604400,284224010616,226283136288,173936287360,128882688840,89663709184,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([7181030,6813980,6448223,6083563,5719924,5357350,4996005,4636173,4278258,3922784,3570395,3221855,2885182,2554679,2238917,1932176,1643598,1367423,1113394,875719,664780,474740,0,0,0,0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([6662193,6322002,5983484,5646339,5310387,4975568,4641942,4309689,3979109,3650622,3324768,3002207,2690391,2383965,2090922,1805896,1537440,1280171,1043246,821267,624018,446068,0,0,0,0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([6535995,6202273,5870327,5539831,5210579,4882485,4555583,4230027,3906091,3584169,3264775,2948543,2642786,2342232,2054732,1775006,1511463,1258813,1026069,807929,614030,439040,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<26) :
    subtotal capacity i = value0 i ∧ subtotal (demand 136) i = value1 i ∧ subtotal (demand 132) i = value2 i ∧ subtotal (demand 131) i = value3 i := by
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
theorem calc0 : heightSum 132040 (136*178353-132040) = 20134325938504 := by
  rw [← col_rows (show 0<132040 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 136 = 77980148 := by
  rw [← fee_rows 136]
  refine Eq.trans (table (demand 136) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 132 = 72531694 := by
  rw [← fee_rows 132]
  refine Eq.trans (table (demand 132) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 131 = 71202778 := by
  rw [← fee_rows 131]
  refine Eq.trans (table (demand 131) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Aster71.Contact.JointSeed.FourthRight
end
