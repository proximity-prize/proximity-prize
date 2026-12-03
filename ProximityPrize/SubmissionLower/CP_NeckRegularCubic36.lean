import ProximityPrize.SubmissionLower.CP_NeckRegularCubic21

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Cubic36
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨2736,2736,10,3,36⟩
def history : List Mass := [
  ![14456, 161897, 753387, 3757372],
  ![21447/2, 210341/2, 512736, 2328676],
  ![45058/9, 460655/9, 512736, 2328676],
  ![6209/2, 123603/4, 748268/3, 1101696],
  ![52122/25, 533527/25, 204918, 4036081/4],
  ![54715/36, 31877/2, 1311111/8, 757188],
  ![31757/32, 160325/16, 2911196/25, 2604672/5],
  ![73681/121, 752896/121, 3409312/49, 7929856/25],
  ![73681/121, 752896/121, 3409312/49, 7929856/25],
  ![198116/441, 2595694/441, 5889797/98, 7929856/25],
  ![198116/441, 2595694/441, 5889797/98, 31868928/121],
  ![126599/300, 560571/100, 22885497/400, 31868928/121],
  ![126599/300, 100731/20, 20439837/400, 21483225/121],
  ![126599/300, 7660889/1600, 32970692/729, 21483225/121],
  ![126599/300, 7660889/1600, 32970692/729, 31550689/196],
  ![806735/2209, 7660889/1600, 32970692/729, 31550689/196],
  ![806735/2209, 1821608/441, 74209464/1849, 31550689/196],
  ![137222/441, 1821608/441, 74209464/1849, 31550689/196]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 11, 10, 0, 1, 14, 0, 0, 0, 0, 13, 2, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[269405043, 269405043, 269405043, 269405043, 269405043, 269405043, 269405043, 134702522, 134702522, 134702522, 115173299, 115173299, 91340964, 91340964, 73072771, 86967597, 86967597, 214856898],[1347213, 1347213, 1347213, 1347213, 1347213, 1347213, 1347213, 2886883, 2886883, 2886883, 3399370, 3399370, 4348910, 4348910, 5483408, 4569507, 4569507, 1737617],![114050338596360, 1627951908972, 193371208200, 3920637006],155971273230634214⟩
private theorem priced : price.Valid (plan head history) Band.early := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := ⟨by decide,by decide,by decide,by decide,⟨[2333],by decide,by decide,by decide +kernel,rfl⟩⟩
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 4130
  axisCap := 2065
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 159351350055069494
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Cubic36
