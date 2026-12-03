import ProximityPrize.SubmissionLower.CP_NeckRegularFull

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Cubic
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨4305,4304,10,3,1⟩
def history : List Mass := [
  ![14456, 165071, 769257, 3949928],
  ![21447/2, 536751/4, 1221395/2, 6568667/2],
  ![45058/9, 582998/9, 608608, 2989441],
  ![6209/2, 629303/16, 2853382/9, 5199836/3],
  ![52122/25, 674692/25, 204918, 17295481/16],
  ![54715/36, 721225/36, 204918, 17295481/16],
  ![31757/32, 813835/64, 1180480/9, 5664400/9],
  ![73681/121, 953664/121, 4309631/49, 24242944/49],
  ![73681/121, 953664/121, 4309631/49, 24242944/49],
  ![198116/441, 49766/7, 1116505/16, 24242944/49],
  ![198116/441, 49766/7, 1116505/16, 3133676/9],
  ![126599/300, 2026783/300, 1310720/21, 3133676/9],
  ![126599/300, 19972/3, 8984083/147, 119708145/484],
  ![126599/300, 9806597/1600, 2659051/49, 119708145/484],
  ![126599/300, 9806597/1600, 2659051/49, 31550689/144],
  ![806735/2209, 9806597/1600, 2659051/49, 31550689/144],
  ![806735/2209, 2323528/441, 31487312/675, 31550689/144],
  ![137222/441, 2323528/441, 31487312/675, 31550689/144]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 7, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 11, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[318641665, 318641665, 318641665, 318641665, 318641665, 318641665, 318641665, 159320833, 159320833, 159320833, 121787951, 121787951, 91340964, 91340964, 73072771, 86967597, 86967597, 224456208],[1095260, 1095260, 1095260, 1095260, 1095260, 1095260, 1095260, 2412573, 2412573, 2412573, 3214412, 3214412, 4348910, 4348910, 5483408, 4569507, 4569507, 1658672],![119145844330560, 1617570458112, 202010587200, 3920637006],182225153266581059⟩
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
  seedCap := 5268
  axisCap := 2634
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 184020527807680139
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Cubic
