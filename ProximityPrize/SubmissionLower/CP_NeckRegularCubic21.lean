import ProximityPrize.SubmissionLower.CP_NeckRegularCubic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Cubic21
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨3346,3346,10,3,21⟩
def history : List Mass := [
  ![14456, 161897, 753387, 3757372],
  ![21447/2, 232911/2, 1060367/2, 2552998],
  ![45058/9, 508235/9, 1060367/2, 2552998],
  ![6209/2, 68359/2, 2481484/9, 4041968/3],
  ![52122/25, 588427/25, 204918, 4036081/4],
  ![54715/36, 315563/18, 1442261/8, 1852011/2],
  ![31757/32, 44275/4, 3213756/25, 5664400/9],
  ![73681/121, 830976/121, 3759452/49, 2692096/7],
  ![73681/121, 830976/121, 3759452/49, 2692096/7],
  ![198116/441, 311726/49, 6360717/98, 2692096/7],
  ![198116/441, 311726/49, 6360717/98, 38974208/121],
  ![126599/300, 1815913/300, 7445286/121, 38974208/121],
  ![126599/300, 340013/60, 6414840/121, 1477020/7],
  ![126599/300, 8495369/1600, 678961/14, 1477020/7],
  ![126599/300, 8495369/1600, 678961/14, 31550689/169],
  ![806735/2209, 8495369/1600, 678961/14, 31550689/169],
  ![806735/2209, 2016808/441, 932793/22, 31550689/169],
  ![137222/441, 2016808/441, 932793/22, 31550689/169]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 10, 0, 0, 1, 10, 10, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[287041363, 287041363, 287041363, 287041363, 287041363, 287041363, 287041363, 143520682, 143520682, 143520682, 121787951, 121787951, 91340964, 91340964, 73072771, 86967597, 86967597, 218348783],[1256965, 1256965, 1256965, 1256965, 1256965, 1256965, 1256965, 2693493, 2693493, 2693493, 3214412, 3214412, 4348910, 4348910, 5483408, 4569507, 4569507, 1708900],![115903900992060, 1624175701372, 196513904700, 3920637006],164100485082434785⟩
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
  seedCap := 4573
  axisCap := 2286
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 166904104001807365
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Cubic21
