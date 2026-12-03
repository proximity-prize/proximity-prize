import ProximityPrize.SubmissionLower.CP_NeckRegularCubic36

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Quart
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨3893,3893,10,4,1⟩
def history : List Mass := [
  ![14456, 162602, 756912, 3800142],
  ![21447/2, 126575, 1152263/2, 2970359],
  ![45058/9, 550901/9, 1152263/2, 2970359],
  ![6209/2, 296957/8, 2693720/9, 4702744/3],
  ![52122/25, 637657/25, 204918, 4036081/4],
  ![54715/36, 170636/9, 779933/4, 4036081/4],
  ![31757/32, 384285/32, 1180480/9, 5664400/9],
  ![73681/121, 900992/121, 4073430/49, 21925376/49],
  ![73681/121, 900992/121, 4073430/49, 21925376/49],
  ![198116/441, 2993702/441, 6783001/98, 21925376/49],
  ![198116/441, 2993702/441, 6783001/98, 8479744/25],
  ![126599/300, 1936253/300, 7445286/121, 8479744/25],
  ![126599/300, 373927/60, 1202081/21, 54132165/242],
  ![126599/300, 1848733/320, 10008255/196, 54132165/242],
  ![126599/300, 1848733/320, 10008255/196, 174935848/841],
  ![806735/2209, 1848733/320, 10008255/196, 174935848/841],
  ![806735/2209, 730616/147, 5339112/121, 174935848/841],
  ![137222/441, 730616/147, 5339112/121, 174935848/841]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[303719852, 303719852, 303719852, 303719852, 303719852, 303719852, 303719852, 151859926, 151859926, 151859926, 121787951, 121787951, 91340964, 91340964, 73072771, 86967597, 86967597, 221204945],[1171617, 1171617, 1171617, 1171617, 1171617, 1171617, 1171617, 2536655, 2536655, 2536655, 3214412, 3214412, 4348910, 4348910, 5483408, 4569507, 4569507, 1685410],![117420008904900, 1621086375580, 199084450500, 3920637006],172646431409753774⟩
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
  seedCap := 4970
  axisCap := 2485
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 174978540768233114
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Quart
