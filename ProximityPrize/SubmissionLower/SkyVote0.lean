import ProximityPrize.SubmissionLower.Sky038
import ProximityPrize.SubmissionLower.Sky042
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Dual.Data.Plan880_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 3 0x1249249249249246db6db6db6db6db6db6d2492492492492492492492491249249249249249240000000000000000000
def wo : ℕ → ℕ := entry 6 0x237da340
def wm : ℕ → ℕ := entry 4 0x145dd
def wl : ℕ → ℕ := entry 23 0x4c0fb4755656925f80a9a8c03d090
def wt : ℕ → ℕ := entry 23 0x588040981f68eaacad24bf0153518
def wG : ℕ → ℕ := entry 36 0x818de20ee401f7dd3d2570ae1ea185e7080b13a134b83
def wH : ℕ → ℕ := entry 36 0xbd46e61583cc72c7f41ef91c87312f0367880ed3fa286
def wg : ℕ → ℕ := entry 36 0xe837d9def4f1da4ec02902a6fd819536ccc213edb38c7
def wh : ℕ → ℕ := entry 37 0x18b7a21b8423ab398808840e540bc26f3098f20f1295682
def wC : ℕ → ℕ := entry 38 0x224b99f79d33aed99a3063c22bbd50db5c0cc5827f2d89a6
def ag : ℕ → ℕ := entry 39 0x892e67de74675db3346043e47f9e584fe30f6e603ca4f525831e115dea821ae20c2c829166fb1a041e56574405654c953436d70331605773a9307032ad97caa06037050f40b71cfe0c815bab490a028ef0d88204bd9af634087dbdb8800e30e6d8401430b0a4000d01c1bec0043e118404fe5b134c029289eabc04c5253c1408f48f809010e1dc80101fc52009603b4ff7ab006cd539ed80c0bb1b01013abb9b1001924e5c9000eb025a70006184c7e
def av : ℕ → ℕ := entry 33 0xb0ffc626b6556e554f94994ce5fae8aba1d914843a5c23161cafc8ce0e44beba5e1ecf071c0c7f8e8d0e01b6da86417c29e1b0e53e80d2f47c3466ed06f43228fadb1859e7c48bba002e058dcd94828b01693113bb23f050ab78a8139a3b8a5fb01ca5186abfc98bc3296f45b376b7c2c4d76aa157fd1560a649a8184fb64838258ed5bd11044cd106dc5711c1f4ff8cc08e38e69
def ay : ℕ → ℕ := entry 47 0x413eba9bb87c1fd0c69e3dee0000000000000000000000008dfcc69029b0fe71671524c16bee37d85900000000000000000000000004b346cd6d9e093cff2a2184122320023d08238051fbf4104511689c996084bddba5e8c0f73094b03f01a9a2b5be31025a790dd78200e92393a7fc001f004f16800000000000002d074f0208c056fb11222c00a87da6b05c014644148d28027589f57dc804b5213a7ff008de80b5a7681026559bad401af6ea4f6aa01f6735d609400a4ceaa6768001f68dbfb6
def plan : Plan :=
  ⟨⟨5, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨802994334,⟨0,3924334906⟩,⟨1587973762,0⟩,⟨382285891,0⟩,⟨0,166889563⟩⟩⟩
theorem checked : plan.check first (paramsFor880 0) catalog880 = true := by decide +kernel
theorem bound0 : Bound first (paramsFor880 0) catalog880 (bin880 0) 22645000000 :=
  Plan.sound catalog880_valid checked (by decide +kernel)
end Iris71.Dual.Data.Plan880_0
