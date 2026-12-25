import ProximityPrize.SubmissionLower.Sky058
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Dual.Data.Plan880_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 3 0x1249249249248db6db6db6db6db6db6db692492492492492492491249249249249249249249000000000000000000000
def wo : ℕ → ℕ := entry 5 0x1cd5920
def wm : ℕ → ℕ := entry 4 0x124d9
def wl : ℕ → ℕ := entry 23 0x4e117576acd6a7c78cb45cc83d090
def wt : ℕ → ℕ := entry 23 0x5880409c22eaed59ad4f8f1968b99
def wG : ℕ → ℕ := entry 36 0x834a00c48462c9be5c26123a4a31a9c8a61a13e1c0bf8
def wH : ℕ → ℕ := entry 36 0xc3a0d57dc44e4379631f9ee27af14ea77c410f16dccbf
def wg : ℕ → ℕ := entry 36 0xef41c68ca594c9e28029d870d2e1be9adb1414453c141
def wh : ℕ → ℕ := entry 37 0x15fbe1f019281a26fda88578739f82b0084a2c0f4d69313
def wC : ℕ → ℕ := entry 37 0x1edd2c03aa6e3f3e98f18d433655c7a126acf628616eb2d
def ag : ℕ → ℕ := entry 38 0x3dba5807546e3f3e98f01feeff6c831a866cab851673a8bc0b5ad7505819eea7fa81e849ab3d84b549a41406f98db46c1a7410d35064917162417d6213a4059acbc18014bd1c79104a33c5e980f6181ffe02aa59d05c03e36dda20025a7ad0450c2dd65a05ad1a7c08132672bcf041d6e1cd00de73e92902c087aa000736a0c540082b71f840067bd327
def av : ℕ → ℕ := entry 33 0x14fd3d90c7039371d8f2ae821d2d65fb406095035d2420459a0daefb014ec6512a45cec893f1c5fc6948dd196ff06bceb4d83480c90419781feb0c41462d85ccdeb502a52f87d11b2370305794d56814446fba6033afdd19a106318bc89359c57828c0628483e3f11f932120753b980820c86da4090b2772
def ay : ℕ → ℕ := entry 45 0x4bf10f4d2cbc00000000000000000000006521eb602bd9e6d04ea8c2c000000000000000000000017a68748e330b8e522d85605a970d0b7d02c429b1cfba157b54bad458a4a6e8a3d2c4ca4bfe9f7620b920cc6960af1744f33281486be02948009c2344868000000000000d76462ed2506243150e8702c80eed31ee1387fca8f7a07e0d7c925d026ee6446998030f52a50080022eae659d
def plan : Plan :=
  ⟨⟨5, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨710930723,⟨4731885031,0⟩,⟨1068124639,0⟩,⟨409002935,0⟩,⟨0,158962018⟩⟩⟩
theorem checked : plan.check first (paramsFor880 0) catalog880 = true := by decide +kernel
theorem bound0 : Bound first (paramsFor880 0) catalog880 (bin880 0) 22828000000 :=
  Plan.sound catalog880_valid checked (by decide +kernel)
end Iris71.Dual.Data.Plan880_0
