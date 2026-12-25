import ProximityPrize.SubmissionLower.Sky058
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Dual.Data.Plan880_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0x3fffffffffffffffffaaaaaaaaaaaaaa95555555555555550000000000000000
def wo : ℕ → ℕ := entry 5 0xe61c0
def wm : ℕ → ℕ := entry 4 0x14ae
def wl : ℕ → ℕ := entry 23 0x8726debde8b8cff0a83d090
def wt : ℕ → ℕ := entry 23 0xb71b010e4dbd7bd1719fe15
def wG : ℕ → ℕ := entry 36 0x889d1c1192e3439bd51d918896815a04e70e
def wH : ℕ → ℕ := entry 36 0xc609a1259275dd99f3175aa41381028a7480
def wg : ℕ → ℕ := entry 36 0xf32e0c55c33e7f6b811f224adde15b482cbf
def wh : ℕ → ℕ := entry 37 0x99d811d750a69bcb5982fe5abf6c1059b277f
def wC : ℕ → ℕ := entry 38 0x8052ef07707e6a9807e114b5f7b142b7643695
def ag : ℕ → ℕ := entry 39 0x40297783b81f9aa601f813bad338641a524e545820961e5c1114b5f7b140d1521d5840f029fb8f81cce5bddf036e7aed2206731115d40bc646d52814100b40101b4fe9380006b73eedc2b764369503779adaf902b80b37320509651b88096dac8b2811b27f8180211b36e1e03d4b44a3406f159b1800c0c3d242012ecab66e015db5a06c00d32cb250005ba3e1a
def av : ℕ → ℕ := entry 33 0x15661f86954ff192717c692f449b7fbb303d48101a3ee8584393613f38475afac3e39a732231c2607328da600ec468611e363039eff613f7162e03c4a7c40c7952b384fcd37c71917b3730c14d99105d8e06fe2d57264315f031e88a8fc903450839b22258fa9a910b371fc066b4f1b81dec849e08bd7da3
def ay : ℕ → ℕ := entry 45 0x25e9d8a190aace26292203500000000000000000000000771facb84fc3ae6d2f94281d05a529a840e38a4808e686e3a0cbe23e32f0ba99b8e12096b4b6150066346ed4ec00000000000000000000000d97709e9d78688853f4bf0325a89f9a381838a93abc30b971dd65f9057c5b39491828a7249acae11f9bfd4d55070f4d1f7f901b616f4d4300257b867910001e857a227
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨819239385,⟨3997059299,0⟩,⟨997695439,0⟩,⟨346921163,0⟩,⟨107100772,0⟩⟩⟩
theorem checked : plan.check first params880 catalog880 = true := by decide +kernel
theorem bound0 : Bound first params880 catalog880 (bin880 0) 22500000000 :=
  Plan.sound catalog880_valid checked (by decide +kernel)
end Iris71.Dual.Data.Plan880_0
