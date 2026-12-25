import ProximityPrize.SubmissionLower.Sky058
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Dual.Data.Plan880_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0x3fffffffffffffffffffffaaaaaaaaaaaaa55555555555555400000000000000
def wo : ℕ → ℕ := entry 5 0xd5580
def wm : ℕ → ℕ := entry 4 0x159c
def wl : ℕ → ℕ := entry 23 0x801ce0b5a400c4e6403d090
def wt : ℕ → ℕ := entry 23 0xbd35810039c16b480189cc8
def wG : ℕ → ℕ := entry 36 0x999be89292829915801b8a6074414abde4ea
def wH : ℕ → ℕ := entry 37 0x8137448ce88545cbaec2b25654d80f6193995
def wg : ℕ → ℕ := entry 37 0x9abd5e2a38b05a89ec0399ac523e14adf4542
def wh : ℕ → ℕ := entry 37 0xf5db8179b08b63976d42c1b9573e0f8b7e63c
def wC : ℕ → ℕ := entry 38 0x964b9aa22869513733e0fbcb6caa828e591223
def ag : ℕ → ℕ := entry 39 0x12c9735445069513733e04d1b3e86807b20ad3240bfd025b1c1047b9b4107de5b655406855b8cde06edbcb6fc0d09328d2818353aba702b9b6da6c048d53c85805e4d1e20001295350a0a3964488c0f47915a480be79992d814971ba05024bd09d36041ecfe3a4074e3001b80c7eeb42b01393be38a017a69018400e09c1640005f109dd
def av : ℕ → ℕ := entry 33 0x5ca1cb065365b8fa25e022c8d2a059613128e8489c7a83b3de7807cc5826b324618e23fbc286dc2486234e7c69c191f4bc50b7eaaef44a53d7c80cf738e53067fdf614ef6427868f27fa830d8c4ac1716dbd18af21ed90528b8e12263c60b910fa3bba06a9ea7b01eb6db6608d3bec6
def ay : ℕ → ℕ := entry 44 0xceb4bba7b0cb5a6d9bb4bc0000000000000000000000329dc7d6b8531b2bf718ed30a299f58fa2eb8aac724f2a56f47bbbe1b73250201600dd9c7e1b600000000000000000000001b363caa4a41960c62fbd917c8a9d3082162b138cf9c144adf39e1711cd73421520e044c1d9d60763cf45f67013cbe0a278001f1338d27
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨856120250,⟨5059838318,0⟩,⟨1101741076,0⟩,⟨368131643,0⟩,⟨124400707,0⟩⟩⟩
theorem checked : plan.check first params880 catalog880 = true := by decide +kernel
theorem bound0 : Bound first params880 catalog880 (bin880 0) 22500000000 :=
  Plan.sound catalog880_valid checked (by decide +kernel)
end Iris71.Dual.Data.Plan880_0
