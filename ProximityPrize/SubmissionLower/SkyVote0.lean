import ProximityPrize.SubmissionLower.Sky058
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Dual.Data.Plan880_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0x3ffffffffffffffffffeaaaaaaaaaaa955555555555554000000000000000000
def wo : ℕ → ℕ := entry 5 0xc4da0
def wm : ℕ → ℕ := entry 4 0x156d
def wl : ℕ → ℕ := entry 22 0xfd67b6f4be57243703d090
def wt : ℕ → ℕ := entry 23 0xb10080fd67b57a5f29c90dc
def wG : ℕ → ℕ := entry 35 0xfbf06baf0a6c2ea694e8b431459569b7ab2
def wH : ℕ → ℕ := entry 36 0xb36aa5fe0233d0a4831721730b9106a69618
def wg : ℕ → ℕ := entry 36 0xdd03aaf042e864b29f1eceb31d01603af426
def wh : ℕ → ℕ := entry 37 0x88b28a174894a0579f42f905cf9a10a7357d3
def wC : ℕ → ℕ := entry 37 0xe9fbd2ea79c06278d9c8a046558c2d089c718
def ag : ℕ → ℕ := entry 38 0x3a7ef4ba9e380c4f1b384a6de6b290fbcbf8e3c2e83a1497076e9b7c288a046558c0d542159341fc8e19c006a022c9181594e6f6c03796966ac5a1138e300e6a4efb281634d8a380515cfd21812d5a89c4045d342458100e5285a039f41fc340c8e3659e027ae246cc05f6552c00070f800ec005f48dbc
def av : ℕ → ℕ := entry 33 0x146eba322500b42e6971799fc4a9f5661a491ca32a1d478b311f6a589489c7b56f83c87b9f71ba99e7c8c7f790a0508bf5666592c56428accb7f0cacce1d8611bd8982ec011cc16849e580ace648885234aec426532e4311166f9e86b0b26ac1eca928e08d52a54
def ay : ℕ → ℕ := entry 44 0xe0c338862cca3ced7677390000000000000000000000464749daef33e2984b460437f1c03c13e25c17e54fb200000000000000000000001c975ea7a601b4ca2540381a19632b34118dc5596655177319086f615ab561778d1328a88e33e0f29c86ec6a07e0bd62d94014fbae28300020beecd15
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨674093749,⟨4663280938,0⟩,⟨1097826260,0⟩,⟨0,450392575⟩,⟨125796267,0⟩⟩⟩
theorem checked : plan.check first (paramsFor880 0) catalog880 = true := by decide +kernel
theorem bound0 : Bound first (paramsFor880 0) catalog880 (bin880 0) 22359000000 :=
  Plan.sound catalog880_valid checked (by decide +kernel)
end Iris71.Dual.Data.Plan880_0
