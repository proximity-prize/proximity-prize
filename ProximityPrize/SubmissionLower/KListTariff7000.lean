import ProximityPrize.SubmissionLower.KListCompanion7000

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z7000KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala7000.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48204 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨43, 0, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 310023549468) (cofactor_zero 43) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨42, 1, 0⟩ < donorMargin := by
  refine excluded (n := 148) (v := 307202782690) (cofactor_index 42 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨41, 2, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 303687674536) (cofactor_index 41 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨39, 3, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 306242313894) (cofactor_index 39 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨37, 4, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 307570224921) (cofactor_index 37 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨35, 5, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 307257689075) (cofactor_index 35 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨33, 6, 0⟩ < donorMargin := by
  refine excluded (n := 189) (v := 304801485975) (cofactor_index 33 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨30, 7, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 305386158837) (cofactor_index 30 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨26, 8, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 305736288399) (cofactor_index 26 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨20, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 306666925270) (cofactor_index 20 9 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_10 : (gap A + 2) * Gq ⟨11, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 310320697050) (cofactor_index 11 10 (by decide)) ?_ (by decide)
  decide +kernel

private theorem cutoff_11 : (gap A + 2) * Gq ⟨6, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 297411344767) (cofactor_index 6 11 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 43
  | 1 => 42
  | 2 => 41
  | 3 => 39
  | 4 => 37
  | 5 => 35
  | 6 => 33
  | 7 => 30
  | 8 => 26
  | 9 => 20
  | _ => 11

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 10 ∧ b < cutoff j := by
  have hj : j ≤ 10 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 11 ≤ j by omega) cutoff_11
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
    · exact cutoff_7
    · exact cutoff_8
    · exact cutoff_9
    · exact cutoff_10
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨46136113, 14024332, 6160221⟩ := by
  have ha : a₀ small = 46136113 := rfl
  have hd : D small = 14024332 := rfl
  have he : e small = 6160221 := by
    have hx : t * (small.C - 1) + k - 2 = 6160221 := rfl
    have hy : D small / 2 = 7012166 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 437374409353680965 := by decide +kernel

private def fee (r n : ℕ) := 82871 * r + 48202 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨46136113, 14024332, 6160221⟩) (componentCap a) + 437374409353680965

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82871 := rfl
  have hgap : gap A = 48202 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 18214002262248916018

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 18214002262248916018)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 43 0 0 :=
  0xd284622ffad01d4 |+| 0xd241e3a0b9a2bd2 |+| 0xd1ff6511788ce64 |+| 0xd1bce79d76a5b8c |+| 0xd17a6a2974ed9dc |+| 0xd137ecb57364954 |+| 0xd0f56f41720a9f4 |+| 0xd0b2f1cd70dfbbc |+| 0xd07074596fe3eac |+| 0xd02df6e56f172c4 |+| 0xcfeb79716e79804 |+| 0xcfa8fbfd6e0ae6c |+| 0xcf667e896dcb5fc |+| 0xcf2401156dbaeb4 |+| 0xcee183a16dd9894 |+| 0xce9f062d6e2739c |+| 0xce5c88b96ea3fcc |+| 0xce1a0b456f4fd24 |+| 0xcdd78dd1702aba4 |+| 0xcd95105d7134b4c |+| 0xcd5292e9726dc1c |+| 0xcd10157573d5e14 |+| 0xcccd9801756d134 |+| 0xcc8b1a8d773357c |+| 0xcc489d197928aec |+| 0xcc061fa57b4d184 |+| 0xcbc3a2317da0944 |+| 0xcb8124bd802322c |+| 0xcb3ea74982d4c3c |+| 0xcafc29d585b5774 |+| 0xcab9ac6188c53d4 |+| 0xca772eed8c0415c |+| 0xca34b1798f7200c |+| 0xc9f23405930efe4 |+| 0xc9afb69196db0e4 |+| 0xc96d391d9ad630c |+| 0xc92abba99f0065c |+| 0xc8e83e35a359ad4 |+| 0xc8a5c0c1a7e2074 |+| 0xc863434dac9973c |+| 0xc820c5d9b17ff2c |+| 0xc7de4865b695844 |+| 0xc79bcaf1bbda284 |+| done
private theorem cost_1_0 : Band 1 42 1 0 :=
  0xd10d006c3ea6189 |+| 0xd0ca90b88a0c911 |+| 0xd088222014a1b2f |+| 0xd045b3879f65e75 |+| 0xd00344ef2a592e3 |+| 0xcfc0d656b57b879 |+| 0xcf7e67be40ccf37 |+| 0xcf3bf925cc4d71d |+| 0xcef98a8d57fd02b |+| 0xceb71bf4e3dba61 |+| 0xce74ad5c6fe95bf |+| 0xce323ec3fc26245 |+| 0xcdefd02b8891ff3 |+| 0xcdad6193152cec9 |+| 0xcd6af2faa1f6ec7 |+| 0xcd2884622eeffed |+| 0xcce615c9bc1823b |+| 0xcca3a731496f5b1 |+| 0xcc613898d6f5a4f |+| 0xcc1eca0064ab015 |+| 0xcbdc5b67f28f703 |+| 0xcb99eccf80a2f19 |+| 0xcb577e370ee5857 |+| 0xcb150f9e9d572bd |+| 0xcad2a1062bf7e4b |+| 0xca90326dbac7b01 |+| 0xca4dc3d549c68df |+| 0xca0b553cd8f47e5 |+| 0xc9c8e6a46851813 |+| 0xc986780bf7dd969 |+| 0xc94409738798be7 |+| 0xc9019adb1782f8d |+| 0xc8bf2c42a79c45b |+| 0xc87cbdaa37e4a51 |+| 0xc83a4f11c85c16f |+| 0xc7f7e07959029b5 |+| 0xc7b571e0e9d8323 |+| 0xc77303487adcdb9 |+| 0xc73094b00c10977 |+| 0xc6ee26179d7365d |+| 0xc6abb77f2f0546b |+| done
private theorem cost_2_0 : Band 2 41 2 0 :=
  0xcf93907a4abf0f0 |+| 0xcf5132cb678dd22 |+| 0xcf0ed51c848ba7c |+| 0xcecc776da1b88fe |+| 0xce8a19bebf148a8 |+| 0xce47bc0fdc9f97a |+| 0xce055e60fa59b74 |+| 0xcdc300b21842e96 |+| 0xcd80a303365b2e0 |+| 0xcd3e455454a2852 |+| 0xccfbe7a57318eec |+| 0xccb989f691be6ae |+| 0xcc772c47b092f98 |+| 0xcc34ce98cf969aa |+| 0xcbf270e9eec94e4 |+| 0xcbb0133b0e2b146 |+| 0xcb6db58c2dbbed0 |+| 0xcb2b57dd4d7bd82 |+| 0xcae8fa2e6d6ad5c |+| 0xcaa69c7f8d88e5e |+| 0xca643ed0add6088 |+| 0xca21e121ce523da |+| 0xc9df8372eefd854 |+| 0xc99d25c40fd7df6 |+| 0xc95ac81530e14c0 |+| 0xc9186a665219cb2 |+| 0xc8d60cb773815cc |+| 0xc893af08951800e |+| 0xc8515159b6ddb78 |+| 0xc80ef3aad8d280a |+| 0xc7cc95fbfaf65c4 |+| 0xc78a384d1d494a6 |+| 0xc747da9e3fcb4b0 |+| 0xc7057cef627c5e2 |+| 0xc6c31f40855c83c |+| 0xc680c191a86bbbe |+| 0xc63e63e2cbaa068 |+| 0xc5fc0633ef1763a |+| 0xc5b9a88512b3d34 |+| done
private theorem cost_2_1 : Band 1 41 2 1 :=
  0xd1e1ebd9072ac64 |+| 0xd19f8f1cea8831e |+| 0xd435893a6a168bc |+| 0xd6cb8357e9d3f82 |+| 0xd9617d7569c0770 |+| 0xdbf77792e9dc086 |+| 0xde8d71b06a26ac4 |+| 0xe1236bcdeaa062a |+| 0xe3b965eb6b492b8 |+| 0xe64f6008ec2106e |+| 0xe8e55a266d27f4c |+| 0xeb7b5443ee5df52 |+| 0xee114e616fc3080 |+| 0xf0a7487ef1572d6 |+| 0xf33d429c731a654 |+| 0xf5d33cb9f50cafa |+| 0xf86936d7772e0c8 |+| 0xfaff30f4f97e7be |+| 0xfd952b127bfdfdc |+| 0x1002b252ffeac922 |+| 0x102c11f4d818a390 |+| 0x10557196b0496f26 |+| 0x107ed138887d2be4 |+| 0x10a830da60b3d9ca |+| 0x10d1907c38ed78d8 |+| 0x10faf01e112a090e |+| 0x11244fbfe9698a6c |+| 0x114daf61c1abfcf2 |+| 0x11770f0399f160a0 |+| 0x11a06ea57239b576 |+| 0x11c9ce474a84fb74 |+| 0x11f32de922d3329a |+| 0x121c8d8afb245ae8 |+| 0x1245ed2cd378745e |+| 0x126f4cceabcf7efc |+| 0x1298ac7084297ac2 |+| 0x12c20c125c8667b0 |+| 0x12eb6bb434e645c6 |+| 0x1314cb560d491504 |+| 0x133e2af7e5aed56a |+| done
private theorem cost_3_0 : Band 3 39 3 0 :=
  0xce1c7de6a9ef322 |+| 0xcdda2fb52e1f04c |+| 0xcd97e183b27de9e |+| 0xcd559352370be18 |+| 0xcd134520bbc8eba |+| 0xccd0f6ef40b5084 |+| 0xcc8ea8bdc5d0376 |+| 0xcc4c5a8c4b1a790 |+| 0xcc0a0c5ad093cd2 |+| 0xcbc7be29563c33c |+| 0xcb856ff7dc13ace |+| 0xcb4321c6621a388 |+| 0xcb00d394e84fd6a |+| 0xcabe85636eb4874 |+| 0xca7c3731f5484a6 |+| 0xca39e9007c0b200 |+| 0xc9f79acf02fd082 |+| 0xc9b54c9d8a1e02c |+| 0xc972fe6c116e0fe |+| 0xc930b03a98ed2f8 |+| 0xc8ee6209209b61a |+| 0xc8ac13d7a878a64 |+| 0xc869c5a63084fd6 |+| 0xc8277774b8c0670 |+| 0xc7e52943412ae32 |+| 0xc7a2db11c9c471c |+| 0xc7608ce0528d12e |+| 0xc71e3eaedb84c68 |+| 0xc6dbf07d64ab8ca |+| 0xc699a24bee01654 |+| 0xc657541a7786506 |+| 0xc61505e9013a4e0 |+| 0xc5d2b7b78b1d5e2 |+| 0xc5906986152f80c |+| 0xc54e1b549f70b5e |+| 0xc50bcd2329e0fd8 |+| done
private theorem cost_3_1 : Band 2 39 3 1 :=
  0xdea49a100af20f8 |+| 0xde624c2f7ae353c |+| 0xeac5016063c8646 |+| 0xf727b6914cdc878 |+| 0x1038a6bc2361fbd2 |+| 0x10fed20f31f92054 |+| 0x11c4fd62409335fe |+| 0x128b28b54f303cd0 |+| 0x135154085dd034ca |+| 0x14177f5b6c731dec |+| 0x14ddaaae7b18f836 |+| 0x15a3d60189c1c3a8 |+| 0x166a0154986d8042 |+| 0x17302ca7a71c2e04 |+| 0x17f657fab5cdccee |+| 0x18bc834dc4825d00 |+| 0x1982aea0d339de3a |+| 0x1a48d9f3e1f4509c |+| 0x1b0f0546f0b1b426 |+| 0x1bd53099ff7208d8 |+| 0x1c9b5bed0e354eb2 |+| 0x1d6187401cfb85b4 |+| 0x1e27b2932bc4adde |+| 0x1eeddde63a90c730 |+| 0x1fb40939495fd1aa |+| 0x207a348c5831cd4c |+| 0x21405fdf6706ba16 |+| 0x22068b3275de9808 |+| 0x22ccb68584b96722 |+| 0x2392e1d893972764 |+| 0x24590d2ba277d8ce |+| 0x251f387eb15b7b60 |+| 0x25e563d1c0420f1a |+| 0x26ab8f24cf2b93fc |+| 0x2771ba77de180a06 |+| 0x2837e5caed077138 |+| 0x28fe111dfbf9c992 |+| done
private theorem cost_4_0 : Band 4 37 4 0 :=
  0xcca3be31451f98c |+| 0xcc61818b366dccc |+| 0xcc1f44e527eb134 |+| 0xcbdd083f19976c4 |+| 0xcb9acb990b72d7c |+| 0xcb588ef2fd7d55c |+| 0xcb16524cefb6e64 |+| 0xcad415a6e21f894 |+| 0xca91d900d4b73ec |+| 0xca4f9c5ac77e06c |+| 0xca0d5fb4ba73e14 |+| 0xc9cb230ead98ce4 |+| 0xc988e668a0eccdc |+| 0xc946a9c2946fdfc |+| 0xc9046d1c8822044 |+| 0xc8c230767c033b4 |+| 0xc87ff3d0701384c |+| 0xc83db72a6452e0c |+| 0xc7fb7a8458c14f4 |+| 0xc7b93dde4d5ed04 |+| 0xc7770138422b63c |+| 0xc734c492372709c |+| 0xc6f287ec2c51c24 |+| 0xc6b04b4621ab8d4 |+| 0xc66e0ea017346ac |+| 0xc62bd1fa0cec5ac |+| 0xc5e9955402d35d4 |+| 0xc5a758adf8e9724 |+| 0xc5651c07ef2e99c |+| 0xc522df61e5a2d3c |+| 0xc4e0a2bbdc46204 |+| 0xc49e6615d3187f4 |+| 0xc45c296fca19f0c |+| done
private theorem cost_4_1 : Band 3 37 4 1 :=
  0xf5d3bfeb2282e90 |+| 0xf59182f424c557c |+| 0x10c11e213b4204c8 |+| 0x12292413343aa53c |+| 0x13912a052d3636d8 |+| 0x14f92ff72634b99c |+| 0x166135e91f362d88 |+| 0x17c93bdb183a929c |+| 0x193141cd1141e8d8 |+| 0x1a9947bf0a4c303c |+| 0x1c014db1035968c8 |+| 0x1d6953a2fc69927c |+| 0x1ed15994f57cad58 |+| 0x20395f86ee92b95c |+| 0x21a16578e7abb688 |+| 0x23096b6ae0c7a4dc |+| 0x2471715cd9e68458 |+| 0x25d9774ed30854fc |+| 0x27417d40cc2d16c8 |+| 0x28a98332c554c9bc |+| 0x2a118924be7f6dd8 |+| 0x2b798f16b7ad031c |+| 0x2ce19508b0dd8988 |+| 0x2e499afaaa11011c |+| 0x2fb1a0eca34769d8 |+| 0x3119a6de9c80c3bc |+| 0x3281acd095bd0ec8 |+| 0x33e9b2c28efc4afc |+| 0x3551b8b4883e7858 |+| 0x36b9bea6818396dc |+| 0x3821c4987acba688 |+| 0x3989ca8a7416a75c |+| 0x3af1d07c6d649958 |+| 0x3c59d66e66b57c7c |+| done
private theorem cost_4_2 : Band 2 37 4 2 :=
  0x108e2fb8643120a4 |+| 0x108a0c09d4afa41a |+| 0x1085e85b452fa024 |+| 0x1294d6bc17069cea |+| 0x14a3c51ce8ec4f78 |+| 0x16b2b37dbae0b7ce |+| 0x18c1a1de8ce3d5ec |+| 0x1ad0903f5ef5a9d2 |+| 0x1cdf7ea031163380 |+| 0x1eee6d01034572f6 |+| 0x20fd5b61d5836834 |+| 0x230c49c2a7d0133a |+| 0x251b38237a2b7408 |+| 0x272a26844c958a9e |+| 0x293914e51f0e56fc |+| 0x2b480345f195d922 |+| 0x2d56f1a6c42c1110 |+| 0x2f65e00796d0fec6 |+| 0x3174ce686984a244 |+| 0x3383bcc93c46fb8a |+| 0x3592ab2a0f180a98 |+| 0x37a1998ae1f7cf6e |+| 0x39b087ebb4e64a0c |+| 0x3bbf764c87e37a72 |+| 0x3dce64ad5aef60a0 |+| 0x3fdd530e2e09fc96 |+| 0x41ec416f01334e54 |+| 0x43fb2fcfd46b55da |+| 0x460a1e30a7b21328 |+| 0x48190c917b07863e |+| 0x4a27faf24e6baf1c |+| 0x4c36e95321de8dc2 |+| 0x4e45d7b3f5602230 |+| 0x5054c614c8f06c66 |+| 0x5263b4759c8f6c64 |+| done
private theorem cost_5_0 : Band 5 35 5 0 :=
  0xcb2cfacdbf89e3a |+| 0xcaeacda51839272 |+| 0xcaa8a07c71177d2 |+| 0xca667353ca24e5a |+| 0xca24462b236160a |+| 0xc9e219027cccee2 |+| 0xc99febd9d6678e2 |+| 0xc95dbeb1303140a |+| 0xc91b91888a2a05a |+| 0xc8d9645fe451dd2 |+| 0xc89737373ea8c72 |+| 0xc8550a0e992ec3a |+| 0xc812dce5f3e3d2a |+| 0xc7d0afbd4ec7f42 |+| 0xc78e8294a9db282 |+| 0xc74c556c051d6ea |+| 0xc70a2843608ec7a |+| 0xc6c7fb1abc2f332 |+| 0xc685cdf217feb12 |+| 0xc643a0c973fd41a |+| 0xc60173a0d02ae4a |+| 0xc5bf46782c879a2 |+| 0xc57d194f8913622 |+| 0xc53aec26e5ce3ca |+| 0xc4f8befe42b829a |+| 0xc4b691d59fd1292 |+| 0xc47464acfd193b2 |+| 0xc43237845a905fa |+| 0xc3f00a5bb83696a |+| 0xc3addd33160be02 |+| done
private theorem cost_5_1 : Band 4 35 5 1 :=
  0x11722dae5eb953b0 |+| 0x116e0acca7a6b826 |+| 0x1377eb3caaa7f096 |+| 0x1581cbacadac1a2e |+| 0x178bac1cb0b334ee |+| 0x19958c8cb3bd40d6 |+| 0x1b9f6cfcb6ca3de6 |+| 0x1da94d6cb9da2c1e |+| 0x1fb32ddcbced0b7e |+| 0x21bd0e4cc002dc06 |+| 0x23c6eebcc31b9db6 |+| 0x25d0cf2cc637508e |+| 0x27daaf9cc955f48e |+| 0x29e4900ccc7789b6 |+| 0x2bee707ccf9c1006 |+| 0x2df850ecd2c3877e |+| 0x3002315cd5edf01e |+| 0x320c11ccd91b49e6 |+| 0x3415f23cdc4b94d6 |+| 0x361fd2acdf7ed0ee |+| 0x3829b31ce2b4fe2e |+| 0x3a33938ce5ee1c96 |+| 0x3c3d73fce92a2c26 |+| 0x3e47546cec692cde |+| 0x405134dcefab1ebe |+| 0x425b154cf2f001c6 |+| 0x4464f5bcf637d5f6 |+| 0x466ed62cf9829b4e |+| 0x4878b69cfcd051ce |+| 0x4a82970d0020f976 |+| 0x4c8c777d03749246 |+| done
private theorem cost_5_2 : Band 3 35 5 2 :=
  0x15206bde7bd1751e |+| 0x151c491da519361e |+| 0x1518265cce626fb2 |+| 0x18b6a6ae06bcfba8 |+| 0x1c5526ff3f263d66 |+| 0x1ff3a750779e34ec |+| 0x239227a1b024e23a |+| 0x2730a7f2e8ba4550 |+| 0x2acf2844215e5e2e |+| 0x2e6da8955a112cd4 |+| 0x320c28e692d2b142 |+| 0x35aaa937cba2eb78 |+| 0x394929890481db76 |+| 0x3ce7a9da3d6f813c |+| 0x40862a2b766bdcca |+| 0x4424aa7caf76ee20 |+| 0x47c32acde890b53e |+| 0x4b61ab1f21b93224 |+| 0x4f002b705af064d2 |+| 0x529eabc194364d48 |+| 0x563d2c12cd8aeb86 |+| 0x59dbac6406ee3f8c |+| 0x5d7a2cb54060495a |+| 0x6118ad0679e108f0 |+| 0x64b72d57b3707e4e |+| 0x6855ada8ed0ea974 |+| 0x6bf42dfa26bb8a62 |+| 0x6f92ae4b60772118 |+| 0x73312e9c9a416d96 |+| 0x76cfaeedd41a6fdc |+| 0x7a6e2f3f0e0227ea |+| 0x7e0caf9047f895c0 |+| done
private theorem cost_6_0 : Band 6 33 6 0 :=
  0xc9b4eab30ee4838 |+| 0xc972cf15d4b2286 |+| 0xc930b3789aaedfc |+| 0xc8ee97db60daa9a |+| 0xc8ac7c3e2735860 |+| 0xc86a60a0edbf74e |+| 0xc8284503b478764 |+| 0xc7e629667b608a2 |+| 0xc7a40dc94277b08 |+| 0xc761f22c09bde96 |+| 0xc71fd68ed13334c |+| 0xc6ddbaf198d792a |+| 0xc69b9f5460ab030 |+| 0xc65983b728ad85e |+| 0xc6176819f0df1b4 |+| 0xc5d54c7cb93fc32 |+| 0xc59330df81cf7d8 |+| 0xc55115424a8e4a6 |+| 0xc50ef9a5137c29c |+| 0xc4ccde07dc991ba |+| 0xc48ac26aa5e5200 |+| 0xc448a6cd6f6036e |+| 0xc4068b30390a604 |+| 0xc3c46f9302e39c2 |+| 0xc38253f5ccebea8 |+| 0xc340385897234b6 |+| 0xc2fe1cbb6189bec |+| done
private theorem cost_6_1 : Band 5 33 6 1 :=
  0x1428de12229ff534 |+| 0x1424bc3f04b26c52 |+| 0x16d0774df21b0304 |+| 0x197c325cdf868ade |+| 0x1c27ed6bccf503e0 |+| 0x1ed3a87aba666e0a |+| 0x217f6389a7dac95c |+| 0x242b1e98955215d6 |+| 0x26d6d9a782cc5378 |+| 0x298294b670498242 |+| 0x2c2e4fc55dc9a234 |+| 0x2eda0ad44b4cb34e |+| 0x3185c5e338d2b590 |+| 0x343180f2265ba8fa |+| 0x36dd3c0113e78d8c |+| 0x3988f71001766346 |+| 0x3c34b21eef082a28 |+| 0x3ee06d2ddc9ce232 |+| 0x418c283cca348b64 |+| 0x4437e34bb7cf25be |+| 0x46e39e5aa56cb140 |+| 0x498f5969930d2dea |+| 0x4c3b147880b09bbc |+| 0x4ee6cf876e56fab6 |+| 0x51928a965c004ad8 |+| 0x543e45a549ac8c22 |+| 0x56ea00b4375bbe94 |+| 0x5995bbc3250de22e |+| done
private theorem cost_6_2 : Band 4 33 6 2 :=
  0x1b51448ad812a418 |+| 0x1b4d22d89a7f77c0 |+| 0x1b4901265cedc3fc |+| 0x207c2255af9dd1f8 |+| 0x25af4385025c95bc |+| 0x2ae264b4552a0f48 |+| 0x301585e3a8063e9c |+| 0x3548a712faf123b8 |+| 0x3a7bc8424deabe9c |+| 0x3faee971a0f30f48 |+| 0x44e20aa0f40a15bc |+| 0x4a152bd0472fd1f8 |+| 0x4f484cff9a6443fc |+| 0x547b6e2eeda76bc8 |+| 0x59ae8f5e40f9495c |+| 0x5ee1b08d9459dcb8 |+| 0x6414d1bce7c925dc |+| 0x6947f2ec3b4724c8 |+| 0x6e7b141b8ed3d97c |+| 0x73ae354ae26f43f8 |+| 0x78e1567a3619643c |+| 0x7e1477a989d23a48 |+| 0x834798d8dd99c61c |+| 0x887aba08317007b8 |+| 0x8daddb378554ff1c |+| 0x92e0fc66d948ac48 |+| 0x98141d962d4b0f3c |+| 0x9d473ec5815c27f8 |+| 0xa27a5ff4d57bf67c |+| done
private theorem cost_6_3 : Band 3 33 6 3 :=
  0x1d29210960b382ca |+| 0x1d24ff78037ab2fc |+| 0x1d20dde6a6435bc2 |+| 0x1d1cbc55490d7d1c |+| 0x22f6c6d2019dca7a |+| 0x28d0d14eba5456e0 |+| 0x2eaadbcb7331224e |+| 0x3484e6482c342cc4 |+| 0x3a5ef0c4e55d7642 |+| 0x4038fb419eacfec8 |+| 0x461305be5822c656 |+| 0x4bed103b11beccec |+| 0x51c71ab7cb81128a |+| 0x57a1253485699730 |+| 0x5d7b2fb13f785ade |+| 0x63553a2df9ad5d94 |+| 0x692f44aab4089f52 |+| 0x6f094f276e8a2018 |+| 0x74e359a42931dfe6 |+| 0x7abd6420e3ffdebc |+| 0x80976e9d9ef41c9a |+| 0x8671791a5a0e9980 |+| 0x8c4b8397154f556e |+| 0x92258e13d0b65064 |+| 0x97ff98908c438a62 |+| 0x9dd9a30d47f70368 |+| 0xa3b3ad8a03d0bb76 |+| 0xa98db806bfd0b28c |+| 0xaf67c2837bf6e8aa |+| 0xb541cd0038435dd0 |+| done
private theorem cost_7_0 : Band 7 30 7 0 :=
  0xc83e767fa488f62 |+| 0xc7fc6a5fd1b7aa8 |+| 0xc7ba5e3fff15716 |+| 0xc77852202ca24ac |+| 0xc73646005a5e36a |+| 0xc6f439e08849350 |+| 0xc6b22dc0b66345e |+| 0xc67021a0e4ac694 |+| 0xc62e158113249f2 |+| 0xc5ec096141cbe78 |+| 0xc5a9fd4170a2426 |+| 0xc567f1219fa7afc |+| 0xc525e501cedc2fa |+| 0xc4e3d8e1fe3fc20 |+| 0xc4a1ccc22dd266e |+| 0xc45fc0a25d941e4 |+| 0xc41db4828d84e82 |+| 0xc3dba862bda4c48 |+| 0xc3999c42edf3b36 |+| 0xc35790231e71b4c |+| 0xc31584034f1ec8a |+| 0xc2d377e37ffaef0 |+| 0xc2916bc3b10627e |+| done
private theorem cost_7_1 : Band 6 30 7 1 :=
  0x178187c1380fad28 |+| 0x177d66dbd2eb61d0 |+| 0x1acafc68ca5f81a6 |+| 0x1e1891f5c1d692a4 |+| 0x21662782b95094ca |+| 0x24b3bd0fb0cd8818 |+| 0x2801529ca84d6c8e |+| 0x2b4ee8299fd0422c |+| 0x2e9c7db6975608f2 |+| 0x31ea13438edec0e0 |+| 0x3537a8d0866a69f6 |+| 0x38853e5d7df90434 |+| 0x3bd2d3ea758a8f9a |+| 0x3f2069776d1f0c28 |+| 0x426dff0464b679de |+| 0x45bb94915c50d8bc |+| 0x49092a1e53ee28c2 |+| 0x4c56bfab4b8e69f0 |+| 0x4fa4553843319c46 |+| 0x52f1eac53ad7bfc4 |+| 0x563f80523280d46a |+| 0x598d15df2a2cda38 |+| 0x5cdaab6c21dbd12e |+| 0x602840f9198db94c |+| done
private theorem cost_7_2 : Band 5 30 7 2 :=
  0x2316e2c85f5a0e5e |+| 0x2312c203da901f90 |+| 0x230ea13f55c7a956 |+| 0x29d6632be271643a |+| 0x309e25186f29d4e6 |+| 0x3765e704fbf0fb5a |+| 0x3e2da8f188c6d796 |+| 0x44f56ade15ab699a |+| 0x4bbd2ccaa29eb166 |+| 0x5284eeb72fa0aefa |+| 0x594cb0a3bcb16256 |+| 0x6014729049d0cb7a |+| 0x66dc347cd6feea66 |+| 0x6da3f669643bbf1a |+| 0x746bb855f1874996 |+| 0x7b337a427ee189da |+| 0x81fb3c2f0c4a7fe6 |+| 0x88c2fe1b99c22bba |+| 0x8f8ac00827488d56 |+| 0x965281f4b4dda4ba |+| 0x9d1a43e1428171e6 |+| 0xa3e205cdd033f4da |+| 0xaaa9c7ba5df52d96 |+| 0xb17189a6ebc51c1a |+| 0xb8394b9379a3c066 |+| done
private theorem cost_7_3 : Band 4 30 7 3 :=
  0x2859c2ba34d65838 |+| 0x2855a2169066c5f4 |+| 0x28518172ebf8ac44 |+| 0x284d60cf478c0b28 |+| 0x30a9c3cc83f4a6ea |+| 0x390626c9c08381b4 |+| 0x416289c6fd389b86 |+| 0x49beecc43a13f460 |+| 0x521b4fc177158c42 |+| 0x5a77b2beb43d632c |+| 0x62d415bbf18b791e |+| 0x6b3078b92effce18 |+| 0x738cdbb66c9a621a |+| 0x7be93eb3aa5b3524 |+| 0x8445a1b0e8424736 |+| 0x8ca204ae264f9850 |+| 0x94fe67ab64832872 |+| 0x9d5acaa8a2dcf79c |+| 0xa5b72da5e15d05ce |+| 0xae1390a320035308 |+| 0xb66ff3a05ecfdf4a |+| 0xbecc569d9dc2aa94 |+| 0xc728b99adcdbb4e6 |+| 0xcf851c981c1afe40 |+| 0xd7e17f955b8086a2 |+| 0xe03de2929b0c4e0c |+| done
private theorem cost_8_0 : Band 8 26 8 0 :=
  0xc69c9f4a457a42e |+| 0xc65aa6c3e584aa8 |+| 0xc618ae3d85be24a |+| 0xc5d6b5b72626b14 |+| 0xc594bd30c6be506 |+| 0xc552c4aa6785020 |+| 0xc510cc24087ac62 |+| 0xc4ced39da99f9cc |+| 0xc48cdb174af385e |+| 0xc44ae290ec76818 |+| 0xc408ea0a8e288fa |+| 0xc3c6f1843009b04 |+| 0xc384f8fdd219e36 |+| 0xc34300777459290 |+| 0xc30107f116c7812 |+| 0xc2bf0f6ab964ebc |+| 0xc27d16e45c3168e |+| 0xc23b1e5dff2cf88 |+| done
private theorem cost_8_1 : Band 7 26 8 1 :=
  0x1b7bf62b0e63e298 |+| 0x1b77d6544264a9e8 |+| 0x1f67468024402800 |+| 0x2356b6ac061e9740 |+| 0x274626d7e7fff7a8 |+| 0x2b359703c9e44938 |+| 0x2f25072fabcb8bf0 |+| 0x3314775b8db5bfd0 |+| 0x3703e7876fa2e4d8 |+| 0x3af357b35192fb08 |+| 0x3ee2c7df33860260 |+| 0x42d2380b157bfae0 |+| 0x46c1a836f774e488 |+| 0x4ab11862d970bf58 |+| 0x4ea0888ebb6f8b50 |+| 0x528ff8ba9d714870 |+| 0x567f68e67f75f6b8 |+| 0x5a6ed912617d9628 |+| 0x5e5e493e438826c0 |+| done
private theorem cost_8_2 : Band 6 26 8 2 :=
  0x2c7105f92de518cc |+| 0x2c6ce64342403ca6 |+| 0x2c68c68d569cd914 |+| 0x34c52957fd9c15fe |+| 0x3d218c22a4aa08b0 |+| 0x457deeed4bc6b12a |+| 0x4dda51b7f2f20f6c |+| 0x5636b4829a2c2376 |+| 0x5e93174d4174ed48 |+| 0x66ef7a17e8cc6ce2 |+| 0x6f4bdce29032a244 |+| 0x77a83fad37a78d6e |+| 0x8004a277df2b2e60 |+| 0x8861054286bd851a |+| 0x90bd680d2e5e919c |+| 0x9919cad7d60e53e6 |+| 0xa1762da27dcccbf8 |+| 0xa9d2906d2599f9d2 |+| 0xb22ef337cd75dd74 |+| 0xba8b5602756076de |+| done
private theorem cost_8_3 : Band 5 26 8 3 :=
  0x3620d64e3e64e512 |+| 0x361cb6b9331a6576 |+| 0x3618972427d15e6e |+| 0x3614778f1c89cffa |+| 0x40f841fa909cacf6 |+| 0x4bdc0c6604d5c8fa |+| 0x56bfd6d179352406 |+| 0x61a3a13cedbabe1a |+| 0x6c876ba862669736 |+| 0x776b3613d738af5a |+| 0x824f007f4c310686 |+| 0x8d32caeac14f9cba |+| 0x98169556369471f6 |+| 0xa2fa5fc1abff863a |+| 0xadde2a2d2190d986 |+| 0xb8c1f49897486bda |+| 0xc3a5bf040d263d36 |+| 0xce89896f832a4d9a |+| 0xd96d53daf9549d06 |+| 0xe4511e466fa52b7a |+| 0xef34e8b1e61bf8f6 |+| done
private theorem cost_8_4 : Band 4 26 8 4 :=
  0x389f9e4915f29984 |+| 0x389b7ed4eb027672 |+| 0x38975f60c013cbf4 |+| 0x38933fec95269a0a |+| 0x388f20786a3ae0b4 |+| 0x4419d54c834d0312 |+| 0x4fa48a209ca8b258 |+| 0x5b2f3ef4b64dee86 |+| 0x66b9f3c8d03cb79c |+| 0x7244a89cea750d9a |+| 0x7dcf5d7104f6f080 |+| 0x895a12451fc2604e |+| 0x94e4c7193ad75d04 |+| 0xa06f7bed5635e6a2 |+| 0xabfa30c171ddfd28 |+| 0xb784e5958dcfa096 |+| 0xc30f9a69aa0ad0ec |+| 0xce9a4f3dc68f8e2a |+| 0xda250411e35dd850 |+| 0xe5afb8e60075af5e |+| 0xf13a6dba1dd71354 |+| 0xfcc5228e3b820432 |+| done

private theorem cost_9_0 : Band 9 20 9 0 :=
  0xc526aa7c42d0e60 |+| 0xc4e4c1734a3c5d2 |+| 0xc4a2d86a51d6e6c |+| 0xc460ef6159a082e |+| 0xc41f06586199318 |+| 0xc3dd1d4f69c0f2a |+| 0xc39b34467217c64 |+| 0xc3594b3d7a9dac6 |+| 0xc31762348352a50 |+| 0xc2d5792b8c36b02 |+| 0xc29390229549cdc |+| done
private theorem cost_9_1 : Band 8 20 9 1 :=
  0x201857d98cb22d60 |+| 0x201438f0797c323a |+| 0x24a5839a65633976 |+| 0x2936ce44514d31da |+| 0x2dc818ee3d3a1b66 |+| 0x325963982929f61a |+| 0x36eaae42151cc1f6 |+| 0x3b7bf8ec01127efa |+| 0x400d4395ed0b2d26 |+| 0x449e8e3fd906cc7a |+| 0x492fd8e9c5055cf6 |+| 0x4dc12393b106de9a |+| done
private theorem cost_9_2 : Band 7 20 9 2 :=
  0x375fe8b47de75d6e |+| 0x375bc9ec4b0bbed2 |+| 0x3757ab24183198ca |+| 0x4148aeabf92a829c |+| 0x4b39b233da322236 |+| 0x552ab5bbbb487798 |+| 0x5f1bb9439c6d82c2 |+| 0x690cbccb7da143b4 |+| 0x72fdc0535ee3ba6e |+| 0x7ceec3db4034e6f0 |+| 0x86dfc7632194c93a |+| 0x90d0caeb0303614c |+| 0x9ac1ce72e480af26 |+| done
private theorem cost_9_3 : Band 6 20 9 3 :=
  0x466f7603904e6c6c |+| 0x466b575c3dcd2a5a |+| 0x466738b4eb4d60dc |+| 0x46631a0d98cf0ff2 |+| 0x53ce4bc66430590a |+| 0x61397d7f2fb7e12a |+| 0x6ea4af37fb65a852 |+| 0x7c0fe0f0c739ae82 |+| 0x897b12a99333f3ba |+| 0x96e644625f5477fa |+| 0xa451761b2b9b3b42 |+| 0xb1bca7d3f8083d92 |+| 0xbf27d98cc49b7eea |+| 0xcc930b459154ff4a |+| done
private theorem cost_9_4 : Band 5 20 9 4 :=
  0x4d46fb2eca5778fe |+| 0x4d42dca858309376 |+| 0x4d3ebe21e60b2682 |+| 0x4d3a9f9b73e73222 |+| 0x4d36811501c4b656 |+| 0x5c36554aa96a81bc |+| 0x6b3629805159da0a |+| 0x7a35fdb5f992bf40 |+| 0x8935d1eba215315e |+| 0x9835a6214ae13064 |+| 0xa7357a56f3f6bc52 |+| 0xb6354e8c9d55d528 |+| 0xc53522c246fe7ae6 |+| 0xd434f6f7f0f0ad8c |+| 0xe334cb2d9b2c6d1a |+| done
private theorem cost_10_0 : Band 10 11 10 0 :=
  0xc38556c856ef070 |+| done
private theorem cost_10_1 : Band 9 11 10 1 :=
  0x2553dcde1f4abdf6 |+| 0x254fbf248595aa96 |+| done
private theorem cost_10_2 : Band 8 11 10 2 :=
  0x43e35669bebc4350 |+| 0x43df38b02505b75c |+| 0x43db1af68b50a3fc |+| done
private theorem cost_10_3 : Band 7 11 10 3 :=
  0x5945613c46d05322 |+| 0x594143a38d7423b8 |+| 0x593d260ad4196ce2 |+| 0x593908721ac02ea0 |+| done
private theorem cost_10_4 : Band 6 11 10 4 :=
  0x657c9fa592598840 |+| 0x6578822db957b560 |+| 0x657464b5e0575b14 |+| 0x6570473e0758795c |+| 0x656c29c62e5b1038 |+| done
private theorem cost_10_5 : Band 5 11 10 5 :=
  0x68a256e7d9e123fa |+| 0x689e3990e139ada4 |+| 0x689a1c39e893afe2 |+| 0x6895fee2efef2ab4 |+| 0x6891e18bf74c1e1a |+| 0x688dc434feaa8a14 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 10) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 18214002262248916018 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb
  · exact cost_7_0 b (by omega) hb
  · exact cost_7_1 b (by omega) hb
  · exact cost_7_2 b (by omega) hb
  · exact cost_7_3 b (by omega) hb
  · exact cost_8_0 b (by omega) hb
  · exact cost_8_1 b (by omega) hb
  · exact cost_8_2 b (by omega) hb
  · exact cost_8_3 b (by omega) hb
  · exact cost_8_4 b (by omega) hb
  · exact cost_9_0 b (by omega) hb
  · exact cost_9_1 b (by omega) hb
  · exact cost_9_2 b (by omega) hb
  · exact cost_9_3 b (by omega) hb
  · exact cost_9_4 b (by omega) hb
  · exact cost_10_0 b (by omega) hb
  · exact cost_10_1 b (by omega) hb
  · exact cost_10_2 b (by omega) hb
  · exact cost_10_3 b (by omega) hb
  · exact cost_10_4 b (by omega) hb
  · exact cost_10_5 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala7000.ProfileList
end Z7000KListTariff
