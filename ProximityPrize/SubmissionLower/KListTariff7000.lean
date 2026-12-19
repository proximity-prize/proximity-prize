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
    (hv : 48175 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨45, 0, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 296132396532) (cofactor_zero 45) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨44, 1, 0⟩ < donorMargin := by
  refine excluded (n := 142) (v := 293570368199) (cofactor_index 44 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨43, 2, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 290405511854) (cofactor_index 43 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨41, 3, 0⟩ < donorMargin := by
  refine excluded (n := 152) (v := 292849079334) (cofactor_index 41 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨39, 4, 0⟩ < donorMargin := by
  refine excluded (n := 160) (v := 294257149848) (cofactor_index 39 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨37, 5, 0⟩ < donorMargin := by
  refine excluded (n := 168) (v := 294293524368) (cofactor_index 37 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨35, 6, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 292548598686) (cofactor_index 35 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨32, 7, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 294036178925) (cofactor_index 32 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨28, 8, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 296122590850) (cofactor_index 28 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨23, 9, 0⟩ < donorMargin := by
  refine excluded (n := 217) (v := 295256655940) (cofactor_index 23 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨16, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 294916922300) (cofactor_index 16 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨7, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 294865278246) (cofactor_index 7 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨6, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 273583529280) (cofactor_index 6 12 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 45
  | 1 => 44
  | 2 => 43
  | 3 => 41
  | 4 => 39
  | 5 => 37
  | 6 => 35
  | 7 => 32
  | 8 => 28
  | 9 => 23
  | 10 => 16
  | _ => 7

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 11 ∧ b < cutoff j := by
  have hj : j ≤ 11 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 6)
      (show 6 ≤ b by omega) (show 12 ≤ j by omega) cutoff_12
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
    · exact cutoff_11
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨49019620, 15072880, 6946632⟩ := by
  have ha : a₀ small = 49019620 := rfl
  have hd : D small = 15072880 := rfl
  have he : e small = 6946632 := by
    have hx : t * (small.C - 1) + k - 2 = 6946632 := rfl
    have hy : D small / 2 = 7536440 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 609250814594568825 := by decide +kernel

private def fee (r n : ℕ) := 82900 * r + 48173 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨49019620, 15072880, 6946632⟩) (componentCap a) + 609250814594568825

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82900 := rfl
  have hgap : gap A = 48173 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 20125270533056630285

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 20125270533056630285)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 45 0 0 :=
  0x1095773bd3f305d1 |+| 0x1090fcd2110489e3 |+| 0x108c82684e17864f |+| 0x1088081040b36ab6 |+| 0x10838db833523fd1 |+| 0x107f136025f405a0 |+| 0x107a99081898bc23 |+| 0x10761eb00b40635a |+| 0x1071a457fdeafb45 |+| 0x106d29fff09883e4 |+| 0x1068afa7e348fd37 |+| 0x1064354fd5fc673e |+| 0x105fbaf7c8b2c1f9 |+| 0x105b409fbb6c0d68 |+| 0x1056c647ae28498b |+| 0x10524befa0e77662 |+| 0x104dd19793a993ed |+| 0x1049573f866ea22c |+| 0x1044dce77936a11f |+| 0x1040628f6c0190c6 |+| 0x103be8375ecf7121 |+| 0x10376ddf51a04230 |+| 0x1032f387447403f3 |+| 0x102e792f374ab66a |+| 0x1029fed72a245995 |+| 0x1025847f1d00ed74 |+| 0x10210a270fe07207 |+| 0x101c8fcf02c2e74e |+| 0x10181576f5a84d49 |+| 0x10139b1ee890a3f8 |+| 0x100f20c6db7beb5b |+| 0x100aa66ece6a2372 |+| 0x10062c16c15b4c3d |+| 0x1001b1beb44f65bc |+| 0xffd3766a7466fef |+| 0xff8bd0e9a406ad6 |+| 0xff442b68d3d5671 |+| 0xfefc85e803d32c0 |+| 0xfeb4e06733fffc3 |+| 0xfe6d3ae6645bd7a |+| 0xfe25956594e6be5 |+| 0xfdddefe4c5a0b04 |+| 0xfd964a63f689ad7 |+| 0xfd4ea4e327a1b5e |+| 0xfd06ff6258e8c99 |+| done
private theorem cost_1_0 : Band 1 44 1 0 :=
  0x107bd413dc2f55c3 |+| 0x10775ab64300d16f |+| 0x1072e16a5f5b3516 |+| 0x106e681e7bb88971 |+| 0x1069eed29818ce80 |+| 0x10657586b47c0443 |+| 0x1060fc3ad0e22aba |+| 0x105c82eeed4b41e5 |+| 0x105809a309b749c4 |+| 0x1053905726264257 |+| 0x104f170b42982b9e |+| 0x104a9dbf5f0d0599 |+| 0x104624737b84d048 |+| 0x1041ab2797ff8bab |+| 0x103d31dbb47d37c2 |+| 0x1038b88fd0fdd48d |+| 0x10343f43ed81620c |+| 0x102fc5f80a07e03f |+| 0x102b4cac26914f26 |+| 0x1026d360431daec1 |+| 0x10225a145facff10 |+| 0x101de0c87c3f4013 |+| 0x1019677c98d471ca |+| 0x1014ee30b56c9435 |+| 0x101074e4d207a754 |+| 0x100bfb98eea5ab27 |+| 0x1007824d0b469fae |+| 0x1003090127ea84e9 |+| 0xffe8fb544915ad8 |+| 0xffa1669613b217b |+| 0xff59d1d7de7d8d2 |+| 0xff123d19a9780dd |+| 0xfecaa85b74a199c |+| 0xfe83139d3ffa30f |+| 0xfe3b7edf0b81d36 |+| 0xfdf3ea20d738811 |+| 0xfdac5562a31e3a0 |+| 0xfd64c0a46f32fe3 |+| 0xfd1d2be63b76cda |+| 0xfcd5972807e9a85 |+| 0xfc8e0269d48b8e4 |+| 0xfc466daba15c7f7 |+| 0xfbfed8ed6e5c7be |+| done
private theorem cost_2_0 : Band 2 43 2 0 :=
  0x10621a93ed27afbf |+| 0x105da26af8001826 |+| 0x10592a4202db7141 |+| 0x1054b2190db9bb10 |+| 0x105039f0189af593 |+| 0x104bc1c7237f20ca |+| 0x1047499e2e663cb5 |+| 0x1042d17539504954 |+| 0x103e594c443d46a7 |+| 0x1039e1234f2d34ae |+| 0x103568fa5a201369 |+| 0x1030f0d16515e2d8 |+| 0x102c78a8700ea2fb |+| 0x1028007f7b0a53d2 |+| 0x102388568608f55d |+| 0x101f102d910a879c |+| 0x101a98049c0f0a8f |+| 0x10161fdba7167e36 |+| 0x1011a7b2b220e291 |+| 0x100d2f89bd2e37a0 |+| 0x1008b760c83e7d63 |+| 0x10043f37d351b3da |+| 0xfffc70ede67db05 |+| 0xffb4ee5e980f2e4 |+| 0xff6d6bcf49cfb77 |+| 0xff25e93ffbbf4be |+| 0xfede66b0adddeb9 |+| 0xfe96e421602b968 |+| 0xfe4f619212a84cb |+| 0xfe07df02c5540e2 |+| 0xfdc05c73782edad |+| 0xfd78d9e42b38b2c |+| 0xfd315754de7195f |+| 0xfce9d4c591d9846 |+| 0xfca2523645707e1 |+| 0xfc5acfa6f936830 |+| 0xfc134d17ad2b933 |+| 0xfbcbca88614faea |+| 0xfb8447f915a2d55 |+| 0xfb3cc569ca25074 |+| 0xfaf542da7ed6447 |+| done
private theorem cost_2_1 : Band 1 43 2 1 :=
  0x108825b99ac58c35 |+| 0x1083ad95b4d49221 |+| 0x10acbef361a0a765 |+| 0x10d5d0510e6fad5d |+| 0x10fee1aebb41a409 |+| 0x1127f30c68168b69 |+| 0x1151046a14ee637d |+| 0x117a15c7c1c92c45 |+| 0x11a327256ea6e5c1 |+| 0x11cc38831b878ff1 |+| 0x11f549e0c86b2ad5 |+| 0x121e5b3e7551b66d |+| 0x12476c9c223b32b9 |+| 0x12707df9cf279fb9 |+| 0x12998f577c16fd6d |+| 0x12c2a0b529094bd5 |+| 0x12ebb212d5fe8af1 |+| 0x1314c37082f6bac1 |+| 0x133dd4ce2ff1db45 |+| 0x1366e62bdcefec7d |+| 0x138ff78989f0ee69 |+| 0x13b908e736f4e109 |+| 0x13e21a44e3fbc45d |+| 0x140b2ba291059865 |+| 0x14343d003e125d21 |+| 0x145d4e5deb221291 |+| 0x14865fbb9834b8b5 |+| 0x14af7119454a4f8d |+| 0x14d88276f262d719 |+| 0x150193d49f7e4f59 |+| 0x152aa5324c9cb84d |+| 0x1553b68ff9be11f5 |+| 0x157cc7eda6e25c51 |+| 0x15a5d94b54099761 |+| 0x15ceeaa90133c325 |+| 0x15f7fc06ae60df9d |+| 0x16210d645b90ecc9 |+| 0x164a1ec208c3eaa9 |+| 0x1673301fb5f9d93d |+| 0x169c417d6332b885 |+| 0x16c552db106e8881 |+| 0x16ee6438bdad4931 |+| done
private theorem cost_3_0 : Band 3 41 3 0 :=
  0x10487cc49a29c43a |+| 0x104405b1ed56f64d |+| 0x103f8e9f40871914 |+| 0x103b178c93ba2c8f |+| 0x1036a079e6f030be |+| 0x103229673a2925a1 |+| 0x102db2548d650b38 |+| 0x10293b41e0a3e183 |+| 0x1024c42f33e5a882 |+| 0x10204d1c872a6035 |+| 0x101bd609da72089c |+| 0x10175ef72dbca1b7 |+| 0x1012e7e4810a2b86 |+| 0x100e70d1d45aa609 |+| 0x1009f9bf27ae1140 |+| 0x100582ac7b046d2b |+| 0x10010b99ce5db9ca |+| 0xffc948721b9f71d |+| 0xff81d7475192524 |+| 0xff3a661c87b43df |+| 0xfef2f4f1be0534e |+| 0xfeab83c6f485371 |+| 0xfe64129c2b34448 |+| 0xfe1ca17162125d3 |+| 0xfdd53046991f812 |+| 0xfd8dbf1bd05bb05 |+| 0xfd464df107c6eac |+| 0xfcfedcc63f61307 |+| 0xfcb76b9b772a816 |+| 0xfc6ffa70af22dd9 |+| 0xfc288945e74a450 |+| 0xfbe1181b1fa0b7b |+| 0xfb99a6f0582635a |+| 0xfb5235c590dabed |+| 0xfb0ac49ac9be534 |+| 0xfac3537002d0f2f |+| 0xfa7be2453c129de |+| 0xfa34711a7583541 |+| done
private theorem cost_3_1 : Band 2 41 3 1 :=
  0x11523865025937fb |+| 0x114dc14d46283581 |+| 0x1213ac866f7490e1 |+| 0x12d997bf98c3dcf5 |+| 0x139f82f8c21619bd |+| 0x14656e31eb6b4739 |+| 0x152b596b14c36569 |+| 0x15f144a43e1e744d |+| 0x16b72fdd677c73e5 |+| 0x177d1b1690dd6431 |+| 0x1843064fba414531 |+| 0x1908f188e3a816e5 |+| 0x19cedcc20d11d94d |+| 0x1a94c7fb367e8c69 |+| 0x1b5ab3345fee3039 |+| 0x1c209e6d8960c4bd |+| 0x1ce689a6b2d649f5 |+| 0x1dac74dfdc4ebfe1 |+| 0x1e72601905ca2681 |+| 0x1f384b522f487dd5 |+| 0x1ffe368b58c9c5dd |+| 0x20c421c4824dfe99 |+| 0x218a0cfdabd52809 |+| 0x224ff836d55f422d |+| 0x2315e36ffeec4d05 |+| 0x23dbcea9287c4891 |+| 0x24a1b9e2520f34d1 |+| 0x2567a51b7ba511c5 |+| 0x262d9054a53ddf6d |+| 0x26f37b8dced99dc9 |+| 0x27b966c6f8784cd9 |+| 0x287f52002219ec9d |+| 0x29453d394bbe7d15 |+| 0x2a0b28727565fe41 |+| 0x2ad113ab9f107021 |+| 0x2b96fee4c8bdd2b5 |+| 0x2c5cea1df26e25fd |+| 0x2d22d5571c2169f9 |+| 0x2de8c09045d79ea9 |+| done
private theorem cost_4_0 : Band 4 39 4 0 :=
  0x102eceff96b11731 |+| 0x102a5919f6f29870 |+| 0x1025e33457370a63 |+| 0x10216d4eb77e6d0a |+| 0x101cf76917c8c065 |+| 0x1018818378160474 |+| 0x10140b9dd8663937 |+| 0x100f95b838b95eae |+| 0x100b1fd2990f74d9 |+| 0x1006a9ecf9687bb8 |+| 0x1002340759c4734b |+| 0xffdbe21ba235b92 |+| 0xff9483c1a85348d |+| 0xff4d2567ae9fe3c |+| 0xff05c70db51b89f |+| 0xfebe68b3bbc63b6 |+| 0xfe770a59c29ff81 |+| 0xfe2fabffc9a8c00 |+| 0xfde84da5d0e0933 |+| 0xfda0ef4bd84771a |+| 0xfd5990f1dfdd5b5 |+| 0xfd123297e7a2504 |+| 0xfccad43def96507 |+| 0xfc8375e3f7b95be |+| 0xfc3c178a000b729 |+| 0xfbf4b930088c948 |+| 0xfbad5ad6113cc1b |+| 0xfb65fc7c1a1bfa2 |+| 0xfb1e9e22232a3dd |+| 0xfad73fc82c678cc |+| 0xfa8fe16e35d3e6f |+| 0xfa4883143f6f4c6 |+| 0xfa0124ba4939bd1 |+| 0xf9b9c6605333390 |+| 0xf97268065d5bc03 |+| done
private theorem cost_4_1 : Band 3 39 4 1 :=
  0x12c32c09699d798d |+| 0x12beb6149bebf42d |+| 0x14268a80d89239c9 |+| 0x158e5eed153b7019 |+| 0x16f6335951e7971d |+| 0x185e07c58e96aed5 |+| 0x19c5dc31cb48b741 |+| 0x1b2db09e07fdb061 |+| 0x1c95850a44b59a35 |+| 0x1dfd5976817074bd |+| 0x1f652de2be2e3ff9 |+| 0x20cd024efaeefbe9 |+| 0x2234d6bb37b2a88d |+| 0x239cab27747945e5 |+| 0x25047f93b142d3f1 |+| 0x266c53ffee0f52b1 |+| 0x27d4286c2adec225 |+| 0x293bfcd867b1224d |+| 0x2aa3d144a4867329 |+| 0x2c0ba5b0e15eb4b9 |+| 0x2d737a1d1e39e6fd |+| 0x2edb4e895b1809f5 |+| 0x304322f597f91da1 |+| 0x31aaf761d4dd2201 |+| 0x3312cbce11c41715 |+| 0x347aa03a4eadfcdd |+| 0x35e274a68b9ad359 |+| 0x374a4912c88a9a89 |+| 0x38b21d7f057d526d |+| 0x3a19f1eb4272fb05 |+| 0x3b81c6577f6b9451 |+| 0x3ce99ac3bc671e51 |+| 0x3e516f2ff9659905 |+| 0x3fb9439c3667046d |+| 0x41211808736b6089 |+| 0x4288ec74b072ad59 |+| done
private theorem cost_4_2 : Band 2 39 4 2 :=
  0x13f55d0de464f8ff |+| 0x13f0e72fdb7180c5 |+| 0x13ec7151d27f80e5 |+| 0x15fb3d169d4ae741 |+| 0x180a08db68250121 |+| 0x1a18d4a0330dce85 |+| 0x1c27a064fe054f6d |+| 0x1e366c29c90b83d9 |+| 0x204537ee94206bc9 |+| 0x225403b35f44073d |+| 0x2462cf782a765635 |+| 0x26719b3cf5b758b1 |+| 0x28806701c1070eb1 |+| 0x2a8f32c68c657835 |+| 0x2c9dfe8b57d2953d |+| 0x2eacca50234e65c9 |+| 0x30bb9614eed8e9d9 |+| 0x32ca61d9ba72216d |+| 0x34d92d9e861a0c85 |+| 0x36e7f96351d0ab21 |+| 0x38f6c5281d95fd41 |+| 0x3b0590ece96a02e5 |+| 0x3d145cb1b54cbc0d |+| 0x3f232876813e28b9 |+| 0x4131f43b4d3e48e9 |+| 0x4340c000194d1c9d |+| 0x454f8bc4e56aa3d5 |+| 0x475e5789b196de91 |+| 0x496d234e7dd1ccd1 |+| 0x4b7bef134a1b6e95 |+| 0x4d8abad81673c3dd |+| 0x4f99869ce2dacca9 |+| 0x51a85261af5088f9 |+| 0x53b71e267bd4f8cd |+| 0x55c5e9eb48681c25 |+| 0x57d4b5b01509f301 |+| 0x59e38174e1ba7d61 |+| done
private theorem cost_5_0 : Band 5 37 5 0 :=
  0x10153688e876f034 |+| 0x1010c1b9910d3b1f |+| 0x100c4cea39a676be |+| 0x1007d81ae242a311 |+| 0x1003634b8ae1c018 |+| 0xffeee7c3383cdd3 |+| 0xffa79acdc28cc42 |+| 0xff604dd84d0bb65 |+| 0xff1900e2d7b9b3c |+| 0xfed1b3ed6296bc7 |+| 0xfe8a66f7eda2d06 |+| 0xfe431a0278ddef9 |+| 0xfdfbcd0d04481a0 |+| 0xfdb480178fe14fb |+| 0xfd6d33221ba990a |+| 0xfd25e62ca7a0dcd |+| 0xfcde993733c7344 |+| 0xfc974c41c01c96f |+| 0xfc4fff4c4ca104e |+| 0xfc08b256d9547e1 |+| 0xfbc165616637028 |+| 0xfb7a186bf348923 |+| 0xfb32cb7680892d2 |+| 0xfaeb7e810df8d35 |+| 0xfaa4318b9b9784c |+| 0xfa5ce4962965417 |+| 0xfa1597a0b762096 |+| 0xf9ce4aab458ddc9 |+| 0xf986fdb5d3e8bb0 |+| 0xf93fb0c06272a4b |+| 0xf8f863caf12b99a |+| 0xf8b116d5801399d |+| done
private theorem cost_5_1 : Band 4 37 5 1 :=
  0x14d6235a549a3e9b |+| 0x14d1ae71b0a8b0d5 |+| 0x16db6bfa3be95b2d |+| 0x18e52982c72cf639 |+| 0x1aeee70b527381f9 |+| 0x1cf8a493ddbcfe6d |+| 0x1f02621c69096b95 |+| 0x210c1fa4f458c971 |+| 0x2315dd2d7fab1801 |+| 0x251f9ab60b005745 |+| 0x2729583e9658873d |+| 0x293315c721b3a7e9 |+| 0x2b3cd34fad11b949 |+| 0x2d4690d83872bb5d |+| 0x2f504e60c3d6ae25 |+| 0x315a0be94f3d91a1 |+| 0x3363c971daa765d1 |+| 0x356d86fa66142ab5 |+| 0x37774482f183e04d |+| 0x3981020b7cf68699 |+| 0x3b8abf94086c1d99 |+| 0x3d947d1c93e4a54d |+| 0x3f9e3aa51f601db5 |+| 0x41a7f82daade86d1 |+| 0x43b1b5b6365fe0a1 |+| 0x45bb733ec1e42b25 |+| 0x47c530c74d6b665d |+| 0x49ceee4fd8f59249 |+| 0x4bd8abd86482aee9 |+| 0x4de26960f012bc3d |+| 0x4fec26e97ba5ba45 |+| 0x51f5e472073ba901 |+| 0x53ffa1fa92d48871 |+| done
private theorem cost_5_2 : Band 3 37 5 2 :=
  0x1885d7f6d38d77b3 |+| 0x18816324f459f713 |+| 0x187cee531527eecd |+| 0x1c1b6ff24781f6c5 |+| 0x1fb9f19179eab241 |+| 0x23587330ac622141 |+| 0x26f6f4cfdee843c5 |+| 0x2a95766f117d19cd |+| 0x2e33f80e4420a359 |+| 0x31d279ad76d2e069 |+| 0x3570fb4ca993d0fd |+| 0x390f7cebdc637515 |+| 0x3cadfe8b0f41ccb1 |+| 0x404c802a422ed7d1 |+| 0x43eb01c9752a9675 |+| 0x47898368a835089d |+| 0x4b280507db4e2e49 |+| 0x4ec686a70e760779 |+| 0x5265084641ac942d |+| 0x560389e574f1d465 |+| 0x59a20b84a845c821 |+| 0x5d408d23dba86f61 |+| 0x60df0ec30f19ca25 |+| 0x647d90624299d86d |+| 0x681c120176289a39 |+| 0x6bba93a0a9c60f89 |+| 0x6f59153fdd72385d |+| 0x72f796df112d14b5 |+| 0x7696187e44f6a491 |+| 0x7a349a1d78cee7f1 |+| 0x7dd31bbcacb5ded5 |+| 0x81719d5be0ab893d |+| 0x85101efb14afe729 |+| 0x88aea09a48c2f899 |+| done
private theorem cost_6_0 : Band 6 35 6 0 :=
  0xff9bcbfe8b50ae3 |+| 0xff54934631f2a7a |+| 0xff0d5a8dd8c3ac5 |+| 0xfec621d57fc3bc4 |+| 0xfe7ee91d26f2d77 |+| 0xfe37b064ce50fde |+| 0xfdf077ac75de2f9 |+| 0xfda93ef41d9a6c8 |+| 0xfd62063bc585b4b |+| 0xfd1acd836da0082 |+| 0xfcd394cb15e966d |+| 0xfc8c5c12be61d0c |+| 0xfc45235a670945f |+| 0xfbfdeaa20fdfc66 |+| 0xfbb6b1e9b8e5521 |+| 0xfb6f79316219e90 |+| 0xfb2840790b7d8b3 |+| 0xfae107c0b51038a |+| 0xfa99cf085ed1f15 |+| 0xfa52965008c2b54 |+| 0xfa0b5d97b2e2847 |+| 0xf9c424df5d315ee |+| 0xf97cec2707af449 |+| 0xf935b36eb25c358 |+| 0xf8ee7ab65d3831b |+| 0xf8a741fe0843392 |+| 0xf8600945b37d4bd |+| 0xf818d08d5ee669c |+| 0xf7d197d50a7e92f |+| done
private theorem cost_6_1 : Band 5 35 6 1 :=
  0x178af2bb9561dd35 |+| 0x17867ef5dfefcc89 |+| 0x1a3225b17e8a611d |+| 0x1cddcc6d1d27e665 |+| 0x1f897328bbc85c61 |+| 0x223519e45a6bc311 |+| 0x24e0c09ff9121a75 |+| 0x278c675b97bb628d |+| 0x2a380e1736679b59 |+| 0x2ce3b4d2d516c4d9 |+| 0x2f8f5b8e73c8df0d |+| 0x323b024a127de9f5 |+| 0x34e6a905b135e591 |+| 0x37924fc14ff0d1e1 |+| 0x3a3df67ceeaeaee5 |+| 0x3ce99d388d6f7c9d |+| 0x3f9543f42c333b09 |+| 0x4240eaafcaf9ea29 |+| 0x44ec916b69c389fd |+| 0x4798382708901a85 |+| 0x4a43dee2a75f9bc1 |+| 0x4cef859e46320db1 |+| 0x4f9b2c59e5077055 |+| 0x5246d31583dfc3ad |+| 0x54f279d122bb07b9 |+| 0x579e208cc1993c79 |+| 0x5a49c748607a61ed |+| 0x5cf56e03ff5e7815 |+| 0x5fa114bf9e457ef1 |+| 0x624cbb7b3d2f7681 |+| done
private theorem cost_6_2 : Band 4 35 6 2 :=
  0x1eb51f187f8f0653 |+| 0x1eb0ab698edb02cd |+| 0x1eac37ba9e2877a1 |+| 0x23df7e8bceeac555 |+| 0x2912c55cffbbc68d |+| 0x2e460c2e309b7b49 |+| 0x337952ff6189e389 |+| 0x38ac99d09286ff4d |+| 0x3ddfe0a1c392ce95 |+| 0x43132772f4ad5161 |+| 0x48466e4425d687b1 |+| 0x4d79b515570e7185 |+| 0x52acfbe688550edd |+| 0x57e042b7b9aa5fb9 |+| 0x5d138988eb0e6419 |+| 0x6246d05a1c811bfd |+| 0x677a172b4e028765 |+| 0x6cad5dfc7f92a651 |+| 0x71e0a4cdb13178c1 |+| 0x7713eb9ee2defeb5 |+| 0x7c473270149b382d |+| 0x817a794146662529 |+| 0x86adc012783fc5a9 |+| 0x8be106e3aa2819ad |+| 0x91144db4dc1f2135 |+| 0x964794860e24dc41 |+| 0x9b7adb5740394ad1 |+| 0xa0ae2228725c6ce5 |+| 0xa5e168f9a48e427d |+| 0xab14afcad6cecb99 |+| 0xb047f69c091e0839 |+| done
private theorem cost_6_3 : Band 3 35 6 3 :=
  0x208e47ad323b656c |+| 0x2089d41506456f0c |+| 0x2085607cda50f106 |+| 0x2080ece4ae5deb5a |+| 0x265b2bed0e342824 |+| 0x2c356af56e309e12 |+| 0x320fa9fdce534d24 |+| 0x37e9e9062e9c355a |+| 0x3dc4280e8f0b56b4 |+| 0x439e6716efa0b132 |+| 0x4978a61f505c44d4 |+| 0x4f52e527b13e119a |+| 0x552d243012461784 |+| 0x5b07633873745692 |+| 0x60e1a240d4c8cec4 |+| 0x66bbe1493643801a |+| 0x6c96205197e46a94 |+| 0x72705f59f9ab8e32 |+| 0x784a9e625b98eaf4 |+| 0x7e24dd6abdac80da |+| 0x83ff1c731fe64fe4 |+| 0x89d95b7b82465812 |+| 0x8fb39a83e4cc9964 |+| 0x958dd98c477913da |+| 0x9b681894aa4bc774 |+| 0xa142579d0d44b432 |+| 0xa71c96a57063da14 |+| 0xacf6d5add3a9391a |+| 0xb2d114b63714d144 |+| 0xb8ab53be9aa6a292 |+| 0xbe8592c6fe5ead04 |+| 0xc45fd1cf623cf09a |+| done
private theorem cost_7_0 : Band 7 32 7 0 :=
  0xfe02ccdf358d99e |+| 0xfdbba58b617c2e1 |+| 0xfd747e378d99cd8 |+| 0xfd2d56e3b9e6783 |+| 0xfce62f8fe6622e2 |+| 0xfc9f083c130cef5 |+| 0xfc57e0e83fe6bbc |+| 0xfc10b9946cef937 |+| 0xfbc992409a27766 |+| 0xfb826aecc78e649 |+| 0xfb3b4398f5245e0 |+| 0xfaf41c4522e962b |+| 0xfaacf4f150dd72a |+| 0xfa65cd9d7f008dd |+| 0xfa1ea649ad52b44 |+| 0xf9d77ef5dbd3e5f |+| 0xf99057a20a8422e |+| 0xf949304e39636b1 |+| 0xf90208fa6871be8 |+| 0xf8bae1a697af1d3 |+| 0xf873ba52c71b872 |+| 0xf82c92fef6b6fc5 |+| 0xf7e56bab26817cc |+| 0xf79e4457567b087 |+| 0xf7571d0386a39f6 |+| done
private theorem cost_7_1 : Band 6 32 7 1 :=
  0x1ae1bf7131ad9ceb |+| 0x1add4cb7a5fb83d9 |+| 0x1e2adc8f93307d29 |+| 0x21786c678068672d |+| 0x24c5fc3f6da341e5 |+| 0x28138c175ae10d51 |+| 0x2b611bef4821c971 |+| 0x2eaeabc735657645 |+| 0x31fc3b9f22ac13cd |+| 0x3549cb770ff5a209 |+| 0x38975b4efd4220f9 |+| 0x3be4eb26ea91909d |+| 0x3f327afed7e3f0f5 |+| 0x42800ad6c5394201 |+| 0x45cd9aaeb29183c1 |+| 0x491b2a869fecb635 |+| 0x4c68ba5e8d4ad95d |+| 0x4fb64a367aabed39 |+| 0x5303da0e680ff1c9 |+| 0x565169e65576e70d |+| 0x599ef9be42e0cd05 |+| 0x5cec8996304da3b1 |+| 0x603a196e1dbd6b11 |+| 0x6387a9460b302325 |+| 0x66d5391df8a5cbed |+| 0x6a22c8f5e61e6569 |+| done
private theorem cost_7_2 : Band 5 32 7 2 :=
  0x267945e59a5773ef |+| 0x2674d342d3636803 |+| 0x267060a00c70d471 |+| 0x2d386c8c76dbe261 |+| 0x34007878e155a3d5 |+| 0x3ac884654bde18cd |+| 0x41909051b6754149 |+| 0x48589c3e211b1d49 |+| 0x4f20a82a8bcfaccd |+| 0x55e8b416f692efd5 |+| 0x5cb0c0036164e661 |+| 0x6378cbefcc459071 |+| 0x6a40d7dc3734ee05 |+| 0x7108e3c8a232ff1d |+| 0x77d0efb50d3fc3b9 |+| 0x7e98fba1785b3bd9 |+| 0x8561078de385677d |+| 0x8c29137a4ebe46a5 |+| 0x92f11f66ba05d951 |+| 0x99b92b53255c1f81 |+| 0xa081373f90c11935 |+| 0xa749432bfc34c66d |+| 0xae114f1867b72729 |+| 0xb4d95b04d3483b69 |+| 0xbba166f13ee8032d |+| 0xc26972ddaa967e75 |+| 0xc9317eca1653ad41 |+| done
private theorem cost_7_3 : Band 4 32 7 3 :=
  0x2bbdc05b12cfca4c |+| 0x2bb94dcf1099cb86 |+| 0x2bb4db430e65451a |+| 0x2bb068b70c323708 |+| 0x340d39e9b34c017e |+| 0x3c6a0b1c5a8c0518 |+| 0x44c6dc4f01f241d6 |+| 0x4d23ad81a97eb7b8 |+| 0x55807eb4513166be |+| 0x5ddd4fe6f90a4ee8 |+| 0x663a2119a1097036 |+| 0x6e96f24c492ecaa8 |+| 0x76f3c37ef17a5e3e |+| 0x7f5094b199ec2af8 |+| 0x87ad65e4428430d6 |+| 0x900a3716eb426fd8 |+| 0x986708499426e7fe |+| 0xa0c3d97c3d319948 |+| 0xa920aaaee66283b6 |+| 0xb17d7be18fb9a748 |+| 0xb9da4d14393703fe |+| 0xc2371e46e2da99d8 |+| 0xca93ef798ca468d6 |+| 0xd2f0c0ac369470f8 |+| 0xdb4d91dee0aab23e |+| 0xe3aa63118ae72ca8 |+| 0xec0734443549e036 |+| 0xf4640576dfd2cce8 |+| done
private theorem cost_8_0 : Band 8 28 8 0 :=
  0xfc4bbb735f3f505 |+| 0xfc04a85ca86b2f4 |+| 0xfbbd9545f1c6197 |+| 0xfb76822f3b500ee |+| 0xfb2f6f1885090f9 |+| 0xfae85c01cef11b8 |+| 0xfaa148eb190832b |+| 0xfa5a35d4634e552 |+| 0xfa1322bdadc382d |+| 0xf9cc0fa6f867bbc |+| 0xf984fc90433afff |+| 0xf93de9798e3d4f6 |+| 0xf8f6d662d96eaa1 |+| 0xf8afc34c24cf100 |+| 0xf868b035705e813 |+| 0xf8219d1ebc1cfda |+| 0xf7da8a08080a855 |+| 0xf79376f15427184 |+| 0xf74c63daa072b67 |+| 0xf70550c3eced5fe |+| done
private theorem cost_8_1 : Band 7 28 8 1 :=
  0x1ed892da82b7395d |+| 0x1ed4215aaa4422e5 |+| 0x22c39a7c6f928bf1 |+| 0x26b3139e34e3e5b1 |+| 0x2aa28cbffa383025 |+| 0x2e9205e1bf8f6b4d |+| 0x32817f0384e99729 |+| 0x3670f8254a46b3b9 |+| 0x3a6071470fa6c0fd |+| 0x3e4fea68d509bef5 |+| 0x423f638a9a6fada1 |+| 0x462edcac5fd88d01 |+| 0x4a1e55ce25445d15 |+| 0x4e0dceefeab31ddd |+| 0x51fd4811b024cf59 |+| 0x55ecc13375997189 |+| 0x59dc3a553b11046d |+| 0x5dcbb377008b8805 |+| 0x61bb2c98c608fc51 |+| 0x65aaa5ba8b896151 |+| 0x699a1edc510cb705 |+| done
private theorem cost_8_2 : Band 6 28 8 2 :=
  0x2fd220c1f5f91697 |+| 0x2fcdaf421d8487c5 |+| 0x2fc93dc24511714d |+| 0x38260ee0ade4c4f9 |+| 0x4082dfff16c6cc29 |+| 0x48dfb11d7fb786dd |+| 0x513c823be8b6f515 |+| 0x5999535a51c516d1 |+| 0x61f62478bae1ec11 |+| 0x6a52f597240d74d5 |+| 0x72afc6b58d47b11d |+| 0x7b0c97d3f690a0e9 |+| 0x836968f25fe84439 |+| 0x8bc63a10c94e9b0d |+| 0x94230b2f32c3a565 |+| 0x9c7fdc4d9c476341 |+| 0xa4dcad6c05d9d4a1 |+| 0xad397e8a6f7af985 |+| 0xb5964fa8d92ad1ed |+| 0xbdf320c742e95dd9 |+| 0xc64ff1e5acb69d49 |+| 0xceacc3041692903d |+| done
private theorem cost_8_3 : Band 5 28 8 3 :=
  0x3983f0d2620c49c8 |+| 0x397f7f694e55c81c |+| 0x397b0e003aa0beca |+| 0x39769c9726ed2dd2 |+| 0x445b0f4bac242a14 |+| 0x4f3f820031815f7a |+| 0x5a23f4b4b704ce04 |+| 0x650867693cae75b2 |+| 0x6fecda1dc27e5684 |+| 0x7ad14cd24874707a |+| 0x85b5bf86ce90c394 |+| 0x909a323b54d34fd2 |+| 0x9b7ea4efdb3c1534 |+| 0xa66317a461cb13ba |+| 0xb1478a58e8804b64 |+| 0xbc2bfd0d6f5bbc32 |+| 0xc7106fc1f65d6624 |+| 0xd1f4e2767d85493a |+| 0xdcd9552b04d36574 |+| 0xe7bdc7df8c47bad2 |+| 0xf2a23a9413e24954 |+| 0xfd86ad489ba310fa |+| 0x1086b1ffd238a11c4 |+| done
private theorem cost_8_4 : Band 4 28 8 4 :=
  0x3c0413af03400d69 |+| 0x3bffa25cb44798e3 |+| 0x3bfb310a65509cb7 |+| 0x3bf6bfb8165b18e5 |+| 0x3bf24e65c7670d6d |+| 0x477dba6cd430d019 |+| 0x53092673e1441459 |+| 0x5e94927aeea0da2d |+| 0x6a1ffe81fc472195 |+| 0x75ab6a890a36ea91 |+| 0x8136d69018703521 |+| 0x8cc2429726f30145 |+| 0x984dae9e35bf4efd |+| 0xa3d91aa544d51e49 |+| 0xaf6486ac54346f29 |+| 0xbaeff2b363dd419d |+| 0xc67b5eba73cf95a5 |+| 0xd206cac1840b6b41 |+| 0xdd9236c89490c271 |+| 0xe91da2cfa55f9b35 |+| 0xf4a90ed6b677f58d |+| 0x100347addc7d9d179 |+| 0x10bbfe6e4d9852ef9 |+| 0x1174b52ebeb7a0e0d |+| done
private theorem cost_9_0 : Band 9 23 9 0 :=
  0xfab3449f975b978 |+| 0xfa6c42ed65d4113 |+| 0xfa25413b347b962 |+| 0xf9de3f890352265 |+| 0xf9973dd6d257c1c |+| 0xf9503c24a18c687 |+| 0xf9093a7270f01a6 |+| 0xf8c238c04082d79 |+| 0xf87b370e1044a00 |+| 0xf834355be03573b |+| 0xf7ed33a9b05552a |+| 0xf7a631f780a43cd |+| 0xf75f30455122324 |+| 0xf7182e9321cf32f |+| done
private theorem cost_9_1 : Band 8 23 9 1 :=
  0x23733820e46c24eb |+| 0x236ec7ad35b9060d |+| 0x280029eb49a1d3d5 |+| 0x2c918c295d8d9251 |+| 0x3122ee67717c4181 |+| 0x35b450a5856de165 |+| 0x3a45b2e3996271fd |+| 0x3ed71521ad59f349 |+| 0x4368775fc1546549 |+| 0x47f9d99dd551c7fd |+| 0x4c8b3bdbe9521b65 |+| 0x511c9e19fd555f81 |+| 0x55ae0058115b9451 |+| 0x5a3f62962564b9d5 |+| 0x5ed0c4d43970d00d |+| done
private theorem cost_9_2 : Band 7 23 9 2 :=
  0x3abfd4f1982d35db |+| 0x3abb647de9789ea3 |+| 0x3ab6f40a3ac57fc5 |+| 0x44a88a43dd4193ad |+| 0x4e9a207d7fcc5b19 |+| 0x588bb6b72265d609 |+| 0x627d4cf0c50e047d |+| 0x6c6ee32a67c4e675 |+| 0x766079640a8a7bf1 |+| 0x80520f9dad5ec4f1 |+| 0x8a43a5d75041c175 |+| 0x94353c10f333717d |+| 0x9e26d24a9633d509 |+| 0xa81868843942ec19 |+| 0xb209febddc60b6ad |+| 0xbbfb94f77f8d34c5 |+| done
private theorem cost_9_3 : Band 6 23 9 3 :=
  0x49d1dd44ffc49450 |+| 0x49cd6ce815ce0a3e |+| 0x49c8fc8b2bd8f886 |+| 0x49c48c2e41e55f28 |+| 0x5730a04de07a07b6 |+| 0x649cb46d7f34e968 |+| 0x7208c88d1e16043e |+| 0x7f74dcacbd1d5838 |+| 0x8ce0f0cc5c4ae556 |+| 0x9a4d04ebfb9eab98 |+| 0xa7b9190b9b18aafe |+| 0xb5252d2b3ab8e388 |+| 0xc291414ada7f5536 |+| 0xcffd556a7a6c0008 |+| 0xdd69698a1a7ee3fe |+| 0xead57da9bab80118 |+| 0xf84191c95b175756 |+| done
private theorem cost_9_4 : Band 5 23 9 4 :=
  0x50ab210b6d702429 |+| 0x50a6b0c54837a73d |+| 0x50a2407f2300a2ab |+| 0x509dd038fdcb1673 |+| 0x50995ff2d8970295 |+| 0x5f9a3ac500ffcf8d |+| 0x6e9b159729b21e19 |+| 0x7d9bf06952adee39 |+| 0x8c9ccb3b7bf33fed |+| 0x9b9da60da5821335 |+| 0xaa9e80dfcf5a6811 |+| 0xb99f5bb1f97c3e81 |+| 0xc8a0368423e79685 |+| 0xd7a111564e9c701d |+| 0xe6a1ec28799acb49 |+| 0xf5a2c6faa4e2a809 |+| 0x104a3a1ccd074065d |+| 0x113a47c9efc4ee645 |+| done
private theorem cost_10_0 : Band 10 16 10 0 :=
  0xf8fcbe57e6dd597 |+| 0xf8b5d0e2d2931de |+| 0xf86ee36dbe77ed9 |+| 0xf827f5f8aa8bc88 |+| 0xf7e1088396ceaeb |+| 0xf79a1b0e8340a02 |+| done
private theorem cost_10_1 : Band 9 16 10 1 :=
  0x28ade448845df835 |+| 0x28a9750e88e9dbf1 |+| 0x2ddcc09674ec1975 |+| 0x33100c1e60f147ad |+| 0x384357a64cf96699 |+| 0x3d76a32e39047639 |+| 0x42a9eeb62512768d |+| done
private theorem cost_10_2 : Band 8 16 10 2 :=
  0x47406bd3da2d8d5b |+| 0x473bfc99deb7f8bd |+| 0x47378d5fe343dc79 |+| 0x52bde8e248e7bb9d |+| 0x5e444464ae9a4e45 |+| 0x69ca9fe7145b9471 |+| 0x7550fb697a2b8e21 |+| 0x80d756ebe00a3b55 |+| done
private theorem cost_10_3 : Band 7 16 10 3 :=
  0x5ca75a16be0afff4 |+| 0x5ca2eadcc293f2fc |+| 0x5c9e7ba2c71e5e5e |+| 0x5c9a0c68cbaa421a |+| 0x6c8dc20a485c1c74 |+| 0x7c8177abc5342ff2 |+| 0x8c752d4d42327c94 |+| 0x9c68e2eebf57025a |+| 0xac5c98903ca1c144 |+| done
private theorem cost_10_4 : Band 6 16 10 4 :=
  0x68e0d212ecbdf0c5 |+| 0x68dc62efb604f0f3 |+| 0x68d7f3cc7f4d697b |+| 0x68d384a948975a5d |+| 0x68cf158611e2c399 |+| 0x7b4a6e7aecc43efd |+| 0x8dc5c76fc7ef3bf5 |+| 0xa0412064a363ba81 |+| 0xb2bc79597f21baa1 |+| 0xc537d24e5b293c55 |+| done
private theorem cost_10_5 : Band 5 16 10 5 :=
  0x6c07f302f4859e72 |+| 0x6c0383f6828aabc6 |+| 0x6bff14ea10913174 |+| 0x6bfaa5dd9e992f7c |+| 0x6bf636d12ca2a5de |+| 0x6bf1c7c4baad949a |+| 0x7f141b786a58e284 |+| 0x92366f2c1a7cbd42 |+| 0xa558c2dfcb1924d4 |+| 0xb87b16937c2e193a |+| 0xcb9d6a472dbb9a74 |+| done
private theorem cost_11_0 : Band 11 7 11 0 := fun i hl hu => by omega
private theorem cost_11_1 : Band 10 7 11 1 := fun i hl hu => by omega
private theorem cost_11_2 : Band 9 7 11 2 := fun i hl hu => by omega
private theorem cost_11_3 : Band 8 7 11 3 := fun i hl hu => by omega
private theorem cost_11_4 : Band 7 7 11 4 := fun i hl hu => by omega
private theorem cost_11_5 : Band 6 7 11 5 :=
  0x8cff2d63cd6ebd4e |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 11) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 20125270533056630285 := by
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
  · exact cost_11_0 b (by omega) hb
  · exact cost_11_1 b (by omega) hb
  · exact cost_11_2 b (by omega) hb
  · exact cost_11_3 b (by omega) hb
  · exact cost_11_4 b (by omega) hb
  · exact cost_11_5 b (by omega) hb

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
