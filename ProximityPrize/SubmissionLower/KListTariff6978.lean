import ProximityPrize.SubmissionLower.KListCompanion6978
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6978KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6978.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48515 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨30, 0, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 445462809610) (cofactor_zero 30) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨28, 1, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 454347390070) (cofactor_index 28 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨27, 2, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 445397014980) (cofactor_index 27 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨25, 3, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 447760776084) (cofactor_index 25 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨23, 4, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 444565280874) (cofactor_index 23 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨19, 5, 0⟩ < donorMargin := by
  refine excluded (n := 329) (v := 457049817070) (cofactor_index 19 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨14, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 455557997094) (cofactor_index 14 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨6, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 455086629200) (cofactor_index 6 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 30
  | 1 => 28
  | 2 => 27
  | 3 => 25
  | 4 => 23
  | 5 => 19
  | 6 => 14
  | _ => 6

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 7 ∧ b < cutoff j := by
  have hj : j ≤ 7 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 8 ≤ j by omega) cutoff_8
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨27262249, 7995181, 3538851⟩ := by
  have ha : a₀ small = 27262249 := rfl
  have hd : D small = 7995181 := rfl
  have he : e small = 3538851 := by
    have hx : t * (small.C - 1) + k - 2 = 3538851 := rfl
    have hy : D small / 2 = 3997590 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 49060523325528033 := by decide +kernel

private def fee (r n : ℕ) := 82560 * r + 48513 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49060523325528033

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82560 := rfl
  have hgap : gap A = 48513 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 4328874566443871478

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 4328874566443871478)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 30 0 0 :=
  0x3138c56ef8a4448 |+| 0x31136df3281a4f5 |+| 0x30ee167757a80a4 |+| 0x30c8c015b6462da |+| 0x30a369b41513b14 |+| 0x307e13527410952 |+| 0x3058bcf0d33cd94 |+| 0x3033668f32987da |+| 0x300e102d9223824 |+| 0x2fe8b9cbf1dde72 |+| 0x2fc3636a51c7ac4 |+| 0x2f9e0d08b1e0d1a |+| 0x2f78b6a71229574 |+| 0x2f53604572a13d2 |+| 0x2f2e09e3d348834 |+| 0x2f08b382341f29a |+| 0x2ee35d209525304 |+| 0x2ebe06bef65a972 |+| 0x2e98b05d57bf5e4 |+| 0x2e7359fbb95385a |+| 0x2e4e039a1b170d4 |+| 0x2e28ad387d09f52 |+| 0x2e0356d6df2c3d4 |+| 0x2dde0075417de5a |+| 0x2db8aa13a3feee4 |+| 0x2d9353b206af572 |+| 0x2d6dfd50698f204 |+| 0x2d48a6eecc9e49a |+| 0x2d23508d2fdcd34 |+| 0x2cfdfa2b934abd2 |+| done
private theorem cost_1_0 : Band 1 28 1 0 :=
  0x3060ac9a592ed75 |+| 0x303b5d9f5a17824 |+| 0x30160fbe8a1095a |+| 0x2ff0c1ddba39094 |+| 0x2fcb73fcea90dd2 |+| 0x2fa6261c1b18114 |+| 0x2f80d83b4bcea5a |+| 0x2f5b8a5a7cb49a4 |+| 0x2f363c79adc9ef2 |+| 0x2f10ee98df0ea44 |+| 0x2eeba0b81082b9a |+| 0x2ec652d742262f4 |+| 0x2ea104f673f9052 |+| 0x2e7bb715a5fb3b4 |+| 0x2e566934d82cd1a |+| 0x2e311b540a8dc84 |+| 0x2e0bcd733d1e1f2 |+| 0x2de67f926fddd64 |+| 0x2dc131b1a2cceda |+| 0x2d9be3d0d5eb654 |+| 0x2d7695f009393d2 |+| 0x2d51480f3cb6754 |+| 0x2d2bfa2e70630da |+| 0x2d06ac4da43f064 |+| 0x2ce15e6cd84a5f2 |+| 0x2cbc108c0c85184 |+| 0x2c96c2ab40ef31a |+| done
private theorem cost_2_0 : Band 2 27 2 0 :=
  0x2f8803602a42024 |+| 0x2f62bf1a599e1da |+| 0x2f3d7ad48929994 |+| 0x2f18368eb8e4752 |+| 0x2ef2f248e8ceb14 |+| 0x2ecdae0318e84da |+| 0x2ea869bd49314a4 |+| 0x2e83257779a9a72 |+| 0x2e5de131aa51644 |+| 0x2e389cebdb2881a |+| 0x2e1358a60c2eff4 |+| 0x2dee14603d64dd2 |+| 0x2dc8d01a6eca1b4 |+| 0x2da38bd4a05eb9a |+| 0x2d7e478ed222b84 |+| 0x2d5903490416172 |+| 0x2d33bf033638d64 |+| 0x2d0e7abd688af5a |+| 0x2ce936779b0c754 |+| 0x2cc3f231cdbd552 |+| 0x2c9eadec009d954 |+| 0x2c7969a633ad35a |+| 0x2c54256066ec364 |+| 0x2c2ee11a9a5a972 |+| 0x2c099cd4cdf8584 |+| done
private theorem cost_2_1 : Band 1 27 2 1 :=
  0x31cad57ca50e577 |+| 0x31a59136d362226 |+| 0x3455e80f53068dd |+| 0x37063ee7d2da598 |+| 0x39b695c052dd857 |+| 0x3c66ec98d31011a |+| 0x3f1743715371fe1 |+| 0x41c79a49d4034ac |+| 0x4477f12254c3f7b |+| 0x472847fad5b404e |+| 0x49d89ed356d3725 |+| 0x4c88f5abd822400 |+| 0x4f394c8459a06df |+| 0x51e9a35cdb4dfc2 |+| 0x5499fa355d2aea9 |+| 0x574a510ddf37394 |+| 0x59faa7e66172e83 |+| 0x5caafebee3ddf76 |+| 0x5f5b5597667866d |+| 0x620bac6fe942368 |+| 0x64bc03486c3b667 |+| 0x676c5a20ef63f6a |+| 0x6a1cb0f972bbe71 |+| 0x6ccd07d1f64337c |+| 0x6f7d5eaa79f9e8b |+| 0x722db582fddff9e |+| done
private theorem cost_3_0 : Band 3 25 3 0 :=
  0x2eb019500a8305a |+| 0x2e8ade2c4a9fe14 |+| 0x2e65a3088aec1d2 |+| 0x2e4067e4cb67b94 |+| 0x2e1b2cc10c12b5a |+| 0x2df5f19d4ced124 |+| 0x2dd0b6798df6cf2 |+| 0x2dab7b55cf2fec4 |+| 0x2d864032109869a |+| 0x2d61050e5230474 |+| 0x2d3bc9ea93f7852 |+| 0x2d168ec6d5ee234 |+| 0x2cf153a3181421a |+| 0x2ccc187f5a69804 |+| 0x2ca6dd5b9cee3f2 |+| 0x2c81a237dfa25e4 |+| 0x2c5c67142285dda |+| 0x2c372bf06598bd4 |+| 0x2c11f0cca8dafd2 |+| 0x2becb5a8ec4c9d4 |+| 0x2bc77a852fed9da |+| 0x2ba23f6173bdfe4 |+| done
private theorem cost_3_1 : Band 2 25 3 1 :=
  0x3f1ef446924592c |+| 0x3ef9b881920bfdd |+| 0x4b6d59ef9a10098 |+| 0x57e0fb5da243757 |+| 0x64549ccbaaa641a |+| 0x70c83e39b3386e1 |+| 0x7d3bdfa7bbf9fac |+| 0x89af8115c4eae7b |+| 0x96232283ce0b34e |+| 0xa296c3f1d75ae25 |+| 0xaf0a655fe0d9f00 |+| 0xbb7e06cdea885df |+| 0xc7f1a83bf4662c2 |+| 0xd46549a9fe735a9 |+| 0xe0d8eb1808afe94 |+| 0xed4c8c86131bd83 |+| 0xf9c02df41db7276 |+| 0x10633cf622881d6d |+| 0x112a770d0337be68 |+| 0x11f1b123e3ea5567 |+| 0x12b8eb3ac49fe26a |+| 0x13802551a5586571 |+| 0x14475f688613de7c |+| done
private theorem cost_4_0 : Band 4 23 4 0 :=
  0x2dd7d87c56c4a14 |+| 0x2db2a794d5aa552 |+| 0x2d8d76ad54bf694 |+| 0x2d6845c5d403dda |+| 0x2d4314de5377b24 |+| 0x2d1de3f6d31ae72 |+| 0x2cf8b30f52ed7c4 |+| 0x2cd38227d2ef71a |+| 0x2cae51405320c74 |+| 0x2c892058d3817d2 |+| 0x2c63ef715411934 |+| 0x2c3ebe89d4d109a |+| 0x2c198da255bfe04 |+| 0x2bf45cbad6de172 |+| 0x2bcf2bd3582bae4 |+| 0x2ba9faebd9a8a5a |+| 0x2b84ca045b54fd4 |+| 0x2b5f991cdd30b52 |+| 0x2b3a68355f3bcd4 |+| done
private theorem cost_4_1 : Band 3 23 4 1 :=
  0x56d702dbe834e65 |+| 0x56b1d0b1e776098 |+| 0x6d395cddc6830d7 |+| 0x83c0e909a5bf71a |+| 0x9a487535852b361 |+| 0xb0d0016164c65ac |+| 0xc7578d8d4490dfb |+| 0xdddf19b9248ac4e |+| 0xf466a5e504b40a5 |+| 0x10aee3210e50cb00 |+| 0x12175be3cc594b5f |+| 0x137fd4a68a64c1c2 |+| 0x14e84d6948732e29 |+| 0x1650c62c06849094 |+| 0x17b93eeec498e903 |+| 0x1921b7b182b03776 |+| 0x1a8a307440ca7bed |+| 0x1bf2a936fee7b668 |+| 0x1d5b21f9bd07e6e7 |+| 0x1ec39abc7b2b0d6a |+| done
private theorem cost_4_2 : Band 2 23 4 2 :=
  0x69caab467765ce4 |+| 0x69a57a36a497595 |+| 0x69804926d1e0948 |+| 0x8a6c55abfd35d37 |+| 0xab5862312977f3a |+| 0xcc446eb656a6f51 |+| 0xed307b3b84c2d7c |+| 0x10e1c87c0b3cb9bb |+| 0x12f089445e3c140e |+| 0x14ff4a0cb14a3c75 |+| 0x170e0ad5046732f0 |+| 0x191ccb9d5792f77f |+| 0x1b2b8c65aacd8a22 |+| 0x1d3a4d2dfe16ead9 |+| 0x1f490df6516f19a4 |+| 0x2157cebea4d61683 |+| 0x23668f86f84be176 |+| 0x2575504f4bd07a7d |+| 0x278411179f63e198 |+| 0x2992d1dff30616c7 |+| 0x2ba192a846b71a0a |+| done
private theorem cost_5_0 : Band 5 19 5 0 :=
  0x2ce96d5b4a061d2 |+| 0x2cc446b007b4a94 |+| 0x2c9f2004c59295a |+| 0x2c79f959839fe24 |+| 0x2c54d2ae41dc8f2 |+| 0x2c2fac0300489c4 |+| 0x2c0a8557bee409a |+| 0x2be55eac7daed74 |+| 0x2bc038013ca9052 |+| 0x2b9b1155fbd2934 |+| 0x2b75eaaabb2b81a |+| 0x2b50c3ff7ab3d04 |+| 0x2b2b9d543a6b7f2 |+| 0x2b0676a8fa528e4 |+| done
private theorem cost_5_1 : Band 4 19 5 1 :=
  0x78a3b07ba624122 |+| 0x787e86d276d7d57 |+| 0x9919fca1fee5b9a |+| 0xb9b572718722fe1 |+| 0xda50e8410f8fa2c |+| 0xfaec5e10982ba7b |+| 0x11b87d3e020f70ce |+| 0x13c2349afa9f1d25 |+| 0x15cbebf7f331bf80 |+| 0x17d5a354ebc757df |+| 0x19df5ab1e45fe642 |+| 0x1be9120edcfb6aa9 |+| 0x1df2c96bd599e514 |+| 0x1ffc80c8ce3b5583 |+| 0x22063825c6dfbbf6 |+| done
private theorem cost_5_2 : Band 3 19 5 2 :=
  0xb345aeec2ea30cf |+| 0xb320865d2d47382 |+| 0xb2fb5dce2c03137 |+| 0xecc8850a0874d3a |+| 0x12695ac45e5d3751 |+| 0x16062d381c41ef7c |+| 0x19a2ffabda3575bb |+| 0x1d3fd21f9837ca0e |+| 0x20dca4935648ec75 |+| 0x247977071468dcf0 |+| 0x2816497ad2979b7f |+| 0x2bb31bee90d52822 |+| 0x2f4fee624f2182d9 |+| 0x32ecc0d60d7caba4 |+| 0x36899349cbe6a283 |+| 0x3a2665bd8a5f6776 |+| done
private theorem cost_6_0 : Band 6 14 6 0 :=
  0x2c1178e6a1fb314 |+| 0x2bec5c779e7295a |+| 0x2bc740089b195a4 |+| 0x2ba2239997ef7f2 |+| 0x2b7d072a94f5044 |+| 0x2b57eabb9229e9a |+| 0x2b32ce4c8f8e2f4 |+| 0x2b0db1dd8d21d52 |+| done
private theorem cost_6_1 : Band 5 14 6 1 :=
  0xa483e7d96853f63 |+| 0xa45ec7cb388271a |+| 0xcf0e285897994e1 |+| 0xf9bd88e5f6df8ac |+| 0x1246ce973565527b |+| 0x14f1c4a00b5fa24e |+| 0x179cbaa8e15ce825 |+| 0x1a47b0b1b75d2400 |+| 0x1cf2a6ba8d6055df |+| done
private theorem cost_6_2 : Band 4 14 6 2 :=
  0x11693118c97f684e |+| 0x1166df2989615683 |+| 0x11648d3a4944bfba |+| 0x16947b5bf7083951 |+| 0x1bc4697da4da80fc |+| 0x20f4579f52bb96bb |+| 0x262445c100ab7a8e |+| 0x2b5433e2aeaa2c75 |+| 0x308422045cb7ac70 |+| 0x35b410260ad3fa7f |+| done
private theorem cost_6_3 : Band 3 14 6 3 :=
  0x133eb4f19aa18b10 |+| 0x133c6313fd627fc3 |+| 0x133a11366024ef78 |+| 0x1337bf58c2e8da2f |+| 0x190df65dbca146d4 |+| 0x1ee42d62b68031ad |+| 0x24ba6467b0859aba |+| 0x2a909b6caab181fb |+| 0x3066d271a503e770 |+| 0x363d09769f7ccb19 |+| 0x3c13407b9a1c2cf6 |+| done
private theorem cost_7_0 : Band 6 6 7 0 :=
  done
private theorem cost_7_1 : Band 6 6 7 1 :=
  done
private theorem cost_7_2 : Band 5 6 7 2 :=
  0x19312e3589206b61 |+| done
private theorem cost_7_3 : Band 4 6 7 3 :=
  0x1e6e6c08f4a797af |+| 0x1e6c1ab3647fb664 |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 4328874566443871478 := by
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

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6978.ProfileList
end Z6978KListTariff
