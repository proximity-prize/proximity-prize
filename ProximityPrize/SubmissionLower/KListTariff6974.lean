import ProximityPrize.SubmissionLower.KListCompanion6974
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6974KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6974.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48622 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨27, 0, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 0x734e973fe8) (cofactor_zero 27) ?_ (by decide)
  exact emptySum (capRow 27 0)
    +[32,0x229334d180] +[32,0x1c62e6a180] +[32,0x1632987180] +[32,0x10024a4180] +[32,0x9d1fc1fc6] +[32,0x3df7d6798] +[32,0x7200388c] +[7,0x1f59fe]

private theorem cutoff_1 : (gap A + 2) * Gq ⟨25, 1, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x75d3498814) (cofactor_index 25 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 1)
    +[32,0x224d53eb60] +[32,0x1bd7575360] +[32,0x15c0dbeb60] +[32,0x100795b360] +[32,0xaa938ab60] +[32,0x5a4aa9d40] +[32,0x18794a5cc] +[26,0x10b4bc28]

private theorem cutoff_2 : (gap A + 2) * Gq ⟨24, 2, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 0x7319c050a3) (cofactor_index 24 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 24 2)
    +[32,0x21e8cdeae0] +[32,0x1aeed538e0] +[32,0x14ac9186e0] +[32,0xf1962d4e0] +[32,0xa2ca922e0] +[32,0x5ddc470e0] +[32,0x237d9e7e4] +[32,0x39df0f9f] +[4,0x245e0]

private theorem cutoff_3 : (gap A + 2) * Gq ⟨22, 3, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 0x73678c396c) (cofactor_index 22 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 22 3)
    +[32,0x21a038aac0] +[32,0x1a4ea870c0] +[32,0x13fcc4e6c0] +[32,0xe99420cc0] +[32,0xa12d3e2c0] +[32,0x6582e68c0] +[32,0x358059ec0] +[32,0x10ffd88c8] +[28,0xf9eb764]

private theorem cutoff_4 : (gap A + 2) * Gq ⟨19, 4, 0⟩ < donorMargin := by
  refine excluded (n := 329) (v := 0x7577637596) (cofactor_index 19 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 19 4)
    +[32,0x2171b16630] +[32,0x19eaf23a30] +[32,0x1394610e30] +[32,0xe547de230] +[32,0xa11c8b630] +[32,0x6b2c18a30] +[32,0x41de85e30] +[32,0x239bd3230] +[32,0xecc015e2] +[32,0x28d93e51] +[9,0x17bfe3]

private theorem cutoff_5 : (gap A + 2) * Gq ⟨15, 5, 0⟩ < donorMargin := by
  refine excluded (n := 391) (v := 0x75d5c7d24c) (cofactor_index 15 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 15 5)
    +[32,0x215b648670] +[32,0x19b88f3870] +[32,0x13596d1a70] +[32,0xe20b22c70] +[32,0x9f1126e70] +[32,0x6ad41e070] +[32,0x437f48270] +[32,0x273de5470] +[32,0x143b35670] +[32,0x8a278870] +[32,0x29eeea70] +[32,0x5bd7c70] +[7,0x6610c]

private theorem cutoff_6 : (gap A + 2) * Gq ⟨8, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7605e0f2ce) (cofactor_index 8 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 8 6)
    +[32,0x2190527310] +[32,0x1a2c954110] +[32,0x13db880f10] +[32,0xe8c4add10] +[32,0xa2dfdab10] +[32,0x6afc07910] +[32,0x400b34710] +[32,0x20ff61510] +[32,0xcca8e310] +[32,0x25ebb110] +[6,0x2a3e2e]

private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 27
  | 1 => 25
  | 2 => 24
  | 3 => 22
  | 4 => 19
  | 5 => 15
  | _ => 8

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 6 ∧ b < cutoff j := by
  have hj : j ≤ 6 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 7 ≤ j by omega) cutoff_7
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨26213701, 7470907, 3735453⟩ := by
  have ha : a₀ small = 26213701 := rfl
  have hd : D small = 7470907 := rfl
  have he : e small = 3735453 := by
    have hx : t * (small.C - 1) + k - 2 = 3800988 := rfl
    have hy : D small / 2 = 3735453 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_right (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 45247367840308024 := by decide +kernel

private def fee (r n : ℕ) := 82453 * r + 48620 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨26213701, 7470907, 3735453⟩) (componentCap a) + 45247367840308024

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82453 := rfl
  have hgap : gap A = 48620 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3124937140475134224

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3124937140475134224)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 27 0 0 :=
  0x2c7a3128cb1c12d |+| 0x2c575e7ef02b0aa |+| 0x2c348bd51551bff |+| 0x2c11ba450be9778 |+|
  0x2beee8b502b0aa1 |+| 0x2bcc1724f9a757a |+| 0x2ba94594f0cd803 |+| 0x2b867404e82323c |+|
  0x2b63a274dfa8425 |+| 0x2b40d0e4d75cdbe |+| 0x2b1dff54cf40f07 |+| 0x2afb2dc4c754800 |+|
  0x2ad85c34bf978a9 |+| 0x2ab58aa4b80a102 |+| 0x2a92b914b0ac10b |+| 0x2a6fe784a97d8c4 |+|
  0x2a4d15f4a27e82d |+| 0x2a2a44649baef46 |+| 0x2a0772d4950ee0f |+| 0x29e4a1448e9e488 |+|
  0x29c1cfb4885d2b1 |+| 0x299efe24824b88a |+| 0x297c2c947c69613 |+| 0x29595b0476b6b4c |+|
  0x293689747133835 |+| 0x2913b7e46bdfcce |+| 0x28f0e65466bb917 |+| done

private theorem cost_1_0 : Band 1 25 1 0 :=
  0x2ba24769bb1bf77 |+| 0x2b7f7db6a6650a3 |+| 0x2b5cb51d631f1f3 |+| 0x2b39ec842008af3 |+|
  0x2b1723eadd21ba3 |+| 0x2af45b519a6a403 |+| 0x2ad192b857e2413 |+| 0x2aaeca1f1589bd3 |+|
  0x2a8c0185d360b43 |+| 0x2a6938ec9167263 |+| 0x2a4670534f9d133 |+| 0x2a23a7ba0e027b3 |+|
  0x2a00df20cc975e3 |+| 0x29de16878b5bbc3 |+| 0x29bb4dee4a4f953 |+| 0x299885550972e93 |+|
  0x2975bcbbc8c5b83 |+| 0x2952f4228848023 |+| 0x29302b8947f9c73 |+| 0x290d62f007db073 |+|
  0x28ea9a56c7ebc23 |+| 0x28c7d1bd882bf83 |+| 0x28a50924489ba93 |+| 0x2882408b093ad53 |+|
  done

private theorem cost_2_0 : Band 2 24 2 0 :=
  0x2aca819b7c0e98d |+| 0x2aa7c1f8feeb0b4 |+| 0x2a85025681f6f8b |+| 0x2a6242b40532612 |+|
  0x2a3f8311889d449 |+| 0x2a1cc36f0c37a30 |+| 0x29fa03cc90017c7 |+| 0x29d7442a13fad0e |+|
  0x29b484879823a05 |+| 0x2991c4e51c7beac |+| 0x296f0542a103b03 |+| 0x294c45a025baf0a |+|
  0x292985fdaaa1ac1 |+| 0x2906c65b2fb7e28 |+| 0x28e406b8b4fd93f |+| 0x28c147163a72c06 |+|
  0x289e8773c01767d |+| 0x287bc7d145eb8a4 |+| 0x2859082ecbef27b |+| 0x2836488c5222402 |+|
  0x281388e9d884d39 |+| 0x27f0c9475f16e20 |+| done

private theorem cost_2_1 : Band 1 24 2 1 :=
  0x2d20e25ffdb5c30 |+| 0x2cfe21a3af21333 |+| 0x2fb00b47507d292 |+| 0x3261f4eaf2089a1 |+|
  0x3513de8e93c3860 |+| 0x37c5c83235adecf |+| 0x3a77b1d5d7c7cee |+| 0x3d299b797a112bd |+|
  0x3fdb851d1c8a03c |+| 0x428d6ec0bf3256b |+| 0x453f5864620a24a |+| 0x47f1420805116d9 |+|
  0x4aa32baba848318 |+| 0x4d55154f4bae707 |+| 0x5006fef2ef442a6 |+| 0x52b8e89693095f5 |+|
  0x556ad23a36fe0f4 |+| 0x581cbbdddb223a3 |+| 0x5acea5817f75e02 |+| 0x5d808f2523f9011 |+|
  0x603278c8c8ab9d0 |+| 0x62e4626c6d8db3f |+| 0x65964c10129f45e |+| done

private theorem cost_3_0 : Band 3 22 3 0 :=
  0x29f2e0fcf22f4bd |+| 0x29d02af24514499 |+| 0x29ad74e79828c25 |+| 0x298abedceb6cb61 |+|
  0x296808d23ee024d |+| 0x294552c792830e9 |+| 0x29229cbce655735 |+| 0x28ffe6b23a57531 |+|
  0x28dd30a78e88add |+| 0x28ba7a9ce2e9839 |+| 0x2897c4923779d45 |+| 0x28750e878c39a01 |+|
  0x2852587ce128e6d |+| 0x282fa2723647a89 |+| 0x280cec678b95e55 |+| 0x27ea365ce1139d1 |+|
  0x27c7805236c0cfd |+| 0x27a4ca478c9d7d9 |+| 0x2782143ce2a9a65 |+| done

private theorem cost_3_1 : Band 2 22 3 1 :=
  0x3a7079f37ea593f |+| 0x3a4dc22df64b1f1 |+| 0x46bfb9a70206aa1 |+| 0x5331b1200df1b01 |+|
  0x5fa3a8991a0c311 |+| 0x6c15a01226562d1 |+| 0x7887978b32cfa41 |+| 0x84f98f043f78961 |+|
  0x916b867d4c51031 |+| 0x9ddd7df65958eb1 |+| 0xaa4f756f66904e1 |+| 0xb6c16ce873f72c1 |+|
  0xc3336461818d851 |+| 0xcfa55bda8f53591 |+| 0xdc1753539d48a81 |+| 0xe8894accab6d721 |+|
  0xf4fb4245b9c1b71 |+| 0x1016d39bec845771 |+| 0x10ddf3137d6f8b21 |+| 0x11a5128b0e5db681 |+|
  done

private theorem cost_4_0 : Band 4 19 4 0 :=
  0x291b64f043112bf |+| 0x28f8b87d65feb50 |+| 0x28d60c0a891bb91 |+| 0x28b35f97ac68382 |+|
  0x2890b324cfe4323 |+| 0x286e06b1f38fa74 |+| 0x284b5a3f176a975 |+| 0x2828adcc3b75026 |+|
  0x280601595faee87 |+| 0x27e354e68418498 |+| 0x27c0a873a8b1259 |+| 0x279dfc00cd797ca |+|
  0x277b4f8df2714eb |+| 0x2758a31b17989bc |+| 0x2735f6a83cef63d |+| done

private theorem cost_4_1 : Band 3 19 4 1 :=
  0x522142f3566fb0c |+| 0x51fe9424944f56d |+| 0x68811dc17b4b816 |+| 0x7f03a75e627726f |+|
  0x958630fb49d2478 |+| 0xac08ba98315ce31 |+| 0xc28b44351916f9a |+| 0xd90dcdd201008b3 |+|
  0xef90576ee91997c |+| 0x10612e10bd1621f5 |+| 0x11c956aa8b9da21e |+| 0x13317f445a2819f7 |+|
  0x1499a7de28b58980 |+| 0x1601d077f745f0b9 |+| 0x1769f911c5d94fa2 |+| 0x18d221ab946fa63b |+|
  done

private theorem cost_4_2 : Band 2 19 4 2 :=
  0x6522f1a072ad9c1 |+| 0x650042d1b07584a |+| 0x64dd9402ee552ab |+| 0x85c12a29d1896c8 |+|
  0xa6a4c050b5ab155 |+| 0xc78856779aba252 |+| 0xe86bec9e80b69bf |+| 0x1094f82c567a079c |+|
  0x12a3318ec4f77be9 |+| 0x14b16af13383c6a6 |+| 0x16bfa453a21ee7d3 |+| 0x18cdddb610c8df70 |+|
  0x1adc17187f81ad7d |+| 0x1cea507aee4951fa |+| 0x1ef889dd5d1fcce7 |+| 0x2106c33fcc051e44 |+|
  0x2314fca23af94611 |+| done

private theorem cost_5_0 : Band 5 15 5 0 :=
  0x28440d723f32ad4 |+| 0x28216a973228c1a |+| 0x27fec7bc254e510 |+| 0x27dc24e118a35b6 |+|
  0x27b982060c27e0c |+| 0x2796df2affdbe12 |+| 0x27743c4ff3bf5c8 |+| 0x27519974e7d252e |+|
  0x272ef699dc14c44 |+| 0x270c53bed086b0a |+| done

private theorem cost_5_1 : Band 4 15 5 1 :=
  0x73e2b90de4b1830 |+| 0x73c01335e8cb440 |+| 0x94532ef6ab080e2 |+| 0xb4e64ab76d74534 |+|
  0xd57966783010136 |+| 0xf60c8238f2db4e8 |+| 0x1169f9df9b5d604a |+| 0x13732b9ba790035c |+|
  0x157c5d57b3c59e1e |+| 0x17858f13bffe3090 |+| 0x198ec0cfcc39bab2 |+| done

private theorem cost_5_2 : Band 3 15 5 2 :=
  0xae857674733f05e |+| 0xae62d09c7741096 |+| 0xae402ac47b5aca6 |+| 0xe7fc9af1d39ea80 |+|
  0x121b90b1f2ccfeca |+| 0x15b757b4c86ee984 |+| 0x19531eb79e1faaae |+| 0x1ceee5ba73df4248 |+|
  0x208aacbd49adb052 |+| 0x242673c01f8af4cc |+| 0x27c23ac2f5770fb6 |+| 0x2b5e01c5cb720110 |+|
  done

private theorem cost_6_0 : Band 6 8 6 0 :=
  0x276cda8616155bb |+| 0x274a4142d913fb6 |+| done

private theorem cost_6_1 : Band 5 8 6 1 :=
  0x9fb4dc4658ec96a |+| 0x9f923f652340729 |+| 0xca35ed49c0bddc4 |+| done

private theorem cost_6_2 : Band 4 8 6 2 :=
  0x111b27d34463bccd |+| 0x1118fe0531077eb4 |+| 0x1116d4371dacbc73 |+| 0x1645311f419004b2 |+|
  done

private theorem cost_6_3 : Band 3 8 6 3 :=
  0x12f154f899319250 |+| 0x12ef2b2a85d3d85f |+| 0x12ed015c72779a46 |+| 0x12ead78e5f1cd805 |+|
  0x18bf461c90649454 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3124937140475134224 := by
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

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6974.ProfileList
end Z6974KListTariff
