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
    (hv : 48535 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨29, 0, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 460910827555) (cofactor_zero 29) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨28, 1, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 454347390070) (cofactor_index 28 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨26, 2, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 460627039589) (cofactor_index 26 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨24, 3, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 462736149859) (cofactor_index 24 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨22, 4, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 458465291095) (cofactor_index 22 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨19, 5, 0⟩ < donorMargin := by
  refine excluded (n := 329) (v := 457049817070) (cofactor_index 19 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨13, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 464115792450) (cofactor_index 13 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨5, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 461373972570) (cofactor_index 5 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 29
  | 1 => 28
  | 2 => 26
  | 3 => 24
  | 4 => 22
  | 5 => 19
  | 6 => 13
  | _ => 5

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

private theorem low_eq : lowFee small = 49048638729963333 := by decide +kernel

private def fee (r n : ℕ) := 82540 * r + 48533 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49048638729963333

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82540 := rfl
  have hgap : gap A = 48533 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 4189133312976268510

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 4189133312976268510)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 29 0 0 :=
  0x3135b7fe6b60468 |+| 0x311062d370b5f49 |+| 0x30eb0da87623554 |+| 0x30c5b99799213b2 |+| 0x30a06586bc4e864 |+| 0x307b1175dfab36a |+| 0x3055bd6503374c4 |+| 0x3030695426f2c72 |+| 0x300b15434adda74 |+| 0x2fe5c1326ef7eca |+| 0x2fc06d219341974 |+| 0x2f9b1910b7baa72 |+| 0x2f75c4ffdc631c4 |+| 0x2f5070ef013af6a |+| 0x2f2b1cde2642364 |+| 0x2f05c8cd4b78db2 |+| 0x2ee074bc70dee54 |+| 0x2ebb20ab967454a |+| 0x2e95cc9abc39294 |+| 0x2e707889e22d632 |+| 0x2e4b24790851024 |+| 0x2e25d0682ea406a |+| 0x2e007c575526704 |+| 0x2ddb28467bd83f2 |+| 0x2db5d435a2b9734 |+| 0x2d908024c9ca0ca |+| 0x2d6b2c13f10a0b4 |+| 0x2d45d80318796f2 |+| 0x2d2083f24018384 |+| done
private theorem cost_1_0 : Band 1 28 1 0 :=
  0x305dac908b83f85 |+| 0x30385fe5db4d318 |+| 0x3013145548a6efe |+| 0x2fedc8c4b630138 |+| 0x2fc87d3423e89c6 |+| 0x2fa331a391d08a8 |+| 0x2f7de612ffe7dde |+| 0x2f589a826e2e968 |+| 0x2f334ef1dca4b46 |+| 0x2f0e03614b4a378 |+| 0x2ee8b7d0ba1f1fe |+| 0x2ec36c4029236d8 |+| 0x2e9e20af9857206 |+| 0x2e78d51f07ba388 |+| 0x2e53898e774cb5e |+| 0x2e2e3dfde70e988 |+| 0x2e08f26d56ffe06 |+| 0x2de3a6dcc7208d8 |+| 0x2dbe5b4c37709fe |+| 0x2d990fbba7f0178 |+| 0x2d73c42b189ef46 |+| 0x2d4e789a897d368 |+| 0x2d292d09fa8adde |+| 0x2d03e1796bc7ea8 |+| 0x2cde95e8dd345c6 |+| 0x2cb94a584ed0338 |+| 0x2c93fec7c09b6fe |+| done
private theorem cost_2_0 : Band 2 26 2 0 :=
  0x2f8510c610a05d8 |+| 0x2f5fcecfe4de2ba |+| 0x2f3a8cd9b94b5f0 |+| 0x2f154ae38de7f7a |+| 0x2ef008ed62b3f58 |+| 0x2ecac6f737af58a |+| 0x2ea585010cda210 |+| 0x2e80430ae2344ea |+| 0x2e5b0114b7bde18 |+| 0x2e35bf1e8d76d9a |+| 0x2e107d28635f370 |+| 0x2deb3b323976f9a |+| 0x2dc5f93c0fbe218 |+| 0x2da0b745e634aea |+| 0x2d7b754fbcdaa10 |+| 0x2d56335993aff8a |+| 0x2d30f1636ab4b58 |+| 0x2d0baf6d41e8d7a |+| 0x2ce66d77194c5f0 |+| 0x2cc12b80f0df4ba |+| 0x2c9be98ac8a19d8 |+| 0x2c76a794a09354a |+| 0x2c51659e78b4710 |+| 0x2c2c23a85104f2a |+| done
private theorem cost_2_1 : Band 1 26 2 1 :=
  0x31c7befd34847c7 |+| 0x31a27d0707b9fca |+| 0x3452a92f79c0185 |+| 0x3702d557ebf5994 |+| 0x39b301805e5a7f7 |+| 0x3c632da8d0eecae |+| 0x3f1359d143b27b9 |+| 0x41c385f9b6a5918 |+| 0x4473b22229c80cb |+| 0x4723de4a9d19ed2 |+| 0x49d40a73109b32d |+| 0x4c84369b844bddc |+| 0x4f3462c3f82bedf |+| 0x51e48eec6c3b636 |+| 0x5494bb14e07a3e1 |+| 0x5744e73d54e87e0 |+| 0x59f51365c986233 |+| 0x5ca53f8e3e532da |+| 0x5f556bb6b34f9d5 |+| 0x620597df287b724 |+| 0x64b5c4079dd6ac7 |+| 0x6765f03013614be |+| 0x6a161c58891b509 |+| 0x6cc64880ff04ba8 |+| 0x6f7674a9751d89b |+| done
private theorem cost_3_0 : Band 3 24 3 0 :=
  0x2ead3419c9ff8c6 |+| 0x2e87fb451dff14c |+| 0x2e62c270722e026 |+| 0x2e3d899bc68c554 |+| 0x2e1850c71b1a0d6 |+| 0x2df317f26fd72ac |+| 0x2dcddf1dc4c3ad6 |+| 0x2da8a64919df954 |+| 0x2d836d746f2ae26 |+| 0x2d5e349fc4a594c |+| 0x2d38fbcb1a4fac6 |+| 0x2d13c2f67029294 |+| 0x2cee8a21c6320b6 |+| 0x2cc9514d1c6a52c |+| 0x2ca4187872d1ff6 |+| 0x2c7edfa3c969114 |+| 0x2c59a6cf202f886 |+| 0x2c346dfa772564c |+| 0x2c0f3525ce4aa66 |+| 0x2be9fc51259f4d4 |+| 0x2bc4c37c7d23596 |+| done
private theorem cost_3_1 : Band 2 24 3 1 :=
  0x3f1b0a2c6a5a118 |+| 0x3ef5d0b688031cd |+| 0x4b68ac75d6685bc |+| 0x57db883524fcfff |+| 0x644e63f473c1096 |+| 0x70c13fb3c2b4781 |+| 0x7d341b7311d74c0 |+| 0x89a6f7326129853 |+| 0x9619d2f1b0ab23a |+| 0xa28caeb1005c275 |+| 0xaeff8a70503c904 |+| 0xbb72662fa04c5e7 |+| 0xc7e541eef08b91e |+| 0xd4581dae40fa2a9 |+| 0xe0caf96d9198288 |+| 0xed3dd52ce2658bb |+| 0xf9b0b0ec3362542 |+| 0x106238cab848e81d |+| 0x11296686ad5ea14c |+| 0x11f09442a27750cf |+| 0x12b7c1fe9792f6a6 |+| 0x137eefba8cb192d1 |+| done
private theorem cost_4_0 : Band 4 22 4 0 :=
  0x2dd500af50d5aec |+| 0x2dafd216411f28a |+| 0x2d8aa37d319807c |+| 0x2d6574e422404c2 |+| 0x2d40464b1317f5c |+| 0x2d1b17b2041f04a |+| 0x2cf5e918f55578c |+| 0x2cd0ba7fe6bb522 |+| 0x2cab8be6d85090c |+| 0x2c865d4dca1534a |+| 0x2c612eb4bc093dc |+| 0x2c3c001bae2cac2 |+| 0x2c16d182a07f7fc |+| 0x2bf1a2e99301b8a |+| 0x2bcc745085b356c |+| 0x2ba745b778945a2 |+| 0x2b82171e6ba4c2c |+| 0x2b5ce8855ee490a |+| done
private theorem cost_4_1 : Band 3 22 4 1 :=
  0x56d1a031f6565e1 |+| 0x56ac70567afb2bc |+| 0x6d3296d4f1e8fb3 |+| 0x83b8bd5369062fe |+| 0x9a3ee3d1e052c9d |+| 0xb0c50a5057cec90 |+| 0xc74b30cecf7a2d7 |+| 0xddd1574d4754f72 |+| 0xf4577dcbbf5f261 |+| 0x10adda44a3798ba4 |+| 0x12163cac8b001b3b |+| 0x137e9f147289a126 |+| 0x14e7017c5a161d65 |+| 0x164f63e441a58ff8 |+| 0x17b7c64c2937f8df |+| 0x192028b410cd581a |+| 0x1a888b1bf865ada9 |+| 0x1bf0ed83e000f98c |+| 0x1d594febc79f3bc3 |+| done
private theorem cost_4_2 : Band 2 22 4 2 :=
  0x69c41bbbc09a2b4 |+| 0x699eecfa61af7d9 |+| 0x6979be3902dc828 |+| 0x8a63c012bc912b3 |+| 0xab4dc1ec7732ce2 |+| 0xcc37c3c632c16b5 |+| 0xed21c59fef3d02c |+| 0x10e0bc779aca5947 |+| 0x12ef5c9536afb206 |+| 0x14fdfcb2d2a3da69 |+| 0x170c9cd06ea6d270 |+| 0x191b3cee0ab89a1b |+| 0x1b29dd0ba6d9316a |+| 0x1d387d294308985d |+| 0x1f471d46df46cef4 |+| 0x2155bd647b93d52f |+| 0x23645d8217efab0e |+| 0x2572fd9fb45a5091 |+| 0x27819dbd50d3c5b8 |+| 0x29903ddaed5c0a83 |+| done
private theorem cost_5_0 : Band 5 19 5 0 :=
  0x2ce6a45763b7326 |+| 0x2cc17ff9f04a9dc |+| 0x2c9c5b9c7d0d6e6 |+| 0x2c77373f09ffa44 |+| 0x2c5212e197213f6 |+| 0x2c2cee8424723fc |+| 0x2c07ca26b1f2a56 |+| 0x2be2a5c93fa2704 |+| 0x2bbd816bcd81a06 |+| 0x2b985d0e5b9035c |+| 0x2b7338b0e9ce306 |+| 0x2b4e1453783b904 |+| 0x2b28eff606d8556 |+| 0x2b03cb9895a47fc |+| done
private theorem cost_5_1 : Band 4 19 5 1 :=
  0x789c35380d65e42 |+| 0x78770ddcdc7e3cf |+| 0x99107e005f6c65a |+| 0xb9a9ee23e289f39 |+| 0xda435e4765d6e6c |+| 0xfadcce6ae9533f3 |+| 0x11b763e8e6cfefce |+| 0x13c0faeb1f0da1fd |+| 0x15ca91ed574e4a80 |+| 0x17d428ef8f91e957 |+| 0x19ddbff1c7d87e82 |+| 0x1be756f400220a01 |+| 0x1df0edf6386e8bd4 |+| 0x1ffa84f870be03fb |+| 0x22041bfaa9107276 |+| done
private theorem cost_5_2 : Band 3 19 5 2 :=
  0xb33a90ce637393b |+| 0xb3156a8d4efc712 |+| 0xb2f0444c3a9d013 |+| 0xecb9d5e0f16b472 |+| 0x126836775a926875 |+| 0x1604cf90a61cec1c |+| 0x19a168a9f1b63f67 |+| 0x1d3e01c33d5e6256 |+| 0x20da9adc891554e9 |+| 0x247733f5d4db1720 |+| 0x2813cd0f20afa8fb |+| 0x2bb066286c930a7a |+| 0x2f4cff41b8853b9d |+| 0x32e9985b04863c64 |+| 0x3686317450960ccf |+| 0x3a22ca8d9cb4acde |+| done
private theorem cost_6_0 : Band 6 13 6 0 :=
  0x2c0ebd4739c9118 |+| 0x2be9a32562a66e6 |+| 0x2bc489038bb3308 |+| 0x2b9f6ee1b4ef57e |+| 0x2b7a54bfde5ae48 |+| 0x2b553a9e07f5d66 |+| 0x2b30207c31c02d8 |+| done
private theorem cost_6_1 : Band 5 13 6 1 :=
  0xa479b4037e2afcb |+| 0xa4549642b43f17e |+| 0xcf0151255fb5d11 |+| 0xf9ae0c080b5bef8 |+| 0x1245ac6eab731733 |+| 0x14f0781cd63365c2 |+| 0x179b43cb00f6aaa5 |+| 0x1a460f792bbce5dc |+| done
private theorem cost_6_2 : Band 4 13 6 2 :=
  0x11681cae9accf63a |+| 0x1165cae42ff54037 |+| 0x11637919c51f055e |+| 0x169314e145201a65 |+| 0x1bc2b0a8c52fff10 |+| 0x20f24c70454eb35f |+| 0x2621e837c57c3752 |+| 0x2b5183ff45b88ae9 |+| 0x30811fc6c603ae24 |+| done
private theorem cost_6_3 : Band 3 13 6 3 :=
  0x133d83696a684cb4 |+| 0x133b31b0a1579efb |+| 0x1338dff7d8486c6c |+| 0x13368e3f0f3ab507 |+| 0x190c6899ecd8bf88 |+| 0x1ee242f4ca9d4c4d |+| 0x24b81d4fa8885b56 |+| 0x2a8df7aa8699eca3 |+| 0x3063d20564d20034 |+| 0x3639ac6043309609 |+| done
private theorem cost_7_0 : Band 5 5 7 0 :=
  done
private theorem cost_7_1 : Band 5 5 7 1 :=
  done
private theorem cost_7_2 : Band 5 5 7 2 :=
  done
private theorem cost_7_3 : Band 4 5 7 3 :=
  0x1e6c88e88377aa2f |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 4189133312976268510 := by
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
