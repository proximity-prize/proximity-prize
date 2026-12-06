import ProximityPrize.SubmissionLower.KListCompanion6973
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6973KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6973.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48632 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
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
    chartCaps = ⟨22543783, 6422359, 3014577⟩ := by
  have ha : a₀ small = 22543783 := rfl
  have hd : D small = 6422359 := rfl
  have he : e small = 3014577 := by
    have hx : t * (small.C - 1) + k - 2 = 3014577 := rfl
    have hy : D small / 2 = 3211179 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 22782098076851982 := by decide +kernel

private def fee (r n : ℕ) := 82443 * r + 48630 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨22543783, 6422359, 3014577⟩) (componentCap a) + 22782098076851982

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82443 := rfl
  have hgap : gap A = 48630 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3065696523612346284

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3065696523612346284)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 27 0 0 :=
  0x1e9c89f1e1044d0 |+| 0x1e7eab820e16ce6 |+| 0x1e60cd123b410e8 |+| 0x1e42efbc311c5f4 |+|
  0x1e25126627272d8 |+| 0x1e0735101d61794 |+| 0x1de957ba13cb428 |+| 0x1dcb7a640a64894 |+|
  0x1dad9d0e012d4d8 |+| 0x1d8fbfb7f8258f4 |+| 0x1d71e261ef4d4e8 |+| 0x1d54050be6a48b4 |+|
  0x1d3627b5de2b458 |+| 0x1d184a5fd5e17d4 |+| 0x1cfa6d09cdc7328 |+| 0x1cdc8fb3c5dc654 |+|
  0x1cbeb25dbe21158 |+| 0x1ca0d507b695434 |+| 0x1c82f7b1af38ee8 |+| 0x1c651a5ba80c174 |+|
  0x1c473d05a10ebd8 |+| 0x1c295faf9a40e14 |+| 0x1c0b825993a2828 |+| 0x1beda5038d33a14 |+|
  0x1bcfc7ad86f43d8 |+| 0x1bb1ea5780e4574 |+| 0x1b940d017b03ee8 |+| done

private theorem cost_1_0 : Band 1 25 1 0 :=
  0x1de85128ed7a351 |+| 0x1dca79f4cd78489 |+| 0x1daca3da76276cb |+| 0x1d8ecdc01f060e5 |+|
  0x1d70f7a5c8142d7 |+| 0x1d53218b7151ca1 |+| 0x1d354b711abee43 |+| 0x1d177556c45b7bd |+|
  0x1cf99f3c6e2790f |+| 0x1cdbc9221823239 |+| 0x1cbdf307c24e33b |+| 0x1ca01ced6ca8c15 |+|
  0x1c8246d31732cc7 |+| 0x1c6470b8c1ec551 |+| 0x1c469a9e6cd55b3 |+| 0x1c28c48417edded |+|
  0x1c0aee69c335dff |+| 0x1bed184f6ead5e9 |+| 0x1bcf42351a545ab |+| 0x1bb16c1ac62ad45 |+|
  0x1b9396007230cb7 |+| 0x1b75bfe61e66401 |+| 0x1b57e9cbcacb323 |+| 0x1b3a13b1775fa1d |+| done

private theorem cost_2_0 : Band 2 24 2 0 :=
  0x1d33fd2bfede375 |+| 0x1d162ec61da3c74 |+| 0x1cf860603c98d4b |+| 0x1cda91fa5bbd5fa |+|
  0x1cbcc3947b11681 |+| 0x1c9ef52e9a94ee0 |+| 0x1c8126c8ba47f17 |+| 0x1c635862da2a726 |+|
  0x1c4589fcfa3c70d |+| 0x1c27bb971a7decc |+| 0x1c09ed313aeee63 |+| 0x1bec1ecb5b8f5d2 |+|
  0x1bce50657c5f519 |+| 0x1bb081ff9d5ec38 |+| 0x1b92b399be8db2f |+| 0x1b74e533dfec1fe |+|
  0x1b5716ce017a0a5 |+| 0x1b3948682337724 |+| 0x1b1b7a02452457b |+| 0x1afdab9c6740baa |+|
  0x1adfdd36898c9b1 |+| 0x1ac20ed0ac07f90 |+| done

private theorem cost_2_1 : Band 1 24 2 1 :=
  0x1f7b8d49bd5642b |+| 0x1f5dbe42d6ad5a7 |+| 0x2214831c06b4f57 |+| 0x24cb47f536ec0df |+|
  0x27820cce6752a3f |+| 0x2a38d1a797e8b77 |+| 0x2cef9680c8ae487 |+| 0x2fa65b59f9a356f |+|
  0x325d20332ac7e2f |+| 0x3513e50c5c1bec7 |+| 0x37caa9e58d9f737 |+| 0x3a816ebebf5277f |+|
  0x3d383397f134f9f |+| 0x3feef8712346f97 |+| 0x42a5bd4a5588767 |+| 0x455c822387f970f |+|
  0x481346fcba99e8f |+| 0x4aca0bd5ed69de7 |+| 0x4d80d0af2069517 |+| 0x50379588539841f |+|
  0x52ee5a6186f6aff |+| 0x55a51f3aba849b7 |+| 0x585be413ee42047 |+| done

private theorem cost_3_0 : Band 3 22 3 0 :=
  0x1c763586c1cf7af |+| 0x1c586f765b91ad5 |+| 0x1c3aa965f5835d3 |+| 0x1c1ce3558fa48a9 |+|
  0x1bff1d4529f5357 |+| 0x1be15734c4755dd |+| 0x1bc391245f2503b |+| 0x1ba5cb13fa04271 |+|
  0x1b8805039512c7f |+| 0x1b6a3ef33050e65 |+| 0x1b4c78e2cbbe823 |+| 0x1b2eb2d2675b9b9 |+|
  0x1b10ecc20328327 |+| 0x1af326b19f2446d |+| 0x1ad560a13b4fd8b |+| 0x1ab79a90d7aae81 |+|
  0x1a99d480743574f |+| 0x1a7c0e7010ef7f5 |+| 0x1a5e485fadd9073 |+| done

private theorem cost_3_1 : Band 2 22 3 1 :=
  0x2cee5c8475a7983 |+| 0x2cd094b941ea421 |+| 0x3947182db682355 |+| 0x45bd9ba22b49a61 |+|
  0x52341f16a040945 |+| 0x5eaaa28b1567001 |+| 0x6b2125ff8abce95 |+| 0x7797a9740042501 |+|
  0x840e2ce875f7345 |+| 0x9084b05cebdb961 |+| 0x9cfb33d161ef755 |+| 0xa971b745d832d21 |+|
  0xb5e83aba4ea5ac5 |+| 0xc25ebe2ec548041 |+| 0xced541a33c19d95 |+| 0xdb4bc517b31b2c1 |+|
  0xe7c2488c2a4bfc5 |+| 0xf438cc00a1ac4a1 |+| 0x100af4f75193c155 |+| 0x10d25d2e990fb5e1 |+| done

private theorem cost_4_0 : Band 4 19 4 0 :=
  0x1bc22138d28353d |+| 0x1ba4637de74228a |+| 0x1b86a5c2fc307af |+| 0x1b68e808114e4ac |+|
  0x1b4b2a4d269b981 |+| 0x1b2d6c923c1862e |+| 0x1b0faed751c4ab3 |+| 0x1af1f11c67a0710 |+|
  0x1ad433617dabb45 |+| 0x1ab675a693e6752 |+| 0x1a98b7ebaa50b37 |+| 0x1a7afa30c0ea6f4 |+|
  0x1a5d3c75d7b3a89 |+| 0x1a3f7ebaeeac5f6 |+| 0x1a21c10005d493b |+| done

private theorem cost_4_1 : Band 3 19 4 1 :=
  0x44c1cb87b54dd90 |+| 0x44a40b70f7bead7 |+| 0x5b2acfc7ec8a96e |+| 0x71b1941ee185fdd |+|
  0x88385875d6b0e24 |+| 0x9ebf1ccccc0b443 |+| 0xb545e123c19523a |+| 0xcbcca57ab74e809 |+|
  0xe25369d1ad375b0 |+| 0xf8da2e28a34fb2f |+| 0x10f60f27f9997886 |+| 0x125e7b6d6900edb5 |+|
  0x13c6e7b2d86b5abc |+| 0x152f53f847d8bf9b |+| 0x1697c03db7491c52 |+| 0x18002c8326bc70e1 |+| done

private theorem cost_4_2 : Band 2 19 4 2 :=
  0x57b427945ef31e4 |+| 0x579667f6648ecc6 |+| 0x5778a8586a42394 |+| 0x78602733228811e |+|
  0x9947a60ddbbb5e0 |+| 0xba2f24e895dc1da |+| 0xdb16a3c350ea50c |+| 0xfbfe229e0ce5f76 |+|
  0x11ce5a178c9cf118 |+| 0x13dcd205387a59f2 |+| 0x15eb49f2e4669a04 |+| 0x17f9c1e09061b14e |+|
  0x1a0839ce3c6b9fd0 |+| 0x1c16b1bbe884658a |+| 0x1e2529a994ac027c |+| 0x2033a19740e276a6 |+|
  0x22421984ed27c208 |+| done

private theorem cost_5_0 : Band 5 15 5 0 :=
  0x1b0498a18fd5f62 |+| 0x1ae6e33c1f916d6 |+| 0x1ac92dd6af7c622 |+| 0x1aab78713f96d46 |+|
  0x1a8dc30bcfe0c42 |+| 0x1a700da6605a316 |+| 0x1a525840f1031c2 |+| 0x1a34a2db81db846 |+|
  0x1a16ed7612e36a2 |+| 0x19f93810a41acd6 |+| done

private theorem cost_5_1 : Band 4 15 5 1 :=
  0x669bfecea6ca370 |+| 0x667e466c5f69360 |+| 0x87154ba5d46915a |+| 0xa7ac50df499872c |+|
  0xc8435618bef74d6 |+| 0xe8da5b523485a58 |+| 0x10971608baa437b2 |+| 0x12a0865c52030ce4 |+|
  0x14a9f6afe964d9ee |+| 0x16b3670380c99ed0 |+| 0x18bcd75718315b8a |+| done

private theorem cost_5_2 : Band 3 15 5 2 :=
  0xa137fdc53ecdd86 |+| 0xa11a4562f75518a |+| 0xa0fc8d00aff417a |+| 0xdabc1ea933791bc |+|
  0x1147bb051b7eb936 |+| 0x14e3b41fa3d4b7e8 |+| 0x187fad3a2c398dd2 |+| 0x1c1ba654b4ad3af4 |+|
  0x1fb79f6f3d2fbf4e |+| 0x23539889c5c11ae0 |+| 0x26ef91a44e614daa |+| 0x2a8b8abed71057ac |+| done

private theorem cost_6_0 : Band 6 8 6 0 :=
  0x1a50c3619aeb2db |+| 0x1a331651a5a3476 |+| done

private theorem cost_6_1 : Band 5 8 6 1 :=
  0x92901df9eb407e0 |+| 0x92726d4c1a0da79 |+| 0xbd19b3680f417d6 |+| done

private theorem cost_6_2 : Band 4 8 6 2 :=
  0x1048549bfa50d569 |+| 0x104679911d3c2c16 |+| 0x10449e864028feaf |+| 0x157320f218cf7b88 |+| done

private theorem cost_6_3 : Band 3 8 6 3 :=
  0x121d87978dd2b1ed |+| 0x121bac943cf0b635 |+| 0x1219d190ec103669 |+| 0x1217f68d9b313289 |+|
  0x17ec857f16d04d35 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3065696523612346284 := by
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

end Koala6973.ProfileList
end Z6973KListTariff
