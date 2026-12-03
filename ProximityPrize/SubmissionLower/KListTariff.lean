import ProximityPrize.SubmissionLower.KListCompanion
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false
-- Source: ProximityPrize.SubmissionLower.ProfileListTariff
section Z6969Source2217
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6971.ProfileList

open i4 Finset
open P5_8 (Jn Gq small smallCaps donorCaps chartCaps tariffShape tW properDegree componentCap)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48651 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨26, 0, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x77c3b8bef6) (cofactor_zero 26) ?_ (by decide)
  exact emptySum (capRow 26 0)
    +[32,0x22b1764fc0] +[32,0x1cbbd5afc0] +[32,0x16c6350fc0] +[32,0x10d0946fc0] +[32,0xadaf3cfc0] +[32,0x4fdfe9e6f] +[32,0xe3d5ecc7] +[16,0x2dae500]

private theorem cutoff_1 : (gap A + 2) * Gq ⟨25, 1, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x75d3498814) (cofactor_index 25 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 1)
    +[32,0x224d53eb60] +[32,0x1bd7575360] +[32,0x15c0dbeb60] +[32,0x100795b360] +[32,0xaa938ab60] +[32,0x5a4aa9d40] +[32,0x18794a5cc] +[26,0x10b4bc28]

private theorem cutoff_2 : (gap A + 2) * Gq ⟨23, 2, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x7776392413) (cofactor_index 23 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 2)
    +[32,0x2205bd59f0] +[32,0x1b3ee415f0] +[32,0x1528a851f0] +[32,0xfbaca0df0] +[32,0xaed0949f0] +[32,0x6b72605f0] +[32,0x314a3c3a7] +[32,0x93a38434] +[15,0x1aebc98]

private theorem cutoff_3 : (gap A + 2) * Gq ⟨21, 3, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 0x779fb74ef1) (cofactor_index 21 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 21 3)
    +[32,0x21bc824338] +[32,0x1a9a758838] +[32,0x146ddf5d38] +[32,0xf264bc238] +[32,0xab346b738] +[32,0x7045c3c38] +[32,0x409185138] +[32,0x1b2906aab] +[32,0x411da1fc] +[9,0x2b12c2]

private theorem cutoff_4 : (gap A + 2) * Gq ⟨18, 4, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 0x7962302047) (cofactor_index 18 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 18 4)
    +[32,0x218d574810] +[32,0x1a329c6c10] +[32,0x13fb039010] +[32,0xece8cb410] +[32,0xa9537d810] +[32,0x73704fc10] +[32,0x49bf42010] +[32,0x2ac054410] +[32,0x14f386810] +[32,0x6dcf0987] +[27,0x76e7e30]

private theorem cutoff_5 : (gap A + 2) * Gq ⟨14, 5, 0⟩ < donorMargin := by
  refine excluded (n := 391) (v := 0x78b44dffb6) (cofactor_index 14 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 14 5)
    +[32,0x217668d2b8] +[32,0x19fc3567b8] +[32,0x13b61c0cb8] +[32,0xe8928c1b8] +[32,0xa5a6786b8] +[32,0x70ee45bb8] +[32,0x48bab40b8] +[32,0x2b5c835b8] +[32,0x172473ab8] +[32,0xa6344fb8] +[32,0x369b74b8] +[32,0x888a9b8] +[7,0xbf516]

private theorem cutoff_6 : (gap A + 2) * Gq ⟨7, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7803f68aea) (cofactor_index 7 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 7 6)
    +[32,0x21aab749c0] +[32,0x1a6c564dc0] +[32,0x142ec7d1c0] +[32,0xee48bd5c0] +[32,0xa802259c0] +[32,0x6f40b5dc0] +[32,0x432c6e1c0] +[32,0x22ed4e5c0] +[32,0xdab569c0] +[32,0x28e86dc0] +[6,0x2df56a]

private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 26
  | 1 => 25
  | 2 => 23
  | 3 => 21
  | 4 => 18
  | 5 => 14
  | _ => 7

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
    chartCaps = ⟨21757372, 6422359, 2752440⟩ := by
  have ha : a₀ small = 21757372 := rfl
  have hd : D small = 6422359 := rfl
  have he : e small = 2752440 := by
    have hx : t * (small.C - 1) + k - 2 = 2752440 := rfl
    have hy : D small / 2 = 3211179 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 19566035512346913 := by decide +kernel

private def fee (r n : ℕ) := 82424 * r + 48649 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨21757372, 6422359, 2752440⟩) (componentCap a) + 19566035512346913

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82424 := rfl
  have hgap : gap A = 48649 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 2798370866613940777

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 2798370866613940777)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 26 0 0 :=
  0x1d0a300c765a7f9 |+| 0x1cec556af34b99b |+| 0x1cce7ac9705474f |+| 0x1cb0a141a56e7c2 |+| 
  0x1c92c7b9dab8059 |+| 0x1c74ee321031114 |+| 0x1c5714aa45d99f3 |+| 0x1c393b227bb1af6 |+| 
  0x1c1b619ab1b941d |+| 0x1bfd8812e7f0568 |+| 0x1bdfae8b1e56ed7 |+| 0x1bc1d50354ed06a |+| 
  0x1ba3fb7b8bb2a21 |+| 0x1b8621f3c2a7bfc |+| 0x1b68486bf9cc5fb |+| 0x1b4a6ee4312081e |+| 
  0x1b2c955c68a4265 |+| 0x1b0ebbd4a0574d0 |+| 0x1af0e24cd839f5f |+| 0x1ad308c5104c212 |+| 
  0x1ab52f3d488dce9 |+| 0x1a9755b580fefe4 |+| 0x1a797c2db99fb03 |+| 0x1a5ba2a5f26fe46 |+| 
  0x1a3dc91e2b6f9ad |+| 0x1a1fef96649ed38 |+| done

private theorem cost_1_0 : Band 1 25 1 0 :=
  0x1c605a3518ca58b |+| 0x1c42862de0817bf |+| 0x1c24b3406049cb2 |+| 0x1c06e052e0419c9 |+| 
  0x1be90d656068f04 |+| 0x1bcb3a77e0bfc63 |+| 0x1bad678a61461e6 |+| 0x1b8f949ce1fbf8d |+| 
  0x1b71c1af62e1558 |+| 0x1b53eec1e3f6347 |+| 0x1b361bd4653a95a |+| 0x1b1848e6e6ae791 |+| 
  0x1afa75f96851dec |+| 0x1adca30bea24c6b |+| 0x1abed01e6c2730e |+| 0x1aa0fd30ee591d5 |+| 
  0x1a832a4370ba8c0 |+| 0x1a655755f34b7cf |+| 0x1a478468760bf02 |+| 0x1a29b17af8fbe59 |+| 
  0x1a0bde8d7c1b5d4 |+| 0x19ee0b9fff6a573 |+| 0x19d038b282e8d36 |+| 0x19b265c50696d1d |+| 
  done

private theorem cost_2_0 : Band 2 23 2 0 :=
  0x1bb61172a275807 |+| 0x1b98463923f5042 |+| 0x1b7a7affa5a40a1 |+| 0x1b5cafc62782924 |+| 
  0x1b3ee48ca9909cb |+| 0x1b2119532bce296 |+| 0x1b034e19ae3b385 |+| 0x1ae582e030d7c98 |+| 
  0x1ac7b7a6b3a3dcf |+| 0x1aa9ec6d369f72a |+| 0x1a8c2133b9ca8a9 |+| 0x1a6e55fa3d2524c |+| 
  0x1a508ac0c0af413 |+| 0x1a32bf874468dfe |+| 0x1a14f44dc85200d |+| 0x19f729144c6aa40 |+| 
  0x19d95ddad0b2c97 |+| 0x19bb92a1552a712 |+| 0x199dc767d9d19b1 |+| 0x197ffc2e5ea8474 |+| 
  0x196230f4e3ae75b |+| done

private theorem cost_2_1 : Band 1 23 2 1 :=
  0x1df08bcb490aa15 |+| 0x1dd2c091c981e59 |+| 0x20895e78aa49a85 |+| 0x233ffc5f8b40ed5 |+| 
  0x25f69a466c67b49 |+| 0x28ad382d4dbdfe1 |+| 0x2b63d6142f43c9d |+| 0x2e1a73fb10f917d |+| 
  0x30d111e1f2dde81 |+| 0x3387afc8d4f23a9 |+| 0x363e4dafb7360f5 |+| 0x38f4eb9699a9665 |+| 
  0x3bab897d7c4c3f9 |+| 0x3e6227645f1e9b1 |+| 0x4118c54b422078d |+| 0x43cf63322551d8d |+| 
  0x4686011908b2bb1 |+| 0x493c9effec431f9 |+| 0x4bf33ce6d003065 |+| 0x4ea9dacdb3f26f5 |+| 
  0x516078b498115a9 |+| 0x5417169b7c5fc81 |+| done

private theorem cost_3_0 : Band 3 21 3 0 :=
  0x1b0c60dd583ff62 |+| 0x1aee9cdf1fd4091 |+| 0x1ad0d8e0e7979e4 |+| 0x1ab314e2af8ab5b |+| 
  0x1a9550e477ad4f6 |+| 0x1a778ce63fff6b5 |+| 0x1a59c8e80881098 |+| 0x1a3c04e9d13229f |+| 
  0x1a1e40eb9a12cca |+| 0x1a007ced6322f19 |+| 0x19e2b8ef2c6298c |+| 0x19c4f4f0f5d1c23 |+| 
  0x19a730f2bf706de |+| 0x19896cf4893e9bd |+| 0x196ba8f6533c4c0 |+| 0x194de4f81d697e7 |+| 
  0x193020f9e7c6332 |+| 0x19125cfbb2526a1 |+| done

private theorem cost_3_1 : Band 2 21 3 1 :=
  0x2b6ce653ed66df7 |+| 0x2b4f21b4b8a42cd |+| 0x37c4ea57391568d |+| 0x443ab2f9b9b6271 |+| 
  0x50b07b9c3a86679 |+| 0x5d26443ebb862a5 |+| 0x699c0ce13cb56f5 |+| 0x7611d583be14369 |+| 
  0x82879e263fa2801 |+| 0x8efd66c8c1604bd |+| 0x9b732f6b434d99d |+| 0xa7e8f80dc56a6a1 |+| 
  0xb45ec0b047b6bc9 |+| 0xc0d48952ca32915 |+| 0xcd4a51f54cdde85 |+| 0xd9c01a97cfb8c19 |+| 
  0xe635e33a52c31d1 |+| 0xf2ababdcd5fcfad |+| 0xff21747f59665ad |+| done

private theorem cost_4_0 : Band 4 18 4 0 :=
  0x1a626b94feb73c9 |+| 0x1a44afebc368cb4 |+| 0x1a26f4428849dc3 |+| 0x1a0938994d5a6f6 |+| 
  0x19eb7cf0129a84d |+| 0x19cdc146d80a1c8 |+| 0x19b0059d9da9367 |+| 0x199249f46377d2a |+| 
  0x19748e4b2975f11 |+| 0x1956d2a1efa391c |+| 0x193916f8b600b4b |+| 0x191b5b4f7c8d59e |+| 
  0x18fd9fa64349815 |+| 0x18dfe3fd0a352b0 |+| done

private theorem cost_4_1 : Band 3 18 4 1 :=
  0x4348ec2fdb23d45 |+| 0x432b2f44a830175 |+| 0x59b0a0cb05f4b51 |+| 0x7036125163e8d51 |+| 
  0x86bb83d7c20c775 |+| 0x9d40f55e205f9bd |+| 0xb3c666e47ee2429 |+| 0xca4bd86add946b9 |+| 
  0xe0d149f13c7616d |+| 0xf756bb779b87445 |+| 0x10ddc2cfdfac7f41 |+| 0x124619e845a38261 |+| 
  0x13ae7100ab9d7da5 |+| 0x1516c819119a710d |+| 0x167f1f31779a5c99 |+| done

private theorem cost_4_2 : Band 2 18 4 2 :=
  0x562d36bb8b61ecf |+| 0x560f7aea0f5f5b5 |+| 0x55f1bf1893748ad |+| 0x76d74f059677fe1 |+| 
  0x97bcdef29a68fc9 |+| 0xb8a26edf9f47865 |+| 0xd987fecca5139b5 |+| 0xfa6d8eb9abcd3b9 |+| 
  0x11b531ea6b374671 |+| 0x13c38ae93bc091dd |+| 0x15d1e3e80c58b5fd |+| 0x17e03ce6dcffb2d1 |+| 
  0x19ee95e5adb58859 |+| 0x1bfceee47e7a3695 |+| 0x1e0b47e34f4dbd85 |+| 0x2019a0e220301d29 |+| 
  done

private theorem cost_5_0 : Band 5 14 5 0 :=
  0x19a239fd8d10a84 |+| 0x198486a94edfb2b |+| 0x1966d35510de3f6 |+| 0x19492000d30c4e5 |+| 
  0x192b6cac9569df8 |+| 0x190db95857f6f2f |+| 0x18f006041ab388a |+| 0x18d252afdd9fa09 |+| 
  0x18b49f5ba0bb3ac |+| done

private theorem cost_5_1 : Band 4 14 5 1 :=
  0x65352a26d9c776f |+| 0x651773d5f199c31 |+| 0x85ac8d2675a8d61 |+| 0xa641a676f9e76b5 |+| 
  0xc6d6bfc77e5582d |+| 0xe76bd91802f31c9 |+| 0x10800f26887c0389 |+| 0x128960bb90cbcd6d |+| 
  0x1492b250991e8f75 |+| 0x169c03e5a17449a1 |+| done

private theorem cost_5_2 : Band 3 14 5 2 :=
  0x9fb70b1f52d17b7 |+| 0x9f9955e82194f2f |+| 0x9f7ba0b0f0702b9 |+| 0xd937cb8eebc9a31 |+| 
  0x112f3f66ce810a5d |+| 0x14cb0214ae54533d |+| 0x1866c4c28e3674d1 |+| 0x1c0287706e276f19 |+| 
  0x1f9e4a1e4e274215 |+| 0x233a0ccc2e35edc5 |+| 0x26d5cf7a0e537229 |+| done

private theorem cost_6_0 : Band 6 7 6 0 :=
  0x18f881dc84dcf5b |+| done

private theorem cost_6_1 : Band 5 7 6 1 :=
  0x9130c3f9a94dd05 |+| 0x9113155cc2ef121 |+| done

private theorem cost_6_2 : Band 4 7 6 2 :=
  0x10308781a42ef47b |+| 0x102eaca971381b4d |+| 0x102cd1d13e42be31 |+| done

private theorem cost_6_3 : Band 3 7 6 3 :=
  0x1204cf992ec86990 |+| 0x1202f4d29740a318 |+| 0x12011a0bffba58b2 |+| 0x11ff3f4568358a5e |+| 
  done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 2798370866613940777 := by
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

end Koala6971.ProfileList
end Z6969Source2217

