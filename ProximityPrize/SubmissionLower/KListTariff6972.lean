import ProximityPrize.SubmissionLower.KListCompanion6972
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6972KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6972.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48642 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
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

private theorem cutoff_4 : (gap A + 2) * Gq ⟨19, 4, 0⟩ < donorMargin := by
  refine excluded (n := 329) (v := 0x7577637596) (cofactor_index 19 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 19 4)
    +[32,0x2171b16630] +[32,0x19eaf23a30] +[32,0x1394610e30] +[32,0xe547de230] +[32,0xa11c8b630] +[32,0x6b2c18a30] +[32,0x41de85e30] +[32,0x239bd3230] +[32,0xecc015e2] +[32,0x28d93e51] +[9,0x17bfe3]

private theorem cutoff_5 : (gap A + 2) * Gq ⟨15, 5, 0⟩ < donorMargin := by
  refine excluded (n := 391) (v := 0x75d5c7d24c) (cofactor_index 15 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 15 5)
    +[32,0x215b648670] +[32,0x19b88f3870] +[32,0x13596d1a70] +[32,0xe20b22c70] +[32,0x9f1126e70] +[32,0x6ad41e070] +[32,0x437f48270] +[32,0x273de5470] +[32,0x143b35670] +[32,0x8a278870] +[32,0x29eeea70] +[32,0x5bd7c70] +[7,0x6610c]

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
  | 4 => 19
  | 5 => 15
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
    chartCaps = ⟨22281646, 6422359, 2752440⟩ := by
  have ha : a₀ small = 22281646 := rfl
  have hd : D small = 6422359 := rfl
  have he : e small = 2752440 := by
    have hx : t * (small.C - 1) + k - 2 = 2752440 := rfl
    have hy : D small / 2 = 3211179 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 20119529912661588 := by decide +kernel

private def fee (r n : ℕ) := 82433 * r + 48640 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨22281646, 6422359, 2752440⟩) (componentCap a) + 20119529912661588

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82433 := rfl
  have hgap : gap A = 48640 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3061192799092392604

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3061192799092392604)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 26 0 0 :=
  0x1da3d91075e0879 |+| 0x1d85fd99505836f |+| 0x1d6822222ae7a65 |+| 0x1d4a47c4c56834b |+|
  0x1d2c6d676018431 |+| 0x1d0e9309faf7d17 |+| 0x1cf0b8ac9606dfd |+| 0x1cd2de4f31456e3 |+|
  0x1cb503f1ccb37c9 |+| 0x1c97299468510af |+| 0x1c794f37041e195 |+| 0x1c5b74d9a01aa7b |+|
  0x1c3d9a7c3c46b61 |+| 0x1c1fc01ed8a2447 |+| 0x1c01e5c1752d52d |+| 0x1be40b6411e7e13 |+|
  0x1bc63106aed1ef9 |+| 0x1ba856a94beb7df |+| 0x1b8a7c4be9348c5 |+| 0x1b6ca1ee86ad1ab |+|
  0x1b4ec7912455291 |+| 0x1b30ed33c22cb77 |+| 0x1b1312d66033c5d |+| 0x1af53878fe6a543 |+|
  0x1ad75e1b9cd0629 |+| 0x1ab983be3b65f0f |+| done

private theorem cost_1_0 : Band 1 25 1 0 :=
  0x1cf789439aab925 |+| 0x1cd9b466ef28f8b |+| 0x1cbbe0a403977e1 |+| 0x1c9e0ce11835837 |+|
  0x1c80391e2d0308d |+| 0x1c62655b42000e3 |+| 0x1c449198572c939 |+| 0x1c26bdd56c8898f |+|
  0x1c08ea1282141e5 |+| 0x1beb164f97cf23b |+| 0x1bcd428cadb9a91 |+| 0x1baf6ec9c3d3ae7 |+|
  0x1b919b06da1d33d |+| 0x1b73c743f096393 |+| 0x1b55f381073ebe9 |+| 0x1b381fbe1e16c3f |+|
  0x1b1a4bfb351e495 |+| 0x1afc78384c554eb |+| 0x1adea47563bbd41 |+| 0x1ac0d0b27b51d97 |+|
  0x1aa2fcef93175ed |+| 0x1a85292cab0c643 |+| 0x1a675569c330e99 |+| 0x1a4981a6db84eef |+| done

private theorem cost_2_0 : Band 2 23 2 0 :=
  0x1c4ac312f3b9644 |+| 0x1c2cf70440febf1 |+| 0x1c0f2af58e7399e |+| 0x1bf15ee6dc17f4b |+|
  0x1bd392d829ebcf8 |+| 0x1bb5c6c977ef2a5 |+| 0x1b97fabac622052 |+| 0x1b7a2eac14845ff |+|
  0x1b5c629d63163ac |+| 0x1b3e968eb1d7959 |+| 0x1b20ca8000c8706 |+| 0x1b02fe714fe8cb3 |+|
  0x1ae532629f38a60 |+| 0x1ac76653eeb800d |+| 0x1aa99a453e66dba |+| 0x1a8bce368e45367 |+|
  0x1a6e0227de53114 |+| 0x1a5036192e906c1 |+| 0x1a326a0a7efd46e |+| 0x1a149dfbcf99a1b |+|
  0x19f6d1ed20657c8 |+| done

private theorem cost_2_1 : Band 1 23 2 1 :=
  0x1e854cbcee25166 |+| 0x1e6780ae3a6230a |+| 0x211e31ffc40fcba |+| 0x23d4e3514dece6a |+|
  0x268b94a2d7f981a |+| 0x294245f462359ca |+| 0x2bf8f745eca137a |+| 0x2eafa897773c52a |+|
  0x316659e90206eda |+| 0x341d0b3a8d0108a |+| 0x36d3bc8c182aa3a |+| 0x398a6ddda383bea |+|
  0x3c411f2f2f0c59a |+| 0x3ef7d080bac474a |+| 0x41ae81d246ac0fa |+| 0x44653323d2c32aa |+|
  0x471be4755f09c5a |+| 0x49d295c6eb7fe0a |+| 0x4c89471878257ba |+| 0x4f3ff86a04fa96a |+|
  0x51f6a9bb91ff31a |+| 0x54ad5b0d1f334ca |+| done

private theorem cost_3_0 : Band 3 21 3 0 :=
  0x1b9e992a35e37b3 |+| 0x1b80d456fcfd0c6 |+| 0x1b630f83c4461d9 |+| 0x1b454ab08bbeaec |+|
  0x1b2785dd5366bff |+| 0x1b09c10a1b3e512 |+| 0x1aebfc36e345625 |+| 0x1ace3763ab7bf38 |+|
  0x1ab0729073e204b |+| 0x1a92adbd3c7795e |+| 0x1a74e8ea053ca71 |+| 0x1a572416ce31384 |+|
  0x1a395f439755497 |+| 0x1a1b9a7060a8daa |+| 0x19fdd59d2a2bebd |+| 0x19e010c9f3de7d0 |+|
  0x19c24bf6bdc08e3 |+| 0x19a4872387d21f6 |+| done

private theorem cost_3_1 : Band 2 21 3 1 :=
  0x2bff93d25de74f5 |+| 0x2be1ce5e242a209 |+| 0x3857f02aa70184b |+| 0x44ce11f72a0868d |+|
  0x514433c3ad3eccf |+| 0x5dba559030a4b11 |+| 0x6a30775cb43a153 |+| 0x76a6992937fef95 |+|
  0x831cbaf5bbf35d7 |+| 0x8f92dcc24017419 |+| 0x9c08fe8ec46aa5b |+| 0xa87f205b48ed89d |+|
  0xb4f54227cd9fedf |+| 0xc16b63f45281d21 |+| 0xcde185c0d793363 |+| 0xda57a78d5cd41a5 |+|
  0xe6cdc959e2447e7 |+| 0xf343eb2667e4629 |+| 0xffba0cf2edb3c6b |+| done

private theorem cost_4_0 : Band 4 19 4 0 :=
  0x1af22858ff4c177 |+| 0x1ad46bdaff22bd7 |+| 0x1ab6af5cff28e37 |+| 0x1a98f2deff5e897 |+|
  0x1a7b3660ffc3af7 |+| 0x1a5d79e30058557 |+| 0x1a3fbd65011c7b7 |+| 0x1a2200e70210217 |+|
  0x1a0444690333477 |+| 0x19e687eb0485ed7 |+| 0x19c8cb6d0608137 |+| 0x19ab0eef07b9b97 |+|
  0x198d5271099adf7 |+| 0x196f95f30bab857 |+| 0x1951d9750debab7 |+| done

private theorem cost_4_1 : Band 3 19 4 1 :=
  0x43d9cd0180d2629 |+| 0x43bc0f418003c94 |+| 0x5a4221f13aced57 |+| 0x70c834a0f5c961a |+|
  0x874e4750b0f36dd |+| 0x9dd45a006c4cfa0 |+| 0xb45a6cb027d6063 |+| 0xcae07f5fe38e926 |+|
  0xe166920f9f769e9 |+| 0xf7eca4bf5b8e2ac |+| 0x10e72b76f17d536f |+| 0x124f8ca1ed44bc32 |+|
  0x13b7edcce90f1cf5 |+| 0x15204ef7e4dc75b8 |+| 0x1688b022e0acc67b |+| 0x17f1114ddc800f3e |+| done

private theorem cost_4_2 : Band 2 19 4 2 :=
  0x56be9e1c916910d |+| 0x56a0e1764f6b95f |+| 0x568324d00d85db1 |+| 0x7769a0258b705bf |+|
  0x98501b7b0a485cd |+| 0xb93696d08a0dddb |+| 0xda1d12260ac0de9 |+| 0xfb038d7b8c615f7 |+|
  0x11bea08d10eef605 |+| 0x13cd08426926ae13 |+| 0x15db6ff7c16d3e21 |+| 0x17e9d7ad19c2a62f |+|
  0x19f83f627226e63d |+| 0x1c06a717ca99fe4b |+| 0x1e150ecd231bee59 |+| 0x202376827bacb667 |+|
  0x2231de37d44c5675 |+| done

private theorem cost_5_0 : Band 5 15 5 0 :=
  0x1a2f7d6e0fcb035 |+| 0x1a11c945485ebe2 |+| 0x19f4151c8121f8f |+| 0x19d660f3ba14b3c |+|
  0x19b8accaf336ee9 |+| 0x199af8a22c88a96 |+| 0x197d44796609e43 |+| 0x195f90509fba9f0 |+|
  0x1941dc27d99ad9d |+| 0x192427ff13aa94a |+| done

private theorem cost_5_1 : Band 4 15 5 1 :=
  0x65c48a658c21cea |+| 0x65a6d3400558ec5 |+| 0x863cd5b9392ec22 |+| 0xa6d2d8326d3417f |+|
  0xc768daaba168edc |+| 0xe7fedd24d5cd439 |+| 0x10894df9e0a61196 |+| 0x1292ae2173f246f3 |+|
  0x149c0e4907417450 |+| 0x16a56e709a9399ad |+| 0x18aece982de8b70a |+| done

private theorem cost_5_2 : Band 3 15 5 2 :=
  0xa0480e0b54ccb9c |+| 0xa02a57ff8cd4f5e |+| 0xa00ca1f3c4f4f20 |+| 0xd9ca69f83eb6dbc |+|
  0x1138831fcb966458 |+| 0x14d45fa0135032f4 |+| 0x18703c205b18d990 |+| 0x1c0c18a0a2f0582c |+|
  0x1fa7f520ead6aec8 |+| 0x2343d1a132cbdd64 |+| 0x26dfae217acfe400 |+| 0x2a7b8aa1c2e2c29c |+| done

private theorem cost_6_0 : Band 6 7 6 0 :=
  0x19834b07def2298 |+| done

private theorem cost_6_1 : Band 5 7 6 1 :=
  0x91bee96f1de6534 |+| 0x91a139fdd00c066 |+| done

private theorem cost_6_2 : Band 4 7 6 2 :=
  0x10399cb964de7dd4 |+| 0x1037c1d3ebedeaed |+| 0x1035e6ee72fed406 |+| done

private theorem cost_6_3 : Band 3 7 6 3 :=
  0x120df1dde25376e2 |+| 0x120c170a054ff5e2 |+| 0x120a3c36284df0e2 |+| 0x120861624b4d67e2 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3061192799092392604 := by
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

end Koala6972.ProfileList
end Z6972KListTariff
