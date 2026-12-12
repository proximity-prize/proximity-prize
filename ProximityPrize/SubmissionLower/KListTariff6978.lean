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
    (hv : 48574 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨28, 0, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 0x6f2af83b8c) (cofactor_zero 28) ?_ (by decide)
  exact emptySum (capRow 28 0)
    +[32,0x2274f35340] +[32,0x1c09f79340] +[32,0x159efbd340] +[32,0xf34001340] +[32,0x8c929c41c] +[32,0x2debb733c] +[31,0x312c3734]
private theorem cutoff_1 : (gap A + 2) * Gq ⟨27, 1, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 0x6d84ba8a69) (cofactor_index 27 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 27 1)
    +[32,0x2212251e10] +[32,0x1b2e784810] +[32,0x14b1ace210] +[32,0xe9946ec10] +[32,0x8e2ca6610] +[32,0x3a466bebf] +[32,0x71d8d75c] +[7,0x1f59fe]
private theorem cutoff_2 : (gap A + 2) * Gq ⟨25, 2, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x6f0a00218d) (cofactor_index 25 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 2)
    +[32,0x21cbde7bd0] +[32,0x1a9ec65bd0] +[32,0x14307abbd0] +[32,0xe77fb9bd0] +[32,0x96c48fbd0] +[32,0x5046c0ab1] +[32,0x1757b2fa4] +[26,0x10b4bc28]
private theorem cutoff_3 : (gap A + 2) * Gq ⟨23, 3, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x6f7331e56a) (cofactor_index 23 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 3)
    +[32,0x2183ef1248] +[32,0x1a02db5948] +[32,0x138baa7048] +[32,0xe0c385748] +[32,0x972610e48] +[32,0x5ac009548] +[32,0x2a723879a] +[32,0x8d50ca88] +[15,0x1aebc98]
private theorem cutoff_4 : (gap A + 2) * Gq ⟨21, 4, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 0x6e25ab7e3e) (cofactor_index 21 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 21 4)
    +[32,0x213a65a270] +[32,0x195b9dd670] +[32,0x12c71c0a70] +[32,0xd60603e70] +[32,0x90aea7270] +[32,0x5aa3aa670] +[32,0x321d0da70] +[32,0x1552ddaa7] +[32,0x3bdcdbc5] +[9,0x2b12c2]
private theorem cutoff_5 : (gap A + 2) * Gq ⟨17, 5, 0⟩ < donorMargin := by
  refine excluded (n := 367) (v := 0x70190aaf64) (cofactor_index 17 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 17 5)
    +[32,0x21255bede0] +[32,0x193142d9e0] +[32,0x12a00f35e0] +[32,0xd4fc501e0] +[32,0x91e683de0] +[32,0x5e9fce9e0] +[32,0x3908705e0] +[32,0x1f00a91e0] +[32,0xe68b8de0] +[32,0x520df9e0] +[32,0x1095d5e0] +[15,0x7192c4]
private theorem cutoff_6 : (gap A + 2) * Gq ⟨11, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x700ba02a7a) (cofactor_index 11 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 11 6)
    +[32,0x214123ef00] +[32,0x196d521b00] +[32,0x12e1c8c700] +[32,0xd8387f300] +[32,0x9378f9f00] +[32,0x5e2dfcb00] +[32,0x36a787700] +[32,0x1b359a300] +[32,0xa2834f00] +[32,0x1cf57b00] +[6,0x1f187a]
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 28
  | 1 => 27
  | 2 => 25
  | 3 => 23
  | 4 => 21
  | 5 => 17
  | _ => 11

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
    chartCaps = ⟨23330194, 6946633, 3014577⟩ := by
  have ha : a₀ small = 23330194 := rfl
  have hd : D small = 6946633 := rfl
  have he : e small = 3014577 := by
    have hx : t * (small.C - 1) + k - 2 = 3014577 := rfl
    have hy : D small / 2 = 3473316 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 26891612968998448 := by decide +kernel

private def fee (r n : ℕ) := 82501 * r + 48572 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨23330194, 6946633, 3014577⟩) (componentCap a) + 26891612968998448

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82501 := rfl
  have hgap : gap A = 48572 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3605117907796770416

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3605117907796770416)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 28 0 0 :=
  0x22a2327bed34788 |+| 0x2281d7adb08a65c |+| 0x22617cdf73f80a8 |+| 0x2241232b32d66c8 |+| 0x2220c976f1e43d8 |+| 0x22006fc2b1217d8 |+|
  0x21e0160e708e2c8 |+| 0x21bfbc5a302a4a8 |+| 0x219f62a5eff5d78 |+| 0x217f08f1aff0d38 |+| 0x215eaf3d701b3e8 |+| 0x213e55893075188 |+|
  0x211dfbd4f0fe618 |+| 0x20fda220b1b7198 |+| 0x20dd486c729f408 |+| 0x20bceeb833b6d68 |+| 0x209c9503f4fddb8 |+| 0x207c3b4fb6744f8 |+|
  0x205be19b781a328 |+| 0x203b87e739ef848 |+| 0x201b2e32fbf4458 |+| 0x1ffad47ebe28758 |+| 0x1fda7aca808c148 |+| 0x1fba2116431f228 |+|
  0x1f99c76205e19f8 |+| 0x1f796dadc8d38b8 |+| 0x1f5913f98bf4e68 |+| 0x1f38ba454f45b08 |+| done
private theorem cost_1_0 : Band 1 27 1 0 :=
  0x21ea26c1cc58149 |+| 0x21c9d33090174ff |+| 0x21a980b94f47489 |+| 0x21892e420ea6b03 |+| 0x2168dbcace3586d |+| 0x214889538df3cc7 |+|
  0x212836dc4de1811 |+| 0x2107e4650dfea4b |+| 0x20e791edce4b375 |+| 0x20c73f768ec738f |+| 0x20a6ecff4f72a99 |+| 0x20869a88104d893 |+|
  0x20664810d157d7d |+| 0x2045f5999291957 |+| 0x2025a32253fac21 |+| 0x200550ab15935db |+| 0x1fe4fe33d75b685 |+| 0x1fc4abbc9952e1f |+|
  0x1fa459455b79ca9 |+| 0x1f8406ce1dd0223 |+| 0x1f63b456e055e8d |+| 0x1f4361dfa30b1e7 |+| 0x1f230f6865efc31 |+| 0x1f02bcf12903d6b |+|
  0x1ee26a79ec47595 |+| 0x1ec21802afba4af |+| done
private theorem cost_2_0 : Band 2 25 2 0 :=
  0x21319ffaad65744 |+| 0x211155da674f77b |+| 0x20f10bba2168ea2 |+| 0x20d0c199dbb1cb9 |+| 0x20b07779962a1c0 |+| 0x20902d5950d1db7 |+|
  0x206fe3390ba909e |+| 0x204f9918c6afa75 |+| 0x202f4ef881e5b3c |+| 0x200f04d83d4b2f3 |+| 0x1feebab7f8e019a |+| 0x1fce7097b4a4731 |+|
  0x1fae267770983b8 |+| 0x1f8ddc572cbb72f |+| 0x1f6d9236e90e196 |+| 0x1f4d4816a5902ed |+| 0x1f2cfdf66241b34 |+| 0x1f0cb3d61f22a6b |+|
  0x1eec69b5dc33092 |+| 0x1ecc1f959972da9 |+| 0x1eabd57556e21b0 |+| 0x1e8b8b551480ca7 |+| 0x1e6b4134d24ee8e |+| done
private theorem cost_2_1 : Band 1 25 2 1 :=
  0x236f18f5c327c1d |+| 0x234eced57c097c3 |+| 0x26039b146adbc85 |+| 0x28b8675359dd837 |+| 0x2b6d3392490ead9 |+| 0x2e21ffd1386f46b |+|
  0x30d6cc1027ff4ed |+| 0x338b984f17bec5f |+| 0x3640648e07adac1 |+| 0x38f530ccf7cc013 |+| 0x3ba9fd0be819c55 |+| 0x3e5ec94ad896f87 |+|
  0x41139589c9439a9 |+| 0x43c861c8ba1fabb |+| 0x467d2e07ab2b2bd |+| 0x4931fa469c661af |+| 0x4be6c6858dd0791 |+| 0x4e9b92c47f6a463 |+|
  0x51505f037133825 |+| 0x54052b42632c2d7 |+| 0x56b9f7815554479 |+| 0x596ec3c047abd0b |+| 0x5c238fff3a32c8d |+| 0x5ed85c3e2ce92ff |+| done
private theorem cost_3_0 : Band 3 23 3 0 :=
  0x2079bc609f3f3fb |+| 0x20597a1e7b60dda |+| 0x203937dc57b1ea9 |+| 0x2018f59a3432668 |+| 0x1ff8b35810e2517 |+| 0x1fd87115edc1ab6 |+|
  0x1fb82ed3cad0745 |+| 0x1f97ec91a80eac4 |+| 0x1f77aa4f857c533 |+| 0x1f57680d6319692 |+| 0x1f3725cb40e5ee1 |+| 0x1f16e3891ee1e20 |+|
  0x1ef6a146fd0d44f |+| 0x1ed65f04db6816e |+| 0x1eb61cc2b9f257d |+| 0x1e95da8098ac07c |+| 0x1e75983e779526b |+| 0x1e5555fc56adb4a |+|
  0x1e3513ba35f5b19 |+| 0x1e14d178156d1d8 |+| done
private theorem cost_3_1 : Band 2 23 3 1 :=
  0x30e0a3a4e7cd3d5 |+| 0x30c060c1a11845d |+| 0x3d36ad17c07cba3 |+| 0x49acf96de0109d9 |+| 0x562345c3ffd3eff |+| 0x6299921a1fc6b15 |+|
  0x6f0fde703fe8e1b |+| 0x7b862ac6603a811 |+| 0x87fc771c80bb8f7 |+| 0x9472c372a16c0cd |+| 0xa0e90fc8c24bf93 |+| 0xad5f5c1ee35b549 |+|
  0xb9d5a875049a1ef |+| 0xc64bf4cb2608585 |+| 0xd2c2412147a600b |+| 0xdf388d776973181 |+| 0xebaed9cd8b6f9e7 |+| 0xf8252623ad9b93d |+|
  0x1049b7279cff6f83 |+| 0x11111becff281cb9 |+| 0x11d880b26153c0df |+| done
private theorem cost_4_0 : Band 4 21 4 0 :=
  0x1fc18f22511f0fc |+| 0x1fa155d849e0bc6 |+| 0x1f811c8e42d1d80 |+| 0x1f60e3443bf262a |+| 0x1f40a9fa35425c4 |+| 0x1f2070b02ec1c4e |+|
  0x1f00376628709c8 |+| 0x1edffe1c224ee32 |+| 0x1ebfc4d21c5c98c |+| 0x1e9f8b881699bd6 |+| 0x1e7f523e1106510 |+| 0x1e5f18f40ba253a |+|
  0x1e3edfaa066dc54 |+| 0x1e1ea6600168a5e |+| 0x1dfe6d15fc92f58 |+| 0x1dde33cbf7ecb42 |+| 0x1dbdfa81f375e1c |+| done
private theorem cost_4_1 : Band 3 21 4 1 :=
  0x48b44cbdd8479b9 |+| 0x489412318c64666 |+| 0x5f1c700723a499b |+| 0x75a4cddcbb143c0 |+| 0x8c2d2bb252b34d5 |+| 0xa2b58987ea81cda |+|
  0xb93de75d827fbcf |+| 0xcfc645331aad1b4 |+| 0xe64ea308b309e89 |+| 0xfcd700de4b9624e |+| 0x1135f5eb3e451d03 |+| 0x129e7bc897d3cea8 |+|
  0x140701a5f165773d |+| 0x156f87834afa16c2 |+| 0x16d80d60a491ad37 |+| 0x1840933dfe2c3a9c |+| 0x19a9191b57c9bef1 |+| 0x1b119ef8b16a3a36 |+| done
private theorem cost_4_2 : Band 2 21 4 2 :=
  0x5b9f90d903781b8 |+| 0x5b7f5766b1e5a30 |+| 0x5b5f1df4606ae20 |+| 0x7c4a15690e4f3cc |+| 0x9d350cddbd20c28 |+| 0xbe2004526cdf734 |+|
  0xdf0afbc71d8b4f0 |+| 0xfff5f33bcf2455c |+| 0x120e0eab081aa878 |+| 0x141cbe225351de44 |+| 0x162b6d999e97e6c0 |+| 0x183a1d10e9ecc1ec |+|
  0x1a48cc8835506fc8 |+| 0x1c577bff80c2f054 |+| 0x1e662b76cc444390 |+| 0x2074daee17d4697c |+| 0x22838a6563736218 |+| 0x249239dcaf212d64 |+|
  0x26a0e953faddcb60 |+| done
private theorem cost_5_0 : Band 5 17 5 0 :=
  0x1ef327f96dafaa9 |+| 0x1ed2f7a7831165e |+| 0x1eb2c75598a2903 |+| 0x1e929703ae63298 |+| 0x1e7266b1c45331d |+| 0x1e52365fda72a92 |+|
  0x1e32060df0c18f7 |+| 0x1e11d5bc073fe4c |+| 0x1df1a56a1deda91 |+| 0x1dd1751834cadc6 |+| 0x1db144c64bd77eb |+| 0x1d9114746313900 |+| done
private theorem cost_5_1 : Band 4 17 5 1 :=
  0x6a9aa0ea12dbc96 |+| 0x6a7a6d9ac761e25 |+| 0x8b14dbd5dc15606 |+| 0xabaf4a10f0f84d7 |+| 0xcc49b84c060aa98 |+| 0xece426871b4c749 |+|
  0x10d7e94c230bdaea |+| 0x12e1902fd465e57b |+| 0x14eb371385c2e6fc |+| 0x16f4ddf73722df6d |+| 0x18fe84dae885cece |+| 0x1b082bbe99ebb51f |+|
  0x1d11d2a24b549260 |+| done
private theorem cost_5_2 : Band 3 17 5 2 :=
  0xa52cf5c98462f00 |+| 0xa50cc3943339c5a |+| 0xa4ec915ee22852c |+| 0xdeb41514ab54a08 |+| 0x1187b98ca756e194 |+| 0x152431c804074bd0 |+|
  0x18c0aa0360c688bc |+| 0x1c5d223ebd949858 |+| 0x1ff99a7a1a717aa4 |+| 0x239612b5775d2fa0 |+| 0x27328af0d457b74c |+| 0x2acf032c316111a8 |+|
  0x2e6b7b678e793eb4 |+| 0x3207f3a2eba03e70 |+| done
private theorem cost_6_0 : Band 6 11 6 0 :=
  0x1e3b3c58fab5187 |+| 0x1e1b14ff2cb6e27 |+| 0x1dfaeda55ee81b7 |+| 0x1ddac64b9148c37 |+| 0x1dba9ef1c3d8da7 |+| done
private theorem cost_6_1 : Band 5 11 6 1 :=
  0x9692b3f968b1ac1 |+| 0x967289011809875 |+| 0xc11f08bba498c45 |+| 0xebcb88763157705 |+| 0x116780830be458b5 |+| 0x1412487eb4b63155 |+| done
private theorem cost_6_2 : Band 4 11 6 2 :=
  0x10888159c08b9948 |+| 0x10867ebbdb2622c7 |+| 0x10847c1df5c227be |+| 0x15b3c633e87e0535 |+| 0x1ae31049db48b55c |+| 0x20125a5fce223833 |+|
  0x2541a475c10a8dba |+| done
private theorem cost_6_3 : Band 3 11 6 3 :=
  0x125d60aa03954659 |+| 0x125b5e1dbdd4dba3 |+| 0x12595b917815ec65 |+| 0x125759053258789f |+| 0x182ccd92a51f5049 |+| 0x1e024220180cb223 |+|
  0x23d7b6ad8b209e2d |+| 0x29ad2b3afe5b1467 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3605117907796770416 := by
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

end Koala6978.ProfileList
end Z6978KListTariff
