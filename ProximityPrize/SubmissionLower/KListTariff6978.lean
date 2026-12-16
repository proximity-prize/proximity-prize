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
    (hv : 48486 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨31, 0, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 431011443016) (cofactor_zero 31) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨29, 1, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 439364797608) (cofactor_index 29 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨28, 2, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 431122227911) (cofactor_index 28 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨26, 3, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 433670819173) (cofactor_index 26 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨24, 4, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 431351046574) (cofactor_index 24 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨21, 5, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 433454327505) (cofactor_index 21 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨16, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 438442406382) (cofactor_index 16 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨8, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 442511942460) (cofactor_index 8 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 31
  | 1 => 29
  | 2 => 28
  | 3 => 26
  | 4 => 24
  | 5 => 21
  | 6 => 16
  | _ => 8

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

private theorem low_eq : lowFee small = 49077755989096848 := by decide +kernel

private def fee (r n : ℕ) := 82589 * r + 48484 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49077755989096848

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82589 := rfl
  have hgap : gap A = 48484 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5171858813190353983

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5171858813190353983)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 31 0 0 :=
  0x313d32855f13a80 |+| 0x3117d7adf2056c8 |+| 0x30f27cd6850edd8 |+| 0x30cd231960888d4 |+| 0x30a7c95c3c31960 |+| 0x30826f9f1809f7c |+| 0x305d15e1f411b28 |+| 0x3037bc24d048c64 |+| 0x30126267acaf330 |+| 0x2fed08aa8944f8c |+| 0x2fc7aeed660a178 |+| 0x2fa2553042fe8f4 |+| 0x2f7cfb732022600 |+| 0x2f57a1b5fd7589c |+| 0x2f3247f8daf80c8 |+| 0x2f0cee3bb8a9e84 |+| 0x2ee7947e968b1d0 |+| 0x2ec23ac1749baac |+| 0x2e9ce10452db918 |+| 0x2e778747314ad14 |+| 0x2e522d8a0fe96a0 |+| 0x2e2cd3cceeb75bc |+| 0x2e077a0fcdb4a68 |+| 0x2de22052ace14a4 |+| 0x2dbcc6958c3d470 |+| 0x2d976cd86bc89cc |+| 0x2d72131b4b834b8 |+| 0x2d4cb95e2b6d534 |+| 0x2d275fa10b86b40 |+| 0x2d0205e3ebcf6dc |+| 0x2cdcac26cc47808 |+| done
private theorem cost_1_0 : Band 1 29 1 0 :=
  0x3065064229cd011 |+| 0x303fb3ec51f010f |+| 0x301a62b0c2835f9 |+| 0x2ff511753346073 |+| 0x2fcfc039a43807d |+| 0x2faa6efe1559617 |+| 0x2f851dc286aa141 |+| 0x2f5fcc86f82a1fb |+| 0x2f3a7b4b69d9845 |+| 0x2f152a0fdbb841f |+| 0x2eefd8d44dc6589 |+| 0x2eca8798c003c83 |+| 0x2ea5365d327090d |+| 0x2e7fe521a50cb27 |+| 0x2e5a93e617d82d1 |+| 0x2e3542aa8ad300b |+| 0x2e0ff16efdfd2d5 |+| 0x2deaa0337156b2f |+| 0x2dc54ef7e4df919 |+| 0x2d9ffdbc5897c93 |+| 0x2d7aac80cc7f59d |+| 0x2d555b454096437 |+| 0x2d300a09b4dc861 |+| 0x2d0ab8ce295221b |+| 0x2ce567929df7165 |+| 0x2cc0165712cb63f |+| 0x2c9ac51b87cf0a9 |+| 0x2c7573dffd020a3 |+| done
private theorem cost_2_0 : Band 2 28 2 0 :=
  0x2f8c498c6905fdf |+| 0x2f6701ecb61ad62 |+| 0x2f41ba4d035f075 |+| 0x2f1c72ad50d2918 |+| 0x2ef72b0d9e7574b |+| 0x2ed1e36dec47b0e |+| 0x2eac9bce3a49461 |+| 0x2e87542e887a344 |+| 0x2e620c8ed6da7b7 |+| 0x2e3cc4ef256a1ba |+| 0x2e177d4f742914d |+| 0x2df235afc317670 |+| 0x2dccee101235123 |+| 0x2da7a6706182166 |+| 0x2d825ed0b0fe739 |+| 0x2d5d173100aa29c |+| 0x2d37cf91508538f |+| 0x2d1287f1a08fa12 |+| 0x2ced4051f0c9625 |+| 0x2cc7f8b241327c8 |+| 0x2ca2b11291caefb |+| 0x2c7d6972e292bbe |+| 0x2c5821d33389e11 |+| 0x2c32da3384b05f4 |+| 0x2c0d9293d606367 |+| 0x2be84af4278b66a |+| done
private theorem cost_2_1 : Band 1 28 2 1 :=
  0x31cf4fb56ea3083 |+| 0x31aa0815baaf8c5 |+| 0x345a9cd3e7acb83 |+| 0x370b319214d93d1 |+| 0x39bbc65042351af |+| 0x3c6c5b0e6fc051d |+| 0x3f1cefcc9d7ae1b |+| 0x41cd848acb64ca9 |+| 0x447e1948f97e0c7 |+| 0x472eae0727c6a75 |+| 0x49df42c5563e9b3 |+| 0x4c8fd78384e5e81 |+| 0x4f406c41b3bc8df |+| 0x51f100ffe2c28cd |+| 0x54a195be11f7e4b |+| 0x57522a7c415c959 |+| 0x5a02bf3a70f09f7 |+| 0x5cb353f8a0b4025 |+| 0x5f63e8b6d0a6be3 |+| 0x62147d7500c8d31 |+| 0x64c51233311a40f |+| 0x6775a6f1619b07d |+| 0x6a263baf924b27b |+| 0x6cd6d06dc32aa09 |+| 0x6f87652bf439727 |+| 0x7237f9ea25779d5 |+| 0x74e88ea856e5213 |+| done
private theorem cost_3_0 : Band 3 26 3 0 :=
  0x2eb44c11e80e757 |+| 0x2e8f0d951822a36 |+| 0x2e69cf1848662a5 |+| 0x2e44909b78d90a4 |+| 0x2e1f521ea97b433 |+| 0x2dfa13a1da4cd52 |+| 0x2dd4d5250b4dc01 |+| 0x2daf96a83c7e040 |+| 0x2d8a582b6ddda0f |+| 0x2d6519ae9f6c96e |+| 0x2d3fdb31d12ae5d |+| 0x2d1a9cb503188dc |+| 0x2cf55e3835358eb |+| 0x2cd01fbb6781e8a |+| 0x2caae13e99fd9b9 |+| 0x2c85a2c1cca8a78 |+| 0x2c606444ff830c7 |+| 0x2c3b25c8328cca6 |+| 0x2c15e74b65c5e15 |+| 0x2bf0a8ce992e514 |+| 0x2bcb6a51ccc61a3 |+| 0x2ba62bd5008d3c2 |+| 0x2b80ed583483b71 |+| done
private theorem cost_3_1 : Band 2 26 3 1 :=
  0x3f24a152e5c1749 |+| 0x3eff6234c6ff441 |+| 0x4b7422468f5cc57 |+| 0x57e8e25857e99fd |+| 0x645da26a20a5d33 |+| 0x70d2627be9915f9 |+| 0x7d47228db2ac44f |+| 0x89bbe29f7bf6835 |+| 0x9630a2b145701ab |+| 0xa2a562c30f190b1 |+| 0xaf1a22d4d8f1547 |+| 0xbb8ee2e6a2f8f6d |+| 0xc803a2f86d2ff23 |+| 0xd478630a3796469 |+| 0xe0ed231c022bf3f |+| 0xed61e32dccf0fa5 |+| 0xf9d6a33f97e559b |+| 0x1064b63516309121 |+| 0x112c023632e5c237 |+| 0x11f34e374f9de8dd |+| 0x12ba9a386c590513 |+| 0x1381e639891716d9 |+| 0x1449323aa5d81e2f |+| 0x15107e3bc29c1b15 |+| done
private theorem cost_4_0 : Band 4 24 4 0 :=
  0x2ddbf7cc05c580e |+| 0x2db6c38c6040ef4 |+| 0x2d918f4cbaebb6a |+| 0x2d6c5b0d15c5d70 |+| 0x2d4726cd70cf506 |+| 0x2d21f28dcc0822c |+| 0x2cfcbe4e27704e2 |+| 0x2cd78a0e8307d28 |+| 0x2cb255cedeceafe |+| 0x2c8d218f3ac4e64 |+| 0x2c67ed4f96ea75a |+| 0x2c42b90ff33f5e0 |+| 0x2c1d84d04fc39f6 |+| 0x2bf85090ac7739c |+| 0x2bd31c51095a2d2 |+| 0x2bade811666c798 |+| 0x2b88b3d1c3ae1ee |+| 0x2b637f92211f1d4 |+| 0x2b3e4b527ebf74a |+| 0x2b191712dc8f250 |+| done
private theorem cost_4_1 : Band 3 24 4 1 :=
  0x56ded1ebed512be |+| 0x56b99c69ab28317 |+| 0x6d432f37612f418 |+| 0x83ccc2051765aa9 |+| 0x9a5654d2cdcb6ca |+| 0xb0dfe7a0846087b |+| 0xc7697a6e3b24fbc |+| 0xddf30d3bf218c8d |+| 0xf47ca009a93beee |+| 0x10b0632d7608e6df |+| 0x1218fc5a51810460 |+| 0x138195872cfc1771 |+| 0x14ea2eb4087a2012 |+| 0x1652c7e0e3fb1e43 |+| 0x17bb610dbf7f1204 |+| 0x1923fa3a9b05fb55 |+| 0x1a8c9367768fda36 |+| 0x1bf52c94521caea7 |+| 0x1d5dc5c12dac78a8 |+| 0x1ec65eee093f3839 |+| 0x202ef81ae4d4ed5a |+| done
private theorem cost_4_2 : Band 2 24 4 2 :=
  0x69d42e9c66d9e10 |+| 0x69aefa346c0124c |+| 0x6989c5cc7140150 |+| 0x8a78c8309af1610 |+| 0xab67ca94c58f6a0 |+| 0xcc56ccf8f11a300 |+| 0xed45cf5d1d91b30 |+| 0x10e34d1c14af5f30 |+| 0x12f23d4257946f00 |+| 0x15012d689a884aa0 |+| 0x17101d8edd8af210 |+| 0x191f0db5209c6550 |+| 0x1b2dfddb63bca460 |+| 0x1d3cee01a6ebaf40 |+| 0x1f4bde27ea2985f0 |+| 0x215ace4e2d762870 |+| 0x2369be7470d196c0 |+| 0x2578ae9ab43bd0e0 |+| 0x27879ec0f7b4d6d0 |+| 0x29968ee73b3ca890 |+| 0x2ba57f0d7ed34620 |+| 0x2db46f33c278af80 |+| done
private theorem cost_5_0 : Band 5 21 5 0 :=
  0x2ced773a8b2bbe5 |+| 0x2cc84d38100e6d2 |+| 0x2ca32335952074f |+| 0x2c7df9331a61d5c |+| 0x2c58cf309fd28f9 |+| 0x2c33a52e2572a26 |+| 0x2c0e7b2bab420e3 |+| 0x2be951293140d30 |+| 0x2bc42726b76ef0d |+| 0x2b9efd243dcc67a |+| 0x2b79d321c459377 |+| 0x2b54a91f4b15604 |+| 0x2b2f7f1cd200e21 |+| 0x2b0a551a591bbce |+| 0x2ae52b17e065f0b |+| 0x2ac0011567df7d8 |+| done
private theorem cost_5_1 : Band 4 21 5 1 :=
  0x78ae899daa04a1a |+| 0x78895c9cfd0cf29 |+| 0x9927c10c5955a6a |+| 0xb9c6257bb5cdb3b |+| 0xda6489eb127519c |+| 0xfb02ee5a6f4bd8d |+| 0x11ba152c9cc51f0e |+| 0x13c3fb739298761f |+| 0x15cde1ba886ec2c0 |+| 0x17d7c8017e4804f1 |+| 0x19e1ae4874243cb2 |+| 0x1beb948f6a036a03 |+| 0x1df57ad65fe58ce4 |+| 0x1fff611d55caa555 |+| 0x220947644bb2b356 |+| 0x24132dab419db6e7 |+| 0x261d13f2378bb008 |+| done
private theorem cost_5_2 : Band 3 21 5 2 :=
  0xb355cdca95417cc |+| 0xb330a1e42f9a0be |+| 0xb30b75fdca0a478 |+| 0xecddcfd269dc45c |+| 0x126b029a70a9b010 |+| 0x16082837bac46794 |+| 0x19a54dd504edeae8 |+| 0x1d4273724f263a0c |+| 0x20df990f996d5500 |+| 0x247cbeace3c33bc4 |+| 0x2819e44a2e27ee58 |+| 0x2bb709e7789b6cbc |+| 0x2f542f84c31db6f0 |+| 0x32f155220daeccf4 |+| 0x368e7abf584eaec8 |+| 0x3a2ba05ca2fd5c6c |+| 0x3dc8c5f9edbad5e0 |+| 0x4165eb9738871b24 |+| done
private theorem cost_6_0 : Band 6 16 6 0 :=
  0x2c156f5a92aa45b |+| 0x2bf04f9541f434f |+| 0x2bcb2fcff16d7d3 |+| 0x2ba6100aa1161e7 |+| 0x2b80f04550ee18b |+| 0x2b5bd08000f56bf |+| 0x2b36b0bab12c183 |+| 0x2b1190f561921d7 |+| 0x2aec713012277bb |+| 0x2ac7516ac2ec32f |+| done
private theorem cost_6_1 : Band 5 16 6 1 :=
  0xa492b302c8a8f99 |+| 0xa46d8f9df84a809 |+| 0xcf20c6c9423cc35 |+| 0xf9d3fdf48c5e5f1 |+| 0x12487351fd6af53d |+| 0x14f3a6c4b212fa19 |+| 0x179eda3766bdf485 |+| 0x1a4a0daa1b6be481 |+| 0x1cf5411cd01cca0d |+| 0x1fa0748f84d0a529 |+| 0x224ba802398775d5 |+| done
private theorem cost_6_2 : Band 4 16 6 2 :=
  0x116ac1e5f39bc0eb |+| 0x11686fc14b0add3e |+| 0x11661d9ca27b7459 |+| 0x1696832778ff32f4 |+| 0x1bc6e8b24f91bd5f |+| 0x20f74e3d2633139a |+| 0x2627b3c7fce335a5 |+| 0x2b581952d3a22380 |+| 0x30887eddaa6fdd2b |+| 0x35b8e468814c62a6 |+| 0x3ae949f35837b3f1 |+| 0x4019af7e2f31d10c |+| done
private theorem cost_6_3 : Band 3 16 6 3 :=
  0x13406ff713c158af |+| 0x133e1de40fa578e5 |+| 0x133bcbd10b8b13e3 |+| 0x133979be077229a9 |+| 0x191037201050d7cf |+| 0x1ee6f4821955fe45 |+| 0x24bdb1e422819d0b |+| 0x2a946f462bd3b421 |+| 0x306b2ca8354c4387 |+| 0x3641ea0a3eeb4b3d |+| 0x3c18a76c48b0cb43 |+| 0x41ef64ce529cc399 |+| 0x47c622305caf343f |+| done
private theorem cost_7_0 : Band 7 8 7 0 :=
  0x2b273b2f01d7ff1 |+| done
private theorem cost_7_1 : Band 6 8 7 1 :=
  0xda75789b123ed1c |+| 0xda505ed21e798ed |+| done
private theorem cost_7_2 : Band 5 8 7 2 :=
  0x1933722296e1abbd |+| 0x1931208607a3dcc6 |+| 0x192ecee978678897 |+| done
private theorem cost_7_3 : Band 4 8 7 3 :=
  0x1e71289198c6b00f |+| 0x1e6ed706adfde4fb |+| 0x1e6c857bc33694af |+| 0x1e6a33f0d870bf2b |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5171858813190353983 := by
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
