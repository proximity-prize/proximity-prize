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
    (hv : 48583 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨28, 0, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 0x6f2af83b8c) (cofactor_zero 28) ?_ (by decide)
  exact emptySum (capRow 28 0)
    +[32,0x2274f35340] +[32,0x1c09f79340] +[32,0x159efbd340] +[32,0xf34001340] +[32,0x8c929c41c] +[32,0x2debb733c] +[31,0x312c3734]
private theorem cutoff_1 : (gap A + 2) * Gq ⟨26, 1, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x71857e48d1) (cofactor_index 26 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 26 1)
    +[32,0x222fbc84b8] +[32,0x1b82e7cdb8] +[32,0x15394466b8] +[32,0xf506e4fb8] +[32,0x9c60188b8] +[32,0x49ee2812f] +[32,0xe168510a] +[16,0x2dae500]
private theorem cutoff_2 : (gap A + 2) * Gq ⟨25, 2, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x6f0a00218d) (cofactor_index 25 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 2)
    +[32,0x21cbde7bd0] +[32,0x1a9ec65bd0] +[32,0x14307abbd0] +[32,0xe77fb9bd0] +[32,0x96c48fbd0] +[32,0x5046c0ab1] +[32,0x1757b2fa4] +[26,0x10b4bc28]
private theorem cutoff_3 : (gap A + 2) * Gq ⟨23, 3, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x6f7331e56a) (cofactor_index 23 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 3)
    +[32,0x2183ef1248] +[32,0x1a02db5948] +[32,0x138baa7048] +[32,0xe0c385748] +[32,0x972610e48] +[32,0x5ac009548] +[32,0x2a723879a] +[32,0x8d50ca88] +[15,0x1aebc98]
private theorem cutoff_4 : (gap A + 2) * Gq ⟨20, 4, 0⟩ < donorMargin := by
  refine excluded (n := 312) (v := 0x71b865671a) (cofactor_index 20 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 20 4)
    +[32,0x21560b8450] +[32,0x19a3480850] +[32,0x132dbe8c50] +[32,0xdda6f1050] +[32,0x98e599450] +[32,0x62e7e1850] +[32,0x39fdc9c50] +[32,0x1c7752050] +[32,0x8bfcfe58] +[24,0x6bdd642]
private theorem cutoff_5 : (gap A + 2) * Gq ⟨17, 5, 0⟩ < donorMargin := by
  refine excluded (n := 367) (v := 0x70190aaf64) (cofactor_index 17 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 17 5)
    +[32,0x21255bede0] +[32,0x193142d9e0] +[32,0x12a00f35e0] +[32,0xd4fc501e0] +[32,0x91e683de0] +[32,0x5e9fce9e0] +[32,0x3908705e0] +[32,0x1f00a91e0] +[32,0xe68b8de0] +[32,0x520df9e0] +[32,0x1095d5e0] +[15,0x7192c4]
private theorem cutoff_6 : (gap A + 2) * Gq ⟨10, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7209b5c296) (cofactor_index 10 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 10 6)
    +[32,0x215b88c5b0] +[32,0x19ad1327b0] +[32,0x13350889b0] +[32,0xddbc8ebb0] +[32,0x989b44db0] +[32,0x6272aafb0] +[32,0x39c8c11b0] +[32,0x1d23873b0] +[32,0xb08fd5b0] +[32,0x1ff237b0] +[6,0x22cfb6]
private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 28
  | 1 => 26
  | 2 => 25
  | 3 => 23
  | 4 => 20
  | 5 => 17
  | _ => 10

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

private theorem low_eq : lowFee small = 26888679427092148 := by decide +kernel

private def fee (r n : ℕ) := 82492 * r + 48581 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨23330194, 6946633, 3014577⟩) (componentCap a) + 26888679427092148

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82492 := rfl
  have hgap : gap A = 48581 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 3604724627033535098

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 3604724627033535098)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 28 0 0 :=
  0x22a13ae117e82de |+| 0x2280e0fa2b60d3a |+| 0x226087133ef1320 |+| 0x22402e4646125a9 |+| 0x221fd5794d62f46 |+| 0x21ff7cac54e2ff7 |+|
  0x21df23df5c927bc |+| 0x21becb126471695 |+| 0x219e72456c7fc82 |+| 0x217e197874bd983 |+| 0x215dc0ab7d2ad98 |+| 0x213d67de85c78c1 |+|
  0x211d0f118e93afe |+| 0x20fcb644978f44f |+| 0x20dc5d77a0ba4b4 |+| 0x20bc04aaaa14c2d |+| 0x209babddb39eaba |+| 0x207b5310bd5805b |+|
  0x205afa43c740d10 |+| 0x203aa176d1590d9 |+| 0x201a48a9dba0bb6 |+| 0x1ff9efdce617da7 |+| 0x1fd9970ff0be6ac |+| 0x1fb93e42fb946c5 |+|
  0x1f98e5760699df2 |+| 0x1f788ca911cec33 |+| 0x1f5833dc1d33188 |+| 0x1f37db0f28c6df1 |+| done
private theorem cost_1_0 : Band 1 26 1 0 :=
  0x21e9344ac332f56 |+| 0x21c8e1a0a355434 |+| 0x21a8901077085b5 |+| 0x21883e804aeae4a |+| 0x2167ecf01efcdf3 |+| 0x21479b5ff33e4b0 |+|
  0x212749cfc7af281 |+| 0x2106f83f9c4f766 |+| 0x20e6a6af711f35f |+| 0x20c6551f461e66c |+| 0x20a6038f1b4d08d |+| 0x2085b1fef0ab1c2 |+|
  0x2065606ec638a0b |+| 0x20450ede9bf5968 |+| 0x2024bd4e71e1fd9 |+| 0x20046bbe47fdd5e |+| 0x1fe41a2e1e491f7 |+| 0x1fc3c89df4c3da4 |+|
  0x1fa3770dcb6e065 |+| 0x1f83257da247a3a |+| 0x1f62d3ed7950b23 |+| 0x1f42825d5089320 |+| 0x1f2230cd27f1231 |+| 0x1f01df3cff88856 |+|
  0x1ee18dacd74f58f |+| done
private theorem cost_2_0 : Band 2 25 2 0 :=
  0x2130b2aae021670 |+| 0x2110697172eef0d |+| 0x20f0203805ebebe |+| 0x20cfd6fe9918583 |+| 0x20af8dc52c7435c |+| 0x208f448bbfff849 |+|
  0x206efb5253ba44a |+| 0x204eb218e7a475f |+| 0x202e68df7bbe188 |+| 0x200e1fa610072c5 |+| 0x1fedd66ca47fb16 |+| 0x1fcd8d333927a7b |+|
  0x1fad43f9cdff0f4 |+| 0x1f8cfac06305e81 |+| 0x1f6cb186f83c322 |+| 0x1f4c684d8da1ed7 |+| 0x1f2c1f1423371a0 |+| 0x1f0bd5dab8fbb7d |+|
  0x1eeb8ca14eefc6e |+| 0x1ecb4367e513473 |+| 0x1eaafa2e7b6638c |+| 0x1e8ab0f511e89b9 |+| 0x1e6a67bba89a6fa |+| done
private theorem cost_2_1 : Band 1 25 2 1 :=
  0x236e1ba2093d730 |+| 0x234dd2689b02b4e |+| 0x26028b4e8598864 |+| 0x28b74434705dc8e |+| 0x2b6bfd1a5b527cc |+| 0x2e20b6004676a1e |+|
  0x30d56ee631ca384 |+| 0x338a27cc1d4d3fe |+| 0x363ee0b208ffb8c |+| 0x38f39997f4e1a2e |+| 0x3ba8527de0f2fe4 |+| 0x3e5d0b63cd33cae |+|
  0x4111c449b9a408c |+| 0x43c67d2fa643b7e |+| 0x467b36159312d84 |+| 0x492feefb801169e |+| 0x4be4a7e16d3f6cc |+| 0x4e9960c75a9ce0e |+|
  0x514e19ad4829c64 |+| 0x5402d29335e61ce |+| 0x56b78b7923d1e4c |+| 0x596c445f11ed1de |+| 0x5c20fd450037c84 |+| 0x5ed5b62aeeb1e3e |+| done
private theorem cost_3_0 : Band 3 23 3 0 :=
  0x2078d4337f4450d |+| 0x205892d7fc09d5e |+| 0x2038517c78fecc3 |+| 0x20181020f62333c |+| 0x1ff7cec573770c9 |+| 0x1fd78d69f0fa56a |+|
  0x1fb74c0e6ead11f |+| 0x1f970ab2ec8f3e8 |+| 0x1f76c9576aa0dc5 |+| 0x1f5687fbe8e1eb6 |+| 0x1f3646a067526bb |+| 0x1f160544e5f25d4 |+|
  0x1ef5c3e964c1c01 |+| 0x1ed5828de3c0942 |+| 0x1eb5413262eed97 |+| 0x1e94ffd6e24c900 |+| 0x1e74be7b61d9b7d |+| 0x1e547d1fe19650e |+|
  0x1e343bc461825b3 |+| 0x1e13fa68e19dd6c |+| done
private theorem cost_3_1 : Band 2 23 3 1 :=
  0x30df463494cbfe4 |+| 0x30bf0437f33ae84 |+| 0x3d34f775b06299e |+| 0x49aaeab36db9bcc |+| 0x5620ddf12b4050e |+| 0x6296d12ee8f6564 |+|
  0x6f0cc46ca6dbcce |+| 0x7b82b7aa64f0b4c |+| 0x87f8aae823350de |+| 0x946e9e25e1a8d84 |+| 0xa0e49163a04c13e |+| 0xad5a84a15f1ec0c |+|
  0xb9d077df1e20dee |+| 0xc6466b1cdd526e4 |+| 0xd2bc5e5a9cb36ee |+| 0xdf3251985c43e0c |+| 0xeba844d61c03c3e |+| 0xf81e3813dbf3184 |+|
  0x104942b519c11dde |+| 0x1110a1e8f5c6014c |+| 0x11d8011cd1cddbce |+| done
private theorem cost_4_0 : Band 4 20 4 0 :=
  0x1fc0ac19ece98f6 |+| 0x1fa073b6462f91f |+| 0x1f803b529fa505c |+| 0x1f6002eef949ead |+| 0x1f3fca8b531e412 |+| 0x1f1f9227ad2208b |+|
  0x1eff59c40755418 |+| 0x1edf216061b7eb9 |+| 0x1ebee8fcbc4a06e |+| 0x1e9eb099170b937 |+| 0x1e7e783571fc914 |+| 0x1e5e3fd1cd1d005 |+|
  0x1e3e076e286ce0a |+| 0x1e1dcf0a83ec323 |+| 0x1dfd96a6df9af50 |+| 0x1ddd5e433b79291 |+| done
private theorem cost_4_1 : Band 3 20 4 1 :=
  0x48b244f53f28a7c |+| 0x48920b4f5cc9bc2 |+| 0x5f19c80d32acee4 |+| 0x75a184cb08bf91a |+| 0x8c294188df01a64 |+| 0xa2b0fe46b5732c2 |+|
  0xb938bb048c14234 |+| 0xcfc077c262e48ba |+| 0xe648348039e4654 |+| 0xfccff13e1113b02 |+| 0x11357adfbe8726c4 |+| 0x129df6ab9c00099a |+|
  0x14067277797be384 |+| 0x156eee4356fab482 |+| 0x16d76a0f347c7c94 |+| 0x183fe5db12013bba |+| 0x19a861a6ef88f1f4 |+| done
private theorem cost_4_2 : Band 2 20 4 2 :=
  0x5b9d01ce7a30d20 |+| 0x5b7cc9428a42b00 |+| 0x5b5c90b69a6c46a |+| 0x7c469cd46913010 |+| 0x9d30a8f238a6f1a |+| 0xbe1ab5100928188 |+|
  0xdf04c12dda9675a |+| 0xffeecd4bacf2090 |+| 0x120d8d969803ad2a |+| 0x141c2e5875470d28 |+| 0x162acf1a5299408a |+| 0x18396fdc2ffa4750 |+|
  0x1a48109e0d6a217a |+| 0x1c56b15feae8cf08 |+| 0x1e655221c8764ffa |+| 0x2073f2e3a612a450 |+| 0x228293a583bdcc0a |+| 0x249134676177c728 |+| done
private theorem cost_5_0 : Band 5 17 5 0 :=
  0x1ef24ab4ac23cc3 |+| 0x1ed21b48e1ea4c4 |+| 0x1eb1ebdd17e03d9 |+| 0x1e91bc714e05a02 |+| 0x1e718d05845a73f |+| 0x1e515d99badeb90 |+|
  0x1e312e2df1926f5 |+| 0x1e10fec2287596e |+| 0x1df0cf565f882fb |+| 0x1dd09fea96ca39c |+| 0x1db0707ece3bb51 |+| 0x1d90411305dca1a |+| done
private theorem cost_5_1 : Band 4 17 5 1 :=
  0x6a97a6c58a86794 |+| 0x6a77745c74d135c |+| 0x8b10f98070e7662 |+| 0xabaa7ea46d2d07c |+| 0xcc4403c869a21aa |+| 0xecdd88ec66469ec |+|
  0x10d770e10631a942 |+| 0x12e109334601dfac |+| 0x14eaa18585d50d2a |+| 0x16f439d7c5ab31bc |+| 0x18fdd22a05844d62 |+| 0x1b076a7c4560601c |+|
  0x1d1102ce853f69ea |+| done
private theorem cost_5_2 : Band 3 17 5 2 :=
  0xa52858e61543442 |+| 0xa5082796f1feca4 |+| 0xa4e7f647ced2090 |+| 0xdeaddce8b0bf59a |+| 0x11873c3899399e08 |+| 0x15239aa2a77619da |+|
  0x18bff90cb5c16910 |+| 0x1c5c5776c41b8baa |+| 0x1ff8b5e0d28481a8 |+| 0x2395144ae0fc4b0a |+| 0x273172b4ef82e7d0 |+| 0x2acdd11efe1857fa |+|
  0x2e6a2f890cbc9b88 |+| 0x32068df31b6fb27a |+| done
private theorem cost_6_0 : Band 6 10 6 0 :=
  0x1e3a64371fd1db0 |+| 0x1e1a3dc33218d89 |+| 0x1dfa174f448f476 |+| 0x1dd9f0db5735277 |+| done
private theorem cost_6_1 : Band 5 10 6 1 :=
  0x968e7f7be0a1a28 |+| 0x966e55698a1e896 |+| 0xc119a40d9ef03a4 |+| 0xebc4f2b1b3f15c6 |+| 0x116704155c921efc |+| done
private theorem cost_6_2 : Band 4 10 6 2 :=
  0x10880b2656379a88 |+| 0x10860896cff67590 |+| 0x1084060749b6cc22 |+| 0x15b32b0c0d6ca494 |+| 0x1ae25010d131506a |+| 0x201175159504cfa4 |+| done
private theorem cost_6_3 : Band 3 10 6 3 :=
  0x125cdd5e7df8c6a3 |+| 0x125adae096deae45 |+| 0x1258d862afc61171 |+| 0x1256d5e4c8aef027 |+| 0x182c20bd1461c3e3 |+| 0x1e016b95603b23a3 |+|
  0x23d6b66dac3b0f67 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 3604724627033535098 := by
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
