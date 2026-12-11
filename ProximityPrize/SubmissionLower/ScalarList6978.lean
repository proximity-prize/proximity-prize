import ProximityPrize.SubmissionLower.KListCompanion6978
import ProximityPrize.SubmissionLower.ScalarSource6978

set_option Elab.async true
-- merged module: KListTariff6978
section
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async true

section Z6978KListTariff
set_option autoImplicit true
set_option Elab.async true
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

end

-- merged module: KListCore6978
section
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async true
-- Source: ProximityPrize.SubmissionLower.ProfileListAssembly
section Z6978KListCore
set_option autoImplicit true
set_option Elab.async true
set_option synthInstance.maxHeartbeats 400000



open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 MvPolynomial Finset Filter
open P5_8 (Jn Equation caps donorCaps)
open P5_8_5
open scoped BigOperators Polynomial
open P5_8_5 (cp0)
open P5_8_5 (within mix_mono mix_symm jetCaps_ok repair_ok floor_mix)
open qTS2oyd (addCaps jetCaps_mul)
open i4 (aTZ)
private theorem image_slope {L R:BL 2} (hL:L≠0) (hR:R≠0)
    (hrel :IsRelPrime L R) (F:ProperCharts6978 L R)
    (hd : ∀ i,(affineHilbertPolynomial (F.ideal i)).natDegree=1) :
    (∑ i,affineDegree (F.ideal i))≤ mix (jetCaps L) (jetCaps R) chartCaps := by
  obtain ⟨shift,hshift⟩:=qIWmIFe_6978 F
  obtain ⟨hu₁,hu₂,hu₃⟩:=A9_6978
  have hu:=(tendsto_add_atTop_nat shift).eventually
    (qTS2oyd.proof L R hL hR hrel chartCaps hu₁ hu₂ hu₃)
  have he : ∀ᶠ m:ℕ in atTop,∀ i:Fin F.count,
      (affineHilbertPolynomial (F.ideal i)).eval (m:ℚ) =
        (affineHilbertFunction (F.ideal i) m:ℚ) :=
    eventually_all.mpr fun i=>eventually_eval_affineHilbertPolynomial (F.ideal i)
  let s := ∑ i,affineDegree (F.ideal i)
  let t := ∑ i,(affineHilbertPolynomial (F.ideal i)).coeff 0
  let M:=mix (jetCaps L) (jetCaps R) chartCaps
  let B:=boxDifference chartCaps (jetCaps L) (jetCaps R) 0
  have hle : ∀ᶠ m:ℕ in atTop,s*(m:ℚ)+t≤M*(m:ℚ)+(M*shift+B) := by
    filter_upwards [he,hu] with m hm hq
    have hs :s*(m:ℚ)+t=(∑ i,affineHilbertFunction (F.ideal i) m:ℕ) := by
      rw [Nat.cast_sum,zkq,← zfW]
      exact Finset.sum_congr rfl fun i _=>(linear_eval _ (hd i) _).symm.trans (hm i)
    rw [hs]
    refine ((Nat.cast_le (α:=ℚ)).mpr (hshift m)).trans ?_
    rw [boxDifference_linear,Nat.cast_add,mul_add,add_assoc] at hq
    exact hq
  exact cp0 hle
private def sumCaps {ι:Type*} (s :zJe ι) (a :ι→Jn) :Jn :=
  ⟨∑ i∈s,(a i).B,∑ i∈s,(a i).J,∑ i∈s,(a i).C⟩
private theorem eOT {ι:Type*} (s :zJe ι) (p:ι→BL 2)
    (h: (∏ i∈s,p i)≠0) :jetCaps (∏ i∈s,p i)=sumCaps s (jetCaps ∘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [jetCaps,sumCaps]
    rw [← MvPolynomial.C_1,weightedTotalDegree_C]
  | insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [jetCaps_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]
    simp [sumCaps,addCaps,hi]
private theorem sum_mix {ι:Type*} (s :zJe ι) (a :ι→Jn) (b u:Jn) :
    (∑ i∈s,mix (a i) b u)=mix (sumCaps s a) b u:= by
  simp only [mix,sumCaps,Nat.cast_sum,zkq,zfW]
private theorem caps_mono {L R:BL 2} (h:L∣R) (hR:R≠0) :
    within (jetCaps L) (jetCaps R) := by
  obtain ⟨V,rfl⟩:=h
  rw [jetCaps_mul (left_ne_zero_of_mul hR) (right_ne_zero_of_mul hR)]
  exact ⟨z8K ..,z8K ..,z8K ..⟩
private theorem left_ne {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w) :
    d.left≠0:= by
  apply apQ.b6j
  rw [d.azo] at hQ
  exact right_ne_zero_of_mul hQ
theorem ePy {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w)
    {F:FactorCharts6978 d.left d.right} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w)
    (hcover : ∀ f∈T,∃ i j,Gp f∈(F.charts i).image j) :
    gap A*T.card≤ offCommonFee (caps d.common) := by
  classical
  let p (i:Fin F.count) :=apQ.initial (F.factor i)
  have hL:=left_ne hQ d
  have hdvd (i:Fin F.count) :p i∣d.left :=
    (dvd_prod_of_mem p (mem_univ i)).trans F.bKQ
  have hn (i:Fin F.count) :p i≠0:=ne_zero_of_dvd_ne_zero hL (hdvd i)
  have hrel (i:Fin F.count) :IsRelPrime (p i) d.right:=d.coprime.of_dvd_left (hdvd i)
  let I:=Σ i:Fin F.count,Fin (F.charts i).count
  let C (i:I) :=(F.charts i.1).ideal i.2
  have dim (i:I) : (affineHilbertPolynomial (C i)).natDegree=1 :=
    (enK_6978 (F.charts i.1) i.2).2.trans
      (dOy (hn i.1) (hrel i.1) ((F.charts i.1).minimal i.2))
  let a :=(smallCaps.wD (caps d.common)).repair
  let b:=(donorCaps.wD (caps d.common)).repair
  have hs :jetCaps (∏ i,p i)=sumCaps univ (jetCaps ∘ p) :=
    eOT _ _ (ne_zero_of_dvd_ne_zero hL F.bKQ)
  have ha :within (sumCaps univ (jetCaps ∘ p)) a := by
    rw [← hs]
    exact ⟨(caps_mono F.bKQ hL).1.trans (aFz.aIz.mp d.left_band).1,
      (caps_mono F.bKQ hL).2.1.trans (aFz.aIz.mp d.left_band).2.1,
      (caps_mono F.bKQ hL).2.2.trans (aFz.aIz.mp d.left_band).2.2⟩
  have hb:within (jetCaps d.right) b:=aFz.aIz.mp d.right_band
  have hcount:zhP I≤ componentCap (caps d.common) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ i,(p i).totalDegree*d.right.totalDegree :=
        sum_le_sum fun i _=>component_count_6978 (hn i) (hrel i) (F.charts i)
      _=(sumCaps univ (jetCaps ∘ p)).B*(jetCaps d.right).B :=
        (zkq ..).symm
      _≤_:=Nat.mul_le_mul (ha.1.trans (by rfl)) (hb.1.trans (by rfl))
  have hdeg: (∑ i,affineDegree (C i))≤(properDegree (caps d.common) :ℚ) := by
    have hsum: (∑ i,affineDegree (C i))≤ mix a b chartCaps := by
      obtain ⟨_,hc,hj⟩:=A9_6978
      have h₁:=mix_mono ha (jetCaps_ok d.right) hc.le hj.le
      have h₂:mix (jetCaps d.right) a chartCaps≤ mix b a chartCaps :=
        mix_mono hb (repair_ok (smallCaps.wD (caps d.common))) hc.le hj.le
      rw [mix_symm (jetCaps d.right) a,mix_symm b a] at h₂
      calc
        _ = ∑ i,∑ j,affineDegree (C ⟨i,j⟩) :=Fintype.sum_sigma _
        _ ≤ ∑ i,mix (jetCaps (p i)) (jetCaps d.right) chartCaps :=
          sum_le_sum fun i _=>image_slope (hn i) d.right_ne (hrel i) (F.charts i) (fun j=>dim ⟨i,j⟩)
        _=mix (sumCaps univ (jetCaps ∘ p)) (jetCaps d.right) chartCaps :=
          sum_mix _ (jetCaps ∘ p) _ _
        _≤_:=h₁.trans h₂
    choose z hz using fun i:I=>linear_degree_integral (C i) (dim i)
    have hint : (∑ i,affineDegree (C i))=((∑ i,z i:ℤ) :ℚ) := by simp [hz,Int.cast_sum]
    have hfloor :=(Int.floor_mono hsum).trans_eq (floor_mix a b chartCaps (repair_ok _) (repair_ok _) bct_6978)
    rw [hint,Int.floor_intCast] at hfloor
    rw [hint]
    exact_mod_cast hfloor
  let part (i:I) :=T.filter fun f=>Gp f∈(F.charts i.1).image i.2
  have hc:T.card ≤ ∑ i,(part i).card:= by
    apply (card_le_card (t:=univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i,j,hij⟩:=hcover f hf
    exact mem_biUnion.mpr ⟨⟨i,j⟩,mem_univ _,mem_filter.mpr ⟨hf,hij⟩⟩
  have hp (i:I) : (gap A:ℚ)*(part i).card≤(errors A:ℚ)*affineDegree (C i)+gap A :=
    (aTZ (T:=part i) (fun _ hf=>ht (mem_filter.mp hf).1) agreement_ok
      (enK_6978 (F.charts i.1) i.2).1 (dim i)
      (fun _ hf=>zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
  have hq: (T.card:ℚ) ≤ ∑ i,((part i).card:ℚ) := by exact_mod_cast hc
  have hbill: (gap A:ℚ)*T.card≤(errors A:ℚ)*properDegree (caps d.common) +
      gap A*componentCap (caps d.common) := calc
    _≤(gap A:ℚ) * ∑ i,((part i).card:ℚ) :=mul_le_mul_of_nonneg_left hq (zqJ _)
    _ = ∑ i,(gap A:ℚ)*(part i).card:=mul_sum ..
    _≤_:=sum_le_sum fun i _=>hp i
    _=(errors A:ℚ)*(∑ i,affineDegree (C i))+gap A*zhP I:= by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_comm (zhP I:ℚ)]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hdeg (zqJ _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (zqJ _))
  unfold offCommonFee
  exact_mod_cast hbill
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace Koala6978.ProfileList
noncomputable section
open i4 apQ MvPolynomial PolynomialDifferential UniqueFactorizationMonoid
open P5_8 (chartOpen ke)
open scoped Polynomial BigOperators
open cxa (cVd cfE)
local instance :StrongNormalizationMonoid Equation :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
private theorem charts (G:Equation) (R:BL 2) (hG:ato small G) :
    ∃ F:ProperCharts6978 (initial G) R,∀ f :(Polynomial K),f.degree<k →
      differentialSpecialization G f=0 →
      differentialSpecialization (separant G (zym 2)) f≠0 →
      zY9 (ahT f) R=0 → ∃ j,Gp f∈F.image j:= by
  classical
  let S:=(ke (initial G) R).minimalPrimesFinset.filter fun J=>T4 G∉J
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  have he (i:Fin S.card) :=Finset.mem_filter.mp (e i).property
  have hm (i:Fin S.card) : (e i).val∈(ke (initial G) R).minimalPrimes :=
    Ideal.mem_minimalPrimesFinset.mp (he i).1
  let F:ProperCharts6978 (initial G) R := {
    count:=S.card
    component:= fun i=>(e i).val
    distinct :=Subtype.val_injective.comp e.injective
    minimal:=hm
    bY:= fun _=>bY G (initial G)
    den_reg:= fun i h=>(he i).2 ((hm i).isPrime.mem_of_pow_mem t h)
    bands := fun _=> by
      simp only [bY]
      exact ⟨b0p hG,fun j =>
        eFC (G:=G) small_shape hG (cxb.proof small small_shape G hG) j⟩
    recover := fun _ x hx j=>a2o G (initial G) x (fun hz=>hx.2 (by
      change zY9 x (T4 G^t)=0
      rw [map_pow,hz,zero_pow (by decide :t≠0)])) j }
  refine ⟨F,?_⟩
  intro f hf hroot hsep hR
  let ev :=zY9 (ahT f)
  have hL:ev (initial G)=0:= by rw [bHS,hroot,map_zero]
  have hS:ev (T4 G)≠0:= by
    rw [eom]
    exact (map_ne_zero_iff RG bch).mpr hsep
  have hcut:ke (initial G) R≤RingHom.ker ev := by
    simp only [ke,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hL,hR⟩
  let: (RingHom.ker ev).IsPrime :=RingHom.ker_isPrime ev
  obtain ⟨J,hJ,hpoint⟩:=Ideal.exists_minimalPrimes_le hcut
  let v : ↥S:=⟨J,Finset.mem_filter.mpr
    ⟨Ideal.mem_minimalPrimesFinset.mpr hJ,fun h=>hS (hpoint h)⟩⟩
  let i:=e.symm v
  refine ⟨i,ahT f,?_,dIj G (initial G) f hf hroot hS⟩
  change ahT f∈chartOpen (e i).val (bY G (initial G))
  rw [e.apply_symm_apply v]
  exact ⟨fun _ h=>hpoint h,by
    change ev (T4 G^t)≠0
    rw [map_pow]
    exact pow_ne_zero _ hS⟩
theorem factor_charts {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (d:Companion Q w) :
    ∃ F:FactorCharts6978 d.left d.right,
      ∀ f∈close A w,ae8 Q f→differentialSpecialization d.common f≠0 →
        ∃ i j,Gp f∈(F.charts i).image j:= by
  classical
  have hLn:d.leftNative≠0:= fun h =>
    hQ.1 (d.azo.trans (by rw [h,mul_zero]))
  have hLQ:d.leftNative∣Q:=⟨d.jO,d.azo.trans (mul_comm _ _)⟩
  let S:=(normalizedFactors d.leftNative).toFinset
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  let G (i:Fin S.card) :=(e i).val
  have hG (i:Fin S.card) :ato small (G i) :=
    eHq hQ ((dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (e i).property)).trans hLQ)
  choose C hC using fun i=>charts (G i) d.right (hG i)
  have hprod: (∏ i,initial (G i))∣d.left:= by
    have hs : (∏ g∈S,g)∣d.leftNative :=
      (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hLn).dvd
    have hm:=map_dvd cVd hs
    rw [map_prod] at hm
    change (∏ g∈S,initial g)∣d.left at hm
    have he : (∏ i,initial (G i)) = ∏ g∈S,initial g :=
      (e.prod_comp (fun g : ↥S=>initial g.val)).trans (Finset.prod_coe_sort S initial)
    rwa [he]
  refine ⟨⟨S.card,G,hprod,C⟩,?_⟩
  intro f hf hr ho
  obtain ⟨g,hgi,hgd,hgr,hgs⟩:=hr
  have hgL:g∣d.leftNative := by
    rw [d.azo] at hgd
    rcases hgi.prime.dvd_mul.mp hgd with h | h
    · obtain ⟨l,hl⟩:=d.removed_support
      have hz :=map_dvd (zY9 (ahT f)) ((map_dvd cVd h).trans hl)
      change zY9 (ahT f) (initial g) ∣
        zY9 (ahT f) (initial d.common^l) at hz
      rw [bHS,hgr,map_zero,zero_dvd_iff,map_pow,bHS] at hz
      exact (pow_ne_zero l ((map_ne_zero_iff RG bch).mpr ho) hz).elim
    · exact h
  obtain ⟨g',hmem,hassoc⟩:=exists_mem_normalizedFactors_of_dvd hLn hgi hgL
  obtain ⟨hroot,hsep⟩:=cfE hassoc hgr hgs
  let v : ↥S:=⟨g',Multiset.mem_toFinset.mpr hmem⟩
  let i:=e.symm v
  have hi:G i=g' := congrArg Subtype.val (e.apply_symm_apply v)
  obtain ⟨j,hj⟩:=hC i f hf.1 (by rwa [hi]) (by rwa [hi]) (d.roots f hf ho).2
  exact ⟨i,j,hj⟩
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 Finset PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps tariffShape)
open scoped Polynomial BigOperators
private theorem add_tail (h:ℕ) :h+h*(h-1)=h^2 := by
  cases h with
  | zero=>rfl
  | succ h=>rw [Nat.succ_sub_one]; ring
private theorem first_order {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:DifferentialPolynomial K 1}
    (hq:bRZ s Q) (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤lowFee s := by
  classical
  let U:=T.filter (ae8 Q)
  let V:=T.filter fun f => ¬ ae8 Q f
  obtain ⟨F,hF,hcov⟩:=byX.proof s hs Q hq
  have hcap:=cOg (T:=U) (fun _ hf=>ht (mem_filter.mp hf).1) ha (Or.inl rfl)
    F (cxe.proof s hs F hF) (fun f hf =>
      hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU:gap A*U.card≤errors A*R₁ s+gap A*F.count:= by
    have hcast:gap A*U.card≤errors A*(1*R₁ s)+gap A*F.count:= by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G,hG,hd,htail⟩:=cxf.proof s hs Q hq
  have hV:V.card≤H s*(H s-1) := by
    apply (Polynomial.card_le_degree_of_subset_roots (p:=G) ?_).trans hd
    intro f hf
    obtain ⟨hfT,hsing⟩:=mem_filter.mp (show f∈V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
  calc
    gap A*T.card=gap A*U.card+gap A*V.card:= by rw [← zws,hsizes]
    _≤(errors A*R₁ s+gap A*H s)+gap A*(H s*(H s-1)) :=
      z9f (hU.trans (z3b (zBI _ hF.count) _))
        (zBI _ hV)
    _=lowFee s := by rw [lowFee,add_assoc,← zws,add_tail]
theorem nonregular_count {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q)
    (hroot : ∀ f∈T,differentialSpecialization Q f=0 ∧ ¬ ae8 Q f) :
    gap A*T.card≤lowFee s := by
  obtain ⟨Q₁,hQ₁,hᵣ⟩:=a9N.proof s hs Q hq
  exact first_order hs ht ha hQ₁ (fun f hf=>hᵣ f (ht hf).1 (hroot f hf).1 (hroot f hf).2)
private theorem ceY {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q) (hreg : ∀ f∈T,ae8 Q f) :
    gap A*T.card≤ regularFee s := by
  obtain ⟨F,hF,hcov⟩:=apQ.of_children cxa.proof cxb.proof s hs Q hq
  have hcap:=cOg ht ha (Or.inr rfl) F
    (aFz.of_children cxc.proof cxd.proof s hs F hF)
    (fun f hf=>hcov f (ht hf).1 (hreg f hf))
  have hcast:gap A*T.card≤errors A*(2*R₂ s)+gap A*F.count:= by
    exact_mod_cast hcap
  exact hcast.trans (z3b (zBI _ hF.count) _)
private theorem tariff_shape {a :Jn} (ha :Allocation a) :Rz (tariffShape a) := by
  obtain ⟨hB,hJ,_,_,hc,_,_⟩:=ha
  have hbound:max 2 (max a.B a.J)≤90:= by omega
  have hchar :max N (90*(90-1))<p:= by decide
  refine ⟨Nat.zero_lt_one,?_,?_,?_,?_,?_,?_⟩
  · change 0< max 1 a.C
    omega
  · change 2*max 1 a.C≤ max 2 a.J
    omega
  · change max 2 a.J≤ max 2 (max a.B a.J)
    omega
  · exact (max_le_max le_rfl (Nat.mul_le_mul hbound (Nat.sub_le_sub_right hbound 1))).trans_lt hchar
  · intro j hj
    simp [tariffShape] at hj
  · intro j hj _
    simp [tariffShape] at hj
private theorem no_regular_of_zero_top {Q:Equation} (hQ:Q≠0) (hz : (caps Q).C=0)
    (f :(Polynomial K)) : ¬ ae8 Q f := by
  rintro ⟨G,_,hd,_,hs⟩
  have htop:=weightedTotalDegree_le_of_dvd (Pi.single (some (zym 2)) 1) hd hQ
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at htop
  change Q.degreeOf (some (zym 2))=0 at hz
  rw [hz] at htop
  change differentialSpecialization (pderiv (some (zym 2)) G) f≠0 at hs
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero htop)] at hs
  exact hs (map_zero (differentialSpecializationHom f))
theorem common_count {w:Node→K} {T:zJe (Polynomial K)} (ht: (T:Set (Polynomial K))⊆close A w)
    (ha :aRk A) {Q:Equation} (hq:Q≠0) (halloc:Allocation (caps Q))
    (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤ commonFee (caps Q) := by
  classical
  let a :=caps Q
  let s :=tariffShape a
  have hshape :Rz s :=tariff_shape halloc
  have horder :ato s Q:= by
    refine ⟨hq,?_,?_,?_⟩
    · change a.B≤ max 2 (max a.B a.J)
      omega
    · exact le_max_right 2 a.J
    · exact le_max_right 1 a.C
  by_cases hz :a.C=0
  · rw [commonFee,ite_eq_left hz,add_zero]
    exact nonregular_count hshape ht ha horder
      (fun f hf=>⟨hroot f hf,no_regular_of_zero_top hq hz f⟩)
  · let U:=T.filter (ae8 Q)
    let V:=T.filter fun f => ¬ ae8 Q f
    have hU:=ceY (T:=U) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun _ hf=>(mem_filter.mp hf).2)
    have hV:=nonregular_count (T:=V) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun f hf=>⟨hroot f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
    have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
    rw [← hsizes,zws,commonFee,ite_eq_right hz,add_comm (lowFee s)]
    exact z9f hU hV
end
end Koala6978.ProfileList
end
section
set_option autoImplicit true
namespace Koala6978.ProfileList
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation)
open scoped Polynomial
theorem scalar_list_of_interpolation
    (small_equation : ∀ w : i4.Node → i4.K, ∃ Q : Equation, i4.ato small Q ∧
      ∀ f ∈ i4.close A w, PolynomialDifferential.differentialSpecialization Q f = 0) :
    i4.axW A Profile.listCap := by
  change i4.axW A Profile.listCap
  classical
  intro w
  have hfin: (close A w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k≤A from agreement_ok.gt_degree)
  obtain ⟨Q,hQ,hroot⟩:=small_equation w
  obtain ⟨d⟩ := companion_exists w Q hQ hroot
  obtain ⟨F,hF⟩:=factor_charts hQ d
  let T:=hfin.toFinset
  let commonMarks :=T.filter fun f=>differentialSpecialization d.common f=0
  let offCommon :=T.filter fun f=>differentialSpecialization d.common f≠0
  let U:=offCommon.filter (ae8 Q)
  let V:=offCommon.filter fun f => ¬ ae8 Q f
  have ht (f :(Polynomial K)) (hf :f∈T) :f∈close A w:=hfin.mem_toFinset.mp hf
  have hs (f :(Polynomial K)) (hf :f∈offCommon) :f∈close A w:=ht f (mem_filter.mp hf).1
  have hz :=common_count (T:=commonMarks) (fun f hf=>ht f (mem_filter.mp hf).1) agreement_ok
    d.common_ne d.allocation (fun _ hf=>(mem_filter.mp hf).2)
  have hu:=ePy hQ.1 d (F:=F) (T:=U) (fun f hf=>hs f (mem_filter.mp hf).1)
    (fun f hf=>hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv :=nonregular_count (T:=V) small_shape (fun f hf=>hs f (mem_filter.mp hf).1)
    agreement_ok hQ (fun f hf=>⟨hroot f (hs f (mem_filter.mp hf).1),(mem_filter.mp hf).2⟩)
  have hzs :commonMarks.card+offCommon.card=T.card:=card_filter_add_card_filter_not ..
  have huv :U.card+V.card=offCommon.card:=card_filter_add_card_filter_not ..
  have hcard:gap A*T.card<gap A*(Profile.listCap+1):= by
    rw [← hzs,← huv,← add_assoc,zws,zws]
    exact (z9f (z9f hz hu) hv).trans_lt (list_tariff _ d.allocation.capacity d.allocation.top_index
      d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin,by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A) (Nat.succ_le_of_lt h))) hcard⟩
end
end Koala6978.ProfileList
end

end Z6978KListCore

#print axioms Koala6978.ProfileList.scalar_list_of_interpolation

end

-- merged module: ScalarList6978
section
set_option Elab.async true
namespace Koala6978.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6978.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6978.ProfileList

end
